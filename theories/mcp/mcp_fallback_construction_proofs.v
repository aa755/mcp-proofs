(**
  Correctness of the executable Chorus fallback meta-block construction.

  The paper's fallback vote receive rule accepts one authenticated item per
  proposer: either a valid fast quorum certificate or the sender's own
  fallback-signed entry.  Once a quorum of distinct fallback votes has been
  collected, [fallback_metablock_from_votes] must construct one externally
  valid item per proposer and a valid fallback-path certificate.  The central
  argument is the paper's counting step: absent a fast certificate, conflicting
  positive roots yield an equivocation certificate; otherwise the entries have
  at most two values, so one value has enough signatures for a fallback QC.

  Most names in these HTML files are hyperlinks to their definitions.
*)

From Stdlib Require Import Arith List Lia.
From stdpp Require Import base decidable.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_protocol_proofs.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpFallbackConstructionProofs.
  Context {Validator Root Sig : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Sig}.

  Let SlotT : Type := @Slot Validator.
  Let EntryT : Type := @Entry Validator Root.
  Let EvidenceT : Type := @Evidence Validator Root Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.

  Variable validators : list Validator.
  Variable sign_proposal_root : Validator -> SlotT -> Root -> Sig.
  Variable sign_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_slot : Validator -> SlotT -> Sig.

  Lemma concrete_valid_fallback_vote_facts
      (sender : Validator) (vote : FallbackVoteMessageT) :
    concrete_valid_fallback_vote
      validators sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot sender vote = true ->
    In sender validators /\
    fallback_vote_voter vote = sender /\
    fallback_vote_signature vote =
      sign_fallback_slot sender (fallback_vote_slot vote) /\
    List.map fst (fallback_vote_evidence vote) =
      slot_proposers (fallback_vote_slot vote) /\
    Forall
      (fun item =>
         fallback_vote_evidence_valid
           validators sign_proposal_root sign_entry sign_fallback_entry
           (fallback_vote_slot vote) sender (fst item) (snd item) = true)
      (fallback_vote_evidence vote).
  Proof.
    unfold concrete_valid_fallback_vote.
    intros Hvalid.
    repeat rewrite andb_true_iff in Hvalid.
    destruct Hvalid as
      [[[[Hmember Hvoter] Hsignature] Hproposers] Hevidence].
    repeat split.
    {
      apply validator_member_true_iff.
      exact Hmember.
    }
    {
      exact (bool_decide_eq_true_1 _ Hvoter).
    }
    {
      exact (bool_decide_eq_true_1 _ Hsignature).
    }
    {
      exact (bool_decide_eq_true_1 _ Hproposers).
    }
    {
      apply Forall_forall.
      intros item Hin.
      rewrite List.forallb_forall in Hevidence.
      exact (Hevidence item Hin).
    }
  Qed.

  Lemma fallback_vote_signed_evidence_valid_facts
      (s : SlotT) (sender proposer : Validator)
      (entry : EntryT) (voter : Validator)
      (signature : Sig) (proposer_signature : option Sig) :
    fallback_vote_evidence_valid
      validators sign_proposal_root sign_entry sign_fallback_entry
      s sender proposer
      (EvidenceFallbackSigned
         entry voter signature proposer_signature) = true ->
    entry_slot entry = s /\
    entry_proposer entry = proposer /\
    voter = sender /\
    signature = sign_fallback_entry sender entry /\
    match entry_root entry, proposer_signature with
    | Some root, Some signature =>
        signature = sign_proposal_root proposer s root
    | None, None => True
    | _, _ => False
    end.
  Proof.
    unfold fallback_vote_evidence_valid.
    intros Hvalid.
    repeat rewrite andb_true_iff in Hvalid.
    destruct Hvalid as
      [[[[Hslot Hproposer] Hvoter] Hsignature] Hproposer_signature].
    repeat split.
    {
      exact (bool_decide_eq_true_1 _ Hslot).
    }
    {
      exact (bool_decide_eq_true_1 _ Hproposer).
    }
    {
      exact (bool_decide_eq_true_1 _ Hvoter).
    }
    {
      exact (bool_decide_eq_true_1 _ Hsignature).
    }
    {
      destruct (entry_root entry), proposer_signature;
        simpl in Hproposer_signature |- *;
        try discriminate;
        try exact I.
      exact (bool_decide_eq_true_1 _ Hproposer_signature).
    }
  Qed.

  Lemma fallback_path_voters_unique_of_nodup
      (cert : list (@FallbackPathVoteRecord Validator Sig)) :
    List.NoDup (List.map fallback_path_vote_voter cert) ->
    fallback_path_voters_unique cert = true.
  Proof.
    induction cert as [|vote rest IH]; simpl.
    {
      reflexivity.
    }
    intros Hnodup.
    inversion Hnodup as [|voter voters Hnotin Hrest]; subst.
    apply andb_true_iff.
    split.
    {
      apply Bool.negb_true_iff.
      destruct
        (existsb
           (fun other =>
              bool_decide
                (fallback_path_vote_voter vote =
                 fallback_path_vote_voter other))
           rest)
        eqn:Hexists.
      {
        apply List.existsb_exists in Hexists.
        destruct Hexists as [other [Hin Heq]].
        apply bool_decide_eq_true_1 in Heq.
        exfalso.
        apply Hnotin.
        apply List.in_map_iff.
        exists other.
        split.
        {
          symmetry.
          exact Heq.
        }
        {
          exact Hin.
        }
      }
      {
        reflexivity.
      }
    }
    {
      apply IH.
      exact Hrest.
    }
  Qed.

  Lemma fallback_path_certificate_from_valid_votes
      (s : SlotT) (votes : list FallbackVoteMessageT) :
    mcp_quorum_size validators <= length votes ->
    List.NoDup (List.map fallback_vote_voter votes) ->
    Forall
      (fun vote =>
         fallback_vote_slot vote = s /\
         concrete_valid_fallback_vote
           validators sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot (fallback_vote_voter vote) vote = true)
      votes ->
    fallback_path_certificate_valid
      validators sign_fallback_slot s
      (List.map fallback_path_vote_record_of_message votes) = true.
  Proof.
    intros Hquorum Hnodup Hvalid.
    unfold fallback_path_certificate_valid.
    apply andb_true_iff.
    split.
    {
      apply andb_true_iff.
      split.
      {
        apply bool_decide_eq_true_2.
        rewrite List.length_map.
        exact Hquorum.
      }
      {
        apply fallback_path_voters_unique_of_nodup.
        rewrite List.map_map.
        change
          (List.NoDup
             (List.map fallback_vote_voter votes)).
        exact Hnodup.
      }
    }
    {
      rewrite List.forallb_forall.
      intros path_vote Hin.
      apply List.in_map_iff in Hin.
      destruct Hin as [vote [<- Hin]].
      apply Forall_forall with (x:=vote) in Hvalid; [|exact Hin].
      destruct Hvalid as [Hslot Hvalid].
      pose proof
        (concrete_valid_fallback_vote_facts
           (fallback_vote_voter vote) vote Hvalid)
        as [Hmember [_Hvoter [Hsignature _Hevidence]]].
      unfold fallback_path_vote_matches.
      apply andb_true_iff.
      split.
      {
        apply andb_true_iff.
        split.
        {
          apply validator_member_true_iff.
          exact Hmember.
        }
        {
          apply bool_decide_eq_true_2.
          simpl.
          exact Hslot.
        }
      }
      {
        apply bool_decide_eq_true_2.
        simpl.
        rewrite Hslot in Hsignature.
        exact Hsignature.
      }
    }
  Qed.

  Lemma lookup_evidence_complete
      (proposer : Validator) (evidence : list (Validator * EvidenceT)) :
    In proposer (List.map fst evidence) ->
    exists ev,
      lookup_evidence proposer evidence = Some ev /\
      In (proposer, ev) evidence.
  Proof.
    induction evidence as [|[candidate candidate_ev] rest IH]; simpl.
    {
      contradiction.
    }
    intros [Heq | Hin].
    {
      subst candidate.
      rewrite bool_decide_eq_true_2 by reflexivity.
      exists candidate_ev.
      split; [reflexivity | left; reflexivity].
    }
    {
      destruct (decide (candidate = proposer)) as [Heq | Hneq].
      {
        subst candidate.
        rewrite bool_decide_eq_true_2 by reflexivity.
        exists candidate_ev.
        split; [reflexivity | left; reflexivity].
      }
      {
        rewrite bool_decide_eq_false_2 by exact Hneq.
        destruct (IH Hin) as [ev [Hlookup Hev_in]].
        exists ev.
        split; [exact Hlookup | right; exact Hev_in].
      }
    }
  Qed.

  Lemma concrete_valid_fallback_vote_item
      (s : SlotT) (vote : FallbackVoteMessageT) (proposer : Validator) :
    fallback_vote_slot vote = s ->
    concrete_valid_fallback_vote
      validators sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot (fallback_vote_voter vote) vote = true ->
    In proposer (slot_proposers s) ->
    exists ev,
      lookup_evidence proposer (fallback_vote_evidence vote) = Some ev /\
      fallback_vote_evidence_valid
        validators sign_proposal_root sign_entry sign_fallback_entry
        s (fallback_vote_voter vote) proposer ev = true.
  Proof.
    intros Hslot Hvalid Hproposer.
    pose proof
      (concrete_valid_fallback_vote_facts
         (fallback_vote_voter vote) vote Hvalid)
      as [_Hmember [_Hvoter [_Hsignature [Hkeys Hitems]]]].
    rewrite Hslot in Hkeys.
    assert
      (Hin_key :
        In proposer
          (List.map fst (fallback_vote_evidence vote))).
    {
      rewrite Hkeys.
      exact Hproposer.
    }
    destruct
      (lookup_evidence_complete
         proposer (fallback_vote_evidence vote) Hin_key)
      as [ev [Hlookup Hev_in]].
    exists ev.
    split.
    {
      exact Hlookup.
    }
    {
      rewrite Forall_forall in Hitems.
      specialize (Hitems (proposer, ev) Hev_in).
      rewrite Hslot in Hitems.
      exact Hitems.
    }
  Qed.

  Definition fallback_vote_has_fast_for_proposer
      (proposer : Validator) (vote : FallbackVoteMessageT) : bool :=
    match lookup_evidence proposer (fallback_vote_evidence vote) with
    | Some (EvidenceFastQC _ _) => true
    | _ => false
    end.

  Lemma fallback_vote_fast_item
      (proposer : Validator) (vote : FallbackVoteMessageT) :
    fallback_vote_has_fast_for_proposer proposer vote = true ->
    exists entry cert,
      lookup_evidence proposer (fallback_vote_evidence vote) =
        Some (EvidenceFastQC entry cert).
  Proof.
    unfold fallback_vote_has_fast_for_proposer.
    destruct (lookup_evidence proposer (fallback_vote_evidence vote))
      as [ev |] eqn:Hlookup; try discriminate.
    destruct ev; try discriminate.
    intros _.
    eauto.
  Qed.

  Lemma concrete_valid_fallback_vote_signed_item
      (s : SlotT) (vote : FallbackVoteMessageT) (proposer : Validator) :
    fallback_vote_slot vote = s ->
    concrete_valid_fallback_vote
      validators sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot (fallback_vote_voter vote) vote = true ->
    In proposer (slot_proposers s) ->
    fallback_vote_has_fast_for_proposer proposer vote = false ->
    exists entry signature proposer_signature,
      lookup_evidence proposer (fallback_vote_evidence vote) =
        Some
          (EvidenceFallbackSigned
             entry (fallback_vote_voter vote) signature
             proposer_signature) /\
      entry_slot entry = s /\
      entry_proposer entry = proposer /\
      signature = sign_fallback_entry (fallback_vote_voter vote) entry /\
      (match entry_root entry, proposer_signature with
       | Some root, Some proposer_sig =>
           proposer_sig = sign_proposal_root proposer s root
       | None, None => True
       | _, _ => False
       end) /\
      fallback_signed_evidence_from_vote s proposer vote =
        Some
          (EvidenceFallbackSigned
             entry (fallback_vote_voter vote) signature
             proposer_signature).
  Proof.
    intros Hslot Hvalid Hproposer Hnot_fast.
    destruct
      (concrete_valid_fallback_vote_item
         vote proposer Hslot Hvalid Hproposer)
      as [ev [Hlookup Hev_valid]].
    unfold fallback_vote_has_fast_for_proposer in Hnot_fast.
    rewrite Hlookup in Hnot_fast.
    destruct ev as
      [entry cert
      |entry voter signature proposer_signature
      |entry cert
      |slot proposer' root1 signature1 root2 signature2];
      try discriminate.
    pose proof
      (fallback_vote_signed_evidence_valid_facts
         s (fallback_vote_voter vote) proposer
         entry voter signature proposer_signature Hev_valid)
      as [Hentry_slot
          [Hentry_proposer
            [Hvoter [Hsignature Hproposer_signature]]]].
    subst voter.
    exists entry, signature, proposer_signature.
    repeat split.
    {
      exact Hlookup.
    }
    {
      exact Hentry_slot.
    }
    {
      exact Hentry_proposer.
    }
    {
      exact Hsignature.
    }
    {
      exact Hproposer_signature.
    }
    {
      unfold fallback_signed_evidence_from_vote.
      rewrite Hlookup.
      rewrite bool_decide_eq_true_2.
      {
        reflexivity.
      }
      {
        split; [reflexivity |].
        unfold evidence_for_slot_proposer.
        simpl.
        apply bool_decide_eq_true_2.
        auto.
      }
    }
  Qed.

End McpFallbackConstructionProofs.
