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
      In (fallback_vote_voter vote) validators /\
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
    pose proof
      (concrete_valid_fallback_vote_facts
         (fallback_vote_voter vote) vote Hvalid)
      as [Hmember _].
    exists entry, signature, proposer_signature.
    repeat split.
    {
      exact Hmember.
    }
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

  Definition valid_fallback_signed_item
      (s : SlotT) (proposer : Validator)
      (vote : FallbackVoteMessageT) (ev : EvidenceT) : Prop :=
    exists entry signature proposer_signature,
      ev =
        EvidenceFallbackSigned
          entry (fallback_vote_voter vote) signature proposer_signature /\
      In (fallback_vote_voter vote) validators /\
      entry_slot entry = s /\
      entry_proposer entry = proposer /\
      signature = sign_fallback_entry (fallback_vote_voter vote) entry /\
      match entry_root entry, proposer_signature with
      | Some root, Some proposer_sig =>
          proposer_sig = sign_proposal_root proposer s root
      | None, None => True
      | _, _ => False
      end.

  Lemma fallback_signed_evidence_from_votes_relation
      (s : SlotT) (proposer : Validator)
      (votes : list FallbackVoteMessageT) :
    In proposer (slot_proposers s) ->
    Forall
      (fun vote =>
         fallback_vote_slot vote = s /\
         concrete_valid_fallback_vote
           validators sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot (fallback_vote_voter vote) vote = true /\
         fallback_vote_has_fast_for_proposer proposer vote = false)
      votes ->
    Forall2
      (valid_fallback_signed_item s proposer)
      votes
      (fallback_signed_evidence_from_votes_for_proposer s proposer votes).
  Proof.
    intros Hproposer Hvotes.
    induction Hvotes as [|vote votes Hvote Hvotes IH].
    {
      constructor.
    }
    {
      destruct Hvote as [Hslot [Hvalid Hnot_fast]].
      destruct
        (concrete_valid_fallback_vote_signed_item
           vote proposer Hslot Hvalid Hproposer Hnot_fast)
        as
          [entry
            [signature
              [proposer_signature
                [Hmember
                  [Hlookup
                    [Hentry_slot
                      [Hentry_proposer
                        [Hsignature
                          [Hproposer_signature Hextracted]]]]]]]]].
      simpl.
      rewrite Hextracted.
      constructor.
      {
        exists entry, signature, proposer_signature.
        repeat split; assumption.
      }
      {
        exact IH.
      }
    }
  Qed.

  Definition fallback_signed_voter
      (ev : EvidenceT) : option Validator :=
    match ev with
    | EvidenceFallbackSigned _ voter _ _ => Some voter
    | _ => None
    end.

  Lemma fallback_signed_evidence_voters
      (s : SlotT) (proposer : Validator)
      (votes : list FallbackVoteMessageT) (evidence : list EvidenceT) :
    Forall2
      (valid_fallback_signed_item s proposer)
      votes evidence ->
    List.map fallback_signed_voter evidence =
      List.map (fun vote => Some (fallback_vote_voter vote)) votes.
  Proof.
    intros Hrelation.
    induction Hrelation as [|vote ev votes evidence Hitem Hrelation IH].
    {
      reflexivity.
    }
    {
      destruct Hitem as
        [entry
          [signature
            [proposer_signature
              [-> _Hfacts]]]].
      simpl.
      f_equal.
      exact IH.
    }
  Qed.

  Lemma nodup_map_some {A : Type} (xs : list A) :
    List.NoDup xs ->
    List.NoDup (List.map (@Some A) xs).
  Proof.
    intros Hnodup.
    induction Hnodup as [|x xs Hnotin Hnodup IH].
    {
      constructor.
    }
    {
      simpl.
      constructor.
      {
        intros Hin.
        apply List.in_map_iff in Hin.
        destruct Hin as [y [Heq Hin]].
        inversion Heq; subst y.
        contradiction.
      }
      {
        exact IH.
      }
    }
  Qed.

  Lemma fallback_signed_evidence_voters_nodup
      (s : SlotT) (proposer : Validator)
      (votes : list FallbackVoteMessageT) (evidence : list EvidenceT) :
    Forall2
      (valid_fallback_signed_item s proposer)
      votes evidence ->
    List.NoDup (List.map fallback_vote_voter votes) ->
    List.NoDup (List.map fallback_signed_voter evidence).
  Proof.
    intros Hrelation Hnodup.
    rewrite (fallback_signed_evidence_voters Hrelation).
    rewrite <- List.map_map.
    apply nodup_map_some.
    exact Hnodup.
  Qed.

  Lemma fallback_matching_signed_entries_voter_in
      (entry : EntryT) (evidence : list EvidenceT) (voter : Validator) :
    In voter
      (List.map signed_entry_voter
         (fallback_matching_signed_entries entry evidence)) ->
    In (Some voter) (List.map fallback_signed_voter evidence).
  Proof.
    induction evidence as [|ev rest IH]; simpl.
    {
      contradiction.
    }
    destruct ev as
      [fast_entry fast_votes
      |fallback_entry fallback_voter signature proposer_signature
      |fallback_entry fallback_votes
      |slot proposer root1 signature1 root2 signature2];
      simpl.
    {
      intros Hin.
      right.
      exact (IH Hin).
    }
    {
      destruct
        (bool_decide (fallback_entry = entry)) eqn:Hmatches;
        simpl.
      {
        intros [<- | Hin].
        {
          left.
          reflexivity.
        }
        {
          right.
          exact (IH Hin).
        }
      }
      {
        intros Hin.
        right.
        exact (IH Hin).
      }
    }
    all:
      intros Hin;
      right;
      exact (IH Hin).
  Qed.

  Lemma fallback_matching_signed_entries_voters_nodup
      (entry : EntryT) (evidence : list EvidenceT) :
    List.NoDup (List.map fallback_signed_voter evidence) ->
    List.NoDup
      (List.map signed_entry_voter
         (fallback_matching_signed_entries entry evidence)).
  Proof.
    induction evidence as [|ev rest IH]; simpl.
    {
      constructor.
    }
    intros Hnodup.
    inversion Hnodup as [|head tail Hnotin Hrest]; subst.
    destruct ev as
      [fast_entry fast_votes
      |fallback_entry fallback_voter signature proposer_signature
      |fallback_entry fallback_votes
      |slot proposer root1 signature1 root2 signature2];
      simpl in Hnotin, Hrest |- *.
    {
      exact (IH Hrest).
    }
    {
      destruct
        (bool_decide (fallback_entry = entry)) eqn:Hmatches;
        simpl.
      {
        constructor.
        {
          intros Hin.
          apply Hnotin.
          exact
            (fallback_matching_signed_entries_voter_in
               entry rest fallback_voter Hin).
        }
        {
          exact (IH Hrest).
        }
      }
      {
        exact (IH Hrest).
      }
    }
    all:
      exact (IH Hrest).
  Qed.

  Lemma fallback_matching_signed_entries_valid
      (s : SlotT) (proposer : Validator)
      (votes : list FallbackVoteMessageT) (evidence : list EvidenceT)
      (entry : EntryT) :
    Forall2
      (valid_fallback_signed_item s proposer)
      votes evidence ->
    Forall
      (fun signed =>
         signed_entry_matches
           validators sign_fallback_entry entry signed = true)
      (fallback_matching_signed_entries entry evidence).
  Proof.
    intros Hrelation.
    induction Hrelation as
      [|vote ev votes evidence Hitem Hrelation IH].
    {
      constructor.
    }
    destruct Hitem as
      [candidate
        [signature
          [proposer_signature
            [-> [Hmember [_Hslot [_Hproposer [Hsignature _Hproposer_sig]]]]]]]].
    simpl.
    destruct (bool_decide (candidate = entry)) eqn:Hmatches.
    {
      apply bool_decide_eq_true_1 in Hmatches.
      subst candidate.
      constructor.
      {
        unfold signed_entry_matches.
        simpl.
        repeat rewrite andb_true_iff.
        repeat split.
        {
          apply validator_member_true_iff.
          exact Hmember.
        }
        {
          apply bool_decide_eq_true_2.
          reflexivity.
        }
        {
          apply bool_decide_eq_true_2.
          exact Hsignature.
        }
      }
      {
        exact IH.
      }
    }
    {
      exact IH.
    }
  Qed.

  Lemma signed_entry_voters_unique_of_nodup
      (cert : list (@SignedEntry Validator Root Sig)) :
    List.NoDup (List.map signed_entry_voter cert) ->
    signed_entry_voters_unique cert = true.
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
                (signed_entry_voter vote = signed_entry_voter other))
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
      exact (IH Hrest).
    }
  Qed.

  Lemma fallback_qc_evidence_valid_from_relation
      (s : SlotT) (proposer : Validator)
      (votes : list FallbackVoteMessageT) (evidence : list EvidenceT)
      (entry : EntryT) :
    Forall2
      (valid_fallback_signed_item s proposer)
      votes evidence ->
    List.NoDup (List.map fallback_vote_voter votes) ->
    entry_slot entry = s ->
    entry_proposer entry = proposer ->
    mcp_fallback_qc_size validators <=
      length (fallback_matching_signed_entries entry evidence) ->
    fallback_evidence_valid
      validators sign_proposal_root sign_entry sign_fallback_entry
      s proposer
      (EvidenceFallbackQC
         entry (fallback_matching_signed_entries entry evidence)) = true.
  Proof.
    intros Hrelation Hnodup Hslot Hproposer Hlength.
    unfold fallback_evidence_valid, fallback_qc_valid.
    apply andb_true_iff.
    split.
    {
      apply bool_decide_eq_true_2.
      auto.
    }
    {
      apply andb_true_iff.
      split.
      {
        apply andb_true_iff.
        split.
        {
          apply bool_decide_eq_true_2.
          exact Hlength.
        }
        {
          apply signed_entry_voters_unique_of_nodup.
          apply fallback_matching_signed_entries_voters_nodup.
          eapply fallback_signed_evidence_voters_nodup;
            eassumption.
        }
      }
      {
        rewrite List.forallb_forall.
        pose proof
          (fallback_matching_signed_entries_valid entry Hrelation)
          as Hvalid.
        rewrite Forall_forall in Hvalid.
        exact Hvalid.
      }
    }
  Qed.

  Lemma first_fallback_qc_from_signed_entries_complete
      (target : EntryT) (evidence : list EvidenceT) :
    (exists voter signature proposer_signature,
      In
        (EvidenceFallbackSigned
           target voter signature proposer_signature)
        evidence) ->
    mcp_fallback_qc_size validators <=
      length (fallback_matching_signed_entries target evidence) ->
    exists qc,
      first_fallback_qc_from_signed_entries validators evidence = Some qc.
  Proof.
    intros Hin Hlength.
    induction evidence as [|ev rest IH].
    {
      destruct Hin as [voter [signature [proposer_signature Hin]]].
      contradiction.
    }
    destruct ev as
      [fast_entry fast_votes
      |candidate voter signature proposer_signature
      |fallback_entry fallback_votes
      |slot proposer root1 signature1 root2 signature2].
    {
      simpl.
      apply IH;
      [ destruct Hin as [voter0 [signature0 [proposer_signature0 [Heq | Hin]]]];
        [ discriminate
        |];
        exists voter0, signature0, proposer_signature0;
        exact Hin
      | exact Hlength ].
    }
    {
      simpl.
      replace (bool_decide (candidate = candidate)) with true by
        (symmetry; apply bool_decide_eq_true_2; reflexivity).
    destruct
      (bool_decide
         (mcp_fallback_qc_size validators <=
          length
            (mkSignedEntry candidate voter signature ::
             fallback_matching_signed_entries candidate rest)))
      eqn:Hcandidate.
    {
      eexists.
      reflexivity.
    }
    {
      apply bool_decide_eq_false_1 in Hcandidate.
      assert (Hneq : candidate <> target).
      {
        intros Heq.
        subst candidate.
        apply Hcandidate.
        simpl in Hlength.
        replace (bool_decide (target = target)) with true in Hlength by
          (symmetry; apply bool_decide_eq_true_2; reflexivity).
        exact Hlength.
      }
      destruct Hin as
        [target_voter
          [target_signature
            [target_proposer_signature [Heq | Hin]]]].
      {
        inversion Heq; subst.
        contradiction.
      }
      {
        apply IH.
        {
          exists target_voter, target_signature, target_proposer_signature.
          exact Hin.
        }
        {
          simpl in Hlength.
          rewrite bool_decide_eq_false_2 in Hlength by exact Hneq.
          exact Hlength.
        }
      }
    }
    }
    {
      simpl.
      apply IH;
      [ destruct Hin as [voter0 [signature0 [proposer_signature0 [Heq | Hin]]]];
        [ discriminate
        |];
        exists voter0, signature0, proposer_signature0;
        exact Hin
      | exact Hlength ].
    }
    {
      simpl.
      apply IH;
      [ destruct Hin as [voter0 [signature0 [proposer_signature0 [Heq | Hin]]]];
        [ discriminate
        |];
        exists voter0, signature0, proposer_signature0;
        exact Hin
      | exact Hlength ].
    }
  Qed.

  Lemma first_fallback_qc_from_signed_entries_sound
      (s : SlotT) (proposer : Validator)
      (votes : list FallbackVoteMessageT) (evidence : list EvidenceT)
      (qc : EvidenceT) :
    Forall2
      (valid_fallback_signed_item s proposer)
      votes evidence ->
    List.NoDup (List.map fallback_vote_voter votes) ->
    first_fallback_qc_from_signed_entries validators evidence = Some qc ->
    fallback_evidence_valid
      validators sign_proposal_root sign_entry sign_fallback_entry
      s proposer qc = true.
  Proof.
    intros Hrelation Hnodup.
    induction Hrelation as
      [|vote ev votes evidence Hitem Hrelation IH].
    {
      discriminate.
    }
    destruct Hitem as
      [entry
        [signature
          [proposer_signature
            [-> [Hmember [Hslot [Hproposer [Hsignature Hproposer_sig]]]]]]]].
    simpl.
    replace (bool_decide (entry = entry)) with true by
      (symmetry; apply bool_decide_eq_true_2; reflexivity).
    destruct
      (bool_decide
         (mcp_fallback_qc_size validators <=
          length
            (mkSignedEntry
               entry (fallback_vote_voter vote) signature ::
             fallback_matching_signed_entries entry evidence)))
      eqn:Hlength.
    {
      intros Hqc.
      inversion Hqc; subst qc; clear Hqc.
      apply bool_decide_eq_true_1 in Hlength.
      assert
        (Hmatches :
          fallback_matching_signed_entries
            entry
            (EvidenceFallbackSigned
               entry (fallback_vote_voter vote)
               signature proposer_signature :: evidence) =
          mkSignedEntry entry (fallback_vote_voter vote) signature ::
          fallback_matching_signed_entries entry evidence).
      {
        simpl.
        rewrite bool_decide_eq_true_2 by reflexivity.
        reflexivity.
      }
      rewrite <- Hmatches in Hlength |- *.
      eapply fallback_qc_evidence_valid_from_relation.
      {
        constructor.
        {
          exists entry, signature, proposer_signature.
          repeat split; assumption.
        }
        {
          exact Hrelation.
        }
      }
      {
        exact Hnodup.
      }
      {
        exact Hslot.
      }
      {
        exact Hproposer.
      }
      {
        exact Hlength.
      }
    }
    {
      intros Hqc.
      apply IH.
      {
        inversion Hnodup.
        assumption.
      }
      {
        exact Hqc.
      }
    }
  Qed.

  Definition valid_fallback_signed_evidence
      (s : SlotT) (proposer : Validator) (ev : EvidenceT) : Prop :=
    exists entry voter signature proposer_signature,
      ev =
        EvidenceFallbackSigned
          entry voter signature proposer_signature /\
      entry_slot entry = s /\
      entry_proposer entry = proposer /\
      signature = sign_fallback_entry voter entry /\
      match entry_root entry, proposer_signature with
      | Some root, Some proposer_sig =>
          proposer_sig = sign_proposal_root proposer s root
      | None, None => True
      | _, _ => False
      end.

  Lemma fallback_signed_relation_valid
      (s : SlotT) (proposer : Validator)
      (votes : list FallbackVoteMessageT) (evidence : list EvidenceT) :
    Forall2
      (valid_fallback_signed_item s proposer)
      votes evidence ->
    Forall (valid_fallback_signed_evidence s proposer) evidence.
  Proof.
    intros Hrelation.
    induction Hrelation as
      [|vote ev votes evidence Hitem Hrelation IH].
    {
      constructor.
    }
    {
      constructor.
      {
        destruct Hitem as
          [entry
            [signature
              [proposer_signature
                [-> [_Hmember [Hslot [Hproposer [Hsignature Hroot]]]]]]]].
        exists entry, (fallback_vote_voter vote), signature,
          proposer_signature.
        repeat split; assumption.
      }
      {
        exact IH.
      }
    }
  Qed.

  Definition fallback_signed_positive_root
      (ev : EvidenceT) : option Root :=
    match ev with
    | EvidenceFallbackSigned entry _ _ (Some _) => entry_root entry
    | _ => None
    end.

  Lemma conflicting_fallback_positive_sound
      (s : SlotT) (proposer : Validator)
      (first : EvidenceT) (rest : list EvidenceT) (equiv : EvidenceT) :
    valid_fallback_signed_evidence s proposer first ->
    Forall (valid_fallback_signed_evidence s proposer) rest ->
    conflicting_fallback_positive first rest = Some equiv ->
    fallback_evidence_valid
      validators sign_proposal_root sign_entry sign_fallback_entry
      s proposer equiv = true.
  Proof.
    intros Hfirst Hrest.
    destruct Hfirst as
      [entry1
        [voter1
          [signature1
            [proposer_signature1
              [-> [Hslot1 [Hproposer1 [Hsignature1 Hroot1]]]]]]]].
    destruct (entry_root entry1) as [root1 |] eqn:Hentry_root1.
    {
      destruct proposer_signature1 as [proposer_sig1 |].
      {
        simpl in Hroot1.
        induction Hrest as [|ev2 rest Hsecond Hrest IH].
        {
          intros Hresult.
          cbn [conflicting_fallback_positive] in Hresult.
          rewrite Hentry_root1 in Hresult.
          discriminate.
        }
        destruct Hsecond as
          [entry2
            [voter2
              [signature2
                [proposer_signature2
                  [-> [Hslot2 [Hproposer2 [Hsignature2 Hroot2]]]]]]]].
        destruct (entry_root entry2) as [root2 |] eqn:Hentry_root2;
          destruct proposer_signature2 as [proposer_sig2 |];
          try contradiction;
          simpl.
        {
          destruct
            (bool_decide
               (entry_slot entry1 = entry_slot entry2 /\
                entry_proposer entry1 = entry_proposer entry2 /\
                root1 <> root2))
            eqn:Hconflict.
          {
            intros Hresult.
            rewrite Hentry_root1, Hentry_root2, Hconflict in Hresult.
            inversion Hresult; subst equiv; clear Hresult.
            apply bool_decide_eq_true_1 in Hconflict.
            destruct Hconflict as
              [_Hsame_slot [_Hsame_proposer Hroots_neq]].
            unfold fallback_evidence_valid.
            simpl.
            apply bool_decide_eq_true_2.
            repeat split.
            {
              exact Hslot1.
            }
            {
              exact Hproposer1.
            }
            {
              exact Hroots_neq.
            }
            {
              exact Hroot1.
            }
            {
              exact Hroot2.
            }
          }
          {
            intros Hresult.
            rewrite Hentry_root1, Hentry_root2, Hconflict in Hresult.
            exact (IH Hresult).
          }
        }
        {
          intros Hresult.
          rewrite Hentry_root1 in Hresult.
          exact (IH Hresult).
        }
      }
      {
        contradiction.
      }
    }
    {
      destruct proposer_signature1.
      {
        contradiction.
      }
      {
        intros Hresult.
        destruct rest as [|ev2 rest].
        {
          simpl in Hresult.
          discriminate.
        }
        {
          simpl in Hresult.
          discriminate.
        }
      }
    }
  Qed.

  Lemma first_equiv_cert_from_signed_entries_sound
      (s : SlotT) (proposer : Validator)
      (evidence : list EvidenceT) (equiv : EvidenceT) :
    Forall (valid_fallback_signed_evidence s proposer) evidence ->
    first_equiv_cert_from_signed_entries evidence = Some equiv ->
    fallback_evidence_valid
      validators sign_proposal_root sign_entry sign_fallback_entry
      s proposer equiv = true.
  Proof.
    intros Hvalid.
    induction Hvalid as [|ev rest Hev Hrest IH].
    {
      discriminate.
    }
    simpl.
    destruct (conflicting_fallback_positive ev rest)
      as [candidate |] eqn:Hconflict.
    {
      intros Hresult.
      inversion Hresult; subst candidate.
      eapply conflicting_fallback_positive_sound; eauto.
    }
    {
      exact IH.
    }
  Qed.

  Lemma conflicting_fallback_positive_none_roots_equal
      (s : SlotT) (proposer : Validator)
      (first : EvidenceT) (rest : list EvidenceT) (root1 : Root) :
    valid_fallback_signed_evidence s proposer first ->
    Forall (valid_fallback_signed_evidence s proposer) rest ->
    fallback_signed_positive_root first = Some root1 ->
    conflicting_fallback_positive first rest = None ->
    forall second root2,
      In second rest ->
      fallback_signed_positive_root second = Some root2 ->
      root1 = root2.
  Proof.
    intros Hfirst Hrest Hfirst_root Hnone.
    destruct Hfirst as
      [entry1
        [voter1
          [signature1
            [proposer_signature1
              [-> [Hslot1 [Hproposer1 [Hsignature1 Hroot1_valid]]]]]]]].
    destruct proposer_signature1 as [proposer_sig1 |];
      simpl in Hfirst_root; try discriminate.
    destruct (entry_root entry1) as [first_root |] eqn:Hentry_root1;
      inversion Hfirst_root; subst first_root; clear Hfirst_root.
    simpl in Hroot1_valid.
    induction Hrest as [|ev2 rest Hsecond Hrest IH].
    {
      contradiction.
    }
    destruct Hsecond as
      [entry2
        [voter2
          [signature2
            [proposer_signature2
              [-> [Hslot2 [Hproposer2 [Hsignature2 Hroot2_valid]]]]]]]].
    destruct proposer_signature2 as [proposer_sig2 |].
    {
      destruct (entry_root entry2) as [head_root |] eqn:Hentry_root2.
      {
        simpl in Hnone.
        rewrite Hentry_root1, Hentry_root2 in Hnone.
        destruct
          (bool_decide
             (entry_slot entry1 = entry_slot entry2 /\
              entry_proposer entry1 = entry_proposer entry2 /\
              root1 <> head_root))
          eqn:Hconflict.
        {
          discriminate.
        }
        {
          apply bool_decide_eq_false_1 in Hconflict.
          intros second root2 [Heq | Hin] Hsecond_root.
          {
            subst second.
            simpl in Hsecond_root.
            rewrite Hentry_root2 in Hsecond_root.
            inversion Hsecond_root; subst root2.
            destruct (decide (root1 = head_root)) as [Heq | Hneq].
            {
              exact Heq.
            }
            {
              exfalso.
              apply Hconflict.
              repeat split.
              {
                rewrite Hslot1, Hslot2.
                reflexivity.
              }
              {
                rewrite Hproposer1, Hproposer2.
                reflexivity.
              }
              {
                exact Hneq.
              }
            }
          }
          {
            eapply IH; eauto.
          }
        }
      }
      {
        contradiction.
      }
    }
    {
      destruct (entry_root entry2); try contradiction.
      simpl in Hnone.
      rewrite Hentry_root1 in Hnone.
      intros second root2 [Heq | Hin] Hsecond_root.
      {
        subst second.
        simpl in Hsecond_root.
        discriminate.
      }
      {
        eapply IH; eauto.
      }
    }
  Qed.

  Lemma first_equiv_cert_none_roots_equal
      (s : SlotT) (proposer : Validator) (evidence : list EvidenceT) :
    Forall (valid_fallback_signed_evidence s proposer) evidence ->
    first_equiv_cert_from_signed_entries evidence = None ->
    forall first second root1 root2,
      In first evidence ->
      In second evidence ->
      fallback_signed_positive_root first = Some root1 ->
      fallback_signed_positive_root second = Some root2 ->
      root1 = root2.
  Proof.
    intros Hvalid.
    induction Hvalid as [|ev rest Hev Hrest IH].
    {
      contradiction.
    }
    simpl.
    destruct (conflicting_fallback_positive ev rest)
      as [candidate |] eqn:Hconflict; try discriminate.
    intros Hnone first second root1 root2
      [Hfirst | Hfirst] [Hsecond | Hsecond]
      Hfirst_root Hsecond_root.
    {
      subst first second.
      congruence.
    }
    {
      subst first.
      exact
        (conflicting_fallback_positive_none_roots_equal
           Hev Hrest Hfirst_root Hconflict
           second Hsecond Hsecond_root).
    }
    {
      subst second.
      symmetry.
      exact
        (conflicting_fallback_positive_none_roots_equal
           Hev Hrest Hsecond_root Hconflict
           first Hfirst Hfirst_root).
    }
    {
      exact
        (IH Hnone first second root1 root2
           Hfirst Hsecond Hfirst_root Hsecond_root).
    }
  Qed.

  Definition fallback_signed_is_negative (ev : EvidenceT) : bool :=
    match ev with
    | EvidenceFallbackSigned entry _ _ _ =>
        bool_decide (entry_root entry = None)
    | _ => false
    end.

  Lemma filter_bool_partition_length {A : Type}
      (f : A -> bool) (xs : list A) :
    length (List.filter f xs) +
    length (List.filter (fun x => negb (f x)) xs) =
    length xs.
  Proof.
    induction xs as [|x xs IH]; simpl.
    {
      reflexivity.
    }
    destruct (f x); simpl; lia.
  Qed.

  Lemma fallback_quorum_two_way_count (left right : nat) :
    mcp_quorum_size validators <= left + right ->
    mcp_fallback_qc_size validators <= left \/
    mcp_fallback_qc_size validators <= right.
  Proof.
    unfold mcp_quorum_size, mcp_fallback_qc_size.
    intros Hquorum.
    pose proof (Nat.div_mod (length validators) 3) as Hdiv.
    pose proof (Nat.div_mod (2 * length validators) 3) as Hdiv2.
    assert (Hthree_nonzero : 3 <> 0) by lia.
    specialize (Hdiv Hthree_nonzero).
    specialize (Hdiv2 Hthree_nonzero).
    pose proof
      (Nat.mod_upper_bound (length validators) 3 Hthree_nonzero)
      as Hmod.
    pose proof
      (Nat.mod_upper_bound (2 * length validators) 3 Hthree_nonzero)
      as Hmod2.
    lia.
  Qed.

  Lemma fallback_filter_matching_length
      (s : SlotT) (proposer : Validator)
      (predicate : EvidenceT -> bool)
      (target : EntryT) (evidence : list EvidenceT) :
    Forall (valid_fallback_signed_evidence s proposer) evidence ->
    (forall ev,
      In ev evidence ->
      predicate ev = true ->
      exists voter signature proposer_signature,
        ev =
          EvidenceFallbackSigned
            target voter signature proposer_signature) ->
    length (List.filter predicate evidence) <=
      length (fallback_matching_signed_entries target evidence).
  Proof.
    intros Hvalid.
    induction Hvalid as [|ev rest Hev Hrest IH].
    {
      simpl.
      lia.
    }
    intros Hmatching.
    assert
      (Hmatching_rest :
        forall candidate,
          In candidate rest ->
          predicate candidate = true ->
          exists voter signature proposer_signature,
            candidate =
              EvidenceFallbackSigned
                target voter signature proposer_signature).
    {
      intros candidate Hin Hpredicate.
      apply Hmatching; [right; exact Hin | exact Hpredicate].
    }
    specialize (IH Hmatching_rest).
    destruct Hev as
      [entry
        [voter
          [signature
            [proposer_signature
              [-> _Hfacts]]]]].
    simpl.
    destruct
      (predicate
         (EvidenceFallbackSigned
            entry voter signature proposer_signature))
      eqn:Hpredicate.
    {
      destruct
        (Hmatching
           (EvidenceFallbackSigned
              entry voter signature proposer_signature)
           (or_introl eq_refl) Hpredicate)
        as
          [target_voter
            [target_signature
              [target_proposer_signature Heq]]].
      inversion Heq; subst entry.
      replace (bool_decide (target = target)) with true by
        (symmetry; apply bool_decide_eq_true_2; reflexivity).
      simpl.
      lia.
    }
    {
      destruct (bool_decide (entry = target)); simpl; lia.
    }
  Qed.

  Lemma valid_negative_fallback_signed_evidence
      (s : SlotT) (proposer : Validator) (ev : EvidenceT) :
    valid_fallback_signed_evidence s proposer ev ->
    fallback_signed_is_negative ev = true ->
    exists voter signature,
      ev =
        EvidenceFallbackSigned
          (mkEntry s proposer None) voter signature None.
  Proof.
    intros Hvalid Hnegative.
    destruct Hvalid as
      [entry
        [voter
          [signature
            [proposer_signature
              [-> [Hslot [Hproposer [Hsignature Hroot]]]]]]]].
    unfold fallback_signed_is_negative in Hnegative.
    apply bool_decide_eq_true_1 in Hnegative.
    destruct (entry_root entry) as [root |] eqn:Hentry_root.
    {
      discriminate.
    }
    destruct proposer_signature as [proposer_sig |].
    {
      contradiction.
    }
    exists voter, signature.
    assert (Hentry : entry = mkEntry s proposer None).
    {
      destruct entry as [entry_slot0 entry_proposer0 entry_root0].
      simpl in Hslot, Hproposer, Hentry_root |- *.
      subst.
      reflexivity.
    }
    subst entry.
    reflexivity.
  Qed.

  Lemma valid_positive_fallback_signed_evidence
      (s : SlotT) (proposer : Validator) (ev : EvidenceT) :
    valid_fallback_signed_evidence s proposer ev ->
    negb (fallback_signed_is_negative ev) = true ->
    exists root voter signature proposer_signature,
      ev =
        EvidenceFallbackSigned
          (mkEntry s proposer (Some root))
          voter signature (Some proposer_signature) /\
      fallback_signed_positive_root ev = Some root.
  Proof.
    intros Hvalid Hpositive.
    destruct Hvalid as
      [entry
        [voter
          [signature
            [proposer_signature
              [-> [Hslot [Hproposer [Hsignature Hroot]]]]]]]].
    unfold fallback_signed_is_negative in Hpositive.
    destruct (entry_root entry) as [root |] eqn:Hentry_root.
    {
      destruct proposer_signature as [proposer_sig |].
      {
        exists root, voter, signature, proposer_sig.
        assert (Hentry : entry = mkEntry s proposer (Some root)).
        {
          destruct entry as [entry_slot0 entry_proposer0 entry_root0].
          simpl in Hslot, Hproposer, Hentry_root |- *.
          subst.
          reflexivity.
        }
        subst entry.
        split.
        {
          reflexivity.
        }
        {
          simpl.
          reflexivity.
        }
      }
      {
        contradiction.
      }
    }
    {
      rewrite bool_decide_eq_true_2 in Hpositive by reflexivity.
      discriminate.
    }
  Qed.

  Lemma fallback_certified_evidence_from_valid_votes
      (s : SlotT) (proposer : Validator)
      (votes : list FallbackVoteMessageT) :
    mcp_quorum_size validators <= length votes ->
    List.NoDup (List.map fallback_vote_voter votes) ->
    Forall
      (fun vote =>
         fallback_vote_slot vote = s /\
         concrete_valid_fallback_vote
           validators sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot (fallback_vote_voter vote) vote = true)
      votes ->
    In proposer (slot_proposers s) ->
    Forall
      (fun vote =>
         fallback_vote_has_fast_for_proposer proposer vote = false)
      votes ->
    exists certified,
      fallback_certified_evidence_from_signed_entries
        validators
        (fallback_signed_evidence_from_votes_for_proposer
           s proposer votes) =
        Some certified /\
      fallback_evidence_valid
        validators sign_proposal_root sign_entry sign_fallback_entry
        s proposer certified = true.
  Proof.
    intros Hquorum Hnodup Hvalid_votes Hproposer Hno_fast.
    assert
      (Hcombined :
        Forall
          (fun vote =>
             fallback_vote_slot vote = s /\
             concrete_valid_fallback_vote
               validators sign_proposal_root sign_entry sign_fallback_entry
               sign_fallback_slot (fallback_vote_voter vote) vote = true /\
             fallback_vote_has_fast_for_proposer proposer vote = false)
          votes).
    {
      rewrite Forall_forall in Hvalid_votes, Hno_fast |- *.
      intros vote Hin.
      destruct (Hvalid_votes vote Hin) as [Hslot Hvalid].
      repeat split.
      {
        exact Hslot.
      }
      {
        exact Hvalid.
      }
      {
        exact (Hno_fast vote Hin).
      }
    }
    set
      (evidence :=
        fallback_signed_evidence_from_votes_for_proposer
          s proposer votes).
    change
      (exists certified,
        fallback_certified_evidence_from_signed_entries
          validators evidence = Some certified /\
        fallback_evidence_valid
          validators sign_proposal_root sign_entry sign_fallback_entry
          s proposer certified = true).
    assert
      (Hrelation :
        Forall2
          (valid_fallback_signed_item s proposer)
          votes evidence).
    {
      unfold evidence.
      apply fallback_signed_evidence_from_votes_relation;
        assumption.
    }
    pose proof (fallback_signed_relation_valid Hrelation)
      as Hvalid_evidence.
    assert (Hlength : length evidence = length votes).
    {
      symmetry.
      exact (Forall2_length Hrelation).
    }
    unfold fallback_certified_evidence_from_signed_entries.
    destruct (first_equiv_cert_from_signed_entries evidence)
      as [equiv |] eqn:Hequiv.
    {
      exists equiv.
      split.
      {
        reflexivity.
      }
      {
        eapply first_equiv_cert_from_signed_entries_sound;
          eassumption.
      }
    }
    assert
      (Htwo_way :
        mcp_fallback_qc_size validators <=
          length (List.filter fallback_signed_is_negative evidence) \/
        mcp_fallback_qc_size validators <=
          length
            (List.filter
               (fun ev => negb (fallback_signed_is_negative ev))
               evidence)).
    {
      apply fallback_quorum_two_way_count.
      rewrite filter_bool_partition_length.
      eapply Nat.le_trans.
      {
        exact Hquorum.
      }
      {
        exact
          (eq_ind_r
             (fun n => length votes <= n)
             (Nat.le_refl (length votes))
             Hlength).
      }
    }
    destruct Htwo_way as [Hnegative_count | Hpositive_count].
    {
      destruct
        (List.filter fallback_signed_is_negative evidence)
        as [|target rest] eqn:Hfiltered.
      {
        simpl in Hnegative_count.
        unfold mcp_fallback_qc_size in Hnegative_count.
        lia.
      }
      assert
        (Htarget_filter :
          In target
            (List.filter fallback_signed_is_negative evidence)).
      {
        rewrite Hfiltered.
        left.
        reflexivity.
      }
      apply List.filter_In in Htarget_filter.
      destruct Htarget_filter as [Htarget_in Htarget_negative].
      pose proof Hvalid_evidence as Hvalid_target.
      rewrite Forall_forall in Hvalid_target.
      specialize (Hvalid_target target Htarget_in).
      destruct
        (valid_negative_fallback_signed_evidence
           Hvalid_target Htarget_negative)
        as [target_voter [target_signature Htarget]].
      subst target.
      assert
        (Hall_match :
          forall candidate,
            In candidate evidence ->
            fallback_signed_is_negative candidate = true ->
            exists voter signature proposer_signature,
              candidate =
                EvidenceFallbackSigned
                  (mkEntry s proposer None)
                  voter signature proposer_signature).
      {
        intros candidate Hin Hnegative.
        pose proof Hvalid_evidence as Hvalid_candidate.
        rewrite Forall_forall in Hvalid_candidate.
        specialize (Hvalid_candidate candidate Hin).
        destruct
          (valid_negative_fallback_signed_evidence
             Hvalid_candidate Hnegative)
          as [voter [signature Hcandidate]].
        exists voter, signature, None.
        exact Hcandidate.
      }
      pose proof
        (fallback_filter_matching_length
           fallback_signed_is_negative
           Hvalid_evidence Hall_match)
        as Hmatching_length.
      rewrite Hfiltered in Hmatching_length.
      assert
        (Hqc_length :
          mcp_fallback_qc_size validators <=
          length
            (fallback_matching_signed_entries
               (mkEntry s proposer None) evidence))
        by lia.
      destruct
        (first_fallback_qc_from_signed_entries_complete
           (mkEntry s proposer None) evidence)
        as [qc Hqc].
      {
        exists target_voter, target_signature, None.
        exact Htarget_in.
      }
      {
        exact Hqc_length.
      }
      exists qc.
      split.
      {
        rewrite Hqc.
        reflexivity.
      }
      {
        eapply first_fallback_qc_from_signed_entries_sound;
          eassumption.
      }
    }
    {
      destruct
        (List.filter
           (fun ev => negb (fallback_signed_is_negative ev))
           evidence)
        as [|target rest] eqn:Hfiltered.
      {
        simpl in Hpositive_count.
        unfold mcp_fallback_qc_size in Hpositive_count.
        lia.
      }
      assert
        (Htarget_filter :
          In target
            (List.filter
               (fun ev => negb (fallback_signed_is_negative ev))
               evidence)).
      {
        rewrite Hfiltered.
        left.
        reflexivity.
      }
      apply List.filter_In in Htarget_filter.
      destruct Htarget_filter as [Htarget_in Htarget_positive].
      pose proof Hvalid_evidence as Hvalid_target.
      rewrite Forall_forall in Hvalid_target.
      specialize (Hvalid_target target Htarget_in).
      destruct
        (valid_positive_fallback_signed_evidence
           Hvalid_target Htarget_positive)
        as
          [target_root
            [target_voter
              [target_signature
                [target_proposer_signature
                  [Htarget Htarget_root]]]]].
      subst target.
      assert
        (Hall_match :
          forall candidate,
            In candidate evidence ->
            negb (fallback_signed_is_negative candidate) = true ->
            exists voter signature proposer_signature,
              candidate =
                EvidenceFallbackSigned
                  (mkEntry s proposer (Some target_root))
                  voter signature proposer_signature).
      {
        intros candidate Hin Hpositive.
        pose proof Hvalid_evidence as Hvalid_candidate.
        rewrite Forall_forall in Hvalid_candidate.
        specialize (Hvalid_candidate candidate Hin).
        destruct
          (valid_positive_fallback_signed_evidence
             Hvalid_candidate Hpositive)
          as
            [candidate_root
              [voter
                [signature
                  [proposer_signature
                    [Hcandidate Hcandidate_root]]]]].
        assert (Hroots : target_root = candidate_root).
        {
          exact
            (first_equiv_cert_none_roots_equal
               Hvalid_evidence Hequiv _ candidate
               Htarget_in Hin Htarget_root Hcandidate_root).
        }
        subst candidate_root.
        exists voter, signature, (Some proposer_signature).
        exact Hcandidate.
      }
      pose proof
        (fallback_filter_matching_length
           (fun ev => negb (fallback_signed_is_negative ev))
           Hvalid_evidence Hall_match)
        as Hmatching_length.
      rewrite Hfiltered in Hmatching_length.
      assert
        (Hqc_length :
          mcp_fallback_qc_size validators <=
          length
            (fallback_matching_signed_entries
               (mkEntry s proposer (Some target_root)) evidence))
        by lia.
      destruct
        (first_fallback_qc_from_signed_entries_complete
           (mkEntry s proposer (Some target_root)) evidence)
        as [qc Hqc].
      {
        exists target_voter, target_signature,
          (Some target_proposer_signature).
        exact Htarget_in.
      }
      {
        exact Hqc_length.
      }
      exists qc.
      split.
      {
        rewrite Hqc.
        reflexivity.
      }
      {
        eapply first_fallback_qc_from_signed_entries_sound;
          eassumption.
      }
    }
  Qed.

  Definition fallback_harvested_valid
      (s : SlotT) (evidence : list (Validator * EvidenceT)) : Prop :=
    forall proposer ev,
      lookup_evidence proposer evidence = Some ev ->
      fast_evidence_valid
        validators sign_entry
        s proposer ev = true.

  Definition fallback_harvested_contains
      (proposer : Validator)
      (evidence : list (Validator * EvidenceT)) : Prop :=
    exists ev,
      lookup_evidence proposer evidence = Some ev.

  Definition fallback_harvestable_item_valid
      (s : SlotT) (item : Validator * EvidenceT) : Prop :=
    match snd item with
    | EvidenceFastQC _ _ =>
        fast_evidence_valid
          validators sign_entry
          s (fst item) (snd item) = true
    | _ => True
    end.

  Lemma fast_evidence_valid_for_slot_proposer
      (s : SlotT) (proposer : Validator) (ev : EvidenceT) :
    fast_evidence_valid
      validators sign_entry s proposer ev = true ->
    evidence_for_slot_proposer s proposer ev = true.
  Proof.
    destruct ev; try discriminate.
    simpl.
    intros Hvalid.
    apply andb_true_iff in Hvalid.
    exact (proj1 Hvalid).
  Qed.

  Lemma lookup_evidence_in
      (proposer : Validator) (ev : EvidenceT)
      (evidence : list (Validator * EvidenceT)) :
    lookup_evidence proposer evidence = Some ev ->
    In (proposer, ev) evidence.
  Proof.
    induction evidence as [|[candidate candidate_ev] rest IH]; simpl.
    {
      discriminate.
    }
    destruct (bool_decide (candidate = proposer)) eqn:Heq.
    {
      apply bool_decide_eq_true_1 in Heq.
      subst candidate.
      intros Hlookup.
      inversion Hlookup; subst candidate_ev.
      left.
      reflexivity.
    }
    {
      intros Hlookup.
      right.
      exact (IH Hlookup).
    }
  Qed.

  Lemma fallback_harvested_valid_nil (s : SlotT) :
    fallback_harvested_valid s [].
  Proof.
    intros proposer ev Hlookup.
    discriminate.
  Qed.

  Lemma fallback_harvested_valid_insert_fast
      (s : SlotT) (proposer : Validator) (ev : EvidenceT)
      (evidence : list (Validator * EvidenceT)) :
    fallback_harvested_valid s evidence ->
    fast_evidence_valid
      validators sign_entry s proposer ev = true ->
    fallback_harvested_valid
      s (insert_evidence s (proposer, ev) evidence).
  Proof.
    intros Hvalid Hev_valid candidate found Hlookup.
    unfold insert_evidence in Hlookup.
    rewrite
      (fast_evidence_valid_for_slot_proposer s proposer ev Hev_valid)
      in Hlookup.
    destruct (lookup_evidence proposer evidence) as [old |] eqn:Hold.
    {
      destruct (bool_decide (evidence_rank old < evidence_rank ev));
        [ | exact (Hvalid candidate found Hlookup) ].
      simpl in Hlookup.
      destruct (bool_decide (proposer = candidate)) eqn:Heq.
      {
        apply bool_decide_eq_true_1 in Heq.
        subst candidate.
        inversion Hlookup; subst found.
        exact Hev_valid.
      }
      {
        exact (Hvalid candidate found Hlookup).
      }
    }
    {
      simpl in Hlookup.
      destruct (bool_decide (proposer = candidate)) eqn:Heq.
      {
        apply bool_decide_eq_true_1 in Heq.
        subst candidate.
        inversion Hlookup; subst found.
        exact Hev_valid.
      }
      {
        exact (Hvalid candidate found Hlookup).
      }
    }
  Qed.

  Lemma fallback_harvested_contains_insert_fast
      (s : SlotT) (proposer : Validator) (ev : EvidenceT)
      (evidence : list (Validator * EvidenceT)) :
    fast_evidence_valid
      validators sign_entry s proposer ev = true ->
    fallback_harvested_contains
      proposer (insert_evidence s (proposer, ev) evidence).
  Proof.
    intros Hev_valid.
    unfold fallback_harvested_contains, insert_evidence.
    rewrite
      (fast_evidence_valid_for_slot_proposer s proposer ev Hev_valid).
    destruct (lookup_evidence proposer evidence) as [old |] eqn:Hold.
    {
      destruct (bool_decide (evidence_rank old < evidence_rank ev)).
      {
        exists ev.
        simpl.
        rewrite bool_decide_eq_true_2 by reflexivity.
        reflexivity.
      }
      {
        exists old.
        exact Hold.
      }
    }
    {
      exists ev.
      simpl.
      rewrite bool_decide_eq_true_2 by reflexivity.
      reflexivity.
    }
  Qed.

  Lemma fallback_harvested_contains_insert_fast_preserved
      (s : SlotT) (item_proposer proposer : Validator)
      (item_ev : EvidenceT)
      (evidence : list (Validator * EvidenceT)) :
    fast_evidence_valid
      validators sign_entry
      s item_proposer item_ev = true ->
    fallback_harvested_contains proposer evidence ->
    fallback_harvested_contains
      proposer (insert_evidence s (item_proposer, item_ev) evidence).
  Proof.
    intros Hitem_valid [old Hold].
    unfold insert_evidence.
    rewrite
      (fast_evidence_valid_for_slot_proposer
         s item_proposer item_ev Hitem_valid).
    destruct (lookup_evidence item_proposer evidence) as [found |]
      eqn:Hfound.
    {
      destruct (bool_decide (evidence_rank found < evidence_rank item_ev)).
      {
        destruct (decide (item_proposer = proposer)) as [-> | Hneq].
        {
          exists item_ev.
          simpl.
          rewrite bool_decide_eq_true_2 by reflexivity.
          reflexivity.
        }
        {
          exists old.
          simpl.
          rewrite bool_decide_eq_false_2 by congruence.
          exact Hold.
        }
      }
      {
        exists old.
        exact Hold.
      }
    }
    {
      destruct (decide (item_proposer = proposer)) as [-> | Hneq].
      {
        exists item_ev.
        simpl.
        rewrite bool_decide_eq_true_2 by reflexivity.
        reflexivity.
      }
      {
        exists old.
        simpl.
        rewrite bool_decide_eq_false_2 by congruence.
        exact Hold.
      }
    }
  Qed.

  Lemma fallback_harvested_valid_insert_item
      (s : SlotT) (item : Validator * EvidenceT)
      (evidence : list (Validator * EvidenceT)) :
    fallback_harvested_valid s evidence ->
    fallback_harvestable_item_valid s item ->
    fallback_harvested_valid
      s (insert_fallback_harvested_evidence s item evidence).
  Proof.
    destruct item as [proposer ev].
    destruct ev;
      cbn [fallback_harvestable_item_valid
             insert_fallback_harvested_evidence snd fst];
      intros Hvalid Hitem_valid;
      try exact Hvalid.
    eapply fallback_harvested_valid_insert_fast; eauto.
  Qed.

  Lemma fallback_harvested_contains_insert_item_preserved
      (s : SlotT) (item : Validator * EvidenceT)
      (proposer : Validator)
      (evidence : list (Validator * EvidenceT)) :
    fallback_harvestable_item_valid s item ->
    fallback_harvested_contains proposer evidence ->
    fallback_harvested_contains proposer
      (insert_fallback_harvested_evidence s item evidence).
  Proof.
    destruct item as [item_proposer item_ev].
    destruct item_ev;
      cbn [fallback_harvestable_item_valid
             insert_fallback_harvested_evidence snd fst];
      intros Hitem_valid Hcontains;
      try exact Hcontains.
    eapply fallback_harvested_contains_insert_fast_preserved; eauto.
  Qed.

  Lemma fallback_harvested_valid_merge
      (s : SlotT) (items : list (Validator * EvidenceT))
      (evidence : list (Validator * EvidenceT)) :
    Forall (fallback_harvestable_item_valid s) items ->
    fallback_harvested_valid s evidence ->
    fallback_harvested_valid
      s (merge_fallback_harvested_evidence s items evidence).
  Proof.
    intros Hitems.
    revert evidence.
    induction Hitems as [|item rest Hitem Hrest IH];
      intros evidence Hvalid.
    {
      exact Hvalid.
    }
    {
      simpl.
      apply IH.
      eapply fallback_harvested_valid_insert_item; eauto.
    }
  Qed.

  Lemma fallback_harvested_contains_merge_preserved
      (s : SlotT) (items : list (Validator * EvidenceT))
      (proposer : Validator)
      (evidence : list (Validator * EvidenceT)) :
    Forall (fallback_harvestable_item_valid s) items ->
    fallback_harvested_contains proposer evidence ->
    fallback_harvested_contains proposer
      (merge_fallback_harvested_evidence s items evidence).
  Proof.
    intros Hitems.
    revert evidence.
    induction Hitems as [|item rest Hitem Hrest IH];
      intros evidence Hcontains.
    {
      exact Hcontains.
    }
    {
      simpl.
      apply IH.
      eapply fallback_harvested_contains_insert_item_preserved; eauto.
    }
  Qed.

  Lemma fallback_harvested_contains_fast_item
      (s : SlotT) (items : list (Validator * EvidenceT))
      (proposer : Validator) (entry : EntryT)
      (cert : list (@SignedEntry Validator Root Sig))
      (evidence : list (Validator * EvidenceT)) :
    Forall (fallback_harvestable_item_valid s) items ->
    fallback_harvested_valid s evidence ->
    In (proposer, EvidenceFastQC entry cert) items ->
    fallback_harvested_contains proposer
      (merge_fallback_harvested_evidence s items evidence).
  Proof.
    intros Hitems.
    revert evidence.
    induction Hitems as [|item rest Hitem Hrest IH];
      intros evidence Hvalid Hin.
    {
      contradiction.
    }
    simpl in Hin |- *.
    destruct Hin as [Heq | Hin].
    {
      subst item.
      apply fallback_harvested_contains_merge_preserved.
      {
        exact Hrest.
      }
      {
        simpl in Hitem.
        apply fallback_harvested_contains_insert_fast.
        exact Hitem.
      }
    }
    {
      apply IH.
      {
        eapply fallback_harvested_valid_insert_item; eauto.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma fallback_vote_harvestable_items_valid
      (s : SlotT) (vote : FallbackVoteMessageT) :
    fallback_vote_slot vote = s ->
    concrete_valid_fallback_vote
      validators sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot (fallback_vote_voter vote) vote = true ->
    Forall
      (fallback_harvestable_item_valid s)
      (fallback_vote_evidence vote).
  Proof.
    intros Hslot Hvalid.
    pose proof
      (concrete_valid_fallback_vote_facts
         (fallback_vote_voter vote) vote Hvalid)
      as [_Hmember [_Hvoter [_Hsignature [_Hkeys Hitems]]]].
    rewrite Hslot in Hitems.
    rewrite Forall_forall in Hitems |- *.
    intros [proposer ev] Hin.
    specialize (Hitems (proposer, ev) Hin).
    destruct ev;
      cbn [fallback_harvestable_item_valid
             fallback_vote_evidence_valid snd fst] in Hitems |- *;
      try exact I.
    exact Hitems.
  Qed.

  Lemma fallback_harvested_from_votes_valid
      (s : SlotT) (votes : list FallbackVoteMessageT)
      (evidence : list (Validator * EvidenceT)) :
    Forall
      (fun vote =>
         fallback_vote_slot vote = s /\
         concrete_valid_fallback_vote
           validators sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot (fallback_vote_voter vote) vote = true)
      votes ->
    fallback_harvested_valid s evidence ->
    fallback_harvested_valid s
      (fallback_harvested_evidence_from_votes s votes evidence).
  Proof.
    intros Hvotes.
    revert evidence.
    induction Hvotes as [|vote rest [Hslot Hvote] Hrest IH];
      intros evidence Hvalid.
    {
      exact Hvalid.
    }
    {
      simpl.
      apply IH.
      apply fallback_harvested_valid_merge.
      {
        eapply fallback_vote_harvestable_items_valid; eauto.
      }
      {
        exact Hvalid.
      }
    }
  Qed.

  Lemma fallback_harvested_from_votes_contains_preserved
      (s : SlotT) (votes : list FallbackVoteMessageT)
      (proposer : Validator)
      (evidence : list (Validator * EvidenceT)) :
    Forall
      (fun vote =>
         fallback_vote_slot vote = s /\
         concrete_valid_fallback_vote
           validators sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot (fallback_vote_voter vote) vote = true)
      votes ->
    fallback_harvested_contains proposer evidence ->
    fallback_harvested_contains proposer
      (fallback_harvested_evidence_from_votes s votes evidence).
  Proof.
    intros Hvotes.
    revert evidence.
    induction Hvotes as [|vote rest [Hslot Hvote] Hrest IH];
      intros evidence Hcontains.
    {
      exact Hcontains.
    }
    {
      simpl.
      apply IH.
      apply fallback_harvested_contains_merge_preserved.
      {
        eapply fallback_vote_harvestable_items_valid; eauto.
      }
      {
        exact Hcontains.
      }
    }
  Qed.

  Lemma fallback_harvested_from_votes_contains_fast
      (s : SlotT) (votes : list FallbackVoteMessageT)
      (proposer : Validator) (vote : FallbackVoteMessageT)
      (entry : EntryT) (cert : list (@SignedEntry Validator Root Sig))
      (evidence : list (Validator * EvidenceT)) :
    Forall
      (fun candidate =>
         fallback_vote_slot candidate = s /\
         concrete_valid_fallback_vote
           validators sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot (fallback_vote_voter candidate) candidate =
             true)
      votes ->
    fallback_harvested_valid s evidence ->
    In vote votes ->
    lookup_evidence proposer (fallback_vote_evidence vote) =
      Some (EvidenceFastQC entry cert) ->
    fallback_harvested_contains proposer
      (fallback_harvested_evidence_from_votes s votes evidence).
  Proof.
    intros Hvotes.
    revert evidence.
    induction Hvotes as [|candidate rest
                          [Hcandidate_slot Hcandidate_valid]
                          Hrest IH];
      intros evidence Hvalid Hin Hlookup.
    {
      contradiction.
    }
    simpl.
    destruct Hin as [Heq | Hin].
    {
      subst candidate.
      apply fallback_harvested_from_votes_contains_preserved.
      {
        exact Hrest.
      }
      {
        apply fallback_harvested_contains_fast_item
          with (entry:=entry) (cert:=cert).
        {
          eapply fallback_vote_harvestable_items_valid; eauto.
        }
        {
          exact Hvalid.
        }
        {
          eapply lookup_evidence_in.
          exact Hlookup.
        }
      }
    }
    {
      apply IH.
      {
        apply fallback_harvested_valid_merge.
        {
          eapply fallback_vote_harvestable_items_valid; eauto.
        }
        {
          exact Hvalid.
        }
      }
      {
        exact Hin.
      }
      {
        exact Hlookup.
      }
    }
  Qed.

  Lemma fallback_evidence_from_valid_votes_for_proposer
      (s : SlotT) (proposer : Validator)
      (votes : list FallbackVoteMessageT) :
    mcp_quorum_size validators <= length votes ->
    List.NoDup (List.map fallback_vote_voter votes) ->
    Forall
      (fun vote =>
         fallback_vote_slot vote = s /\
         concrete_valid_fallback_vote
           validators sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot (fallback_vote_voter vote) vote = true)
      votes ->
    In proposer (slot_proposers s) ->
    exists ev,
      fallback_evidence_from_votes_for_proposer
        validators s votes
        (fallback_harvested_evidence_from_votes s votes [])
        proposer =
        Some (proposer, ev) /\
      fallback_evidence_valid
        validators sign_proposal_root sign_entry sign_fallback_entry
        s proposer ev = true.
  Proof.
    intros Hquorum Hnodup Hvotes Hproposer.
    set
      (harvested :=
        fallback_harvested_evidence_from_votes s votes []).
    assert (Hharvested_valid : fallback_harvested_valid s harvested).
    {
      unfold harvested.
      apply fallback_harvested_from_votes_valid.
      {
        exact Hvotes.
      }
      {
        apply fallback_harvested_valid_nil.
      }
    }
    unfold fallback_evidence_from_votes_for_proposer.
    destruct (lookup_evidence proposer harvested) as [found |]
      eqn:Hlookup.
    {
      pose proof
        (Hharvested_valid proposer found Hlookup)
        as Hfound_valid.
      destruct found as
        [entry cert
        |entry voter signature proposer_signature
        |entry cert
        |slot proposer' root1 signature1 root2 signature2];
        try discriminate.
      exists (EvidenceFastQC entry cert).
      split.
      {
        reflexivity.
      }
      {
        exact Hfound_valid.
      }
    }
    {
      assert
        (Hno_fast :
          Forall
            (fun vote =>
               fallback_vote_has_fast_for_proposer proposer vote = false)
            votes).
      {
        rewrite Forall_forall.
        intros vote Hin.
        destruct
          (fallback_vote_has_fast_for_proposer proposer vote)
          eqn:Hfast.
        {
          exfalso.
          destruct (fallback_vote_fast_item proposer vote Hfast)
            as [entry [cert Hvote_lookup]].
          destruct
            (fallback_harvested_from_votes_contains_fast
               proposer vote Hvotes (fallback_harvested_valid_nil s)
               Hin Hvote_lookup)
            as [found Hfound].
          unfold harvested in Hlookup.
          pose proof (eq_trans (eq_sym Hlookup) Hfound) as Hnone_some.
          discriminate.
        }
        {
          reflexivity.
        }
      }
      destruct
        (fallback_certified_evidence_from_valid_votes
           proposer Hquorum Hnodup Hvotes Hproposer Hno_fast)
        as [certified [Hcertified Hcertified_valid]].
      rewrite Hcertified.
      exists certified.
      split.
      {
        reflexivity.
      }
      {
        exact Hcertified_valid.
      }
    }
  Qed.

  Lemma fallback_evidence_from_valid_votes_for_proposers
      (s : SlotT) (votes : list FallbackVoteMessageT)
      (proposers : list Validator) :
    mcp_quorum_size validators <= length votes ->
    List.NoDup (List.map fallback_vote_voter votes) ->
    Forall
      (fun vote =>
         fallback_vote_slot vote = s /\
         concrete_valid_fallback_vote
           validators sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot (fallback_vote_voter vote) vote = true)
      votes ->
    Forall (fun proposer => In proposer (slot_proposers s)) proposers ->
    exists evidence,
      fallback_evidence_from_votes_for_proposers
        validators s votes
        (fallback_harvested_evidence_from_votes s votes [])
        proposers =
        evidence /\
      List.map fst evidence = proposers /\
      Forall
        (fun item =>
           fallback_evidence_valid
             validators sign_proposal_root sign_entry sign_fallback_entry
             s (fst item) (snd item) = true)
        evidence.
  Proof.
    intros Hquorum Hnodup Hvotes Hproposers.
    induction Hproposers as
      [|proposer rest Hproposer Hrest
         [rest_evidence
           [Hrest_evidence [Hrest_keys Hrest_valid]]]].
    {
      exists [].
      repeat split.
      constructor.
    }
    destruct
      (fallback_evidence_from_valid_votes_for_proposer
         proposer Hquorum Hnodup Hvotes Hproposer)
      as [ev [Hev Hev_valid]].
    exists ((proposer, ev) :: rest_evidence).
    repeat split.
    {
      simpl.
      rewrite Hev.
      rewrite Hrest_evidence.
      reflexivity.
    }
    {
      simpl.
      rewrite Hrest_keys.
      reflexivity.
    }
    {
      constructor.
      {
        exact Hev_valid.
      }
      {
        exact Hrest_valid.
      }
    }
  Qed.

  Lemma fallback_evidence_from_valid_votes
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
    let evidence :=
      fallback_evidence_from_votes_for_proposers
        validators s votes
        (fallback_harvested_evidence_from_votes s votes [])
        (slot_proposers s) in
    List.map fst evidence = slot_proposers s /\
    Forall
      (fun item =>
         fallback_evidence_valid
           validators sign_proposal_root sign_entry sign_fallback_entry
           s (fst item) (snd item) = true)
      evidence.
  Proof.
    intros Hquorum Hnodup Hvotes.
    destruct
      (fallback_evidence_from_valid_votes_for_proposers
         (proposers:=slot_proposers s)
         Hquorum Hnodup Hvotes)
      as [evidence [Hevidence [Hkeys Hvalid]]].
    {
      rewrite Forall_forall.
      auto.
    }
    rewrite Hevidence.
    auto.
  Qed.

  Lemma fallback_vote_selectable_true_facts
      (s : SlotT) (voter : Validator) (vote : FallbackVoteMessageT) :
    fallback_vote_selectable
      validators sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot s voter vote = true ->
    fallback_vote_slot vote = s /\
    fallback_vote_voter vote = voter /\
    concrete_valid_fallback_vote
      validators sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot voter vote = true.
  Proof.
    unfold fallback_vote_selectable.
    rewrite andb_true_iff.
    intros [Hslot Hvalid].
    pose proof
      (concrete_valid_fallback_vote_facts voter vote Hvalid)
      as [_ [Hvoter _]].
    repeat split.
    {
      exact (bool_decide_eq_true_1 _ Hslot).
    }
    {
      exact Hvoter.
    }
    {
      exact Hvalid.
    }
  Qed.

  Lemma find_some_of_in
      {A : Type} (test : A -> bool) (xs : list A) (x : A) :
    In x xs ->
    test x = true ->
    exists found,
      List.find test xs = Some found.
  Proof.
    intros Hin Htest.
    induction xs as [|head rest IH].
    {
      contradiction.
    }
    simpl in Hin |- *.
    destruct Hin as [Heq | Hin].
    {
      subst head.
      rewrite Htest.
      eauto.
    }
    destruct (test head) eqn:Hhead.
    {
      eauto.
    }
    {
      exact (IH Hin).
    }
  Qed.

  Lemma select_fallback_votes_valid
      (registered : list Validator)
      (s : SlotT) (votes : list FallbackVoteMessageT) :
    Forall
      (fun vote =>
         fallback_vote_slot vote = s /\
         concrete_valid_fallback_vote
           validators sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot (fallback_vote_voter vote) vote = true)
      (select_fallback_votes
         validators sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot registered s votes).
  Proof.
    induction registered as [|voter rest IH].
    {
      constructor.
    }
    simpl.
    destruct
      (List.find
         (fallback_vote_selectable
            validators sign_proposal_root sign_entry sign_fallback_entry
            sign_fallback_slot s voter)
         votes)
      as [vote |] eqn:Hfind.
    {
      pose proof (List.find_some _ _ Hfind) as [_ Hselectable].
      pose proof
        (fallback_vote_selectable_true_facts s voter vote Hselectable)
        as [Hslot [Hvoter Hvalid]].
      constructor.
      {
        split.
        {
          exact Hslot.
        }
        {
          rewrite Hvoter.
          exact Hvalid.
        }
      }
      {
        exact IH.
      }
    }
    {
      exact IH.
    }
  Qed.

  Lemma select_fallback_votes_in
      (registered : list Validator)
      (s : SlotT) (votes : list FallbackVoteMessageT)
      (vote : FallbackVoteMessageT) :
    In vote
      (select_fallback_votes
         validators sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot registered s votes) ->
    In vote votes.
  Proof.
    induction registered as [|voter rest IH].
    {
      contradiction.
    }
    simpl.
    destruct
      (List.find
         (fallback_vote_selectable
            validators sign_proposal_root sign_entry sign_fallback_entry
            sign_fallback_slot s voter)
         votes)
      as [found |] eqn:Hfind.
    {
      intros [<- | Hin].
      {
        exact (proj1 (List.find_some _ _ Hfind)).
      }
      {
        exact (IH Hin).
      }
    }
    {
      exact IH.
    }
  Qed.

  Lemma select_fallback_votes_voters_in
      (registered : list Validator)
      (s : SlotT) (votes : list FallbackVoteMessageT)
      (vote : FallbackVoteMessageT) :
    In vote
      (select_fallback_votes
         validators sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot registered s votes) ->
    In (fallback_vote_voter vote) registered.
  Proof.
    induction registered as [|voter rest IH].
    {
      contradiction.
    }
    simpl.
    destruct
      (List.find
         (fallback_vote_selectable
            validators sign_proposal_root sign_entry sign_fallback_entry
            sign_fallback_slot s voter)
         votes)
      as [found |] eqn:Hfind.
    {
      intros [Heq | Hin].
      {
        subst vote.
        pose proof (List.find_some _ _ Hfind) as [_ Hselectable].
        pose proof
          (fallback_vote_selectable_true_facts s voter found Hselectable)
          as [_ [Hvoter _]].
        simpl.
        auto.
      }
      {
        simpl.
        auto.
      }
    }
    {
      intros Hin.
      simpl.
      auto.
    }
  Qed.

  Lemma select_fallback_votes_nodup
      (registered : list Validator)
      (s : SlotT) (votes : list FallbackVoteMessageT) :
    List.NoDup registered ->
    List.NoDup
      (List.map fallback_vote_voter
         (select_fallback_votes
            validators sign_proposal_root sign_entry sign_fallback_entry
            sign_fallback_slot registered s votes)).
  Proof.
    induction registered as [|voter rest IH].
    {
      constructor.
    }
    intros Hnodup.
    inversion Hnodup as [|? ? Hnotin Hrest_nodup]; subst.
    simpl.
    destruct
      (List.find
         (fallback_vote_selectable
            validators sign_proposal_root sign_entry sign_fallback_entry
            sign_fallback_slot s voter)
         votes)
      as [found |] eqn:Hfind.
    {
      pose proof (List.find_some _ _ Hfind) as [_ Hselectable].
      pose proof
        (fallback_vote_selectable_true_facts s voter found Hselectable)
        as [_ [Hvoter _]].
      simpl.
      rewrite Hvoter.
      constructor.
      {
        intros Hin.
        apply List.in_map_iff in Hin.
        destruct Hin as [vote [Hvote Hin]].
        apply Hnotin.
        rewrite <- Hvote.
        eapply select_fallback_votes_voters_in.
        exact Hin.
      }
      {
        exact (IH Hrest_nodup).
      }
    }
    {
      exact (IH Hrest_nodup).
    }
  Qed.

  Lemma select_fallback_votes_covers_valid_voter
      (registered : list Validator)
      (s : SlotT) (votes : list FallbackVoteMessageT)
      (vote : FallbackVoteMessageT) :
    In vote votes ->
    fallback_vote_slot vote = s ->
    In (fallback_vote_voter vote) registered ->
    concrete_valid_fallback_vote
      validators sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot (fallback_vote_voter vote) vote = true ->
    exists selected,
      In selected
        (select_fallback_votes
           validators sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot registered s votes) /\
      fallback_vote_voter selected = fallback_vote_voter vote.
  Proof.
    intros Hin Hslot Hregistered Hvalid.
    induction registered as [|voter rest IH].
    {
      contradiction.
    }
    simpl in Hregistered.
    destruct Hregistered as [Heq | Hregistered].
    {
      subst voter.
      assert
        (Hselectable :
          fallback_vote_selectable
            validators sign_proposal_root sign_entry sign_fallback_entry
            sign_fallback_slot s (fallback_vote_voter vote) vote = true).
      {
        unfold fallback_vote_selectable.
        apply andb_true_iff.
        split.
        {
          apply bool_decide_eq_true_2.
          exact Hslot.
        }
        {
          exact Hvalid.
        }
      }
      destruct (find_some_of_in _ _ _ Hin Hselectable)
        as [selected Hfind].
      exists selected.
      split.
      {
        simpl.
        destruct
          (List.find
             (fallback_vote_selectable
                validators sign_proposal_root sign_entry
                sign_fallback_entry sign_fallback_slot
                s (fallback_vote_voter vote))
             votes)
          as [found |] eqn:Hlookup.
        {
          left.
          pose proof
            (eq_trans (eq_sym Hlookup) Hfind)
            as Hsame.
          inversion Hsame.
          reflexivity.
        }
        {
          pose proof
            (eq_trans (eq_sym Hlookup) Hfind)
            as Hnone.
          discriminate Hnone.
        }
      }
      {
        pose proof (List.find_some _ _ Hfind) as [_ Hselected].
        pose proof
          (fallback_vote_selectable_true_facts
             s (fallback_vote_voter vote) selected Hselected)
          as [_ [Hvoter _]].
        exact Hvoter.
      }
    }
    {
      destruct (IH Hregistered) as [selected [Hselected Hvoter]].
      exists selected.
      split.
      {
        simpl.
        destruct
          (List.find
             (fallback_vote_selectable
                validators sign_proposal_root sign_entry sign_fallback_entry
                sign_fallback_slot s voter)
             votes).
        {
          right.
          exact Hselected.
        }
        {
          exact Hselected.
        }
      }
      {
        exact Hvoter.
      }
    }
  Qed.

  Lemma select_fallback_votes_preserves_quorum
      (registered : list Validator)
      (s : SlotT)
      (votes quorum_votes : list FallbackVoteMessageT) :
    List.NoDup (List.map fallback_vote_voter quorum_votes) ->
    (forall vote,
      In vote quorum_votes ->
      In vote votes /\
      fallback_vote_slot vote = s /\
      In (fallback_vote_voter vote) registered /\
      concrete_valid_fallback_vote
        validators sign_proposal_root sign_entry sign_fallback_entry
        sign_fallback_slot (fallback_vote_voter vote) vote = true) ->
    length quorum_votes <=
    length
      (select_fallback_votes
         validators sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot registered s votes).
  Proof.
    intros Hnodup Hquorum.
    assert
      (Hincl :
        incl
          (List.map fallback_vote_voter quorum_votes)
          (List.map fallback_vote_voter
             (select_fallback_votes
                validators sign_proposal_root sign_entry
                sign_fallback_entry sign_fallback_slot
                registered s votes))).
    {
      intros voter Hin.
      apply List.in_map_iff in Hin.
      destruct Hin as [vote [Hvoter Hin]].
      destruct (Hquorum vote Hin)
        as [Hin_votes [Hslot [Hregistered Hvalid]]].
      destruct
        (select_fallback_votes_covers_valid_voter
           registered (s:=s) votes vote
           Hin_votes Hslot Hregistered Hvalid)
        as [selected [Hselected Hselected_voter]].
      apply List.in_map_iff.
      exists selected.
      split.
      {
        rewrite Hselected_voter.
        exact Hvoter.
      }
      {
        exact Hselected.
      }
    }
    pose proof (List.NoDup_incl_length Hnodup Hincl) as Hlength.
    repeat rewrite List.length_map in Hlength.
    exact Hlength.
  Qed.

  Theorem fallback_metablock_from_vote_quorum_mvba_valid
      (s : SlotT) (votes : list FallbackVoteMessageT) :
    List.NoDup validators ->
    (exists quorum_votes,
      mcp_quorum_size validators <= length quorum_votes /\
      List.NoDup (List.map fallback_vote_voter quorum_votes) /\
      forall vote,
        In vote quorum_votes ->
        In vote votes /\
        fallback_vote_slot vote = s /\
        In (fallback_vote_voter vote) validators /\
        concrete_valid_fallback_vote
          validators sign_proposal_root sign_entry sign_fallback_entry
          sign_fallback_slot (fallback_vote_voter vote) vote = true) ->
    concrete_valid_mvba_input
      validators sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot
      (fallback_metablock_from_votes
         validators sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot s votes) = true.
  Proof.
    intros Hvalidators_nodup
      [quorum_votes [Hquorum [Hnodup Hquorum_votes]]].
    set
      (selected_votes :=
        select_fallback_votes
          validators sign_proposal_root sign_entry sign_fallback_entry
          sign_fallback_slot validators s votes).
    assert
      (Hselected_quorum :
        mcp_quorum_size validators <= length selected_votes).
    {
      etransitivity.
      {
        exact Hquorum.
      }
      {
        unfold selected_votes.
        eapply
          (select_fallback_votes_preserves_quorum
             validators (s:=s) votes quorum_votes).
        {
          exact Hnodup.
        }
        {
          exact Hquorum_votes.
        }
      }
    }
    assert
      (Hselected_nodup :
        List.NoDup (List.map fallback_vote_voter selected_votes)).
    {
      unfold selected_votes.
      exact
        (select_fallback_votes_nodup
           s votes Hvalidators_nodup).
    }
    assert
      (Hselected_votes :
        Forall
          (fun vote =>
             fallback_vote_slot vote = s /\
             concrete_valid_fallback_vote
               validators sign_proposal_root sign_entry
               sign_fallback_entry sign_fallback_slot
               (fallback_vote_voter vote) vote = true)
          selected_votes).
    {
      unfold selected_votes.
      exact (select_fallback_votes_valid validators s votes).
    }
    set
      (harvested :=
        fallback_harvested_evidence_from_votes s selected_votes []).
    set
      (evidence :=
        fallback_evidence_from_votes_for_proposers
          validators s selected_votes harvested (slot_proposers s)).
    pose proof
      (fallback_evidence_from_valid_votes
         Hselected_quorum Hselected_nodup Hselected_votes)
      as Hevidence.
    change
      (List.map fst evidence = slot_proposers s /\
       Forall
         (fun item =>
            fallback_evidence_valid
              validators sign_proposal_root sign_entry sign_fallback_entry
              s (fst item) (snd item) = true)
         evidence)
      in Hevidence.
    destruct Hevidence as [Hkeys Hvalid].
    unfold fallback_metablock_from_votes.
    fold selected_votes.
    fold harvested.
    fold evidence.
    unfold concrete_valid_mvba_input.
    simpl.
    destruct (List.forallb evidence_item_is_fast evidence)
      eqn:Hall_fast.
    {
      unfold all_fast_evidence_valid, evidence_covers_slot_proposers.
      apply andb_true_iff.
      split.
      {
        apply bool_decide_eq_true_2.
        exact Hkeys.
      }
      {
        apply List.forallb_forall.
        intros [proposer ev] Hin.
        rewrite Forall_forall in Hvalid.
        specialize (Hvalid (proposer, ev) Hin).
        rewrite List.forallb_forall in Hall_fast.
        specialize (Hall_fast (proposer, ev) Hin).
        destruct ev; simpl in Hall_fast; try discriminate.
        exact Hvalid.
      }
    }
    {
      apply andb_true_iff.
      split.
      {
        unfold all_fallback_evidence_valid,
          evidence_covers_slot_proposers.
        apply andb_true_iff.
        split.
        {
          apply bool_decide_eq_true_2.
          exact Hkeys.
        }
        {
          apply List.forallb_forall.
          rewrite Forall_forall in Hvalid.
          exact Hvalid.
        }
      }
      {
        eapply fallback_path_certificate_from_valid_votes; eauto.
      }
    }
  Qed.

  Corollary fallback_metablock_from_valid_votes_mvba_valid
      (s : SlotT) (votes : list FallbackVoteMessageT) :
    List.NoDup validators ->
    mcp_quorum_size validators <= length votes ->
    List.NoDup (List.map fallback_vote_voter votes) ->
    Forall
      (fun vote =>
         fallback_vote_slot vote = s /\
         concrete_valid_fallback_vote
           validators sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot (fallback_vote_voter vote) vote = true)
      votes ->
    concrete_valid_mvba_input
      validators sign_proposal_root sign_entry sign_fallback_entry
      sign_fallback_slot
      (fallback_metablock_from_votes
         validators sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot s votes) = true.
  Proof.
    intros Hvalidators_nodup Hquorum Hnodup Hvotes.
    apply fallback_metablock_from_vote_quorum_mvba_valid.
    {
      exact Hvalidators_nodup.
    }
    exists votes.
    split.
    {
      exact Hquorum.
    }
    split.
    {
      exact Hnodup.
    }
    {
      intros vote Hin.
      rewrite Forall_forall in Hvotes.
      specialize (Hvotes vote Hin).
      destruct Hvotes as [Hslot Hvalid].
      pose proof
        (concrete_valid_fallback_vote_facts
           (fallback_vote_voter vote) vote Hvalid)
        as [Hmember _].
      split.
      {
        exact Hin.
      }
      split.
      {
        exact Hslot.
      }
      split.
      {
        exact Hmember.
      }
      {
        exact Hvalid.
      }
    }
  Qed.

End McpFallbackConstructionProofs.
