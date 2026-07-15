(**
  Concrete safety proof for the executable Cadence/Chorus composition.

  This file discharges the protocol obligations that the older open-model
  safety adapter represented by abstract certificate-agreement hypotheses.
  It starts with finite-validator quorum intersection, then connects the
  concrete certificate verifiers to signatures produced by the timed Cadence
  handlers.  The final theorem proves [cadence_public_safety_target].
*)

From Stdlib Require Import Lia List Program.Equality.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.core_proofs.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_trace_observations.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_proofs.
Require Import monad.proofs.consensus.mcp.mcp_parametricity.
Require Import monad.proofs.consensus.mcp.mcp_cadence_parametricity.
Require Import monad.proofs.consensus.mcp.mcp_cadence_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_cadence_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_acs_proofs.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section CadenceQuorumIntersection.
  Context {Validator : Type}.
  Context `{!EqDecision Validator}.

  Variable validators : list Validator.
  Variable node_is_honest : Validator -> bool.

  Lemma cadence_bool_partition_length
      (f : Validator -> bool) (xs : list Validator) :
    length (List.filter f xs) +
    length (List.filter (fun v => negb (f v)) xs) =
    length xs.
  Proof.
    induction xs as [|x xs IH]; simpl.
    {
      reflexivity.
    }
    {
      destruct (f x); simpl; lia.
    }
  Qed.

  Lemma cadence_quorum_overlap_arithmetic :
    length validators + length validators / 3 <
    2 * mcp_quorum_size validators.
  Proof.
    unfold mcp_quorum_size.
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

  Theorem cadence_quorum_intersection_contains_honest
      (left right : list Validator) :
    List.NoDup left ->
    List.NoDup right ->
    incl left validators ->
    incl right validators ->
    mcp_quorum_size validators <= length left ->
    mcp_quorum_size validators <= length right ->
    (forall byz,
      List.NoDup byz ->
      (forall v, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    exists v,
      In v left /\ In v right /\ node_is_honest v = true.
  Proof.
    intros Hleft_nodup Hright_nodup
      Hleft_in Hright_in Hleft_quorum Hright_quorum Hbyzantine_bound.
    set (f := fun v : Validator =>
      existsb (fun candidate => bool_decide (candidate = v)) left).
    set (common := List.filter f right).
    set (outside := List.filter (fun v => negb (f v)) right).
    destruct (existsb node_is_honest common) eqn:Hhonest_common.
    {
      apply List.existsb_exists in Hhonest_common.
      destruct Hhonest_common as [v [Hv_common Hv_honest]].
      apply List.filter_In in Hv_common as [Hv_right Hv_left].
      apply List.existsb_exists in Hv_left.
      destruct Hv_left as [candidate [Hcandidate Hcandidate_eq]].
      apply bool_decide_eq_true_1 in Hcandidate_eq.
      subst candidate.
      exists v.
      repeat split; assumption.
    }
    {
      assert (Houtside_nodup : List.NoDup outside).
      {
        apply List.NoDup_filter.
        exact Hright_nodup.
      }
      assert (Hleft_outside_disjoint :
        forall v, In v left -> ~ In v outside).
      {
        intros v Hv_left Hv_outside.
        apply List.filter_In in Hv_outside as [_ Hv_not_left].
        apply Bool.negb_true_iff in Hv_not_left.
        assert (f v = true).
        {
          apply List.existsb_exists.
          exists v.
          split.
          {
            exact Hv_left.
          }
          {
            apply bool_decide_eq_true_2.
            reflexivity.
          }
        }
        congruence.
      }
      assert (Hcombined_nodup : List.NoDup (left ++ outside)).
      {
        apply List.NoDup_app; assumption.
      }
      assert (Hcombined_in : incl (left ++ outside) validators).
      {
        intros v Hv.
        apply List.in_app_iff in Hv as [Hv | Hv].
        {
          apply Hleft_in.
          exact Hv.
        }
        {
          apply Hright_in.
          apply List.filter_In in Hv as [Hv _].
          exact Hv.
        }
      }
      pose proof
        (List.NoDup_incl_length Hcombined_nodup Hcombined_in)
        as Hcombined_length.
      rewrite List.length_app in Hcombined_length.
      pose proof (cadence_bool_partition_length f right) as Hpartition.
      fold common outside in Hpartition.
      assert (Hcommon_large : length validators / 3 < length common).
      {
        pose proof cadence_quorum_overlap_arithmetic as Hoverlap.
        lia.
      }
      assert (Hcommon_nodup : List.NoDup common).
      {
        apply List.NoDup_filter.
        exact Hright_nodup.
      }
      assert (Hcommon_byzantine :
        forall v, In v common -> node_is_honest v = false).
      {
        intros v Hv.
        destruct (node_is_honest v) eqn:Hhonest; [|reflexivity].
        assert (existsb node_is_honest common = true).
        {
          apply List.existsb_exists.
          exists v.
          split; assumption.
        }
        congruence.
      }
      pose proof
        (Hbyzantine_bound common Hcommon_nodup Hcommon_byzantine)
        as Hcommon_bound.
      lia.
    }
  Qed.
End CadenceQuorumIntersection.

Section CadenceParametricHandlerSafety.
  Context {Validator Payload Root Chunk MerkleProof Share MvbaCert : Type}.

  Let SigningPayloadT : Type :=
    @McpSigningPayload Validator Root.
  Let CadenceMessageT (Sig : Type) : Type :=
    @CadenceMessage Validator Root Chunk MerkleProof Share Sig
      (list (@CommitVoteRecord Validator Root Sig)) MvbaCert.
  Let CadenceInputT (Sig : Type) : Type :=
    @CadenceInput Validator Payload Root Sig MvbaCert.
  Let CadenceOutputT (Sig : Type) : Type :=
    @CadenceOutput Validator Payload Root Sig.
  Let CadenceTimerT : Type := @CadenceTimer Validator.

  Definition cadence_safe_key_relation
      {PrivateKey : Type} (KeySafe : PrivateKey -> Prop)
      (left right : PrivateKey) : Prop :=
    left = right /\ KeySafe right.

  Definition cadence_safe_signature_relation
      {Sig : Type} (SignatureSafe : Sig -> Prop)
      (left right : Sig) : Prop :=
    left = right /\ SignatureSafe right.

  Definition cadence_byzantine_state_safe
      {PrivateKey Sig : Type}
      (KeySafe : PrivateKey -> Prop) (SignatureSafe : Sig -> Prop)
      (st : @CadenceByzantineData PrivateKey Sig) : Prop :=
    @McpByzantineData_R
      PrivateKey PrivateKey Sig Sig
      (cadence_safe_key_relation KeySafe)
      (cadence_safe_signature_relation SignatureSafe)
      st st.

  Definition cadence_message_signatures_safe
      {Sig : Type} (SignatureSafe : Sig -> Prop)
      (msg : CadenceMessageT Sig) : Prop :=
    @CadenceMessage_R
      Validator Root Chunk MerkleProof Share MvbaCert
      Sig Sig (cadence_safe_signature_relation SignatureSafe) msg msg.

  Definition cadence_input_signatures_safe
      {Sig : Type} (SignatureSafe : Sig -> Prop)
      (inp : CadenceInputT Sig) : Prop :=
    @CadenceInput_R
      Validator Payload Root MvbaCert
      Sig Sig (cadence_safe_signature_relation SignatureSafe) inp inp.

  Definition cadence_output_signatures_safe
      {Sig : Type} (SignatureSafe : Sig -> Prop)
      (out : CadenceOutputT Sig) : Prop :=
    @CadenceOutput_R
      Validator Payload Root
      Sig Sig (cadence_safe_signature_relation SignatureSafe) out out.

  Definition cadence_sent_message_signatures_safe
      {Sig : Type} (SignatureSafe : Sig -> Prop)
      (sent : Validator * CadenceMessageT Sig) : Prop :=
    @CadenceSentMessage_R
      Validator Root Chunk MerkleProof Share MvbaCert
      Sig Sig (cadence_safe_signature_relation SignatureSafe) sent sent.

  Lemma cadence_safe_keys_self_related
      {PrivateKey : Type} (KeySafe : PrivateKey -> Prop)
      (keys : list PrivateKey) :
    Forall KeySafe keys ->
    Forall2 (cadence_safe_key_relation KeySafe) keys keys.
  Proof.
    induction 1 as [|key keys Hkey _ IH].
    {
      constructor.
    }
    {
      constructor.
      {
        split; [reflexivity | exact Hkey].
      }
      {
        exact IH.
      }
    }
  Qed.

  Lemma cadence_safe_signing_operation_related
      {PrivateKey Sig : Type}
      (KeySafe : PrivateKey -> Prop) (SignatureSafe : Sig -> Prop)
      (sign : PrivateKey -> SigningPayloadT -> Sig) :
    (forall key payload,
      KeySafe key -> SignatureSafe (sign key payload)) ->
    @Sign_R Validator Root
      PrivateKey PrivateKey Sig Sig
      (cadence_safe_key_relation KeySafe)
      (cadence_safe_signature_relation SignatureSafe)
      sign sign.
  Proof.
    intros Hsign left right payload [-> Hright].
    split.
    {
      reflexivity.
    }
    {
      apply Hsign.
      exact Hright.
    }
  Qed.

  Lemma cadence_parametric_initial_state_safe
      (handlers :
        @CadenceByzantineHandlers
          Validator Payload Root Chunk MerkleProof Share MvbaCert)
      (parametricity : CadenceByzantineHandlerRelParametricity handlers)
      {PrivateKey Sig : Type}
      (KeySafe : PrivateKey -> Prop) (SignatureSafe : Sig -> Prop)
      (keys : list PrivateKey) (me : Validator) :
    Forall KeySafe keys ->
    cadence_byzantine_state_safe KeySafe SignatureSafe
      (@cadence_parametric_init
         _ _ _ _ _ _ _ handlers PrivateKey Sig keys me).
  Proof.
    intros Hkeys.
    unfold cadence_byzantine_state_safe.
    eapply (cadence_parametric_init_R parametricity).
    apply cadence_safe_keys_self_related.
    exact Hkeys.
  Qed.

  Lemma cadence_parametric_net_handler_preserves_safe
      (handlers :
        @CadenceByzantineHandlers
          Validator Payload Root Chunk MerkleProof Share MvbaCert)
      (parametricity : CadenceByzantineHandlerRelParametricity handlers)
      {PrivateKey Sig : Type}
      (KeySafe : PrivateKey -> Prop) (SignatureSafe : Sig -> Prop)
      (sign : PrivateKey -> SigningPayloadT -> Sig)
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT Sig)
      (st : @CadenceByzantineData PrivateKey Sig) :
    (forall key payload,
      KeySafe key -> SignatureSafe (sign key payload)) ->
    cadence_message_signatures_safe SignatureSafe msg ->
    cadence_byzantine_state_safe KeySafe SignatureSafe st ->
    @CadenceHandlerResult_R
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      PrivateKey PrivateKey Sig Sig
      (cadence_safe_key_relation KeySafe)
      (cadence_safe_signature_relation SignatureSafe)
      (@cadence_parametric_net_handler
         _ _ _ _ _ _ _ handlers PrivateKey Sig sign now me src msg st)
      (@cadence_parametric_net_handler
         _ _ _ _ _ _ _ handlers PrivateKey Sig sign now me src msg st).
  Proof.
    intros Hsign Hmsg Hst.
    eapply (cadence_parametric_net_handler_R parametricity).
    {
      apply cadence_safe_signing_operation_related.
      exact Hsign.
    }
    {
      exact Hmsg.
    }
    {
      exact Hst.
    }
  Qed.

  Lemma cadence_parametric_input_handler_preserves_safe
      (handlers :
        @CadenceByzantineHandlers
          Validator Payload Root Chunk MerkleProof Share MvbaCert)
      (parametricity : CadenceByzantineHandlerRelParametricity handlers)
      {PrivateKey Sig : Type}
      (KeySafe : PrivateKey -> Prop) (SignatureSafe : Sig -> Prop)
      (sign : PrivateKey -> SigningPayloadT -> Sig)
      (me : Validator) (inp : CadenceInputT Sig)
      (st : @CadenceByzantineData PrivateKey Sig) :
    (forall key payload,
      KeySafe key -> SignatureSafe (sign key payload)) ->
    cadence_input_signatures_safe SignatureSafe inp ->
    cadence_byzantine_state_safe KeySafe SignatureSafe st ->
    @CadenceHandlerResult_R
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      PrivateKey PrivateKey Sig Sig
      (cadence_safe_key_relation KeySafe)
      (cadence_safe_signature_relation SignatureSafe)
      (@cadence_parametric_input_handler
         _ _ _ _ _ _ _ handlers PrivateKey Sig sign me inp st)
      (@cadence_parametric_input_handler
         _ _ _ _ _ _ _ handlers PrivateKey Sig sign me inp st).
  Proof.
    intros Hsign Hinp Hst.
    eapply (cadence_parametric_input_handler_R parametricity).
    {
      apply cadence_safe_signing_operation_related.
      exact Hsign.
    }
    {
      exact Hinp.
    }
    {
      exact Hst.
    }
  Qed.

  Lemma cadence_parametric_startup_handler_preserves_safe
      (handlers :
        @CadenceByzantineHandlers
          Validator Payload Root Chunk MerkleProof Share MvbaCert)
      (parametricity : CadenceByzantineHandlerRelParametricity handlers)
      {PrivateKey Sig : Type}
      (KeySafe : PrivateKey -> Prop) (SignatureSafe : Sig -> Prop)
      (sign : PrivateKey -> SigningPayloadT -> Sig)
      (me : Validator)
      (st : @CadenceByzantineData PrivateKey Sig) :
    (forall key payload,
      KeySafe key -> SignatureSafe (sign key payload)) ->
    cadence_byzantine_state_safe KeySafe SignatureSafe st ->
    @CadenceTimerHandlerResult_R
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      PrivateKey PrivateKey Sig Sig
      (cadence_safe_key_relation KeySafe)
      (cadence_safe_signature_relation SignatureSafe)
      (@cadence_parametric_startup_handler
         _ _ _ _ _ _ _ handlers PrivateKey Sig sign me st)
      (@cadence_parametric_startup_handler
         _ _ _ _ _ _ _ handlers PrivateKey Sig sign me st).
  Proof.
    intros Hsign Hst.
    eapply (cadence_parametric_startup_handler_R parametricity).
    {
      apply cadence_safe_signing_operation_related.
      exact Hsign.
    }
    {
      exact Hst.
    }
  Qed.

  Lemma cadence_parametric_timer_handler_preserves_safe
      (handlers :
        @CadenceByzantineHandlers
          Validator Payload Root Chunk MerkleProof Share MvbaCert)
      (parametricity : CadenceByzantineHandlerRelParametricity handlers)
      {PrivateKey Sig : Type}
      (KeySafe : PrivateKey -> Prop) (SignatureSafe : Sig -> Prop)
      (sign : PrivateKey -> SigningPayloadT -> Sig)
      (now : LocalTime) (me : Validator) (tm : CadenceTimerT)
      (st : @CadenceByzantineData PrivateKey Sig) :
    (forall key payload,
      KeySafe key -> SignatureSafe (sign key payload)) ->
    cadence_byzantine_state_safe KeySafe SignatureSafe st ->
    @CadenceTimerHandlerResult_R
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      PrivateKey PrivateKey Sig Sig
      (cadence_safe_key_relation KeySafe)
      (cadence_safe_signature_relation SignatureSafe)
      (@cadence_parametric_timer_handler
         _ _ _ _ _ _ _ handlers PrivateKey Sig sign now me tm st)
      (@cadence_parametric_timer_handler
         _ _ _ _ _ _ _ handlers PrivateKey Sig sign now me tm st).
  Proof.
    intros Hsign Hst.
    eapply (cadence_parametric_timer_handler_R parametricity).
    {
      apply cadence_safe_signing_operation_related.
      exact Hsign.
    }
    {
      exact Hst.
    }
  Qed.
End CadenceParametricHandlerSafety.

Section CadenceConcreteSafety.
  Context {Validator Payload Root Chunk MerkleProof Share Sig
           MvbaCert PrivateKey : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Chunk}.
  Context `{!EqDecision MerkleProof}.
  Context `{!EqDecision Share}.
  Context `{!EqDecision Sig}.
  Context `{!EqDecision MvbaCert}.
  Context `{!EqDecision PrivateKey}.

  Let SlotT : Type := @Slot Validator.
  Let ProposalT : Type := @Proposal Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let SignedEntryT : Type := @SignedEntry Validator Root Sig.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Share Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let CommitVoteRecordT : Type := @CommitVoteRecord Validator Root Sig.
  Let FallbackCommitVoteRecordT : Type :=
    @FallbackCommitVoteRecord Validator Root Sig.
  Let FastCommitCertT : Type := list CommitVoteRecordT.
  Let EvidenceT : Type := @Evidence Validator Root Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let CadenceMessageT : Type :=
    @CadenceMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert.
  Let CadenceInputT : Type :=
    @CadenceInput Validator Payload Root Sig MvbaCert.
  Let CadenceOutputT : Type :=
    @CadenceOutput Validator Payload Root Sig.
  Let CadenceByzantineDataT : Type :=
    @CadenceByzantineData PrivateKey Sig.
  Let SigningPayloadT : Type := @McpSigningPayload Validator Root.

  Variable validators : list Validator.
  Hypothesis validators_all : forall v : Validator, In v validators.
  Hypothesis validators_nodup : List.NoDup validators.
  Variable node_is_honest : Validator -> bool.

  Variable network_delta phase_gap clock_epsilon : nat.
  Variable proposal_root : ProposalT -> Root.
  Variable proposal_chunk : ProposalT -> Validator -> Chunk.
  Variable proposal_merkle_proof : ProposalT -> Validator -> MerkleProof.
  Variable fallback_reencoded_chunk :
    SlotT -> Validator -> Root -> Validator -> Chunk.
  Variable fallback_reencoded_merkle_proof :
    SlotT -> Validator -> Root -> Validator -> MerkleProof.
  Variable decrypt_share : Validator -> SlotT -> Share.
  Variable recover_proposals :
    SlotT -> list EntryT -> @ProposalVector Validator Payload.
  Variable fallback_decoded_root :
    Validator -> SlotT -> Validator ->
    list VoteMessageT -> list ChunkMessageT -> option (Root * Sig).

  Variable validator_private_key : Validator -> PrivateKey.
  Variable registered_signer : PrivateKey -> Validator.
  Variable sign : PrivateKey -> SigningPayloadT -> Sig.

  Let cadence_validator_sign_proposal_root
      (v : Validator) (s : SlotT) (root : Root) : Sig :=
    @sign_proposal_root_with Validator Root PrivateKey Sig
      sign (validator_private_key v) s root.

  Let cadence_validator_sign_entry
      (v : Validator) (entry : EntryT) : Sig :=
    @sign_entry_with Validator Root PrivateKey Sig
      sign (validator_private_key v) entry.

  Let cadence_validator_sign_fallback_entry
      (v : Validator) (entry : EntryT) : Sig :=
    @sign_fallback_entry_with Validator Root PrivateKey Sig
      sign (validator_private_key v) entry.

  Let cadence_validator_sign_fallback_slot
      (v : Validator) (s : SlotT) : Sig :=
    @sign_fallback_slot_with Validator Root PrivateKey Sig
      sign (validator_private_key v) s.

  Let cadence_validator_sign_commit_entries
      (v : Validator) (s : SlotT) (entries : list EntryT) : Sig :=
    @sign_commit_entries_with Validator Root PrivateKey Sig
      sign (validator_private_key v) s entries.

  Variable valid_chunk_message : ChunkMessageT -> bool.
  Variable valid_vote_message : Validator -> VoteMessageT -> bool.
  Variable valid_fallback_vote : Validator -> FallbackVoteMessageT -> bool.
  Variable valid_mvba_certificate : MetaBlockT -> MvbaCert -> bool.

  Let cadence_valid_commit_vote :
      Validator -> CommitVoteRecordT -> bool :=
    concrete_valid_commit_vote cadence_validator_sign_commit_entries.

  Let cadence_valid_fast_commit_certificate :
      SlotT -> list EntryT -> FastCommitCertT -> bool :=
    fast_commit_certificate_valid
      validators cadence_validator_sign_commit_entries.

  Let cadence_try_fast_commit_certificate :
      SlotT -> list EntryT -> list CommitVoteRecordT ->
      option FastCommitCertT :=
    try_concrete_fast_commit_certificate
      validators cadence_validator_sign_commit_entries.

  Let cadence_valid_fast_metablock : MetaBlockT -> bool :=
    concrete_valid_fast_metablock validators cadence_validator_sign_entry.

  Let cadence_valid_mvba_input : MetaBlockT -> bool :=
    concrete_valid_mvba_input
      validators
      cadence_validator_sign_proposal_root
      cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot.

  Let cadence_try_fast_metablock :
      SlotT -> list VoteMessageT -> option MetaBlockT :=
    try_concrete_fast_metablock
      validators cadence_validator_sign_entry.

  Let cadence_try_fallback_metablock :
      SlotT -> list FallbackVoteMessageT -> option MetaBlockT :=
    fun s votes => Some (fallback_metablock_from_votes validators s votes).

  Variable conductor_config : @AcsConductorConfig Validator.
  Variable acs_decision_delay : LocalTime.
  Variable byzantine_handlers :
    @CadenceByzantineHandlers
      Validator Payload Root Chunk MerkleProof Share MvbaCert.
  Variable local_clock : Validator -> GlobalTime -> LocalTime.

  Definition cadence_concrete_byzantine_initial_keys : list PrivateKey :=
    List.map validator_private_key
      (List.filter (fun v => negb (node_is_honest v)) validators).

  Let cadence_concrete_byzantine_init
      (v : Validator) : CadenceByzantineDataT :=
    @cadence_parametric_init
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig
      cadence_concrete_byzantine_initial_keys v.

  Let cadence_concrete_byzantine_net_handler :=
    @cadence_parametric_net_handler
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig sign.

  Let cadence_concrete_byzantine_input_handler :=
    @cadence_parametric_input_handler
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig sign.

  Let cadence_concrete_byzantine_startup_handler :=
    @cadence_parametric_startup_handler
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig sign.

  Let cadence_concrete_byzantine_timer_handler :=
    @cadence_parametric_timer_handler
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      byzantine_handlers PrivateKey Sig sign.

  Let CadenceConcreteTimedParamsT : TimedParams :=
    CadenceTimedParams
      (validators:=validators)
      validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input valid_mvba_certificate
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      cadence_concrete_byzantine_init
      cadence_concrete_byzantine_net_handler
      cadence_concrete_byzantine_input_handler
      cadence_concrete_byzantine_startup_handler
      cadence_concrete_byzantine_timer_handler local_clock.

  Let CadenceConcreteEventT : Type :=
    @timed_event CadenceConcreteTimedParamsT.
  Let CadenceConcretePacketT : Type :=
    @timed_packet CadenceConcreteTimedParamsT.
  Let CadenceConcreteNetworkT : Type :=
    @timed_network CadenceConcreteTimedParamsT.

  Inductive cadence_direct_signed_payload
      (signer : Validator)
      : SigningPayloadT -> Sig -> CadenceMessageT -> Prop :=
  | CadenceDirectProposalRoot
      (chunk : ChunkMessageT) :
      chunk_header_proposer (chunk_message_header chunk) = signer ->
      cadence_direct_signed_payload
        (SignProposalRootPayload
           (chunk_header_slot (chunk_message_header chunk))
           (chunk_header_root (chunk_message_header chunk)))
        (chunk_header_signature (chunk_message_header chunk))
        (CMsgChorus (MMsgChunk chunk))
  | CadenceDirectFirstRoundEntry
      (vote : VoteMessageT) (signed : SignedEntryT) :
      vote_message_voter vote = signer ->
      In signed (vote_message_entries vote) ->
      signed_entry_voter signed = signer ->
      cadence_direct_signed_payload
        (SignFirstRoundEntryPayload (signed_entry_entry signed))
        (signed_entry_signature signed)
        (CMsgChorus (MMsgVote vote))
  | CadenceDirectFallbackEntry
      (vote : FallbackVoteMessageT)
      (proposer : Validator) (entry : EntryT)
      (signature : Sig) (proposer_signature : option Sig) :
      fallback_vote_voter vote = signer ->
      In
        (proposer,
         EvidenceFallbackSigned
           entry signer signature proposer_signature)
        (fallback_vote_evidence vote) ->
      cadence_direct_signed_payload
        (SignFallbackEntryPayload entry) signature
        (CMsgChorus (MMsgFallbackVote vote))
  | CadenceDirectFallbackPath
      (vote : FallbackVoteMessageT) :
      fallback_vote_voter vote = signer ->
      cadence_direct_signed_payload
        (SignFallbackSlotPayload (fallback_vote_slot vote))
        (fallback_vote_signature vote)
        (CMsgChorus (MMsgFallbackVote vote))
  | CadenceDirectFastCommit
      (vote : CommitVoteRecordT) :
      commit_vote_voter vote = signer ->
      cadence_direct_signed_payload
        (SignCommitEntriesPayload
           (commit_vote_slot vote) (commit_vote_entries vote))
        (commit_vote_signature vote)
        (CMsgChorus (MMsgCommitVote vote))
  | CadenceDirectFallbackCommitDomain
      (vote : FallbackCommitVoteRecordT) :
      fallback_commit_vote_voter vote = signer ->
      cadence_direct_signed_payload
        (SignFallbackEntryPayload
           (fallback_commit_marker signer
              (fallback_commit_vote_slot vote)))
        (fallback_commit_vote_domain_signature vote)
        (CMsgChorus (MMsgFallbackCommitVote vote))
  | CadenceDirectFallbackCommitEntries
      (vote : FallbackCommitVoteRecordT) :
      fallback_commit_vote_voter vote = signer ->
      cadence_direct_signed_payload
        (SignCommitEntriesPayload
           (fallback_commit_vote_slot vote)
           (fallback_commit_vote_entries vote))
        (fallback_commit_vote_entries_signature vote)
        (CMsgChorus (MMsgFallbackCommitVote vote)).

  Definition cadence_honest_signature_sent_by_time
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (signer : Validator) (payload : SigningPayloadT)
      (signature : Sig) : Prop :=
    node_is_honest signer = true /\
    exists ev packet,
      In ev tr /\
      te_time ev <= t /\
      In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) /\
      tp_sender packet = signer /\
      @cadence_direct_signed_payload
        signer payload signature (tp_body packet).

  Definition cadence_concrete_signature_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (signature : Sig) : Prop :=
    (exists key payload,
      In key cadence_concrete_byzantine_initial_keys /\
      signature = sign key payload) \/
    exists signer payload,
      signature = sign (validator_private_key signer) payload /\
      cadence_honest_signature_sent_by_time
        tr t signer payload signature.

  Lemma cadence_byzantine_initial_key_has_byzantine_validator
      (key : PrivateKey) :
    In key cadence_concrete_byzantine_initial_keys ->
    exists v,
      In v validators /\
      node_is_honest v = false /\
      key = validator_private_key v.
  Proof.
    unfold cadence_concrete_byzantine_initial_keys.
    intros Hkey.
    apply List.in_map_iff in Hkey.
    destruct Hkey as [v [<- Hv]].
    apply List.filter_In in Hv as [Hvalidators Hbyzantine].
    apply Bool.negb_true_iff in Hbyzantine.
    exists v.
    repeat split; assumption.
  Qed.

  Lemma cadence_safe_signature_as_honest_has_direct_origin
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (signature : Sig) (signer : Validator)
      (payload : SigningPayloadT) :
    (forall v,
      registered_signer (validator_private_key v) = v) ->
    (forall key payload0 key' payload',
      sign key payload0 = sign key' payload' ->
      registered_signer key = registered_signer key' /\
      payload0 = payload') ->
    node_is_honest signer = true ->
    cadence_concrete_signature_safe tr t signature ->
    signature = sign (validator_private_key signer) payload ->
    cadence_honest_signature_sent_by_time
      tr t signer payload signature.
  Proof.
    intros Hregistered Hbinding Hhonest Hsafe Hsignature.
    destruct Hsafe as
      [[key [payload0 [Hkey Hbyzantine_signature]]]
      |[origin [payload0 [Horigin_signature Horigin]]]].
    {
      destruct (cadence_byzantine_initial_key_has_byzantine_validator key Hkey)
        as [byzantine [_ [Hbyzantine Hkey_eq]]].
      assert (Heq :
        sign key payload0 =
        sign (validator_private_key signer) payload) by congruence.
      destruct
        (Hbinding key payload0
           (validator_private_key signer) payload Heq)
        as [Howners _].
      rewrite Hkey_eq, !Hregistered in Howners.
      subst byzantine.
      congruence.
    }
    {
      assert (Heq :
        sign (validator_private_key origin) payload0 =
        sign (validator_private_key signer) payload) by congruence.
      destruct
        (Hbinding
           (validator_private_key origin) payload0
           (validator_private_key signer) payload Heq)
        as [Howners Hpayload].
      rewrite !Hregistered in Howners.
      subst origin payload0.
      exact Horigin.
    }
  Qed.

  Definition cadence_slot_state_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (st : @McpSlotState Validator Root Chunk MerkleProof Share Sig) : Prop :=
    let R :=
      cadence_safe_signature_relation
        (cadence_concrete_signature_safe tr t) in
    Forall
      (fun chunk =>
        @ChunkMessage_R Validator Root Chunk MerkleProof Sig Sig
          R chunk chunk)
      (mss_chunks st) /\
    Forall
      (fun chunk =>
        @ChunkMessage_R Validator Root Chunk MerkleProof Sig Sig
          R chunk chunk)
      (mss_vote_chunks st) /\
    Forall
      (fun vote =>
        @VoteMessage_R Validator Root Chunk MerkleProof Share Sig Sig
          R vote vote)
      (mss_votes st) /\
    Forall
      (fun item =>
        @EvidenceItem_R Validator Root Sig Sig R item item)
      (mss_evidence st) /\
    Forall
      (fun vote =>
        @FallbackVoteMessage_R Validator Root Sig Sig R vote vote)
      (mss_fallback_votes st) /\
    Forall
      (fun vote =>
        @CommitVoteRecord_R Validator Root Sig Sig R vote vote)
      (mss_commit_votes st) /\
    Forall
      (fun vote =>
        @FallbackCommitVoteRecord_R Validator Root Sig Sig R vote vote)
      (mss_fallback_commit_votes st).

  Definition cadence_local_state_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (st : @McpLocalState Validator Payload Root Chunk MerkleProof
              Share Sig) : Prop :=
    Forall
      (fun item => cadence_slot_state_signatures_safe tr t (snd item))
      (mls_slots st).

  Definition cadence_node_state_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (st : @CadenceNodeState Validator Payload Root Chunk MerkleProof
              Share Sig CadenceByzantineDataT)
      : Prop :=
    match st with
    | CadenceHonestNodeState honest_state =>
        cadence_local_state_signatures_safe
          tr t (cls_chorus honest_state)
    | CadenceByzantineNodeState byzantine_state =>
        cadence_byzantine_state_safe
          (fun key => In key cadence_concrete_byzantine_initial_keys)
          (cadence_concrete_signature_safe tr t)
          byzantine_state
    end.

  Definition cadence_network_state_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (net : CadenceConcreteNetworkT) : Prop :=
    forall v,
      cadence_node_state_signatures_safe tr t (tn_state net v).

  Definition cadence_network_packets_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (net : CadenceConcreteNetworkT) : Prop :=
    forall packet,
      In packet (tn_packets net) ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) (tp_body packet).

  Definition cadence_event_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (ev : CadenceConcreteEventT) : Prop :=
    forall packet,
      In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) (tp_body packet).

  Definition cadence_event_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (ev : CadenceConcreteEventT) : Prop :=
    forall v output,
      @event_outputs CadenceConcreteTimedParamsT v output ev ->
      cadence_output_signatures_safe
        (cadence_concrete_signature_safe tr t) output.

  Definition cadence_trace_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime) : Prop :=
    (forall ev,
      In ev tr -> cadence_event_sent_signatures_safe tr t ev) /\
    forall ev,
      In ev tr -> cadence_event_outputs_signatures_safe tr t ev.

  Lemma cadence_initial_slot_state_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime) (s : SlotT) :
    cadence_slot_state_signatures_safe tr t (initial_slot_state s).
  Proof.
    unfold cadence_slot_state_signatures_safe, initial_slot_state.
    simpl.
    repeat split; constructor.
  Qed.

  Lemma cadence_lookup_slot_state_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (states : list
        (SlotT * @McpSlotState Validator Root Chunk MerkleProof Share Sig))
      (s : SlotT) (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    Forall
      (fun item => cadence_slot_state_signatures_safe tr t (snd item))
      states ->
    lookup_slot_state s states = Some slot_state ->
    cadence_slot_state_signatures_safe tr t slot_state.
  Proof.
    intros Hsafe.
    induction Hsafe as [|[s' st] rest Hst Hrest IH]; simpl.
    {
      discriminate.
    }
    case_bool_decide; simpl in *.
    {
      intros Heq.
      inversion Heq; subst.
      exact Hst.
    }
    {
      apply IH.
    }
  Qed.

  Lemma cadence_get_slot_state_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (st : @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig)
      (s : SlotT) :
    cadence_local_state_signatures_safe tr t st ->
    cadence_slot_state_signatures_safe tr t (get_slot_state s st).
  Proof.
    intros Hsafe.
    unfold get_slot_state.
    destruct (lookup_slot_state s (mls_slots st)) as [slot_state|] eqn:Hlookup.
    {
      eapply cadence_lookup_slot_state_signatures_safe; eauto.
    }
    {
      apply cadence_initial_slot_state_signatures_safe.
    }
  Qed.

  Lemma cadence_upsert_slot_state_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (states : list
        (SlotT * @McpSlotState Validator Root Chunk MerkleProof Share Sig))
      (s : SlotT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    cadence_slot_state_signatures_safe tr t slot_state ->
    Forall
      (fun item => cadence_slot_state_signatures_safe tr t (snd item))
      states ->
    Forall
      (fun item => cadence_slot_state_signatures_safe tr t (snd item))
      (upsert_slot_state s slot_state states).
  Proof.
    intros Hslot Hstates.
    induction Hstates as [|[s' st] rest Hst Hrest IH]; simpl.
    {
      constructor.
      {
        simpl.
        exact Hslot.
      }
      {
        constructor.
      }
    }
    case_bool_decide; simpl in *.
    {
      constructor; assumption.
    }
    {
      constructor.
      {
        exact Hst.
      }
      {
        apply IH.
      }
    }
  Qed.

  Lemma cadence_put_slot_state_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (st : @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig)
      (s : SlotT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    cadence_local_state_signatures_safe tr t st ->
    cadence_slot_state_signatures_safe tr t slot_state ->
    cadence_local_state_signatures_safe tr t
      (put_slot_state s slot_state st).
  Proof.
    intros Hstate Hslot.
    unfold cadence_local_state_signatures_safe, put_slot_state.
    simpl.
    apply cadence_upsert_slot_state_signatures_safe; assumption.
  Qed.

  Lemma cadence_update_slot_state_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (st : @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig)
      (s : SlotT)
      (f : @McpSlotState Validator Root Chunk MerkleProof Share Sig ->
           @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    cadence_local_state_signatures_safe tr t st ->
    (forall slot_state,
      cadence_slot_state_signatures_safe tr t slot_state ->
      cadence_slot_state_signatures_safe tr t (f slot_state)) ->
    cadence_local_state_signatures_safe tr t
      (update_slot_state s f st).
  Proof.
    intros Hstate Hf.
    unfold update_slot_state.
    apply cadence_put_slot_state_signatures_safe.
    {
      exact Hstate.
    }
    {
      apply Hf.
      apply cadence_get_slot_state_signatures_safe.
      exact Hstate.
    }
  Qed.

  Ltac cadence_open_slot_signature_safety Hsafe :=
    unfold cadence_slot_state_signatures_safe in Hsafe |- *;
    cbn zeta in Hsafe |- *;
    destruct Hsafe as
      [Hchunks [Hvote_chunks [Hvotes [Hevidence
        [Hfallback_votes [Hcommit_votes Hfallback_commit_votes]]]]]].

  Lemma cadence_forall2_self_to_forall
      {A : Type} (R : A -> A -> Prop) (xs : list A) :
    Forall2 R xs xs -> Forall (fun x => R x x) xs.
  Proof.
    intros Hrelated.
    induction xs as [|x xs IH].
    {
      constructor.
    }
    {
      inversion Hrelated; subst.
      constructor.
      {
        assumption.
      }
      {
        apply IH.
        assumption.
      }
    }
  Qed.

  Lemma cadence_forall_to_forall2_self
      {A : Type} (R : A -> A -> Prop) (xs : list A) :
    Forall (fun x => R x x) xs -> Forall2 R xs xs.
  Proof.
    induction 1 as [|x xs Hx _ IH].
    {
      constructor.
    }
    {
      constructor; assumption.
    }
  Qed.

  Lemma cadence_signature_safe_from_honest_sent
      (tr : list CadenceConcreteEventT) (t event_time : GlobalTime)
      (ev : CadenceConcreteEventT)
      (signer dst : Validator) (payload : SigningPayloadT)
      (signature : Sig) (msg : CadenceMessageT)
      (sent : list (Validator * CadenceMessageT))
      (new_packets : list CadenceConcretePacketT)
      (next next' : nat) :
    node_is_honest signer = true ->
    signature = sign (validator_private_key signer) payload ->
    @cadence_direct_signed_payload signer payload signature msg ->
    In (dst, msg) sent ->
    @tag_packets_from CadenceConcreteTimedParamsT
      event_time next signer sent = (new_packets, next') ->
    @event_sent_packets CadenceConcreteTimedParamsT ev = new_packets ->
    In ev tr ->
    te_time ev <= t ->
    cadence_concrete_signature_safe tr t signature.
  Proof.
    intros Hhonest Hsignature Hdirect Hin_sent Htag Hsent_packets Hin_ev Htime.
    right.
    exists signer, payload.
    split.
    {
      exact Hsignature.
    }
    split.
    {
      exact Hhonest.
    }
    destruct
      (@tag_packets_from_out CadenceConcreteTimedParamsT
         event_time next signer sent new_packets next'
         dst msg Htag Hin_sent)
      as [packet [Hin_packet
        [Hsender [Hdst [Hbody Hsent_at]]]]].
    exists ev, packet.
    repeat split.
    {
      exact Hin_ev.
    }
    {
      exact Htime.
    }
    {
      rewrite Hsent_packets.
      exact Hin_packet.
    }
    {
      eapply tag_packets_from_sender; eauto.
    }
    {
      rewrite Hbody.
      exact Hdirect.
    }
  Qed.

  Lemma cadence_record_chunk_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (eligible : bool) (chunk : ChunkMessageT)
      (st : @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t)
      ((CMsgChorus (MMsgChunk chunk)) : CadenceMessageT) ->
    cadence_slot_state_signatures_safe tr t st ->
    cadence_slot_state_signatures_safe tr t (record_chunk eligible chunk st).
  Proof.
    intros Hchunk Hsafe.
    inversion Hchunk; subst.
    match goal with
    | H : ConcreteMcpMessage_R _ _ _ |- _ =>
        inversion H; subst
    end.
    cadence_open_slot_signature_safety Hsafe.
    unfold record_chunk.
    destruct (chunk_seen chunk (mss_chunks st)); simpl.
    {
      repeat split; assumption.
    }
    {
      destruct eligible; simpl.
      {
        destruct (chunk_seen chunk (mss_vote_chunks st)); simpl.
        {
          repeat split; try assumption.
          constructor; assumption.
        }
        {
          repeat split; try assumption;
            constructor; assumption.
        }
      }
      {
        repeat split; try assumption.
        constructor; assumption.
      }
    }
  Qed.

  Lemma cadence_record_vote_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (vote : VoteMessageT)
      (st : @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t)
      ((CMsgChorus (MMsgVote vote)) : CadenceMessageT) ->
    cadence_slot_state_signatures_safe tr t st ->
    cadence_slot_state_signatures_safe tr t (record_vote vote st).
  Proof.
    intros Hvote Hsafe.
    inversion Hvote; subst.
    match goal with
    | H : ConcreteMcpMessage_R _ _ _ |- _ =>
        inversion H; subst
    end.
    cadence_open_slot_signature_safety Hsafe.
    unfold record_vote.
    destruct (vote_seen vote (mss_votes st)); simpl.
    {
      repeat split; assumption.
    }
    {
      repeat split; try assumption.
      constructor; assumption.
    }
  Qed.

  Lemma cadence_record_commit_vote_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (vote : CommitVoteRecordT)
      (st : @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t)
      ((CMsgChorus (MMsgCommitVote vote)) : CadenceMessageT) ->
    cadence_slot_state_signatures_safe tr t st ->
    cadence_slot_state_signatures_safe tr t (record_commit_vote vote st).
  Proof.
    intros Hvote Hsafe.
    inversion Hvote; subst.
    match goal with
    | H : ConcreteMcpMessage_R _ _ _ |- _ =>
        inversion H; subst
    end.
    cadence_open_slot_signature_safety Hsafe.
    unfold record_commit_vote.
    destruct (commit_vote_seen vote (mss_commit_votes st)); simpl.
    {
      repeat split; assumption.
    }
    {
      repeat split; try assumption.
      constructor; assumption.
    }
  Qed.

  Lemma cadence_record_fallback_commit_vote_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (vote : FallbackCommitVoteRecordT)
      (st : @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t)
      ((CMsgChorus (MMsgFallbackCommitVote vote)) : CadenceMessageT) ->
    cadence_slot_state_signatures_safe tr t st ->
    cadence_slot_state_signatures_safe tr t
      (record_fallback_commit_vote vote st).
  Proof.
    intros Hvote Hsafe.
    inversion Hvote; subst.
    match goal with
    | H : ConcreteMcpMessage_R _ _ _ |- _ =>
        inversion H; subst
    end.
    cadence_open_slot_signature_safety Hsafe.
    unfold record_fallback_commit_vote.
    destruct
      (fallback_commit_vote_seen vote (mss_fallback_commit_votes st));
      simpl.
    {
      repeat split; assumption.
    }
    {
      repeat split; try assumption.
      constructor; assumption.
    }
  Qed.

  Lemma cadence_set_path_vote_fast_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (st : @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    cadence_slot_state_signatures_safe tr t st ->
    cadence_slot_state_signatures_safe tr t (set_path_vote_fast st).
  Proof.
    intros Hsafe.
    cadence_open_slot_signature_safety Hsafe.
    unfold set_path_vote_fast.
    simpl.
    repeat split; assumption.
  Qed.

  Lemma cadence_mark_slot_finalized_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (st : @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    cadence_slot_state_signatures_safe tr t st ->
    cadence_slot_state_signatures_safe tr t (mark_slot_finalized st).
  Proof.
    intros Hsafe.
    cadence_open_slot_signature_safety Hsafe.
    unfold mark_slot_finalized.
    simpl.
    repeat split; assumption.
  Qed.

  Lemma cadence_insert_evidence_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT)
      (item : Validator * @Evidence Validator Root Sig)
      (evidence : list (Validator * @Evidence Validator Root Sig)) :
    @EvidenceItem_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t))
      item item ->
    Forall
      (fun stored =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          stored stored)
      evidence ->
    Forall
      (fun stored =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          stored stored)
      (insert_evidence s item evidence).
  Proof.
    intros Hitem Hevidence.
    unfold insert_evidence.
    destruct item as [proposer item_evidence].
    destruct (evidence_for_slot_proposer s proposer item_evidence);
      [|exact Hevidence].
    destruct (lookup_evidence proposer evidence) as [old |];
      [destruct (bool_decide (evidence_rank old < evidence_rank item_evidence))
      |]; try exact Hevidence.
    all: constructor; assumption.
  Qed.

  Lemma cadence_merge_evidence_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT)
      (items evidence : list (Validator * @Evidence Validator Root Sig)) :
    Forall
      (fun item =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          item item)
      items ->
    Forall
      (fun item =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          item item)
      evidence ->
    Forall
      (fun item =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          item item)
      (merge_evidence s items evidence).
  Proof.
    intros Hitems.
    revert evidence.
    induction Hitems as [|item items Hitem _ IH]; intros evidence Hevidence;
      simpl.
    {
      exact Hevidence.
    }
    apply IH.
    eapply cadence_insert_evidence_signatures_safe; eauto.
  Qed.

  Lemma cadence_insert_fallback_harvested_evidence_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT)
      (item : Validator * @Evidence Validator Root Sig)
      (evidence : list (Validator * @Evidence Validator Root Sig)) :
    @EvidenceItem_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t))
      item item ->
    Forall
      (fun stored =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          stored stored)
      evidence ->
    Forall
      (fun stored =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          stored stored)
      (insert_fallback_harvested_evidence s item evidence).
  Proof.
    intros Hitem Hevidence.
    unfold insert_fallback_harvested_evidence.
    destruct (snd item); try exact Hevidence.
    eapply cadence_insert_evidence_signatures_safe; eauto.
  Qed.

  Lemma cadence_merge_fallback_harvested_evidence_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT)
      (items evidence : list (Validator * @Evidence Validator Root Sig)) :
    Forall
      (fun item =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          item item)
      items ->
    Forall
      (fun item =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          item item)
      evidence ->
    Forall
      (fun item =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          item item)
      (merge_fallback_harvested_evidence s items evidence).
  Proof.
    intros Hitems.
    revert evidence.
    induction Hitems as [|item items Hitem _ IH]; intros evidence Hevidence;
      simpl.
    {
      exact Hevidence.
    }
    apply IH.
    eapply cadence_insert_fallback_harvested_evidence_signatures_safe; eauto.
  Qed.

  Lemma cadence_record_fallback_vote_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (vote : FallbackVoteMessageT)
      (st : @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t)
      ((CMsgChorus (MMsgFallbackVote vote)) : CadenceMessageT) ->
    cadence_slot_state_signatures_safe tr t st ->
    cadence_slot_state_signatures_safe tr t (record_fallback_vote vote st).
  Proof.
    intros Hvote Hsafe.
    assert
      (Hvote_relation :
        @FallbackVoteMessage_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          vote vote).
    {
      inversion Hvote; subst.
      match goal with
      | H : ConcreteMcpMessage_R _ _ _ |- _ =>
          inversion H; subst; assumption
      end.
    }
    destruct Hvote_relation as
      [_Hslot _Hvoter Hvote_signature Hevidence_relation].
    assert
      (Hevidence_safe :
        Forall
          (fun item =>
            @EvidenceItem_R Validator Root Sig Sig
              (cadence_safe_signature_relation
                 (cadence_concrete_signature_safe tr t))
              item item)
          (fallback_vote_evidence vote)).
    {
      eapply cadence_forall2_self_to_forall.
      exact Hevidence_relation.
    }
    cadence_open_slot_signature_safety Hsafe.
    unfold record_fallback_vote.
    destruct (fallback_vote_seen vote (mss_fallback_votes st)); simpl.
    {
      repeat split; assumption.
    }
    {
      repeat split; try assumption.
      {
        eapply cadence_merge_fallback_harvested_evidence_signatures_safe;
          eauto.
      }
      {
        constructor.
        {
          constructor; try reflexivity; assumption.
        }
        {
          exact Hfallback_votes.
        }
      }
    }
  Qed.

  Lemma cadence_chunks_for_vote_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (s : SlotT) (chunks : list ChunkMessageT) :
    Forall
      (fun chunk =>
        @ChunkMessage_R Validator Root Chunk MerkleProof Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          chunk chunk)
      chunks ->
    Forall2
      (@ChunkMessage_R Validator Root Chunk MerkleProof Sig Sig
        (cadence_safe_signature_relation
           (cadence_concrete_signature_safe tr t)))
      (chunks_for_vote me s chunks) (chunks_for_vote me s chunks).
  Proof.
    intros Hchunks.
    apply cadence_forall_to_forall2_self.
    apply Forall_forall.
    intros chunk Hin.
    apply List.filter_In in Hin as [Hin _].
    rewrite Forall_forall in Hchunks.
    exact (Hchunks chunk Hin).
  Qed.

  Lemma cadence_vote_message_for_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (s : SlotT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig) :
    cadence_slot_state_signatures_safe tr t slot_state ->
    (forall proposer,
      In proposer (slot_proposers s) ->
      cadence_concrete_signature_safe tr t
        (cadence_validator_sign_entry me
          (entry_for_proposer me s (mss_vote_chunks slot_state) proposer))) ->
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t)
      ((CMsgChorus
          (MMsgVote
            (vote_message_for
              decrypt_share cadence_validator_sign_entry me s slot_state)))
       : CadenceMessageT).
  Proof.
    intros Hstate Hfresh.
    cadence_open_slot_signature_safety Hstate.
    constructor.
    constructor.
    constructor; simpl; try reflexivity.
    {
      apply cadence_forall_to_forall2_self.
      apply Forall_forall.
      intros signed Hin.
      unfold vote_message_for in Hin.
      simpl in Hin.
      unfold signed_entries_for_vote in Hin.
      apply in_map_iff in Hin as [proposer [<- Hin_proposer]].
      constructor; simpl; try reflexivity.
      split.
      {
        reflexivity.
      }
      {
        apply Hfresh.
        exact Hin_proposer.
      }
    }
    {
      unfold vote_message_for; simpl.
      eapply cadence_chunks_for_vote_signatures_safe.
      exact Hvote_chunks.
    }
  Qed.

  Lemma cadence_slot_vote_phase_step_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    slot_vote_phase_step
      validators decrypt_share cadence_validator_sign_entry
      me now s slot_state = (slot_state', sent) ->
    cadence_slot_state_signatures_safe tr t slot_state ->
    (forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus msg) : CadenceMessageT)) ->
    cadence_slot_state_signatures_safe tr t slot_state'.
  Proof.
    intros Hstep Hsafe Hsent.
    unfold slot_vote_phase_step in Hstep.
    case_bool_decide.
    {
      inversion Hstep; subst slot_state' sent; clear Hstep.
      assert
        (Hvote :
          cadence_message_signatures_safe
            (cadence_concrete_signature_safe tr t)
            ((CMsgChorus
               (MMsgVote
                 (vote_message_for
                   decrypt_share cadence_validator_sign_entry
                   me s slot_state))) : CadenceMessageT)).
      {
        apply (Hsent me).
        unfold broadcast.
        apply in_map_iff.
        exists me.
        split.
        {
          reflexivity.
        }
        {
          apply validators_all.
        }
      }
      inversion Hvote; subst.
      match goal with
      | H : ConcreteMcpMessage_R _ _ _ |- _ => inversion H; subst
      end.
      cadence_open_slot_signature_safety Hsafe.
      simpl.
      repeat split; try assumption.
      constructor; assumption.
    }
    {
      inversion Hstep; subst.
      exact Hsafe.
    }
  Qed.

  Lemma cadence_slot_fallback_phase_step_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (phase_gap0 : nat)
      (me : Validator) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    slot_fallback_phase_step
      validators phase_gap0
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      me now s slot_state = (slot_state', sent) ->
    cadence_slot_state_signatures_safe tr t slot_state ->
    (forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus msg) : CadenceMessageT)) ->
    cadence_slot_state_signatures_safe tr t slot_state'.
  Proof.
    intros Hstep Hsafe Hsent.
    unfold slot_fallback_phase_step in Hstep.
    case_bool_decide.
    {
      destruct
        (fallback_vote_and_messages_for
          validators fallback_reencoded_chunk
          fallback_reencoded_merkle_proof fallback_decoded_root
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot me s slot_state)
        as [fallback_vote sent_chunks] eqn:Hfallback.
      inversion Hstep; subst slot_state' sent; clear Hstep.
      assert
        (Hvote :
          cadence_message_signatures_safe
            (cadence_concrete_signature_safe tr t)
            ((CMsgChorus (MMsgFallbackVote fallback_vote))
             : CadenceMessageT)).
      {
        apply (Hsent me).
        apply in_or_app.
        right.
        unfold broadcast.
        apply in_map_iff.
        exists me.
        split.
        {
          reflexivity.
        }
        {
          apply validators_all.
        }
      }
      inversion Hvote; subst.
      match goal with
      | H : ConcreteMcpMessage_R _ _ _ |- _ => inversion H; subst
      end.
      match goal with
      | H : FallbackVoteMessage_R _ _ _ |- _ =>
          destruct H as [_ _ Hsignature Hnew_evidence]
      end.
      cadence_open_slot_signature_safety Hsafe.
      simpl.
      repeat split; try assumption.
      {
        eapply cadence_merge_evidence_signatures_safe.
        {
          eapply cadence_forall2_self_to_forall.
          exact Hnew_evidence.
        }
        {
          exact Hevidence.
        }
      }
      {
        constructor.
        {
          constructor; try reflexivity; assumption.
        }
        {
          exact Hfallback_votes.
        }
      }
    }
    {
      inversion Hstep; subst.
      exact Hsafe.
    }
  Qed.

  Lemma cadence_slot_mvba_phase_step_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (phase_gap0 : nat)
      (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig)) :
    slot_mvba_phase_step
      phase_gap0 cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock now s slot_state =
      (slot_state', outputs) ->
    cadence_slot_state_signatures_safe tr t slot_state ->
    cadence_slot_state_signatures_safe tr t slot_state'.
  Proof.
    intros Hstep Hsafe.
    unfold slot_mvba_phase_step in Hstep.
    case_bool_decide.
    {
      destruct (fast_metablock_from_evidence s (mss_evidence slot_state))
        as [fast_mb|] eqn:Hfast.
      {
        case_bool_decide.
        {
          inversion Hstep; subst.
          exact Hsafe.
        }
        {
          destruct
            (cadence_try_fallback_metablock
               s (mss_fallback_votes slot_state))
            as [fallback_mb|] eqn:Hfallback.
          {
            case_bool_decide; inversion Hstep; subst; exact Hsafe.
          }
          {
            inversion Hstep; subst; exact Hsafe.
          }
        }
      }
      {
        destruct
          (cadence_try_fallback_metablock s (mss_fallback_votes slot_state))
          as [fallback_mb|] eqn:Hfallback.
        {
          case_bool_decide; inversion Hstep; subst; exact Hsafe.
        }
        {
          inversion Hstep; subst; exact Hsafe.
        }
      }
    }
    {
      inversion Hstep; subst.
      exact Hsafe.
    }
  Qed.

  Lemma cadence_slot_phase_step_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (phase_gap0 : nat)
      (me : Validator) (s : SlotT)
      (st st' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    slot_phase_step
      validators phase_gap0
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s st = (outputs, st', sent) ->
    cadence_local_state_signatures_safe tr t st ->
    (forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus msg) : CadenceMessageT)) ->
    cadence_local_state_signatures_safe tr t st'.
  Proof.
    intros Hstep Hsafe Hsent.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (slot_vote_phase_step
          validators decrypt_share cadence_validator_sign_entry
          me now s (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote.
      destruct
        (slot_fallback_phase_step
          validators phase_gap0
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          fallback_decoded_root cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback.
      destruct
        (slot_mvba_phase_step
          phase_gap0 cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock now s slot_state2)
        as [slot_state3 outputs_mvba] eqn:Hmvba.
      inversion Hstep; subst st' outputs sent; clear Hstep.
      apply cadence_put_slot_state_signatures_safe.
      {
        exact Hsafe.
      }
      eapply cadence_slot_mvba_phase_step_preserves_signatures_safe.
      {
        exact Hmvba.
      }
      eapply cadence_slot_fallback_phase_step_preserves_signatures_safe.
      {
        exact Hfallback.
      }
      {
        eapply cadence_slot_vote_phase_step_preserves_signatures_safe.
        {
          exact Hvote.
        }
        {
          apply cadence_get_slot_state_signatures_safe.
          exact Hsafe.
        }
        {
          intros dst msg Hin.
          eapply (Hsent dst msg).
          apply in_or_app.
          left.
          exact Hin.
        }
      }
      {
        intros dst msg Hin.
        eapply (Hsent dst msg).
        apply in_or_app.
        right.
        exact Hin.
      }
    }
    {
      inversion Hstep; subst.
      exact Hsafe.
    }
  Qed.

  Lemma cadence_local_state_signatures_safe_of_slots_eq
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (st st' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig) :
    mls_slots st' = mls_slots st ->
    cadence_local_state_signatures_safe tr t st ->
    cadence_local_state_signatures_safe tr t st'.
  Proof.
    intros Hslots Hsafe.
    unfold cadence_local_state_signatures_safe in *.
    rewrite Hslots.
    exact Hsafe.
  Qed.

  Lemma cadence_emit_commit_outputs_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (mb : MetaBlockT)
      (st st' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig)) :
    emit_commit_outputs recover_proposals s mb st = (outputs, st') ->
    cadence_local_state_signatures_safe tr t st ->
    cadence_local_state_signatures_safe tr t st'.
  Proof.
    intros Hemit Hsafe.
    unfold emit_commit_outputs in Hemit.
    inversion Hemit; subst st' outputs.
    eapply cadence_local_state_signatures_safe_of_slots_eq.
    {
      reflexivity.
    }
    {
      exact Hsafe.
    }
  Qed.

  Lemma cadence_process_fast_metablock_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    process_fast_metablock validators recover_proposals
      cadence_validator_sign_commit_entries
      me s mb slot_state = (slot_state', outputs, sent) ->
    @MetaBlock_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t)) mb mb ->
    cadence_slot_state_signatures_safe tr t slot_state ->
    (forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus msg) : CadenceMessageT)) ->
    cadence_slot_state_signatures_safe tr t slot_state'.
  Proof.
    intros Hprocess Hmb Hsafe Hsent.
    destruct Hmb as [_ Hmb_evidence _].
    cadence_open_slot_signature_safety Hsafe.
    unfold process_fast_metablock in Hprocess.
    cbn zeta in Hprocess.
    case_bool_decide.
    {
      case_bool_decide.
      {
        inversion Hprocess; subst slot_state' outputs sent; clear Hprocess.
        assert
          (Hcommit_message :
            cadence_message_signatures_safe
              (cadence_concrete_signature_safe tr t)
              ((CMsgChorus
                 (MMsgCommitVote
                   (mkCommitVoteRecord s me (metablock_entries mb)
                     (cadence_validator_sign_commit_entries
                       me s (metablock_entries mb))))) : CadenceMessageT)).
        {
          apply (Hsent me).
          apply in_or_app.
          right.
          unfold broadcast.
          apply in_map_iff.
          exists me.
          split.
          {
            reflexivity.
          }
          {
            apply validators_all.
          }
        }
        apply cadence_set_path_vote_fast_signatures_safe.
        apply cadence_record_commit_vote_signatures_safe.
        {
          exact Hcommit_message.
        }
        simpl.
        repeat split; try assumption.
        eapply cadence_merge_evidence_signatures_safe.
        {
          eapply cadence_forall2_self_to_forall.
          exact Hmb_evidence.
        }
        {
          exact Hevidence.
        }
      }
      {
        inversion Hprocess; subst slot_state' outputs sent; clear Hprocess.
        simpl.
        repeat split; try assumption.
        eapply cadence_merge_evidence_signatures_safe.
        {
          eapply cadence_forall2_self_to_forall.
          exact Hmb_evidence.
        }
        {
          exact Hevidence.
        }
      }
    }
    {
      inversion Hprocess; subst slot_state' outputs sent; clear Hprocess.
      simpl.
      repeat split; try assumption.
      eapply cadence_merge_evidence_signatures_safe.
      {
        eapply cadence_forall2_self_to_forall.
        exact Hmb_evidence.
      }
      {
        exact Hevidence.
      }
    }
  Qed.

  Lemma cadence_process_fast_metablock_and_due_mvba_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (phase_gap0 : nat)
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    process_fast_metablock_and_due_mvba
      validators phase_gap0 recover_proposals
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s mb slot_state = (slot_state', outputs, sent) ->
    @MetaBlock_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t)) mb mb ->
    cadence_slot_state_signatures_safe tr t slot_state ->
    (forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus msg) : CadenceMessageT)) ->
    cadence_slot_state_signatures_safe tr t slot_state'.
  Proof.
    intros Hprocess Hmb Hsafe Hsent.
    unfold process_fast_metablock_and_due_mvba in Hprocess.
    destruct
      (process_fast_metablock validators recover_proposals
        cadence_validator_sign_commit_entries me s mb slot_state)
      as [[slot_state1 outputs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
        phase_gap0 cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock now s slot_state1)
      as [slot_state2 outputs_mvba] eqn:Hmvba.
    inversion Hprocess; subst slot_state' outputs sent; clear Hprocess.
    eapply cadence_slot_mvba_phase_step_preserves_signatures_safe.
    {
      exact Hmvba.
    }
    eapply cadence_process_fast_metablock_preserves_signatures_safe.
    {
      exact Hfast.
    }
    {
      exact Hmb.
    }
    {
      exact Hsafe.
    }
    {
      exact Hsent.
    }
  Qed.

  Lemma cadence_set_pending_proposals_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (pending : list ProposalT)
      (st : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig) :
    cadence_local_state_signatures_safe tr t st ->
    cadence_local_state_signatures_safe tr t
      (set_pending_proposals pending st).
  Proof.
    intros Hsafe.
    eapply cadence_local_state_signatures_safe_of_slots_eq.
    {
      reflexivity.
    }
    {
      exact Hsafe.
    }
  Qed.

  Lemma cadence_add_pending_proposal_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (proposal : ProposalT)
      (st : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig) :
    cadence_local_state_signatures_safe tr t st ->
    cadence_local_state_signatures_safe tr t
      (add_pending_proposal proposal st).
  Proof.
    intros Hsafe.
    unfold add_pending_proposal.
    destruct (pending_proposal_seen proposal (mls_pending_proposals st)).
    {
      exact Hsafe.
    }
    {
      apply cadence_set_pending_proposals_preserves_signatures_safe.
      exact Hsafe.
    }
  Qed.

  Lemma cadence_add_open_slot_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT)
      (st : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig) :
    cadence_local_state_signatures_safe tr t st ->
    cadence_local_state_signatures_safe tr t (add_open_slot s st).
  Proof.
    intros Hsafe.
    unfold add_open_slot.
    destruct (slot_opened s st).
    {
      exact Hsafe.
    }
    {
      simpl.
      apply cadence_put_slot_state_signatures_safe.
      {
        exact Hsafe.
      }
      {
        apply cadence_get_slot_state_signatures_safe.
        exact Hsafe.
      }
    }
  Qed.

  Lemma cadence_mark_skipped_many_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (slot_numbers : list nat)
      (st : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig) :
    cadence_local_state_signatures_safe tr t st ->
    cadence_local_state_signatures_safe tr t
      (mark_skipped_many slot_numbers st).
  Proof.
    intros Hsafe.
    eapply cadence_local_state_signatures_safe_of_slots_eq.
    {
      reflexivity.
    }
    {
      exact Hsafe.
    }
  Qed.

  Lemma cadence_open_slot_and_skip_lower_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT)
      (st : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig) :
    cadence_local_state_signatures_safe tr t st ->
    cadence_local_state_signatures_safe tr t
      (open_slot_and_skip_lower s st).
  Proof.
    intros Hsafe.
    unfold open_slot_and_skip_lower.
    apply cadence_mark_skipped_many_preserves_signatures_safe.
    apply cadence_add_open_slot_preserves_signatures_safe.
    exact Hsafe.
  Qed.

  Lemma cadence_honest_input_handler_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator)
      (inp : @McpInput Validator Payload Root Sig MvbaCert)
      (st st' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    honest_input_handler validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_mvba_input valid_mvba_certificate
      me inp st = (outputs, st', sent) ->
    cadence_local_state_signatures_safe tr t st ->
    (forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus msg) : CadenceMessageT)) ->
    cadence_local_state_signatures_safe tr t st'.
  Proof.
    intros Hhandler Hsafe Hsent.
    unfold honest_input_handler in Hhandler.
    destruct inp as [proposal | s | s mb cert].
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
      {
        apply cadence_add_pending_proposal_preserves_signatures_safe.
        exact Hsafe.
      }
      {
        exact Hsafe.
      }
    }
    {
      destruct (slot_opened s st || slot_resolved s st);
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
      {
        exact Hsafe.
      }
      {
        apply cadence_open_slot_and_skip_lower_preserves_signatures_safe.
        exact Hsafe.
      }
    }
    {
      case_bool_decide.
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        apply cadence_put_slot_state_signatures_safe.
        {
          exact Hsafe.
        }
        {
          assert
            (Hvote_safe :
              cadence_message_signatures_safe
                (cadence_concrete_signature_safe tr t)
                ((CMsgChorus
                   (MMsgFallbackCommitVote
                     (mkFallbackCommitVoteRecord
                       s me (metablock_entries mb)
                       (cadence_validator_sign_fallback_entry
                         me (fallback_commit_marker me s))
                       (cadence_validator_sign_commit_entries
                         me s (metablock_entries mb)))))
                 : CadenceMessageT)).
          {
            apply (Hsent me).
            unfold broadcast.
            apply in_map_iff.
            exists me.
            split.
            {
              reflexivity.
            }
            {
              apply validators_all.
            }
          }
          inversion Hvote_safe; subst.
          match goal with
          | H : ConcreteMcpMessage_R _ _ _ |- _ => inversion H; subst
          end.
          assert
            (Hslot_safe :
              cadence_slot_state_signatures_safe
                tr t (get_slot_state s st)).
          {
            apply cadence_get_slot_state_signatures_safe.
            exact Hsafe.
          }
          cadence_open_slot_signature_safety Hslot_safe.
          simpl.
          repeat split; try assumption.
          constructor; assumption.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hsafe.
      }
    }
  Qed.

  Lemma cadence_slot_start_timer_step_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator) (s : SlotT)
      (st st' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert))
      (timer_commands : list (timer_command (@McpTimer Validator))) :
    slot_start_timer_step
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof cadence_validator_sign_proposal_root
      me now s st = (outputs, st', sent, timer_commands) ->
    cadence_local_state_signatures_safe tr t st ->
    cadence_local_state_signatures_safe tr t st'.
  Proof.
    intros Hhandler Hsafe.
    unfold slot_start_timer_step in Hhandler.
    destruct
      (partition_due_proposals
        validators network_delta proposal_root proposal_chunk
        proposal_merkle_proof cadence_validator_sign_proposal_root
        me now st (mls_pending_proposals st))
      as [remaining sent_proposals].
    inversion Hhandler; subst outputs st' sent timer_commands; clear Hhandler.
    apply cadence_set_pending_proposals_preserves_signatures_safe.
    exact Hsafe.
  Qed.

  Lemma cadence_mcp_honest_timer_handler_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator) (tm : @McpTimer Validator)
      (st st' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert))
      (timer_commands : list (timer_command (@McpTimer Validator))) :
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      now me tm st = (outputs, st', sent, timer_commands) ->
    cadence_local_state_signatures_safe tr t st ->
    (forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus msg) : CadenceMessageT)) ->
    cadence_local_state_signatures_safe tr t st'.
  Proof.
    intros Hhandler Hsafe Hsent.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [s | s | s | s].
    {
      eapply cadence_slot_start_timer_step_preserves_signatures_safe; eauto.
    }
    all: destruct
      (slot_phase_step validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root cadence_validator_sign_entry
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock me now s st)
      as [[phase_outputs phase_state] phase_sent] eqn:Hphase;
      inversion Hhandler; subst outputs st' sent timer_commands; clear Hhandler;
      eapply cadence_slot_phase_step_preserves_signatures_safe; eauto.
  Qed.

  Lemma cadence_signed_entries_from_votes_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (votes : list VoteMessageT) :
    Forall
      (fun vote =>
        @VoteMessage_R Validator Root Chunk MerkleProof Share Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          vote vote)
      votes ->
    Forall
      (fun signed =>
        @SignedEntry_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          signed signed)
      (signed_entries_from_votes votes).
  Proof.
    intros Hvotes.
    apply Forall_forall.
    intros signed Hin.
    unfold signed_entries_from_votes in Hin.
    apply in_flat_map in Hin as [vote [Hvote_in Hsigned_in]].
    rewrite Forall_forall in Hvotes.
    specialize (Hvotes vote Hvote_in).
    destruct Hvotes as [_ _ Hentries _ _].
    pose proof (cadence_forall2_self_to_forall Hentries) as Hentries_safe.
    rewrite Forall_forall in Hentries_safe.
    exact (Hentries_safe signed Hsigned_in).
  Qed.

  Lemma cadence_deduplicate_signed_entries_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (entries : list SignedEntryT) :
    Forall
      (fun signed =>
        @SignedEntry_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          signed signed)
      entries ->
    Forall
      (fun signed =>
        @SignedEntry_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          signed signed)
      (deduplicate_signed_entries entries).
  Proof.
    induction 1 as [|entry entries Hentry _ IH]; simpl.
    {
      constructor.
    }
    destruct
      (existsb
         (signed_entry_has_voter (signed_entry_voter entry))
         (deduplicate_signed_entries entries)).
    {
      exact IH.
    }
    {
      constructor; assumption.
    }
  Qed.

  Lemma cadence_signed_entries_matching_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (entry : EntryT) (entries : list SignedEntryT) :
    Forall
      (fun signed =>
        @SignedEntry_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          signed signed)
      entries ->
    Forall
      (fun signed =>
        @SignedEntry_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          signed signed)
      (signed_entries_matching entry entries).
  Proof.
    intros Hsafe.
    unfold signed_entries_matching.
    apply cadence_deduplicate_signed_entries_signatures_safe.
    apply Forall_forall.
    intros signed Hin.
    apply List.filter_In in Hin as [Hin _].
    rewrite Forall_forall in Hsafe.
    exact (Hsafe signed Hin).
  Qed.

  Lemma cadence_first_fast_qc_from_entries_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (proposer : Validator)
      (candidates all_entries : list SignedEntryT)
      (evidence : @Evidence Validator Root Sig) :
    Forall
      (fun signed =>
        @SignedEntry_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          signed signed)
      candidates ->
    Forall
      (fun signed =>
        @SignedEntry_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          signed signed)
      all_entries ->
    first_fast_qc_for_proposer
      validators cadence_validator_sign_entry
      s proposer candidates all_entries = Some evidence ->
    @Evidence_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t))
      evidence evidence.
  Proof.
    intros Hcandidates Hall.
    induction Hcandidates as [|candidate candidates _ _ IH]; simpl.
    {
      discriminate.
    }
    destruct
      (bool_decide
         (entry_slot (signed_entry_entry candidate) = s /\
          entry_proposer (signed_entry_entry candidate) = proposer) &&
       fast_qc_valid validators cadence_validator_sign_entry
         (signed_entry_entry candidate)
         (signed_entries_matching
            (signed_entry_entry candidate) all_entries)) eqn:Hvalid.
    {
      intros Heq.
      inversion Heq; subst evidence.
      constructor.
      apply cadence_forall_to_forall2_self.
      apply cadence_signed_entries_matching_signatures_safe.
      exact Hall.
    }
    {
      apply IH.
    }
  Qed.

  Lemma cadence_fast_evidence_from_votes_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (all_entries : list SignedEntryT)
      (proposers : list Validator)
      (evidence : list (Validator * @Evidence Validator Root Sig)) :
    Forall
      (fun signed =>
        @SignedEntry_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          signed signed)
      all_entries ->
    fast_evidence_from_votes_for_proposers
      validators cadence_validator_sign_entry
      s all_entries proposers = Some evidence ->
    Forall
      (fun item =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          item item)
      evidence.
  Proof.
    intros Hall.
    revert evidence.
    induction proposers as [|proposer proposers IH]; simpl; intros evidence.
    {
      intros Heq.
      inversion Heq; constructor.
    }
    destruct
      (first_fast_qc_for_proposer
        validators cadence_validator_sign_entry
        s proposer all_entries all_entries)
      as [first|] eqn:Hfirst;
      destruct
        (fast_evidence_from_votes_for_proposers
          validators cadence_validator_sign_entry
          s all_entries proposers)
        as [rest|] eqn:Hrest;
      try discriminate.
    intros Heq.
    inversion Heq; subst evidence.
    constructor.
    {
      split.
      {
        reflexivity.
      }
      {
        eapply cadence_first_fast_qc_from_entries_signatures_safe; eauto.
      }
    }
    {
      eapply IH; eauto.
    }
  Qed.

  Lemma cadence_try_fast_metablock_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (votes : list VoteMessageT) (mb : MetaBlockT) :
    Forall
      (fun vote =>
        @VoteMessage_R Validator Root Chunk MerkleProof Share Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          vote vote)
      votes ->
    cadence_try_fast_metablock s votes = Some mb ->
    @MetaBlock_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t))
      mb mb.
  Proof.
    intros Hvotes Htry.
    unfold cadence_try_fast_metablock in Htry.
    unfold try_concrete_fast_metablock in Htry.
    destruct
      (fast_evidence_from_votes_for_proposers
        validators cadence_validator_sign_entry
        s (signed_entries_from_votes votes) (slot_proposers s))
      as [evidence|] eqn:Hevidence; try discriminate.
    inversion Htry; subst mb.
    constructor; simpl.
    {
      reflexivity.
    }
    {
      apply cadence_forall_to_forall2_self.
      eapply cadence_fast_evidence_from_votes_signatures_safe.
      {
        apply cadence_signed_entries_from_votes_signatures_safe.
        exact Hvotes.
      }
      {
        exact Hevidence.
      }
    }
    {
      exact I.
    }
  Qed.

  Lemma cadence_emit_and_mark_finalized_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (mb : MetaBlockT)
      (st emitted : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig)) :
    emit_commit_outputs recover_proposals s mb st = (outputs, emitted) ->
    cadence_local_state_signatures_safe tr t st ->
    cadence_local_state_signatures_safe tr t
      (update_slot_state s mark_slot_finalized emitted).
  Proof.
    intros Hemit Hsafe.
    apply cadence_update_slot_state_signatures_safe.
    {
      eapply cadence_emit_commit_outputs_preserves_signatures_safe; eauto.
    }
    {
      intros slot_state Hslot.
      apply cadence_mark_slot_finalized_signatures_safe.
      exact Hslot.
    }
  Qed.

  Lemma cadence_honest_net_handler_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me src : Validator)
      (msg : @McpMessage Validator Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert)
      (st st' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t)
      ((CMsgChorus msg) : CadenceMessageT) ->
    cadence_local_state_signatures_safe tr t st ->
    (forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus sent_msg) : CadenceMessageT)) ->
    cadence_local_state_signatures_safe tr t st'.
  Proof.
    intros Hhandler Hmsg Hsafe Hsent.
    unfold honest_net_handler in Hhandler.
    destruct msg as
      [chunk | vote | s mb | vote | s entries cert | vote | vote
      | s entries cert | s mb cert].
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid.
      {
        case_bool_decide.
        {
          destruct (bool_decide (chunk_message_recipient chunk = me));
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
          all: apply cadence_put_slot_state_signatures_safe.
          all: try exact Hsafe.
          all: eapply cadence_record_chunk_signatures_safe.
          all: try exact Hmsg.
          all: apply cadence_get_slot_state_signatures_safe; exact Hsafe.
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hsafe.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hsafe.
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (vote_message_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember
          (if vote_seen vote (mss_votes slot_state0)
           then slot_state0
           else record_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hslot_safe : cadence_slot_state_signatures_safe tr t slot_state).
        {
          subst slot_state.
          destruct (vote_seen vote (mss_votes slot_state0)).
          {
            subst slot_state0.
            apply cadence_get_slot_state_signatures_safe.
            exact Hsafe.
          }
          {
            apply cadence_record_vote_signatures_safe.
            {
              exact Hmsg.
            }
            {
              subst slot_state0.
              apply cadence_get_slot_state_signatures_safe.
              exact Hsafe.
            }
          }
        }
        assert
          (Hlocal_safe :
            cadence_local_state_signatures_safe tr t
              (put_slot_state (vote_message_slot vote) slot_state st)).
        {
          apply cadence_put_slot_state_signatures_safe; assumption.
        }
        destruct
          (cadence_try_fast_metablock
            (vote_message_slot vote) (mss_votes slot_state))
          as [fast_mb|] eqn:Hfast.
        {
          case_bool_decide.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                validators network_delta recover_proposals
                cadence_validator_sign_commit_entries
                cadence_valid_fast_metablock cadence_valid_mvba_input
                cadence_try_fallback_metablock
                me now (vote_message_slot vote) fast_mb slot_state)
              as [[slot_state' phase_outputs] phase_sent] eqn:Hprocess.
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            apply cadence_put_slot_state_signatures_safe.
            {
              exact Hsafe.
            }
            eapply
              cadence_process_fast_metablock_and_due_mvba_preserves_signatures_safe.
            {
              exact Hprocess.
            }
            {
              eapply cadence_try_fast_metablock_signatures_safe.
              {
                pose proof Hslot_safe as Hslot_fields.
                cadence_open_slot_signature_safety Hslot_fields.
                exact Hvotes.
              }
              {
                exact Hfast.
              }
            }
            {
              exact Hslot_safe.
            }
            {
              exact Hsent.
            }
          }
          {
            destruct
              (slot_phase_step
                validators network_delta
                fallback_reencoded_chunk fallback_reencoded_merkle_proof
                decrypt_share fallback_decoded_root
                cadence_validator_sign_entry
                cadence_validator_sign_fallback_entry
                cadence_validator_sign_fallback_slot
                cadence_valid_fast_metablock cadence_valid_mvba_input
                cadence_try_fallback_metablock
                me now (vote_message_slot vote)
                (put_slot_state (vote_message_slot vote) slot_state st))
              as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply cadence_slot_phase_step_preserves_signatures_safe; eauto.
          }
        }
        {
          destruct
            (slot_phase_step
              validators network_delta
              fallback_reencoded_chunk fallback_reencoded_merkle_proof
              decrypt_share fallback_decoded_root
              cadence_validator_sign_entry
              cadence_validator_sign_fallback_entry
              cadence_validator_sign_fallback_slot
              cadence_valid_fast_metablock cadence_valid_mvba_input
              cadence_try_fallback_metablock
              me now (vote_message_slot vote)
              (put_slot_state (vote_message_slot vote) slot_state st))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          eapply cadence_slot_phase_step_preserves_signatures_safe; eauto.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hsafe.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (process_fast_metablock_and_due_mvba
            validators network_delta recover_proposals
            cadence_validator_sign_commit_entries
            cadence_valid_fast_metablock cadence_valid_mvba_input
            cadence_try_fallback_metablock me now s mb
            (get_slot_state s st))
          as [[slot_state' phase_outputs] phase_sent] eqn:Hprocess.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        apply cadence_put_slot_state_signatures_safe.
        {
          exact Hsafe.
        }
        eapply
          cadence_process_fast_metablock_and_due_mvba_preserves_signatures_safe.
        {
          exact Hprocess.
        }
        {
          inversion Hmsg; subst.
          match goal with
          | H : ConcreteMcpMessage_R _ _ _ |- _ => inversion H; subst
          end.
          assumption.
        }
        {
          apply cadence_get_slot_state_signatures_safe.
          exact Hsafe.
        }
        {
          exact Hsent.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hsafe.
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (commit_vote_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember (record_commit_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hslot_safe : cadence_slot_state_signatures_safe tr t slot_state).
        {
          subst slot_state slot_state0.
          apply cadence_record_commit_vote_signatures_safe.
          {
            exact Hmsg.
          }
          {
            apply cadence_get_slot_state_signatures_safe.
            exact Hsafe.
          }
        }
        assert
          (Hlocal_safe :
            cadence_local_state_signatures_safe tr t
              (put_slot_state (commit_vote_slot vote) slot_state st)).
        {
          apply cadence_put_slot_state_signatures_safe; assumption.
        }
        destruct
          (cadence_try_fast_commit_certificate
            (commit_vote_slot vote) (commit_vote_entries vote)
            (mss_commit_votes slot_state)) as [fast_cert|] eqn:Hcert.
        {
          case_bool_decide.
          {
            destruct
              (emit_commit_outputs recover_proposals
                (commit_vote_slot vote)
                (mkMetaBlock
                   (commit_vote_slot vote)
                   (List.map
                      (fun entry =>
                         (entry_proposer entry, EvidenceFastQC entry []))
                      (commit_vote_entries vote))
                   None)
                (put_slot_state (commit_vote_slot vote) slot_state st))
              as [commit_outputs emitted] eqn:Hemit.
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply cadence_emit_and_mark_finalized_preserves_signatures_safe;
              eauto.
          }
          {
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            exact Hlocal_safe.
          }
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hlocal_safe.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hsafe.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (emit_commit_outputs recover_proposals s
            (mkMetaBlock s
              (List.map
                (fun entry =>
                   (entry_proposer entry, EvidenceFastQC entry []))
                entries)
              None) st)
          as [commit_outputs emitted] eqn:Hemit.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply cadence_emit_and_mark_finalized_preserves_signatures_safe;
          eauto.
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hsafe.
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (fallback_vote_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember (record_fallback_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hslot_safe : cadence_slot_state_signatures_safe tr t slot_state).
        {
          subst slot_state slot_state0.
          apply cadence_record_fallback_vote_signatures_safe.
          {
            exact Hmsg.
          }
          {
            apply cadence_get_slot_state_signatures_safe.
            exact Hsafe.
          }
        }
        assert
          (Hlocal_safe :
            cadence_local_state_signatures_safe tr t
              (put_slot_state (fallback_vote_slot vote) slot_state st)).
        {
          apply cadence_put_slot_state_signatures_safe; assumption.
        }
        destruct
          (slot_phase_step
            validators network_delta
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share fallback_decoded_root
            cadence_validator_sign_entry
            cadence_validator_sign_fallback_entry
            cadence_validator_sign_fallback_slot
            cadence_valid_fast_metablock cadence_valid_mvba_input
            cadence_try_fallback_metablock
            me now (fallback_vote_slot vote)
            (put_slot_state (fallback_vote_slot vote) slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply cadence_slot_phase_step_preserves_signatures_safe; eauto.
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hsafe.
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (fallback_commit_vote_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember (record_fallback_commit_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hslot_safe : cadence_slot_state_signatures_safe tr t slot_state).
        {
          subst slot_state slot_state0.
          apply cadence_record_fallback_commit_vote_signatures_safe.
          {
            exact Hmsg.
          }
          {
            apply cadence_get_slot_state_signatures_safe.
            exact Hsafe.
          }
        }
        assert
          (Hlocal_safe :
            cadence_local_state_signatures_safe tr t
              (put_slot_state
                (fallback_commit_vote_slot vote) slot_state st)).
        {
          apply cadence_put_slot_state_signatures_safe; assumption.
        }
        destruct
          (try_fallback_commit_certificate
            validators cadence_validator_sign_fallback_entry
            cadence_validator_sign_commit_entries
            (fallback_commit_vote_slot vote)
            (fallback_commit_vote_entries vote)
            (mss_fallback_commit_votes slot_state))
          as [fallback_cert|] eqn:Hcert.
        {
          destruct
            (fallback_commit_certificate_valid
              validators cadence_validator_sign_fallback_entry
              cadence_validator_sign_commit_entries
              (fallback_commit_vote_slot vote)
              (fallback_commit_vote_entries vote) fallback_cert)
            eqn:Hvalid.
          {
            destruct
              (emit_commit_outputs recover_proposals
                (fallback_commit_vote_slot vote)
                (mkMetaBlock
                  (fallback_commit_vote_slot vote)
                  (List.map
                    (fun entry =>
                       (entry_proposer entry, EvidenceFallbackQC entry []))
                    (fallback_commit_vote_entries vote))
                  (Some []))
                (put_slot_state
                  (fallback_commit_vote_slot vote) slot_state st))
              as [commit_outputs emitted] eqn:Hemit.
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply cadence_emit_and_mark_finalized_preserves_signatures_safe;
              eauto.
          }
          {
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            exact Hlocal_safe.
          }
        }
        {
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          exact Hlocal_safe.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hsafe.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (emit_commit_outputs recover_proposals s
            (mkMetaBlock s
              (List.map
                (fun entry =>
                   (entry_proposer entry, EvidenceFallbackQC entry []))
                entries)
              (Some [])) st)
          as [commit_outputs emitted] eqn:Hemit.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply cadence_emit_and_mark_finalized_preserves_signatures_safe;
          eauto.
      }
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        exact Hsafe.
      }
    }
    {
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      exact Hsafe.
    }
  Qed.

  Lemma cadence_wrap_mcp_sent_in
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert))
      (dst : Validator)
      (msg : @McpMessage Validator Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert) :
    In (dst, msg) sent ->
    In (dst, (CMsgChorus msg : CadenceMessageT)) (wrap_mcp_sent sent).
  Proof.
    intros Hin.
    unfold wrap_mcp_sent.
    apply in_map_iff.
    exists (dst, msg).
    split; [reflexivity | exact Hin].
  Qed.

  Lemma cadence_finish_chorus_step_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator)
      (mcp_outputs : list (@McpOutput Validator Payload Root Sig))
      (chorus : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : @CadenceLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timer_commands) ->
    cadence_local_state_signatures_safe tr t chorus ->
    cadence_local_state_signatures_safe tr t (cls_chorus st').
  Proof.
    intros Hfinish Hsafe.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (cadence_feed_chorus_completions
        validators conductor_config acs_decision_delay
        me now mcp_outputs conductor acs) as routed.
    inversion Hfinish; subst outputs st' sent timer_commands.
    exact Hsafe.
  Qed.

  Lemma cadence_finish_acs_step_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : @CadenceLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (outputs, st', timer_commands) ->
    cadence_local_state_signatures_safe tr t chorus ->
    cadence_local_state_signatures_safe tr t (cls_chorus st').
  Proof.
    intros Hfinish Hsafe.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (cadence_feed_acs_decisions conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] timers].
    inversion Hfinish; subst outputs st' timer_commands.
    exact Hsafe.
  Qed.

  Lemma cadence_open_chorus_slot_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (s : SlotT)
      (chorus chorus' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert))
      (timer_commands : list (timer_command (@McpTimer Validator))) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timer_commands) ->
    cadence_local_state_signatures_safe tr t chorus ->
    cadence_local_state_signatures_safe tr t chorus'.
  Proof.
    intros Hopen Hsafe.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus).
    {
      inversion Hopen; subst outputs chorus' sent timer_commands.
      exact Hsafe.
    }
    {
      inversion Hopen; subst outputs chorus' sent timer_commands.
      apply cadence_open_slot_and_skip_lower_preserves_signatures_safe.
      exact Hsafe.
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (target : nat) (scheduled : list nat)
      (chorus chorus' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert))
      (timer_commands : list (timer_command (@McpTimer Validator))) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target scheduled chorus =
      (outputs, chorus', sent, timer_commands) ->
    cadence_local_state_signatures_safe tr t chorus ->
    cadence_local_state_signatures_safe tr t chorus'.
  Proof.
    revert chorus chorus' outputs sent timer_commands.
    induction scheduled as [|slot_number rest IH];
      intros chorus chorus' outputs sent timer_commands Hopen Hsafe; simpl in Hopen.
    {
      inversion Hopen; subst outputs chorus' sent timer_commands.
      exact Hsafe.
    }
    {
      destruct (bool_decide (slot_number <= target)).
      {
        destruct
          (cadence_open_chorus_slot
            network_delta phase_gap clock_epsilon
            me (acs_slot_at conductor_config slot_number) chorus)
          as [[[head_outputs head_chorus] head_sent] head_timers]
          eqn:Hhead.
        destruct
          (cadence_open_scheduled_prefix
            network_delta phase_gap clock_epsilon conductor_config
            me target rest head_chorus)
          as [[[rest_outputs rest_chorus] rest_sent] rest_timers]
          eqn:Hrest.
        inversion Hopen; subst outputs chorus' sent timer_commands.
        eapply IH.
        {
          exact Hrest.
        }
        {
          eapply cadence_open_chorus_slot_preserves_signatures_safe; eauto.
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
            network_delta phase_gap clock_epsilon conductor_config
            me target rest chorus)
          as [[[rest_outputs rest_chorus] rest_sent] rest_timers]
          eqn:Hrest.
        inversion Hopen; subst outputs chorus' sent timer_commands.
        eapply IH; eauto.
      }
    }
  Qed.

  Lemma cadence_honest_net_handler_full_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me src : Validator) (msg : CadenceMessageT)
      (st st' : @CadenceLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    cadence_honest_net_handler_full
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me src msg st =
      (outputs, st', sent, timer_commands) ->
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t) msg ->
    cadence_local_state_signatures_safe tr t (cls_chorus st) ->
    (forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg) ->
    cadence_local_state_signatures_safe tr t (cls_chorus st').
  Proof.
    intros Hhandler Hmsg Hsafe Hsent.
    unfold cadence_honest_net_handler_full in Hhandler.
    destruct msg as [chorus_msg | acs_msg].
    {
      destruct
        (match chorus_msg with
         | MMsgFastCommitQC s _ _ | MMsgFallbackCommitQC s _ _ =>
             active_participating s (cls_chorus st)
         | _ => true
         end) eqn:Hactive.
      {
        destruct
          (honest_net_handler
            validators network_delta
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share recover_proposals fallback_decoded_root
            cadence_validator_sign_entry
            cadence_validator_sign_fallback_entry
            cadence_validator_sign_fallback_slot
            cadence_validator_sign_commit_entries
            valid_chunk_message valid_vote_message cadence_valid_fast_metablock
            cadence_valid_commit_vote cadence_valid_fast_commit_certificate
            valid_fallback_vote cadence_valid_mvba_input
            cadence_try_fast_metablock cadence_try_fast_commit_certificate
            cadence_try_fallback_metablock
            now me src chorus_msg (cls_chorus st))
          as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
        destruct
          (cadence_finish_chorus_step
            validators conductor_config acs_decision_delay
            me now mcp_outputs chorus'
            (cls_conductor st) (cls_acs st))
          as [[[routed_outputs routed_state] routed_sent] routed_timers]
          eqn:Hfinish.
        inversion Hhandler; subst outputs st' sent timer_commands.
        eapply cadence_finish_chorus_step_preserves_signatures_safe.
        {
          exact Hfinish.
        }
        eapply cadence_honest_net_handler_preserves_signatures_safe.
        {
          exact Hmcp.
        }
        {
          exact Hmsg.
        }
        {
          exact Hsafe.
        }
        {
          intros dst sent_msg Hin.
          eapply Hsent.
          apply in_or_app.
          left.
          apply cadence_wrap_mcp_sent_in.
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent timer_commands.
        exact Hsafe.
      }
    }
    {
      destruct
          (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
          (cadence_finish_acs_step
          conductor_config now acs_outputs
          (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] finished_timers] eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timer_commands.
      eapply cadence_finish_acs_step_preserves_signatures_safe; eauto.
    }
  Qed.

  Lemma cadence_honest_input_handler_full_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (inp : CadenceInputT)
      (st st' : @CadenceLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    cadence_honest_input_handler_full
      validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent, timer_commands) ->
    cadence_local_state_signatures_safe tr t (cls_chorus st) ->
    (forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg) ->
    cadence_local_state_signatures_safe tr t (cls_chorus st').
  Proof.
    intros Hhandler Hsafe Hsent.
    unfold cadence_honest_input_handler_full in Hhandler.
    destruct inp as [proposal | now s mb cert].
    {
      destruct
        (honest_input_handler validators
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_commit_entries
          cadence_valid_mvba_input valid_mvba_certificate
          me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      inversion Hhandler; subst outputs st' sent timer_commands.
      eapply cadence_honest_input_handler_preserves_signatures_safe.
      {
        exact Hmcp.
      }
      {
        exact Hsafe.
      }
      {
        intros dst sent_msg Hin.
        eapply Hsent.
        apply cadence_wrap_mcp_sent_in.
        exact Hin.
      }
    }
    {
      destruct
        (honest_input_handler validators
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_commit_entries
          cadence_valid_mvba_input valid_mvba_certificate
          me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus'
          (cls_conductor st) (cls_acs st))
        as [[[routed_outputs routed_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timer_commands.
      eapply cadence_finish_chorus_step_preserves_signatures_safe.
      {
        exact Hfinish.
      }
      eapply cadence_honest_input_handler_preserves_signatures_safe.
      {
        exact Hmcp.
      }
      {
        exact Hsafe.
      }
      {
        intros dst sent_msg Hin.
        eapply Hsent.
        apply in_or_app.
        left.
        apply cadence_wrap_mcp_sent_in.
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_startup_handler_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator)
      (st st' : @CadenceLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timer_commands) ->
    cadence_local_state_signatures_safe tr t (cls_chorus st) ->
    cadence_local_state_signatures_safe tr t (cls_chorus st').
  Proof.
    intros Hhandler Hsafe.
    unfold cadence_honest_startup_handler in Hhandler.
    destruct (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    remember
      (cadence_route_conductor_outputs
        validators conductor_config acs_decision_delay
        me 0 conductor_outputs conductor' (cls_acs st)) as routed.
    inversion Hhandler; subst outputs st' sent timer_commands.
    exact Hsafe.
  Qed.

  Lemma cadence_honest_timer_handler_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator) (tm : @CadenceTimer Validator)
      (st st' : @CadenceLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timer_commands) ->
    cadence_local_state_signatures_safe tr t (cls_chorus st) ->
    (forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg) ->
    cadence_local_state_signatures_safe tr t (cls_chorus st').
  Proof.
    intros Hhandler Hsafe Hsent.
    unfold cadence_honest_timer_handler in Hhandler.
    destruct tm as [chorus_timer | s | window].
    {
      destruct
        (honest_timer_handler
          validators network_delta phase_gap
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_proposal_root cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock
          now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timers] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus'
          (cls_conductor st) (cls_acs st))
        as [[[routed_outputs routed_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timer_commands.
      eapply cadence_finish_chorus_step_preserves_signatures_safe.
      {
        exact Hfinish.
      }
      eapply cadence_mcp_honest_timer_handler_preserves_signatures_safe.
      {
        exact Hmcp.
      }
      {
        exact Hsafe.
      }
      {
        intros dst sent_msg Hin.
        eapply Hsent.
        apply in_or_app.
        left.
        apply cadence_wrap_mcp_sent_in.
        exact Hin.
      }
    }
    {
      destruct
        (cadence_open_scheduled_prefix
          network_delta phase_gap clock_epsilon conductor_config
          me (slot_number s) (acs_scheduled_slots (cls_conductor st))
          (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timers] eqn:Hopen.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus'
          (cls_conductor st) (cls_acs st))
        as [[[routed_outputs routed_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timer_commands.
      eapply cadence_finish_chorus_step_preserves_signatures_safe.
      {
        exact Hfinish.
      }
      eapply cadence_open_scheduled_prefix_preserves_signatures_safe; eauto.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
          validators window (cls_acs st))
        as [acs_outputs acs'] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
          (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] finished_timers] eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timer_commands.
      eapply cadence_finish_acs_step_preserves_signatures_safe; eauto.
    }
  Qed.

  Lemma cadence_honest_net_handler_preserves_routed_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me src : Validator) (msg : CadenceMessageT)
      (st st' : @CadenceLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t) msg ->
    cadence_local_state_signatures_safe tr t (cls_chorus st) ->
    (forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg) ->
    cadence_local_state_signatures_safe tr t (cls_chorus st').
  Proof.
    intros Hhandler Hmsg Hsafe Hsent.
    unfold cadence_honest_net_handler in Hhandler.
    destruct
      (cadence_honest_net_handler_full
        validators network_delta
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        cadence_validator_sign_entry cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_validator_sign_commit_entries
        valid_chunk_message valid_vote_message cadence_valid_fast_metablock
        cadence_valid_commit_vote cadence_valid_fast_commit_certificate
        valid_fallback_vote cadence_valid_mvba_input
        cadence_try_fast_metablock cadence_try_fast_commit_certificate
        cadence_try_fallback_metablock conductor_config acs_decision_delay
        now me src msg st)
      as [[[full_outputs full_state] full_sent] full_timers] eqn:Hfull.
    inversion Hhandler; subst outputs st' sent.
    eapply cadence_honest_net_handler_full_preserves_signatures_safe; eauto.
  Qed.

  Lemma cadence_honest_input_handler_preserves_routed_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (inp : CadenceInputT)
      (st st' : @CadenceLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_local_state_signatures_safe tr t (cls_chorus st) ->
    (forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg) ->
    cadence_local_state_signatures_safe tr t (cls_chorus st').
  Proof.
    intros Hhandler Hsafe Hsent.
    unfold cadence_honest_input_handler in Hhandler.
    destruct inp as [proposal | now s mb cert].
    {
      destruct
        (honest_input_handler validators
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_commit_entries
          cadence_valid_mvba_input valid_mvba_certificate
          me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      inversion Hhandler; subst outputs st' sent.
      eapply cadence_honest_input_handler_preserves_signatures_safe; eauto.
      intros dst sent_msg Hin.
      eapply Hsent.
      apply cadence_wrap_mcp_sent_in.
      exact Hin.
    }
    {
      destruct
        (honest_input_handler validators
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_commit_entries
          cadence_valid_mvba_input valid_mvba_certificate
          me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus'
          (cls_conductor st) (cls_acs st))
        as [[[routed_outputs routed_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent.
      eapply cadence_finish_chorus_step_preserves_signatures_safe.
      {
        exact Hfinish.
      }
      eapply cadence_honest_input_handler_preserves_signatures_safe; eauto.
      intros dst sent_msg Hin.
      eapply Hsent.
      apply in_or_app.
      left.
      apply cadence_wrap_mcp_sent_in.
      exact Hin.
    }
  Qed.

  Lemma cadence_byzantine_key_signature_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (key : PrivateKey) (payload : SigningPayloadT) :
    In key cadence_concrete_byzantine_initial_keys ->
    cadence_concrete_signature_safe tr t (sign key payload).
  Proof.
    intros Hkey.
    left.
    exists key, payload.
    repeat split; try assumption; reflexivity.
  Qed.

  Lemma cadence_initial_local_state_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime) :
    cadence_local_state_signatures_safe tr t
      (cls_chorus
        (@cadence_initial_local_state
          Validator Payload Root Chunk MerkleProof Share Sig)).
  Proof.
    unfold cadence_initial_local_state.
    unfold cadence_local_state_signatures_safe.
    simpl.
    constructor.
  Qed.

  Lemma cadence_initial_node_state_signatures_safe
      (parametricity : CadenceByzantineHandlerRelParametricity
        byzantine_handlers)
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (v : Validator) :
    cadence_node_state_signatures_safe tr t
      (@cadence_initial_node_state
        Validator Payload Root Chunk MerkleProof Share Sig
        CadenceByzantineDataT node_is_honest
        cadence_concrete_byzantine_init v).
  Proof.
    unfold cadence_initial_node_state.
    destruct (node_is_honest v).
    {
      apply cadence_initial_local_state_signatures_safe.
    }
    {
      apply cadence_parametric_initial_state_safe.
      {
        exact parametricity.
      }
      apply Forall_forall.
      intros key Hkey.
      exact Hkey.
    }
  Qed.

  Lemma cadence_concrete_net_handler_preserves_signatures_safe
      (parametricity : CadenceByzantineHandlerRelParametricity
        byzantine_handlers)
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me src : Validator) (msg : CadenceMessageT)
      (st st' : @CadenceNodeState Validator Payload Root Chunk MerkleProof
        Share Sig CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    @net_handlers CadenceConcreteTimedParamsT
      now me src msg st = (outputs, st', sent) ->
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t) msg ->
    cadence_node_state_signatures_safe tr t st ->
    (forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg) ->
    cadence_node_state_signatures_safe tr t st'.
  Proof.
    intros Hhandler Hmsg Hsafe Hsent.
    cbn in Hhandler.
    destruct st as [honest_state | byzantine_state];
      cbn [cadence_net_handler] in Hhandler.
    {
      destruct
        (cadence_honest_net_handler
          validators network_delta
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fallback_decoded_root
          cadence_validator_sign_entry cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_validator_sign_commit_entries
          valid_chunk_message valid_vote_message cadence_valid_fast_metablock
          cadence_valid_commit_vote cadence_valid_fast_commit_certificate
          valid_fallback_vote cadence_valid_mvba_input
          cadence_try_fast_metablock cadence_try_fast_commit_certificate
          cadence_try_fallback_metablock conductor_config acs_decision_delay
          now me src msg honest_state)
        as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent.
      eapply cadence_honest_net_handler_preserves_routed_signatures_safe;
        eauto.
    }
    {
      destruct
        (cadence_concrete_byzantine_net_handler
          now me src msg byzantine_state)
        as [[byzantine_outputs byzantine_state'] byzantine_sent]
        eqn:Hbyzantine.
      inversion Hhandler; subst outputs st' sent.
      cbn [cadence_node_state_signatures_safe] in Hsafe |- *.
      pose proof
        (cadence_parametric_net_handler_preserves_safe
          parametricity
          (KeySafe:=fun key =>
            In key cadence_concrete_byzantine_initial_keys)
          (SignatureSafe:=cadence_concrete_signature_safe tr t)
          sign now me src (msg:=msg) (st:=byzantine_state)) as Hrelated.
      specialize
        (Hrelated
          (cadence_byzantine_key_signature_safe tr t) Hmsg Hsafe).
      cbn in Hrelated.
      unfold cadence_concrete_byzantine_net_handler in Hbyzantine.
      rewrite Hbyzantine in Hrelated.
      exact (proj1 (proj2 Hrelated)).
    }
  Qed.

  Lemma cadence_concrete_input_handler_preserves_signatures_safe
      (parametricity : CadenceByzantineHandlerRelParametricity
        byzantine_handlers)
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (inp : CadenceInputT)
      (st st' : @CadenceNodeState Validator Payload Root Chunk MerkleProof
        Share Sig CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    @input_handlers CadenceConcreteTimedParamsT
      me inp st = (outputs, st', sent) ->
    cadence_input_signatures_safe
      (cadence_concrete_signature_safe tr t) inp ->
    cadence_node_state_signatures_safe tr t st ->
    (forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg) ->
    cadence_node_state_signatures_safe tr t st'.
  Proof.
    intros Hhandler Hinp Hsafe Hsent.
    cbn in Hhandler.
    destruct st as [honest_state | byzantine_state];
      cbn [cadence_input_handler] in Hhandler.
    {
      destruct
        (cadence_honest_input_handler
          validators cadence_validator_sign_fallback_entry
          cadence_validator_sign_commit_entries
          cadence_valid_mvba_input valid_mvba_certificate
          conductor_config acs_decision_delay me inp honest_state)
        as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent.
      eapply cadence_honest_input_handler_preserves_routed_signatures_safe;
        eauto.
    }
    {
      destruct
        (cadence_concrete_byzantine_input_handler
          me inp byzantine_state)
        as [[byzantine_outputs byzantine_state'] byzantine_sent]
        eqn:Hbyzantine.
      inversion Hhandler; subst outputs st' sent.
      cbn [cadence_node_state_signatures_safe] in Hsafe |- *.
      pose proof
        (cadence_parametric_input_handler_preserves_safe
          parametricity
          (KeySafe:=fun key =>
            In key cadence_concrete_byzantine_initial_keys)
          (SignatureSafe:=cadence_concrete_signature_safe tr t)
          sign me (inp:=inp) (st:=byzantine_state)) as Hrelated.
      specialize
        (Hrelated
          (cadence_byzantine_key_signature_safe tr t) Hinp Hsafe).
      cbn in Hrelated.
      unfold cadence_concrete_byzantine_input_handler in Hbyzantine.
      rewrite Hbyzantine in Hrelated.
      exact (proj1 (proj2 Hrelated)).
    }
  Qed.

  Lemma cadence_concrete_startup_handler_preserves_signatures_safe
      (parametricity : CadenceByzantineHandlerRelParametricity
        byzantine_handlers)
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator)
      (st st' : @CadenceNodeState Validator Payload Root Chunk MerkleProof
        Share Sig CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    @startup_handler CadenceConcreteTimedParamsT
      me st = (outputs, st', sent, timer_commands) ->
    cadence_node_state_signatures_safe tr t st ->
    cadence_node_state_signatures_safe tr t st'.
  Proof.
    intros Hhandler Hsafe.
    cbn in Hhandler.
    destruct st as [honest_state | byzantine_state];
      cbn [cadence_startup_handler] in Hhandler.
    {
      destruct
        (cadence_honest_startup_handler
          validators conductor_config acs_decision_delay me honest_state)
        as [[[honest_outputs honest_state'] honest_sent] honest_timers]
        eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent timer_commands.
      eapply cadence_honest_startup_handler_preserves_signatures_safe; eauto.
    }
    {
      destruct
        (cadence_concrete_byzantine_startup_handler me byzantine_state)
        as [[[byzantine_outputs byzantine_state'] byzantine_sent]
          byzantine_timers] eqn:Hbyzantine.
      inversion Hhandler; subst outputs st' sent timer_commands.
      cbn [cadence_node_state_signatures_safe] in Hsafe |- *.
      pose proof
        (cadence_parametric_startup_handler_preserves_safe
          parametricity
          (KeySafe:=fun key =>
            In key cadence_concrete_byzantine_initial_keys)
          (SignatureSafe:=cadence_concrete_signature_safe tr t)
          sign me (st:=byzantine_state)) as Hrelated.
      specialize
        (Hrelated
          (cadence_byzantine_key_signature_safe tr t) Hsafe).
      cbn in Hrelated.
      unfold cadence_concrete_byzantine_startup_handler in Hbyzantine.
      rewrite Hbyzantine in Hrelated.
      exact (proj1 (proj2 Hrelated)).
    }
  Qed.

  Lemma cadence_concrete_timer_handler_preserves_signatures_safe
      (parametricity : CadenceByzantineHandlerRelParametricity
        byzantine_handlers)
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator) (tm : @CadenceTimer Validator)
      (st st' : @CadenceNodeState Validator Payload Root Chunk MerkleProof
        Share Sig CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    @handle_timer CadenceConcreteTimedParamsT
      now me tm st = (outputs, st', sent, timer_commands) ->
    cadence_node_state_signatures_safe tr t st ->
    (forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg) ->
    cadence_node_state_signatures_safe tr t st'.
  Proof.
    intros Hhandler Hsafe Hsent.
    cbn in Hhandler.
    destruct st as [honest_state | byzantine_state];
      cbn [cadence_timer_handler] in Hhandler.
    {
      destruct
        (cadence_honest_timer_handler
          validators network_delta phase_gap clock_epsilon
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_proposal_root cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock conductor_config acs_decision_delay
          now me tm honest_state)
        as [[[honest_outputs honest_state'] honest_sent] honest_timers]
        eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent timer_commands.
      eapply cadence_honest_timer_handler_preserves_signatures_safe; eauto.
    }
    {
      destruct
        (cadence_concrete_byzantine_timer_handler
          now me tm byzantine_state)
        as [[[byzantine_outputs byzantine_state'] byzantine_sent]
          byzantine_timers] eqn:Hbyzantine.
      inversion Hhandler; subst outputs st' sent timer_commands.
      cbn [cadence_node_state_signatures_safe] in Hsafe |- *.
      pose proof
        (cadence_parametric_timer_handler_preserves_safe
          parametricity
          (KeySafe:=fun key =>
            In key cadence_concrete_byzantine_initial_keys)
          (SignatureSafe:=cadence_concrete_signature_safe tr t)
          sign now me tm (st:=byzantine_state)) as Hrelated.
      specialize
        (Hrelated
          (cadence_byzantine_key_signature_safe tr t) Hsafe).
      cbn in Hrelated.
      unfold cadence_concrete_byzantine_timer_handler in Hbyzantine.
      rewrite Hbyzantine in Hrelated.
      exact (proj1 (proj2 Hrelated)).
    }
  Qed.

  Lemma cadence_update_node_state_preserves_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (state : Validator ->
        @CadenceNodeState Validator Payload Root Chunk MerkleProof
          Share Sig CadenceByzantineDataT)
      (updated : Validator)
      (new_state : @CadenceNodeState Validator Payload Root Chunk MerkleProof
        Share Sig CadenceByzantineDataT) :
    (forall v, cadence_node_state_signatures_safe tr t (state v)) ->
    cadence_node_state_signatures_safe tr t new_state ->
    forall v,
      cadence_node_state_signatures_safe tr t
        (@update_node_state CadenceConcreteTimedParamsT
          state updated new_state v).
  Proof.
    intros Hstate Hnew v.
    destruct (decide (v = updated)) as [-> | Hneq].
    {
      rewrite update_node_state_eq.
      exact Hnew.
    }
    {
      rewrite update_node_state_neq by exact Hneq.
      apply Hstate.
    }
  Qed.

  Lemma cadence_tagged_sent_messages_safe
      (tr : list CadenceConcreteEventT) (t event_time : GlobalTime)
      (sender : Validator)
      (sent : list (Validator * CadenceMessageT))
      (packets : list CadenceConcretePacketT)
      (next next' : nat) :
    @tag_packets_from CadenceConcreteTimedParamsT
      event_time next sender sent = (packets, next') ->
    (forall packet,
      In packet packets ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) (tp_body packet)) ->
    forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) msg.
  Proof.
    intros Htag Hpackets dst msg Hin.
    destruct
      (@tag_packets_from_out CadenceConcreteTimedParamsT
        event_time next sender sent packets next' dst msg Htag Hin)
      as [packet [Hpacket [_ [_ [Hbody _]]]]].
    rewrite <- Hbody.
    apply Hpackets.
    exact Hpacket.
  Qed.

  Lemma cadence_timed_step_preserves_network_state_signatures_safe
      (parametricity : CadenceByzantineHandlerRelParametricity
        byzantine_handlers)
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (net net' : CadenceConcreteNetworkT)
      (ev : CadenceConcreteEventT) :
    @timed_step CadenceConcreteTimedParamsT net net' ev ->
    cadence_network_state_signatures_safe tr t net ->
    cadence_network_packets_signatures_safe tr t net ->
    (match te_kind ev with
     | TimedEventInput _ inp _ _ _ =>
         cadence_input_signatures_safe
           (cadence_concrete_signature_safe tr t) inp
     | _ => True
     end) ->
    cadence_event_sent_signatures_safe tr t ev ->
    cadence_network_state_signatures_safe tr t net'.
  Proof.
    intros Hstep Hstate Hpackets Hinput Hsent.
    unfold cadence_network_state_signatures_safe in Hstate |- *.
    unfold cadence_event_sent_signatures_safe in Hsent.
    destruct Hstep as
      [ net0 event_time pre post packet outputs new_state sent new_packets
        next_id' Htime Hqueue Hstarted Hhandler Htag
      | net0 event_time node inp outputs new_state sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_empty Htag
      | net0 event_time node inp outputs new_state sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htimers Htag
      | net0 event_time node outputs new_state sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs new_state sent
        timer_commands new_packets next_id' Htime Htimers Hstarted
        Hdeadline Hhandler Htag
      | net0 event_time pre post packet Htime Hqueue
      | net0 event_time Htime ];
      autorewrite with timed_network_state in *;
      cbn [event_sent_packets] in Hinput, Hsent.
    {
      assert
        (Hsent_new :
          forall packet0,
            In packet0 new_packets ->
            cadence_message_signatures_safe
              (cadence_concrete_signature_safe tr t) (tp_body packet0)).
      {
        destruct timer_commands; cbn [event_sent_packets] in Hsent;
          exact Hsent.
      }
      eapply cadence_update_node_state_preserves_signatures_safe.
      {
        exact Hstate.
      }
      eapply cadence_concrete_net_handler_preserves_signatures_safe.
      {
        exact parametricity.
      }
      {
        exact Hhandler.
      }
      {
        eapply Hpackets.
        rewrite Hqueue.
        apply in_or_app.
        right.
        simpl.
        left.
        reflexivity.
      }
      {
        exact (Hstate (tp_dst packet)).
      }
      {
        eapply cadence_tagged_sent_messages_safe.
        {
          exact Htag.
        }
        {
          exact Hsent_new.
        }
      }
    }
    {
      eapply cadence_update_node_state_preserves_signatures_safe.
      {
        exact Hstate.
      }
      eapply cadence_concrete_input_handler_preserves_signatures_safe.
      {
        exact parametricity.
      }
      {
        exact Hhandler.
      }
      {
        exact Hinput.
      }
      {
        exact (Hstate node).
      }
      {
        eapply cadence_tagged_sent_messages_safe; eauto.
      }
    }
    {
      eapply cadence_update_node_state_preserves_signatures_safe.
      {
        exact Hstate.
      }
      eapply cadence_concrete_input_handler_preserves_signatures_safe.
      {
        exact parametricity.
      }
      {
        exact Hhandler.
      }
      {
        exact Hinput.
      }
      {
        exact (Hstate node).
      }
      {
        eapply cadence_tagged_sent_messages_safe; eauto.
      }
    }
    {
      eapply cadence_update_node_state_preserves_signatures_safe.
      {
        exact Hstate.
      }
      eapply cadence_concrete_startup_handler_preserves_signatures_safe.
      {
        exact parametricity.
      }
      {
        exact Hhandler.
      }
      {
        exact (Hstate node).
      }
    }
    {
      eapply cadence_update_node_state_preserves_signatures_safe.
      {
        exact Hstate.
      }
      eapply cadence_concrete_timer_handler_preserves_signatures_safe.
      {
        exact parametricity.
      }
      {
        exact Hhandler.
      }
      {
        exact (Hstate (st_owner scheduled)).
      }
      {
        eapply cadence_tagged_sent_messages_safe; eauto.
      }
    }
    all: exact Hstate.
  Qed.

  Lemma cadence_timed_step_preserves_network_packets_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (net net' : CadenceConcreteNetworkT)
      (ev : CadenceConcreteEventT) :
    @timed_step CadenceConcreteTimedParamsT net net' ev ->
    cadence_network_packets_signatures_safe tr t net ->
    cadence_event_sent_signatures_safe tr t ev ->
    cadence_network_packets_signatures_safe tr t net'.
  Proof.
    intros Hstep Hold Hnew.
    unfold cadence_network_packets_signatures_safe in Hold |- *.
    unfold cadence_event_sent_signatures_safe in Hnew.
    intros packet Hin.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs new_state sent new_packets
        next_id' Htime Hqueue Hstarted Hhandler Htag
      | net0 event_time node inp outputs new_state sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_empty Htag
      | net0 event_time node inp outputs new_state sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htimers Htag
      | net0 event_time node outputs new_state sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs new_state sent
        timer_commands new_packets next_id' Htime Htimers Hstarted
        Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hqueue
      | net0 event_time Htime ];
      autorewrite with timed_network_state in Hin |- *.
    {
      apply in_app_or in Hin as [Hin | Hin].
      {
        apply Hnew.
        destruct timer_commands; cbn [event_sent_packets]; exact Hin.
      }
      {
        apply Hold.
        rewrite Hqueue.
        apply in_or_app.
        apply in_app_or in Hin as [Hin | Hin].
        {
          left; exact Hin.
        }
        {
          right; simpl; right; exact Hin.
        }
      }
    }
    all:
      try
        (apply in_app_or in Hin as [Hin | Hin];
         [ apply Hnew; exact Hin
         | apply Hold; exact Hin ]).
    {
      apply Hold.
      rewrite Hqueue.
      apply in_or_app.
      apply in_app_or in Hin as [Hin | Hin].
      {
        left; exact Hin.
      }
      {
        right; simpl; right; exact Hin.
      }
    }
    {
      apply Hold.
      exact Hin.
    }
  Qed.

  Lemma cadence_direct_signature_safe_in_event
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (ev : CadenceConcreteEventT) (packet : CadenceConcretePacketT)
      (signer : Validator) (payload : SigningPayloadT) (signature : Sig) :
    In ev tr ->
    te_time ev <= t ->
    In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) ->
    tp_sender packet = signer ->
    node_is_honest signer = true ->
    signature = sign (validator_private_key signer) payload ->
    cadence_direct_signed_payload
      signer payload signature (tp_body packet) ->
    cadence_concrete_signature_safe tr t signature.
  Proof.
    intros Hev Htime Hpacket Hsender Hhonest Hsignature Hdirect.
    right.
    exists signer, payload.
    split.
    {
      exact Hsignature.
    }
    split.
    {
      exact Hhonest.
    }
    exists ev, packet.
    repeat split; assumption.
  Qed.

  Lemma cadence_handler_result_related_outputs_and_sent_safe
      (KeySafe : PrivateKey -> Prop) (SignatureSafe : Sig -> Prop)
      (outputs : list CadenceOutputT)
      (state : CadenceByzantineDataT)
      (sent : list (Validator * CadenceMessageT)) :
    @CadenceHandlerResult_R
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      PrivateKey PrivateKey Sig Sig
      (cadence_safe_key_relation KeySafe)
      (cadence_safe_signature_relation SignatureSafe)
      (outputs, state, sent) (outputs, state, sent) ->
    Forall (cadence_output_signatures_safe SignatureSafe) outputs /\
    Forall (cadence_sent_message_signatures_safe SignatureSafe) sent.
  Proof.
    intros [Houtputs [_ Hsent]].
    split.
    {
      apply cadence_forall2_self_to_forall.
      exact Houtputs.
    }
    {
      apply cadence_forall2_self_to_forall.
      exact Hsent.
    }
  Qed.

  Lemma cadence_timer_handler_result_related_outputs_and_sent_safe
      (KeySafe : PrivateKey -> Prop) (SignatureSafe : Sig -> Prop)
      (outputs : list CadenceOutputT)
      (state : CadenceByzantineDataT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command (@CadenceTimer Validator))) :
    @CadenceTimerHandlerResult_R
      Validator Payload Root Chunk MerkleProof Share MvbaCert
      PrivateKey PrivateKey Sig Sig
      (cadence_safe_key_relation KeySafe)
      (cadence_safe_signature_relation SignatureSafe)
      (outputs, state, sent, timers) (outputs, state, sent, timers) ->
    Forall (cadence_output_signatures_safe SignatureSafe) outputs /\
    Forall (cadence_sent_message_signatures_safe SignatureSafe) sent.
  Proof.
    intros [Houtputs [_ [Hsent _]]].
    split.
    {
      apply cadence_forall2_self_to_forall.
      exact Houtputs.
    }
    {
      apply cadence_forall2_self_to_forall.
      exact Hsent.
    }
  Qed.

  Lemma cadence_slot_vote_phase_step_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    slot_vote_phase_step
      validators decrypt_share cadence_validator_sign_entry
      me now s slot_state = (slot_state', sent) ->
    cadence_slot_state_signatures_safe tr t slot_state ->
    (forall dst msg payload signature,
      In (dst, msg) sent ->
      signature = sign (validator_private_key me) payload ->
      cadence_direct_signed_payload
        me payload signature ((CMsgChorus msg) : CadenceMessageT) ->
      cadence_concrete_signature_safe tr t signature) ->
    forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus msg) : CadenceMessageT).
  Proof.
    intros Hstep Hstate Hdirect dst msg Hin.
    unfold slot_vote_phase_step in Hstep.
    case_bool_decide.
    {
      inversion Hstep; subst slot_state' sent; clear Hstep.
      unfold broadcast in Hin.
      apply in_map_iff in Hin as [recipient [Hmessage Hrecipient]].
      inversion Hmessage; subst recipient msg; clear Hmessage.
      apply cadence_vote_message_for_signatures_safe.
      {
        exact Hstate.
      }
      {
        intros proposer Hproposer.
        eapply Hdirect.
        {
          unfold broadcast.
          apply in_map_iff.
          exists dst.
          split.
          {
            reflexivity.
          }
          {
            exact Hrecipient.
          }
        }
        {
          reflexivity.
        }
        {
          refine
            (CadenceDirectFirstRoundEntry
               (signer:=me)
               (vote_message_for
                  decrypt_share cadence_validator_sign_entry
                  me s slot_state)
               (mkSignedEntry
                  (entry_for_proposer
                     me s (mss_vote_chunks slot_state) proposer)
                  me
                  (cadence_validator_sign_entry me
                     (entry_for_proposer
                        me s (mss_vote_chunks slot_state) proposer)))
               _ _ _).
          {
            reflexivity.
          }
          {
            unfold vote_message_for, signed_entries_for_vote.
            simpl.
            apply in_map_iff.
            exists proposer.
            split.
            {
              reflexivity.
            }
            {
              exact Hproposer.
            }
          }
          {
            reflexivity.
          }
        }
      }
    }
    {
      inversion Hstep; subst slot_state' sent; clear Hstep.
      contradiction.
    }
  Qed.

  Lemma cadence_fallback_decoded_signature_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (s : SlotT) (proposer : Validator)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (root : Root) (proposer_signature : Sig) :
    (forall me0 s0 proposer0 votes chunks root0 proposer_signature0,
      fallback_decoded_root me0 s0 proposer0 votes chunks =
        Some (root0, proposer_signature0) ->
      exists chunk,
        In chunk (chunks ++ List.flat_map vote_message_chunks votes) /\
        chunk_header_slot (chunk_message_header chunk) = s0 /\
        chunk_header_proposer (chunk_message_header chunk) = proposer0 /\
        chunk_header_root (chunk_message_header chunk) = root0 /\
        chunk_header_signature (chunk_message_header chunk) =
          proposer_signature0) ->
    cadence_slot_state_signatures_safe tr t slot_state ->
    fallback_decoded_root
      me s proposer (mss_votes slot_state) (mss_chunks slot_state) =
      Some (root, proposer_signature) ->
    cadence_concrete_signature_safe tr t proposer_signature.
  Proof.
    intros Hsource Hstate Hdecoded.
    destruct
      (Hsource me s proposer (mss_votes slot_state) (mss_chunks slot_state)
         root proposer_signature Hdecoded)
      as [chunk [Hin [_ [_ [_ Hsignature]]]]].
    cadence_open_slot_signature_safety Hstate.
    assert
      (Hchunk :
        @ChunkMessage_R Validator Root Chunk MerkleProof Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          chunk chunk).
    {
      apply in_app_or in Hin as [Hin | Hin].
      {
        rewrite Forall_forall in Hchunks.
        exact (Hchunks chunk Hin).
      }
      {
        apply in_flat_map in Hin.
        destruct Hin as [vote [Hvote_in Hchunk_in]].
        rewrite Forall_forall in Hvotes.
        specialize (Hvotes vote Hvote_in).
        pose proof
          (vote_message_chunks_R Hvotes) as Hchunks_in_vote.
        apply cadence_forall2_self_to_forall in Hchunks_in_vote.
        rewrite Forall_forall in Hchunks_in_vote.
        exact (Hchunks_in_vote chunk Hchunk_in).
      }
    }
    rewrite <- Hsignature.
    exact
      (proj2
         (chunk_header_signature_R
            (chunk_message_header_R Hchunk))).
  Qed.

  Lemma cadence_lookup_evidence_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (proposer : Validator)
      (evidence : list (Validator *
        @Evidence Validator Root Sig))
      (ev : @Evidence Validator Root Sig) :
    Forall
      (fun item =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) item item)
      evidence ->
    lookup_evidence proposer evidence = Some ev ->
    @Evidence_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t)) ev ev.
  Proof.
    induction evidence as [|[candidate candidate_ev] rest IH];
      intros Hsafe Hlookup; simpl in Hlookup.
    {
      discriminate.
    }
    {
      inversion Hsafe as [|item items Hhead Htail]; subst item items.
      case_bool_decide.
      {
        inversion Hlookup; subst candidate_ev.
        exact (proj2 Hhead).
      }
      {
        eapply IH; eauto.
      }
    }
  Qed.

  Lemma cadence_fallback_redissemination_messages_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (proposer : Validator) (root : Root)
      (proposer_signature : Sig) :
    cadence_concrete_signature_safe tr t proposer_signature ->
    Forall
      (fun sent =>
        cadence_sent_message_signatures_safe
          (cadence_concrete_signature_safe tr t)
          (fst sent, (CMsgChorus (snd sent) : CadenceMessageT)))
      (fallback_redissemination_messages
        validators fallback_reencoded_chunk
        fallback_reencoded_merkle_proof
        s proposer root proposer_signature).
  Proof.
    intros Hsignature.
    unfold fallback_redissemination_messages.
    apply Forall_map.
    apply Forall_forall.
    intros dst Hdst.
    unfold cadence_sent_message_signatures_safe.
    constructor.
    {
      reflexivity.
    }
    {
      constructor.
      constructor.
      refine
        {| chunk_message_header_R := _;
           chunk_message_recipient_R := eq_refl;
           chunk_message_chunk_R := eq_refl;
           chunk_message_proof_R := eq_refl |}.
      refine
        {| chunk_header_slot_R := eq_refl;
           chunk_header_proposer_R := eq_refl;
           chunk_header_root_R := eq_refl;
           chunk_header_signature_R := _ |}.
      split; [reflexivity | exact Hsignature].
    }
  Qed.

  Lemma cadence_fallback_signed_evidence_and_messages_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (s : SlotT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (proposer : Validator)
      (item : Validator * @Evidence Validator Root Sig)
      (messages : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    (forall me0 s0 proposer0 votes chunks root0 proposer_signature0,
      fallback_decoded_root me0 s0 proposer0 votes chunks =
        Some (root0, proposer_signature0) ->
      exists chunk,
        In chunk (chunks ++ List.flat_map vote_message_chunks votes) /\
        chunk_header_slot (chunk_message_header chunk) = s0 /\
        chunk_header_proposer (chunk_message_header chunk) = proposer0 /\
        chunk_header_root (chunk_message_header chunk) = root0 /\
        chunk_header_signature (chunk_message_header chunk) =
          proposer_signature0) ->
    cadence_slot_state_signatures_safe tr t slot_state ->
    fallback_signed_evidence_and_messages_for_proposer
      validators fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      cadence_validator_sign_fallback_entry
      me s slot_state proposer = (item, messages) ->
    (forall entry proposer_signature,
      item =
        (proposer,
         EvidenceFallbackSigned
           entry me (cadence_validator_sign_fallback_entry me entry)
           proposer_signature) ->
      cadence_concrete_signature_safe tr t
        (cadence_validator_sign_fallback_entry me entry)) ->
    @EvidenceItem_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t)) item item /\
    Forall
      (fun sent =>
        cadence_sent_message_signatures_safe
          (cadence_concrete_signature_safe tr t)
          (fst sent, (CMsgChorus (snd sent) : CadenceMessageT)))
      messages.
  Proof.
    intros Hsource Hstate Hresult Hfresh.
    unfold fallback_signed_evidence_and_messages_for_proposer in Hresult.
    destruct
      (fallback_decoded_root
         me s proposer (mss_votes slot_state) (mss_chunks slot_state))
      as [[root proposer_signature]|] eqn:Hdecoded.
    {
      inversion Hresult; subst item messages; clear Hresult.
      assert
        (Hproposer_signature :
          cadence_concrete_signature_safe tr t proposer_signature).
      {
        eapply cadence_fallback_decoded_signature_safe; eauto.
      }
      split.
      {
        split.
        {
          reflexivity.
        }
        {
          constructor.
          {
            split.
            {
              reflexivity.
            }
            {
              eapply Hfresh.
              reflexivity.
            }
          }
          {
            split; [reflexivity | exact Hproposer_signature].
          }
        }
      }
      {
        eapply cadence_fallback_redissemination_messages_signatures_safe.
        exact Hproposer_signature.
      }
    }
    {
      inversion Hresult; subst item messages; clear Hresult.
      unfold fallback_signed_evidence_for_proposer,
        fallback_entry_and_proposer_signature.
      rewrite Hdecoded.
      split.
      {
        split.
        {
          reflexivity.
        }
        {
          constructor.
          {
            split.
            {
              reflexivity.
            }
            {
              eapply Hfresh.
              unfold fallback_signed_evidence_for_proposer,
                fallback_entry_and_proposer_signature.
              rewrite Hdecoded.
              reflexivity.
            }
          }
          {
            constructor.
          }
        }
      }
      {
        constructor.
      }
    }
  Qed.

  Lemma cadence_fallback_evidence_and_messages_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (s : SlotT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (proposers : list Validator)
      (evidence : list (Validator * @Evidence Validator Root Sig))
      (messages : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    (forall me0 s0 proposer0 votes chunks root0 proposer_signature0,
      fallback_decoded_root me0 s0 proposer0 votes chunks =
        Some (root0, proposer_signature0) ->
      exists chunk,
        In chunk (chunks ++ List.flat_map vote_message_chunks votes) /\
        chunk_header_slot (chunk_message_header chunk) = s0 /\
        chunk_header_proposer (chunk_message_header chunk) = proposer0 /\
        chunk_header_root (chunk_message_header chunk) = root0 /\
        chunk_header_signature (chunk_message_header chunk) =
          proposer_signature0) ->
    cadence_slot_state_signatures_safe tr t slot_state ->
    fallback_evidence_and_messages_for_proposers
      validators fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      cadence_validator_sign_fallback_entry
      me s slot_state proposers = (evidence, messages) ->
    (forall proposer entry proposer_signature,
      In
        (proposer,
         EvidenceFallbackSigned
           entry me (cadence_validator_sign_fallback_entry me entry)
           proposer_signature)
        evidence ->
      cadence_concrete_signature_safe tr t
        (cadence_validator_sign_fallback_entry me entry)) ->
    Forall
      (fun item =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) item item)
      evidence /\
    Forall
      (fun sent =>
        cadence_sent_message_signatures_safe
          (cadence_concrete_signature_safe tr t)
          (fst sent, (CMsgChorus (snd sent) : CadenceMessageT)))
      messages.
  Proof.
    intros Hsource Hstate Hresult Hfresh.
    revert evidence messages Hresult Hfresh.
    induction proposers as [|proposer rest IH];
      intros evidence messages Hresult Hfresh.
    {
      inversion Hresult; subst evidence messages.
      split; constructor.
    }
    {
      simpl in Hresult.
      destruct
        (fallback_evidence_and_messages_for_proposers
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           cadence_validator_sign_fallback_entry
           me s slot_state rest)
        as [rest_evidence rest_messages] eqn:Hrest.
      assert
        (Hrest_safe_if_included :
          (forall item, In item rest_evidence -> In item evidence) ->
          Forall
            (fun item =>
              @EvidenceItem_R Validator Root Sig Sig
                (cadence_safe_signature_relation
                   (cadence_concrete_signature_safe tr t)) item item)
            rest_evidence /\
          Forall
            (fun sent =>
              cadence_sent_message_signatures_safe
                (cadence_concrete_signature_safe tr t)
                (fst sent,
                 (CMsgChorus (snd sent) : CadenceMessageT)))
            rest_messages).
      {
        intros Hincluded.
        eapply IH.
        {
          reflexivity.
        }
        {
          intros proposer0 entry proposer_signature Hin.
          eapply Hfresh.
          eapply Hincluded.
          exact Hin.
        }
      }
      pose proof Hstate as Hstate_components.
      cadence_open_slot_signature_safety Hstate_components.
      destruct
        (lookup_evidence proposer (mss_evidence slot_state))
        as [stored_evidence|] eqn:Hlookup.
      {
        destruct stored_evidence as
          [entry votes
          |entry voter signature proposer_signature
          |entry votes
          |slot proposer0 root1 signature1 root2 signature2].
        {
          inversion Hresult; subst evidence messages.
          destruct
            (Hrest_safe_if_included
               (fun item Hin => or_intror Hin))
            as [Hrest_evidence Hrest_messages].
          split.
          {
            constructor.
            {
              split.
              {
                reflexivity.
              }
              {
                eapply
                  (cadence_lookup_evidence_signatures_safe
                     (tr:=tr) (t:=t) proposer
                     (evidence:=mss_evidence slot_state)
                     (ev:=EvidenceFastQC entry votes)).
                {
                  exact Hevidence.
                }
                {
                  exact Hlookup.
                }
              }
            }
            {
              exact Hrest_evidence.
            }
          }
          {
            exact Hrest_messages.
          }
        }
        all:
          destruct
            (fallback_signed_evidence_and_messages_for_proposer
               validators fallback_reencoded_chunk
               fallback_reencoded_merkle_proof fallback_decoded_root
               cadence_validator_sign_fallback_entry
               me s slot_state proposer)
            as [item item_messages] eqn:Hitem;
          inversion Hresult; subst evidence messages;
          destruct
            (Hrest_safe_if_included
               (fun item0 Hin => or_intror Hin))
            as [Hrest_evidence Hrest_messages];
          assert
            (Hitem_safe :
              @EvidenceItem_R Validator Root Sig Sig
                (cadence_safe_signature_relation
                   (cadence_concrete_signature_safe tr t)) item item /\
              Forall
                (fun sent =>
                  cadence_sent_message_signatures_safe
                    (cadence_concrete_signature_safe tr t)
                    (fst sent,
                     (CMsgChorus (snd sent) : CadenceMessageT)))
                item_messages);
          [ eapply cadence_fallback_signed_evidence_and_messages_signatures_safe;
            [ exact Hsource
            | exact Hstate
            | exact Hitem
            | intros entry0 proposer_signature0 Hequality;
              eapply Hfresh;
              rewrite <- Hequality;
              left;
              reflexivity ]
          | destruct Hitem_safe as [Hitem_evidence Hitem_messages_safe];
            split;
            [ constructor;
              [ exact Hitem_evidence | exact Hrest_evidence ]
            | apply Forall_app;
              split;
              [ exact Hitem_messages_safe | exact Hrest_messages ] ] ].
      }
      {
        destruct
          (fallback_signed_evidence_and_messages_for_proposer
             validators fallback_reencoded_chunk
             fallback_reencoded_merkle_proof fallback_decoded_root
             cadence_validator_sign_fallback_entry
             me s slot_state proposer)
          as [item item_messages] eqn:Hitem.
        inversion Hresult; subst evidence messages.
        destruct
          (Hrest_safe_if_included
             (fun item0 Hin => or_intror Hin))
          as [Hrest_evidence Hrest_messages].
        assert
          (Hitem_safe :
            @EvidenceItem_R Validator Root Sig Sig
              (cadence_safe_signature_relation
                 (cadence_concrete_signature_safe tr t)) item item /\
            Forall
              (fun sent =>
                cadence_sent_message_signatures_safe
                  (cadence_concrete_signature_safe tr t)
                  (fst sent,
                   (CMsgChorus (snd sent) : CadenceMessageT)))
              item_messages).
        {
          eapply cadence_fallback_signed_evidence_and_messages_signatures_safe.
          {
            exact Hsource.
          }
          {
            exact Hstate.
          }
          {
            exact Hitem.
          }
          {
            intros entry proposer_signature Hequality.
            eapply Hfresh.
            rewrite <- Hequality.
            left.
            reflexivity.
          }
        }
        destruct Hitem_safe as [Hitem_evidence Hitem_messages_safe].
        split.
        {
          constructor.
          {
            exact Hitem_evidence.
          }
          {
            exact Hrest_evidence.
          }
        }
        {
          apply Forall_app.
          split.
          {
            exact Hitem_messages_safe.
          }
          {
            exact Hrest_messages.
          }
        }
      }
    }
  Qed.

  Lemma cadence_fallback_vote_and_messages_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (s : SlotT)
      (slot_state :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (vote : @FallbackVoteMessage Validator Root Sig)
      (messages : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    (forall me0 s0 proposer0 votes chunks root0 proposer_signature0,
      fallback_decoded_root me0 s0 proposer0 votes chunks =
        Some (root0, proposer_signature0) ->
      exists chunk,
        In chunk (chunks ++ List.flat_map vote_message_chunks votes) /\
        chunk_header_slot (chunk_message_header chunk) = s0 /\
        chunk_header_proposer (chunk_message_header chunk) = proposer0 /\
        chunk_header_root (chunk_message_header chunk) = root0 /\
        chunk_header_signature (chunk_message_header chunk) =
          proposer_signature0) ->
    cadence_slot_state_signatures_safe tr t slot_state ->
    fallback_vote_and_messages_for
      validators fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      me s slot_state = (vote, messages) ->
    (forall proposer entry proposer_signature,
      In
        (proposer,
         EvidenceFallbackSigned
           entry me (cadence_validator_sign_fallback_entry me entry)
           proposer_signature)
        (fallback_vote_evidence vote) ->
      cadence_concrete_signature_safe tr t
        (cadence_validator_sign_fallback_entry me entry)) ->
    cadence_concrete_signature_safe tr t
      (cadence_validator_sign_fallback_slot me s) ->
    @FallbackVoteMessage_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t)) vote vote /\
    Forall
      (fun sent =>
        cadence_sent_message_signatures_safe
          (cadence_concrete_signature_safe tr t)
          (fst sent, (CMsgChorus (snd sent) : CadenceMessageT)))
      messages.
  Proof.
    intros Hsource Hstate Hresult Hfresh_entry Hfresh_path.
    unfold fallback_vote_and_messages_for in Hresult.
    destruct
      (fallback_evidence_and_messages_for_proposers
         validators fallback_reencoded_chunk
         fallback_reencoded_merkle_proof fallback_decoded_root
         cadence_validator_sign_fallback_entry
         me s slot_state (slot_proposers s))
      as [evidence redisseminated] eqn:Hevidence.
    inversion Hresult; subst vote messages; clear Hresult.
    destruct
      (cadence_fallback_evidence_and_messages_signatures_safe
         (tr:=tr) (t:=t) (me:=me) s
         (slot_state:=slot_state) (slot_proposers s)
         (evidence:=evidence) (messages:=redisseminated)
         Hsource Hstate Hevidence)
      as [Hevidence_safe Hmessages_safe].
    {
      intros proposer entry proposer_signature Hin.
      eapply Hfresh_entry.
      exact Hin.
    }
    split.
    {
      refine
        {| fallback_vote_slot_R := eq_refl;
           fallback_vote_voter_R := eq_refl;
           fallback_vote_signature_R := _;
           fallback_vote_evidence_R := _ |}.
      {
        split; [reflexivity | exact Hfresh_path].
      }
      {
        apply cadence_forall_to_forall2_self.
        exact Hevidence_safe.
      }
    }
    {
      exact Hmessages_safe.
    }
  Qed.

  Lemma cadence_slot_fallback_phase_step_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (phase_gap0 : nat)
      (me : Validator) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    (forall me0 s0 proposer0 votes chunks root0 proposer_signature0,
      fallback_decoded_root me0 s0 proposer0 votes chunks =
        Some (root0, proposer_signature0) ->
      exists chunk,
        In chunk (chunks ++ List.flat_map vote_message_chunks votes) /\
        chunk_header_slot (chunk_message_header chunk) = s0 /\
        chunk_header_proposer (chunk_message_header chunk) = proposer0 /\
        chunk_header_root (chunk_message_header chunk) = root0 /\
        chunk_header_signature (chunk_message_header chunk) =
          proposer_signature0) ->
    slot_fallback_phase_step
      validators phase_gap0 fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      me now s slot_state = (slot_state', sent) ->
    cadence_slot_state_signatures_safe tr t slot_state ->
    (forall dst msg payload signature,
      In (dst, msg) sent ->
      signature = sign (validator_private_key me) payload ->
      cadence_direct_signed_payload
        me payload signature ((CMsgChorus msg) : CadenceMessageT) ->
      cadence_concrete_signature_safe tr t signature) ->
    forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus msg) : CadenceMessageT).
  Proof.
    intros Hsource Hstep Hstate Hdirect dst msg Hin.
    unfold slot_fallback_phase_step in Hstep.
    case_bool_decide.
    {
      destruct
        (fallback_vote_and_messages_for
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           me s slot_state)
        as [fallback_vote sent_chunks] eqn:Hfallback.
      inversion Hstep; subst slot_state' sent; clear Hstep.
      assert
        (Hfallback_shape :
          fallback_vote_slot fallback_vote = s /\
          fallback_vote_voter fallback_vote = me /\
          fallback_vote_signature fallback_vote =
            cadence_validator_sign_fallback_slot me s).
      {
        pose proof Hfallback as Hshape.
        unfold fallback_vote_and_messages_for in Hshape.
        destruct
          (fallback_evidence_and_messages_for_proposers
             validators fallback_reencoded_chunk
             fallback_reencoded_merkle_proof fallback_decoded_root
             cadence_validator_sign_fallback_entry
             me s slot_state (slot_proposers s)).
        inversion Hshape; subst.
        repeat split; reflexivity.
      }
      destruct Hfallback_shape as
        [Hfallback_slot [Hfallback_voter Hfallback_signature]].
      assert
        (Hfallback_safe :
          @FallbackVoteMessage_R Validator Root Sig Sig
            (cadence_safe_signature_relation
               (cadence_concrete_signature_safe tr t))
            fallback_vote fallback_vote /\
          Forall
            (fun sent0 =>
              cadence_sent_message_signatures_safe
                (cadence_concrete_signature_safe tr t)
                (fst sent0,
                 (CMsgChorus (snd sent0) : CadenceMessageT)))
            sent_chunks).
      {
        eapply cadence_fallback_vote_and_messages_signatures_safe.
        {
          exact Hsource.
        }
        {
          exact Hstate.
        }
        {
          exact Hfallback.
        }
        {
          intros proposer entry proposer_signature Hevidence.
          eapply Hdirect
            with
              (dst:=me)
              (msg:=MMsgFallbackVote fallback_vote)
              (payload:=SignFallbackEntryPayload entry).
          {
            apply in_or_app.
            right.
            unfold broadcast.
            apply in_map_iff.
            exists me.
            split.
            {
              reflexivity.
            }
            {
              apply validators_all.
            }
          }
          {
            reflexivity.
          }
          {
            refine
              (CadenceDirectFallbackEntry
                 (signer:=me) fallback_vote proposer entry
                 (cadence_validator_sign_fallback_entry me entry)
                 proposer_signature _ Hevidence).
            exact Hfallback_voter.
          }
        }
        {
          rewrite <- Hfallback_signature.
          eapply Hdirect
            with
              (dst:=me)
              (msg:=MMsgFallbackVote fallback_vote)
              (payload:=
                 SignFallbackSlotPayload
                   (fallback_vote_slot fallback_vote)).
          {
            apply in_or_app.
            right.
            unfold broadcast.
            apply in_map_iff.
            exists me.
            split.
            {
              reflexivity.
            }
            {
              apply validators_all.
            }
          }
          {
            rewrite Hfallback_slot, Hfallback_signature.
            reflexivity.
          }
          {
            refine
              (CadenceDirectFallbackPath
                 (signer:=me) fallback_vote _).
            exact Hfallback_voter.
          }
        }
      }
      destruct Hfallback_safe as [Hvote_safe Hchunks_safe].
      apply in_app_or in Hin as [Hin | Hin].
      {
        rewrite Forall_forall in Hchunks_safe.
        exact (proj2 (Hchunks_safe (dst, msg) Hin)).
      }
      {
        unfold broadcast in Hin.
        apply in_map_iff in Hin as [recipient [Hmessage Hrecipient]].
        inversion Hmessage; subst recipient msg; clear Hmessage.
        constructor.
        constructor.
        exact Hvote_safe.
      }
    }
    {
      inversion Hstep; subst slot_state' sent; clear Hstep.
      contradiction.
    }
  Qed.

  Lemma cadence_slot_phase_step_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (phase_gap0 : nat)
      (me : Validator) (s : SlotT)
      (st st' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    (forall me0 s0 proposer0 votes chunks root0 proposer_signature0,
      fallback_decoded_root me0 s0 proposer0 votes chunks =
        Some (root0, proposer_signature0) ->
      exists chunk,
        In chunk (chunks ++ List.flat_map vote_message_chunks votes) /\
        chunk_header_slot (chunk_message_header chunk) = s0 /\
        chunk_header_proposer (chunk_message_header chunk) = proposer0 /\
        chunk_header_root (chunk_message_header chunk) = root0 /\
        chunk_header_signature (chunk_message_header chunk) =
          proposer_signature0) ->
    slot_phase_step
      validators phase_gap0
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s st = (outputs, st', sent) ->
    cadence_local_state_signatures_safe tr t st ->
    (forall dst msg payload signature,
      In (dst, msg) sent ->
      signature = sign (validator_private_key me) payload ->
      cadence_direct_signed_payload
        me payload signature ((CMsgChorus msg) : CadenceMessageT) ->
      cadence_concrete_signature_safe tr t signature) ->
    forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus msg) : CadenceMessageT).
  Proof.
    intros Hsource Hstep Hstate Hdirect dst msg Hin.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (slot_vote_phase_step
          validators decrypt_share cadence_validator_sign_entry
          me now s (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote.
      destruct
        (slot_fallback_phase_step
          validators phase_gap0
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          fallback_decoded_root cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback.
      destruct
        (slot_mvba_phase_step
          phase_gap0 cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock now s slot_state2)
        as [slot_state3 outputs_mvba] eqn:Hmvba.
      inversion Hstep; subst st' outputs sent; clear Hstep Hmvba.
      assert
        (Hslot_state :
          cadence_slot_state_signatures_safe
            tr t (get_slot_state s st)).
      {
        apply cadence_get_slot_state_signatures_safe.
        exact Hstate.
      }
      assert
        (Hvote_sent :
          forall dst0 msg0,
            In (dst0, msg0) sent_vote ->
            cadence_message_signatures_safe
              (cadence_concrete_signature_safe tr t)
              ((CMsgChorus msg0) : CadenceMessageT)).
      {
        eapply cadence_slot_vote_phase_step_sent_signatures_safe.
        {
          exact Hvote.
        }
        {
          exact Hslot_state.
        }
        {
          intros dst0 msg0 payload signature Hin0 Hsignature Hdirect0.
          eapply (Hdirect dst0 msg0 payload signature).
          {
            apply in_or_app.
            left.
            exact Hin0.
          }
          {
            exact Hsignature.
          }
          {
            exact Hdirect0.
          }
        }
      }
      assert
        (Hslot_state1 :
          cadence_slot_state_signatures_safe tr t slot_state1).
      {
        eapply cadence_slot_vote_phase_step_preserves_signatures_safe;
          eauto.
      }
      assert
        (Hfallback_sent :
          forall dst0 msg0,
            In (dst0, msg0) sent_fallback ->
            cadence_message_signatures_safe
              (cadence_concrete_signature_safe tr t)
              ((CMsgChorus msg0) : CadenceMessageT)).
      {
        eapply cadence_slot_fallback_phase_step_sent_signatures_safe.
        {
          exact Hsource.
        }
        {
          exact Hfallback.
        }
        {
          exact Hslot_state1.
        }
        {
          intros dst0 msg0 payload signature Hin0 Hsignature Hdirect0.
          eapply (Hdirect dst0 msg0 payload signature).
          {
            apply in_or_app.
            right.
            exact Hin0.
          }
          {
            exact Hsignature.
          }
          {
            exact Hdirect0.
          }
        }
      }
      apply in_app_or in Hin as [Hin | Hin].
      {
        eapply Hvote_sent.
        exact Hin.
      }
      {
        eapply Hfallback_sent.
        exact Hin.
      }
    }
    {
      inversion Hstep; subst st' outputs sent; clear Hstep.
      contradiction.
    }
  Qed.

  Lemma cadence_process_fast_metablock_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    process_fast_metablock
      validators recover_proposals cadence_validator_sign_commit_entries
      me s mb slot_state = (slot_state', outputs, sent) ->
    @MetaBlock_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t)) mb mb ->
    (forall dst msg payload signature,
      In (dst, msg) sent ->
      signature = sign (validator_private_key me) payload ->
      cadence_direct_signed_payload
        me payload signature ((CMsgChorus msg) : CadenceMessageT) ->
      cadence_concrete_signature_safe tr t signature) ->
    forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus msg) : CadenceMessageT).
  Proof.
    intros Hprocess Hmb Hdirect dst msg Hin.
    unfold process_fast_metablock in Hprocess.
    case_bool_decide.
    {
      case_bool_decide.
      {
        inversion Hprocess; subst slot_state' outputs sent; clear Hprocess.
        apply in_app_or in Hin as [Hin | Hin].
        {
          unfold broadcast in Hin.
          apply in_map_iff in Hin as [recipient [Hmessage Hrecipient]].
          inversion Hmessage; subst recipient msg; clear Hmessage.
          constructor.
          constructor.
          exact Hmb.
        }
        {
          unfold broadcast in Hin.
          apply in_map_iff in Hin as [recipient [Hmessage Hrecipient]].
          inversion Hmessage; subst recipient msg; clear Hmessage.
          constructor.
          constructor.
          refine
            {| commit_vote_slot_R := eq_refl;
               commit_vote_voter_R := eq_refl;
               commit_vote_entries_R := eq_refl;
               commit_vote_signature_R := _ |}.
          split.
          {
            reflexivity.
          }
          {
            eapply Hdirect
              with
                (dst:=dst)
                (msg:=
                   MMsgCommitVote
                     (mkCommitVoteRecord
                        s me (metablock_entries mb)
                        (cadence_validator_sign_commit_entries
                           me s (metablock_entries mb))))
                (payload:=
                   SignCommitEntriesPayload s (metablock_entries mb)).
            {
              apply in_or_app.
              right.
              unfold broadcast.
              apply in_map_iff.
              exists dst.
              split.
              {
                reflexivity.
              }
              {
                exact Hrecipient.
              }
            }
            {
              reflexivity.
            }
            {
              refine
                (CadenceDirectFastCommit
                   (signer:=me)
                   (mkCommitVoteRecord
                      s me (metablock_entries mb)
                      (cadence_validator_sign_commit_entries
                         me s (metablock_entries mb))) _).
              reflexivity.
            }
          }
        }
      }
      {
        inversion Hprocess; subst slot_state' outputs sent; clear Hprocess.
        unfold broadcast in Hin.
        apply in_map_iff in Hin as [recipient [Hmessage Hrecipient]].
        inversion Hmessage; subst recipient msg; clear Hmessage.
        constructor.
        constructor.
        exact Hmb.
      }
    }
    {
      inversion Hprocess; subst slot_state' outputs sent; clear Hprocess.
      contradiction.
    }
  Qed.

  Lemma cadence_process_fast_metablock_and_due_mvba_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (phase_gap0 : nat)
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    process_fast_metablock_and_due_mvba
      validators phase_gap0 recover_proposals
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s mb slot_state = (slot_state', outputs, sent) ->
    @MetaBlock_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t)) mb mb ->
    (forall dst msg payload signature,
      In (dst, msg) sent ->
      signature = sign (validator_private_key me) payload ->
      cadence_direct_signed_payload
        me payload signature ((CMsgChorus msg) : CadenceMessageT) ->
      cadence_concrete_signature_safe tr t signature) ->
    forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus msg) : CadenceMessageT).
  Proof.
    intros Hprocess Hmb Hdirect dst msg Hin.
    unfold process_fast_metablock_and_due_mvba in Hprocess.
    destruct
      (process_fast_metablock validators recover_proposals
        cadence_validator_sign_commit_entries me s mb slot_state)
      as [[slot_state1 outputs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
        phase_gap0 cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock now s slot_state1)
      as [slot_state2 outputs_mvba] eqn:Hmvba.
    inversion Hprocess; subst slot_state' outputs sent; clear Hprocess Hmvba.
    eapply cadence_process_fast_metablock_sent_signatures_safe.
    {
      exact Hfast.
    }
    {
      exact Hmb.
    }
    {
      exact Hdirect.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma cadence_dissemination_messages_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (proposal : ProposalT) :
    proposal_proposer proposal = me ->
    (forall dst msg payload signature,
      In (dst, msg)
        (dissemination_messages
           validators proposal_root proposal_chunk proposal_merkle_proof
           cadence_validator_sign_proposal_root proposal) ->
      signature = sign (validator_private_key me) payload ->
      cadence_direct_signed_payload
        me payload signature ((CMsgChorus msg) : CadenceMessageT) ->
      cadence_concrete_signature_safe tr t signature) ->
    forall dst msg,
      In (dst, msg)
        (dissemination_messages
           validators proposal_root proposal_chunk proposal_merkle_proof
           cadence_validator_sign_proposal_root proposal) ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus msg) : CadenceMessageT).
  Proof.
    intros Hproposer Hdirect dst msg Hin.
    unfold dissemination_messages in Hin.
    apply in_map_iff in Hin as [recipient [Hmessage Hrecipient]].
    inversion Hmessage; subst recipient msg; clear Hmessage.
    constructor.
    constructor.
    refine
      {| chunk_message_header_R :=
           {| chunk_header_slot_R := eq_refl;
              chunk_header_proposer_R := eq_refl;
              chunk_header_root_R := eq_refl;
              chunk_header_signature_R := _ |};
         chunk_message_recipient_R := eq_refl;
         chunk_message_chunk_R := eq_refl;
         chunk_message_proof_R := eq_refl |}.
    split.
    {
      reflexivity.
    }
    {
      eapply Hdirect
        with
          (dst:=dst)
          (msg:=
             MMsgChunk
               (mkChunkMessage
                  (mkChunkHeader
                     (proposal_slot proposal)
                     (proposal_proposer proposal)
                     (proposal_root proposal)
                     (cadence_validator_sign_proposal_root
                        (proposal_proposer proposal)
                        (proposal_slot proposal)
                        (proposal_root proposal)))
                  dst (proposal_chunk proposal dst)
                  (proposal_merkle_proof proposal dst)))
          (payload:=
             SignProposalRootPayload
               (proposal_slot proposal) (proposal_root proposal)).
      {
        unfold dissemination_messages.
        apply in_map_iff.
        exists dst.
        split.
        {
          reflexivity.
        }
        {
          exact Hrecipient.
        }
      }
      {
        subst me.
        reflexivity.
      }
      {
        refine
          (CadenceDirectProposalRoot
             (signer:=me)
             (mkChunkMessage
                (mkChunkHeader
                   (proposal_slot proposal)
                   (proposal_proposer proposal)
                   (proposal_root proposal)
                   (cadence_validator_sign_proposal_root
                      (proposal_proposer proposal)
                      (proposal_slot proposal)
                      (proposal_root proposal)))
                dst (proposal_chunk proposal dst)
                (proposal_merkle_proof proposal dst)) _).
        simpl.
        exact Hproposer.
      }
    }
  Qed.

  Lemma cadence_partition_due_proposals_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator)
      (st : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (pending remaining : list ProposalT)
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    partition_due_proposals
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof cadence_validator_sign_proposal_root
      me now st pending = (remaining, sent) ->
    (forall dst msg payload signature,
      In (dst, msg) sent ->
      signature = sign (validator_private_key me) payload ->
      cadence_direct_signed_payload
        me payload signature ((CMsgChorus msg) : CadenceMessageT) ->
      cadence_concrete_signature_safe tr t signature) ->
    forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus msg) : CadenceMessageT).
  Proof.
    revert remaining sent.
    induction pending as [|proposal pending IH];
      intros remaining sent Hpartition Hdirect dst msg Hin; simpl in Hpartition.
    {
      inversion Hpartition; subst remaining sent.
      contradiction.
    }
    destruct
      (partition_due_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof cadence_validator_sign_proposal_root
         me now st pending)
      as [remaining0 sent0] eqn:Hrest.
    case_bool_decide.
    {
      inversion Hpartition; subst remaining sent; clear Hpartition.
      eapply IH.
      {
        reflexivity.
      }
      {
        exact Hdirect.
      }
      {
        exact Hin.
      }
    }
    case_bool_decide.
    {
      inversion Hpartition; subst remaining sent; clear Hpartition.
      apply in_app_or in Hin as [Hin | Hin].
      {
        eapply cadence_dissemination_messages_sent_signatures_safe.
        {
          destruct H0 as [Hown _].
          unfold own_slot_proposal in Hown.
          apply bool_decide_eq_true_1 in Hown as [Hproposer _].
          exact Hproposer.
        }
        {
          intros dst0 msg0 payload signature Hin0 Hsignature Hdirect0.
          eapply (Hdirect dst0 msg0 payload signature).
          {
            apply in_or_app.
            left.
            exact Hin0.
          }
          {
            exact Hsignature.
          }
          {
            exact Hdirect0.
          }
        }
        {
          exact Hin.
        }
      }
      {
        eapply IH.
        {
          reflexivity.
        }
        {
          intros dst0 msg0 payload signature Hin0 Hsignature Hdirect0.
          eapply (Hdirect dst0 msg0 payload signature).
          {
            apply in_or_app.
            right.
            exact Hin0.
          }
          {
            exact Hsignature.
          }
          {
            exact Hdirect0.
          }
        }
        {
          exact Hin.
        }
      }
    }
    {
      inversion Hpartition; subst remaining sent; clear Hpartition.
      eapply IH.
      {
        reflexivity.
      }
      {
        exact Hdirect.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_honest_input_handler_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator)
      (inp : @McpInput Validator Payload Root Sig MvbaCert)
      (st st' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    honest_input_handler validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_mvba_input valid_mvba_certificate
      me inp st = (outputs, st', sent) ->
    (forall dst msg payload signature,
      In (dst, msg) sent ->
      signature = sign (validator_private_key me) payload ->
      cadence_direct_signed_payload
        me payload signature ((CMsgChorus msg) : CadenceMessageT) ->
      cadence_concrete_signature_safe tr t signature) ->
    forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus msg) : CadenceMessageT).
  Proof.
    intros Hhandler Hdirect dst msg Hin.
    unfold honest_input_handler in Hhandler.
    destruct inp as [proposal | s | s mb cert].
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst outputs st' sent; contradiction.
    }
    {
      destruct (slot_opened s st || slot_resolved s st);
        inversion Hhandler; subst outputs st' sent; contradiction.
    }
    {
      case_bool_decide.
      {
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        unfold broadcast in Hin.
        apply in_map_iff in Hin as [recipient [Hmessage Hrecipient]].
        inversion Hmessage; subst recipient msg; clear Hmessage.
        constructor.
        constructor.
        refine
          {| fallback_commit_vote_slot_R := eq_refl;
             fallback_commit_vote_voter_R := eq_refl;
             fallback_commit_vote_entries_R := eq_refl;
             fallback_commit_vote_domain_signature_R := _;
             fallback_commit_vote_entries_signature_R := _ |}.
        {
          split.
          {
            reflexivity.
          }
          {
            eapply Hdirect
              with
                (dst:=dst)
                (msg:=
                   MMsgFallbackCommitVote
                     (mkFallbackCommitVoteRecord
                        s me (metablock_entries mb)
                        (cadence_validator_sign_fallback_entry
                           me (fallback_commit_marker me s))
                        (cadence_validator_sign_commit_entries
                           me s (metablock_entries mb))))
                (payload:=
                   SignFallbackEntryPayload
                     (fallback_commit_marker me s)).
            {
              unfold broadcast.
              apply in_map_iff.
              exists dst.
              split; [reflexivity | exact Hrecipient].
            }
            {
              reflexivity.
            }
            {
              refine
                (CadenceDirectFallbackCommitDomain
                   (signer:=me)
                   (mkFallbackCommitVoteRecord
                      s me (metablock_entries mb)
                      (cadence_validator_sign_fallback_entry
                         me (fallback_commit_marker me s))
                      (cadence_validator_sign_commit_entries
                         me s (metablock_entries mb))) _).
              reflexivity.
            }
          }
        }
        {
          split.
          {
            reflexivity.
          }
          {
            eapply Hdirect
              with
                (dst:=dst)
                (msg:=
                   MMsgFallbackCommitVote
                     (mkFallbackCommitVoteRecord
                        s me (metablock_entries mb)
                        (cadence_validator_sign_fallback_entry
                           me (fallback_commit_marker me s))
                        (cadence_validator_sign_commit_entries
                           me s (metablock_entries mb))))
                (payload:=
                   SignCommitEntriesPayload s (metablock_entries mb)).
            {
              unfold broadcast.
              apply in_map_iff.
              exists dst.
              split; [reflexivity | exact Hrecipient].
            }
            {
              reflexivity.
            }
            {
              refine
                (CadenceDirectFallbackCommitEntries
                   (signer:=me)
                   (mkFallbackCommitVoteRecord
                      s me (metablock_entries mb)
                      (cadence_validator_sign_fallback_entry
                         me (fallback_commit_marker me s))
                      (cadence_validator_sign_commit_entries
                         me s (metablock_entries mb))) _).
              reflexivity.
            }
          }
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; contradiction.
      }
    }
  Qed.

  Lemma cadence_try_fast_commit_certificate_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (entries : list EntryT)
      (votes cert : list CommitVoteRecordT) :
    Forall
      (fun vote =>
        @CommitVoteRecord_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          vote vote)
      votes ->
    cadence_try_fast_commit_certificate s entries votes = Some cert ->
    Forall
      (fun vote =>
        @CommitVoteRecord_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          vote vote)
      cert.
  Proof.
    intros Hvotes Htry.
    unfold cadence_try_fast_commit_certificate in Htry.
    unfold try_concrete_fast_commit_certificate in Htry.
    remember
      (List.filter
         (fun vote =>
            validator_member validators (commit_vote_voter vote) &&
            fast_commit_vote_matches
              cadence_validator_sign_commit_entries s entries vote)
         votes)
      as filtered eqn:Hfiltered in Htry.
    destruct
      (fast_commit_certificate_valid
         validators cadence_validator_sign_commit_entries
         s entries filtered); try discriminate.
    inversion Htry; subst cert; clear Htry.
    apply Forall_forall.
    intros vote Hin.
    subst filtered.
    apply List.filter_In in Hin as [Hin _].
    rewrite Forall_forall in Hvotes.
    exact (Hvotes vote Hin).
  Qed.

  Lemma cadence_try_fallback_commit_certificate_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (entries : list EntryT)
      (votes cert : list FallbackCommitVoteRecordT) :
    Forall
      (fun vote =>
        @FallbackCommitVoteRecord_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          vote vote)
      votes ->
    try_fallback_commit_certificate
      validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries s entries votes = Some cert ->
    Forall
      (fun vote =>
        @FallbackCommitVoteRecord_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          vote vote)
      cert.
  Proof.
    intros Hvotes Htry.
    unfold try_fallback_commit_certificate in Htry.
    remember
      (List.filter
         (fallback_commit_vote_matches
            cadence_validator_sign_fallback_entry
            cadence_validator_sign_commit_entries s entries)
         votes)
      as filtered eqn:Hfiltered in Htry.
    destruct
      (fallback_commit_certificate_valid
         validators cadence_validator_sign_fallback_entry
         cadence_validator_sign_commit_entries s entries filtered);
      try discriminate.
    inversion Htry; subst cert; clear Htry.
    apply Forall_forall.
    intros vote Hin.
    subst filtered.
    apply List.filter_In in Hin as [Hin _].
    rewrite Forall_forall in Hvotes.
    exact (Hvotes vote Hin).
  Qed.

  Lemma cadence_broadcast_chorus_message_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (msg : @McpMessage Validator Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert) :
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t)
      ((CMsgChorus msg) : CadenceMessageT) ->
    forall dst sent_msg,
      In (dst, sent_msg) (broadcast validators msg) ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus sent_msg) : CadenceMessageT).
  Proof.
    intros Hsafe dst sent_msg Hin.
    unfold broadcast in Hin.
    apply in_map_iff in Hin as [recipient [Hmessage _]].
    inversion Hmessage; subst recipient sent_msg.
    exact Hsafe.
  Qed.

  Lemma cadence_honest_net_handler_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me src : Validator)
      (msg : @McpMessage Validator Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert)
      (st st' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    (forall me0 s0 proposer0 votes chunks root0 proposer_signature0,
      fallback_decoded_root me0 s0 proposer0 votes chunks =
        Some (root0, proposer_signature0) ->
      exists chunk,
        In chunk (chunks ++ List.flat_map vote_message_chunks votes) /\
        chunk_header_slot (chunk_message_header chunk) = s0 /\
        chunk_header_proposer (chunk_message_header chunk) = proposer0 /\
        chunk_header_root (chunk_message_header chunk) = root0 /\
        chunk_header_signature (chunk_message_header chunk) =
          proposer_signature0) ->
    honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t)
      ((CMsgChorus msg) : CadenceMessageT) ->
    cadence_local_state_signatures_safe tr t st ->
    (forall dst sent_msg payload signature,
      In (dst, sent_msg) sent ->
      signature = sign (validator_private_key me) payload ->
      cadence_direct_signed_payload
        me payload signature ((CMsgChorus sent_msg) : CadenceMessageT) ->
      cadence_concrete_signature_safe tr t signature) ->
    forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus sent_msg) : CadenceMessageT).
  Proof.
    intros Hsource Hhandler Hmsg Hstate Hdirect dst sent_msg Hin.
    unfold honest_net_handler in Hhandler.
    destruct msg as
      [chunk | vote | s mb | vote | s entries cert | vote | vote
      | s entries cert | s mb cert].
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid.
      {
        case_bool_decide.
        {
          destruct (bool_decide (chunk_message_recipient chunk = me));
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
          {
            eapply cadence_broadcast_chorus_message_signatures_safe; eauto.
          }
          {
            contradiction.
          }
        }
        {
          inversion Hhandler; subst outputs st' sent; contradiction.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (vote_message_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember
          (if vote_seen vote (mss_votes slot_state0)
           then slot_state0
           else record_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hslot_safe : cadence_slot_state_signatures_safe tr t slot_state).
        {
          subst slot_state.
          destruct (vote_seen vote (mss_votes slot_state0)).
          {
            subst slot_state0.
            apply cadence_get_slot_state_signatures_safe.
            exact Hstate.
          }
          {
            apply cadence_record_vote_signatures_safe.
            {
              exact Hmsg.
            }
            {
              subst slot_state0.
              apply cadence_get_slot_state_signatures_safe.
              exact Hstate.
            }
          }
        }
        assert
          (Hlocal_safe :
            cadence_local_state_signatures_safe tr t
              (put_slot_state (vote_message_slot vote) slot_state st)).
        {
          apply cadence_put_slot_state_signatures_safe; assumption.
        }
        destruct
          (cadence_try_fast_metablock
             (vote_message_slot vote) (mss_votes slot_state))
          as [fast_mb|] eqn:Hfast.
        {
          case_bool_decide.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators network_delta recover_proposals
                 cadence_validator_sign_commit_entries
                 cadence_valid_fast_metablock cadence_valid_mvba_input
                 cadence_try_fallback_metablock
                 me now (vote_message_slot vote) fast_mb slot_state)
              as [[slot_state' phase_outputs] phase_sent] eqn:Hprocess.
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply
              cadence_process_fast_metablock_and_due_mvba_sent_signatures_safe.
            {
              exact Hprocess.
            }
            {
              eapply cadence_try_fast_metablock_signatures_safe.
              {
                pose proof Hslot_safe as Hslot_fields.
                cadence_open_slot_signature_safety Hslot_fields.
                exact Hvotes.
              }
              {
                exact Hfast.
              }
            }
            {
              exact Hdirect.
            }
            {
              exact Hin.
            }
          }
          {
            destruct
              (slot_phase_step
                 validators network_delta
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root
                 cadence_validator_sign_entry
                 cadence_validator_sign_fallback_entry
                 cadence_validator_sign_fallback_slot
                 cadence_valid_fast_metablock cadence_valid_mvba_input
                 cadence_try_fallback_metablock
                 me now (vote_message_slot vote)
                 (put_slot_state (vote_message_slot vote) slot_state st))
              as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply cadence_slot_phase_step_sent_signatures_safe; eauto.
          }
        }
        {
          destruct
            (slot_phase_step
               validators network_delta
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               cadence_validator_sign_entry
               cadence_validator_sign_fallback_entry
               cadence_validator_sign_fallback_slot
               cadence_valid_fast_metablock cadence_valid_mvba_input
               cadence_try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          eapply cadence_slot_phase_step_sent_signatures_safe; eauto.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators network_delta recover_proposals
             cadence_validator_sign_commit_entries
             cadence_valid_fast_metablock cadence_valid_mvba_input
             cadence_try_fallback_metablock me now s mb
             (get_slot_state s st))
          as [[slot_state' phase_outputs] phase_sent] eqn:Hprocess.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply
          cadence_process_fast_metablock_and_due_mvba_sent_signatures_safe.
        {
          exact Hprocess.
        }
        {
          inversion Hmsg; subst.
          match goal with
          | H : ConcreteMcpMessage_R _ _ _ |- _ => inversion H; subst
          end.
          assumption.
        }
        {
          exact Hdirect.
        }
        {
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (commit_vote_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember (record_commit_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hslot_safe : cadence_slot_state_signatures_safe tr t slot_state).
        {
          subst slot_state slot_state0.
          apply cadence_record_commit_vote_signatures_safe.
          {
            exact Hmsg.
          }
          {
            apply cadence_get_slot_state_signatures_safe.
            exact Hstate.
          }
        }
        destruct
          (cadence_try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state))
          as [fast_cert|] eqn:Hcert.
        {
          case_bool_decide.
          {
            destruct
              (emit_commit_outputs recover_proposals
                 (commit_vote_slot vote)
                 (mkMetaBlock
                    (commit_vote_slot vote)
                    (List.map
                       (fun entry =>
                          (entry_proposer entry, EvidenceFastQC entry []))
                       (commit_vote_entries vote))
                    None)
                 (put_slot_state (commit_vote_slot vote) slot_state st))
              as [commit_outputs emitted] eqn:Hemit.
            inversion Hhandler; subst outputs st' sent; clear Hhandler Hemit.
            eapply cadence_broadcast_chorus_message_signatures_safe.
            {
              constructor.
              constructor 5.
              apply cadence_forall_to_forall2_self.
              eapply cadence_try_fast_commit_certificate_signatures_safe.
              {
                pose proof Hslot_safe as Hslot_fields.
                cadence_open_slot_signature_safety Hslot_fields.
                exact Hcommit_votes.
              }
              {
                exact Hcert.
              }
            }
            {
              exact Hin.
            }
          }
          {
            inversion Hhandler; subst outputs st' sent; contradiction.
          }
        }
        {
          inversion Hhandler; subst outputs st' sent; contradiction.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (emit_commit_outputs recover_proposals s
             (mkMetaBlock s
                (List.map
                   (fun entry =>
                      (entry_proposer entry, EvidenceFastQC entry []))
                   entries)
                None) st)
          as [commit_outputs emitted] eqn:Hemit.
        inversion Hhandler; subst outputs st' sent; clear Hhandler Hemit.
        eapply cadence_broadcast_chorus_message_signatures_safe; eauto.
      }
      {
        inversion Hhandler; subst outputs st' sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (fallback_vote_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember (record_fallback_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hslot_safe : cadence_slot_state_signatures_safe tr t slot_state).
        {
          subst slot_state slot_state0.
          apply cadence_record_fallback_vote_signatures_safe.
          {
            exact Hmsg.
          }
          {
            apply cadence_get_slot_state_signatures_safe.
            exact Hstate.
          }
        }
        assert
          (Hlocal_safe :
            cadence_local_state_signatures_safe tr t
              (put_slot_state (fallback_vote_slot vote) slot_state st)).
        {
          apply cadence_put_slot_state_signatures_safe; assumption.
        }
        destruct
          (slot_phase_step
             validators network_delta
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             cadence_validator_sign_entry
             cadence_validator_sign_fallback_entry
             cadence_validator_sign_fallback_slot
             cadence_valid_fast_metablock cadence_valid_mvba_input
             cadence_try_fallback_metablock
             me now (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply cadence_slot_phase_step_sent_signatures_safe; eauto.
      }
      {
        inversion Hhandler; subst outputs st' sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (fallback_commit_vote_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember (record_fallback_commit_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hslot_safe : cadence_slot_state_signatures_safe tr t slot_state).
        {
          subst slot_state slot_state0.
          apply cadence_record_fallback_commit_vote_signatures_safe.
          {
            exact Hmsg.
          }
          {
            apply cadence_get_slot_state_signatures_safe.
            exact Hstate.
          }
        }
        destruct
          (try_fallback_commit_certificate
             validators cadence_validator_sign_fallback_entry
             cadence_validator_sign_commit_entries
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state))
          as [fallback_cert|] eqn:Hcert.
        {
          destruct
            (fallback_commit_certificate_valid
               validators cadence_validator_sign_fallback_entry
               cadence_validator_sign_commit_entries
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert)
            eqn:Hvalid.
          {
            destruct
              (emit_commit_outputs recover_proposals
                 (fallback_commit_vote_slot vote)
                 (mkMetaBlock
                    (fallback_commit_vote_slot vote)
                    (List.map
                       (fun entry =>
                          (entry_proposer entry,
                           EvidenceFallbackQC entry []))
                       (fallback_commit_vote_entries vote))
                    (Some []))
                 (put_slot_state
                    (fallback_commit_vote_slot vote) slot_state st))
              as [commit_outputs emitted] eqn:Hemit.
            inversion Hhandler; subst outputs st' sent; clear Hhandler Hemit.
            eapply cadence_broadcast_chorus_message_signatures_safe.
            {
              constructor.
              constructor 8.
              apply cadence_forall_to_forall2_self.
              eapply cadence_try_fallback_commit_certificate_signatures_safe.
              {
                pose proof Hslot_safe as Hslot_fields.
                cadence_open_slot_signature_safety Hslot_fields.
                exact Hfallback_commit_votes.
              }
              {
                exact Hcert.
              }
            }
            {
              exact Hin.
            }
          }
          {
            inversion Hhandler; subst outputs st' sent; contradiction.
          }
        }
        {
          inversion Hhandler; subst outputs st' sent; contradiction.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (emit_commit_outputs recover_proposals s
             (mkMetaBlock s
                (List.map
                   (fun entry =>
                      (entry_proposer entry, EvidenceFallbackQC entry []))
                   entries)
                (Some [])) st)
          as [commit_outputs emitted] eqn:Hemit.
        inversion Hhandler; subst outputs st' sent; clear Hhandler Hemit.
        eapply cadence_broadcast_chorus_message_signatures_safe; eauto.
      }
      {
        inversion Hhandler; subst outputs st' sent; contradiction.
      }
    }
    {
      inversion Hhandler; subst outputs st' sent; contradiction.
    }
  Qed.

  Lemma cadence_mcp_honest_timer_handler_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator) (tm : @McpTimer Validator)
      (st st' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert))
      (timer_commands : list (timer_command (@McpTimer Validator))) :
    (forall me0 s0 proposer0 votes chunks root0 proposer_signature0,
      fallback_decoded_root me0 s0 proposer0 votes chunks =
        Some (root0, proposer_signature0) ->
      exists chunk,
        In chunk (chunks ++ List.flat_map vote_message_chunks votes) /\
        chunk_header_slot (chunk_message_header chunk) = s0 /\
        chunk_header_proposer (chunk_message_header chunk) = proposer0 /\
        chunk_header_root (chunk_message_header chunk) = root0 /\
        chunk_header_signature (chunk_message_header chunk) =
          proposer_signature0) ->
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      now me tm st = (outputs, st', sent, timer_commands) ->
    cadence_local_state_signatures_safe tr t st ->
    (forall dst sent_msg payload signature,
      In (dst, sent_msg) sent ->
      signature = sign (validator_private_key me) payload ->
      cadence_direct_signed_payload
        me payload signature ((CMsgChorus sent_msg) : CadenceMessageT) ->
      cadence_concrete_signature_safe tr t signature) ->
    forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus sent_msg) : CadenceMessageT).
  Proof.
    intros Hsource Hhandler Hstate Hdirect dst sent_msg Hin.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [s | s | s | s].
    {
      unfold slot_start_timer_step in Hhandler.
      destruct
        (partition_due_proposals
           validators network_delta proposal_root proposal_chunk
           proposal_merkle_proof cadence_validator_sign_proposal_root
           me now st (mls_pending_proposals st))
        as [remaining sent_proposals] eqn:Hpartition.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      eapply cadence_partition_due_proposals_sent_signatures_safe; eauto.
    }
    all: destruct
      (slot_phase_step
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share fallback_decoded_root cadence_validator_sign_entry
         cadence_validator_sign_fallback_entry
         cadence_validator_sign_fallback_slot
         cadence_valid_fast_metablock cadence_valid_mvba_input
         cadence_try_fallback_metablock me now s st)
      as [[phase_outputs phase_state] phase_sent] eqn:Hphase;
      inversion Hhandler; subst outputs st' sent timer_commands;
      clear Hhandler;
      eapply cadence_slot_phase_step_sent_signatures_safe; eauto.
  Qed.

  Lemma cadence_wrap_mcp_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    (forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus msg) : CadenceMessageT)) ->
    forall dst msg,
      In (dst, msg) (wrap_mcp_sent sent) ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) msg.
  Proof.
    intros Hsafe dst msg Hin.
    unfold wrap_mcp_sent in Hin.
    apply in_map_iff in Hin as [[dst0 chorus_msg] [Hitem Hin]].
    inversion Hitem; subst dst0 msg; clear Hitem.
    eapply Hsafe.
    exact Hin.
  Qed.

  Lemma cadence_wrap_acs_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (sent : list (Validator * @CadenceAcsMessage Validator)) :
    forall (dst : Validator) (msg : CadenceMessageT),
      In (dst, msg) (wrap_acs_sent sent) ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) msg.
  Proof.
    intros dst msg Hin.
    unfold wrap_acs_sent in Hin.
    apply in_map_iff in Hin as [[dst0 acs_msg] [Hitem Hin]].
    inversion Hitem; subst dst0 msg; clear Hitem.
    constructor.
  Qed.

  Lemma cadence_route_conductor_outputs_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator)
      (conductor_outputs : list (@AcsConductorOutput Validator))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    forall dst msg,
      In
        (dst, msg)
        (@cr_sent Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert
           (cadence_route_conductor_outputs
              validators conductor_config acs_decision_delay
              me now conductor_outputs conductor acs)) ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) msg.
  Proof.
    revert conductor acs.
    induction conductor_outputs as [|out rest IH];
      intros conductor acs dst msg Hin.
    {
      cbn [cadence_route_conductor_outputs] in Hin.
      contradiction.
    }
    destruct out as [s not_before | window first_slot].
    {
      cbn [cadence_route_conductor_outputs] in Hin.
      eapply IH.
      exact Hin.
    }
    {
      cbn [cadence_route_conductor_outputs] in Hin.
      destruct
        (cadence_acs_handle_input validators me
           (CAcsInputPropose window first_slot) acs)
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (@cadence_feed_acs_decisions Validator Payload Root Sig
           conductor_config now acs_outputs conductor)
        as [[decision_outputs conductor'] decision_timers]
        eqn:Hdecisions.
      cbn in Hin.
      apply in_app_or in Hin as [Hin | Hin].
      {
        eapply cadence_wrap_acs_sent_signatures_safe.
        exact Hin.
      }
      {
        eapply IH.
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_feed_chorus_completions_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator)
      (mcp_outputs : list (@McpOutput Validator Payload Root Sig))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    forall dst msg,
      In
        (dst, msg)
        (@cr_sent Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert
           (cadence_feed_chorus_completions
              validators conductor_config acs_decision_delay
              me now mcp_outputs conductor acs)) ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) msg.
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|out rest IH];
      intros conductor acs dst msg Hin.
    {
      cbn [cadence_feed_chorus_completions] in Hin.
      contradiction.
    }
    destruct out as
      [finalized_vector | current_log | speculative_vector | opened_slot |
       completed_vector_slot | mvba_slot mvba_block];
      try (cbn [cadence_feed_chorus_completions] in Hin;
           eapply IH; exact Hin).
    destruct
      (acs_conductor_handle_input
         conductor_config
         (AcsCInputCompleted completed_vector_slot now) conductor)
      as [conductor_outputs conductor'] eqn:Hconductor.
    unfold cadence_feed_chorus_completions in Hin.
    rewrite Hconductor in Hin.
    cbn [cadence_feed_chorus_completions] in Hin.
    apply in_app_or in Hin as [Hin | Hin].
    {
      eapply cadence_route_conductor_outputs_sent_signatures_safe.
      exact Hin.
    }
    {
      eapply IH.
      exact Hin.
    }
  Qed.

  Lemma cadence_finish_chorus_step_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator)
      (mcp_outputs : list (@McpOutput Validator Payload Root Sig))
      (chorus : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : @CadenceLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timer_commands) ->
    forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) msg.
  Proof.
    intros Hfinish dst msg Hin.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (cadence_feed_chorus_completions
         validators conductor_config acs_decision_delay
         me now mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    inversion Hfinish; subst outputs st' sent timer_commands; clear Hfinish.
    subst routed.
    eapply cadence_feed_chorus_completions_sent_signatures_safe.
    exact Hin.
  Qed.

  Lemma cadence_open_scheduled_prefix_sends_nothing
      (me : Validator) (target : nat) (scheduled : list nat)
      (chorus chorus' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert))
      (timer_commands : list (timer_command (@McpTimer Validator))) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target scheduled chorus =
      (outputs, chorus', sent, timer_commands) ->
    sent = [].
  Proof.
    revert chorus chorus' outputs sent timer_commands.
    induction scheduled as [|slot_number rest IH];
      intros chorus chorus' outputs sent timer_commands Hopen; simpl in Hopen.
    {
      inversion Hopen; reflexivity.
    }
    destruct (bool_decide (slot_number <= target)).
    {
      destruct
        (cadence_open_chorus_slot
           network_delta phase_gap clock_epsilon
           me (acs_slot_at conductor_config slot_number) chorus)
        as [[[head_outputs head_chorus] head_sent] head_timers]
        eqn:Hhead.
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me target rest head_chorus)
        as [[[rest_outputs rest_chorus] rest_sent] rest_timers]
        eqn:Hrest.
      inversion Hopen; subst chorus' outputs sent timer_commands.
      assert (Hhead_sent : head_sent = []).
      {
        unfold cadence_open_chorus_slot in Hhead.
        destruct
          (slot_opened (acs_slot_at conductor_config slot_number) chorus ||
           slot_resolved (acs_slot_at conductor_config slot_number) chorus);
          inversion Hhead; reflexivity.
      }
      rewrite Hhead_sent.
      simpl.
      eapply IH.
      exact Hrest.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me target rest chorus)
        as [[[rest_outputs rest_chorus] rest_sent] rest_timers]
        eqn:Hrest.
      inversion Hopen; subst chorus' outputs sent timer_commands.
      simpl.
      eapply IH.
      exact Hrest.
    }
  Qed.

  Lemma cadence_honest_net_handler_full_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me src : Validator) (msg : CadenceMessageT)
      (st st' : @CadenceLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    (forall me0 s0 proposer0 votes chunks root0 proposer_signature0,
      fallback_decoded_root me0 s0 proposer0 votes chunks =
        Some (root0, proposer_signature0) ->
      exists chunk,
        In chunk (chunks ++ List.flat_map vote_message_chunks votes) /\
        chunk_header_slot (chunk_message_header chunk) = s0 /\
        chunk_header_proposer (chunk_message_header chunk) = proposer0 /\
        chunk_header_root (chunk_message_header chunk) = root0 /\
        chunk_header_signature (chunk_message_header chunk) =
          proposer_signature0) ->
    cadence_honest_net_handler_full
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent, timer_commands) ->
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t) msg ->
    cadence_local_state_signatures_safe tr t (cls_chorus st) ->
    (forall dst sent_msg payload signature,
      In (dst, sent_msg) sent ->
      signature = sign (validator_private_key me) payload ->
      cadence_direct_signed_payload me payload signature sent_msg ->
      cadence_concrete_signature_safe tr t signature) ->
    forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg.
  Proof.
    intros Hsource Hhandler Hmsg Hstate Hdirect dst sent_msg Hin.
    unfold cadence_honest_net_handler_full in Hhandler.
    destruct msg as [chorus_msg | acs_msg].
    {
      destruct
        (match chorus_msg with
         | MMsgFastCommitQC s _ _ | MMsgFallbackCommitQC s _ _ =>
             active_participating s (cls_chorus st)
         | _ => true
         end) eqn:Hactive.
      {
        destruct
          (honest_net_handler
             validators network_delta
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share recover_proposals fallback_decoded_root
             cadence_validator_sign_entry
             cadence_validator_sign_fallback_entry
             cadence_validator_sign_fallback_slot
             cadence_validator_sign_commit_entries
             valid_chunk_message valid_vote_message
             cadence_valid_fast_metablock cadence_valid_commit_vote
             cadence_valid_fast_commit_certificate valid_fallback_vote
             cadence_valid_mvba_input cadence_try_fast_metablock
             cadence_try_fast_commit_certificate
             cadence_try_fallback_metablock
             now me src chorus_msg (cls_chorus st))
          as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
        destruct
          (cadence_finish_chorus_step
             validators conductor_config acs_decision_delay
             me now mcp_outputs chorus'
             (cls_conductor st) (cls_acs st))
          as [[[routed_outputs routed_state] routed_sent] routed_timers]
          eqn:Hrouted.
        inversion Hhandler; subst outputs st' sent timer_commands;
          clear Hhandler.
        apply in_app_or in Hin as [Hin | Hin].
        {
          eapply cadence_wrap_mcp_sent_signatures_safe.
          {
            intros dst0 chorus_sent Hin0.
            eapply cadence_honest_net_handler_sent_signatures_safe;
              eauto.
            intros dst1 msg1 payload signature Hin1 Hsignature Hpayload.
            eapply Hdirect
              with
                (dst:=dst1)
                (sent_msg:=((CMsgChorus msg1) : CadenceMessageT))
                (payload:=payload).
            {
              apply in_or_app.
              left.
              unfold wrap_mcp_sent.
              apply in_map_iff.
              exists (dst1, msg1).
              split; [reflexivity | exact Hin1].
            }
            {
              exact Hsignature.
            }
            {
              exact Hpayload.
            }
          }
          {
            exact Hin.
          }
        }
        {
          eapply cadence_finish_chorus_step_sent_signatures_safe; eauto.
        }
      }
      {
        inversion Hhandler; subst outputs st' sent timer_commands;
          contradiction.
      }
    }
    {
      destruct
        (cadence_acs_handle_message
           validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[routed_outputs routed_state] routed_timers] eqn:Hrouted.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      eapply cadence_wrap_acs_sent_signatures_safe.
      exact Hin.
    }
  Qed.

  Lemma cadence_honest_input_handler_full_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (inp : CadenceInputT)
      (st st' : @CadenceLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    cadence_honest_input_handler_full
      validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries cadence_valid_mvba_input
      valid_mvba_certificate conductor_config acs_decision_delay
      me inp st = (outputs, st', sent, timer_commands) ->
    (forall dst sent_msg payload signature,
      In (dst, sent_msg) sent ->
      signature = sign (validator_private_key me) payload ->
      cadence_direct_signed_payload me payload signature sent_msg ->
      cadence_concrete_signature_safe tr t signature) ->
    forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg.
  Proof.
    intros Hhandler Hdirect dst sent_msg Hin.
    unfold cadence_honest_input_handler_full in Hhandler.
    destruct inp as [proposal | now s mb cert].
    {
      destruct
        (honest_input_handler
           validators cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries cadence_valid_mvba_input
           valid_mvba_certificate me (MInputProposal proposal)
           (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      eapply cadence_wrap_mcp_sent_signatures_safe.
      {
        intros dst0 chorus_sent Hin0.
        eapply cadence_honest_input_handler_sent_signatures_safe; eauto.
        intros dst1 msg1 payload signature Hin1 Hsignature Hpayload.
        eapply Hdirect
          with
            (dst:=dst1)
            (sent_msg:=((CMsgChorus msg1) : CadenceMessageT))
            (payload:=payload).
        {
          unfold wrap_mcp_sent.
          apply in_map_iff.
          exists (dst1, msg1).
          split; [reflexivity | exact Hin1].
        }
        {
          exact Hsignature.
        }
        {
          exact Hpayload.
        }
      }
      {
        exact Hin.
      }
    }
    {
      destruct
        (honest_input_handler
           validators cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries cadence_valid_mvba_input
           valid_mvba_certificate me (MInputMvbaDecision s mb cert)
           (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[routed_outputs routed_state] routed_sent] routed_timers]
        eqn:Hrouted.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      apply in_app_or in Hin as [Hin | Hin].
      {
        eapply cadence_wrap_mcp_sent_signatures_safe.
        {
          intros dst0 chorus_sent Hin0.
          eapply cadence_honest_input_handler_sent_signatures_safe; eauto.
          intros dst1 msg1 payload signature Hin1 Hsignature Hpayload.
          eapply Hdirect
            with
              (dst:=dst1)
              (sent_msg:=((CMsgChorus msg1) : CadenceMessageT))
              (payload:=payload).
          {
            apply in_or_app.
            left.
            unfold wrap_mcp_sent.
            apply in_map_iff.
            exists (dst1, msg1).
            split; [reflexivity | exact Hin1].
          }
          {
            exact Hsignature.
          }
          {
            exact Hpayload.
          }
        }
        {
          exact Hin.
        }
      }
      {
        eapply cadence_finish_chorus_step_sent_signatures_safe; eauto.
      }
    }
  Qed.

  Lemma cadence_honest_startup_handler_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator)
      (st st' : @CadenceLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay
      me st = (outputs, st', sent, timer_commands) ->
    forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg.
  Proof.
    intros Hhandler dst sent_msg Hin.
    unfold cadence_honest_startup_handler in Hhandler.
    destruct (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'] eqn:Hstartup.
    remember
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay
         me 0 conductor_outputs conductor' (cls_acs st))
      as routed eqn:Hrouted.
    inversion Hhandler; subst outputs st' sent timer_commands;
      clear Hhandler.
    subst routed.
    eapply cadence_route_conductor_outputs_sent_signatures_safe.
    exact Hin.
  Qed.

  Lemma cadence_honest_timer_handler_sent_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator) (tm : @CadenceTimer Validator)
      (st st' : @CadenceLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    (forall me0 s0 proposer0 votes chunks root0 proposer_signature0,
      fallback_decoded_root me0 s0 proposer0 votes chunks =
        Some (root0, proposer_signature0) ->
      exists chunk,
        In chunk (chunks ++ List.flat_map vote_message_chunks votes) /\
        chunk_header_slot (chunk_message_header chunk) = s0 /\
        chunk_header_proposer (chunk_message_header chunk) = proposer0 /\
        chunk_header_root (chunk_message_header chunk) = root0 /\
        chunk_header_signature (chunk_message_header chunk) =
          proposer_signature0) ->
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timer_commands) ->
    cadence_local_state_signatures_safe tr t (cls_chorus st) ->
    (forall dst sent_msg payload signature,
      In (dst, sent_msg) sent ->
      signature = sign (validator_private_key me) payload ->
      cadence_direct_signed_payload me payload signature sent_msg ->
      cadence_concrete_signature_safe tr t signature) ->
    forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg.
  Proof.
    intros Hsource Hhandler Hstate Hdirect dst sent_msg Hin.
    unfold cadence_honest_timer_handler in Hhandler.
    destruct tm as [chorus_timer | s | window].
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           cadence_validator_sign_proposal_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot cadence_valid_fast_metablock
           cadence_valid_mvba_input cadence_try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timers] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[routed_outputs routed_state] routed_sent] routed_timers]
        eqn:Hrouted.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      apply in_app_or in Hin as [Hin | Hin].
      {
        eapply cadence_wrap_mcp_sent_signatures_safe.
        {
          intros dst0 chorus_sent Hin0.
          eapply cadence_mcp_honest_timer_handler_sent_signatures_safe;
            eauto.
          intros dst1 msg1 payload signature Hin1 Hsignature Hpayload.
          eapply Hdirect
            with
              (dst:=dst1)
              (sent_msg:=((CMsgChorus msg1) : CadenceMessageT))
              (payload:=payload).
          {
            apply in_or_app.
            left.
            unfold wrap_mcp_sent.
            apply in_map_iff.
            exists (dst1, msg1).
            split; [reflexivity | exact Hin1].
          }
          {
            exact Hsignature.
          }
          {
            exact Hpayload.
          }
        }
        {
          exact Hin.
        }
      }
      {
        eapply cadence_finish_chorus_step_sent_signatures_safe; eauto.
      }
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timers] eqn:Hopen.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus'
           (cls_conductor st) (cls_acs st))
        as [[[routed_outputs routed_state] routed_sent] routed_timers]
        eqn:Hrouted.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      apply in_app_or in Hin as [Hin | Hin].
      {
        assert (Hmcp_sent : mcp_sent = []).
        {
          eapply cadence_open_scheduled_prefix_sends_nothing.
          exact Hopen.
        }
        subst mcp_sent.
        contradiction.
      }
      {
        eapply cadence_finish_chorus_step_sent_signatures_safe; eauto.
      }
    }
    {
      destruct
        (cadence_acs_handle_decide_timer
           validators window (cls_acs st))
        as [acs_outputs acs'] eqn:Hacs.
      destruct
        (cadence_finish_acs_step
           conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[routed_outputs routed_state] routed_timers] eqn:Hrouted.
      inversion Hhandler; subst outputs st' sent timer_commands;
        contradiction.
    }
  Qed.

  Lemma cadence_concrete_net_handler_sent_signatures_safe
      (parametricity : CadenceByzantineHandlerRelParametricity
        byzantine_handlers)
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me src : Validator) (msg : CadenceMessageT)
      (st st' : @CadenceNodeState Validator Payload Root Chunk MerkleProof
        Share Sig CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    (forall me0 s0 proposer0 votes chunks root0 proposer_signature0,
      fallback_decoded_root me0 s0 proposer0 votes chunks =
        Some (root0, proposer_signature0) ->
      exists chunk,
        In chunk (chunks ++ List.flat_map vote_message_chunks votes) /\
        chunk_header_slot (chunk_message_header chunk) = s0 /\
        chunk_header_proposer (chunk_message_header chunk) = proposer0 /\
        chunk_header_root (chunk_message_header chunk) = root0 /\
        chunk_header_signature (chunk_message_header chunk) =
          proposer_signature0) ->
    @net_handlers CadenceConcreteTimedParamsT
      now me src msg st = (outputs, st', sent) ->
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t) msg ->
    cadence_node_state_signatures_safe tr t st ->
    (match st with
     | CadenceHonestNodeState _ => node_is_honest me = true
     | CadenceByzantineNodeState _ => node_is_honest me = false
     end) ->
    (node_is_honest me = true ->
     forall dst sent_msg payload signature,
      In (dst, sent_msg) sent ->
      signature = sign (validator_private_key me) payload ->
      cadence_direct_signed_payload me payload signature sent_msg ->
      cadence_concrete_signature_safe tr t signature) ->
    forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg.
  Proof.
    intros Hsource Hhandler Hmsg Hstate Hshape Hdirect dst sent_msg Hin.
    cbn in Hhandler.
    destruct st as [honest_state | byzantine_state]; simpl in Hshape;
      cbn [cadence_net_handler] in Hhandler.
    {
      unfold cadence_honest_net_handler in Hhandler.
      destruct
        (cadence_honest_net_handler_full
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message
           cadence_valid_fast_metablock cadence_valid_commit_vote
           cadence_valid_fast_commit_certificate valid_fallback_vote
           cadence_valid_mvba_input cadence_try_fast_metablock
           cadence_try_fast_commit_certificate cadence_try_fallback_metablock
           conductor_config acs_decision_delay
           now me src msg honest_state)
        as [[[honest_outputs honest_state'] honest_sent] honest_timers]
        eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      specialize (Hdirect Hshape).
      eapply cadence_honest_net_handler_full_sent_signatures_safe; eauto.
    }
    {
      destruct
        (cadence_concrete_byzantine_net_handler
           now me src msg byzantine_state)
        as [[byzantine_outputs byzantine_state'] byzantine_sent]
        eqn:Hbyzantine.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      cbn [cadence_node_state_signatures_safe] in Hstate.
      pose proof
        (cadence_parametric_net_handler_preserves_safe
           parametricity
           (KeySafe:=fun key =>
             In key cadence_concrete_byzantine_initial_keys)
           (SignatureSafe:=cadence_concrete_signature_safe tr t)
           sign now me src (msg:=msg) (st:=byzantine_state))
        as Hrelated.
      specialize
        (Hrelated
           (cadence_byzantine_key_signature_safe tr t) Hmsg Hstate).
      cbn in Hrelated.
      unfold cadence_concrete_byzantine_net_handler in Hbyzantine.
      rewrite Hbyzantine in Hrelated.
      destruct
        (cadence_handler_result_related_outputs_and_sent_safe
           (KeySafe:=fun key =>
             In key cadence_concrete_byzantine_initial_keys)
           (SignatureSafe:=cadence_concrete_signature_safe tr t)
           (outputs:=byzantine_outputs)
           (state:=byzantine_state') (sent:=byzantine_sent) Hrelated)
        as [_ Hsent].
      rewrite Forall_forall in Hsent.
      specialize (Hsent (dst, sent_msg) Hin).
      unfold cadence_sent_message_signatures_safe in Hsent.
      destruct Hsent as [_ Hsent].
      exact Hsent.
    }
  Qed.

  Lemma cadence_concrete_input_handler_sent_signatures_safe
      (parametricity : CadenceByzantineHandlerRelParametricity
        byzantine_handlers)
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (inp : CadenceInputT)
      (st st' : @CadenceNodeState Validator Payload Root Chunk MerkleProof
        Share Sig CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    @input_handlers CadenceConcreteTimedParamsT
      me inp st = (outputs, st', sent) ->
    cadence_input_signatures_safe
      (cadence_concrete_signature_safe tr t) inp ->
    cadence_node_state_signatures_safe tr t st ->
    (match st with
     | CadenceHonestNodeState _ => node_is_honest me = true
     | CadenceByzantineNodeState _ => node_is_honest me = false
     end) ->
    (node_is_honest me = true ->
     forall dst sent_msg payload signature,
      In (dst, sent_msg) sent ->
      signature = sign (validator_private_key me) payload ->
      cadence_direct_signed_payload me payload signature sent_msg ->
      cadence_concrete_signature_safe tr t signature) ->
    forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg.
  Proof.
    intros Hhandler Hinp Hstate Hshape Hdirect dst sent_msg Hin.
    cbn in Hhandler.
    destruct st as [honest_state | byzantine_state]; simpl in Hshape;
      cbn [cadence_input_handler] in Hhandler.
    {
      specialize (Hdirect Hshape).
      unfold cadence_honest_input_handler in Hhandler.
      destruct inp as [proposal | now s mb cert].
      {
        destruct
          (honest_input_handler
             (FastCommitCert:=FastCommitCertT)
             validators cadence_validator_sign_fallback_entry
             cadence_validator_sign_commit_entries cadence_valid_mvba_input
             valid_mvba_certificate me (MInputProposal proposal)
             (cls_chorus honest_state))
          as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply cadence_wrap_mcp_sent_signatures_safe.
        {
          intros dst0 chorus_sent Hin0.
          eapply cadence_honest_input_handler_sent_signatures_safe; eauto.
          intros dst1 msg1 payload signature Hin1 Hsignature Hpayload.
          eapply Hdirect
            with
              (dst:=dst1)
              (sent_msg:=((CMsgChorus msg1) : CadenceMessageT))
              (payload:=payload).
          {
            unfold wrap_mcp_sent.
            apply in_map_iff.
            exists (dst1, msg1).
            split; [reflexivity | exact Hin1].
          }
          {
            exact Hsignature.
          }
          {
            exact Hpayload.
          }
        }
        {
          exact Hin.
        }
      }
      {
        destruct
          (honest_input_handler
             (FastCommitCert:=FastCommitCertT)
             validators cadence_validator_sign_fallback_entry
             cadence_validator_sign_commit_entries cadence_valid_mvba_input
             valid_mvba_certificate me (MInputMvbaDecision s mb cert)
             (cls_chorus honest_state))
          as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
        destruct
          (cadence_finish_chorus_step
             validators conductor_config acs_decision_delay
             me now mcp_outputs chorus'
             (cls_conductor honest_state) (cls_acs honest_state))
          as [[[routed_outputs routed_state] routed_sent] routed_timers]
          eqn:Hrouted.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        apply in_app_or in Hin as [Hin | Hin].
        {
          eapply cadence_wrap_mcp_sent_signatures_safe.
          {
            intros dst0 chorus_sent Hin0.
            eapply cadence_honest_input_handler_sent_signatures_safe; eauto.
            intros dst1 msg1 payload signature Hin1 Hsignature Hpayload.
            eapply Hdirect
              with
                (dst:=dst1)
                (sent_msg:=((CMsgChorus msg1) : CadenceMessageT))
                (payload:=payload).
            {
              apply in_or_app.
              left.
              unfold wrap_mcp_sent.
              apply in_map_iff.
              exists (dst1, msg1).
              split; [reflexivity | exact Hin1].
            }
            {
              exact Hsignature.
            }
            {
              exact Hpayload.
            }
          }
          {
            exact Hin.
          }
        }
        {
          eapply cadence_finish_chorus_step_sent_signatures_safe; eauto.
        }
      }
    }
    {
      destruct
        (cadence_concrete_byzantine_input_handler
           me inp byzantine_state)
        as [[byzantine_outputs byzantine_state'] byzantine_sent]
        eqn:Hbyzantine.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      cbn [cadence_node_state_signatures_safe] in Hstate.
      pose proof
        (cadence_parametric_input_handler_preserves_safe
           parametricity
           (KeySafe:=fun key =>
             In key cadence_concrete_byzantine_initial_keys)
           (SignatureSafe:=cadence_concrete_signature_safe tr t)
           sign me (inp:=inp) (st:=byzantine_state))
        as Hrelated.
      specialize
        (Hrelated
           (cadence_byzantine_key_signature_safe tr t) Hinp Hstate).
      cbn in Hrelated.
      unfold cadence_concrete_byzantine_input_handler in Hbyzantine.
      rewrite Hbyzantine in Hrelated.
      destruct
        (cadence_handler_result_related_outputs_and_sent_safe
           (KeySafe:=fun key =>
             In key cadence_concrete_byzantine_initial_keys)
           (SignatureSafe:=cadence_concrete_signature_safe tr t)
           (outputs:=byzantine_outputs)
           (state:=byzantine_state') (sent:=byzantine_sent) Hrelated)
        as [_ Hsent].
      rewrite Forall_forall in Hsent.
      specialize (Hsent (dst, sent_msg) Hin).
      unfold cadence_sent_message_signatures_safe in Hsent.
      destruct Hsent as [_ Hsent].
      exact Hsent.
    }
  Qed.

  Lemma cadence_concrete_startup_handler_sent_signatures_safe
      (parametricity : CadenceByzantineHandlerRelParametricity
        byzantine_handlers)
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator)
      (st st' : @CadenceNodeState Validator Payload Root Chunk MerkleProof
        Share Sig CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    @startup_handler CadenceConcreteTimedParamsT
      me st = (outputs, st', sent, timer_commands) ->
    cadence_node_state_signatures_safe tr t st ->
    forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg.
  Proof.
    intros Hhandler Hstate dst sent_msg Hin.
    cbn in Hhandler.
    destruct st as [honest_state | byzantine_state];
      cbn [cadence_startup_handler] in Hhandler.
    {
      destruct
        (cadence_honest_startup_handler
           validators conductor_config acs_decision_delay me honest_state)
        as [[[honest_outputs honest_state'] honest_sent] honest_timers]
        eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      eapply cadence_honest_startup_handler_sent_signatures_safe; eauto.
    }
    {
      destruct
        (cadence_concrete_byzantine_startup_handler me byzantine_state)
        as [[[byzantine_outputs byzantine_state'] byzantine_sent]
          byzantine_timers] eqn:Hbyzantine.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      cbn [cadence_node_state_signatures_safe] in Hstate.
      pose proof
        (cadence_parametric_startup_handler_preserves_safe
           parametricity
           (KeySafe:=fun key =>
             In key cadence_concrete_byzantine_initial_keys)
           (SignatureSafe:=cadence_concrete_signature_safe tr t)
           sign me (st:=byzantine_state))
        as Hrelated.
      specialize
        (Hrelated
           (cadence_byzantine_key_signature_safe tr t) Hstate).
      cbn in Hrelated.
      unfold cadence_concrete_byzantine_startup_handler in Hbyzantine.
      rewrite Hbyzantine in Hrelated.
      destruct
        (cadence_timer_handler_result_related_outputs_and_sent_safe
           (KeySafe:=fun key =>
             In key cadence_concrete_byzantine_initial_keys)
           (SignatureSafe:=cadence_concrete_signature_safe tr t)
           (outputs:=byzantine_outputs)
           (state:=byzantine_state') (sent:=byzantine_sent)
           (timers:=byzantine_timers) Hrelated)
        as [_ Hsent].
      rewrite Forall_forall in Hsent.
      specialize (Hsent (dst, sent_msg) Hin).
      unfold cadence_sent_message_signatures_safe in Hsent.
      destruct Hsent as [_ Hsent].
      exact Hsent.
    }
  Qed.

  Lemma cadence_concrete_timer_handler_sent_signatures_safe
      (parametricity : CadenceByzantineHandlerRelParametricity
        byzantine_handlers)
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator) (tm : @CadenceTimer Validator)
      (st st' : @CadenceNodeState Validator Payload Root Chunk MerkleProof
        Share Sig CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    (forall me0 s0 proposer0 votes chunks root0 proposer_signature0,
      fallback_decoded_root me0 s0 proposer0 votes chunks =
        Some (root0, proposer_signature0) ->
      exists chunk,
        In chunk (chunks ++ List.flat_map vote_message_chunks votes) /\
        chunk_header_slot (chunk_message_header chunk) = s0 /\
        chunk_header_proposer (chunk_message_header chunk) = proposer0 /\
        chunk_header_root (chunk_message_header chunk) = root0 /\
        chunk_header_signature (chunk_message_header chunk) =
          proposer_signature0) ->
    @handle_timer CadenceConcreteTimedParamsT
      now me tm st = (outputs, st', sent, timer_commands) ->
    cadence_node_state_signatures_safe tr t st ->
    (match st with
     | CadenceHonestNodeState _ => node_is_honest me = true
     | CadenceByzantineNodeState _ => node_is_honest me = false
     end) ->
    (node_is_honest me = true ->
     forall dst sent_msg payload signature,
      In (dst, sent_msg) sent ->
      signature = sign (validator_private_key me) payload ->
      cadence_direct_signed_payload me payload signature sent_msg ->
      cadence_concrete_signature_safe tr t signature) ->
    forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg.
  Proof.
    intros Hsource Hhandler Hstate Hshape Hdirect dst sent_msg Hin.
    cbn in Hhandler.
    destruct st as [honest_state | byzantine_state]; simpl in Hshape;
      cbn [cadence_timer_handler] in Hhandler.
    {
      specialize (Hdirect Hshape).
      destruct
        (cadence_honest_timer_handler
           validators network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           cadence_validator_sign_proposal_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot cadence_valid_fast_metablock
           cadence_valid_mvba_input cadence_try_fallback_metablock
           conductor_config acs_decision_delay
           now me tm honest_state)
        as [[[honest_outputs honest_state'] honest_sent] honest_timers]
        eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      eapply cadence_honest_timer_handler_sent_signatures_safe; eauto.
    }
    {
      destruct
        (cadence_concrete_byzantine_timer_handler
           now me tm byzantine_state)
        as [[[byzantine_outputs byzantine_state'] byzantine_sent]
          byzantine_timers] eqn:Hbyzantine.
      inversion Hhandler; subst outputs st' sent timer_commands;
        clear Hhandler.
      cbn [cadence_node_state_signatures_safe] in Hstate.
      pose proof
        (cadence_parametric_timer_handler_preserves_safe
           parametricity
           (KeySafe:=fun key =>
             In key cadence_concrete_byzantine_initial_keys)
           (SignatureSafe:=cadence_concrete_signature_safe tr t)
           sign now me tm (st:=byzantine_state))
        as Hrelated.
      specialize
        (Hrelated
           (cadence_byzantine_key_signature_safe tr t) Hstate).
      cbn in Hrelated.
      unfold cadence_concrete_byzantine_timer_handler in Hbyzantine.
      rewrite Hbyzantine in Hrelated.
      destruct
        (cadence_timer_handler_result_related_outputs_and_sent_safe
           (KeySafe:=fun key =>
             In key cadence_concrete_byzantine_initial_keys)
           (SignatureSafe:=cadence_concrete_signature_safe tr t)
           (outputs:=byzantine_outputs)
           (state:=byzantine_state') (sent:=byzantine_sent)
           (timers:=byzantine_timers) Hrelated)
        as [_ Hsent].
      rewrite Forall_forall in Hsent.
      specialize (Hsent (dst, sent_msg) Hin).
      unfold cadence_sent_message_signatures_safe in Hsent.
      destruct Hsent as [_ Hsent].
      exact Hsent.
    }
  Qed.

  Lemma cadence_fast_evidence_for_proposers_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (proposers : list Validator)
      (evidence selected : list (Validator * @Evidence Validator Root Sig)) :
    Forall
      (fun item =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) item item)
      evidence ->
    fast_evidence_for_proposers s proposers evidence = Some selected ->
    Forall
      (fun item =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) item item)
      selected.
  Proof.
    intros Hevidence.
    revert selected.
    induction proposers as [|proposer proposers IH]; intros selected Hselected;
      simpl in Hselected.
    {
      inversion Hselected; constructor.
    }
    destruct (lookup_evidence proposer evidence) as [ev|] eqn:Hlookup;
      try discriminate.
    destruct (evidence_fast_qc_for_slot_proposer s proposer ev);
      try discriminate.
    destruct (fast_evidence_for_proposers s proposers evidence)
      as [rest|] eqn:Hrest; try discriminate.
    inversion Hselected; subst selected.
    constructor.
    {
      split.
      {
        reflexivity.
      }
      {
        eapply cadence_lookup_evidence_signatures_safe; eauto.
      }
    }
    {
      eapply IH; eauto.
    }
  Qed.

  Lemma cadence_fast_metablock_from_evidence_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT)
      (evidence : list (Validator * @Evidence Validator Root Sig))
      (mb : MetaBlockT) :
    Forall
      (fun item =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) item item)
      evidence ->
    fast_metablock_from_evidence s evidence = Some mb ->
    @MetaBlock_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t)) mb mb.
  Proof.
    intros Hevidence Hmb.
    unfold fast_metablock_from_evidence in Hmb.
    destruct (fast_evidence_for_proposers s (slot_proposers s) evidence)
      as [selected|] eqn:Hselected; try discriminate.
    inversion Hmb; subst mb.
    constructor; simpl.
    {
      reflexivity.
    }
    {
      apply cadence_forall_to_forall2_self.
      eapply cadence_fast_evidence_for_proposers_signatures_safe; eauto.
    }
    {
      exact I.
    }
  Qed.

  Lemma cadence_fallback_harvested_evidence_from_votes_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (votes : list FallbackVoteMessageT)
      (evidence : list (Validator * @Evidence Validator Root Sig)) :
    Forall
      (fun vote =>
        @FallbackVoteMessage_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) vote vote)
      votes ->
    Forall
      (fun item =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) item item)
      evidence ->
    Forall
      (fun item =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) item item)
      (fallback_harvested_evidence_from_votes s votes evidence).
  Proof.
    intros Hvotes.
    revert evidence.
    induction Hvotes as [|vote votes Hvote _ IH]; intros evidence Hevidence;
      simpl.
    {
      exact Hevidence.
    }
    apply IH.
    eapply cadence_merge_fallback_harvested_evidence_signatures_safe.
    {
      apply cadence_forall2_self_to_forall.
      exact (fallback_vote_evidence_R Hvote).
    }
    {
      exact Hevidence.
    }
  Qed.

  Lemma cadence_fallback_signed_evidence_from_vote_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (proposer : Validator) (vote : FallbackVoteMessageT)
      (ev : @Evidence Validator Root Sig) :
    @FallbackVoteMessage_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t)) vote vote ->
    fallback_signed_evidence_from_vote s proposer vote = Some ev ->
    @Evidence_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t)) ev ev.
  Proof.
    intros Hvote Hev.
    unfold fallback_signed_evidence_from_vote in Hev.
    destruct (lookup_evidence proposer (fallback_vote_evidence vote))
      as [found|] eqn:Hlookup; try discriminate.
    destruct found; try discriminate.
    case_bool_decide; try discriminate.
    inversion Hev; subst ev.
    eapply cadence_lookup_evidence_signatures_safe.
    {
      apply cadence_forall2_self_to_forall.
      exact (fallback_vote_evidence_R Hvote).
    }
    {
      exact Hlookup.
    }
  Qed.

  Lemma cadence_fallback_signed_evidence_from_votes_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (proposer : Validator) (votes : list FallbackVoteMessageT) :
    Forall
      (fun vote =>
        @FallbackVoteMessage_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) vote vote)
      votes ->
    Forall
      (fun ev =>
        @Evidence_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) ev ev)
      (fallback_signed_evidence_from_votes_for_proposer s proposer votes).
  Proof.
    induction 1 as [|vote votes Hvote _ IH]; simpl.
    {
      constructor.
    }
    destruct (fallback_signed_evidence_from_vote s proposer vote)
      as [ev|] eqn:Hev.
    {
      constructor.
      {
        eapply cadence_fallback_signed_evidence_from_vote_signatures_safe;
          eauto.
      }
      {
        exact IH.
      }
    }
    {
      exact IH.
    }
  Qed.

  Lemma cadence_fallback_matching_signed_entries_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (entry : EntryT) (evidence : list (@Evidence Validator Root Sig)) :
    Forall
      (fun ev =>
        @Evidence_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) ev ev)
      evidence ->
    Forall
      (fun signed =>
        @SignedEntry_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) signed signed)
      (fallback_matching_signed_entries entry evidence).
  Proof.
    induction 1 as [|ev evidence Hev _ IH]; simpl.
    {
      constructor.
    }
    destruct ev; simpl in *; try exact IH.
    inversion Hev; subst.
    case_bool_decide.
    {
      constructor.
      {
        constructor; try reflexivity; assumption.
      }
      {
        exact IH.
      }
    }
    {
      exact IH.
    }
  Qed.

  Lemma cadence_first_fallback_qc_from_signed_entries_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (evidence : list (@Evidence Validator Root Sig))
      (qc : @Evidence Validator Root Sig) :
    Forall
      (fun ev =>
        @Evidence_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) ev ev)
      evidence ->
    first_fallback_qc_from_signed_entries validators evidence = Some qc ->
    @Evidence_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t)) qc qc.
  Proof.
    intros Hevidence.
    revert qc.
    induction Hevidence as [|ev evidence Hev Hevidence_tail IH];
      intros qc Hqc; simpl in Hqc.
    {
      discriminate.
    }
    destruct ev.
    {
      eapply IH; eauto.
    }
    {
      cbn [fallback_signed_to_signed_entry
        fallback_signed_entry_eq] in Hqc.
      rewrite (bool_decide_true (fallback_entry = fallback_entry)) in Hqc
        by reflexivity.
      case_bool_decide.
      {
        inversion Hqc; subst qc.
        constructor.
        apply cadence_forall_to_forall2_self.
        inversion Hev; subst.
        constructor.
        {
          constructor; try reflexivity; assumption.
        }
        {
          eapply cadence_fallback_matching_signed_entries_signatures_safe.
          exact Hevidence_tail.
        }
      }
      {
        eapply IH; eauto.
      }
    }
    {
      eapply IH; eauto.
    }
    {
      eapply IH; eauto.
    }
  Qed.

  Lemma cadence_conflicting_fallback_positive_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (first : @Evidence Validator Root Sig)
      (rest : list (@Evidence Validator Root Sig))
      (equiv : @Evidence Validator Root Sig) :
    @Evidence_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t)) first first ->
    Forall
      (fun ev =>
        @Evidence_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) ev ev)
      rest ->
    conflicting_fallback_positive first rest = Some equiv ->
    @Evidence_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t)) equiv equiv.
  Proof.
    intros Hfirst Hrest.
    destruct first as
      [fast_entry fast_votes
      | first_entry first_voter first_signature first_proposer_signature
      | fallback_entry fallback_votes
      | equiv_slot equiv_proposer equiv_root1 equiv_signature1
          equiv_root2 equiv_signature2].
    {
      intros Hequiv; destruct rest;
        cbn [conflicting_fallback_positive] in Hequiv;
        discriminate Hequiv.
    }
    {
      destruct first_proposer_signature as [first_proposer_signature|].
      {
        destruct (entry_root first_entry) as [first_root|] eqn:Hfirst_root.
        {
          dependent destruction Hfirst.
          match goal with
          | H : option_sig_R _ (Some _) (Some _) |- _ => cbn in H
          end.
          induction Hrest as [|candidate rest Hcandidate _ IH];
            intros Hequiv;
            cbn [conflicting_fallback_positive] in Hequiv;
            rewrite Hfirst_root in Hequiv; simpl in Hequiv.
          {
            discriminate.
          }
          destruct candidate as
            [candidate_fast_entry candidate_fast_votes
            | candidate_entry candidate_voter candidate_signature
                candidate_proposer_signature
            | candidate_fallback_entry candidate_fallback_votes
            | candidate_equiv_slot candidate_equiv_proposer candidate_root1
                candidate_signature1 candidate_root2 candidate_signature2].
          {
            eapply IH; eauto.
          }
          {
            destruct candidate_proposer_signature
              as [candidate_proposer_signature|].
            {
              destruct (entry_root candidate_entry) as [candidate_root|]
                eqn:Hcandidate_root.
              {
                simpl in Hequiv.
                dependent destruction Hcandidate.
                match goal with
                | H : option_sig_R _ (Some _) (Some _) |- _ => cbn in H
                end.
                case_bool_decide.
                {
                  inversion Hequiv; subst equiv.
                  constructor; assumption.
                }
                {
                  eapply IH; eauto.
                }
              }
              {
                simpl in Hequiv.
                eapply IH; eauto.
              }
            }
            {
              eapply IH; eauto.
            }
          }
          {
            eapply IH; eauto.
          }
          {
            eapply IH; eauto.
          }
        }
        {
          intro Hequiv.
          destruct rest as [|candidate rest];
            cbn [conflicting_fallback_positive] in Hequiv;
            rewrite Hfirst_root in Hequiv;
            discriminate Hequiv.
        }
      }
      {
        intros Hequiv; destruct rest;
          cbn [conflicting_fallback_positive] in Hequiv;
          discriminate Hequiv.
      }
    }
    {
      intros Hequiv; destruct rest;
        cbn [conflicting_fallback_positive] in Hequiv;
        discriminate Hequiv.
    }
    {
      intros Hequiv; destruct rest;
        cbn [conflicting_fallback_positive] in Hequiv;
        discriminate Hequiv.
    }
  Qed.

  Lemma cadence_first_equiv_cert_from_signed_entries_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (evidence : list (@Evidence Validator Root Sig))
      (equiv : @Evidence Validator Root Sig) :
    Forall
      (fun ev =>
        @Evidence_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) ev ev)
      evidence ->
    first_equiv_cert_from_signed_entries evidence = Some equiv ->
    @Evidence_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t)) equiv equiv.
  Proof.
    intros Hevidence.
    revert equiv.
    induction Hevidence as [|ev evidence Hev Hevidence_tail IH];
      intros equiv Hequiv; simpl in Hequiv.
    {
      discriminate.
    }
    destruct (conflicting_fallback_positive ev evidence)
      as [candidate|] eqn:Hcandidate.
    {
      inversion Hequiv; subst equiv.
      eapply cadence_conflicting_fallback_positive_signatures_safe; eauto.
    }
    {
      eapply IH; eauto.
    }
  Qed.

  Lemma cadence_fallback_certified_evidence_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (evidence : list (@Evidence Validator Root Sig))
      (certified : @Evidence Validator Root Sig) :
    Forall
      (fun ev =>
        @Evidence_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) ev ev)
      evidence ->
    fallback_certified_evidence_from_signed_entries validators evidence =
      Some certified ->
    @Evidence_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t)) certified certified.
  Proof.
    intros Hevidence Hcertified.
    unfold fallback_certified_evidence_from_signed_entries in Hcertified.
    destruct (first_equiv_cert_from_signed_entries evidence)
      as [equiv|] eqn:Hequiv.
    {
      inversion Hcertified; subst certified.
      eapply cadence_first_equiv_cert_from_signed_entries_signatures_safe;
        eauto.
    }
    {
      eapply cadence_first_fallback_qc_from_signed_entries_signatures_safe;
        eauto.
    }
  Qed.

  Lemma cadence_fallback_evidence_from_votes_for_proposer_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (votes : list FallbackVoteMessageT)
      (harvested : list (Validator * @Evidence Validator Root Sig))
      (proposer : Validator)
      (item : Validator * @Evidence Validator Root Sig) :
    Forall
      (fun vote =>
        @FallbackVoteMessage_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) vote vote)
      votes ->
    Forall
      (fun harvested_item =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          harvested_item harvested_item)
      harvested ->
    fallback_evidence_from_votes_for_proposer
      validators s votes harvested proposer = Some item ->
    @EvidenceItem_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t)) item item.
  Proof.
    intros Hvotes Hharvested Hitem.
    unfold fallback_evidence_from_votes_for_proposer in Hitem.
    destruct (lookup_evidence proposer harvested) as [found|]
      eqn:Hlookup.
    {
      destruct found.
      {
        inversion Hitem; subst item.
        split.
        {
          reflexivity.
        }
        {
          eapply cadence_lookup_evidence_signatures_safe; eauto.
        }
      }
      all: destruct
        (fallback_certified_evidence_from_signed_entries validators
           (fallback_signed_evidence_from_votes_for_proposer
              s proposer votes)) as [certified|] eqn:Hcertified;
        try discriminate Hitem;
        inversion Hitem; subst item;
        split; [reflexivity |].
      all: eapply cadence_fallback_certified_evidence_signatures_safe;
        [eapply cadence_fallback_signed_evidence_from_votes_signatures_safe;
         exact Hvotes | exact Hcertified].
    }
    {
      destruct
        (fallback_certified_evidence_from_signed_entries validators
           (fallback_signed_evidence_from_votes_for_proposer
              s proposer votes)) as [certified|] eqn:Hcertified;
        try discriminate Hitem.
      inversion Hitem; subst item.
      split.
      {
        reflexivity.
      }
      {
        eapply cadence_fallback_certified_evidence_signatures_safe.
        {
          eapply cadence_fallback_signed_evidence_from_votes_signatures_safe.
          exact Hvotes.
        }
        {
          exact Hcertified.
        }
      }
    }
  Qed.

  Lemma cadence_fallback_evidence_from_votes_for_proposers_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (votes : list FallbackVoteMessageT)
      (harvested : list (Validator * @Evidence Validator Root Sig))
      (proposers : list Validator) :
    Forall
      (fun vote =>
        @FallbackVoteMessage_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) vote vote)
      votes ->
    Forall
      (fun harvested_item =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t))
          harvested_item harvested_item)
      harvested ->
    Forall
      (fun item =>
        @EvidenceItem_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) item item)
      (fallback_evidence_from_votes_for_proposers
         validators s votes harvested proposers).
  Proof.
    intros Hvotes Hharvested.
    induction proposers as [|proposer proposers IH]; simpl.
    {
      constructor.
    }
    destruct (fallback_evidence_from_votes_for_proposer
      validators s votes harvested proposer) as [item|] eqn:Hitem.
    {
      constructor.
      {
        eapply
          (cadence_fallback_evidence_from_votes_for_proposer_signatures_safe
             (tr:=tr) (t:=t) s (votes:=votes) (harvested:=harvested)
             proposer (item:=item)).
        {
          exact Hvotes.
        }
        {
          exact Hharvested.
        }
        {
          exact Hitem.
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

  Lemma cadence_fallback_path_vote_records_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (votes : list FallbackVoteMessageT) :
    Forall
      (fun vote =>
        @FallbackVoteMessage_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) vote vote)
      votes ->
    Forall
      (fun vote =>
        @FallbackPathVoteRecord_R Validator Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) vote vote)
      (List.map fallback_path_vote_record_of_message votes).
  Proof.
    induction 1 as [|vote votes Hvote _ IH]; simpl.
    {
      constructor.
    }
    {
      constructor.
      {
        constructor; simpl; try reflexivity.
        exact (fallback_vote_signature_R Hvote).
      }
      {
        exact IH.
      }
    }
  Qed.

  Lemma cadence_fallback_metablock_from_votes_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (votes : list FallbackVoteMessageT) :
    Forall
      (fun vote =>
        @FallbackVoteMessage_R Validator Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) vote vote)
      votes ->
    @MetaBlock_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t))
      (fallback_metablock_from_votes validators s votes)
      (fallback_metablock_from_votes validators s votes).
  Proof.
    intro Hvotes.
    unfold fallback_metablock_from_votes.
    cbn zeta.
    set (harvested := fallback_harvested_evidence_from_votes s votes []).
    set (evidence :=
      fallback_evidence_from_votes_for_proposers
        validators s votes harvested (slot_proposers s)).
    assert (Hharvested :
      Forall
        (fun item =>
          @EvidenceItem_R Validator Root Sig Sig
            (cadence_safe_signature_relation
               (cadence_concrete_signature_safe tr t)) item item)
        harvested).
    {
      subst harvested.
      eapply cadence_fallback_harvested_evidence_from_votes_signatures_safe.
      {
        exact Hvotes.
      }
      {
        constructor.
      }
    }
    assert (Hevidence :
      Forall
        (fun item =>
          @EvidenceItem_R Validator Root Sig Sig
            (cadence_safe_signature_relation
               (cadence_concrete_signature_safe tr t)) item item)
        evidence).
    {
      subst evidence.
      eapply
        cadence_fallback_evidence_from_votes_for_proposers_signatures_safe;
        eauto.
    }
    constructor; simpl.
    {
      reflexivity.
    }
    {
      apply cadence_forall_to_forall2_self.
      exact Hevidence.
    }
    {
      destruct (List.forallb evidence_item_is_fast evidence); simpl.
      {
        exact I.
      }
      {
        apply cadence_forall_to_forall2_self.
        eapply cadence_fallback_path_vote_records_signatures_safe.
        exact Hvotes.
      }
    }
  Qed.

  Lemma cadence_slot_mvba_phase_step_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (phase_gap0 : nat) (s : SlotT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig)) :
    slot_mvba_phase_step
      phase_gap0 cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock now s slot_state =
      (slot_state', outputs) ->
    cadence_slot_state_signatures_safe tr t slot_state ->
    Forall
      (fun output =>
        @McpOutput_R Validator Payload Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) output output)
      outputs.
  Proof.
    intros Hstep Hsafe.
    cadence_open_slot_signature_safety Hsafe.
    unfold slot_mvba_phase_step in Hstep.
    case_bool_decide.
    {
      destruct (fast_metablock_from_evidence s (mss_evidence slot_state))
        as [fast_mb|] eqn:Hfast.
      {
        case_bool_decide.
        {
          inversion Hstep; subst slot_state' outputs.
          constructor.
          {
            constructor.
            eapply cadence_fast_metablock_from_evidence_signatures_safe;
              eauto.
          }
          {
            constructor.
          }
        }
        {
          destruct
            (cadence_try_fallback_metablock
               s (mss_fallback_votes slot_state))
            as [fallback_mb|] eqn:Hfallback.
          {
            case_bool_decide.
            {
              inversion Hstep; subst slot_state' outputs.
              constructor.
              {
                constructor.
                unfold cadence_try_fallback_metablock in Hfallback.
                inversion Hfallback; subst fallback_mb.
                eapply cadence_fallback_metablock_from_votes_signatures_safe.
                exact Hfallback_votes.
              }
              {
                constructor.
              }
            }
            {
              inversion Hstep; subst slot_state' outputs.
              constructor.
            }
          }
          {
            inversion Hstep; subst slot_state' outputs.
            constructor.
          }
        }
      }
      {
        destruct
          (cadence_try_fallback_metablock
             s (mss_fallback_votes slot_state))
          as [fallback_mb|] eqn:Hfallback.
        {
          case_bool_decide.
          {
            inversion Hstep; subst slot_state' outputs.
            constructor.
            {
              constructor.
              unfold cadence_try_fallback_metablock in Hfallback.
              inversion Hfallback; subst fallback_mb.
              eapply cadence_fallback_metablock_from_votes_signatures_safe.
              exact Hfallback_votes.
            }
            {
              constructor.
            }
          }
          {
            inversion Hstep; subst slot_state' outputs.
            constructor.
          }
        }
        {
          inversion Hstep; subst slot_state' outputs.
          constructor.
        }
      }
    }
    {
      inversion Hstep; subst slot_state' outputs.
      constructor.
    }
  Qed.

  Lemma cadence_slot_phase_step_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (phase_gap0 : nat) (me : Validator) (s : SlotT)
      (st st' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    slot_phase_step
      validators phase_gap0
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s st = (outputs, st', sent) ->
    cadence_local_state_signatures_safe tr t st ->
    (forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus msg) : CadenceMessageT)) ->
    Forall
      (fun output =>
        @McpOutput_R Validator Payload Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) output output)
      outputs.
  Proof.
    intros Hstep Hsafe Hsent.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (slot_vote_phase_step
          validators decrypt_share cadence_validator_sign_entry
          me now s (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote.
      destruct
        (slot_fallback_phase_step
          validators phase_gap0
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          fallback_decoded_root cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback.
      destruct
        (slot_mvba_phase_step
          phase_gap0 cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock now s slot_state2)
        as [slot_state3 outputs_mvba] eqn:Hmvba.
      inversion Hstep; subst st' outputs sent; clear Hstep.
      eapply cadence_slot_mvba_phase_step_outputs_signatures_safe.
      {
        exact Hmvba.
      }
      eapply cadence_slot_fallback_phase_step_preserves_signatures_safe.
      {
        exact Hfallback.
      }
      {
        eapply cadence_slot_vote_phase_step_preserves_signatures_safe.
        {
          exact Hvote.
        }
        {
          apply cadence_get_slot_state_signatures_safe.
          exact Hsafe.
        }
        {
          intros dst msg Hin.
          eapply (Hsent dst msg).
          apply in_or_app.
          left.
          exact Hin.
        }
      }
      {
        intros dst msg Hin.
        eapply (Hsent dst msg).
        apply in_or_app.
        right.
        exact Hin.
      }
    }
    {
      inversion Hstep; subst outputs.
      constructor.
    }
  Qed.

  Lemma cadence_process_fast_metablock_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    process_fast_metablock validators recover_proposals
      cadence_validator_sign_commit_entries
      me s mb slot_state = (slot_state', outputs, sent) ->
    Forall
      (fun output =>
        @McpOutput_R Validator Payload Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) output output)
      outputs.
  Proof.
    intro Hprocess.
    unfold process_fast_metablock in Hprocess.
    cbn zeta in Hprocess.
    case_bool_decide.
    {
      case_bool_decide;
        inversion Hprocess; subst outputs;
        repeat constructor.
    }
    {
      inversion Hprocess; subst outputs.
      constructor.
    }
  Qed.

  Lemma cadence_process_fast_metablock_and_due_mvba_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (phase_gap0 : nat) (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' :
        @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    process_fast_metablock_and_due_mvba
      validators phase_gap0 recover_proposals
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s mb slot_state = (slot_state', outputs, sent) ->
    @MetaBlock_R Validator Root Sig Sig
      (cadence_safe_signature_relation
         (cadence_concrete_signature_safe tr t)) mb mb ->
    cadence_slot_state_signatures_safe tr t slot_state ->
    (forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus msg) : CadenceMessageT)) ->
    Forall
      (fun output =>
        @McpOutput_R Validator Payload Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) output output)
      outputs.
  Proof.
    intros Hprocess Hmb Hsafe Hsent.
    unfold process_fast_metablock_and_due_mvba in Hprocess.
    destruct
      (process_fast_metablock validators recover_proposals
        cadence_validator_sign_commit_entries me s mb slot_state)
      as [[slot_state1 outputs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
        phase_gap0 cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock now s slot_state1)
      as [slot_state2 outputs_mvba] eqn:Hmvba.
    inversion Hprocess; subst slot_state' outputs sent; clear Hprocess.
    apply Forall_app.
    split.
    {
      eapply cadence_process_fast_metablock_outputs_signatures_safe.
      exact Hfast.
    }
    {
      eapply cadence_slot_mvba_phase_step_outputs_signatures_safe.
      {
        exact Hmvba.
      }
      {
        eapply cadence_process_fast_metablock_preserves_signatures_safe.
        {
          exact Hfast.
        }
        {
          exact Hmb.
        }
        {
          exact Hsafe.
        }
        {
          exact Hsent.
        }
      }
    }
  Qed.

  Lemma cadence_emit_commit_outputs_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (mb : MetaBlockT)
      (st st' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig)) :
    emit_commit_outputs recover_proposals s mb st = (outputs, st') ->
    Forall
      (fun output =>
        @McpOutput_R Validator Payload Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) output output)
      outputs.
  Proof.
    intro Hemit.
    unfold emit_commit_outputs in Hemit.
    inversion Hemit; subst outputs.
    repeat constructor.
  Qed.

  Lemma cadence_honest_input_handler_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator)
      (inp : @McpInput Validator Payload Root Sig MvbaCert)
      (st st' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    honest_input_handler validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_mvba_input valid_mvba_certificate
      me inp st = (outputs, st', sent) ->
    Forall
      (fun output =>
        @McpOutput_R Validator Payload Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) output output)
      outputs.
  Proof.
    intro Hhandler.
    unfold honest_input_handler in Hhandler.
    destruct inp as [proposal | s | s mb cert].
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst outputs;
        constructor.
    }
    {
      destruct (slot_opened s st || slot_resolved s st);
        inversion Hhandler; subst outputs;
        repeat constructor.
    }
    {
      case_bool_decide;
        inversion Hhandler; subst outputs;
        constructor.
    }
  Qed.

  Lemma cadence_mcp_honest_timer_handler_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator) (tm : @McpTimer Validator)
      (st st' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert))
      (timer_commands : list (timer_command (@McpTimer Validator))) :
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      now me tm st = (outputs, st', sent, timer_commands) ->
    cadence_local_state_signatures_safe tr t st ->
    (forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus msg) : CadenceMessageT)) ->
    Forall
      (fun output =>
        @McpOutput_R Validator Payload Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) output output)
      outputs.
  Proof.
    intros Hhandler Hsafe Hsent.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [s | s | s | s].
    {
      unfold slot_start_timer_step in Hhandler.
      destruct
        (partition_due_proposals
          validators network_delta proposal_root proposal_chunk
          proposal_merkle_proof cadence_validator_sign_proposal_root
          me now st (mls_pending_proposals st))
        as [remaining sent_proposals].
      inversion Hhandler; subst outputs.
      constructor.
    }
    all: destruct
      (slot_phase_step validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root cadence_validator_sign_entry
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock me now s st)
      as [[phase_outputs phase_state] phase_sent] eqn:Hphase;
      inversion Hhandler; subst outputs st' sent timer_commands;
      eapply cadence_slot_phase_step_outputs_signatures_safe; eauto.
  Qed.

  Lemma cadence_honest_net_handler_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me src : Validator)
      (msg : @McpMessage Validator Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert)
      (st st' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert)) :
    honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t)
      ((CMsgChorus msg) : CadenceMessageT) ->
    cadence_local_state_signatures_safe tr t st ->
    (forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t)
        ((CMsgChorus sent_msg) : CadenceMessageT)) ->
    Forall
      (fun output =>
        @McpOutput_R Validator Payload Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) output output)
      outputs.
  Proof.
    intros Hhandler Hmsg Hsafe Hsent.
    unfold honest_net_handler in Hhandler.
    destruct msg as
      [chunk | vote | s mb | vote | s entries cert | vote | vote
      | s entries cert | s mb cert].
    {
      destruct (valid_chunk_message chunk).
      {
        case_bool_decide.
        {
          destruct (bool_decide (chunk_message_recipient chunk = me));
            inversion Hhandler; subst outputs;
            constructor.
        }
        {
          inversion Hhandler; subst outputs.
          constructor.
        }
      }
      {
        inversion Hhandler; subst outputs.
        constructor.
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (vote_message_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember
          (if vote_seen vote (mss_votes slot_state0)
           then slot_state0
           else record_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hslot_safe : cadence_slot_state_signatures_safe tr t slot_state).
        {
          subst slot_state.
          destruct (vote_seen vote (mss_votes slot_state0)).
          {
            subst slot_state0.
            apply cadence_get_slot_state_signatures_safe.
            exact Hsafe.
          }
          {
            apply cadence_record_vote_signatures_safe.
            {
              exact Hmsg.
            }
            {
              subst slot_state0.
              apply cadence_get_slot_state_signatures_safe.
              exact Hsafe.
            }
          }
        }
        assert
          (Hlocal_safe :
            cadence_local_state_signatures_safe tr t
              (put_slot_state (vote_message_slot vote) slot_state st)).
        {
          apply cadence_put_slot_state_signatures_safe; assumption.
        }
        destruct
          (cadence_try_fast_metablock
            (vote_message_slot vote) (mss_votes slot_state))
          as [fast_mb|] eqn:Hfast.
        {
          case_bool_decide.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                validators network_delta recover_proposals
                cadence_validator_sign_commit_entries
                cadence_valid_fast_metablock cadence_valid_mvba_input
                cadence_try_fallback_metablock
                me now (vote_message_slot vote) fast_mb slot_state)
              as [[slot_state' phase_outputs] phase_sent] eqn:Hprocess.
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply
              cadence_process_fast_metablock_and_due_mvba_outputs_signatures_safe.
            {
              exact Hprocess.
            }
            {
              eapply cadence_try_fast_metablock_signatures_safe.
              {
                pose proof Hslot_safe as Hslot_fields.
                cadence_open_slot_signature_safety Hslot_fields.
                exact Hvotes.
              }
              {
                exact Hfast.
              }
            }
            {
              exact Hslot_safe.
            }
            {
              exact Hsent.
            }
          }
          {
            destruct
              (slot_phase_step
                validators network_delta
                fallback_reencoded_chunk fallback_reencoded_merkle_proof
                decrypt_share fallback_decoded_root
                cadence_validator_sign_entry
                cadence_validator_sign_fallback_entry
                cadence_validator_sign_fallback_slot
                cadence_valid_fast_metablock cadence_valid_mvba_input
                cadence_try_fallback_metablock
                me now (vote_message_slot vote)
                (put_slot_state (vote_message_slot vote) slot_state st))
              as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply cadence_slot_phase_step_outputs_signatures_safe; eauto.
          }
        }
        {
          destruct
            (slot_phase_step
              validators network_delta
              fallback_reencoded_chunk fallback_reencoded_merkle_proof
              decrypt_share fallback_decoded_root
              cadence_validator_sign_entry
              cadence_validator_sign_fallback_entry
              cadence_validator_sign_fallback_slot
              cadence_valid_fast_metablock cadence_valid_mvba_input
              cadence_try_fallback_metablock
              me now (vote_message_slot vote)
              (put_slot_state (vote_message_slot vote) slot_state st))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          inversion Hhandler; subst outputs st' sent; clear Hhandler.
          eapply cadence_slot_phase_step_outputs_signatures_safe; eauto.
        }
      }
      {
        inversion Hhandler; subst outputs.
        constructor.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (process_fast_metablock_and_due_mvba
            validators network_delta recover_proposals
            cadence_validator_sign_commit_entries
            cadence_valid_fast_metablock cadence_valid_mvba_input
            cadence_try_fallback_metablock me now s mb
            (get_slot_state s st))
          as [[slot_state' phase_outputs] phase_sent] eqn:Hprocess.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply
          cadence_process_fast_metablock_and_due_mvba_outputs_signatures_safe.
        {
          exact Hprocess.
        }
        {
          inversion Hmsg; subst.
          match goal with
          | H : ConcreteMcpMessage_R _ _ _ |- _ => inversion H; subst
          end.
          assumption.
        }
        {
          apply cadence_get_slot_state_signatures_safe.
          exact Hsafe.
        }
        {
          exact Hsent.
        }
      }
      {
        inversion Hhandler; subst outputs.
        constructor.
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (commit_vote_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember (record_commit_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        destruct
          (cadence_try_fast_commit_certificate
            (commit_vote_slot vote) (commit_vote_entries vote)
            (mss_commit_votes slot_state)) as [fast_cert|] eqn:Hcert.
        {
          case_bool_decide.
          {
            destruct
              (emit_commit_outputs recover_proposals
                (commit_vote_slot vote)
                (mkMetaBlock
                   (commit_vote_slot vote)
                   (List.map
                      (fun entry =>
                         (entry_proposer entry, EvidenceFastQC entry []))
                      (commit_vote_entries vote))
                   None)
                (put_slot_state (commit_vote_slot vote) slot_state st))
              as [commit_outputs emitted] eqn:Hemit.
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply cadence_emit_commit_outputs_outputs_signatures_safe.
            exact Hemit.
          }
          {
            inversion Hhandler; subst outputs.
            constructor.
          }
        }
        {
          inversion Hhandler; subst outputs.
          constructor.
        }
      }
      {
        inversion Hhandler; subst outputs.
        constructor.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (emit_commit_outputs recover_proposals s
            (mkMetaBlock s
              (List.map
                (fun entry =>
                   (entry_proposer entry, EvidenceFastQC entry []))
                entries)
              None) st)
          as [commit_outputs emitted] eqn:Hemit.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply cadence_emit_commit_outputs_outputs_signatures_safe.
        exact Hemit.
      }
      {
        inversion Hhandler; subst outputs.
        constructor.
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (fallback_vote_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember (record_fallback_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        assert
          (Hslot_safe : cadence_slot_state_signatures_safe tr t slot_state).
        {
          subst slot_state slot_state0.
          apply cadence_record_fallback_vote_signatures_safe.
          {
            exact Hmsg.
          }
          {
            apply cadence_get_slot_state_signatures_safe.
            exact Hsafe.
          }
        }
        assert
          (Hlocal_safe :
            cadence_local_state_signatures_safe tr t
              (put_slot_state (fallback_vote_slot vote) slot_state st)).
        {
          apply cadence_put_slot_state_signatures_safe; assumption.
        }
        destruct
          (slot_phase_step
            validators network_delta
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share fallback_decoded_root
            cadence_validator_sign_entry
            cadence_validator_sign_fallback_entry
            cadence_validator_sign_fallback_slot
            cadence_valid_fast_metablock cadence_valid_mvba_input
            cadence_try_fallback_metablock
            me now (fallback_vote_slot vote)
            (put_slot_state (fallback_vote_slot vote) slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply cadence_slot_phase_step_outputs_signatures_safe; eauto.
      }
      {
        inversion Hhandler; subst outputs.
        constructor.
      }
    }
    {
      case_bool_decide.
      {
        remember (get_slot_state (fallback_commit_vote_slot vote) st)
          as slot_state0 eqn:Hslot_state0.
        remember (record_fallback_commit_vote vote slot_state0)
          as slot_state eqn:Hslot_state.
        destruct
          (try_fallback_commit_certificate
            validators cadence_validator_sign_fallback_entry
            cadence_validator_sign_commit_entries
            (fallback_commit_vote_slot vote)
            (fallback_commit_vote_entries vote)
            (mss_fallback_commit_votes slot_state))
          as [fallback_cert|] eqn:Hcert.
        {
          destruct
            (fallback_commit_certificate_valid
              validators cadence_validator_sign_fallback_entry
              cadence_validator_sign_commit_entries
              (fallback_commit_vote_slot vote)
              (fallback_commit_vote_entries vote) fallback_cert).
          {
            destruct
              (emit_commit_outputs recover_proposals
                (fallback_commit_vote_slot vote)
                (mkMetaBlock
                  (fallback_commit_vote_slot vote)
                  (List.map
                    (fun entry =>
                       (entry_proposer entry, EvidenceFallbackQC entry []))
                    (fallback_commit_vote_entries vote))
                  (Some []))
                (put_slot_state
                  (fallback_commit_vote_slot vote) slot_state st))
              as [commit_outputs emitted] eqn:Hemit.
            inversion Hhandler; subst outputs st' sent; clear Hhandler.
            eapply cadence_emit_commit_outputs_outputs_signatures_safe.
            exact Hemit.
          }
          {
            inversion Hhandler; subst outputs.
            constructor.
          }
        }
        {
          inversion Hhandler; subst outputs.
          constructor.
        }
      }
      {
        inversion Hhandler; subst outputs.
        constructor.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (emit_commit_outputs recover_proposals s
            (mkMetaBlock s
              (List.map
                (fun entry =>
                   (entry_proposer entry, EvidenceFallbackQC entry []))
                entries)
              (Some [])) st)
          as [commit_outputs emitted] eqn:Hemit.
        inversion Hhandler; subst outputs st' sent; clear Hhandler.
        eapply cadence_emit_commit_outputs_outputs_signatures_safe.
        exact Hemit.
      }
      {
        inversion Hhandler; subst outputs.
        constructor.
      }
    }
    {
      inversion Hhandler; subst outputs.
      constructor.
    }
  Qed.

  Lemma cadence_wrap_mcp_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (outputs : list (@McpOutput Validator Payload Root Sig)) :
    Forall
      (fun output =>
        @McpOutput_R Validator Payload Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) output output)
      outputs ->
    Forall
      (@cadence_output_signatures_safe Validator Payload Root Sig
        (cadence_concrete_signature_safe tr t))
      (List.map COutputChorus outputs).
  Proof.
    induction 1 as [|output outputs Houtput _ IH]; simpl.
    {
      constructor.
    }
    {
      constructor.
      {
        constructor.
        exact Houtput.
      }
      {
        exact IH.
      }
    }
  Qed.

  Lemma cadence_route_conductor_schedule_outputs_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (outputs : list (@AcsConductorOutput Validator)) :
    Forall
      (@cadence_output_signatures_safe Validator Payload Root Sig
        (cadence_concrete_signature_safe tr t))
      (fst (cadence_route_conductor_schedule_outputs outputs)).
  Proof.
    induction outputs as [|output outputs IH]; simpl.
    {
      constructor.
    }
    destruct output;
      destruct (cadence_route_conductor_schedule_outputs outputs)
        as [rest_outputs rest_timers] eqn:Hrest;
      simpl.
    all: constructor; [constructor |].
    all: simpl in IH; exact IH.
  Qed.

  Lemma cadence_feed_acs_decisions_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (conductor : @AcsConductorState Validator) :
    Forall
      (@cadence_output_signatures_safe Validator Payload Root Sig
        (cadence_concrete_signature_safe tr t))
      (let '(outputs, _, _) :=
         cadence_feed_acs_decisions conductor_config now
           acs_outputs conductor in
       outputs).
  Proof.
    revert conductor.
    induction acs_outputs as [|acs_output acs_outputs IH];
      intros conductor; simpl.
    {
      constructor.
    }
    destruct acs_output as [window pairs].
    destruct
      (acs_conductor_after_decision
        conductor_config window pairs now conductor)
      as [conductor_outputs conductor'] eqn:Hconductor.
    destruct
      (@cadence_route_conductor_schedule_outputs
        Validator Payload Root Sig conductor_outputs)
      as [scheduled_outputs timer_commands] eqn:Hschedules.
    destruct
      (cadence_feed_acs_decisions
        conductor_config now acs_outputs conductor')
      as [[rest_outputs conductor''] rest_timer_commands] eqn:Hrest.
    simpl.
    constructor.
    {
      constructor.
    }
    apply Forall_app.
    split.
    {
      pose proof
        (cadence_route_conductor_schedule_outputs_outputs_signatures_safe
           tr t conductor_outputs) as Hscheduled.
      rewrite Hschedules in Hscheduled.
      exact Hscheduled.
    }
    {
      specialize (IH conductor').
      rewrite Hrest in IH.
      exact IH.
    }
  Qed.

  Lemma cadence_route_conductor_outputs_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator) (outputs : list (@AcsConductorOutput Validator))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    Forall
      (@cadence_output_signatures_safe Validator Payload Root Sig
        (cadence_concrete_signature_safe tr t))
      (@cr_outputs Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert
        (cadence_route_conductor_outputs
          validators conductor_config acs_decision_delay
          me now outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction outputs as [|output outputs IH]; intros conductor acs.
    {
      cbn [cadence_route_conductor_outputs].
      constructor.
    }
    destruct output as [s not_before | window first_slot].
    {
      change
        (Forall
          (@cadence_output_signatures_safe Validator Payload Root Sig
            (cadence_concrete_signature_safe tr t))
          (COutputConductor (AcsCOutputScheduleOpen s not_before) ::
           @cr_outputs Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCertT MvbaCert
             (cadence_route_conductor_outputs
                validators conductor_config acs_decision_delay
                me now outputs conductor acs))).
      constructor.
      {
        constructor.
      }
      {
        exact (IH conductor acs).
      }
    }
    {
      destruct
        (cadence_acs_handle_input
          validators me (CAcsInputPropose window first_slot) acs)
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (@cadence_feed_acs_decisions Validator Payload Root Sig
          conductor_config now acs_outputs conductor)
        as [[decision_outputs conductor'] decision_timers]
        eqn:Hdecisions.
      remember
        (@cadence_route_conductor_outputs
          Validator Payload Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert EqDecision0
          validators conductor_config acs_decision_delay
          me now outputs conductor' acs') as routed_rest.
      assert
        (Hroute_outputs :
          @cr_outputs Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert
            (cadence_route_conductor_outputs
              validators conductor_config acs_decision_delay
              me now (AcsCOutputAcsPropose window first_slot :: outputs)
              conductor acs) =
          COutputConductor (AcsCOutputAcsPropose window first_slot) ::
          decision_outputs ++
          @cr_outputs Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCertT MvbaCert routed_rest).
      {
        subst routed_rest.
        cbn [cadence_route_conductor_outputs].
        rewrite Hacs, Hdecisions.
        reflexivity.
      }
      rewrite Hroute_outputs.
      constructor.
      {
        constructor.
      }
      apply Forall_app.
      split.
      {
        pose proof
          (cadence_feed_acs_decisions_outputs_signatures_safe
            tr t now acs_outputs conductor) as Hdecision_outputs.
        rewrite Hdecisions in Hdecision_outputs.
        exact Hdecision_outputs.
      }
      {
        subst routed_rest.
        exact (IH conductor' acs').
      }
    }
  Qed.

  Lemma cadence_feed_chorus_completions_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator)
      (mcp_outputs : list (@McpOutput Validator Payload Root Sig))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    Forall
      (@cadence_output_signatures_safe Validator Payload Root Sig
        (cadence_concrete_signature_safe tr t))
      (@cr_outputs Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert
        (cadence_feed_chorus_completions
          validators conductor_config acs_decision_delay
          me now mcp_outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|output outputs IH];
      intros conductor acs; simpl.
    {
      constructor.
    }
    destruct output; try exact (IH conductor acs).
    destruct
      (acs_conductor_after_completion conductor_config
        completed_vector_slot now conductor)
      as [conductor_outputs conductor'] eqn:Hconductor.
    remember
      (@cadence_route_conductor_outputs
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert EqDecision0
        validators conductor_config acs_decision_delay
        me now conductor_outputs conductor' acs) as routed_conductor.
    remember
      (@cadence_feed_chorus_completions
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert EqDecision0
        validators conductor_config acs_decision_delay
        me now outputs (cr_conductor routed_conductor)
        (cr_acs routed_conductor)) as routed_rest.
    simpl.
    apply Forall_app.
    split.
    {
      subst routed_conductor.
      apply cadence_route_conductor_outputs_outputs_signatures_safe.
    }
    {
      subst routed_rest.
      exact (IH (cr_conductor routed_conductor) (cr_acs routed_conductor)).
    }
  Qed.

  Lemma cadence_finish_chorus_step_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator)
      (mcp_outputs : list (@McpOutput Validator Payload Root Sig))
      (chorus : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : @CadenceLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timer_commands) ->
    Forall
      (fun output =>
        @McpOutput_R Validator Payload Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) output output)
      mcp_outputs ->
    Forall
      (@cadence_output_signatures_safe Validator Payload Root Sig
        (cadence_concrete_signature_safe tr t)) outputs.
  Proof.
    intros Hfinish Hmcp.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (cadence_feed_chorus_completions
        validators conductor_config acs_decision_delay
        me now mcp_outputs conductor acs) as routed.
    inversion Hfinish; subst outputs.
    apply Forall_app.
    split.
    {
      apply cadence_wrap_mcp_outputs_signatures_safe.
      exact Hmcp.
    }
    {
      subst routed.
      apply cadence_feed_chorus_completions_outputs_signatures_safe.
    }
  Qed.

  Lemma cadence_finish_acs_step_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : @CadenceLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    cadence_finish_acs_step conductor_config now acs_outputs
      chorus conductor acs = (outputs, st', timer_commands) ->
    Forall
      (@cadence_output_signatures_safe Validator Payload Root Sig
        (cadence_concrete_signature_safe tr t)) outputs.
  Proof.
    intro Hfinish.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (cadence_feed_acs_decisions conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] timers] eqn:Hdecisions.
    inversion Hfinish; subst outputs.
    pose proof
      (cadence_feed_acs_decisions_outputs_signatures_safe
        tr t now acs_outputs conductor) as Hsafe.
    rewrite Hdecisions in Hsafe.
    exact Hsafe.
  Qed.

  Lemma cadence_open_chorus_slot_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (s : SlotT)
      (chorus chorus' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert))
      (timer_commands : list (timer_command (@McpTimer Validator))) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timer_commands) ->
    Forall
      (fun output =>
        @McpOutput_R Validator Payload Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) output output)
      outputs.
  Proof.
    intro Hopen.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst outputs;
      repeat constructor.
  Qed.

  Lemma cadence_mcp_outputs_without_logs_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (outputs : list (@McpOutput Validator Payload Root Sig)) :
    Forall
      (fun output =>
        @McpOutput_R Validator Payload Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) output output)
      outputs ->
    Forall
      (fun output =>
        @McpOutput_R Validator Payload Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) output output)
      (mcp_outputs_without_logs outputs).
  Proof.
    induction outputs as [|output outputs IH]; intro Hsafe.
    {
      constructor.
    }
    inversion Hsafe as [|head tail Hhead Htail]; subst head tail.
    destruct output; simpl.
    all: try exact (IH Htail).
    all: constructor; [exact Hhead | exact (IH Htail)].
  Qed.

  Lemma cadence_coalesce_prefix_open_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (outputs rest_outputs : list (@McpOutput Validator Payload Root Sig)) :
    Forall
      (fun output =>
        @McpOutput_R Validator Payload Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) output output)
      outputs ->
    Forall
      (fun output =>
        @McpOutput_R Validator Payload Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) output output)
      rest_outputs ->
    Forall
      (fun output =>
        @McpOutput_R Validator Payload Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) output output)
      (coalesce_prefix_open_outputs outputs rest_outputs).
  Proof.
    intros Houtputs Hrest.
    unfold coalesce_prefix_open_outputs.
    destruct (mcp_outputs_have_log rest_outputs).
    {
      apply Forall_app.
      split.
      {
        apply cadence_mcp_outputs_without_logs_signatures_safe.
        exact Houtputs.
      }
      {
        exact Hrest.
      }
    }
    {
      apply Forall_app.
      split; assumption.
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (target : nat) (scheduled : list nat)
      (chorus chorus' : @McpLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator *
        @McpMessage Validator Root Chunk MerkleProof Share Sig
          FastCommitCertT MvbaCert))
      (timer_commands : list (timer_command (@McpTimer Validator))) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target scheduled chorus =
      (outputs, chorus', sent, timer_commands) ->
    Forall
      (fun output =>
        @McpOutput_R Validator Payload Root Sig Sig
          (cadence_safe_signature_relation
             (cadence_concrete_signature_safe tr t)) output output)
      outputs.
  Proof.
    revert chorus chorus' outputs sent timer_commands.
    induction scheduled as [|slot_number rest IH];
      intros chorus chorus' outputs sent timer_commands Hopen; simpl in Hopen.
    {
      inversion Hopen; subst outputs.
      constructor.
    }
    destruct (bool_decide (slot_number <= target)).
    {
      destruct
        (cadence_open_chorus_slot
          network_delta phase_gap clock_epsilon
          me (acs_slot_at conductor_config slot_number) chorus)
        as [[[head_outputs head_chorus] head_sent] head_timers]
        eqn:Hhead.
      destruct
        (cadence_open_scheduled_prefix
          network_delta phase_gap clock_epsilon conductor_config
          me target rest head_chorus)
        as [[[rest_outputs rest_chorus] rest_sent] rest_timers]
        eqn:Hrest.
      inversion Hopen; subst outputs chorus' sent timer_commands.
      apply cadence_coalesce_prefix_open_outputs_signatures_safe.
      {
        eapply cadence_open_chorus_slot_outputs_signatures_safe.
        exact Hhead.
      }
      {
        eapply IH.
        exact Hrest.
      }
    }
    {
      destruct
        (cadence_open_scheduled_prefix
          network_delta phase_gap clock_epsilon conductor_config
          me target rest chorus)
        as [[[rest_outputs rest_chorus] rest_sent] rest_timers]
        eqn:Hrest.
      inversion Hopen; subst outputs chorus' sent timer_commands.
      apply cadence_coalesce_prefix_open_outputs_signatures_safe.
      {
        constructor.
      }
      {
        eapply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma cadence_honest_net_handler_full_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me src : Validator) (msg : CadenceMessageT)
      (st st' : @CadenceLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    cadence_honest_net_handler_full
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me src msg st =
      (outputs, st', sent, timer_commands) ->
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t) msg ->
    cadence_local_state_signatures_safe tr t (cls_chorus st) ->
    (forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg) ->
    Forall
      (@cadence_output_signatures_safe Validator Payload Root Sig
        (cadence_concrete_signature_safe tr t)) outputs.
  Proof.
    intros Hhandler Hmsg Hstate Hsent.
    unfold cadence_honest_net_handler_full in Hhandler.
    destruct msg as [chorus_msg | acs_msg].
    {
      destruct
        (match chorus_msg with
         | MMsgFastCommitQC s _ _ | MMsgFallbackCommitQC s _ _ =>
             active_participating s (cls_chorus st)
         | _ => true
         end) eqn:Hactive.
      {
        destruct
          (honest_net_handler
            validators network_delta
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share recover_proposals fallback_decoded_root
            cadence_validator_sign_entry
            cadence_validator_sign_fallback_entry
            cadence_validator_sign_fallback_slot
            cadence_validator_sign_commit_entries
            valid_chunk_message valid_vote_message cadence_valid_fast_metablock
            cadence_valid_commit_vote cadence_valid_fast_commit_certificate
            valid_fallback_vote cadence_valid_mvba_input
            cadence_try_fast_metablock cadence_try_fast_commit_certificate
            cadence_try_fallback_metablock
            now me src chorus_msg (cls_chorus st))
          as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
        destruct
          (cadence_finish_chorus_step
            validators conductor_config acs_decision_delay
            me now mcp_outputs chorus'
            (cls_conductor st) (cls_acs st))
          as [[[routed_outputs routed_state] routed_sent] routed_timers]
          eqn:Hfinish.
        inversion Hhandler; subst outputs st' sent timer_commands.
        eapply cadence_finish_chorus_step_outputs_signatures_safe.
        {
          exact Hfinish.
        }
        eapply cadence_honest_net_handler_outputs_signatures_safe.
        {
          exact Hmcp.
        }
        {
          exact Hmsg.
        }
        {
          exact Hstate.
        }
        {
          intros dst sent_msg Hin.
          eapply Hsent.
          apply in_or_app.
          left.
          apply cadence_wrap_mcp_sent_in.
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst outputs.
        constructor.
      }
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
          (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] finished_timers] eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timer_commands.
      eapply cadence_finish_acs_step_outputs_signatures_safe.
      exact Hfinish.
    }
  Qed.

  Lemma cadence_honest_input_handler_full_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (inp : CadenceInputT)
      (st st' : @CadenceLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    cadence_honest_input_handler_full
      validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent, timer_commands) ->
    Forall
      (@cadence_output_signatures_safe Validator Payload Root Sig
        (cadence_concrete_signature_safe tr t)) outputs.
  Proof.
    intro Hhandler.
    unfold cadence_honest_input_handler_full in Hhandler.
    destruct inp as [proposal | now s mb cert].
    {
      destruct
        (honest_input_handler validators
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_commit_entries
          cadence_valid_mvba_input valid_mvba_certificate
          me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      inversion Hhandler; subst outputs st' sent timer_commands.
      apply cadence_wrap_mcp_outputs_signatures_safe.
      eapply cadence_honest_input_handler_outputs_signatures_safe.
      exact Hmcp.
    }
    {
      destruct
        (honest_input_handler validators
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_commit_entries
          cadence_valid_mvba_input valid_mvba_certificate
          me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus'
          (cls_conductor st) (cls_acs st))
        as [[[routed_outputs routed_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timer_commands.
      eapply cadence_finish_chorus_step_outputs_signatures_safe.
      {
        exact Hfinish.
      }
      eapply cadence_honest_input_handler_outputs_signatures_safe.
      exact Hmcp.
    }
  Qed.

  Lemma cadence_honest_startup_handler_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator)
      (st st' : @CadenceLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timer_commands) ->
    Forall
      (@cadence_output_signatures_safe Validator Payload Root Sig
        (cadence_concrete_signature_safe tr t)) outputs.
  Proof.
    intro Hhandler.
    unfold cadence_honest_startup_handler in Hhandler.
    destruct (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'] eqn:Hstartup.
    remember
      (@cadence_route_conductor_outputs
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert EqDecision0
        validators conductor_config acs_decision_delay
        me 0 conductor_outputs conductor' (cls_acs st)) as routed.
    inversion Hhandler; subst outputs st' sent timer_commands.
    subst routed.
    apply cadence_route_conductor_outputs_outputs_signatures_safe.
  Qed.

  Lemma cadence_honest_timer_handler_outputs_signatures_safe
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator) (tm : @CadenceTimer Validator)
      (st st' : @CadenceLocalState Validator Payload Root Chunk MerkleProof
        Share Sig)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timer_commands) ->
    cadence_local_state_signatures_safe tr t (cls_chorus st) ->
    (forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg) ->
    Forall
      (@cadence_output_signatures_safe Validator Payload Root Sig
        (cadence_concrete_signature_safe tr t)) outputs.
  Proof.
    intros Hhandler Hstate Hsent.
    unfold cadence_honest_timer_handler in Hhandler.
    destruct tm as [chorus_timer | s | window].
    {
      destruct
        (honest_timer_handler
          validators network_delta phase_gap
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_proposal_root cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock
          now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timers] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus'
          (cls_conductor st) (cls_acs st))
        as [[[routed_outputs routed_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timer_commands.
      eapply cadence_finish_chorus_step_outputs_signatures_safe.
      {
        exact Hfinish.
      }
      eapply cadence_mcp_honest_timer_handler_outputs_signatures_safe.
      {
        exact Hmcp.
      }
      {
        exact Hstate.
      }
      {
        intros dst sent_msg Hin.
        eapply Hsent.
        apply in_or_app.
        left.
        apply cadence_wrap_mcp_sent_in.
        exact Hin.
      }
    }
    {
      destruct
        (cadence_open_scheduled_prefix
          network_delta phase_gap clock_epsilon conductor_config
          me (slot_number s) (acs_scheduled_slots (cls_conductor st))
          (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timers] eqn:Hopen.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus'
          (cls_conductor st) (cls_acs st))
        as [[[routed_outputs routed_state] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timer_commands.
      eapply cadence_finish_chorus_step_outputs_signatures_safe.
      {
        exact Hfinish.
      }
      eapply cadence_open_scheduled_prefix_outputs_signatures_safe.
      exact Hopen.
    }
    {
      destruct
        (cadence_acs_handle_decide_timer validators window (cls_acs st))
        as [acs_outputs acs'] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
          (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] finished_timers] eqn:Hfinish.
      inversion Hhandler; subst outputs st' sent timer_commands.
      eapply cadence_finish_acs_step_outputs_signatures_safe.
      exact Hfinish.
    }
  Qed.

  Lemma cadence_concrete_net_handler_outputs_signatures_safe
      (parametricity : CadenceByzantineHandlerRelParametricity
        byzantine_handlers)
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me src : Validator) (msg : CadenceMessageT)
      (st st' : @CadenceNodeState Validator Payload Root Chunk MerkleProof
        Share Sig CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    @net_handlers CadenceConcreteTimedParamsT
      now me src msg st = (outputs, st', sent) ->
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t) msg ->
    cadence_node_state_signatures_safe tr t st ->
    (forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg) ->
    Forall
      (@cadence_output_signatures_safe Validator Payload Root Sig
        (cadence_concrete_signature_safe tr t)) outputs.
  Proof.
    intros Hhandler Hmsg Hstate Hsent.
    cbn in Hhandler.
    destruct st as [honest_state | byzantine_state];
      cbn [cadence_net_handler] in Hhandler.
    {
      unfold cadence_honest_net_handler in Hhandler.
      destruct
        (cadence_honest_net_handler_full
          validators network_delta
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fallback_decoded_root
          cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_validator_sign_commit_entries
          valid_chunk_message valid_vote_message cadence_valid_fast_metablock
          cadence_valid_commit_vote cadence_valid_fast_commit_certificate
          valid_fallback_vote cadence_valid_mvba_input
          cadence_try_fast_metablock cadence_try_fast_commit_certificate
          cadence_try_fallback_metablock conductor_config acs_decision_delay
          now me src msg honest_state)
        as [[[honest_outputs honest_state'] honest_sent] honest_timers]
        eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent.
      eapply cadence_honest_net_handler_full_outputs_signatures_safe.
      {
        exact Hhonest.
      }
      {
        exact Hmsg.
      }
      {
        exact Hstate.
      }
      {
        exact Hsent.
      }
    }
    {
      destruct
        (cadence_concrete_byzantine_net_handler
          now me src msg byzantine_state)
        as [[byzantine_outputs byzantine_state'] byzantine_sent]
        eqn:Hbyzantine.
      inversion Hhandler; subst outputs st' sent.
      cbn [cadence_node_state_signatures_safe] in Hstate.
      pose proof
        (cadence_parametric_net_handler_preserves_safe
          parametricity
          (KeySafe:=fun key =>
            In key cadence_concrete_byzantine_initial_keys)
          (SignatureSafe:=cadence_concrete_signature_safe tr t)
          sign now me src (msg:=msg) (st:=byzantine_state))
        as Hrelated.
      specialize
        (Hrelated
          (cadence_byzantine_key_signature_safe tr t) Hmsg Hstate).
      cbn in Hrelated.
      unfold cadence_concrete_byzantine_net_handler in Hbyzantine.
      rewrite Hbyzantine in Hrelated.
      destruct
        (cadence_handler_result_related_outputs_and_sent_safe
          (KeySafe:=fun key =>
            In key cadence_concrete_byzantine_initial_keys)
          (SignatureSafe:=cadence_concrete_signature_safe tr t)
          (outputs:=byzantine_outputs)
          (state:=byzantine_state') (sent:=byzantine_sent) Hrelated)
        as [Houtputs _].
      exact Houtputs.
    }
  Qed.

  Lemma cadence_concrete_input_handler_outputs_signatures_safe
      (parametricity : CadenceByzantineHandlerRelParametricity
        byzantine_handlers)
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator) (inp : CadenceInputT)
      (st st' : @CadenceNodeState Validator Payload Root Chunk MerkleProof
        Share Sig CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    @input_handlers CadenceConcreteTimedParamsT
      me inp st = (outputs, st', sent) ->
    cadence_input_signatures_safe
      (cadence_concrete_signature_safe tr t) inp ->
    cadence_node_state_signatures_safe tr t st ->
    Forall
      (@cadence_output_signatures_safe Validator Payload Root Sig
        (cadence_concrete_signature_safe tr t)) outputs.
  Proof.
    intros Hhandler Hinp Hstate.
    cbn in Hhandler.
    destruct st as [honest_state | byzantine_state];
      cbn [cadence_input_handler] in Hhandler.
    {
      unfold cadence_honest_input_handler in Hhandler.
      destruct inp as [proposal | now s mb cert].
      {
        destruct
          (honest_input_handler
            (FastCommitCert:=FastCommitCertT)
            validators cadence_validator_sign_fallback_entry
            cadence_validator_sign_commit_entries cadence_valid_mvba_input
            valid_mvba_certificate me (MInputProposal proposal)
            (cls_chorus honest_state))
          as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
        inversion Hhandler; subst outputs st' sent.
        apply cadence_wrap_mcp_outputs_signatures_safe.
        eapply cadence_honest_input_handler_outputs_signatures_safe.
        exact Hmcp.
      }
      {
        destruct
          (honest_input_handler
            (FastCommitCert:=FastCommitCertT)
            validators cadence_validator_sign_fallback_entry
            cadence_validator_sign_commit_entries cadence_valid_mvba_input
            valid_mvba_certificate me (MInputMvbaDecision s mb cert)
            (cls_chorus honest_state))
          as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
        destruct
          (cadence_finish_chorus_step
            validators conductor_config acs_decision_delay
            me now mcp_outputs chorus'
            (cls_conductor honest_state) (cls_acs honest_state))
          as [[[routed_outputs routed_state] routed_sent] routed_timers]
          eqn:Hfinish.
        inversion Hhandler; subst outputs st' sent.
        eapply cadence_finish_chorus_step_outputs_signatures_safe.
        {
          exact Hfinish.
        }
        eapply cadence_honest_input_handler_outputs_signatures_safe.
        exact Hmcp.
      }
    }
    {
      destruct
        (cadence_concrete_byzantine_input_handler
          me inp byzantine_state)
        as [[byzantine_outputs byzantine_state'] byzantine_sent]
        eqn:Hbyzantine.
      inversion Hhandler; subst outputs st' sent.
      cbn [cadence_node_state_signatures_safe] in Hstate.
      pose proof
        (cadence_parametric_input_handler_preserves_safe
          parametricity
          (KeySafe:=fun key =>
            In key cadence_concrete_byzantine_initial_keys)
          (SignatureSafe:=cadence_concrete_signature_safe tr t)
          sign me (inp:=inp) (st:=byzantine_state))
        as Hrelated.
      specialize
        (Hrelated
          (cadence_byzantine_key_signature_safe tr t) Hinp Hstate).
      cbn in Hrelated.
      unfold cadence_concrete_byzantine_input_handler in Hbyzantine.
      rewrite Hbyzantine in Hrelated.
      destruct
        (cadence_handler_result_related_outputs_and_sent_safe
          (KeySafe:=fun key =>
            In key cadence_concrete_byzantine_initial_keys)
          (SignatureSafe:=cadence_concrete_signature_safe tr t)
          (outputs:=byzantine_outputs)
          (state:=byzantine_state') (sent:=byzantine_sent) Hrelated)
        as [Houtputs _].
      exact Houtputs.
    }
  Qed.

  Lemma cadence_concrete_startup_handler_outputs_signatures_safe
      (parametricity : CadenceByzantineHandlerRelParametricity
        byzantine_handlers)
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (me : Validator)
      (st st' : @CadenceNodeState Validator Payload Root Chunk MerkleProof
        Share Sig CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    @startup_handler CadenceConcreteTimedParamsT
      me st = (outputs, st', sent, timer_commands) ->
    cadence_node_state_signatures_safe tr t st ->
    Forall
      (@cadence_output_signatures_safe Validator Payload Root Sig
        (cadence_concrete_signature_safe tr t)) outputs.
  Proof.
    intros Hhandler Hstate.
    cbn in Hhandler.
    destruct st as [honest_state | byzantine_state];
      cbn [cadence_startup_handler] in Hhandler.
    {
      destruct
        (cadence_honest_startup_handler
          validators conductor_config acs_decision_delay me honest_state)
        as [[[honest_outputs honest_state'] honest_sent] honest_timers]
        eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent timer_commands.
      eapply cadence_honest_startup_handler_outputs_signatures_safe.
      exact Hhonest.
    }
    {
      destruct
        (cadence_concrete_byzantine_startup_handler me byzantine_state)
        as [[[byzantine_outputs byzantine_state'] byzantine_sent]
          byzantine_timers] eqn:Hbyzantine.
      inversion Hhandler; subst outputs st' sent timer_commands.
      cbn [cadence_node_state_signatures_safe] in Hstate.
      pose proof
        (cadence_parametric_startup_handler_preserves_safe
          parametricity
          (KeySafe:=fun key =>
            In key cadence_concrete_byzantine_initial_keys)
          (SignatureSafe:=cadence_concrete_signature_safe tr t)
          sign me (st:=byzantine_state))
        as Hrelated.
      specialize
        (Hrelated
          (cadence_byzantine_key_signature_safe tr t) Hstate).
      cbn in Hrelated.
      unfold cadence_concrete_byzantine_startup_handler in Hbyzantine.
      rewrite Hbyzantine in Hrelated.
      destruct
        (cadence_timer_handler_result_related_outputs_and_sent_safe
          (KeySafe:=fun key =>
            In key cadence_concrete_byzantine_initial_keys)
          (SignatureSafe:=cadence_concrete_signature_safe tr t)
          (outputs:=byzantine_outputs)
          (state:=byzantine_state') (sent:=byzantine_sent)
          (timers:=byzantine_timers) Hrelated)
        as [Houtputs _].
      exact Houtputs.
    }
  Qed.

  Lemma cadence_concrete_timer_handler_outputs_signatures_safe
      (parametricity : CadenceByzantineHandlerRelParametricity
        byzantine_handlers)
      (tr : list CadenceConcreteEventT) (t now : GlobalTime)
      (me : Validator) (tm : @CadenceTimer Validator)
      (st st' : @CadenceNodeState Validator Payload Root Chunk MerkleProof
        Share Sig CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    @handle_timer CadenceConcreteTimedParamsT
      now me tm st = (outputs, st', sent, timer_commands) ->
    cadence_node_state_signatures_safe tr t st ->
    (forall dst sent_msg,
      In (dst, sent_msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) sent_msg) ->
    Forall
      (@cadence_output_signatures_safe Validator Payload Root Sig
        (cadence_concrete_signature_safe tr t)) outputs.
  Proof.
    intros Hhandler Hstate Hsent.
    cbn in Hhandler.
    destruct st as [honest_state | byzantine_state];
      cbn [cadence_timer_handler] in Hhandler.
    {
      destruct
        (cadence_honest_timer_handler
          validators network_delta phase_gap clock_epsilon
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_proposal_root cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot cadence_valid_fast_metablock
          cadence_valid_mvba_input cadence_try_fallback_metablock
          conductor_config acs_decision_delay
          now me tm honest_state)
        as [[[honest_outputs honest_state'] honest_sent] honest_timers]
        eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent timer_commands.
      eapply cadence_honest_timer_handler_outputs_signatures_safe.
      {
        exact Hhonest.
      }
      {
        exact Hstate.
      }
      {
        exact Hsent.
      }
    }
    {
      destruct
        (cadence_concrete_byzantine_timer_handler
          now me tm byzantine_state)
        as [[[byzantine_outputs byzantine_state'] byzantine_sent]
          byzantine_timers] eqn:Hbyzantine.
      inversion Hhandler; subst outputs st' sent timer_commands.
      cbn [cadence_node_state_signatures_safe] in Hstate.
      pose proof
        (cadence_parametric_timer_handler_preserves_safe
          parametricity
          (KeySafe:=fun key =>
            In key cadence_concrete_byzantine_initial_keys)
          (SignatureSafe:=cadence_concrete_signature_safe tr t)
          sign now me tm (st:=byzantine_state))
        as Hrelated.
      specialize
        (Hrelated
          (cadence_byzantine_key_signature_safe tr t) Hstate).
      cbn in Hrelated.
      unfold cadence_concrete_byzantine_timer_handler in Hbyzantine.
      rewrite Hbyzantine in Hrelated.
      destruct
        (cadence_timer_handler_result_related_outputs_and_sent_safe
          (KeySafe:=fun key =>
            In key cadence_concrete_byzantine_initial_keys)
          (SignatureSafe:=cadence_concrete_signature_safe tr t)
          (outputs:=byzantine_outputs)
          (state:=byzantine_state') (sent:=byzantine_sent)
          (timers:=byzantine_timers) Hrelated)
        as [Houtputs _].
      exact Houtputs.
    }
  Qed.

  Definition cadence_node_state_shape_consistent
      (v : Validator)
      (st : @CadenceNodeState Validator Payload Root Chunk MerkleProof
        Share Sig CadenceByzantineDataT) : Prop :=
    match st with
    | CadenceHonestNodeState _ => node_is_honest v = true
    | CadenceByzantineNodeState _ => node_is_honest v = false
    end.

  Definition cadence_network_state_shape_consistent
      (net : CadenceConcreteNetworkT) : Prop :=
    forall v,
      cadence_node_state_shape_consistent v (tn_state net v).

  Lemma cadence_concrete_net_handler_preserves_state_shape
      (now : GlobalTime) (me src : Validator) (msg : CadenceMessageT)
      (st st' : @CadenceNodeState Validator Payload Root Chunk MerkleProof
        Share Sig CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    @net_handlers CadenceConcreteTimedParamsT
      now me src msg st = (outputs, st', sent) ->
    cadence_node_state_shape_consistent me st ->
    cadence_node_state_shape_consistent me st'.
  Proof.
    intros Hhandler Hshape.
    cbn in Hhandler.
    destruct st as [honest_state | byzantine_state];
      cbn [cadence_net_handler] in Hhandler.
    {
      destruct
        (cadence_honest_net_handler
          validators network_delta
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fallback_decoded_root
          cadence_validator_sign_entry cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_validator_sign_commit_entries
          valid_chunk_message valid_vote_message cadence_valid_fast_metablock
          cadence_valid_commit_vote cadence_valid_fast_commit_certificate
          valid_fallback_vote cadence_valid_mvba_input
          cadence_try_fast_metablock cadence_try_fast_commit_certificate
          cadence_try_fallback_metablock conductor_config acs_decision_delay
          now me src msg honest_state)
        as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent.
      exact Hshape.
    }
    {
      destruct
        (cadence_concrete_byzantine_net_handler
          now me src msg byzantine_state)
        as [[byzantine_outputs byzantine_state'] byzantine_sent]
        eqn:Hbyzantine.
      inversion Hhandler; subst outputs st' sent.
      exact Hshape.
    }
  Qed.

  Lemma cadence_concrete_input_handler_preserves_state_shape
      (me : Validator) (inp : CadenceInputT)
      (st st' : @CadenceNodeState Validator Payload Root Chunk MerkleProof
        Share Sig CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    @input_handlers CadenceConcreteTimedParamsT
      me inp st = (outputs, st', sent) ->
    cadence_node_state_shape_consistent me st ->
    cadence_node_state_shape_consistent me st'.
  Proof.
    intros Hhandler Hshape.
    cbn in Hhandler.
    destruct st as [honest_state | byzantine_state];
      cbn [cadence_input_handler] in Hhandler.
    {
      destruct inp as [proposal | now s mb cert].
      {
        destruct
          (cadence_honest_input_handler
            (FastCommitCert:=FastCommitCertT)
            validators cadence_validator_sign_fallback_entry
            cadence_validator_sign_commit_entries cadence_valid_mvba_input
            valid_mvba_certificate conductor_config acs_decision_delay
            me (CInputProposal proposal) honest_state)
          as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
        inversion Hhandler; subst outputs st' sent.
        exact Hshape.
      }
      {
        destruct
          (cadence_honest_input_handler
            (FastCommitCert:=FastCommitCertT)
            validators cadence_validator_sign_fallback_entry
            cadence_validator_sign_commit_entries cadence_valid_mvba_input
            valid_mvba_certificate conductor_config acs_decision_delay
            me (CInputMvbaDecision now s mb cert) honest_state)
          as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
        inversion Hhandler; subst outputs st' sent.
        exact Hshape.
      }
    }
    {
      destruct
        (cadence_concrete_byzantine_input_handler
          me inp byzantine_state)
        as [[byzantine_outputs byzantine_state'] byzantine_sent]
        eqn:Hbyzantine.
      inversion Hhandler; subst outputs st' sent.
      exact Hshape.
    }
  Qed.

  Lemma cadence_concrete_startup_handler_preserves_state_shape
      (me : Validator)
      (st st' : @CadenceNodeState Validator Payload Root Chunk MerkleProof
        Share Sig CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    @startup_handler CadenceConcreteTimedParamsT
      me st = (outputs, st', sent, timer_commands) ->
    cadence_node_state_shape_consistent me st ->
    cadence_node_state_shape_consistent me st'.
  Proof.
    intros Hhandler Hshape.
    cbn in Hhandler.
    destruct st as [honest_state | byzantine_state];
      cbn [cadence_startup_handler] in Hhandler.
    {
      destruct
        (cadence_honest_startup_handler
          validators conductor_config acs_decision_delay me honest_state)
        as [[[honest_outputs honest_state'] honest_sent] honest_timers]
        eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent timer_commands.
      exact Hshape.
    }
    {
      destruct
        (cadence_concrete_byzantine_startup_handler me byzantine_state)
        as [[[byzantine_outputs byzantine_state'] byzantine_sent]
          byzantine_timers] eqn:Hbyzantine.
      inversion Hhandler; subst outputs st' sent timer_commands.
      exact Hshape.
    }
  Qed.

  Lemma cadence_concrete_timer_handler_preserves_state_shape
      (now : GlobalTime) (me : Validator) (tm : @CadenceTimer Validator)
      (st st' : @CadenceNodeState Validator Payload Root Chunk MerkleProof
        Share Sig CadenceByzantineDataT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command (@CadenceTimer Validator))) :
    @handle_timer CadenceConcreteTimedParamsT
      now me tm st = (outputs, st', sent, timer_commands) ->
    cadence_node_state_shape_consistent me st ->
    cadence_node_state_shape_consistent me st'.
  Proof.
    intros Hhandler Hshape.
    cbn in Hhandler.
    destruct st as [honest_state | byzantine_state];
      cbn [cadence_timer_handler] in Hhandler.
    {
      destruct
        (cadence_honest_timer_handler
          validators network_delta phase_gap clock_epsilon
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_proposal_root cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot cadence_valid_fast_metablock
          cadence_valid_mvba_input cadence_try_fallback_metablock
          conductor_config acs_decision_delay
          now me tm honest_state)
        as [[[honest_outputs honest_state'] honest_sent] honest_timers]
        eqn:Hhonest.
      inversion Hhandler; subst outputs st' sent timer_commands.
      exact Hshape.
    }
    {
      destruct
        (cadence_concrete_byzantine_timer_handler
          now me tm byzantine_state)
        as [[[byzantine_outputs byzantine_state'] byzantine_sent]
          byzantine_timers] eqn:Hbyzantine.
      inversion Hhandler; subst outputs st' sent timer_commands.
      exact Hshape.
    }
  Qed.

  Lemma cadence_initial_network_state_shape_consistent :
    cadence_network_state_shape_consistent
      (@timed_init_network CadenceConcreteTimedParamsT).
  Proof.
    intros v.
    unfold cadence_node_state_shape_consistent.
    simpl.
    unfold cadence_initial_node_state.
    destruct (node_is_honest v) eqn:Hhonest.
    {
      reflexivity.
    }
    {
      reflexivity.
    }
  Qed.

  Lemma cadence_timed_step_preserves_network_state_shape_consistent
      (net net' : CadenceConcreteNetworkT) (ev : CadenceConcreteEventT) :
    @timed_step CadenceConcreteTimedParamsT net net' ev ->
    cadence_network_state_shape_consistent net ->
    cadence_network_state_shape_consistent net'.
  Proof.
    intros Hstep Hshape v.
    destruct Hstep as
      [ net0 event_time pre post packet outputs new_state sent new_packets
        next_id' Htime Hqueue Hstarted Hhandler Htag
      | net0 event_time node inp outputs new_state sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_empty Htag
      | net0 event_time node inp outputs new_state sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htimers Htag
      | net0 event_time node outputs new_state sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs new_state sent
        timer_commands new_packets next_id' Htime Htimers Hstarted
        Hdeadline Hhandler Htag
      | net0 event_time pre post packet Htime Hqueue
      | net0 event_time Htime ];
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst packet)) as [-> | Hneq].
      {
        rewrite update_node_state_eq.
        eapply cadence_concrete_net_handler_preserves_state_shape.
        {
          exact Hhandler.
        }
        {
          apply Hshape.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hshape.
      }
    }
    all: try
      (destruct (decide (v = node)) as [-> | Hneq];
       [ rewrite update_node_state_eq
       | rewrite update_node_state_neq by exact Hneq; apply Hshape ]).
    {
      eapply cadence_concrete_input_handler_preserves_state_shape;
        [exact Hhandler | apply Hshape].
    }
    {
      eapply cadence_concrete_input_handler_preserves_state_shape;
        [exact Hhandler | apply Hshape].
    }
    {
      eapply cadence_concrete_startup_handler_preserves_state_shape;
        [exact Hhandler | apply Hshape].
    }
    {
      destruct (decide (v = st_owner scheduled)) as [-> | Hneq].
      {
        rewrite update_node_state_eq.
        eapply cadence_concrete_timer_handler_preserves_state_shape;
          [exact Hhandler | apply Hshape].
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        apply Hshape.
      }
    }
    all: apply Hshape.
  Qed.

  Lemma cadence_timed_step_star_preserves_network_state_shape_consistent
      (net net' : CadenceConcreteNetworkT) (tr : list CadenceConcreteEventT) :
    @timed_step_star CadenceConcreteTimedParamsT net net' tr ->
    cadence_network_state_shape_consistent net ->
    cadence_network_state_shape_consistent net'.
  Proof.
    intros Hsteps.
    induction Hsteps as [net0 | net1 net2 net3 ev tr0 Hstep _ IH].
    {
      exact id.
    }
    {
      intro Hshape.
      apply IH.
      eapply cadence_timed_step_preserves_network_state_shape_consistent;
        eauto.
    }
  Qed.

  Lemma cadence_initialized_network_state_shape_consistent
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    cadence_network_state_shape_consistent net.
  Proof.
    intro Hexec.
    unfold initialized_timed_execution in Hexec.
    eapply cadence_timed_step_star_preserves_network_state_shape_consistent.
    {
      exact Hexec.
    }
    {
      apply cadence_initial_network_state_shape_consistent.
    }
  Qed.

  Lemma cadence_tagged_packets_signatures_safe
      (tr : list CadenceConcreteEventT) (t event_time : GlobalTime)
      (sender : Validator)
      (sent : list (Validator * CadenceMessageT))
      (packets : list CadenceConcretePacketT)
      (next next' : nat) :
    @tag_packets_from CadenceConcreteTimedParamsT
      event_time next sender sent = (packets, next') ->
    (forall dst msg,
      In (dst, msg) sent ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) msg) ->
    forall packet,
      In packet packets ->
      cadence_message_signatures_safe
        (cadence_concrete_signature_safe tr t) (tp_body packet).
  Proof.
    intros Htag Hsent packet Hin.
    destruct
      (@tag_packets_from_in CadenceConcreteTimedParamsT
        event_time next sender sent packets next' packet Htag Hin)
      as [dst [body [Hbody_sent [_ [_ [Hbody _]]]]]].
    rewrite Hbody.
    eapply Hsent.
    exact Hbody_sent.
  Qed.

  Lemma cadence_tagged_direct_signatures_safe
      (tr : list CadenceConcreteEventT) (t event_time : GlobalTime)
      (ev : CadenceConcreteEventT) (sender : Validator)
      (sent : list (Validator * CadenceMessageT))
      (packets : list CadenceConcretePacketT)
      (next next' : nat) :
    @tag_packets_from CadenceConcreteTimedParamsT
      event_time next sender sent = (packets, next') ->
    @event_sent_packets CadenceConcreteTimedParamsT ev = packets ->
    In ev tr ->
    te_time ev <= t ->
    node_is_honest sender = true ->
    forall dst msg payload signature,
      In (dst, msg) sent ->
      signature = sign (validator_private_key sender) payload ->
      cadence_direct_signed_payload sender payload signature msg ->
      cadence_concrete_signature_safe tr t signature.
  Proof.
    intros Htag Hevent_packets Hev Htime Hhonest
      dst msg payload signature Hsent Hsignature Hdirect.
    destruct
      (@tag_packets_from_out CadenceConcreteTimedParamsT
        event_time next sender sent packets next' dst msg Htag Hsent)
      as [packet [Hpacket [_ [_ [Hbody _]]]]].
    pose proof
      (@tag_packets_from_sender CadenceConcreteTimedParamsT
        event_time next sender sent packets next' packet Htag Hpacket)
      as Hsender.
    eapply cadence_direct_signature_safe_in_event
      with (ev:=ev) (packet:=packet) (signer:=sender) (payload:=payload).
    {
      exact Hev.
    }
    {
      exact Htime.
    }
    {
      rewrite Hevent_packets.
      exact Hpacket.
    }
    {
      exact Hsender.
    }
    {
      exact Hhonest.
    }
    {
      exact Hsignature.
    }
    {
      rewrite Hbody.
      exact Hdirect.
    }
  Qed.

  Lemma cadence_timed_step_event_sent_signatures_safe
      (source : forall me0 s0 proposer0 votes chunks root0 proposer_signature0,
        fallback_decoded_root me0 s0 proposer0 votes chunks =
          Some (root0, proposer_signature0) ->
        exists chunk,
          In chunk (chunks ++ List.flat_map vote_message_chunks votes) /\
          chunk_header_slot (chunk_message_header chunk) = s0 /\
          chunk_header_proposer (chunk_message_header chunk) = proposer0 /\
          chunk_header_root (chunk_message_header chunk) = root0 /\
          chunk_header_signature (chunk_message_header chunk) =
            proposer_signature0)
      (parametricity : CadenceByzantineHandlerRelParametricity
        byzantine_handlers)
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (net net' : CadenceConcreteNetworkT) (ev : CadenceConcreteEventT) :
    @timed_step CadenceConcreteTimedParamsT net net' ev ->
    cadence_network_state_shape_consistent net ->
    cadence_network_state_signatures_safe tr t net ->
    cadence_network_packets_signatures_safe tr t net ->
    (match te_kind ev with
     | TimedEventInput _ inp _ _ _ =>
         cadence_input_signatures_safe
           (cadence_concrete_signature_safe tr t) inp
     | _ => True
     end) ->
    In ev tr ->
    te_time ev <= t ->
    cadence_event_sent_signatures_safe tr t ev.
  Proof.
    intros Hstep Hshape Hstate Hpackets Hinput Hev Htime.
    unfold cadence_event_sent_signatures_safe.
    intros packet Hin.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs new_state sent new_packets
        next_id' Htime_step Hqueue Hstarted Hhandler Htag
      | net0 event_time node inp outputs new_state sent new_packets next_id'
        Htime_step Hstarted Hhandler Htimer_empty Htag
      | net0 event_time node inp outputs new_state sent timer_commands
        new_packets next_id' Htime_step Hstarted Hhandler Htimers Htag
      | net0 event_time node outputs new_state sent timer_commands
        new_packets next_id' Htime_step Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs new_state sent
        timer_commands new_packets next_id' Htime_step Htimers Hstarted
        Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime_step Hqueue
      | net0 event_time Htime_step ];
      autorewrite with timed_network_state in *;
      cbn [event_sent_packets] in Hinput.
    {
      assert
        (Hdelivered_safe :
          cadence_message_signatures_safe
            (cadence_concrete_signature_safe tr t) (tp_body delivered)).
      {
        eapply Hpackets.
        rewrite Hqueue.
        apply in_or_app.
        right.
        simpl.
        left.
        reflexivity.
      }
      assert
        (Hdirect_safe :
          node_is_honest (tp_dst delivered) = true ->
          forall dst sent_msg payload signature,
            In (dst, sent_msg) sent ->
            signature =
              sign (validator_private_key (tp_dst delivered)) payload ->
            cadence_direct_signed_payload
              (tp_dst delivered) payload signature sent_msg ->
            cadence_concrete_signature_safe tr t signature).
      {
        intros Hhonest dst sent_msg payload signature Hsent Hsignature Hdirect.
        eapply cadence_tagged_direct_signatures_safe with
          (ev :=
            {|
              te_time := event_time;
              te_kind :=
                match timer_commands with
                | [] =>
                    TimedEventDeliver delivered outputs new_packets
                | _ :: _ =>
                    TimedEventDeliverTimers
                      delivered outputs new_packets timer_commands
                end;
            |}).
        {
          exact Htag.
        }
        {
          destruct timer_commands; reflexivity.
        }
        {
          exact Hev.
        }
        {
          exact Htime.
        }
        {
          exact Hhonest.
        }
        {
          exact Hsent.
        }
        {
          exact Hsignature.
        }
        {
          exact Hdirect.
        }
      }
      assert
        (Hsent_safe :
          forall dst sent_msg,
            In (dst, sent_msg) sent ->
            cadence_message_signatures_safe
              (cadence_concrete_signature_safe tr t) sent_msg).
      {
        eapply cadence_concrete_net_handler_sent_signatures_safe.
        {
          exact parametricity.
        }
        {
          exact source.
        }
        {
          exact Hhandler.
        }
        {
          exact Hdelivered_safe.
        }
        {
          exact (Hstate (tp_dst delivered)).
        }
        {
          exact (Hshape (tp_dst delivered)).
        }
        {
          exact Hdirect_safe.
        }
      }
      assert (Hin_new : In packet new_packets).
      {
        destruct timer_commands; exact Hin.
      }
      eapply cadence_tagged_packets_signatures_safe.
      {
        exact Htag.
      }
      {
        exact Hsent_safe.
      }
      {
        exact Hin_new.
      }
    }
    {
      cbn [event_sent_packets] in Hin.
      eapply cadence_tagged_packets_signatures_safe;
        [exact Htag | | exact Hin].
      intros dst sent_msg Hsent.
      eapply cadence_concrete_input_handler_sent_signatures_safe.
      {
        exact parametricity.
      }
      {
        exact Hhandler.
      }
      {
        exact Hinput.
      }
      {
        exact (Hstate node).
      }
      {
        exact (Hshape node).
      }
      {
        intros Hhonest dst0 sent_msg0 payload signature
          Hsent0 Hsignature Hdirect.
        eapply cadence_tagged_direct_signatures_safe with
          (ev :=
            {|
              te_time := event_time;
              te_kind :=
                TimedEventInput node inp outputs new_packets [];
            |});
          [exact Htag | reflexivity | exact Hev | exact Htime
          | exact Hhonest | exact Hsent0 | exact Hsignature | exact Hdirect].
      }
      {
        exact Hsent.
      }
    }
    {
      cbn [event_sent_packets] in Hin.
      eapply cadence_tagged_packets_signatures_safe;
        [exact Htag | | exact Hin].
      intros dst sent_msg Hsent.
      eapply cadence_concrete_input_handler_sent_signatures_safe.
      {
        exact parametricity.
      }
      {
        exact Hhandler.
      }
      {
        exact Hinput.
      }
      {
        exact (Hstate node).
      }
      {
        exact (Hshape node).
      }
      {
        intros Hhonest dst0 sent_msg0 payload signature
          Hsent0 Hsignature Hdirect.
        eapply cadence_tagged_direct_signatures_safe with
          (ev :=
            {|
              te_time := event_time;
              te_kind :=
                TimedEventInput
                  node inp outputs new_packets timer_commands;
            |});
          [exact Htag | reflexivity | exact Hev | exact Htime
          | exact Hhonest | exact Hsent0 | exact Hsignature | exact Hdirect].
      }
      {
        exact Hsent.
      }
    }
    {
      cbn [event_sent_packets] in Hin.
      eapply cadence_tagged_packets_signatures_safe;
        [exact Htag | | exact Hin].
      intros dst sent_msg Hsent.
      eapply cadence_concrete_startup_handler_sent_signatures_safe.
      {
        exact parametricity.
      }
      {
        exact Hhandler.
      }
      {
        exact (Hstate node).
      }
      {
        exact Hsent.
      }
    }
    {
      cbn [event_sent_packets] in Hin.
      eapply cadence_tagged_packets_signatures_safe;
        [exact Htag | | exact Hin].
      intros dst sent_msg Hsent.
      eapply cadence_concrete_timer_handler_sent_signatures_safe.
      {
        exact parametricity.
      }
      {
        exact source.
      }
      {
        exact Hhandler.
      }
      {
        exact (Hstate (st_owner scheduled)).
      }
      {
        exact (Hshape (st_owner scheduled)).
      }
      {
        intros Hhonest dst0 sent_msg0 payload signature
          Hsent0 Hsignature Hdirect.
        eapply cadence_tagged_direct_signatures_safe with
          (ev :=
            {|
              te_time := event_time;
              te_kind :=
                TimedEventTimer
                  (st_owner scheduled) (st_timer scheduled)
                  outputs new_packets timer_commands;
            |});
          [exact Htag | reflexivity | exact Hev | exact Htime
          | exact Hhonest | exact Hsent0 | exact Hsignature | exact Hdirect].
      }
      {
        exact Hsent.
      }
    }
    all: contradiction.
  Qed.

  Lemma cadence_timed_step_event_outputs_signatures_safe
      (parametricity : CadenceByzantineHandlerRelParametricity
        byzantine_handlers)
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (net net' : CadenceConcreteNetworkT) (ev : CadenceConcreteEventT) :
    @timed_step CadenceConcreteTimedParamsT net net' ev ->
    cadence_network_state_signatures_safe tr t net ->
    cadence_network_packets_signatures_safe tr t net ->
    (match te_kind ev with
     | TimedEventInput _ inp _ _ _ =>
         cadence_input_signatures_safe
           (cadence_concrete_signature_safe tr t) inp
     | _ => True
     end) ->
    cadence_event_sent_signatures_safe tr t ev ->
    cadence_event_outputs_signatures_safe tr t ev.
  Proof.
    intros Hstep Hstate Hpackets Hinput Hsent.
    unfold cadence_event_outputs_signatures_safe.
    intros v output Houtput.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs new_state sent new_packets
        next_id' Htime_step Hqueue Hstarted Hhandler Htag
      | net0 event_time node inp outputs new_state sent new_packets next_id'
        Htime_step Hstarted Hhandler Htimer_empty Htag
      | net0 event_time node inp outputs new_state sent timer_commands
        new_packets next_id' Htime_step Hstarted Hhandler Htimers Htag
      | net0 event_time node outputs new_state sent timer_commands
        new_packets next_id' Htime_step Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs new_state sent
        timer_commands new_packets next_id' Htime_step Htimers Hstarted
        Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime_step Hqueue
      | net0 event_time Htime_step ];
      autorewrite with timed_network_state in *;
      cbn [event_outputs event_sent_packets] in Hinput, Hsent, Houtput.
    {
      assert (Houtput_in : In output outputs).
      {
        destruct timer_commands; exact (proj2 Houtput).
      }
      eapply Forall_forall.
      {
        eapply cadence_concrete_net_handler_outputs_signatures_safe.
        {
          exact parametricity.
        }
        {
          exact Hhandler.
        }
        {
          eapply Hpackets.
          rewrite Hqueue.
          apply in_or_app.
          right.
          simpl.
          left.
          reflexivity.
        }
        {
          exact (Hstate (tp_dst delivered)).
        }
        {
          eapply cadence_tagged_sent_messages_safe.
          {
            exact Htag.
          }
          {
            destruct timer_commands; exact Hsent.
          }
        }
      }
      {
        exact Houtput_in.
      }
    }
    {
      destruct Houtput as [_ Houtput].
      eapply Forall_forall.
      {
        eapply cadence_concrete_input_handler_outputs_signatures_safe.
        {
          exact parametricity.
        }
        {
          exact Hhandler.
        }
        {
          exact Hinput.
        }
        {
          exact (Hstate node).
        }
      }
      {
        exact Houtput.
      }
    }
    {
      destruct Houtput as [_ Houtput].
      eapply Forall_forall.
      {
        eapply cadence_concrete_input_handler_outputs_signatures_safe.
        {
          exact parametricity.
        }
        {
          exact Hhandler.
        }
        {
          exact Hinput.
        }
        {
          exact (Hstate node).
        }
      }
      {
        exact Houtput.
      }
    }
    {
      destruct Houtput as [_ Houtput].
      eapply Forall_forall.
      {
        eapply cadence_concrete_startup_handler_outputs_signatures_safe.
        {
          exact parametricity.
        }
        {
          exact Hhandler.
        }
        {
          exact (Hstate node).
        }
      }
      {
        exact Houtput.
      }
    }
    {
      destruct Houtput as [_ Houtput].
      eapply Forall_forall.
      {
        eapply cadence_concrete_timer_handler_outputs_signatures_safe.
        {
          exact parametricity.
        }
        {
          exact Hhandler.
        }
        {
          exact (Hstate (st_owner scheduled)).
        }
        {
          eapply cadence_tagged_sent_messages_safe.
          {
            exact Htag.
          }
          {
            exact Hsent.
          }
        }
      }
      {
        exact Houtput.
      }
    }
    all: contradiction.
  Qed.

  Lemma cadence_timed_step_star_trace_nodup
      (net net' : CadenceConcreteNetworkT)
      (tr : list CadenceConcreteEventT) :
    @timed_step_star CadenceConcreteTimedParamsT net net' tr ->
    List.NoDup tr.
  Proof.
    intro Hsteps.
    induction Hsteps as
      [net0 | net1 net2 net3 ev tr0 Hstep Hsuffix IH].
    {
      constructor.
    }
    {
      constructor.
      {
        intro Hin.
        pose proof
          (@event_time_in_timed_step_star_bounds
            CadenceConcreteTimedParamsT net2 net3 tr0 ev Hsuffix Hin)
          as [Hafter _].
        destruct (timed_step_time Hstep) as [_ Hcurrent].
        lia.
      }
      {
        exact IH.
      }
    }
  Qed.

  Lemma cadence_public_event_before_neq
      (tr : list CadenceConcreteEventT)
      (earlier later : CadenceConcreteEventT) :
    List.NoDup tr ->
    cadence_public_event_before earlier later tr ->
    earlier <> later.
  Proof.
    intros Hnodup [prefix [middle [suffix Htrace]]] Heq.
    subst later.
    rewrite Htrace in Hnodup.
    pose proof
      (NoDup_remove_2
        prefix (middle ++ earlier :: suffix) earlier Hnodup)
      as Hnot_in.
    apply Hnot_in.
    apply in_app_iff.
    right.
    apply in_app_iff.
    right.
    simpl.
    left.
    reflexivity.
  Qed.

  Lemma cadence_event_at_or_before_current_in_prefix
      (tr prefix suffix : list CadenceConcreteEventT)
      (current earlier : CadenceConcreteEventT)
      (net_before net_after net_final : CadenceConcreteNetworkT) :
    tr = prefix ++ current :: suffix ->
    @timed_step CadenceConcreteTimedParamsT
      net_before net_after current ->
    @timed_step_star CadenceConcreteTimedParamsT
      net_after net_final suffix ->
    In earlier tr ->
    te_time earlier <= te_time current ->
    earlier <> current ->
    In earlier prefix.
  Proof.
    intros Htrace Hcurrent Hsuffix Hin Htime Hneq.
    rewrite Htrace in Hin.
    apply in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    {
      exact Hin.
    }
    simpl in Hin.
    destruct Hin as [Heq | Hin].
    {
      symmetry in Heq.
      contradiction.
    }
    {
      pose proof
        (@event_time_in_timed_step_star_bounds
          CadenceConcreteTimedParamsT
          net_after net_final suffix earlier Hsuffix Hin)
        as [Hafter _].
      destruct (timed_step_time Hcurrent) as [_ Hcurrent_time].
      lia.
    }
  Qed.

  Lemma cadence_mvba_input_signatures_safe_from_proposal_output
      (SignatureSafe : Sig -> Prop)
      (now : GlobalTime) (s : SlotT) (mb : MetaBlockT) (cert : MvbaCert) :
    @cadence_output_signatures_safe Validator Payload Root Sig SignatureSafe
      (COutputChorus (MOutputMvbaPropose s mb)) ->
    @cadence_input_signatures_safe
      Validator Payload Root MvbaCert Sig SignatureSafe
      (CInputMvbaDecision now s mb cert).
  Proof.
    unfold cadence_output_signatures_safe, cadence_input_signatures_safe.
    intro Houtput.
    dependent destruction Houtput.
    dependent destruction H.
    constructor.
    exact H.
  Qed.

  Lemma cadence_current_input_signatures_safe
      (tr prefix suffix : list CadenceConcreteEventT)
      (net_before net_after net_final : CadenceConcreteNetworkT)
      (ev : CadenceConcreteEventT) :
    tr = prefix ++ ev :: suffix ->
    @timed_step CadenceConcreteTimedParamsT net_before net_after ev ->
    @timed_step_star CadenceConcreteTimedParamsT
      net_after net_final suffix ->
    List.NoDup tr ->
    (forall prior,
      In prior prefix -> cadence_event_outputs_signatures_safe tr (tn_time net_final) prior) ->
    (forall v current now s mb cert,
      In current tr ->
      @event_input CadenceConcreteTimedParamsT
        v (CInputMvbaDecision now s mb cert) current ->
      valid_mvba_certificate mb cert = true /\
      exists proposer proposal_event,
        cadence_public_event_before proposal_event current tr /\
        te_time proposal_event <= te_time current /\
        mcp_cadence_trace_observations.cadence_chorus_event_outputs
          proposer (MOutputMvbaPropose s mb) proposal_event) ->
    match te_kind ev with
    | TimedEventInput _ inp _ _ _ =>
        cadence_input_signatures_safe
          (cadence_concrete_signature_safe tr (tn_time net_final)) inp
    | _ => True
    end.
  Proof.
    intros Htrace Hstep Hsuffix Hnodup Houtputs Hcallback.
    destruct ev as [event_time kind].
    destruct kind as
      [delivered outputs packets
      |delivered outputs packets timer_commands
      |node inp outputs packets timer_commands
      |node outputs packets timer_commands
      |node timer_payload outputs packets timer_commands
      |dropped
      |]; simpl.
    all: try exact I.
    destruct inp as [proposal | now s mb cert].
    {
      constructor.
    }
    {
      assert
        (Hev :
          In
            {|
              te_time := event_time;
              te_kind :=
                TimedEventInput
                  node (CInputMvbaDecision now s mb cert)
                  outputs packets timer_commands;
            |} tr).
      {
        rewrite Htrace.
        apply in_app_iff.
        right.
        simpl.
        left.
        reflexivity.
      }
      destruct
        (Hcallback node
          {|
            te_time := event_time;
            te_kind :=
              TimedEventInput
                node (CInputMvbaDecision now s mb cert)
                outputs packets timer_commands;
          |}
          now s mb cert Hev)
        as [_ [proposer [proposal_event
          [Hbefore [Hproposal_time Hproposal_output]]]]].
      {
        cbn [event_input].
        split; reflexivity.
      }
      assert
        (Hproposal_neq :
          proposal_event <>
          {|
            te_time := event_time;
            te_kind :=
              TimedEventInput
                node (CInputMvbaDecision now s mb cert)
                outputs packets timer_commands;
          |}).
      {
        eapply cadence_public_event_before_neq; eauto.
      }
      assert (Hproposal_in : In proposal_event tr).
      {
        destruct Hbefore as
          [before_prefix [before_middle [before_suffix Hbefore]]].
        rewrite Hbefore.
        apply in_app_iff.
        right.
        simpl.
        left.
        reflexivity.
      }
      assert (Hproposal_prefix : In proposal_event prefix).
      {
        eapply cadence_event_at_or_before_current_in_prefix.
        {
          exact Htrace.
        }
        {
          exact Hstep.
        }
        {
          exact Hsuffix.
        }
        {
          exact Hproposal_in.
        }
        {
          exact Hproposal_time.
        }
        {
          exact Hproposal_neq.
        }
      }
      eapply cadence_mvba_input_signatures_safe_from_proposal_output.
      eapply Houtputs.
      {
        exact Hproposal_prefix.
      }
      unfold mcp_cadence_trace_observations.cadence_chorus_event_outputs,
        mcp_cadence_trace_observations.cadence_event_outputs
        in Hproposal_output.
      exact Hproposal_output.
    }
  Qed.

  Lemma cadence_timed_step_star_signatures_safe_aux
      (source : forall me0 s0 proposer0 votes chunks root0 proposer_signature0,
        fallback_decoded_root me0 s0 proposer0 votes chunks =
          Some (root0, proposer_signature0) ->
        exists chunk,
          In chunk (chunks ++ List.flat_map vote_message_chunks votes) /\
          chunk_header_slot (chunk_message_header chunk) = s0 /\
          chunk_header_proposer (chunk_message_header chunk) = proposer0 /\
          chunk_header_root (chunk_message_header chunk) = root0 /\
          chunk_header_signature (chunk_message_header chunk) =
            proposer_signature0)
      (parametricity : CadenceByzantineHandlerRelParametricity
        byzantine_handlers)
      (tr prefix suffix : list CadenceConcreteEventT)
      (callback : forall v current now s mb cert,
        In current tr ->
        @event_input CadenceConcreteTimedParamsT
          v (CInputMvbaDecision now s mb cert) current ->
        valid_mvba_certificate mb cert = true /\
        exists proposer proposal_event,
          cadence_public_event_before proposal_event current tr /\
          te_time proposal_event <= te_time current /\
          mcp_cadence_trace_observations.cadence_chorus_event_outputs
            proposer (MOutputMvbaPropose s mb) proposal_event)
      (net net_final : CadenceConcreteNetworkT) :
    @timed_step_star CadenceConcreteTimedParamsT net net_final suffix ->
    tr = prefix ++ suffix ->
    List.NoDup tr ->
    cadence_network_state_shape_consistent net ->
    cadence_network_state_signatures_safe tr (tn_time net_final) net ->
    cadence_network_packets_signatures_safe tr (tn_time net_final) net ->
    (forall ev,
      In ev prefix ->
      cadence_event_sent_signatures_safe tr (tn_time net_final) ev) ->
    (forall ev,
      In ev prefix ->
      cadence_event_outputs_signatures_safe tr (tn_time net_final) ev) ->
    cadence_network_state_shape_consistent net_final /\
    cadence_network_state_signatures_safe tr (tn_time net_final) net_final /\
    cadence_network_packets_signatures_safe tr (tn_time net_final) net_final /\
    cadence_trace_signatures_safe tr (tn_time net_final).
  Proof.
    intro Hsteps.
    revert prefix.
    induction Hsteps as
      [net0 | net1 net2 net3 ev rest Hstep Hsuffix IH];
      intros prefix Htrace Hnodup Hshape Hstate Hpackets
        Hsent_prefix Houtputs_prefix.
    {
      rewrite app_nil_r in Htrace.
      subst tr.
      repeat split; try assumption.
    }
    {
      assert
        (Hinput :
          match te_kind ev with
          | TimedEventInput _ inp _ _ _ =>
              cadence_input_signatures_safe
                (cadence_concrete_signature_safe
                  tr (tn_time net3)) inp
          | _ => True
          end).
      {
        eapply cadence_current_input_signatures_safe.
        {
          exact Htrace.
        }
        {
          exact Hstep.
        }
        {
          exact Hsuffix.
        }
        {
          exact Hnodup.
        }
        {
          exact Houtputs_prefix.
        }
        {
          exact callback.
        }
      }
      assert (Hev : In ev tr).
      {
        rewrite Htrace.
        apply in_app_iff.
        right.
        simpl.
        left.
        reflexivity.
      }
      assert (Hev_time : te_time ev <= tn_time net3).
      {
        destruct (timed_step_time Hstep) as [_ Hnet2_time].
        pose proof (timed_step_star_time_monotone Hsuffix) as Hsuffix_time.
        lia.
      }
      assert
        (Hsent_ev :
          cadence_event_sent_signatures_safe tr (tn_time net3) ev).
      {
        eapply cadence_timed_step_event_sent_signatures_safe.
        {
          exact source.
        }
        {
          exact parametricity.
        }
        {
          exact Hstep.
        }
        {
          exact Hshape.
        }
        {
          exact Hstate.
        }
        {
          exact Hpackets.
        }
        {
          exact Hinput.
        }
        {
          exact Hev.
        }
        {
          exact Hev_time.
        }
      }
      assert
        (Houtputs_ev :
          cadence_event_outputs_signatures_safe tr (tn_time net3) ev).
      {
        eapply cadence_timed_step_event_outputs_signatures_safe.
        {
          exact parametricity.
        }
        {
          exact Hstep.
        }
        {
          exact Hstate.
        }
        {
          exact Hpackets.
        }
        {
          exact Hinput.
        }
        {
          exact Hsent_ev.
        }
      }
      assert
        (Hshape2 : cadence_network_state_shape_consistent net2).
      {
        eapply cadence_timed_step_preserves_network_state_shape_consistent;
          eauto.
      }
      assert
        (Hstate2 :
          cadence_network_state_signatures_safe tr (tn_time net3) net2).
      {
        eapply cadence_timed_step_preserves_network_state_signatures_safe.
        {
          exact parametricity.
        }
        {
          exact Hstep.
        }
        {
          exact Hstate.
        }
        {
          exact Hpackets.
        }
        {
          exact Hinput.
        }
        {
          exact Hsent_ev.
        }
      }
      assert
        (Hpackets2 :
          cadence_network_packets_signatures_safe tr (tn_time net3) net2).
      {
        eapply cadence_timed_step_preserves_network_packets_signatures_safe;
          eauto.
      }
      eapply (IH (prefix ++ [ev])).
      {
        rewrite Htrace.
        exact (app_assoc prefix [ev] rest).
      }
      {
        exact Hnodup.
      }
      {
        exact Hshape2.
      }
      {
        exact Hstate2.
      }
      {
        exact Hpackets2.
      }
      {
        intros prior Hin.
        apply in_app_iff in Hin.
        destruct Hin as [Hin | Hin].
        {
          eapply Hsent_prefix; eauto.
        }
        {
          simpl in Hin.
          destruct Hin as [<- | Hin].
          {
            exact Hsent_ev.
          }
          {
            contradiction.
          }
        }
      }
      {
        intros prior Hin.
        apply in_app_iff in Hin.
        destruct Hin as [Hin | Hin].
        {
          eapply Houtputs_prefix; eauto.
        }
        {
          simpl in Hin.
          destruct Hin as [<- | Hin].
          {
            exact Houtputs_ev.
          }
          {
            contradiction.
          }
        }
      }
    }
  Qed.

  Theorem cadence_initialized_trace_signatures_safe
      (source : forall me0 s0 proposer0 votes chunks root0 proposer_signature0,
        fallback_decoded_root me0 s0 proposer0 votes chunks =
          Some (root0, proposer_signature0) ->
        exists chunk,
          In chunk (chunks ++ List.flat_map vote_message_chunks votes) /\
          chunk_header_slot (chunk_message_header chunk) = s0 /\
          chunk_header_proposer (chunk_message_header chunk) = proposer0 /\
          chunk_header_root (chunk_message_header chunk) = root0 /\
          chunk_header_signature (chunk_message_header chunk) =
            proposer_signature0)
      (parametricity : CadenceByzantineHandlerRelParametricity
        byzantine_handlers)
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    (forall v current now s mb cert,
      In current tr ->
      @event_input CadenceConcreteTimedParamsT
        v (CInputMvbaDecision now s mb cert) current ->
      valid_mvba_certificate mb cert = true /\
      exists proposer proposal_event,
        cadence_public_event_before proposal_event current tr /\
        te_time proposal_event <= te_time current /\
        mcp_cadence_trace_observations.cadence_chorus_event_outputs
          proposer (MOutputMvbaPropose s mb) proposal_event) ->
    cadence_trace_signatures_safe tr (tn_time net).
  Proof.
    intros Hexec Hcallback.
    assert
      (Hstate :
        cadence_network_state_signatures_safe
          tr (tn_time net) (@timed_init_network CadenceConcreteTimedParamsT)).
    {
      intros v.
      cbn [timed_init_network].
      eapply cadence_initial_node_state_signatures_safe.
      exact parametricity.
    }
    assert
      (Hpackets :
        cadence_network_packets_signatures_safe
          tr (tn_time net) (@timed_init_network CadenceConcreteTimedParamsT)).
    {
      intros packet Hin.
      cbn [timed_init_network] in Hin.
      contradiction.
    }
    assert
      (Hsent_empty :
        forall ev,
          In ev [] ->
          cadence_event_sent_signatures_safe tr (tn_time net) ev).
    {
      intros ev Hin.
      contradiction.
    }
    assert
      (Houtputs_empty :
        forall ev,
          In ev [] ->
          cadence_event_outputs_signatures_safe tr (tn_time net) ev).
    {
      intros ev Hin.
      contradiction.
    }
    pose proof
      (cadence_timed_step_star_signatures_safe_aux
        source parametricity (tr:=tr) [] (suffix:=tr)
        Hcallback (net:=@timed_init_network CadenceConcreteTimedParamsT)
        (net_final:=net) Hexec eq_refl
        (cadence_timed_step_star_trace_nodup Hexec)
        cadence_initial_network_state_shape_consistent
        Hstate Hpackets Hsent_empty Houtputs_empty)
      as Hsafe.
    destruct Hsafe as [_ [_ [_ Htrace]]].
    exact Htrace.
  Qed.

  Definition cadence_fast_commit_certificate_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (cert : list CommitVoteRecordT) : Prop :=
    Forall
      (fun vote =>
        cadence_concrete_signature_safe
          tr t (commit_vote_signature vote))
      cert.

  Definition cadence_fallback_commit_certificate_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (cert : list FallbackCommitVoteRecordT) : Prop :=
    Forall
      (fun vote =>
        cadence_concrete_signature_safe
          tr t (fallback_commit_vote_entries_signature vote))
      cert.

  Definition cadence_fallback_path_certificate_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (cert : list (@FallbackPathVoteRecord Validator Sig)) : Prop :=
    Forall
      (fun vote =>
        cadence_concrete_signature_safe
          tr t (fallback_path_vote_signature vote))
      cert.

  Lemma cadence_concrete_fast_commit_certificate_relation_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (cert : list CommitVoteRecordT) :
    Forall2
      (@CommitVoteRecord_R Validator Root Sig Sig
        (cadence_safe_signature_relation
          (cadence_concrete_signature_safe tr t)))
      cert cert ->
    cadence_fast_commit_certificate_safe tr t cert.
  Proof.
    intros Hcert.
    induction Hcert as [|left right lefts rights Hvote _ IH].
    {
      constructor.
    }
    {
      constructor.
      {
        destruct Hvote as [_ _ _ Hsignature].
        exact (proj2 Hsignature).
      }
      {
        exact IH.
      }
    }
  Qed.

  Lemma cadence_concrete_fallback_commit_certificate_relation_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (cert : list FallbackCommitVoteRecordT) :
    Forall2
      (@FallbackCommitVoteRecord_R Validator Root Sig Sig
        (cadence_safe_signature_relation
          (cadence_concrete_signature_safe tr t)))
      cert cert ->
    cadence_fallback_commit_certificate_safe tr t cert.
  Proof.
    intros Hcert.
    induction Hcert as [|left right lefts rights Hvote _ IH].
    {
      constructor.
    }
    {
      constructor.
      {
        destruct Hvote as [_ _ _ _ Hsignature].
        exact (proj2 Hsignature).
      }
      {
        exact IH.
      }
    }
  Qed.

  Lemma cadence_concrete_fallback_path_certificate_relation_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (cert : list (@FallbackPathVoteRecord Validator Sig)) :
    Forall2
      (@FallbackPathVoteRecord_R Validator Sig Sig
        (cadence_safe_signature_relation
          (cadence_concrete_signature_safe tr t)))
      cert cert ->
    cadence_fallback_path_certificate_safe tr t cert.
  Proof.
    intros Hcert.
    induction Hcert as [|left right lefts rights Hvote _ IH].
    {
      constructor.
    }
    {
      constructor.
      {
        destruct Hvote as [_ _ Hsignature].
        exact (proj2 Hsignature).
      }
      {
        exact IH.
      }
    }
  Qed.

  Lemma cadence_fast_commit_qc_message_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (entries : list EntryT)
      (cert : list CommitVoteRecordT) :
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t)
      ((CMsgChorus (MMsgFastCommitQC s entries cert)) : CadenceMessageT) ->
    cadence_fast_commit_certificate_safe tr t cert.
  Proof.
    intros Hsafe.
    inversion Hsafe as [msgA msgB Hchorus |]; subst.
    inversion Hchorus; subst.
    eapply cadence_concrete_fast_commit_certificate_relation_safe.
    assumption.
  Qed.

  Lemma cadence_fallback_commit_qc_message_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (entries : list EntryT)
      (cert : list FallbackCommitVoteRecordT) :
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t)
      ((CMsgChorus (MMsgFallbackCommitQC s entries cert)) : CadenceMessageT) ->
    cadence_fallback_commit_certificate_safe tr t cert.
  Proof.
    intros Hsafe.
    inversion Hsafe as [msgA msgB Hchorus |]; subst.
    inversion Hchorus; subst.
    eapply cadence_concrete_fallback_commit_certificate_relation_safe.
    assumption.
  Qed.

  Lemma cadence_fast_commit_certificates_common_honest_origins
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (entries entries' : list EntryT)
      (cert cert' : list CommitVoteRecordT) :
    (forall v,
      registered_signer (validator_private_key v) = v) ->
    (forall key payload key' payload',
      sign key payload = sign key' payload' ->
      registered_signer key = registered_signer key' /\
      payload = payload') ->
    (forall byz,
      List.NoDup byz ->
      (forall v, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    cadence_valid_fast_commit_certificate s entries cert = true ->
    cadence_valid_fast_commit_certificate s entries' cert' = true ->
    cadence_fast_commit_certificate_safe tr t cert ->
    cadence_fast_commit_certificate_safe tr t cert' ->
    exists voter vote vote',
      node_is_honest voter = true /\
      In vote cert /\
      In vote' cert' /\
      commit_vote_voter vote = voter /\
      commit_vote_voter vote' = voter /\
      cadence_honest_signature_sent_by_time
        tr t voter (SignCommitEntriesPayload s entries)
        (commit_vote_signature vote) /\
      cadence_honest_signature_sent_by_time
        tr t voter (SignCommitEntriesPayload s entries')
        (commit_vote_signature vote').
  Proof.
    intros Hregistered Hbinding Hbyzantine_bound
      Hvalid Hvalid' Hsafe Hsafe'.
    pose proof
      (fast_commit_certificate_valid_facts
        validators cadence_validator_sign_commit_entries
        s entries cert Hvalid)
      as [Hquorum [Hnodup Hvotes]].
    pose proof
      (fast_commit_certificate_valid_facts
        validators cadence_validator_sign_commit_entries
        s entries' cert' Hvalid')
      as [Hquorum' [Hnodup' Hvotes']].
    assert (Hquorum_map :
      mcp_quorum_size validators <=
      length (List.map commit_vote_voter cert)).
    {
      rewrite List.length_map.
      exact Hquorum.
    }
    assert (Hquorum_map' :
      mcp_quorum_size validators <=
      length (List.map commit_vote_voter cert')).
    {
      rewrite List.length_map.
      exact Hquorum'.
    }
    destruct
      (cadence_quorum_intersection_contains_honest
        (validators:=validators) node_is_honest
        Hnodup Hnodup'
        (fun v _ => validators_all v)
        (fun v _ => validators_all v)
        Hquorum_map Hquorum_map' Hbyzantine_bound)
      as [voter [Hin [Hin' Hhonest]]].
    apply List.in_map_iff in Hin.
    apply List.in_map_iff in Hin'.
    destruct Hin as [vote [Hvoter Hin]].
    destruct Hin' as [vote' [Hvoter' Hin']].
    apply Forall_forall with (x:=vote) in Hvotes; [|exact Hin].
    apply Forall_forall with (x:=vote') in Hvotes'; [|exact Hin'].
    apply Forall_forall with (x:=vote) in Hsafe; [|exact Hin].
    apply Forall_forall with (x:=vote') in Hsafe'; [|exact Hin'].
    destruct Hvotes as [_ [Hslot [Hentries Hsignature]]].
    destruct Hvotes' as [_ [Hslot' [Hentries' Hsignature']]].
    exists voter, vote, vote'.
    repeat split; try assumption.
    {
      eapply cadence_safe_signature_as_honest_has_direct_origin.
      {
        exact Hregistered.
      }
      {
        exact Hbinding.
      }
      {
        exact Hhonest.
      }
      {
        exact Hsafe.
      }
      {
        unfold cadence_validator_sign_commit_entries,
          sign_commit_entries_with in Hsignature.
        rewrite Hvoter in Hsignature.
        exact Hsignature.
      }
    }
    {
      eapply cadence_safe_signature_as_honest_has_direct_origin.
      {
        exact Hregistered.
      }
      {
        exact Hbinding.
      }
      {
        exact Hhonest.
      }
      {
        exact Hsafe'.
      }
      {
        unfold cadence_validator_sign_commit_entries,
          sign_commit_entries_with in Hsignature'.
        rewrite Hvoter' in Hsignature'.
        exact Hsignature'.
      }
    }
  Qed.

  Lemma cadence_honest_commit_signature_origin_cases
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (signer : Validator) (s : SlotT) (entries : list EntryT)
      (signature : Sig) :
    cadence_honest_signature_sent_by_time
      tr t signer (SignCommitEntriesPayload s entries) signature ->
    (exists ev packet vote,
      In ev tr /\
      te_time ev <= t /\
      In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) /\
      tp_sender packet = signer /\
      tp_body packet = CMsgChorus (MMsgCommitVote vote) /\
      commit_vote_voter vote = signer /\
      commit_vote_slot vote = s /\
      commit_vote_entries vote = entries /\
      commit_vote_signature vote = signature) \/
    (exists ev packet vote,
      In ev tr /\
      te_time ev <= t /\
      In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) /\
      tp_sender packet = signer /\
      tp_body packet = CMsgChorus (MMsgFallbackCommitVote vote) /\
      fallback_commit_vote_voter vote = signer /\
      fallback_commit_vote_slot vote = s /\
      fallback_commit_vote_entries vote = entries /\
      fallback_commit_vote_entries_signature vote = signature).
  Proof.
    intros Horigin.
    destruct Horigin as [_ Horigin].
    destruct Horigin as [ev [packet Horigin]].
    destruct Horigin as [Hev [Htime [Hpacket [Hsender Hdirect]]]].
    inversion Hdirect; subst.
    {
      left.
      exists ev, packet, vote.
      repeat split; try assumption; try reflexivity.
      symmetry.
      assumption.
    }
    {
      right.
      exists ev, packet, vote.
      repeat split; try assumption; try reflexivity.
      symmetry.
      assumption.
    }
  Qed.

  Let McpSlotStateT : Type :=
    @McpSlotState Validator Root Chunk MerkleProof Share Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let McpInputT : Type :=
    @McpInput Validator Payload Root Sig MvbaCert.
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCertT MvbaCert.
  Let McpTimerT : Type := @McpTimer Validator.
  Let CadenceLocalStateT : Type :=
    @CadenceLocalState Validator Payload Root Chunk MerkleProof Share Sig.
  Let CadenceNodeStateT : Type :=
    @CadenceNodeState Validator Payload Root Chunk MerkleProof Share Sig
      CadenceByzantineDataT.
  Let CadenceTimerT : Type := @CadenceTimer Validator.

  Lemma cadence_slot_vote_phase_path_vote_preserved
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpSlotStateT)
      (sent : list (Validator * McpMessageT)) :
    slot_vote_phase_step
      validators decrypt_share cadence_validator_sign_entry
      me now s st = (st', sent) ->
    mss_path_vote st' = mss_path_vote st.
  Proof.
    intros Hstep.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (bool_decide
        (slot_deadline s <= now /\
         mss_own_vote_sent st = false));
      inversion Hstep;
      reflexivity.
  Qed.

  Lemma cadence_slot_fallback_phase_path_vote_sticky
      (gap : nat) (me : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpSlotStateT)
      (sent : list (Validator * McpMessageT)) :
    slot_fallback_phase_step
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      me now s st = (st', sent) ->
    mss_path_vote st <> PathVoteNone ->
    mss_path_vote st' = mss_path_vote st.
  Proof.
    intros Hstep Hvoted.
    unfold slot_fallback_phase_step in Hstep.
    destruct
      (bool_decide
        (slot_deadline s + gap <= now /\
         mss_path_vote st = PathVoteNone /\
         vote_quorum_reached validators (mss_votes st) = true))
      eqn:Hguard.
    {
      apply bool_decide_eq_true_1 in Hguard.
      destruct Hguard as [_ [Hnone _]].
      contradiction.
    }
    {
      inversion Hstep.
      reflexivity.
    }
  Qed.

  Lemma cadence_slot_mvba_phase_path_vote_preserved
      (gap : nat) (now : LocalTime) (s : SlotT)
      (st st' : McpSlotStateT) (outputs : list McpOutputT) :
    slot_mvba_phase_step
      gap cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock now s st = (st', outputs) ->
    mss_path_vote st' = mss_path_vote st.
  Proof.
    intros Hstep.
    unfold slot_mvba_phase_step in Hstep.
    destruct
      (bool_decide
        (slot_deadline s + 2 * gap <= now /\
         mss_mvba_invoked st = false));
      repeat match goal with
      | |- context [cadence_try_fallback_metablock ?slot ?votes] =>
          destruct (cadence_try_fallback_metablock slot votes)
      | H : context [cadence_try_fallback_metablock ?slot ?votes] |- _ =>
          destruct (cadence_try_fallback_metablock slot votes)
      | |- context [bool_decide ?P] => destruct (bool_decide P)
      | H : context [bool_decide ?P] |- _ => destruct (bool_decide P)
      | |- context [fast_metablock_from_evidence ?slot ?evidence] =>
          destruct (fast_metablock_from_evidence slot evidence)
      | H : context [fast_metablock_from_evidence ?slot ?evidence] |- _ =>
          destruct (fast_metablock_from_evidence slot evidence)
      end;
      inversion Hstep;
      reflexivity.
  Qed.

  Lemma cadence_process_fast_metablock_path_vote_sticky
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (st st' : McpSlotStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    process_fast_metablock
      validators recover_proposals cadence_validator_sign_commit_entries
      me s mb st = (st', outputs, sent) ->
    mss_path_vote st <> PathVoteNone ->
    mss_path_vote st' = mss_path_vote st.
  Proof.
    intros Hstep Hvoted.
    unfold process_fast_metablock in Hstep.
    cbn in Hstep.
    destruct (bool_decide (mss_fast_block_sent st = false)) eqn:Hfresh;
      cbn in Hstep.
    {
      destruct (bool_decide (mss_path_vote st = PathVoteNone)) eqn:Hpath;
        cbn in Hstep.
      {
        apply bool_decide_eq_true_1 in Hpath.
        contradiction.
      }
      {
        inversion Hstep.
        reflexivity.
      }
    }
    {
      inversion Hstep.
      reflexivity.
    }
  Qed.

  Lemma cadence_process_fast_metablock_and_due_mvba_path_vote_sticky
      (gap : nat) (me : Validator) (now : LocalTime)
      (s : SlotT) (mb : MetaBlockT)
      (st st' : McpSlotStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    process_fast_metablock_and_due_mvba
      validators gap recover_proposals
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s mb st = (st', outputs, sent) ->
    mss_path_vote st <> PathVoteNone ->
    mss_path_vote st' = mss_path_vote st.
  Proof.
    intros Hstep Hvoted.
    unfold process_fast_metablock_and_due_mvba in Hstep.
    destruct
      (process_fast_metablock
        validators recover_proposals cadence_validator_sign_commit_entries
        me s mb st)
      as [[st_after_fast outputs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
        gap cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock now s st_after_fast)
      as [st_after_mvba outputs_mvba] eqn:Hmvba.
    inversion Hstep; subst st' outputs sent.
    pose proof
      (cadence_slot_mvba_phase_path_vote_preserved
        gap now s st_after_fast
        (st':=st_after_mvba) (outputs:=outputs_mvba) Hmvba)
      as Hmvba_path.
    rewrite Hmvba_path.
    eapply cadence_process_fast_metablock_path_vote_sticky.
    {
      exact Hfast.
    }
    {
      exact Hvoted.
    }
  Qed.

  Lemma cadence_lookup_slot_state_upsert_eq
      (s : SlotT) (slot_state : McpSlotStateT)
      (states : list (SlotT * McpSlotStateT)) :
    lookup_slot_state s (upsert_slot_state s slot_state states) =
    Some slot_state.
  Proof.
    induction states as [|[s' old] rest IH].
    {
      simpl.
      rewrite bool_decide_eq_true_2 by reflexivity.
      reflexivity.
    }
    {
      simpl.
      destruct (decide (s' = s)) as [Heq | Hneq].
      {
        subst s'.
        rewrite bool_decide_eq_true_2 by reflexivity.
        simpl.
        rewrite bool_decide_eq_true_2 by reflexivity.
        reflexivity.
      }
      {
        rewrite bool_decide_eq_false_2 by exact Hneq.
        simpl.
        rewrite bool_decide_eq_false_2 by exact Hneq.
        exact IH.
      }
    }
  Qed.

  Lemma cadence_get_put_slot_state_eq
      (s : SlotT) (slot_state : McpSlotStateT) (st : McpLocalStateT) :
    get_slot_state s (put_slot_state s slot_state st) = slot_state.
  Proof.
    unfold get_slot_state, put_slot_state.
    cbn.
    rewrite cadence_lookup_slot_state_upsert_eq.
    reflexivity.
  Qed.

  Lemma cadence_lookup_slot_state_upsert_neq
      (target updated : SlotT) (slot_state : McpSlotStateT)
      (states : list (SlotT * McpSlotStateT)) :
    target <> updated ->
    lookup_slot_state target
      (upsert_slot_state updated slot_state states) =
    lookup_slot_state target states.
  Proof.
    intros Hneq.
    induction states as [|[s' old] rest IH].
    {
      simpl.
      rewrite bool_decide_eq_false_2.
      {
        reflexivity.
      }
      {
        intro Heq.
        apply Hneq.
        symmetry.
        exact Heq.
      }
    }
    {
      simpl.
      destruct (decide (s' = updated)) as [Heq | Hs_neq].
      {
        subst s'.
        rewrite bool_decide_eq_true_2 by reflexivity.
        simpl.
        repeat rewrite bool_decide_eq_false_2.
        {
          reflexivity.
        }
        {
          intro Heq.
          apply Hneq.
          symmetry.
          exact Heq.
        }
      }
      {
        rewrite bool_decide_eq_false_2 by exact Hs_neq.
        simpl.
        destruct (decide (s' = target)) as [Heq | Hs_target_neq].
        {
          rewrite bool_decide_eq_true_2 by exact Heq.
          reflexivity.
        }
        {
          rewrite bool_decide_eq_false_2 by exact Hs_target_neq.
          exact IH.
        }
      }
    }
  Qed.

  Lemma cadence_get_put_slot_state_neq
      (target updated : SlotT) (slot_state : McpSlotStateT)
      (st : McpLocalStateT) :
    target <> updated ->
    get_slot_state target (put_slot_state updated slot_state st) =
    get_slot_state target st.
  Proof.
    intros Hneq.
    unfold get_slot_state, put_slot_state.
    cbn.
    rewrite cadence_lookup_slot_state_upsert_neq by exact Hneq.
    reflexivity.
  Qed.

  Lemma cadence_put_slot_state_path_vote_sticky
      (target updated : SlotT) (slot_state : McpSlotStateT)
      (st : McpLocalStateT) :
    mss_path_vote (get_slot_state target st) <> PathVoteNone ->
    (target = updated ->
      mss_path_vote slot_state =
      mss_path_vote (get_slot_state target st)) ->
    mss_path_vote
      (get_slot_state target (put_slot_state updated slot_state st)) =
    mss_path_vote (get_slot_state target st).
  Proof.
    intros _Hvoted Hupdated.
    destruct (decide (target = updated)) as [Heq | Hneq].
    {
      subst target.
      rewrite cadence_get_put_slot_state_eq.
      apply Hupdated.
      reflexivity.
    }
    {
      rewrite cadence_get_put_slot_state_neq by exact Hneq.
      reflexivity.
    }
  Qed.

  Lemma cadence_get_slot_state_set_pending_proposals
      (target : SlotT) (pending : list ProposalT) (st : McpLocalStateT) :
    get_slot_state target (set_pending_proposals pending st) =
    get_slot_state target st.
  Proof.
    reflexivity.
  Qed.

  Lemma cadence_get_slot_state_add_pending_proposal
      (target : SlotT) (proposal : ProposalT) (st : McpLocalStateT) :
    get_slot_state target (add_pending_proposal proposal st) =
    get_slot_state target st.
  Proof.
    unfold add_pending_proposal.
    destruct (pending_proposal_seen proposal (mls_pending_proposals st));
      [reflexivity | apply cadence_get_slot_state_set_pending_proposals].
  Qed.

  Lemma cadence_get_slot_state_add_open_slot
      (target opened : SlotT) (st : McpLocalStateT) :
    get_slot_state target (add_open_slot opened st) =
    get_slot_state target st.
  Proof.
    unfold add_open_slot.
    destruct (slot_opened opened st).
    {
      reflexivity.
    }
    {
      cbn.
      destruct (decide (target = opened)) as [Heq | Hneq].
      {
        subst target.
        unfold get_slot_state.
        cbn.
        rewrite cadence_lookup_slot_state_upsert_eq.
        reflexivity.
      }
      {
        unfold get_slot_state.
        cbn.
        rewrite cadence_lookup_slot_state_upsert_neq by exact Hneq.
        reflexivity.
      }
    }
  Qed.

  Lemma cadence_get_slot_state_open_slot_and_skip_lower
      (target opened : SlotT) (st : McpLocalStateT) :
    get_slot_state target (open_slot_and_skip_lower opened st) =
    get_slot_state target st.
  Proof.
    unfold open_slot_and_skip_lower, mark_skipped_many.
    cbn.
    apply cadence_get_slot_state_add_open_slot.
  Qed.

  Lemma cadence_slot_phase_step_path_vote_sticky
      (gap : nat) (me : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    slot_phase_step
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s st = (outputs, st', sent) ->
    mss_path_vote (get_slot_state s st) <> PathVoteNone ->
    mss_path_vote (get_slot_state s st') =
    mss_path_vote (get_slot_state s st).
  Proof.
    intros Hstep Hvoted.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st) eqn:Hactive.
    {
      destruct
        (slot_vote_phase_step
          validators decrypt_share cadence_validator_sign_entry
          me now s (get_slot_state s st))
        as [st_vote sent_vote] eqn:Hvote.
      destruct
        (slot_fallback_phase_step
          validators gap
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          fallback_decoded_root
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          me now s st_vote)
        as [st_fallback sent_fallback] eqn:Hfallback.
      destruct
        (slot_mvba_phase_step
          gap cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock now s st_fallback)
        as [st_mvba outputs_mvba] eqn:Hmvba.
      inversion Hstep; subst st' outputs sent; clear Hstep.
      rewrite cadence_get_put_slot_state_eq.
      pose proof
        (cadence_slot_vote_phase_path_vote_preserved
          me now s (get_slot_state s st)
          (st':=st_vote) (sent:=sent_vote) Hvote)
        as Hvote_path.
      pose proof
        (cadence_slot_fallback_phase_path_vote_sticky
          gap me now s st_vote
          (st':=st_fallback) (sent:=sent_fallback) Hfallback)
        as Hfallback_path.
      pose proof
        (cadence_slot_mvba_phase_path_vote_preserved
          gap now s st_fallback
          (st':=st_mvba) (outputs:=outputs_mvba) Hmvba)
        as Hmvba_path.
      rewrite Hmvba_path.
      rewrite Hfallback_path.
      {
        exact Hvote_path.
      }
      {
        rewrite Hvote_path.
        exact Hvoted.
      }
    }
    {
      inversion Hstep; subst st' outputs sent; clear Hstep.
      reflexivity.
    }
  Qed.

  Lemma cadence_slot_phase_step_other_slot_state
      (gap : nat) (me : Validator) (now : LocalTime)
      (updated target : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    target <> updated ->
    slot_phase_step
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now updated st = (outputs, st', sent) ->
    get_slot_state target st' = get_slot_state target st.
  Proof.
    intros Hneq Hstep.
    unfold slot_phase_step in Hstep.
    destruct (active_participating updated st).
    {
      destruct
        (slot_vote_phase_step
          validators decrypt_share cadence_validator_sign_entry
          me now updated (get_slot_state updated st))
        as [st_vote sent_vote].
      destruct
        (slot_fallback_phase_step
          validators gap
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          fallback_decoded_root
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          me now updated st_vote)
        as [st_fallback sent_fallback].
      destruct
        (slot_mvba_phase_step
          gap cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock now updated st_fallback)
        as [st_mvba outputs_mvba].
      inversion Hstep; subst st' outputs sent; clear Hstep.
      apply cadence_get_put_slot_state_neq.
      exact Hneq.
    }
    {
      inversion Hstep; subst st' outputs sent; clear Hstep.
      reflexivity.
    }
  Qed.

  Lemma cadence_honest_input_handler_path_vote_sticky
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (target : SlotT) :
    honest_input_handler
      validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_mvba_input valid_mvba_certificate
      me inp st = (outputs, st', sent) ->
    mss_path_vote (get_slot_state target st) <> PathVoteNone ->
    mss_path_vote (get_slot_state target st') =
    mss_path_vote (get_slot_state target st).
  Proof.
    intros Hhandler Hvoted.
    unfold honest_input_handler in Hhandler.
    destruct inp as [proposal | opened | decision_slot mb cert].
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
      {
        rewrite cadence_get_slot_state_add_pending_proposal.
        reflexivity.
      }
      {
        reflexivity.
      }
    }
    {
      destruct (slot_opened opened st || slot_resolved opened st);
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
      {
        reflexivity.
      }
      {
        rewrite cadence_get_slot_state_open_slot_and_skip_lower.
        reflexivity.
      }
    }
    {
      case_bool_decide.
      {
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        eapply cadence_put_slot_state_path_vote_sticky.
        {
          exact Hvoted.
        }
        {
          intro Heq.
          subst target.
          reflexivity.
        }
      }
      {
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        reflexivity.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_path_vote_sticky
      (now : LocalTime) (me : Validator)
      (tm : @McpTimer Validator)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (commands : list (timer_command (@McpTimer Validator)))
      (target : SlotT) :
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      now me tm st = (outputs, st', sent, commands) ->
    mss_path_vote (get_slot_state target st) <> PathVoteNone ->
    mss_path_vote (get_slot_state target st') =
    mss_path_vote (get_slot_state target st).
  Proof.
    intros Hhandler Hvoted.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [phase_slot | phase_slot | phase_slot | phase_slot].
    {
      unfold slot_start_timer_step in Hhandler.
      destruct
        (partition_due_proposals
          validators network_delta proposal_root proposal_chunk
          proposal_merkle_proof cadence_validator_sign_proposal_root
          me now st (mls_pending_proposals st))
        as [remaining sent_proposals].
      inversion Hhandler; subst st' outputs sent commands; clear Hhandler.
      rewrite cadence_get_slot_state_set_pending_proposals.
      reflexivity.
    }
    all:
      destruct
        (slot_phase_step
          validators phase_gap
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_entry cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock
          me now phase_slot st)
        as [[phase_outputs phase_state] phase_sent] eqn:Hphase;
      inversion Hhandler; subst st' outputs sent commands; clear Hhandler;
      destruct (decide (target = phase_slot)) as [Heq | Hneq].
    all:
      try
        (subst phase_slot;
         eapply (cadence_slot_phase_step_path_vote_sticky phase_gap);
         [ exact Hphase | exact Hvoted ]).
    all:
      rewrite
        (cadence_slot_phase_step_other_slot_state
          phase_gap me now (updated:=phase_slot) (target:=target) st
          (st':=phase_state) (outputs:=phase_outputs) (sent:=phase_sent)
          Hneq Hphase);
      reflexivity.
  Qed.

  Lemma cadence_record_chunk_path_vote
      (eligible : bool) (chunk : ChunkMessageT) (st : McpSlotStateT) :
    mss_path_vote (record_chunk eligible chunk st) = mss_path_vote st.
  Proof.
    unfold record_chunk.
    destruct (chunk_seen chunk (mss_chunks st)); reflexivity.
  Qed.

  Lemma cadence_record_vote_path_vote
      (vote : VoteMessageT) (st : McpSlotStateT) :
    mss_path_vote (record_vote vote st) = mss_path_vote st.
  Proof.
    unfold record_vote.
    destruct (vote_seen vote (mss_votes st)); reflexivity.
  Qed.

  Lemma cadence_record_commit_vote_path_vote
      (vote : CommitVoteRecordT) (st : McpSlotStateT) :
    mss_path_vote (record_commit_vote vote st) = mss_path_vote st.
  Proof.
    unfold record_commit_vote.
    destruct (commit_vote_seen vote (mss_commit_votes st)); reflexivity.
  Qed.

  Lemma cadence_record_fallback_vote_path_vote
      (vote : FallbackVoteMessageT) (st : McpSlotStateT) :
    mss_path_vote (record_fallback_vote vote st) = mss_path_vote st.
  Proof.
    unfold record_fallback_vote.
    destruct (fallback_vote_seen vote (mss_fallback_votes st)); reflexivity.
  Qed.

  Lemma cadence_record_fallback_commit_vote_path_vote
      (vote : FallbackCommitVoteRecordT) (st : McpSlotStateT) :
    mss_path_vote (record_fallback_commit_vote vote st) = mss_path_vote st.
  Proof.
    unfold record_fallback_commit_vote.
    destruct
      (fallback_commit_vote_seen vote (mss_fallback_commit_votes st));
      reflexivity.
  Qed.

  Lemma cadence_mark_slot_finalized_path_vote (st : McpSlotStateT) :
    mss_path_vote (mark_slot_finalized st) = mss_path_vote st.
  Proof.
    reflexivity.
  Qed.

  Lemma cadence_emit_commit_outputs_slot_state
      (target s : SlotT) (mb : MetaBlockT) (st : McpLocalStateT) :
    get_slot_state target (snd (emit_commit_outputs recover_proposals s mb st)) =
    get_slot_state target st.
  Proof.
    reflexivity.
  Qed.

  Lemma cadence_update_slot_finalized_path_vote
      (target s : SlotT) (st : McpLocalStateT) :
    mss_path_vote
      (get_slot_state target (update_slot_state s mark_slot_finalized st)) =
    mss_path_vote (get_slot_state target st).
  Proof.
    unfold update_slot_state.
    destruct (decide (target = s)) as [Heq | Hneq].
    {
      subst target.
      rewrite cadence_get_put_slot_state_eq.
      apply cadence_mark_slot_finalized_path_vote.
    }
    {
      rewrite cadence_get_put_slot_state_neq by exact Hneq.
      reflexivity.
    }
  Qed.

  Lemma cadence_slot_phase_step_any_path_vote_sticky
      (gap : nat) (me : Validator) (now : LocalTime)
      (updated target : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    slot_phase_step
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now updated st = (outputs, st', sent) ->
    mss_path_vote (get_slot_state target st) <> PathVoteNone ->
    mss_path_vote (get_slot_state target st') =
    mss_path_vote (get_slot_state target st).
  Proof.
    intros Hstep Hvoted.
    destruct (decide (target = updated)) as [Heq | Hneq].
    {
      subst target.
      eapply (cadence_slot_phase_step_path_vote_sticky gap); eauto.
    }
    {
      rewrite
        (cadence_slot_phase_step_other_slot_state
          gap me now (updated:=updated) (target:=target) st
          (st':=st') (outputs:=outputs) (sent:=sent) Hneq Hstep).
      reflexivity.
    }
  Qed.

  Lemma cadence_open_chorus_slot_slot_state
      (me : Validator) (opened target : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (commands : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me opened st =
      (outputs, st', sent, commands) ->
    get_slot_state target st' = get_slot_state target st.
  Proof.
    intros Hopen.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened opened st || slot_resolved opened st);
      inversion Hopen; subst st' outputs sent commands; clear Hopen.
    {
      reflexivity.
    }
    {
      apply cadence_get_slot_state_open_slot_and_skip_lower.
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_slot_state
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat) (target : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (commands : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots st =
      (outputs, st', sent, commands) ->
    get_slot_state target st' = get_slot_state target st.
  Proof.
    revert st st' outputs sent commands.
    induction scheduled_slots as [|slot_no rest IH];
      intros st st' outputs sent commands Hopen.
    {
      inversion Hopen; reflexivity.
    }
    {
      simpl in Hopen.
      destruct (bool_decide (slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
            network_delta phase_gap clock_epsilon me
            (acs_slot_at conductor_config slot_no) st)
          as [[[first_outputs first_state] first_sent] first_commands]
          eqn:Hfirst.
        destruct
          (cadence_open_scheduled_prefix
            network_delta phase_gap clock_epsilon conductor_config
            me target_slot_no rest first_state)
          as [[[rest_outputs rest_state] rest_sent] rest_commands]
          eqn:Hrest;
        inversion Hopen; subst st' outputs sent commands; clear Hopen.
        rewrite (IH first_state rest_state rest_outputs rest_sent rest_commands
          Hrest).
        eapply cadence_open_chorus_slot_slot_state.
        exact Hfirst.
      }
      {
        destruct
          (cadence_open_scheduled_prefix
            network_delta phase_gap clock_epsilon conductor_config
            me target_slot_no rest st)
          as [[[rest_outputs rest_state] rest_sent] rest_commands]
          eqn:Hrest;
        inversion Hopen; subst st' outputs sent commands; clear Hopen.
        rewrite (IH st rest_state rest_outputs rest_sent rest_commands
          Hrest).
        reflexivity.
      }
    }
  Qed.

  Lemma cadence_finish_chorus_step_chorus
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT) (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT) (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus conductor acs = (outputs, st', sent, commands) ->
    cls_chorus st' = chorus.
  Proof.
    intros Hfinish.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (cadence_feed_chorus_completions
        validators conductor_config acs_decision_delay
        me now mcp_outputs conductor acs) as routed eqn:Hrouted in Hfinish.
    inversion Hfinish.
    reflexivity.
  Qed.

  Lemma cadence_finish_acs_step_chorus
      (now : LocalTime) (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT) (st' : CadenceLocalStateT)
      (commands : list (timer_command CadenceTimerT)) :
    cadence_finish_acs_step conductor_config now acs_outputs chorus conductor acs =
      (outputs, st', commands) ->
    cls_chorus st' = chorus.
  Proof.
    intros Hfinish.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (cadence_feed_acs_decisions conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_commands].
    inversion Hfinish.
    reflexivity.
  Qed.

  Lemma cadence_put_slot_state_path_vote_preserved
      (target updated : SlotT) (slot_state : McpSlotStateT)
      (st : McpLocalStateT) :
    mss_path_vote slot_state =
      mss_path_vote (get_slot_state updated st) ->
    mss_path_vote
      (get_slot_state target (put_slot_state updated slot_state st)) =
    mss_path_vote (get_slot_state target st).
  Proof.
    intros Hpath.
    destruct (decide (target = updated)) as [Heq | Hneq].
    {
      subst target.
      rewrite cadence_get_put_slot_state_eq.
      exact Hpath.
    }
    {
      rewrite cadence_get_put_slot_state_neq by exact Hneq.
      reflexivity.
    }
  Qed.

  Lemma cadence_slot_phase_after_put_path_vote_sticky
      (gap : nat) (me : Validator) (now : LocalTime)
      (updated target : SlotT)
      (slot_state : McpSlotStateT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    mss_path_vote slot_state =
      mss_path_vote (get_slot_state updated st) ->
    slot_phase_step
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now updated (put_slot_state updated slot_state st) =
      (outputs, st', sent) ->
    mss_path_vote (get_slot_state target st) <> PathVoteNone ->
    mss_path_vote (get_slot_state target st') =
    mss_path_vote (get_slot_state target st).
  Proof.
    intros Hslot Hphase Hvoted.
    pose proof
      (cadence_put_slot_state_path_vote_preserved
        target updated slot_state st Hslot) as Hput.
    rewrite
      (cadence_slot_phase_step_any_path_vote_sticky
        gap me now updated target (put_slot_state updated slot_state st)
        (st':=st') (outputs:=outputs) (sent:=sent) Hphase) by
      (rewrite Hput; exact Hvoted).
    exact Hput.
  Qed.

  Lemma cadence_honest_net_handler_path_vote_sticky
      (gap : nat) (now : LocalTime) (me src : Validator)
      (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (target : SlotT) :
    honest_net_handler
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    mss_path_vote (get_slot_state target st) <> PathVoteNone ->
    mss_path_vote (get_slot_state target st') =
    mss_path_vote (get_slot_state target st).
  Proof.
    intros Hhandler Hvoted.
    unfold honest_net_handler in Hhandler.
    destruct msg as
      [chunk | vote | s mb | vote | s entries cert | vote | vote |
       s entries cert | s mb cert].
    {
      destruct (valid_chunk_message chunk).
      {
        case_bool_decide.
        {
          inversion Hhandler; subst st' outputs sent; clear Hhandler.
          eapply cadence_put_slot_state_path_vote_sticky.
          {
            exact Hvoted.
          }
          {
            intros Heq.
            subst target.
            apply cadence_record_chunk_path_vote.
          }
        }
        {
          inversion Hhandler; reflexivity.
        }
      }
      {
        inversion Hhandler; reflexivity.
      }
    }
    {
      case_bool_decide.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then slot_state0
          else record_vote vote slot_state0).
        fold slot_state0 in Hhandler.
        fold slot_state in Hhandler.
        assert (Hslot_path :
          mss_path_vote slot_state = mss_path_vote slot_state0).
        {
          unfold slot_state.
          destruct (vote_seen vote (mss_votes slot_state0));
            [reflexivity | apply cadence_record_vote_path_vote].
        }
        destruct
          (cadence_try_fast_metablock
            (vote_message_slot vote) (mss_votes slot_state))
          as [fast_mb |] eqn:Hfast.
        {
          case_bool_decide.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                validators gap recover_proposals
                cadence_validator_sign_commit_entries
                cadence_valid_fast_metablock cadence_valid_mvba_input
                cadence_try_fallback_metablock
                me now (vote_message_slot vote) fast_mb slot_state)
              as [[slot_state' fast_outputs] fast_sent] eqn:Hprocess.
            inversion Hhandler; subst st' outputs sent; clear Hhandler.
            eapply cadence_put_slot_state_path_vote_sticky.
            {
              exact Hvoted.
            }
            {
              intros Heq.
              subst target.
              assert (Hslot_voted :
                mss_path_vote slot_state <> PathVoteNone).
              {
                rewrite Hslot_path.
                unfold slot_state0.
                exact Hvoted.
              }
              rewrite
                (cadence_process_fast_metablock_and_due_mvba_path_vote_sticky
                  gap me now (vote_message_slot vote) fast_mb slot_state
                  (st':=slot_state') (outputs:=fast_outputs)
                  (sent:=fast_sent) Hprocess Hslot_voted).
              rewrite Hslot_path.
              reflexivity.
            }
          }
          {
            destruct
              (slot_phase_step
                validators gap
                fallback_reencoded_chunk fallback_reencoded_merkle_proof
                decrypt_share fallback_decoded_root
                cadence_validator_sign_entry
                cadence_validator_sign_fallback_entry
                cadence_validator_sign_fallback_slot
                cadence_valid_fast_metablock cadence_valid_mvba_input
                cadence_try_fallback_metablock
                me now (vote_message_slot vote)
                (put_slot_state (vote_message_slot vote) slot_state st))
              as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
            inversion Hhandler; subst st' outputs sent; clear Hhandler.
            eapply (cadence_slot_phase_after_put_path_vote_sticky gap).
            {
              exact Hslot_path.
            }
            {
              exact Hphase.
            }
            {
              exact Hvoted.
            }
          }
        }
        {
          destruct
            (slot_phase_step
              validators gap
              fallback_reencoded_chunk fallback_reencoded_merkle_proof
              decrypt_share fallback_decoded_root
              cadence_validator_sign_entry
              cadence_validator_sign_fallback_entry
              cadence_validator_sign_fallback_slot
              cadence_valid_fast_metablock cadence_valid_mvba_input
              cadence_try_fallback_metablock
              me now (vote_message_slot vote)
              (put_slot_state (vote_message_slot vote) slot_state st))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          inversion Hhandler; subst st' outputs sent; clear Hhandler.
          eapply (cadence_slot_phase_after_put_path_vote_sticky gap);
            eauto.
        }
      }
      {
        inversion Hhandler; reflexivity.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (process_fast_metablock_and_due_mvba
            validators gap recover_proposals
            cadence_validator_sign_commit_entries
            cadence_valid_fast_metablock cadence_valid_mvba_input
            cadence_try_fallback_metablock
            me now s mb (get_slot_state s st))
          as [[slot_state' fast_outputs] fast_sent] eqn:Hprocess.
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        eapply cadence_put_slot_state_path_vote_sticky.
        {
          exact Hvoted.
        }
        {
          intros Heq.
          subst target.
          eapply (cadence_process_fast_metablock_and_due_mvba_path_vote_sticky gap);
            eauto.
        }
      }
      {
        inversion Hhandler; reflexivity.
      }
    }
    {
      case_bool_decide.
      {
        set (slot_state0 := get_slot_state (commit_vote_slot vote) st).
        set (slot_state := record_commit_vote vote slot_state0).
        fold slot_state0 in Hhandler.
        fold slot_state in Hhandler.
        assert (Hslot_path :
          mss_path_vote slot_state = mss_path_vote slot_state0).
        {
          apply cadence_record_commit_vote_path_vote.
        }
        destruct
          (cadence_try_fast_commit_certificate
            (commit_vote_slot vote) (commit_vote_entries vote)
            (mss_commit_votes slot_state)) as [commit_cert |] eqn:Hcert.
        {
          case_bool_decide.
          {
            set (base := put_slot_state (commit_vote_slot vote) slot_state st).
            set (commit_mb :=
              mkMetaBlock (commit_vote_slot vote)
                (List.map
                  (fun entry =>
                    (entry_proposer entry,
                     EvidenceFastQC entry (@nil SignedEntryT)))
                  (commit_vote_entries vote)) None).
            destruct (emit_commit_outputs recover_proposals
              (commit_vote_slot vote) commit_mb base)
              as [commit_outputs commit_state] eqn:Hemit.
            inversion Hhandler; subst st' outputs sent; clear Hhandler.
            rewrite cadence_update_slot_finalized_path_vote.
            change
              (mss_path_vote (get_slot_state target base) =
               mss_path_vote (get_slot_state target st)).
            subst base.
            eapply cadence_put_slot_state_path_vote_preserved.
            exact Hslot_path.
          }
          {
            inversion Hhandler; subst st' outputs sent; clear Hhandler.
            eapply cadence_put_slot_state_path_vote_preserved.
            exact Hslot_path.
          }
        }
        {
          inversion Hhandler; subst st' outputs sent; clear Hhandler.
          eapply cadence_put_slot_state_path_vote_preserved.
          exact Hslot_path.
        }
      }
      {
        inversion Hhandler; reflexivity.
      }
    }
    {
      case_bool_decide.
      {
        set (commit_mb :=
          mkMetaBlock s
            (List.map
              (fun entry =>
                (entry_proposer entry,
                 EvidenceFastQC entry (@nil SignedEntryT)))
              entries) None).
        destruct (emit_commit_outputs recover_proposals s commit_mb st)
          as [commit_outputs commit_state] eqn:Hemit.
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        rewrite cadence_update_slot_finalized_path_vote.
        change
          (mss_path_vote (get_slot_state target st) =
           mss_path_vote (get_slot_state target st)).
        reflexivity.
      }
      {
        inversion Hhandler; reflexivity.
      }
    }
    {
      case_bool_decide.
      {
        set (slot_state0 := get_slot_state (fallback_vote_slot vote) st).
        set (slot_state := record_fallback_vote vote slot_state0).
        fold slot_state0 in Hhandler.
        fold slot_state in Hhandler.
        assert (Hslot_path :
          mss_path_vote slot_state = mss_path_vote slot_state0).
        {
          apply cadence_record_fallback_vote_path_vote.
        }
        destruct
          (slot_phase_step
            validators gap
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share fallback_decoded_root
            cadence_validator_sign_entry cadence_validator_sign_fallback_entry
            cadence_validator_sign_fallback_slot
            cadence_valid_fast_metablock cadence_valid_mvba_input
            cadence_try_fallback_metablock
            me now (fallback_vote_slot vote)
            (put_slot_state (fallback_vote_slot vote) slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        eapply (cadence_slot_phase_after_put_path_vote_sticky gap); eauto.
      }
      {
        inversion Hhandler; reflexivity.
      }
    }
    {
      case_bool_decide.
      {
        set (slot_state0 := get_slot_state (fallback_commit_vote_slot vote) st).
        set (slot_state := record_fallback_commit_vote vote slot_state0).
        fold slot_state0 in Hhandler.
        fold slot_state in Hhandler.
        assert (Hslot_path :
          mss_path_vote slot_state = mss_path_vote slot_state0).
        {
          apply cadence_record_fallback_commit_vote_path_vote.
        }
        destruct
          (try_fallback_commit_certificate
            validators cadence_validator_sign_fallback_entry
            cadence_validator_sign_commit_entries
            (fallback_commit_vote_slot vote)
            (fallback_commit_vote_entries vote)
            (mss_fallback_commit_votes slot_state))
          as [commit_cert |] eqn:Hcert.
        {
          destruct
            (fallback_commit_certificate_valid
              validators cadence_validator_sign_fallback_entry
              cadence_validator_sign_commit_entries
              (fallback_commit_vote_slot vote)
              (fallback_commit_vote_entries vote) commit_cert) eqn:Hvalid.
          {
            set (base :=
              put_slot_state (fallback_commit_vote_slot vote) slot_state st).
            set (commit_mb :=
              mkMetaBlock (fallback_commit_vote_slot vote)
                (List.map
                  (fun entry =>
                    (entry_proposer entry,
                     EvidenceFallbackQC entry (@nil SignedEntryT)))
                  (fallback_commit_vote_entries vote)) (Some [])).
            destruct (emit_commit_outputs recover_proposals
              (fallback_commit_vote_slot vote) commit_mb base)
              as [commit_outputs commit_state] eqn:Hemit.
            inversion Hhandler; subst st' outputs sent; clear Hhandler.
            rewrite cadence_update_slot_finalized_path_vote.
            change
              (mss_path_vote (get_slot_state target base) =
               mss_path_vote (get_slot_state target st)).
            subst base.
            eapply cadence_put_slot_state_path_vote_preserved.
            exact Hslot_path.
          }
          {
            inversion Hhandler; subst st' outputs sent; clear Hhandler.
            eapply cadence_put_slot_state_path_vote_preserved.
            exact Hslot_path.
          }
        }
        {
          inversion Hhandler; subst st' outputs sent; clear Hhandler.
          eapply cadence_put_slot_state_path_vote_preserved.
          exact Hslot_path.
        }
      }
      {
        inversion Hhandler; reflexivity.
      }
    }
    {
      case_bool_decide.
      {
        set (commit_mb :=
          mkMetaBlock s
            (List.map
              (fun entry =>
                (entry_proposer entry,
                 EvidenceFallbackQC entry (@nil SignedEntryT))) entries)
            (Some [])).
        destruct (emit_commit_outputs recover_proposals s commit_mb st)
          as [commit_outputs commit_state] eqn:Hemit.
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        rewrite cadence_update_slot_finalized_path_vote.
        change
          (mss_path_vote (get_slot_state target st) =
           mss_path_vote (get_slot_state target st)).
        reflexivity.
      }
      {
        inversion Hhandler; reflexivity.
      }
    }
    {
      inversion Hhandler; reflexivity.
    }
  Qed.

  Lemma cadence_combined_honest_net_handler_path_vote_sticky
      (now : LocalTime) (me src : Validator) (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (target : SlotT) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    mss_path_vote (get_slot_state target (cls_chorus st)) <> PathVoteNone ->
    mss_path_vote (get_slot_state target (cls_chorus st')) =
    mss_path_vote (get_slot_state target (cls_chorus st)).
  Proof.
    intros Hhandler Hvoted.
    destruct msg as [chorus_msg | acs_msg].
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (match chorus_msg with
         | MMsgFastCommitQC s _ _ | MMsgFallbackCommitQC s _ _ =>
             active_participating s (cls_chorus st)
         | _ => true
         end) eqn:Hactive.
      {
        destruct
          (honest_net_handler
            validators network_delta
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share recover_proposals fallback_decoded_root
            cadence_validator_sign_entry
            cadence_validator_sign_fallback_entry
            cadence_validator_sign_fallback_slot
            cadence_validator_sign_commit_entries
            valid_chunk_message valid_vote_message cadence_valid_fast_metablock
            cadence_valid_commit_vote cadence_valid_fast_commit_certificate
            valid_fallback_vote cadence_valid_mvba_input
            cadence_try_fast_metablock cadence_try_fast_commit_certificate
            cadence_try_fallback_metablock
            now me src chorus_msg (cls_chorus st))
          as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
        destruct
          (cadence_finish_chorus_step
            validators conductor_config acs_decision_delay
            me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
          as [[[finished_outputs finished_state] routed_sent] routed_commands]
          eqn:Hfinish.
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        rewrite
          (cadence_finish_chorus_step_chorus
            (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
            (chorus:=chorus') (conductor:=cls_conductor st)
            (acs:=cls_acs st) (outputs:=finished_outputs)
            (st':=finished_state) (sent:=routed_sent)
            (commands:=routed_commands)
            Hfinish).
        exact
          (cadence_honest_net_handler_path_vote_sticky
            network_delta now me src chorus_msg (cls_chorus st)
            (st':=chorus') (outputs:=mcp_outputs) (sent:=mcp_sent)
            target Hmcp Hvoted).
      }
      {
        inversion Hhandler; reflexivity.
      }
    }
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
          (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] commands] eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      rewrite
        (cadence_finish_acs_step_chorus
          now acs_outputs (cls_chorus st) (cls_conductor st) acs'
          (outputs:=finished_outputs) (st':=finished_state)
          (commands:=commands) Hfinish).
      reflexivity.
    }
  Qed.

  Lemma cadence_combined_honest_input_handler_path_vote_sticky
      (me : Validator) (inp : CadenceInputT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (target : SlotT) :
    cadence_honest_input_handler
      validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      me inp st = (outputs, st', sent) ->
    mss_path_vote (get_slot_state target (cls_chorus st)) <> PathVoteNone ->
    mss_path_vote (get_slot_state target (cls_chorus st')) =
    mss_path_vote (get_slot_state target (cls_chorus st)).
  Proof.
    intros Hhandler Hvoted.
    destruct inp as [proposal | now s mb cert].
    {
      cbn [cadence_honest_input_handler] in Hhandler.
      destruct
        (honest_input_handler
          validators cadence_validator_sign_fallback_entry
          cadence_validator_sign_commit_entries
          cadence_valid_mvba_input valid_mvba_certificate
          me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      cbn.
      eapply cadence_honest_input_handler_path_vote_sticky; eauto.
    }
    {
      cbn [cadence_honest_input_handler] in Hhandler.
      destruct
        (honest_input_handler
          validators cadence_validator_sign_fallback_entry
          cadence_validator_sign_commit_entries
          cadence_valid_mvba_input valid_mvba_certificate
          me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      rewrite
        (cadence_finish_chorus_step_chorus
          (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
          (chorus:=chorus') (conductor:=cls_conductor st)
          (acs:=cls_acs st) (outputs:=finished_outputs)
          (st':=finished_state) (sent:=routed_sent)
          (commands:=routed_commands)
          Hfinish).
      eapply cadence_honest_input_handler_path_vote_sticky; eauto.
    }
  Qed.

  Lemma cadence_combined_honest_startup_handler_path_vote_preserved
      (me : Validator) (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT))
      (target : SlotT) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, commands) ->
    mss_path_vote (get_slot_state target (cls_chorus st')) =
    mss_path_vote (get_slot_state target (cls_chorus st)).
  Proof.
    intros Hhandler.
    unfold cadence_honest_startup_handler in Hhandler.
    destruct (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'] eqn:Hstartup.
    remember
      (cadence_route_conductor_outputs
        validators conductor_config acs_decision_delay
        me 0 conductor_outputs conductor' (cls_acs st))
      as routed eqn:Hrouted in Hhandler.
    inversion Hhandler.
    reflexivity.
  Qed.

  Lemma cadence_combined_honest_timer_handler_path_vote_sticky
      (now : LocalTime) (me : Validator) (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT))
      (target : SlotT) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, commands) ->
    mss_path_vote (get_slot_state target (cls_chorus st)) <> PathVoteNone ->
    mss_path_vote (get_slot_state target (cls_chorus st')) =
    mss_path_vote (get_slot_state target (cls_chorus st)).
  Proof.
    intros Hhandler Hvoted.
    destruct tm as [chorus_timer | open_slot | window].
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (honest_timer_handler
          validators network_delta phase_gap
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_proposal_root cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock
          now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent commands; clear Hhandler.
      rewrite
        (cadence_finish_chorus_step_chorus
          (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
          (chorus:=chorus') (conductor:=cls_conductor st)
          (acs:=cls_acs st) (outputs:=finished_outputs)
          (st':=finished_state) (sent:=routed_sent)
          (commands:=routed_commands)
          Hfinish).
      eapply cadence_honest_timer_handler_path_vote_sticky; eauto.
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (cadence_open_scheduled_prefix
          network_delta phase_gap clock_epsilon conductor_config
          me (slot_number open_slot)
          (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hopen.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent commands; clear Hhandler.
      rewrite
        (cadence_finish_chorus_step_chorus
          (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
          (chorus:=chorus') (conductor:=cls_conductor st)
          (acs:=cls_acs st) (outputs:=finished_outputs)
          (st':=finished_state) (sent:=routed_sent)
          (commands:=routed_commands)
          Hfinish).
      rewrite
        (cadence_open_scheduled_prefix_slot_state
          me (slot_number open_slot)
          (acs_scheduled_slots (cls_conductor st)) target
          (cls_chorus st) (st':=chorus') (outputs:=mcp_outputs)
          (sent:=mcp_sent) (commands:=mcp_commands) Hopen).
      reflexivity.
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (cadence_acs_handle_decide_timer validators window (cls_acs st))
        as [acs_outputs acs'] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
          (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] routed_commands] eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent commands; clear Hhandler.
      rewrite
        (cadence_finish_acs_step_chorus
          now acs_outputs (cls_chorus st) (cls_conductor st) acs'
          (outputs:=finished_outputs) (st':=finished_state)
          (commands:=routed_commands) Hfinish).
      reflexivity.
    }
  Qed.

  Lemma cadence_concrete_honest_net_handler_path_vote_sticky
      (now : LocalTime) (me src : Validator) (msg : CadenceMessageT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (target : SlotT) :
    @net_handlers CadenceConcreteTimedParamsT
      now me src msg (CadenceHonestNodeState st) = (outputs, d, sent) ->
    mss_path_vote (get_slot_state target (cls_chorus st)) <> PathVoteNone ->
    exists st',
      d = CadenceHonestNodeState st' /\
      mss_path_vote (get_slot_state target (cls_chorus st')) =
      mss_path_vote (get_slot_state target (cls_chorus st)).
  Proof.
    intros Hhandler Hvoted.
    cbn in Hhandler.
    unfold cadence_net_handler in Hhandler.
    destruct
      (cadence_honest_net_handler
        validators network_delta
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        cadence_validator_sign_entry cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_validator_sign_commit_entries
        valid_chunk_message valid_vote_message cadence_valid_fast_metablock
        cadence_valid_commit_vote cadence_valid_fast_commit_certificate
        valid_fallback_vote cadence_valid_mvba_input
        cadence_try_fast_metablock cadence_try_fast_commit_certificate
        cadence_try_fallback_metablock conductor_config acs_decision_delay
        now me src msg st)
      as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst d outputs sent.
    exists honest_state'.
    split.
    {
      reflexivity.
    }
    {
      eapply cadence_combined_honest_net_handler_path_vote_sticky; eauto.
    }
  Qed.

  Lemma cadence_concrete_honest_input_handler_path_vote_sticky
      (me : Validator) (inp : CadenceInputT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (target : SlotT) :
    @input_handlers CadenceConcreteTimedParamsT
      me inp (CadenceHonestNodeState st) = (outputs, d, sent) ->
    mss_path_vote (get_slot_state target (cls_chorus st)) <> PathVoteNone ->
    exists st',
      d = CadenceHonestNodeState st' /\
      mss_path_vote (get_slot_state target (cls_chorus st')) =
      mss_path_vote (get_slot_state target (cls_chorus st)).
  Proof.
    intros Hhandler Hvoted.
    cbn in Hhandler.
    unfold cadence_input_handler in Hhandler.
    destruct
      (cadence_honest_input_handler
        validators cadence_validator_sign_fallback_entry
        cadence_validator_sign_commit_entries
        cadence_valid_mvba_input valid_mvba_certificate
        conductor_config acs_decision_delay me inp st)
      as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst d outputs sent.
    exists honest_state'.
    split.
    {
      reflexivity.
    }
    {
      eapply cadence_combined_honest_input_handler_path_vote_sticky; eauto.
    }
  Qed.

  Lemma cadence_concrete_honest_startup_handler_path_vote_sticky
      (me : Validator) (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT))
      (target : SlotT) :
    @startup_handler CadenceConcreteTimedParamsT
      me (CadenceHonestNodeState st) = (outputs, d, sent, commands) ->
    exists st',
      d = CadenceHonestNodeState st' /\
      mss_path_vote (get_slot_state target (cls_chorus st')) =
      mss_path_vote (get_slot_state target (cls_chorus st)).
  Proof.
    intros Hhandler.
    cbn [cadence_startup_handler cadence_honest_startup_handler] in Hhandler.
    inversion Hhandler; subst d outputs sent commands.
    eexists.
    split; reflexivity.
  Qed.

  Lemma cadence_concrete_honest_timer_handler_path_vote_sticky
      (now : LocalTime) (me : Validator) (tm : CadenceTimerT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT))
      (target : SlotT) :
    @handle_timer CadenceConcreteTimedParamsT
      now me tm (CadenceHonestNodeState st) = (outputs, d, sent, commands) ->
    mss_path_vote (get_slot_state target (cls_chorus st)) <> PathVoteNone ->
    exists st',
      d = CadenceHonestNodeState st' /\
      mss_path_vote (get_slot_state target (cls_chorus st')) =
      mss_path_vote (get_slot_state target (cls_chorus st)).
  Proof.
    intros Hhandler Hvoted.
    cbn in Hhandler.
    unfold cadence_timer_handler in Hhandler.
    destruct
      (cadence_honest_timer_handler
        validators network_delta phase_gap clock_epsilon
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root
        cadence_validator_sign_proposal_root cadence_validator_sign_entry
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock conductor_config acs_decision_delay
        now me tm st)
      as [[[honest_outputs honest_state'] honest_sent] honest_commands]
      eqn:Hhonest.
    inversion Hhandler; subst d outputs sent commands.
    exists honest_state'.
    split.
    {
      reflexivity.
    }
    {
      eapply cadence_combined_honest_timer_handler_path_vote_sticky; eauto.
    }
  Qed.

  Lemma cadence_timed_step_honest_path_vote_sticky
      (net net' : CadenceConcreteNetworkT) (ev : CadenceConcreteEventT)
      (v : Validator) (target : SlotT) (st : CadenceLocalStateT) :
    @timed_step CadenceConcreteTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    mss_path_vote (get_slot_state target (cls_chorus st)) <> PathVoteNone ->
    exists st',
      tn_state net' v = CadenceHonestNodeState st' /\
      mss_path_vote (get_slot_state target (cls_chorus st')) =
      mss_path_vote (get_slot_state target (cls_chorus st)).
  Proof.
    intros Hstep Hstate Hvoted.
    destruct Hstep as
      [ net0 event_time pre post packet outputs d sent new_packets
        next_id' Htime Hqueue Hstarted Hhandler Htag
      | net0 event_time node inp outputs d sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_empty Htag
      | net0 event_time node inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htimers Htag
      | net0 event_time node outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent
        timer_commands new_packets next_id' Htime Htimers Hstarted
        Hdeadline Hhandler Htag
      | net0 event_time pre post packet Htime Hqueue
      | net0 event_time Htime ];
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst packet)) as [-> | Hneq].
      {
        rewrite Hstate in Hhandler.
        destruct
          (cadence_concrete_honest_net_handler_path_vote_sticky
            (local_time (tp_dst packet) event_time)
            (tp_dst packet) (tp_src packet) (tp_body packet) st
            (d:=d) (outputs:=outputs) (sent:=sent)
            target Hhandler Hvoted)
          as [st' [Hd Hvote]].
        exists st'.
        split.
        {
          rewrite update_node_state_eq, Hd.
          reflexivity.
        }
        {
          exact Hvote.
        }
      }
      {
        exists st.
        split.
        {
          rewrite update_node_state_neq by exact Hneq.
          exact Hstate.
        }
        {
          reflexivity.
        }
      }
    }
    all: try
      (destruct (decide (v = node)) as [-> | Hneq];
       [ rewrite Hstate in Hhandler
       | exists st; split;
         [ rewrite update_node_state_neq by exact Hneq; exact Hstate
         | reflexivity ] ]).
    {
      destruct
        (cadence_concrete_honest_input_handler_path_vote_sticky
          node inp st (d:=d) (outputs:=outputs) (sent:=sent)
          target Hhandler Hvoted)
        as [st' [Hd Hvote]].
      exists st'.
      split.
      {
        rewrite update_node_state_eq, Hd.
        reflexivity.
      }
      {
        exact Hvote.
      }
    }
    {
      destruct
        (cadence_concrete_honest_input_handler_path_vote_sticky
          node inp st (d:=d) (outputs:=outputs) (sent:=sent)
          target Hhandler Hvoted)
        as [st' [Hd Hvote]].
      exists st'.
      split.
      {
        rewrite update_node_state_eq, Hd.
        reflexivity.
      }
      {
        exact Hvote.
      }
    }
    {
      destruct
        (cadence_concrete_honest_startup_handler_path_vote_sticky
          (me:=node) (st:=st) (d:=d) (outputs:=outputs) (sent:=sent)
          (commands:=timer_commands) target Hhandler)
        as [st' [Hd Hvote]].
      exists st'.
      split.
      {
        rewrite update_node_state_eq, Hd.
        reflexivity.
      }
      {
        exact Hvote.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [-> | Hneq].
      {
        rewrite Hstate in Hhandler.
        destruct
          (cadence_concrete_honest_timer_handler_path_vote_sticky
            (local_time (st_owner scheduled) event_time)
            (st_owner scheduled) (st_timer scheduled) st
            (d:=d) (outputs:=outputs) (sent:=sent)
            (commands:=timer_commands) target Hhandler Hvoted)
          as [st' [Hd Hvote]].
        exists st'.
        split.
        {
          rewrite update_node_state_eq, Hd.
          reflexivity.
        }
        {
          exact Hvote.
        }
      }
      {
        exists st.
        split.
        {
          rewrite update_node_state_neq by exact Hneq.
          exact Hstate.
        }
        {
          reflexivity.
        }
      }
    }
    all: exists st; split; [exact Hstate | reflexivity].
  Qed.

  Lemma cadence_timed_step_star_honest_path_vote_sticky
      (net net' : CadenceConcreteNetworkT) (tr : list CadenceConcreteEventT)
      (v : Validator) (target : SlotT) (st : CadenceLocalStateT) :
    @timed_step_star CadenceConcreteTimedParamsT net net' tr ->
    tn_state net v = CadenceHonestNodeState st ->
    mss_path_vote (get_slot_state target (cls_chorus st)) <> PathVoteNone ->
    exists st',
      tn_state net' v = CadenceHonestNodeState st' /\
      mss_path_vote (get_slot_state target (cls_chorus st')) =
      mss_path_vote (get_slot_state target (cls_chorus st)).
  Proof.
    intros Hsteps.
    revert st.
    induction Hsteps as [net0 | net1 net2 net3 ev rest Hstep Hrest IH];
      intros st Hstate Hvoted.
    {
      exists st.
      split; [exact Hstate | reflexivity].
    }
    {
      destruct
        (cadence_timed_step_honest_path_vote_sticky
          (net:=net1) (net':=net2) (ev:=ev)
          v target (st:=st) Hstep Hstate Hvoted)
        as [st2 [Hstate2 Hvote2]].
      assert
        (Hvoted2 :
          mss_path_vote (get_slot_state target (cls_chorus st2)) <>
          PathVoteNone).
      {
        rewrite Hvote2.
        exact Hvoted.
      }
      destruct (IH st2 Hstate2 Hvoted2) as [st' [Hstate' Hvote']].
      exists st'.
      split.
      {
        exact Hstate'.
      }
      {
        rewrite Hvote', Hvote2.
        reflexivity.
      }
    }
  Qed.

  Lemma cadence_process_fast_metablock_sent_commit_sets_fast_path
      (me dst : Validator) (s : SlotT) (mb : MetaBlockT)
      (st st' : McpSlotStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : CommitVoteRecordT) :
    process_fast_metablock
      validators recover_proposals cadence_validator_sign_commit_entries
      me s mb st = (st', outputs, sent) ->
    In (dst, MMsgCommitVote vote) sent ->
    mss_path_vote st' = PathVoteFast /\
    commit_vote_slot vote = s /\
    commit_vote_voter vote = me.
  Proof.
    intros Hstep Hin.
    unfold process_fast_metablock in Hstep.
    cbn in Hstep.
    destruct (bool_decide (mss_fast_block_sent st = false)); cbn in Hstep.
    2: {
      inversion Hstep; subst.
      contradiction.
    }
    destruct (bool_decide (mss_path_vote st = PathVoteNone)); cbn in Hstep.
    2: {
      inversion Hstep; subst.
      unfold broadcast in Hin.
      apply List.in_map_iff in Hin.
      destruct Hin as [receiver [Heq _]].
      inversion Heq.
    }
    inversion Hstep; subst; clear Hstep.
    apply List.in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    {
      unfold broadcast in Hin.
      apply List.in_map_iff in Hin.
      destruct Hin as [receiver [Heq _]].
      inversion Heq.
    }
    {
      unfold broadcast in Hin.
      apply List.in_map_iff in Hin.
      destruct Hin as [receiver [Heq _]].
      inversion Heq; subst.
      repeat split; reflexivity.
    }
  Qed.

  Lemma cadence_process_fast_metablock_sent_commit_facts
      (me dst : Validator) (s : SlotT) (mb : MetaBlockT)
      (st st' : McpSlotStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : CommitVoteRecordT) :
    process_fast_metablock
      validators recover_proposals cadence_validator_sign_commit_entries
      me s mb st = (st', outputs, sent) ->
    In (dst, MMsgCommitVote vote) sent ->
    mss_path_vote st = PathVoteNone /\
    mss_path_vote st' = PathVoteFast /\
    commit_vote_slot vote = s /\
    commit_vote_voter vote = me /\
    commit_vote_entries vote = metablock_entries mb /\
    In (dst, MMsgFastBlock s mb) sent.
  Proof.
    intros Hstep Hin.
    unfold process_fast_metablock in Hstep.
    cbn in Hstep.
    destruct (bool_decide (mss_fast_block_sent st = false)); cbn in Hstep.
    2: {
      inversion Hstep; subst.
      contradiction.
    }
    destruct (bool_decide (mss_path_vote st = PathVoteNone)) eqn:Hpath;
      cbn in Hstep.
    2: {
      inversion Hstep; subst.
      unfold broadcast in Hin.
      apply List.in_map_iff in Hin.
      destruct Hin as [receiver [Heq _]].
      inversion Heq.
    }
    pose proof (bool_decide_eq_true_1 _ Hpath) as Hpath_none.
    inversion Hstep; subst; clear Hstep.
    apply List.in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    {
      unfold broadcast in Hin.
      apply List.in_map_iff in Hin.
      destruct Hin as [receiver [Heq _]].
      inversion Heq.
    }
    {
      unfold broadcast in Hin.
      apply List.in_map_iff in Hin.
      destruct Hin as [receiver [Heq Hreceiver]].
      inversion Heq; subst.
      repeat split; try assumption; try reflexivity.
      apply List.in_or_app.
      left.
      unfold broadcast.
      apply List.in_map_iff.
      exists dst.
      split; [reflexivity | exact Hreceiver].
    }
  Qed.

  Lemma cadence_process_fast_metablock_and_due_mvba_sent_commit_sets_fast_path
      (gap : nat) (me dst : Validator) (now : LocalTime)
      (s : SlotT) (mb : MetaBlockT)
      (st st' : McpSlotStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : CommitVoteRecordT) :
    process_fast_metablock_and_due_mvba
      validators gap recover_proposals
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s mb st = (st', outputs, sent) ->
    In (dst, MMsgCommitVote vote) sent ->
    mss_path_vote st' = PathVoteFast /\
    commit_vote_slot vote = s /\
    commit_vote_voter vote = me.
  Proof.
    intros Hstep Hin.
    unfold process_fast_metablock_and_due_mvba in Hstep.
    destruct
      (process_fast_metablock
        validators recover_proposals cadence_validator_sign_commit_entries
        me s mb st)
      as [[st_after_fast outputs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
        gap cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock now s st_after_fast)
      as [st_after_mvba outputs_mvba] eqn:Hmvba.
    inversion Hstep; subst st' outputs sent.
    destruct
      (cadence_process_fast_metablock_sent_commit_sets_fast_path
        me dst s mb st
        (st':=st_after_fast) (outputs:=outputs_fast) (sent:=sent_fast)
        vote
        Hfast Hin)
      as [Hpath [Hslot Hvoter]].
    split.
    {
      rewrite
        (cadence_slot_mvba_phase_path_vote_preserved
          gap now s st_after_fast
          (st':=st_after_mvba) (outputs:=outputs_mvba) Hmvba).
      exact Hpath.
    }
    {
      split; assumption.
    }
  Qed.

  Lemma cadence_process_fast_metablock_and_due_mvba_sent_commit_facts
      (gap : nat) (me dst : Validator) (now : LocalTime)
      (s : SlotT) (mb : MetaBlockT)
      (st st' : McpSlotStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : CommitVoteRecordT) :
    process_fast_metablock_and_due_mvba
      validators gap recover_proposals
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s mb st = (st', outputs, sent) ->
    In (dst, MMsgCommitVote vote) sent ->
    mss_path_vote st = PathVoteNone /\
    mss_path_vote st' = PathVoteFast /\
    commit_vote_slot vote = s /\
    commit_vote_voter vote = me /\
    commit_vote_entries vote = metablock_entries mb /\
    In (dst, MMsgFastBlock s mb) sent.
  Proof.
    intros Hstep Hin.
    unfold process_fast_metablock_and_due_mvba in Hstep.
    destruct
      (process_fast_metablock
        validators recover_proposals cadence_validator_sign_commit_entries
        me s mb st)
      as [[st_after_fast outputs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
        gap cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock now s st_after_fast)
      as [st_after_mvba outputs_mvba] eqn:Hmvba.
    inversion Hstep; subst st' outputs sent.
    destruct
      (cadence_process_fast_metablock_sent_commit_facts
        me dst s mb st
        (st':=st_after_fast) (outputs:=outputs_fast) (sent:=sent_fast)
        vote Hfast Hin)
      as [Hbefore [Hafter [Hslot [Hvoter [Hentries Hfast_block]]]]].
    repeat split; try assumption.
    rewrite
      (cadence_slot_mvba_phase_path_vote_preserved
        gap now s st_after_fast
        (st':=st_after_mvba) (outputs:=outputs_mvba) Hmvba).
    exact Hafter.
  Qed.

  Lemma cadence_slot_fallback_phase_sent_vote_sets_fallback_path
      (gap : nat) (me dst : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpSlotStateT)
      (sent : list (Validator * McpMessageT))
      (vote : FallbackVoteMessageT) :
    slot_fallback_phase_step
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      me now s st = (st', sent) ->
    In (dst, MMsgFallbackVote vote) sent ->
    mss_path_vote st' = PathVoteFallback.
  Proof.
    intros Hstep Hin.
    unfold slot_fallback_phase_step in Hstep.
    destruct
      (bool_decide
        (slot_deadline s + gap <= now /\
         mss_path_vote st = PathVoteNone /\
         vote_quorum_reached validators (mss_votes st) = true));
      cbn in Hstep.
    2: {
      inversion Hstep; subst.
      contradiction.
    }
    destruct
      (fallback_vote_and_messages_for
        validators fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot me s st)
      as [fallback_vote sent_chunks] eqn:Hfallback.
    inversion Hstep; subst st' sent.
    reflexivity.
  Qed.

  Lemma cadence_slot_vote_phase_sends_no_fallback_vote
      (me dst : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpSlotStateT)
      (sent : list (Validator * McpMessageT))
      (vote : FallbackVoteMessageT) :
    slot_vote_phase_step
      validators decrypt_share cadence_validator_sign_entry
      me now s st = (st', sent) ->
    ~ In (dst, MMsgFallbackVote vote) sent.
  Proof.
    intros Hstep Hin.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (bool_decide
        (slot_deadline s <= now /\ mss_own_vote_sent st = false));
      cbn in Hstep.
    2: {
      inversion Hstep; subst.
      contradiction.
    }
    inversion Hstep; subst st' sent.
    unfold broadcast in Hin.
    apply List.in_map_iff in Hin.
    destruct Hin as [receiver [Heq _]].
    inversion Heq.
  Qed.

  Lemma cadence_slot_phase_sent_fallback_vote_sets_path
      (gap : nat) (me dst : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : FallbackVoteMessageT) :
    slot_phase_step
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s st = (outputs, st', sent) ->
    In (dst, MMsgFallbackVote vote) sent ->
    mss_path_vote (get_slot_state s st') = PathVoteFallback.
  Proof.
    intros Hstep Hin.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st).
    2: {
      inversion Hstep; subst.
      contradiction.
    }
    destruct
      (slot_vote_phase_step
        validators decrypt_share cadence_validator_sign_entry
        me now s (get_slot_state s st))
      as [st_vote sent_vote] eqn:Hvote.
    destruct
      (slot_fallback_phase_step
        validators gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        fallback_decoded_root
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        me now s st_vote)
      as [st_fallback sent_fallback] eqn:Hfallback.
    destruct
      (slot_mvba_phase_step
        gap cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock now s st_fallback)
      as [st_mvba outputs_mvba] eqn:Hmvba.
    inversion Hstep; subst st' outputs sent; clear Hstep.
    rewrite cadence_get_put_slot_state_eq.
    apply List.in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    {
      exfalso.
      eapply cadence_slot_vote_phase_sends_no_fallback_vote; eauto.
    }
    {
      rewrite
        (cadence_slot_mvba_phase_path_vote_preserved
          gap now s st_fallback
          (st':=st_mvba) (outputs:=outputs_mvba) Hmvba).
      eapply cadence_slot_fallback_phase_sent_vote_sets_fallback_path;
        eauto.
    }
  Qed.

  Lemma cadence_fallback_redissemination_message_is_chunk
      (s : SlotT) (proposer : Validator) (root : Root)
      (proposer_signature : Sig)
      (dst : Validator) (msg : McpMessageT) :
    In (dst, msg)
      (fallback_redissemination_messages
        validators fallback_reencoded_chunk
        fallback_reencoded_merkle_proof
        s proposer root proposer_signature) ->
    exists chunk, msg = MMsgChunk chunk.
  Proof.
    intros Hin.
    unfold fallback_redissemination_messages in Hin.
    apply List.in_map_iff in Hin.
    destruct Hin as [receiver [Heq _]].
    inversion Heq; subst.
    eexists.
    reflexivity.
  Qed.

  Lemma cadence_fallback_signed_messages_are_chunks
      (me : Validator) (s : SlotT) (st : McpSlotStateT)
      (proposer : Validator) (evidence : Validator * @Evidence Validator Root Sig)
      (messages : list (Validator * McpMessageT)) :
    fallback_signed_evidence_and_messages_for_proposer
      validators fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      cadence_validator_sign_fallback_entry
      me s st proposer = (evidence, messages) ->
    forall dst msg,
      In (dst, msg) messages ->
      exists chunk, msg = MMsgChunk chunk.
  Proof.
    intros Hmessages dst msg Hin.
    unfold fallback_signed_evidence_and_messages_for_proposer in Hmessages.
    destruct
      (fallback_decoded_root
        me s proposer (mss_votes st) (mss_chunks st))
      as [[root proposer_signature] |] eqn:Hdecoded.
    {
      inversion Hmessages; subst evidence messages.
      eapply cadence_fallback_redissemination_message_is_chunk.
      exact Hin.
    }
    {
      inversion Hmessages; subst evidence messages.
      contradiction.
    }
  Qed.

  Lemma cadence_fallback_evidence_messages_are_chunks
      (me : Validator) (s : SlotT) (st : McpSlotStateT)
      (proposers : list Validator)
      (evidence : list (Validator * @Evidence Validator Root Sig))
      (messages : list (Validator * McpMessageT)) :
    fallback_evidence_and_messages_for_proposers
      validators fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      cadence_validator_sign_fallback_entry
      me s st proposers = (evidence, messages) ->
    forall dst msg,
      In (dst, msg) messages ->
      exists chunk, msg = MMsgChunk chunk.
  Proof.
    revert evidence messages.
    induction proposers as [|proposer rest IH];
      intros evidence messages Hmessages dst msg Hin.
    {
      inversion Hmessages; subst.
      contradiction.
    }
    {
      cbn in Hmessages.
      destruct
        (fallback_evidence_and_messages_for_proposers
          validators fallback_reencoded_chunk
          fallback_reencoded_merkle_proof fallback_decoded_root
          cadence_validator_sign_fallback_entry
          me s st rest)
        as [rest_evidence rest_messages] eqn:Hrest.
      destruct (lookup_evidence proposer (mss_evidence st))
        as [old_evidence |] eqn:Hlookup.
      {
        destruct old_evidence.
        {
          inversion Hmessages; subst evidence messages.
          eapply IH; eauto.
        }
        all:
          destruct
            (fallback_signed_evidence_and_messages_for_proposer
              validators fallback_reencoded_chunk
              fallback_reencoded_merkle_proof fallback_decoded_root
              cadence_validator_sign_fallback_entry
              me s st proposer)
            as [new_evidence new_messages] eqn:Hnew;
          inversion Hmessages; subst evidence messages;
          apply List.in_app_iff in Hin;
          destruct Hin as [Hin | Hin].
        all: try
          (eapply cadence_fallback_signed_messages_are_chunks;
           [exact Hnew | exact Hin]).
        all: eapply IH; eauto.
      }
      {
        destruct
          (fallback_signed_evidence_and_messages_for_proposer
            validators fallback_reencoded_chunk
            fallback_reencoded_merkle_proof fallback_decoded_root
            cadence_validator_sign_fallback_entry
            me s st proposer)
          as [new_evidence new_messages] eqn:Hnew.
        inversion Hmessages; subst evidence messages.
        apply List.in_app_iff in Hin.
        destruct Hin as [Hin | Hin].
        {
          eapply cadence_fallback_signed_messages_are_chunks; eauto.
        }
        {
          eapply IH; eauto.
        }
      }
    }
  Qed.

  Lemma cadence_fallback_vote_extra_messages_are_chunks
      (me : Validator) (s : SlotT) (st : McpSlotStateT)
      (vote : FallbackVoteMessageT)
      (messages : list (Validator * McpMessageT)) :
    fallback_vote_and_messages_for
      validators fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      me s st = (vote, messages) ->
    forall dst msg,
      In (dst, msg) messages ->
      exists chunk, msg = MMsgChunk chunk.
  Proof.
    intros Hfallback dst msg Hin.
    unfold fallback_vote_and_messages_for in Hfallback.
    destruct
      (fallback_evidence_and_messages_for_proposers
        validators fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        cadence_validator_sign_fallback_entry
        me s st (slot_proposers s))
      as [evidence messages'] eqn:Hevidence.
    inversion Hfallback; subst vote messages.
    eapply cadence_fallback_evidence_messages_are_chunks; eauto.
  Qed.

  Lemma cadence_slot_fallback_phase_sent_vote_facts
      (gap : nat) (me dst : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpSlotStateT)
      (sent : list (Validator * McpMessageT))
      (vote : FallbackVoteMessageT) :
    slot_fallback_phase_step
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      me now s st = (st', sent) ->
    In (dst, MMsgFallbackVote vote) sent ->
    mss_path_vote st' = PathVoteFallback /\
    fallback_vote_slot vote = s /\
    fallback_vote_voter vote = me.
  Proof.
    intros Hstep Hin.
    unfold slot_fallback_phase_step in Hstep.
    destruct
      (bool_decide
        (slot_deadline s + gap <= now /\
         mss_path_vote st = PathVoteNone /\
         vote_quorum_reached validators (mss_votes st) = true)).
    2: {
      inversion Hstep; subst.
      contradiction.
    }
    destruct
      (fallback_vote_and_messages_for
        validators fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        me s st)
      as [fallback_vote extra_messages] eqn:Hfallback.
    inversion Hstep; subst st' sent.
    apply List.in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    {
      destruct
        (cadence_fallback_vote_extra_messages_are_chunks
          me s st (vote:=fallback_vote) (messages:=extra_messages)
          Hfallback dst (MMsgFallbackVote vote) Hin)
        as [chunk Heq].
      discriminate Heq.
    }
    {
      unfold broadcast in Hin.
      apply List.in_map_iff in Hin.
      destruct Hin as [receiver [Heq _]].
      inversion Heq; subst.
      assert
        (Hfields :
          fallback_vote_slot vote = s /\
          fallback_vote_voter vote = me).
      {
        unfold fallback_vote_and_messages_for in Hfallback.
        destruct
          (fallback_evidence_and_messages_for_proposers
            validators fallback_reencoded_chunk
            fallback_reencoded_merkle_proof fallback_decoded_root
            cadence_validator_sign_fallback_entry
            me s st (slot_proposers s)).
        inversion Hfallback; subst.
        split; reflexivity.
      }
      destruct Hfields as [Hslot Hvoter].
      repeat split; assumption || reflexivity.
    }
  Qed.

  Lemma cadence_slot_phase_sent_fallback_vote_facts
      (gap : nat) (me dst : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : FallbackVoteMessageT) :
    slot_phase_step
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s st = (outputs, st', sent) ->
    In (dst, MMsgFallbackVote vote) sent ->
    mss_path_vote (get_slot_state (fallback_vote_slot vote) st') =
      PathVoteFallback /\
    fallback_vote_slot vote = s /\
    fallback_vote_voter vote = me.
  Proof.
    intros Hstep Hin.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st).
    2: {
      inversion Hstep; subst.
      contradiction.
    }
    destruct
      (slot_vote_phase_step
        validators decrypt_share cadence_validator_sign_entry
        me now s (get_slot_state s st))
      as [st_vote sent_vote] eqn:Hvote.
    destruct
      (slot_fallback_phase_step
        validators gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        fallback_decoded_root
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        me now s st_vote)
      as [st_fallback sent_fallback] eqn:Hfallback.
    destruct
      (slot_mvba_phase_step
        gap cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock now s st_fallback)
      as [st_mvba outputs_mvba] eqn:Hmvba.
    inversion Hstep; subst st' outputs sent; clear Hstep.
    apply List.in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    {
      exfalso.
      eapply cadence_slot_vote_phase_sends_no_fallback_vote; eauto.
    }
    {
      destruct
        (cadence_slot_fallback_phase_sent_vote_facts
          gap me dst now s st_vote
          (st':=st_fallback) (sent:=sent_fallback) vote Hfallback Hin)
        as [Hpath [Hslot Hvoter]].
      split.
      {
        rewrite Hslot.
        rewrite cadence_get_put_slot_state_eq.
        rewrite
          (cadence_slot_mvba_phase_path_vote_preserved
            gap now s st_fallback
            (st':=st_mvba) (outputs:=outputs_mvba) Hmvba).
        exact Hpath.
      }
      {
        split; assumption.
      }
    }
  Qed.

  Lemma cadence_process_fast_metablock_sends_no_fallback_vote
      (me dst : Validator) (s : SlotT) (mb : MetaBlockT)
      (st st' : McpSlotStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : FallbackVoteMessageT) :
    process_fast_metablock
      validators recover_proposals cadence_validator_sign_commit_entries
      me s mb st = (st', outputs, sent) ->
    ~ In (dst, MMsgFallbackVote vote) sent.
  Proof.
    intros Hstep Hin.
    unfold process_fast_metablock in Hstep.
    cbn in Hstep.
    destruct (bool_decide (mss_fast_block_sent st = false)); cbn in Hstep.
    2: {
      inversion Hstep; subst.
      contradiction.
    }
    destruct (bool_decide (mss_path_vote st = PathVoteNone)); cbn in Hstep.
    {
      inversion Hstep; subst.
      apply List.in_app_iff in Hin.
      destruct Hin as [Hin | Hin]; unfold broadcast in Hin;
        apply List.in_map_iff in Hin;
        destruct Hin as [receiver [Heq _]];
        inversion Heq.
    }
    {
      inversion Hstep; subst.
      unfold broadcast in Hin.
      apply List.in_map_iff in Hin.
      destruct Hin as [receiver [Heq _]].
      inversion Heq.
    }
  Qed.

  Lemma cadence_process_fast_metablock_and_due_mvba_sends_no_fallback_vote
      (gap : nat) (me dst : Validator) (now : LocalTime)
      (s : SlotT) (mb : MetaBlockT)
      (st st' : McpSlotStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : FallbackVoteMessageT) :
    process_fast_metablock_and_due_mvba
      validators gap recover_proposals
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s mb st = (st', outputs, sent) ->
    ~ In (dst, MMsgFallbackVote vote) sent.
  Proof.
    intros Hstep Hin.
    unfold process_fast_metablock_and_due_mvba in Hstep.
    destruct
      (process_fast_metablock
        validators recover_proposals cadence_validator_sign_commit_entries
        me s mb st)
      as [[st_after_fast outputs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
        gap cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock now s st_after_fast)
      as [st_after_mvba outputs_mvba] eqn:Hmvba.
    inversion Hstep; subst st' outputs sent.
    eapply cadence_process_fast_metablock_sends_no_fallback_vote; eauto.
  Qed.

  Lemma cadence_broadcast_sends_no_fallback_vote
      (dst : Validator) (msg : McpMessageT)
      (vote : FallbackVoteMessageT) :
    (forall candidate, msg <> MMsgFallbackVote candidate) ->
    ~ In (dst, MMsgFallbackVote vote) (broadcast validators msg).
  Proof.
    intros Hnot_fallback Hin.
    unfold broadcast in Hin.
    apply List.in_map_iff in Hin.
    destruct Hin as [receiver [Heq _]].
    inversion Heq; subst msg.
    exact (Hnot_fallback vote eq_refl).
  Qed.

  Lemma cadence_slot_fallback_phase_sends_no_commit_vote
      (gap : nat) (me dst : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpSlotStateT)
      (sent : list (Validator * McpMessageT))
      (vote : CommitVoteRecordT) :
    slot_fallback_phase_step
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      me now s st = (st', sent) ->
    ~ In (dst, MMsgCommitVote vote) sent.
  Proof.
    intros Hstep Hin.
    unfold slot_fallback_phase_step in Hstep.
    destruct
      (bool_decide
        (slot_deadline s + gap <= now /\
         mss_path_vote st = PathVoteNone /\
         vote_quorum_reached validators (mss_votes st) = true)).
    2: {
      inversion Hstep; subst.
      contradiction.
    }
    destruct
      (fallback_vote_and_messages_for
        validators fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        me s st)
      as [fallback_vote extra_messages] eqn:Hfallback.
    inversion Hstep; subst st' sent.
    apply List.in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    {
      destruct
        (cadence_fallback_vote_extra_messages_are_chunks
          me s st (vote:=fallback_vote) (messages:=extra_messages) Hfallback
          dst (MMsgCommitVote vote) Hin)
        as [chunk Heq].
      discriminate Heq.
    }
    {
      unfold broadcast in Hin.
      apply List.in_map_iff in Hin.
      destruct Hin as [receiver [Heq _]].
      inversion Heq.
    }
  Qed.

  Lemma cadence_slot_phase_sends_no_commit_vote
      (gap : nat) (me dst : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : CommitVoteRecordT) :
    slot_phase_step
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s st = (outputs, st', sent) ->
    ~ In (dst, MMsgCommitVote vote) sent.
  Proof.
    intros Hstep Hin.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st).
    2: {
      inversion Hstep; subst.
      contradiction.
    }
    destruct
      (slot_vote_phase_step
        validators decrypt_share cadence_validator_sign_entry
        me now s (get_slot_state s st))
      as [st_vote sent_vote] eqn:Hvote.
    destruct
      (slot_fallback_phase_step
        validators gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        fallback_decoded_root
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        me now s st_vote)
      as [st_fallback sent_fallback] eqn:Hfallback.
    destruct
      (slot_mvba_phase_step
        gap cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock now s st_fallback)
      as [st_mvba outputs_mvba] eqn:Hmvba.
    inversion Hstep; subst st' outputs sent; clear Hstep.
    apply List.in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    {
      unfold slot_vote_phase_step in Hvote.
      destruct
        (bool_decide
          (slot_deadline s <= now /\
           mss_own_vote_sent (get_slot_state s st) = false));
        inversion Hvote; subst st_vote sent_vote.
      {
        unfold broadcast in Hin.
        apply List.in_map_iff in Hin.
        destruct Hin as [receiver [Heq _]].
        inversion Heq.
      }
      {
        contradiction.
      }
    }
    {
      eapply cadence_slot_fallback_phase_sends_no_commit_vote; eauto.
    }
  Qed.

  Lemma cadence_broadcast_sends_no_commit_vote
      (dst : Validator) (msg : McpMessageT) (vote : CommitVoteRecordT) :
    (forall candidate, msg <> MMsgCommitVote candidate) ->
    ~ In (dst, MMsgCommitVote vote) (broadcast validators msg).
  Proof.
    intros Hnot_commit Hin.
    unfold broadcast in Hin.
    apply List.in_map_iff in Hin.
    destruct Hin as [receiver [Heq _]].
    inversion Heq; subst msg.
    exact (Hnot_commit vote eq_refl).
  Qed.

  Lemma cadence_honest_net_handler_sent_commit_facts
      (gap : nat) (now : LocalTime) (me src dst : Validator)
      (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : CommitVoteRecordT) :
    honest_net_handler
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    In (dst, MMsgCommitVote vote) sent ->
    exists mb,
      cadence_valid_fast_metablock mb = true /\
      metablock_slot mb = commit_vote_slot vote /\
      commit_vote_entries vote = metablock_entries mb /\
      In
        (dst, MMsgFastBlock (commit_vote_slot vote) mb)
        sent /\
      commit_vote_voter vote = me /\
      active_participating (commit_vote_slot vote) st = true /\
      mss_path_vote (get_slot_state (commit_vote_slot vote) st) =
        PathVoteNone /\
      mss_path_vote (get_slot_state (commit_vote_slot vote) st') =
        PathVoteFast.
  Proof.
    intros Hhandler Hin.
    unfold honest_net_handler in Hhandler.
    destruct msg as
      [chunk | incoming_vote | fast_slot mb | incoming_commit_vote |
       qc_slot entries cert | incoming_fallback_vote |
       incoming_fallback_commit_vote | fallback_qc_slot fallback_entries
       fallback_cert | commit_slot commit_mb commit_cert].
    {
      destruct (valid_chunk_message chunk).
      {
        case_bool_decide.
        {
          destruct
            (bool_decide (chunk_message_recipient chunk = me));
            inversion Hhandler; subst st' outputs sent; clear Hhandler.
          {
            exfalso.
            eapply
              (cadence_broadcast_sends_no_commit_vote
                dst (msg:=MMsgChunk chunk) vote).
            {
              intros candidate Heq.
              discriminate Heq.
            }
            {
              exact Hin.
            }
          }
          {
            contradiction.
          }
        }
        {
          inversion Hhandler; subst.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst.
        contradiction.
      }
    }
    {
      case_bool_decide;
        [ match goal with
          | Hguard :
              _ /\ _ /\
              active_participating
                (vote_message_slot incoming_vote) st = true |- _ =>
              destruct Hguard as [_ [_ Hactive]]
          end
        | inversion Hhandler; subst; contradiction ].
      set (slot_state0 := get_slot_state (vote_message_slot incoming_vote) st).
      set (slot_state :=
        if vote_seen incoming_vote (mss_votes slot_state0)
        then slot_state0
        else record_vote incoming_vote slot_state0).
      fold slot_state0 in Hhandler.
      fold slot_state in Hhandler.
      destruct
        (cadence_try_fast_metablock
          (vote_message_slot incoming_vote) (mss_votes slot_state))
        as [fast_mb |] eqn:Hfast.
      {
        case_bool_decide.
        {
          match goal with
          | Hguard :
              metablock_for_slot _ fast_mb = true /\
              cadence_valid_fast_metablock fast_mb = true |- _ =>
              destruct Hguard as [Hmb_slot Hmb_valid]
          end.
          destruct
            (process_fast_metablock_and_due_mvba
              validators gap recover_proposals
              cadence_validator_sign_commit_entries
              cadence_valid_fast_metablock cadence_valid_mvba_input
              cadence_try_fallback_metablock
              me now (vote_message_slot incoming_vote) fast_mb slot_state)
            as [[slot_state' fast_outputs] fast_sent] eqn:Hprocess.
          inversion Hhandler; subst st' outputs sent; clear Hhandler.
          destruct
            (cadence_process_fast_metablock_and_due_mvba_sent_commit_facts
              gap me dst now (vote_message_slot incoming_vote) fast_mb
              slot_state (st':=slot_state')
              (outputs:=fast_outputs) (sent:=fast_sent) vote
              Hprocess Hin)
            as [Hbefore
              [Hafter [Hslot [Hvoter [Hentries Hfast_block]]]]].
          unfold metablock_for_slot in Hmb_slot.
          apply bool_decide_eq_true_1 in Hmb_slot.
          exists fast_mb.
          repeat split; try assumption.
          {
            rewrite Hslot.
            exact Hmb_slot.
          }
          {
            rewrite Hslot.
            exact Hfast_block.
          }
          {
            rewrite Hslot.
            exact Hactive.
          }
          {
            rewrite Hslot.
            unfold slot_state, slot_state0 in Hbefore.
            destruct
              (vote_seen incoming_vote
                (mss_votes
                  (get_slot_state (vote_message_slot incoming_vote) st)));
              cbn in Hbefore.
            {
              exact Hbefore.
            }
            {
              rewrite cadence_record_vote_path_vote in Hbefore.
              exact Hbefore.
            }
          }
          {
            rewrite Hslot.
            rewrite cadence_get_put_slot_state_eq.
            exact Hafter.
          }
        }
        {
          destruct
            (slot_phase_step
              validators gap
              fallback_reencoded_chunk fallback_reencoded_merkle_proof
              decrypt_share fallback_decoded_root
              cadence_validator_sign_entry
              cadence_validator_sign_fallback_entry
              cadence_validator_sign_fallback_slot
              cadence_valid_fast_metablock cadence_valid_mvba_input
              cadence_try_fallback_metablock
              me now (vote_message_slot incoming_vote)
              (put_slot_state (vote_message_slot incoming_vote) slot_state st))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          inversion Hhandler; subst st' outputs sent; clear Hhandler.
          exfalso.
          eapply cadence_slot_phase_sends_no_commit_vote; eauto.
        }
      }
      {
        destruct
          (slot_phase_step
            validators gap
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share fallback_decoded_root
            cadence_validator_sign_entry
            cadence_validator_sign_fallback_entry
            cadence_validator_sign_fallback_slot
            cadence_valid_fast_metablock cadence_valid_mvba_input
            cadence_try_fallback_metablock
            me now (vote_message_slot incoming_vote)
            (put_slot_state (vote_message_slot incoming_vote) slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        exfalso.
        eapply cadence_slot_phase_sends_no_commit_vote; eauto.
      }
    }
    {
      case_bool_decide.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      match goal with
      | Hguard :
          cadence_valid_fast_metablock mb = true /\
          metablock_slot mb = fast_slot /\
          active_participating fast_slot st = true |- _ =>
          destruct Hguard as [Hmb_valid [Hmb_slot Hactive]]
      end.
      destruct
        (process_fast_metablock_and_due_mvba
          validators gap recover_proposals
          cadence_validator_sign_commit_entries
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock
          me now fast_slot mb (get_slot_state fast_slot st))
        as [[slot_state' fast_outputs] fast_sent] eqn:Hprocess.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      destruct
        (cadence_process_fast_metablock_and_due_mvba_sent_commit_facts
          gap me dst now fast_slot mb (get_slot_state fast_slot st)
          (st':=slot_state') (outputs:=fast_outputs) (sent:=fast_sent)
          vote Hprocess Hin)
        as [Hbefore [Hafter [Hslot [Hvoter [Hentries Hfast_block]]]]].
      exists mb.
      repeat split; try assumption.
      {
        rewrite Hslot.
        exact Hmb_slot.
      }
      {
        rewrite Hslot.
        exact Hfast_block.
      }
      {
        rewrite Hslot.
        exact Hactive.
      }
      {
        rewrite Hslot.
        exact Hbefore.
      }
      {
        rewrite Hslot.
        rewrite cadence_get_put_slot_state_eq.
        exact Hafter.
      }
    }
    {
      case_bool_decide.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      set (slot_state0 := get_slot_state
        (commit_vote_slot incoming_commit_vote) st).
      set (slot_state := record_commit_vote incoming_commit_vote slot_state0).
      fold slot_state0 in Hhandler.
      fold slot_state in Hhandler.
      destruct
        (cadence_try_fast_commit_certificate
          (commit_vote_slot incoming_commit_vote)
          (commit_vote_entries incoming_commit_vote)
          (mss_commit_votes slot_state)) as [fast_cert |] eqn:Hcert.
      {
        case_bool_decide.
        {
          destruct
            (emit_commit_outputs recover_proposals
              (commit_vote_slot incoming_commit_vote)
              (mkMetaBlock (commit_vote_slot incoming_commit_vote)
                (List.map
                  (fun entry =>
                    (entry_proposer entry,
                     EvidenceFastQC entry (@nil SignedEntryT)))
                  (commit_vote_entries incoming_commit_vote)) None)
              (put_slot_state
                (commit_vote_slot incoming_commit_vote) slot_state st))
            as [commit_outputs commit_state] eqn:Hemit.
          inversion Hhandler; subst st' outputs sent; clear Hhandler.
          exfalso.
          eapply
            (cadence_broadcast_sends_no_commit_vote
              dst
              (msg:=MMsgFastCommitQC
                (commit_vote_slot incoming_commit_vote)
                (commit_vote_entries incoming_commit_vote) fast_cert)
              vote).
          {
            intros candidate Heq.
            discriminate Heq.
          }
          {
            exact Hin.
          }
        }
        {
          inversion Hhandler; subst.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst.
        contradiction.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (emit_commit_outputs recover_proposals qc_slot
            (mkMetaBlock qc_slot
              (List.map
                (fun entry =>
                  (entry_proposer entry,
                   EvidenceFastQC entry (@nil SignedEntryT))) entries) None)
            st) as [commit_outputs commit_state] eqn:Hemit.
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        exfalso.
        eapply
          (cadence_broadcast_sends_no_commit_vote
            dst (msg:=MMsgFastCommitQC qc_slot entries cert) vote).
        {
          intros candidate Heq.
          discriminate Heq.
        }
        {
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst.
        contradiction.
      }
    }
    {
      case_bool_decide.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      set (slot_state0 := get_slot_state
        (fallback_vote_slot incoming_fallback_vote) st).
      set (slot_state := record_fallback_vote
        incoming_fallback_vote slot_state0).
      fold slot_state0 in Hhandler.
      fold slot_state in Hhandler.
      destruct
        (slot_phase_step
          validators gap
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock
          me now (fallback_vote_slot incoming_fallback_vote)
          (put_slot_state
            (fallback_vote_slot incoming_fallback_vote) slot_state st))
        as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      exfalso.
      eapply cadence_slot_phase_sends_no_commit_vote; eauto.
    }
    {
      case_bool_decide.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      set (slot_state0 := get_slot_state
        (fallback_commit_vote_slot incoming_fallback_commit_vote) st).
      set (slot_state := record_fallback_commit_vote
        incoming_fallback_commit_vote slot_state0).
      fold slot_state0 in Hhandler.
      fold slot_state in Hhandler.
      destruct
        (try_fallback_commit_certificate
          validators cadence_validator_sign_fallback_entry
          cadence_validator_sign_commit_entries
          (fallback_commit_vote_slot incoming_fallback_commit_vote)
          (fallback_commit_vote_entries incoming_fallback_commit_vote)
          (mss_fallback_commit_votes slot_state))
        as [fallback_commit_cert |] eqn:Hcert.
      {
        destruct
          (fallback_commit_certificate_valid
            validators cadence_validator_sign_fallback_entry
            cadence_validator_sign_commit_entries
            (fallback_commit_vote_slot incoming_fallback_commit_vote)
            (fallback_commit_vote_entries incoming_fallback_commit_vote)
            fallback_commit_cert) eqn:Hvalid.
        2: {
          inversion Hhandler; subst.
          contradiction.
        }
        destruct
          (emit_commit_outputs recover_proposals
            (fallback_commit_vote_slot incoming_fallback_commit_vote)
            (mkMetaBlock
              (fallback_commit_vote_slot incoming_fallback_commit_vote)
              (List.map
                (fun entry =>
                  (entry_proposer entry,
                   EvidenceFallbackQC entry (@nil SignedEntryT)))
                (fallback_commit_vote_entries incoming_fallback_commit_vote))
              (Some []))
            (put_slot_state
              (fallback_commit_vote_slot incoming_fallback_commit_vote)
              slot_state st))
          as [commit_outputs commit_state] eqn:Hemit.
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        exfalso.
        eapply
          (cadence_broadcast_sends_no_commit_vote
            dst
            (msg:=MMsgFallbackCommitQC
              (fallback_commit_vote_slot incoming_fallback_commit_vote)
              (fallback_commit_vote_entries incoming_fallback_commit_vote)
              fallback_commit_cert)
            vote).
        {
          intros candidate Heq.
          discriminate Heq.
        }
        {
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst.
        contradiction.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (emit_commit_outputs recover_proposals fallback_qc_slot
            (mkMetaBlock fallback_qc_slot
              (List.map
                (fun entry =>
                  (entry_proposer entry,
                   EvidenceFallbackQC entry (@nil SignedEntryT)))
                fallback_entries) (Some [])) st)
          as [commit_outputs commit_state] eqn:Hemit.
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        exfalso.
        eapply
          (cadence_broadcast_sends_no_commit_vote
            dst
            (msg:=MMsgFallbackCommitQC
              fallback_qc_slot fallback_entries fallback_cert)
            vote).
        {
          intros candidate Heq.
          discriminate Heq.
        }
        {
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst.
        contradiction.
      }
    }
    {
      inversion Hhandler; subst.
      contradiction.
    }
  Qed.

  Lemma cadence_honest_net_handler_sent_commit_sets_fast_path
      (gap : nat) (now : LocalTime) (me src dst : Validator)
      (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : CommitVoteRecordT) :
    honest_net_handler
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    In (dst, MMsgCommitVote vote) sent ->
    mss_path_vote (get_slot_state (commit_vote_slot vote) st') =
      PathVoteFast.
  Proof.
    intros Hhandler Hin.
    destruct
      (cadence_honest_net_handler_sent_commit_facts
        gap now me src dst msg st (st':=st')
        (outputs:=outputs) (sent:=sent) vote Hhandler Hin)
      as [mb [_ [_ [_ [_ [_ [_ [_ Hpath]]]]]]]].
    exact Hpath.
  Qed.

  Lemma cadence_honest_net_handler_sent_fallback_sets_path
      (gap : nat) (now : LocalTime) (me src dst : Validator)
      (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : FallbackVoteMessageT) :
    honest_net_handler
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    In (dst, MMsgFallbackVote vote) sent ->
    mss_path_vote (get_slot_state (fallback_vote_slot vote) st') =
      PathVoteFallback /\
    fallback_vote_voter vote = me.
  Proof.
    intros Hhandler Hin.
    unfold honest_net_handler in Hhandler.
    destruct msg as
      [chunk | incoming_vote | fast_slot mb | incoming_commit_vote |
       qc_slot entries cert | incoming_fallback_vote |
       incoming_fallback_commit_vote | fallback_qc_slot fallback_entries
       fallback_cert | commit_slot commit_mb commit_cert].
    {
      destruct (valid_chunk_message chunk).
      {
        case_bool_decide.
        {
          destruct
            (bool_decide (chunk_message_recipient chunk = me));
            inversion Hhandler; subst st' outputs sent; clear Hhandler.
          {
            exfalso.
            eapply
              (cadence_broadcast_sends_no_fallback_vote
                dst (msg:=MMsgChunk chunk) vote).
            {
              intros candidate Heq.
              discriminate Heq.
            }
            {
              exact Hin.
            }
          }
          {
            contradiction.
          }
        }
        {
          inversion Hhandler; subst.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst.
        contradiction.
      }
    }
    {
      case_bool_decide.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      set (slot_state0 := get_slot_state (vote_message_slot incoming_vote) st).
      set (slot_state :=
        if vote_seen incoming_vote (mss_votes slot_state0)
        then slot_state0
        else record_vote incoming_vote slot_state0).
      fold slot_state0 in Hhandler.
      fold slot_state in Hhandler.
      destruct
        (cadence_try_fast_metablock
          (vote_message_slot incoming_vote) (mss_votes slot_state))
        as [fast_mb |] eqn:Hfast.
      {
        case_bool_decide.
        {
          destruct
            (process_fast_metablock_and_due_mvba
              validators gap recover_proposals
              cadence_validator_sign_commit_entries
              cadence_valid_fast_metablock cadence_valid_mvba_input
              cadence_try_fallback_metablock
              me now (vote_message_slot incoming_vote) fast_mb slot_state)
            as [[slot_state' fast_outputs] fast_sent] eqn:Hprocess.
          inversion Hhandler; subst st' outputs sent; clear Hhandler.
          exfalso.
          eapply
            cadence_process_fast_metablock_and_due_mvba_sends_no_fallback_vote;
            eauto.
        }
        {
          destruct
            (slot_phase_step
              validators gap
              fallback_reencoded_chunk fallback_reencoded_merkle_proof
              decrypt_share fallback_decoded_root
              cadence_validator_sign_entry
              cadence_validator_sign_fallback_entry
              cadence_validator_sign_fallback_slot
              cadence_valid_fast_metablock cadence_valid_mvba_input
              cadence_try_fallback_metablock
              me now (vote_message_slot incoming_vote)
              (put_slot_state (vote_message_slot incoming_vote) slot_state st))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          inversion Hhandler; subst st' outputs sent; clear Hhandler.
          destruct
            (cadence_slot_phase_sent_fallback_vote_facts
              gap me dst now (vote_message_slot incoming_vote)
              (put_slot_state (vote_message_slot incoming_vote) slot_state st)
              (st':=phase_state) (outputs:=phase_outputs)
              (sent:=phase_sent) vote Hphase Hin)
            as [Hpath [_ Hvoter]].
          split; assumption.
        }
      }
      {
        destruct
          (slot_phase_step
            validators gap
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share fallback_decoded_root
            cadence_validator_sign_entry
            cadence_validator_sign_fallback_entry
            cadence_validator_sign_fallback_slot
            cadence_valid_fast_metablock cadence_valid_mvba_input
            cadence_try_fallback_metablock
            me now (vote_message_slot incoming_vote)
            (put_slot_state (vote_message_slot incoming_vote) slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        destruct
          (cadence_slot_phase_sent_fallback_vote_facts
            gap me dst now (vote_message_slot incoming_vote)
            (put_slot_state (vote_message_slot incoming_vote) slot_state st)
            (st':=phase_state) (outputs:=phase_outputs)
            (sent:=phase_sent) vote Hphase Hin)
          as [Hpath [_ Hvoter]].
        split; assumption.
      }
    }
    {
      case_bool_decide.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      destruct
        (process_fast_metablock_and_due_mvba
          validators gap recover_proposals
          cadence_validator_sign_commit_entries
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock
          me now fast_slot mb (get_slot_state fast_slot st))
        as [[slot_state' fast_outputs] fast_sent] eqn:Hprocess.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      exfalso.
      eapply
        cadence_process_fast_metablock_and_due_mvba_sends_no_fallback_vote;
        eauto.
    }
    {
      case_bool_decide.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      set (slot_state0 := get_slot_state
        (commit_vote_slot incoming_commit_vote) st).
      set (slot_state := record_commit_vote incoming_commit_vote slot_state0).
      fold slot_state0 in Hhandler.
      fold slot_state in Hhandler.
      destruct
        (cadence_try_fast_commit_certificate
          (commit_vote_slot incoming_commit_vote)
          (commit_vote_entries incoming_commit_vote)
          (mss_commit_votes slot_state)) as [fast_cert |] eqn:Hcert.
      {
        case_bool_decide.
        {
          destruct
            (emit_commit_outputs recover_proposals
              (commit_vote_slot incoming_commit_vote)
              (mkMetaBlock (commit_vote_slot incoming_commit_vote)
                (List.map
                  (fun entry =>
                    (entry_proposer entry,
                     EvidenceFastQC entry (@nil SignedEntryT)))
                  (commit_vote_entries incoming_commit_vote)) None)
              (put_slot_state
                (commit_vote_slot incoming_commit_vote) slot_state st))
            as [commit_outputs commit_state] eqn:Hemit.
          inversion Hhandler; subst st' outputs sent; clear Hhandler.
          exfalso.
          eapply
            (cadence_broadcast_sends_no_fallback_vote
              dst
              (msg:=MMsgFastCommitQC
                (commit_vote_slot incoming_commit_vote)
                (commit_vote_entries incoming_commit_vote) fast_cert)
              vote).
          {
            intros candidate Heq.
            discriminate Heq.
          }
          {
            exact Hin.
          }
        }
        {
          inversion Hhandler; subst.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst.
        contradiction.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (emit_commit_outputs recover_proposals qc_slot
            (mkMetaBlock qc_slot
              (List.map
                (fun entry =>
                  (entry_proposer entry,
                   EvidenceFastQC entry (@nil SignedEntryT))) entries) None)
            st) as [commit_outputs commit_state] eqn:Hemit.
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        exfalso.
        eapply
          (cadence_broadcast_sends_no_fallback_vote
            dst (msg:=MMsgFastCommitQC qc_slot entries cert) vote).
        {
          intros candidate Heq.
          discriminate Heq.
        }
        {
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst.
        contradiction.
      }
    }
    {
      case_bool_decide.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      set (slot_state0 := get_slot_state
        (fallback_vote_slot incoming_fallback_vote) st).
      set (slot_state := record_fallback_vote
        incoming_fallback_vote slot_state0).
      fold slot_state0 in Hhandler.
      fold slot_state in Hhandler.
      destruct
        (slot_phase_step
          validators gap
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock
          me now (fallback_vote_slot incoming_fallback_vote)
          (put_slot_state
            (fallback_vote_slot incoming_fallback_vote) slot_state st))
        as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      destruct
        (cadence_slot_phase_sent_fallback_vote_facts
          gap me dst now (fallback_vote_slot incoming_fallback_vote)
          (put_slot_state
            (fallback_vote_slot incoming_fallback_vote) slot_state st)
          (st':=phase_state) (outputs:=phase_outputs) (sent:=phase_sent)
          vote Hphase Hin)
        as [Hpath [_ Hvoter]].
      split; assumption.
    }
    {
      case_bool_decide.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      set (slot_state0 := get_slot_state
        (fallback_commit_vote_slot incoming_fallback_commit_vote) st).
      set (slot_state := record_fallback_commit_vote
        incoming_fallback_commit_vote slot_state0).
      fold slot_state0 in Hhandler.
      fold slot_state in Hhandler.
      destruct
        (try_fallback_commit_certificate
          validators cadence_validator_sign_fallback_entry
          cadence_validator_sign_commit_entries
          (fallback_commit_vote_slot incoming_fallback_commit_vote)
          (fallback_commit_vote_entries incoming_fallback_commit_vote)
          (mss_fallback_commit_votes slot_state))
        as [fallback_commit_cert |] eqn:Hcert.
      {
        destruct
          (fallback_commit_certificate_valid
            validators cadence_validator_sign_fallback_entry
            cadence_validator_sign_commit_entries
            (fallback_commit_vote_slot incoming_fallback_commit_vote)
            (fallback_commit_vote_entries incoming_fallback_commit_vote)
            fallback_commit_cert) eqn:Hvalid.
        2: {
          inversion Hhandler; subst.
          contradiction.
        }
        destruct
          (emit_commit_outputs recover_proposals
            (fallback_commit_vote_slot incoming_fallback_commit_vote)
            (mkMetaBlock
              (fallback_commit_vote_slot incoming_fallback_commit_vote)
              (List.map
                (fun entry =>
                  (entry_proposer entry,
                   EvidenceFallbackQC entry (@nil SignedEntryT)))
                (fallback_commit_vote_entries incoming_fallback_commit_vote))
              (Some []))
            (put_slot_state
              (fallback_commit_vote_slot incoming_fallback_commit_vote)
              slot_state st))
          as [commit_outputs commit_state] eqn:Hemit.
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        exfalso.
        eapply
          (cadence_broadcast_sends_no_fallback_vote
            dst
            (msg:=MMsgFallbackCommitQC
              (fallback_commit_vote_slot incoming_fallback_commit_vote)
              (fallback_commit_vote_entries incoming_fallback_commit_vote)
              fallback_commit_cert)
            vote).
        {
          intros candidate Heq.
          discriminate Heq.
        }
        {
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst.
        contradiction.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (emit_commit_outputs recover_proposals fallback_qc_slot
            (mkMetaBlock fallback_qc_slot
              (List.map
                (fun entry =>
                  (entry_proposer entry,
                   EvidenceFallbackQC entry (@nil SignedEntryT)))
                fallback_entries) (Some [])) st)
          as [commit_outputs commit_state] eqn:Hemit.
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        exfalso.
        eapply
          (cadence_broadcast_sends_no_fallback_vote
            dst
            (msg:=MMsgFallbackCommitQC
              fallback_qc_slot fallback_entries fallback_cert)
            vote).
        {
          intros candidate Heq.
          discriminate Heq.
        }
        {
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst.
        contradiction.
      }
    }
    {
      inversion Hhandler; subst.
      contradiction.
    }
  Qed.

  Lemma cadence_wrap_mcp_sent_chorus_inv
      (sent : list (Validator * McpMessageT))
      (dst : Validator) (msg : McpMessageT) :
    In (dst, CMsgChorus msg) (wrap_mcp_sent sent) ->
    In (dst, msg) sent.
  Proof.
    intros Hin.
    unfold wrap_mcp_sent in Hin.
    apply List.in_map_iff in Hin.
    destruct Hin as [[dst' msg'] [Heq Hin]].
    inversion Heq; subst.
    exact Hin.
  Qed.

  Lemma cadence_wrap_acs_sent_no_chorus
      (sent : list (Validator * @CadenceAcsMessage Validator))
      (dst : Validator) (msg : McpMessageT) :
    ~ In (dst, CMsgChorus msg) (wrap_acs_sent sent).
  Proof.
    intros Hin.
    unfold wrap_acs_sent in Hin.
    apply List.in_map_iff in Hin.
    destruct Hin as [[dst' msg'] [Heq _]].
    inversion Heq.
  Qed.

  Lemma cadence_route_conductor_outputs_no_chorus_sent
      (me : Validator) (now : LocalTime)
      (conductor_outputs : list (@AcsConductorOutput Validator))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (dst : Validator) (msg : McpMessageT) :
    ~ In
      (dst, CMsgChorus msg)
      (@cr_sent Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert
        (cadence_route_conductor_outputs
          validators conductor_config acs_decision_delay
          me now conductor_outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction conductor_outputs as [|out rest IH];
      intros conductor acs Hin.
    {
      cbn [cadence_route_conductor_outputs] in Hin.
      contradiction.
    }
    destruct out as [s not_before | window first_slot].
    {
      cbn [cadence_route_conductor_outputs] in Hin.
      eapply IH.
      exact Hin.
    }
    {
      cbn [cadence_route_conductor_outputs] in Hin.
      destruct
        (cadence_acs_handle_input validators me
          (CAcsInputPropose window first_slot) acs)
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (@cadence_feed_acs_decisions Validator Payload Root Sig
          conductor_config now acs_outputs conductor)
        as [[decision_outputs conductor'] decision_timers]
        eqn:Hdecisions.
      cbn in Hin.
      apply List.in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        eapply cadence_wrap_acs_sent_no_chorus.
        exact Hin.
      }
      {
        eapply IH.
        exact Hin.
      }
    }
  Qed.

  Lemma cadence_feed_chorus_completions_no_chorus_sent
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (dst : Validator) (msg : McpMessageT) :
    ~ In
      (dst, CMsgChorus msg)
      (@cr_sent Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCertT MvbaCert
        (cadence_feed_chorus_completions
          validators conductor_config acs_decision_delay
          me now mcp_outputs conductor acs)).
  Proof.
    revert conductor acs.
    induction mcp_outputs as [|out rest IH];
      intros conductor acs Hin.
    {
      cbn [cadence_feed_chorus_completions] in Hin.
      contradiction.
    }
    destruct out as
      [finalized_vector | current_log | speculative_vector | opened_slot |
       completed_slot | mvba_slot mvba_block];
      try (cbn [cadence_feed_chorus_completions] in Hin;
           eapply IH; exact Hin).
    destruct
      (acs_conductor_handle_input
        conductor_config (AcsCInputCompleted completed_slot now) conductor)
      as [conductor_outputs conductor'] eqn:Hconductor.
    unfold cadence_feed_chorus_completions in Hin.
    rewrite Hconductor in Hin.
    cbn [cadence_feed_chorus_completions] in Hin.
    apply List.in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    {
      eapply cadence_route_conductor_outputs_no_chorus_sent.
      exact Hin.
    }
    {
      eapply IH.
      exact Hin.
    }
  Qed.

  Lemma cadence_finish_chorus_step_no_chorus_sent
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT))
      (dst : Validator) (msg : McpMessageT) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (outputs, st', sent, timer_commands) ->
    ~ In (dst, CMsgChorus msg) sent.
  Proof.
    intros Hfinish Hin.
    unfold cadence_finish_chorus_step in Hfinish.
    remember
      (cadence_feed_chorus_completions
        validators conductor_config acs_decision_delay
        me now mcp_outputs conductor acs)
      as routed eqn:Hrouted.
    inversion Hfinish; subst outputs st' sent timer_commands; clear Hfinish.
    subst routed.
    eapply cadence_feed_chorus_completions_no_chorus_sent.
    exact Hin.
  Qed.

  Lemma cadence_combined_honest_net_handler_sent_commit_facts
      (now : LocalTime) (me src dst : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (vote : CommitVoteRecordT) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    In (dst, CMsgChorus (MMsgCommitVote vote)) sent ->
    exists mb,
      cadence_valid_fast_metablock mb = true /\
      metablock_slot mb = commit_vote_slot vote /\
      commit_vote_entries vote = metablock_entries mb /\
      In
        (dst,
         CMsgChorus (MMsgFastBlock (commit_vote_slot vote) mb))
        sent /\
      commit_vote_voter vote = me /\
      active_participating
        (commit_vote_slot vote) (cls_chorus st) = true /\
      mss_path_vote
        (get_slot_state (commit_vote_slot vote) (cls_chorus st)) =
        PathVoteNone /\
      mss_path_vote
        (get_slot_state (commit_vote_slot vote) (cls_chorus st')) =
        PathVoteFast.
  Proof.
    intros Hhandler Hin.
    destruct msg as [chorus_msg | acs_msg].
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (match chorus_msg with
         | MMsgFastCommitQC s _ _ | MMsgFallbackCommitQC s _ _ =>
             active_participating s (cls_chorus st)
         | _ => true
         end) eqn:Hactive.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      destruct
        (honest_net_handler
          validators network_delta
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fallback_decoded_root
          cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_validator_sign_commit_entries
          valid_chunk_message valid_vote_message cadence_valid_fast_metablock
          cadence_valid_commit_vote cadence_valid_fast_commit_certificate
          valid_fallback_vote cadence_valid_mvba_input
          cadence_try_fast_metablock cadence_try_fast_commit_certificate
          cadence_try_fallback_metablock
          now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      apply List.in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        pose proof
          (cadence_wrap_mcp_sent_chorus_inv
            mcp_sent dst (MMsgCommitVote vote) Hin)
          as Hmcp_sent.
        destruct
          (cadence_honest_net_handler_sent_commit_facts
            network_delta now me src dst chorus_msg (cls_chorus st)
            (st':=chorus') (outputs:=mcp_outputs) (sent:=mcp_sent)
          vote Hmcp Hmcp_sent)
        as [mb [Hvalid [Hslot [Hentries
            [Hfast_block [Hvoter [Hactive_vote [Hbefore Hafter]]]]]]]].
        exists mb.
        repeat split; try assumption.
        {
          apply List.in_or_app.
          left.
          exact (cadence_wrap_mcp_sent_in mcp_sent _ _ Hfast_block).
        }
        rewrite
          (cadence_finish_chorus_step_chorus
            (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
            (chorus:=chorus') (conductor:=cls_conductor st)
            (acs:=cls_acs st) (outputs:=finished_outputs)
            (st':=finished_state) (sent:=routed_sent)
            (commands:=routed_commands) Hfinish).
        exact Hafter.
      }
      {
        exfalso.
        eapply cadence_finish_chorus_step_no_chorus_sent.
        {
          exact Hfinish.
        }
        {
          exact Hin.
        }
      }
    }
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
          (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] commands] eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      exfalso.
      eapply cadence_wrap_acs_sent_no_chorus.
      exact Hin.
    }
  Qed.

  Lemma cadence_combined_honest_net_handler_sent_commit_sets_fast_path
      (now : LocalTime) (me src dst : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (vote : CommitVoteRecordT) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    In (dst, CMsgChorus (MMsgCommitVote vote)) sent ->
    mss_path_vote
      (get_slot_state (commit_vote_slot vote) (cls_chorus st')) =
      PathVoteFast.
  Proof.
    intros Hhandler Hin.
    destruct
      (cadence_combined_honest_net_handler_sent_commit_facts
        now me src dst msg st (st':=st')
        (outputs:=outputs) (sent:=sent) vote Hhandler Hin)
      as [mb [_ [_ [_ [_ [_ [_ [_ Hpath]]]]]]]].
    exact Hpath.
  Qed.

  Lemma cadence_combined_honest_net_handler_sent_fallback_sets_path
      (now : LocalTime) (me src dst : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (vote : FallbackVoteMessageT) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    In (dst, CMsgChorus (MMsgFallbackVote vote)) sent ->
    mss_path_vote
      (get_slot_state (fallback_vote_slot vote) (cls_chorus st')) =
      PathVoteFallback /\
    fallback_vote_voter vote = me.
  Proof.
    intros Hhandler Hin.
    destruct msg as [chorus_msg | acs_msg].
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (match chorus_msg with
         | MMsgFastCommitQC s _ _ | MMsgFallbackCommitQC s _ _ =>
             active_participating s (cls_chorus st)
         | _ => true
         end) eqn:Hactive.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      destruct
        (honest_net_handler
          validators network_delta
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fallback_decoded_root
          cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_validator_sign_commit_entries
          valid_chunk_message valid_vote_message cadence_valid_fast_metablock
          cadence_valid_commit_vote cadence_valid_fast_commit_certificate
          valid_fallback_vote cadence_valid_mvba_input
          cadence_try_fast_metablock cadence_try_fast_commit_certificate
          cadence_try_fallback_metablock
          now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      apply List.in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        pose proof
          (cadence_wrap_mcp_sent_chorus_inv
            mcp_sent dst (MMsgFallbackVote vote) Hin)
          as Hmcp_sent.
        rewrite
          (cadence_finish_chorus_step_chorus
            (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
            (chorus:=chorus') (conductor:=cls_conductor st)
            (acs:=cls_acs st) (outputs:=finished_outputs)
            (st':=finished_state) (sent:=routed_sent)
            (commands:=routed_commands) Hfinish).
        eapply cadence_honest_net_handler_sent_fallback_sets_path;
          eauto.
      }
      {
        exfalso.
        eapply cadence_finish_chorus_step_no_chorus_sent.
        {
          exact Hfinish.
        }
        {
          exact Hin.
        }
      }
    }
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
          (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] commands] eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      exfalso.
      eapply cadence_wrap_acs_sent_no_chorus.
      exact Hin.
    }
  Qed.

  Lemma cadence_dissemination_message_is_chunk
      (proposal : ProposalT) (dst : Validator) (msg : McpMessageT) :
    In (dst, msg)
      (dissemination_messages
        validators proposal_root proposal_chunk proposal_merkle_proof
        cadence_validator_sign_proposal_root proposal) ->
    exists chunk, msg = MMsgChunk chunk.
  Proof.
    intros Hin.
    unfold dissemination_messages in Hin.
    apply List.in_map_iff in Hin.
    destruct Hin as [receiver [Heq _]].
    inversion Heq; subst.
    eexists.
    reflexivity.
  Qed.

  Lemma cadence_partition_due_proposals_messages_are_chunks
      (me : Validator) (now : LocalTime) (st : McpLocalStateT)
      (pending remaining : list ProposalT)
      (sent : list (Validator * McpMessageT)) :
    partition_due_proposals
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof cadence_validator_sign_proposal_root
      me now st pending = (remaining, sent) ->
    forall dst msg,
      In (dst, msg) sent ->
      exists chunk, msg = MMsgChunk chunk.
  Proof.
    revert remaining sent.
    induction pending as [|proposal rest IH];
      intros remaining sent Hpartition dst msg Hin.
    {
      inversion Hpartition; subst.
      contradiction.
    }
    {
      cbn in Hpartition.
      destruct
        (partition_due_proposals
          validators network_delta proposal_root proposal_chunk
          proposal_merkle_proof cadence_validator_sign_proposal_root
          me now st rest)
        as [rest_remaining rest_sent] eqn:Hrest.
      destruct
        (bool_decide
          (slot_resolved (proposal_slot proposal) st = true)).
      {
        inversion Hpartition; subst.
        eapply IH; eauto.
      }
      destruct
        (bool_decide
          (own_slot_proposal me proposal = true /\
           active_participating (proposal_slot proposal) st = true /\
           slot_start network_delta (proposal_slot proposal) <= now)).
      {
        inversion Hpartition; subst.
        apply List.in_app_or in Hin.
        destruct Hin as [Hin | Hin].
        {
          eapply cadence_dissemination_message_is_chunk.
          exact Hin.
        }
        {
          eapply IH; eauto.
        }
      }
      {
        inversion Hpartition; subst.
        eapply IH; eauto.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_sends_no_commit_vote
      (now : LocalTime) (me dst : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (commands : list (timer_command McpTimerT))
      (vote : CommitVoteRecordT) :
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      now me tm st = (outputs, st', sent, commands) ->
    ~ In (dst, MMsgCommitVote vote) sent.
  Proof.
    intros Hhandler Hin.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [s | s | s | s].
    {
      unfold slot_start_timer_step in Hhandler.
      destruct
        (partition_due_proposals
          validators network_delta proposal_root proposal_chunk
          proposal_merkle_proof cadence_validator_sign_proposal_root
          me now st (mls_pending_proposals st))
        as [remaining sent_proposals] eqn:Hpartition.
      inversion Hhandler; subst st' outputs sent commands.
      destruct
        (cadence_partition_due_proposals_messages_are_chunks
          me now st (mls_pending_proposals st)
          (remaining:=remaining) (sent:=sent_proposals)
          Hpartition dst (MMsgCommitVote vote) Hin)
        as [chunk Heq].
      discriminate Heq.
    }
    all:
      destruct
        (slot_phase_step
          validators phase_gap
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock me now s st)
        as [[phase_outputs phase_state] phase_sent] eqn:Hphase;
      inversion Hhandler; subst st' outputs sent commands;
      eapply cadence_slot_phase_sends_no_commit_vote; eauto.
  Qed.

  Lemma cadence_honest_timer_handler_sent_fallback_sets_path
      (now : LocalTime) (me dst : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (commands : list (timer_command McpTimerT))
      (vote : FallbackVoteMessageT) :
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      now me tm st = (outputs, st', sent, commands) ->
    In (dst, MMsgFallbackVote vote) sent ->
    mss_path_vote (get_slot_state (fallback_vote_slot vote) st') =
      PathVoteFallback /\
    fallback_vote_voter vote = me.
  Proof.
    intros Hhandler Hin.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [s | s | s | s].
    {
      unfold slot_start_timer_step in Hhandler.
      destruct
        (partition_due_proposals
          validators network_delta proposal_root proposal_chunk
          proposal_merkle_proof cadence_validator_sign_proposal_root
          me now st (mls_pending_proposals st))
        as [remaining sent_proposals] eqn:Hpartition.
      inversion Hhandler; subst st' outputs sent commands.
      destruct
        (cadence_partition_due_proposals_messages_are_chunks
          me now st (mls_pending_proposals st)
          (remaining:=remaining) (sent:=sent_proposals)
          Hpartition dst (MMsgFallbackVote vote) Hin)
        as [chunk Heq].
      discriminate Heq.
    }
    all:
      destruct
        (slot_phase_step
          validators phase_gap
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock me now s st)
        as [[phase_outputs phase_state] phase_sent] eqn:Hphase;
      inversion Hhandler; subst st' outputs sent commands;
      destruct
        (cadence_slot_phase_sent_fallback_vote_facts
          phase_gap me dst now s st
          (st':=phase_state) (outputs:=phase_outputs) (sent:=phase_sent)
          vote Hphase Hin)
        as [Hpath [_ Hvoter]];
      split; assumption.
  Qed.

  Lemma cadence_combined_honest_timer_handler_sends_no_commit_vote
      (now : LocalTime) (me dst : Validator) (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT))
      (vote : CommitVoteRecordT) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, commands) ->
    ~ In (dst, CMsgChorus (MMsgCommitVote vote)) sent.
  Proof.
    intros Hhandler Hin.
    destruct tm as [chorus_timer | open_slot | window].
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (honest_timer_handler
          validators network_delta phase_gap
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_proposal_root cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock
          now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent commands.
      apply List.in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        pose proof
          (cadence_wrap_mcp_sent_chorus_inv
            mcp_sent dst (MMsgCommitVote vote) Hin) as Hmcp_in.
        eapply cadence_honest_timer_handler_sends_no_commit_vote; eauto.
      }
      {
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (cadence_open_scheduled_prefix
          network_delta phase_gap clock_epsilon conductor_config
          me (slot_number open_slot)
          (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hopen.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent commands.
      apply List.in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        assert (Hmcp_sent : mcp_sent = []).
        {
          eapply cadence_open_scheduled_prefix_sends_nothing.
          exact Hopen.
        }
        subst mcp_sent.
        cbn [wrap_mcp_sent] in Hin.
        contradiction.
      }
      {
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct (cadence_acs_handle_decide_timer validators window (cls_acs st))
        as [acs_outputs acs'] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
          (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] routed_commands] eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent commands.
      contradiction.
    }
  Qed.

  Lemma cadence_combined_honest_timer_handler_sent_fallback_sets_path
      (now : LocalTime) (me dst : Validator) (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT))
      (vote : FallbackVoteMessageT) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, commands) ->
    In (dst, CMsgChorus (MMsgFallbackVote vote)) sent ->
    mss_path_vote
      (get_slot_state (fallback_vote_slot vote) (cls_chorus st')) =
      PathVoteFallback /\
    fallback_vote_voter vote = me.
  Proof.
    intros Hhandler Hin.
    destruct tm as [chorus_timer | open_slot | window].
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (honest_timer_handler
          validators network_delta phase_gap
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_proposal_root cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock
          now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent commands.
      apply List.in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        pose proof
          (cadence_wrap_mcp_sent_chorus_inv
            mcp_sent dst (MMsgFallbackVote vote) Hin) as Hmcp_in.
        destruct
          (cadence_honest_timer_handler_sent_fallback_sets_path
            now me dst chorus_timer (cls_chorus st)
            (st':=chorus') (outputs:=mcp_outputs) (sent:=mcp_sent)
            (commands:=mcp_commands) vote Hmcp Hmcp_in)
          as [Hpath Hvoter].
        rewrite
          (cadence_finish_chorus_step_chorus
            (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
            (chorus:=chorus') (conductor:=cls_conductor st)
            (acs:=cls_acs st) (outputs:=finished_outputs)
            (st':=finished_state) (sent:=routed_sent)
            (commands:=routed_commands) Hfinish).
        split; assumption.
      }
      {
        exfalso.
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (cadence_open_scheduled_prefix
          network_delta phase_gap clock_epsilon conductor_config
          me (slot_number open_slot)
          (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hopen.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent commands.
      apply List.in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        assert (Hmcp_sent : mcp_sent = []).
        {
          eapply cadence_open_scheduled_prefix_sends_nothing.
          exact Hopen.
        }
        subst mcp_sent.
        cbn [wrap_mcp_sent] in Hin.
        contradiction.
      }
      {
        exfalso.
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct (cadence_acs_handle_decide_timer validators window (cls_acs st))
        as [acs_outputs acs'] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
          (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] routed_commands] eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent commands.
      contradiction.
    }
  Qed.

  Lemma cadence_honest_input_handler_sent_is_fallback_commit
      (me dst : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (msg : McpMessageT) :
    honest_input_handler
      validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_mvba_input valid_mvba_certificate
      me inp st = (outputs, st', sent) ->
    In (dst, msg) sent ->
    exists vote, msg = MMsgFallbackCommitVote vote.
  Proof.
    intros Hhandler Hin.
    destruct inp as [proposal | s | s mb cert]; cbn in Hhandler.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst;
        contradiction.
    }
    {
      destruct (slot_opened s st || slot_resolved s st);
        inversion Hhandler; subst;
        contradiction.
    }
    {
      destruct
        (bool_decide
          (cadence_valid_mvba_input mb = true /\
           valid_mvba_certificate mb cert = true /\
           metablock_slot mb = s /\
           active_participating s st = true /\
           mss_mvba_invoked (get_slot_state s st) = true /\
           slot_finalized s st = false)).
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      inversion Hhandler; subst st' outputs sent.
      unfold broadcast in Hin.
      apply List.in_map_iff in Hin.
      destruct Hin as [receiver [Heq _]].
      inversion Heq; subst.
      eexists.
      reflexivity.
    }
  Qed.

  Lemma cadence_honest_input_handler_sent_fallback_commit_facts
      (me dst : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : FallbackCommitVoteRecordT) :
    honest_input_handler
      validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_mvba_input valid_mvba_certificate
      me inp st = (outputs, st', sent) ->
    In (dst, MMsgFallbackCommitVote vote) sent ->
    exists s mb cert,
      inp = MInputMvbaDecision s mb cert /\
      cadence_valid_mvba_input mb = true /\
      valid_mvba_certificate mb cert = true /\
      metablock_slot mb = s /\
      active_participating s st = true /\
      fallback_commit_vote_voter vote = me /\
      fallback_commit_vote_slot vote = s /\
      fallback_commit_vote_entries vote = metablock_entries mb.
  Proof.
    intros Hhandler Hin.
    destruct inp as [proposal | s | s mb cert]; cbn in Hhandler.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst;
        contradiction.
    }
    {
      destruct (slot_opened s st || slot_resolved s st);
        inversion Hhandler; subst;
        contradiction.
    }
    {
      destruct
        (bool_decide
          (cadence_valid_mvba_input mb = true /\
           valid_mvba_certificate mb cert = true /\
           metablock_slot mb = s /\
           active_participating s st = true /\
           mss_mvba_invoked (get_slot_state s st) = true /\
           slot_finalized s st = false)) eqn:Hguard.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      pose proof (bool_decide_eq_true_1 _ Hguard)
        as [Hvalid_input [Hvalid_cert [Hslot [Hactive _]]]].
      inversion Hhandler; subst st' outputs sent.
      unfold broadcast in Hin.
      apply List.in_map_iff in Hin.
      destruct Hin as [receiver [Heq _]].
      inversion Heq; subst vote.
      exists s, mb, cert.
      repeat split; try assumption; reflexivity.
    }
  Qed.

  Lemma cadence_combined_honest_input_handler_sent_is_fallback_commit
      (me dst : Validator) (inp : CadenceInputT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) (msg : McpMessageT) :
    cadence_honest_input_handler
      validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      me inp st = (outputs, st', sent) ->
    In (dst, CMsgChorus msg) sent ->
    exists vote, msg = MMsgFallbackCommitVote vote.
  Proof.
    intros Hhandler Hin.
    destruct inp as [proposal | now s mb cert].
    {
      cbn [cadence_honest_input_handler] in Hhandler.
      destruct
        (honest_input_handler
          validators cadence_validator_sign_fallback_entry
          cadence_validator_sign_commit_entries
          cadence_valid_mvba_input valid_mvba_certificate
          me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      inversion Hhandler; subst st' outputs sent.
      pose proof
        (cadence_wrap_mcp_sent_chorus_inv mcp_sent dst msg Hin)
        as Hmcp_in.
      exact
        (cadence_honest_input_handler_sent_is_fallback_commit
          me dst (MInputProposal proposal) (cls_chorus st)
          (st':=chorus') (outputs:=mcp_outputs) (sent:=mcp_sent)
          msg Hmcp Hmcp_in).
    }
    {
      cbn [cadence_honest_input_handler] in Hhandler.
      destruct
        (honest_input_handler
          validators cadence_validator_sign_fallback_entry
          cadence_validator_sign_commit_entries
          cadence_valid_mvba_input valid_mvba_certificate
          me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent.
      apply List.in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        pose proof
          (cadence_wrap_mcp_sent_chorus_inv mcp_sent dst msg Hin)
          as Hmcp_in.
        exact
          (cadence_honest_input_handler_sent_is_fallback_commit
            me dst (MInputMvbaDecision s mb cert) (cls_chorus st)
            (st':=chorus') (outputs:=mcp_outputs) (sent:=mcp_sent)
            msg Hmcp Hmcp_in).
      }
      {
        exfalso.
        eapply cadence_finish_chorus_step_no_chorus_sent.
        {
          exact Hfinish.
        }
        {
          exact Hin.
        }
      }
    }
  Qed.

  Lemma cadence_combined_honest_input_handler_sent_fallback_commit_facts
      (me dst : Validator) (inp : CadenceInputT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (vote : FallbackCommitVoteRecordT) :
    cadence_honest_input_handler
      validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      me inp st = (outputs, st', sent) ->
    In (dst, CMsgChorus (MMsgFallbackCommitVote vote)) sent ->
    exists now s mb cert,
      inp = CInputMvbaDecision now s mb cert /\
      cadence_valid_mvba_input mb = true /\
      valid_mvba_certificate mb cert = true /\
      metablock_slot mb = s /\
      active_participating s (cls_chorus st) = true /\
      fallback_commit_vote_voter vote = me /\
      fallback_commit_vote_slot vote = s /\
      fallback_commit_vote_entries vote = metablock_entries mb.
  Proof.
    intros Hhandler Hin.
    destruct inp as [proposal | now s mb cert].
    {
      cbn [cadence_honest_input_handler] in Hhandler.
      destruct
        (honest_input_handler
          validators cadence_validator_sign_fallback_entry
          cadence_validator_sign_commit_entries
          cadence_valid_mvba_input valid_mvba_certificate
          me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      inversion Hhandler; subst st' outputs sent.
      pose proof
        (cadence_wrap_mcp_sent_chorus_inv
          mcp_sent dst (MMsgFallbackCommitVote vote) Hin) as Hmcp_in.
      destruct
        (cadence_honest_input_handler_sent_fallback_commit_facts
          me dst (MInputProposal proposal) (cls_chorus st)
          (st':=chorus') (outputs:=mcp_outputs) (sent:=mcp_sent)
          vote Hmcp Hmcp_in)
        as [s [mb [cert [Heq _]]]].
      discriminate Heq.
    }
    {
      cbn [cadence_honest_input_handler] in Hhandler.
      destruct
        (honest_input_handler
          validators cadence_validator_sign_fallback_entry
          cadence_validator_sign_commit_entries
          cadence_valid_mvba_input valid_mvba_certificate
          me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent.
      apply List.in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        pose proof
          (cadence_wrap_mcp_sent_chorus_inv
            mcp_sent dst (MMsgFallbackCommitVote vote) Hin) as Hmcp_in.
        destruct
          (cadence_honest_input_handler_sent_fallback_commit_facts
            me dst (MInputMvbaDecision s mb cert) (cls_chorus st)
            (st':=chorus') (outputs:=mcp_outputs) (sent:=mcp_sent)
            vote Hmcp Hmcp_in)
          as [s' [mb' [cert'
            [Heq [Hvalid_input [Hvalid_cert
              [Hslot [Hactive
                [Hvoter [Hvote_slot Hentries]]]]]]]]]].
        inversion Heq; subst s' mb' cert'.
        exists now, (metablock_slot mb), mb, cert.
        repeat split; try assumption; reflexivity.
      }
      {
        exfalso.
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
    }
  Qed.

  Lemma cadence_combined_honest_startup_handler_sends_no_chorus
      (me dst : Validator) (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT))
      (msg : McpMessageT) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, commands) ->
    ~ In (dst, CMsgChorus msg) sent.
  Proof.
    intros Hhandler Hin.
    unfold cadence_honest_startup_handler in Hhandler.
    destruct (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'] eqn:Hstartup.
    remember
      (cadence_route_conductor_outputs
        validators conductor_config acs_decision_delay
        me 0 conductor_outputs conductor' (cls_acs st))
      as routed eqn:Hrouted.
    inversion Hhandler; subst st' outputs sent commands.
    subst routed.
    eapply cadence_route_conductor_outputs_no_chorus_sent.
    exact Hin.
  Qed.

  Lemma cadence_concrete_honest_net_handler_sent_commit_facts
      (now : LocalTime) (me src dst : Validator) (msg : CadenceMessageT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (vote : CommitVoteRecordT) :
    @net_handlers CadenceConcreteTimedParamsT
      now me src msg (CadenceHonestNodeState st) = (outputs, d, sent) ->
    In (dst, CMsgChorus (MMsgCommitVote vote)) sent ->
    exists st' mb,
      d = CadenceHonestNodeState st' /\
      cadence_valid_fast_metablock mb = true /\
      metablock_slot mb = commit_vote_slot vote /\
      commit_vote_entries vote = metablock_entries mb /\
      In
        (dst,
         CMsgChorus (MMsgFastBlock (commit_vote_slot vote) mb))
        sent /\
      commit_vote_voter vote = me /\
      active_participating
        (commit_vote_slot vote) (cls_chorus st) = true /\
      mss_path_vote
        (get_slot_state (commit_vote_slot vote) (cls_chorus st)) =
        PathVoteNone /\
      mss_path_vote
        (get_slot_state (commit_vote_slot vote) (cls_chorus st')) =
        PathVoteFast.
  Proof.
    intros Hhandler Hin.
    cbn in Hhandler.
    unfold cadence_net_handler in Hhandler.
    destruct
      (cadence_honest_net_handler
        validators network_delta
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        cadence_validator_sign_entry cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_validator_sign_commit_entries
        valid_chunk_message valid_vote_message cadence_valid_fast_metablock
        cadence_valid_commit_vote cadence_valid_fast_commit_certificate
        valid_fallback_vote cadence_valid_mvba_input
        cadence_try_fast_metablock cadence_try_fast_commit_certificate
        cadence_try_fallback_metablock conductor_config acs_decision_delay
        now me src msg st)
      as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst d outputs sent.
    destruct
      (cadence_combined_honest_net_handler_sent_commit_facts
        now me src dst msg st (st':=honest_state')
        (outputs:=honest_outputs) (sent:=honest_sent)
        vote Hhonest Hin)
      as [mb [Hvalid [Hslot [Hentries
        [Hfast_block [Hvoter [Hactive [Hbefore Hafter]]]]]]]].
    exists honest_state', mb.
    repeat split; try assumption; reflexivity.
  Qed.

  Lemma cadence_concrete_honest_net_handler_sent_commit_sets_fast_path
      (now : LocalTime) (me src dst : Validator) (msg : CadenceMessageT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (vote : CommitVoteRecordT) :
    @net_handlers CadenceConcreteTimedParamsT
      now me src msg (CadenceHonestNodeState st) = (outputs, d, sent) ->
    In (dst, CMsgChorus (MMsgCommitVote vote)) sent ->
    exists st',
      d = CadenceHonestNodeState st' /\
      mss_path_vote
        (get_slot_state (commit_vote_slot vote) (cls_chorus st')) =
        PathVoteFast.
  Proof.
    intros Hhandler Hin.
    destruct
      (cadence_concrete_honest_net_handler_sent_commit_facts
        now me src dst msg st (d:=d)
        (outputs:=outputs) (sent:=sent) vote Hhandler Hin)
      as [st' [mb [Hd Hfacts]]].
    destruct Hfacts as [_ [_ [_ [_ [_ [_ [_ Hpath]]]]]]].
    exists st'.
    split; assumption.
  Qed.

  Lemma cadence_concrete_honest_net_handler_sent_fallback_sets_path
      (now : LocalTime) (me src dst : Validator) (msg : CadenceMessageT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (vote : FallbackVoteMessageT) :
    @net_handlers CadenceConcreteTimedParamsT
      now me src msg (CadenceHonestNodeState st) = (outputs, d, sent) ->
    In (dst, CMsgChorus (MMsgFallbackVote vote)) sent ->
    exists st',
      d = CadenceHonestNodeState st' /\
      mss_path_vote
        (get_slot_state (fallback_vote_slot vote) (cls_chorus st')) =
        PathVoteFallback /\
      fallback_vote_voter vote = me.
  Proof.
    intros Hhandler Hin.
    cbn in Hhandler.
    unfold cadence_net_handler in Hhandler.
    destruct
      (cadence_honest_net_handler
        validators network_delta
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        cadence_validator_sign_entry cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_validator_sign_commit_entries
        valid_chunk_message valid_vote_message cadence_valid_fast_metablock
        cadence_valid_commit_vote cadence_valid_fast_commit_certificate
        valid_fallback_vote cadence_valid_mvba_input
        cadence_try_fast_metablock cadence_try_fast_commit_certificate
        cadence_try_fallback_metablock conductor_config acs_decision_delay
        now me src msg st)
      as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst d outputs sent.
    exists honest_state'.
    split.
    {
      reflexivity.
    }
    {
      eapply cadence_combined_honest_net_handler_sent_fallback_sets_path;
        eauto.
    }
  Qed.

  Lemma cadence_concrete_honest_input_handler_sent_is_fallback_commit
      (me dst : Validator) (inp : CadenceInputT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) (msg : McpMessageT) :
    @input_handlers CadenceConcreteTimedParamsT
      me inp (CadenceHonestNodeState st) = (outputs, d, sent) ->
    In (dst, CMsgChorus msg) sent ->
    exists st' vote,
      d = CadenceHonestNodeState st' /\
      msg = MMsgFallbackCommitVote vote.
  Proof.
    intros Hhandler Hin.
    cbn in Hhandler.
    unfold cadence_input_handler in Hhandler.
    destruct
      (cadence_honest_input_handler
        validators cadence_validator_sign_fallback_entry
        cadence_validator_sign_commit_entries
        cadence_valid_mvba_input valid_mvba_certificate
        conductor_config acs_decision_delay me inp st)
      as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst d outputs sent.
    destruct
      (cadence_combined_honest_input_handler_sent_is_fallback_commit
        me dst inp st (st':=honest_state') (outputs:=honest_outputs)
        (sent:=honest_sent) msg
        Hhonest Hin) as [vote Heq].
    exists honest_state', vote.
    split; [reflexivity | exact Heq].
  Qed.

  Lemma cadence_concrete_honest_startup_handler_sends_no_chorus
      (me dst : Validator) (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT)) (msg : McpMessageT) :
    @startup_handler CadenceConcreteTimedParamsT
      me (CadenceHonestNodeState st) = (outputs, d, sent, commands) ->
    ~ In (dst, CMsgChorus msg) sent.
  Proof.
    intros Hhandler Hin.
    cbn [cadence_startup_handler cadence_honest_startup_handler] in Hhandler.
    inversion Hhandler; subst d outputs sent commands.
    eapply cadence_route_conductor_outputs_no_chorus_sent.
    exact Hin.
  Qed.

  Lemma cadence_concrete_honest_timer_handler_sends_no_commit_vote
      (now : LocalTime) (me dst : Validator) (tm : CadenceTimerT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT))
      (vote : CommitVoteRecordT) :
    @handle_timer CadenceConcreteTimedParamsT
      now me tm (CadenceHonestNodeState st) = (outputs, d, sent, commands) ->
    ~ In (dst, CMsgChorus (MMsgCommitVote vote)) sent.
  Proof.
    intros Hhandler Hin.
    cbn in Hhandler.
    unfold cadence_timer_handler in Hhandler.
    destruct
      (cadence_honest_timer_handler
        validators network_delta phase_gap clock_epsilon
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root
        cadence_validator_sign_proposal_root cadence_validator_sign_entry
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock conductor_config acs_decision_delay
        now me tm st)
      as [[[honest_outputs honest_state'] honest_sent] honest_commands]
      eqn:Hhonest.
    inversion Hhandler; subst d outputs sent commands.
    eapply cadence_combined_honest_timer_handler_sends_no_commit_vote; eauto.
  Qed.

  Lemma cadence_concrete_honest_timer_handler_sent_fallback_sets_path
      (now : LocalTime) (me dst : Validator) (tm : CadenceTimerT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT))
      (vote : FallbackVoteMessageT) :
    @handle_timer CadenceConcreteTimedParamsT
      now me tm (CadenceHonestNodeState st) = (outputs, d, sent, commands) ->
    In (dst, CMsgChorus (MMsgFallbackVote vote)) sent ->
    exists st',
      d = CadenceHonestNodeState st' /\
      mss_path_vote
        (get_slot_state (fallback_vote_slot vote) (cls_chorus st')) =
        PathVoteFallback /\
      fallback_vote_voter vote = me.
  Proof.
    intros Hhandler Hin.
    cbn in Hhandler.
    unfold cadence_timer_handler in Hhandler.
    destruct
      (cadence_honest_timer_handler
        validators network_delta phase_gap clock_epsilon
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root
        cadence_validator_sign_proposal_root cadence_validator_sign_entry
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock conductor_config acs_decision_delay
        now me tm st)
      as [[[honest_outputs honest_state'] honest_sent] honest_commands]
      eqn:Hhonest.
    inversion Hhandler; subst d outputs sent commands.
    exists honest_state'.
    split.
    {
      reflexivity.
    }
    {
      eapply cadence_combined_honest_timer_handler_sent_fallback_sets_path;
        eauto.
    }
  Qed.

  Lemma cadence_timed_step_honest_commit_packet_facts
      (net net' : CadenceConcreteNetworkT) (ev : CadenceConcreteEventT)
      (packet : CadenceConcretePacketT) (vote : CommitVoteRecordT)
      (st : CadenceLocalStateT) :
    @timed_step CadenceConcreteTimedParamsT net net' ev ->
    tn_state net (tp_sender packet) = CadenceHonestNodeState st ->
    In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) ->
    tp_body packet = CMsgChorus (MMsgCommitVote vote) ->
    exists st' mb fast_packet,
      tn_state net' (tp_sender packet) = CadenceHonestNodeState st' /\
      cadence_valid_fast_metablock mb = true /\
      metablock_slot mb = commit_vote_slot vote /\
      commit_vote_entries vote = metablock_entries mb /\
      In fast_packet
        (@event_sent_packets CadenceConcreteTimedParamsT ev) /\
      tp_body fast_packet =
        CMsgChorus (MMsgFastBlock (commit_vote_slot vote) mb) /\
      commit_vote_voter vote = tp_sender packet /\
      active_participating
        (commit_vote_slot vote) (cls_chorus st) = true /\
      mss_path_vote
        (get_slot_state (commit_vote_slot vote) (cls_chorus st)) =
        PathVoteNone /\
      mss_path_vote
        (get_slot_state (commit_vote_slot vote) (cls_chorus st')) =
        PathVoteFast.
  Proof.
    intros Hstep Hstate Hpacket Hbody.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs d sent new_packets
        next_id' Htime Hqueue Hstarted Hhandler Htag
      | net0 event_time node inp outputs d sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_empty Htag
      | net0 event_time node inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htimers Htag
      | net0 event_time node outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent
        timer_commands new_packets next_id' Htime Htimers Hstarted
        Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hqueue
      | net0 event_time Htime ];
      autorewrite with timed_network_state in *.
    {
      cbn [event_sent_packets] in Hpacket.
      destruct
        (net_timer_commands
          (local_time (tp_dst delivered) event_time)
          (tp_dst delivered) (tp_src delivered) (tp_body delivered)
          (tn_state net0 (tp_dst delivered)));
        cbn in Hpacket.
      all:
        pose proof
          (@tag_packets_from_sender CadenceConcreteTimedParamsT
            event_time (tn_next_id net0) (tp_dst delivered) sent
            new_packets next_id' packet Htag Hpacket) as Hsender;
        destruct
          (@tag_packets_from_in CadenceConcreteTimedParamsT
            event_time (tn_next_id net0) (tp_dst delivered) sent
            new_packets next_id' packet Htag Hpacket)
          as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]];
        rewrite Hsender in Hstate;
        rewrite Hstate in Hhandler;
        rewrite Hbody in Hpacket_body;
        subst body dst;
        destruct
          (cadence_concrete_honest_net_handler_sent_commit_facts
            (local_time (tp_dst delivered) event_time)
            (tp_dst delivered) (tp_src delivered) (tp_dst packet)
            (tp_body delivered) st (d:=d) (outputs:=outputs) (sent:=sent)
            vote Hhandler Hin)
          as [st' [mb [Hd [Hvalid [Hslot [Hentries
            [Hfast_block [Hvoter [Hactive [Hbefore Hafter]]]]]]]]]];
        destruct
          (@tag_packets_from_out CadenceConcreteTimedParamsT
            event_time (tn_next_id net0) (tp_dst delivered) sent
            new_packets next_id' (tp_dst packet)
            (CMsgChorus (MMsgFastBlock (commit_vote_slot vote) mb))
            Htag Hfast_block)
          as [fast_packet
            [Hfast_packet [_Hfast_src [_Hfast_dst
              [Hfast_body _Hfast_sent_at]]]]];
        exists st', mb, fast_packet;
        cbn [event_sent_packets];
        repeat split;
        try assumption;
        [ rewrite Hsender, update_node_state_eq, Hd; reflexivity
        | rewrite Hsender; exact Hvoter ].
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      destruct
        (cadence_concrete_honest_input_handler_sent_is_fallback_commit
          node (tp_dst packet) inp st (d:=d) (outputs:=outputs) (sent:=sent)
          (MMsgCommitVote vote) Hhandler Hin)
        as [st' [fallback_vote [_ Heq]]].
      discriminate Heq.
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      destruct
        (cadence_concrete_honest_input_handler_sent_is_fallback_commit
          node (tp_dst packet) inp st (d:=d) (outputs:=outputs) (sent:=sent)
          (MMsgCommitVote vote) Hhandler Hin)
        as [st' [fallback_vote [_ Heq]]].
      discriminate Heq.
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      exfalso.
      eapply cadence_concrete_honest_startup_handler_sends_no_chorus;
        eauto.
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) (st_owner scheduled) sent
          new_packets next_id' packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) (st_owner scheduled) sent
          new_packets next_id' packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      exfalso.
      eapply cadence_concrete_honest_timer_handler_sends_no_commit_vote;
        eauto.
    }
    all: cbn [event_sent_packets] in Hpacket; contradiction.
  Qed.

  Lemma cadence_timed_step_honest_commit_packet_sets_fast_path
      (net net' : CadenceConcreteNetworkT) (ev : CadenceConcreteEventT)
      (packet : CadenceConcretePacketT) (vote : CommitVoteRecordT)
      (st : CadenceLocalStateT) :
    @timed_step CadenceConcreteTimedParamsT net net' ev ->
    tn_state net (tp_sender packet) = CadenceHonestNodeState st ->
    In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) ->
    tp_body packet = CMsgChorus (MMsgCommitVote vote) ->
    exists st',
      tn_state net' (tp_sender packet) = CadenceHonestNodeState st' /\
      mss_path_vote
        (get_slot_state (commit_vote_slot vote) (cls_chorus st')) =
        PathVoteFast.
  Proof.
    intros Hstep Hstate Hpacket Hbody.
    destruct
      (cadence_timed_step_honest_commit_packet_facts
        (net:=net) (net':=net') (ev:=ev) packet (vote:=vote) (st:=st)
        Hstep Hstate Hpacket Hbody)
      as [st' [mb [fast_packet [Hstate' Hfacts]]]].
    destruct Hfacts as [_ [_ [_ [_ [_ [_ [_ [_ Hpath]]]]]]]].
    exists st'.
    split; assumption.
  Qed.

  Lemma cadence_timed_step_honest_fallback_packet_sets_path
      (net net' : CadenceConcreteNetworkT) (ev : CadenceConcreteEventT)
      (packet : CadenceConcretePacketT) (vote : FallbackVoteMessageT)
      (st : CadenceLocalStateT) :
    @timed_step CadenceConcreteTimedParamsT net net' ev ->
    tn_state net (tp_sender packet) = CadenceHonestNodeState st ->
    In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) ->
    tp_body packet = CMsgChorus (MMsgFallbackVote vote) ->
    exists st',
      tn_state net' (tp_sender packet) = CadenceHonestNodeState st' /\
      mss_path_vote
        (get_slot_state (fallback_vote_slot vote) (cls_chorus st')) =
        PathVoteFallback /\
      fallback_vote_voter vote = tp_sender packet.
  Proof.
    intros Hstep Hstate Hpacket Hbody.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs d sent new_packets
        next_id' Htime Hqueue Hstarted Hhandler Htag
      | net0 event_time node inp outputs d sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_empty Htag
      | net0 event_time node inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htimers Htag
      | net0 event_time node outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent
        timer_commands new_packets next_id' Htime Htimers Hstarted
        Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hqueue
      | net0 event_time Htime ];
      autorewrite with timed_network_state in *.
    {
      cbn [event_sent_packets] in Hpacket.
      destruct
        (net_timer_commands
          (local_time (tp_dst delivered) event_time)
          (tp_dst delivered) (tp_src delivered) (tp_body delivered)
          (tn_state net0 (tp_dst delivered)));
        cbn in Hpacket.
      all:
        pose proof
          (@tag_packets_from_sender CadenceConcreteTimedParamsT
            event_time (tn_next_id net0) (tp_dst delivered) sent
            new_packets next_id' packet Htag Hpacket) as Hsender;
        destruct
          (@tag_packets_from_in CadenceConcreteTimedParamsT
            event_time (tn_next_id net0) (tp_dst delivered) sent
            new_packets next_id' packet Htag Hpacket)
          as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]];
        rewrite Hsender in Hstate;
        rewrite Hstate in Hhandler;
        rewrite Hbody in Hpacket_body;
        subst body dst;
        destruct
          (cadence_concrete_honest_net_handler_sent_fallback_sets_path
            (local_time (tp_dst delivered) event_time)
            (tp_dst delivered) (tp_src delivered) (tp_dst packet)
            (tp_body delivered) st (d:=d) (outputs:=outputs) (sent:=sent)
            vote Hhandler Hin)
          as [st' [Hd [Hpath Hvoter]]];
        exists st';
        repeat split;
        try assumption;
        [ rewrite Hsender, update_node_state_eq, Hd; reflexivity
        | rewrite Hsender; exact Hvoter ].
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      destruct
        (cadence_concrete_honest_input_handler_sent_is_fallback_commit
          node (tp_dst packet) inp st (d:=d) (outputs:=outputs) (sent:=sent)
          (MMsgFallbackVote vote) Hhandler Hin)
        as [st' [fallback_vote [_ Heq]]].
      discriminate Heq.
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      destruct
        (cadence_concrete_honest_input_handler_sent_is_fallback_commit
          node (tp_dst packet) inp st (d:=d) (outputs:=outputs) (sent:=sent)
          (MMsgFallbackVote vote) Hhandler Hin)
        as [st' [fallback_vote [_ Heq]]].
      discriminate Heq.
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      exfalso.
      eapply cadence_concrete_honest_startup_handler_sends_no_chorus;
        eauto.
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) (st_owner scheduled) sent
          new_packets next_id' packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) (st_owner scheduled) sent
          new_packets next_id' packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      destruct
        (cadence_concrete_honest_timer_handler_sent_fallback_sets_path
          (local_time (st_owner scheduled) event_time)
          (st_owner scheduled) (tp_dst packet) (st_timer scheduled) st
          (d:=d) (outputs:=outputs) (sent:=sent) (commands:=timer_commands)
          vote Hhandler Hin)
        as [st' [Hd [Hpath Hvoter]]].
      exists st'.
      repeat split; try assumption.
      {
        rewrite Hsender, update_node_state_eq, Hd.
        reflexivity.
      }
      {
        rewrite Hsender.
        exact Hvoter.
      }
    }
    all: cbn [event_sent_packets] in Hpacket; contradiction.
  Qed.

  Lemma cadence_initialized_honest_commit_packet_source
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (ev : CadenceConcreteEventT) (packet : CadenceConcretePacketT)
      (vote : CommitVoteRecordT) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    node_is_honest (tp_sender packet) = true ->
    In ev tr ->
    In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) ->
    tp_body packet = CMsgChorus (MMsgCommitVote vote) ->
    exists mb fast_packet,
      cadence_valid_fast_metablock mb = true /\
      metablock_slot mb = commit_vote_slot vote /\
      commit_vote_entries vote = metablock_entries mb /\
      commit_vote_voter vote = tp_sender packet /\
      In fast_packet
        (@event_sent_packets CadenceConcreteTimedParamsT ev) /\
      tp_body fast_packet =
        CMsgChorus (MMsgFastBlock (commit_vote_slot vote) mb).
  Proof.
    intros Hexec Hhonest Hev Hpacket Hbody.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step CadenceConcreteTimedParamsT
        (@timed_init_network CadenceConcreteTimedParamsT) net tr ev
        Hexec Hev)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    pose proof
      (cadence_timed_step_star_preserves_network_state_shape_consistent
        Hprefix cadence_initial_network_state_shape_consistent)
      as Hshape.
    specialize (Hshape (tp_sender packet)).
    destruct (tn_state net_before (tp_sender packet))
      as [st_before | byzantine_state] eqn:Hstate.
    2: {
      cbn [cadence_node_state_shape_consistent] in Hshape.
      rewrite Hhonest in Hshape.
      discriminate Hshape.
    }
    destruct
      (cadence_timed_step_honest_commit_packet_facts
        (net:=net_before) (net':=net_after) (ev:=ev)
        packet (vote:=vote) (st:=st_before) Hstep Hstate Hpacket Hbody)
      as [st_after [mb [fast_packet [Hstate_after
        [Hvalid [Hslot [Hentries [Hfast_packet [Hfast_body
          [Hvoter [Hactive [Hbefore Hafter]]]]]]]]]]]].
    exists mb, fast_packet.
    repeat split; assumption.
  Qed.

  Lemma cadence_initialized_honest_commit_packet_final_fast_path
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (ev : CadenceConcreteEventT) (packet : CadenceConcretePacketT)
      (vote : CommitVoteRecordT) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    node_is_honest (tp_sender packet) = true ->
    In ev tr ->
    In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) ->
    tp_body packet = CMsgChorus (MMsgCommitVote vote) ->
    exists st,
      tn_state net (tp_sender packet) = CadenceHonestNodeState st /\
      mss_path_vote
        (get_slot_state (commit_vote_slot vote) (cls_chorus st)) =
        PathVoteFast.
  Proof.
    intros Hexec Hhonest Hev Hpacket Hbody.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step CadenceConcreteTimedParamsT
        (@timed_init_network CadenceConcreteTimedParamsT) net tr ev
        Hexec Hev)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    pose proof
      (cadence_timed_step_star_preserves_network_state_shape_consistent
        Hprefix cadence_initial_network_state_shape_consistent)
      as Hshape.
    specialize (Hshape (tp_sender packet)).
    destruct (tn_state net_before (tp_sender packet))
      as [st_before | byzantine_state] eqn:Hstate.
    2: {
      cbn [cadence_node_state_shape_consistent] in Hshape.
      rewrite Hhonest in Hshape.
      discriminate Hshape.
    }
    destruct
      (cadence_timed_step_honest_commit_packet_sets_fast_path
        (net:=net_before) (net':=net_after) (ev:=ev)
        packet (vote:=vote) (st:=st_before) Hstep Hstate Hpacket Hbody)
      as [st_after [Hstate_after Hpath_after]].
    assert (Hvoted :
      mss_path_vote
        (get_slot_state (commit_vote_slot vote) (cls_chorus st_after)) <>
      PathVoteNone).
    {
      rewrite Hpath_after.
      discriminate.
    }
    destruct
      (cadence_timed_step_star_honest_path_vote_sticky
        (net:=net_after) (net':=net) (tr:=post)
        (tp_sender packet) (commit_vote_slot vote) (st:=st_after)
        Hsuffix Hstate_after Hvoted)
      as [st_final [Hstate_final Hpath_final]].
    exists st_final.
    split.
    {
      exact Hstate_final.
    }
    {
      rewrite Hpath_final.
      exact Hpath_after.
    }
  Qed.

  Lemma cadence_initialized_honest_fallback_packet_final_fallback_path
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (ev : CadenceConcreteEventT) (packet : CadenceConcretePacketT)
      (vote : FallbackVoteMessageT) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    node_is_honest (tp_sender packet) = true ->
    In ev tr ->
    In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) ->
    tp_body packet = CMsgChorus (MMsgFallbackVote vote) ->
    exists st,
      tn_state net (tp_sender packet) = CadenceHonestNodeState st /\
      mss_path_vote
        (get_slot_state (fallback_vote_slot vote) (cls_chorus st)) =
        PathVoteFallback /\
      fallback_vote_voter vote = tp_sender packet.
  Proof.
    intros Hexec Hhonest Hev Hpacket Hbody.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step CadenceConcreteTimedParamsT
        (@timed_init_network CadenceConcreteTimedParamsT) net tr ev
        Hexec Hev)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    pose proof
      (cadence_timed_step_star_preserves_network_state_shape_consistent
        Hprefix cadence_initial_network_state_shape_consistent)
      as Hshape.
    specialize (Hshape (tp_sender packet)).
    destruct (tn_state net_before (tp_sender packet))
      as [st_before | byzantine_state] eqn:Hstate.
    2: {
      cbn [cadence_node_state_shape_consistent] in Hshape.
      rewrite Hhonest in Hshape.
      discriminate Hshape.
    }
    destruct
      (cadence_timed_step_honest_fallback_packet_sets_path
        (net:=net_before) (net':=net_after) (ev:=ev)
        packet (vote:=vote) (st:=st_before) Hstep Hstate Hpacket Hbody)
      as [st_after [Hstate_after [Hpath_after Hvoter]]].
    assert (Hvoted :
      mss_path_vote
        (get_slot_state (fallback_vote_slot vote) (cls_chorus st_after)) <>
      PathVoteNone).
    {
      rewrite Hpath_after.
      discriminate.
    }
    destruct
      (cadence_timed_step_star_honest_path_vote_sticky
        (net:=net_after) (net':=net) (tr:=post)
        (tp_sender packet) (fallback_vote_slot vote) (st:=st_after)
        Hsuffix Hstate_after Hvoted)
      as [st_final [Hstate_final Hpath_final]].
    exists st_final.
    repeat split; try assumption.
    rewrite Hpath_final.
    exact Hpath_after.
  Qed.

  Lemma cadence_initialized_honest_fast_fallback_path_exclusive
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (fast_ev fallback_ev : CadenceConcreteEventT)
      (fast_packet fallback_packet : CadenceConcretePacketT)
      (fast_vote : CommitVoteRecordT) (fallback_vote : FallbackVoteMessageT) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    node_is_honest (tp_sender fast_packet) = true ->
    tp_sender fallback_packet = tp_sender fast_packet ->
    commit_vote_slot fast_vote = fallback_vote_slot fallback_vote ->
    In fast_ev tr ->
    In fast_packet
      (@event_sent_packets CadenceConcreteTimedParamsT fast_ev) ->
    tp_body fast_packet = CMsgChorus (MMsgCommitVote fast_vote) ->
    In fallback_ev tr ->
    In fallback_packet
      (@event_sent_packets CadenceConcreteTimedParamsT fallback_ev) ->
    tp_body fallback_packet = CMsgChorus (MMsgFallbackVote fallback_vote) ->
    False.
  Proof.
    intros Hexec Hhonest Hsender Hslot
      Hfast_ev Hfast_packet Hfast_body
      Hfallback_ev Hfallback_packet Hfallback_body.
    destruct
      (cadence_initialized_honest_commit_packet_final_fast_path
        (tr:=tr) (net:=net) fast_ev fast_packet (vote:=fast_vote)
        Hexec Hhonest
        Hfast_ev Hfast_packet Hfast_body)
      as [fast_state [Hfast_state Hfast_path]].
    assert (Hfallback_honest :
      node_is_honest (tp_sender fallback_packet) = true).
    {
      rewrite Hsender.
      exact Hhonest.
    }
    destruct
      (cadence_initialized_honest_fallback_packet_final_fallback_path
        (tr:=tr) (net:=net) fallback_ev fallback_packet
        (vote:=fallback_vote) Hexec
        Hfallback_honest Hfallback_ev Hfallback_packet Hfallback_body)
      as [fallback_state
        [Hfallback_state [Hfallback_path Hfallback_voter]]].
    rewrite Hsender in Hfallback_state.
    rewrite Hfast_state in Hfallback_state.
    inversion Hfallback_state; subst fallback_state.
    rewrite Hslot in Hfast_path.
    rewrite Hfast_path in Hfallback_path.
    discriminate Hfallback_path.
  Qed.

  Inductive cadence_honest_finalization_source
      (pv : @ProposalVector Validator Payload)
      (sent : list (Validator * McpMessageT)) : Prop :=
  | CadenceHonestFinalizationFast
      (s : SlotT) (entries : list EntryT) (cert : FastCommitCertT) :
      cadence_valid_fast_commit_certificate s entries cert = true ->
      pv = recover_proposals s entries ->
      (forall dst,
        In dst validators ->
        In (dst, MMsgFastCommitQC s entries cert) sent) ->
      cadence_honest_finalization_source
  | CadenceHonestFinalizationFallback
      (s : SlotT) (entries : list EntryT)
      (cert : list FallbackCommitVoteRecordT) :
      fallback_commit_certificate_valid
        validators cadence_validator_sign_fallback_entry
        cadence_validator_sign_commit_entries s entries cert = true ->
      pv = recover_proposals s entries ->
      (forall dst,
        In dst validators ->
        In (dst, MMsgFallbackCommitQC s entries cert) sent) ->
      cadence_honest_finalization_source.

  Lemma cadence_honest_net_handler_finalization_source
      (handler_phase_gap : nat)
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (pv : @ProposalVector Validator Payload) :
    honest_net_handler
      validators handler_phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    In (MOutputFinalized pv) outputs ->
    @cadence_honest_finalization_source pv sent.
  Proof.
    destruct msg as
      [chunk | vote | fast_slot fast_mb | vote |
       qc_slot qc_entries qc_cert | vote | vote |
       qc_slot qc_entries qc_cert | commit_slot commit_mb commit_cert];
      cbn [honest_net_handler].
    all: intros Hhandler Hfinalized.
    all: try
      (repeat
        match goal with
        | |- context[if ?test then _ else _] => destruct test eqn:?
        | H : context[if ?test then _ else _] |- _ => destruct test eqn:?
        | H : context[match ?value with _ => _ end] |- _ =>
            destruct value eqn:?
        | H : (_, _, _) = (_, _, _) |- _ => inversion H; subst; clear H
        end;
       cbn in Hfinalized;
       contradiction).
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true));
        cbn in Hhandler.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      set (slot_state0 := get_slot_state (vote_message_slot vote) st).
      set (slot_state :=
        if vote_seen vote (mss_votes slot_state0)
        then slot_state0
        else record_vote vote slot_state0).
      fold slot_state0 slot_state in Hhandler.
      destruct
        (cadence_try_fast_metablock
           (vote_message_slot vote) (mss_votes slot_state))
        as [mb |] eqn:Hfast;
        cbn in Hhandler.
      {
        destruct
          (bool_decide
             (metablock_for_slot (vote_message_slot vote) mb = true /\
              cadence_valid_fast_metablock mb = true));
          cbn in Hhandler.
        {
          pose proof
            (@process_fast_metablock_and_due_mvba_no_finalized_output
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCertT MvbaCert _
               validators handler_phase_gap recover_proposals
               cadence_validator_sign_commit_entries
               cadence_valid_fast_metablock cadence_valid_mvba_input
               cadence_try_fallback_metablock
               me now (vote_message_slot vote) mb slot_state pv)
            as Hnone.
          destruct
            (process_fast_metablock_and_due_mvba
               validators handler_phase_gap recover_proposals
               cadence_validator_sign_commit_entries
               cadence_valid_fast_metablock cadence_valid_mvba_input
               cadence_try_fallback_metablock
               me now (vote_message_slot vote) mb slot_state)
            as [[slot_state' fast_outputs] fast_sent].
          inversion Hhandler; subst.
          exfalso.
          exact (Hnone Hfinalized).
        }
        {
          pose proof
            (@slot_phase_step_no_finalized_output
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCertT MvbaCert _
               validators handler_phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root cadence_validator_sign_entry
               cadence_validator_sign_fallback_entry
               cadence_validator_sign_fallback_slot
               cadence_valid_fast_metablock cadence_valid_mvba_input
               cadence_try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st) pv)
            as Hnone.
          destruct
            (slot_phase_step
               validators handler_phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root cadence_validator_sign_entry
               cadence_validator_sign_fallback_entry
               cadence_validator_sign_fallback_slot
               cadence_valid_fast_metablock cadence_valid_mvba_input
               cadence_try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[phase_outputs phase_state] phase_sent].
          inversion Hhandler; subst.
          exfalso.
          exact (Hnone Hfinalized).
        }
      }
      {
        pose proof
          (@slot_phase_step_no_finalized_output
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCertT MvbaCert _
             validators handler_phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root cadence_validator_sign_entry
             cadence_validator_sign_fallback_entry
             cadence_validator_sign_fallback_slot
             cadence_valid_fast_metablock cadence_valid_mvba_input
             cadence_try_fallback_metablock
             me now (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st) pv)
          as Hnone.
        destruct
          (slot_phase_step
             validators handler_phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root cadence_validator_sign_entry
             cadence_validator_sign_fallback_entry
             cadence_validator_sign_fallback_slot
             cadence_valid_fast_metablock cadence_valid_mvba_input
             cadence_try_fallback_metablock
             me now (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[phase_outputs phase_state] phase_sent].
        inversion Hhandler; subst.
        exfalso.
        exact (Hnone Hfinalized).
      }
    }
    {
      destruct
        (bool_decide
           (cadence_valid_fast_metablock fast_mb = true /\
            metablock_slot fast_mb = fast_slot /\
            active_participating fast_slot st = true));
        cbn in Hhandler.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      pose proof
        (@process_fast_metablock_and_due_mvba_no_finalized_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators handler_phase_gap recover_proposals
           cadence_validator_sign_commit_entries
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           me now fast_slot fast_mb (get_slot_state fast_slot st) pv)
        as Hnone.
      destruct
        (process_fast_metablock_and_due_mvba
           validators handler_phase_gap recover_proposals
           cadence_validator_sign_commit_entries
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           me now fast_slot fast_mb (get_slot_state fast_slot st))
        as [[slot_state' fast_outputs] fast_sent].
      inversion Hhandler; subst.
      exfalso.
      exact (Hnone Hfinalized).
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            cadence_valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false));
        cbn in Hhandler.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      set (slot_state :=
        record_commit_vote vote
          (get_slot_state (commit_vote_slot vote) st)).
      fold slot_state in Hhandler.
      destruct
        (cadence_try_fast_commit_certificate
           (commit_vote_slot vote) (commit_vote_entries vote)
           (mss_commit_votes slot_state))
        as [cert |] eqn:Hcert;
        cbn in Hhandler.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      destruct
        (bool_decide
           (cadence_valid_fast_commit_certificate
              (commit_vote_slot vote) (commit_vote_entries vote) cert = true))
        eqn:Hvalid;
        cbn [emit_commit_outputs] in Hhandler.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      inversion Hhandler; subst.
      cbn in Hfinalized.
      destruct Hfinalized as [Hpv | [Himpossible | [Himpossible | []]]].
      2-3: discriminate Himpossible.
      inversion Hpv; subst pv.
      apply bool_decide_eq_true_1 in Hvalid.
      econstructor.
      { exact Hvalid. }
      { pose proof
          (@metablock_entries_fast_qc_entries
             Validator Root Sig
             (commit_vote_slot vote) (commit_vote_entries vote))
          as Hentries.
        f_equal.
        exact Hentries. }
      { intros dst Hdst.
        unfold broadcast.
        apply List.in_map_iff.
        exists dst.
        split; [reflexivity | exact Hdst]. }
    }
    {
      destruct
        (bool_decide
           (cadence_valid_fast_commit_certificate
              qc_slot qc_entries qc_cert = true /\
            slot_finalized qc_slot st = false /\
            slot_skipped qc_slot st = false))
        eqn:Hvalid;
        cbn [emit_commit_outputs] in Hhandler.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      inversion Hhandler; subst.
      cbn in Hfinalized.
      destruct Hfinalized as [Hpv | [Himpossible | [Himpossible | []]]].
      2-3: discriminate Himpossible.
      inversion Hpv; subst pv.
      apply bool_decide_eq_true_1 in Hvalid as [Hcert _].
      econstructor.
      { exact Hcert. }
      { pose proof
          (@metablock_entries_fast_qc_entries
             Validator Root Sig qc_slot qc_entries)
          as Hentries.
        f_equal.
        exact Hentries. }
      { intros dst Hdst.
        unfold broadcast.
        apply List.in_map_iff.
        exists dst.
        split; [reflexivity | exact Hdst]. }
    }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true /\
            fallback_vote_seen vote
              (mss_fallback_votes
                 (get_slot_state (fallback_vote_slot vote) st)) = false));
        cbn in Hhandler.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      set (slot_state :=
        record_fallback_vote vote
          (get_slot_state (fallback_vote_slot vote) st)).
      fold slot_state in Hhandler.
      pose proof
        (@slot_phase_step_no_finalized_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators handler_phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           me now (fallback_vote_slot vote)
           (put_slot_state (fallback_vote_slot vote) slot_state st) pv)
        as Hnone.
      destruct
        (slot_phase_step
           validators handler_phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           me now (fallback_vote_slot vote)
           (put_slot_state (fallback_vote_slot vote) slot_state st))
        as [[phase_outputs phase_state] phase_sent].
      inversion Hhandler; subst.
      exfalso.
      exact (Hnone Hfinalized).
    }
    {
      destruct
        (bool_decide
           (validator_member validators
              (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              cadence_validator_sign_fallback_entry
              cadence_validator_sign_commit_entries
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true /\
            fallback_commit_vote_seen vote
              (mss_fallback_commit_votes
                 (get_slot_state (fallback_commit_vote_slot vote) st)) = false));
        cbn in Hhandler.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      set (slot_state :=
        record_fallback_commit_vote vote
          (get_slot_state (fallback_commit_vote_slot vote) st)).
      fold slot_state in Hhandler.
      destruct
        (try_fallback_commit_certificate
           validators cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           (fallback_commit_vote_slot vote)
           (fallback_commit_vote_entries vote)
           (mss_fallback_commit_votes slot_state))
        as [cert |] eqn:Hcert;
        cbn in Hhandler.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      destruct
        (fallback_commit_certificate_valid
           validators cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           (fallback_commit_vote_slot vote)
           (fallback_commit_vote_entries vote) cert)
        eqn:Hvalid;
        cbn [emit_commit_outputs] in Hhandler.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      inversion Hhandler; subst.
      cbn in Hfinalized.
      destruct Hfinalized as [Hpv | [Himpossible | [Himpossible | []]]].
      2-3: discriminate Himpossible.
      inversion Hpv; subst pv.
      econstructor 2.
      { exact Hvalid. }
      { pose proof
          (@metablock_entries_fallback_qc_entries
             Validator Root Sig
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote))
          as Hentries.
        f_equal.
        exact Hentries. }
      { intros dst Hdst.
        unfold broadcast.
        apply List.in_map_iff.
        exists dst.
        split; [reflexivity | exact Hdst]. }
    }
    {
      destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators cadence_validator_sign_fallback_entry
              cadence_validator_sign_commit_entries
              qc_slot qc_entries qc_cert = true /\
            slot_finalized qc_slot st = false /\
            slot_skipped qc_slot st = false))
        eqn:Hvalid;
        cbn [emit_commit_outputs] in Hhandler.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      inversion Hhandler; subst.
      cbn in Hfinalized.
      destruct Hfinalized as [Hpv | [Himpossible | [Himpossible | []]]].
      2-3: discriminate Himpossible.
      inversion Hpv; subst pv.
      apply bool_decide_eq_true_1 in Hvalid as [Hcert _].
      econstructor 2.
      { exact Hcert. }
      { pose proof
          (@metablock_entries_fallback_qc_entries
             Validator Root Sig qc_slot qc_entries)
          as Hentries.
        f_equal.
        exact Hentries. }
      { intros dst Hdst.
        unfold broadcast.
        apply List.in_map_iff.
        exists dst.
        split; [reflexivity | exact Hdst]. }
    }
  Qed.

  Definition cadence_honest_combined_finalization_source
      (pv : @ProposalVector Validator Payload)
      (sent : list (Validator * CadenceMessageT)) : Prop :=
    exists mcp_sent,
      @cadence_honest_finalization_source pv mcp_sent /\
      forall dst msg,
        In (dst, msg) mcp_sent ->
        In (dst, CMsgChorus msg) sent.

  Lemma cadence_combined_honest_net_handler_finalization_source
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT) (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (pv : @ProposalVector Validator Payload) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    In (COutputChorus (MOutputFinalized pv)) outputs ->
    cadence_honest_combined_finalization_source pv sent.
  Proof.
    intros Hhandler Hfinalized.
    destruct msg as [chorus_msg | acs_msg].
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (match chorus_msg with
         | MMsgFastCommitQC s _ _ | MMsgFallbackCommitQC s _ _ =>
             active_participating s (cls_chorus st)
         | _ => true
         end) eqn:Hactive.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message cadence_valid_fast_metablock
           cadence_valid_commit_vote cadence_valid_fast_commit_certificate
           valid_fallback_vote cadence_valid_mvba_input
           cadence_try_fast_metablock cadence_try_fast_commit_certificate
           cadence_try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputFinalized pv)
           Hfinish Hfinalized) as Hmcp_finalized.
      exists mcp_sent.
      split.
      {
        eapply cadence_honest_net_handler_finalization_source;
          eauto.
      }
      {
        intros dst body Hin.
        apply List.in_or_app.
        left.
        unfold wrap_mcp_sent.
        apply List.in_map_iff.
        exists (dst, body).
        split; [reflexivity | exact Hin].
      }
    }
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
           (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] timer_commands] eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      exfalso.
      eapply cadence_finish_acs_step_no_chorus.
      { exact Hfinish. }
      { exact Hfinalized. }
    }
  Qed.

  Lemma cadence_concrete_honest_net_handler_finalization_source
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT) (st : CadenceLocalStateT)
      (d : CadenceNodeStateT) (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (pv : @ProposalVector Validator Payload) :
    @net_handlers CadenceConcreteTimedParamsT
      now me src msg (CadenceHonestNodeState st) = (outputs, d, sent) ->
    In (COutputChorus (MOutputFinalized pv)) outputs ->
    cadence_honest_combined_finalization_source pv sent.
  Proof.
    intros Hhandler Hfinalized.
    cbn in Hhandler.
    unfold cadence_net_handler in Hhandler.
    destruct
      (cadence_honest_net_handler
         validators network_delta
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fallback_decoded_root
         cadence_validator_sign_entry cadence_validator_sign_fallback_entry
         cadence_validator_sign_fallback_slot
         cadence_validator_sign_commit_entries
         valid_chunk_message valid_vote_message cadence_valid_fast_metablock
         cadence_valid_commit_vote cadence_valid_fast_commit_certificate
         valid_fallback_vote cadence_valid_mvba_input
         cadence_try_fast_metablock cadence_try_fast_commit_certificate
         cadence_try_fallback_metablock conductor_config acs_decision_delay
         now me src msg st)
      as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst d outputs sent.
    eapply cadence_combined_honest_net_handler_finalization_source;
      eauto.
  Qed.

  Lemma cadence_mcp_honest_input_handler_no_finalized_output
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (pv : @ProposalVector Validator Payload) :
    honest_input_handler
      validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries cadence_valid_mvba_input
      valid_mvba_certificate me inp st = (outputs, st', sent) ->
    ~ In (MOutputFinalized pv) outputs.
  Proof.
    destruct inp as [proposal | s | s mb cert];
      cbn [honest_input_handler].
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        intros Hhandler Hin;
        inversion Hhandler; subst;
        simpl in Hin;
        contradiction.
    }
    {
      destruct (slot_opened s st || slot_resolved s st);
        intros Hhandler Hin;
        inversion Hhandler; subst;
        simpl in Hin.
      {
        contradiction.
      }
      destruct Hin as [Hin | [Hin | []]];
        discriminate.
    }
    {
      destruct
        (bool_decide
           (cadence_valid_mvba_input mb = true /\
            valid_mvba_certificate mb cert = true /\
            metablock_slot mb = s /\
            active_participating s st = true /\
            mss_mvba_invoked (get_slot_state s st) = true /\
            slot_finalized s st = false));
        intros Hhandler Hin;
        inversion Hhandler; subst;
        simpl in Hin;
        contradiction.
    }
  Qed.

  Lemma cadence_combined_honest_input_handler_no_finalized_output
      (me : Validator) (inp : CadenceInputT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (pv : @ProposalVector Validator Payload) :
    cadence_honest_input_handler
      validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries cadence_valid_mvba_input
      valid_mvba_certificate conductor_config acs_decision_delay
      me inp st = (outputs, st', sent) ->
    ~ In (COutputChorus (MOutputFinalized pv)) outputs.
  Proof.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler].
    {
      destruct
        (honest_input_handler
           validators cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries cadence_valid_mvba_input
           valid_mvba_certificate me (MInputProposal proposal)
           (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      intros Hhandler Hin.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      apply List.in_map_iff in Hin.
      destruct Hin as [mcp_output [Heq Hin]].
      inversion Heq; subst mcp_output.
      eapply cadence_mcp_honest_input_handler_no_finalized_output;
        eauto.
    }
    {
      destruct
        (honest_input_handler
           validators cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries cadence_valid_mvba_input
           valid_mvba_certificate me (MInputMvbaDecision s mb cert)
           (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay
           me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      intros Hhandler Hin.
      inversion Hhandler; subst outputs st' sent; clear Hhandler.
      pose proof
        (cadence_finish_chorus_step_chorus_output_inv
           (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
           (chorus:=chorus') (conductor:=cls_conductor st)
           (acs:=cls_acs st) (MOutputFinalized pv)
           Hfinish Hin) as Hmcp_finalized.
      eapply cadence_mcp_honest_input_handler_no_finalized_output;
        eauto.
    }
  Qed.

  Lemma cadence_concrete_honest_input_handler_no_finalized_output
      (me : Validator) (inp : CadenceInputT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (pv : @ProposalVector Validator Payload) :
    @input_handlers CadenceConcreteTimedParamsT
      me inp (CadenceHonestNodeState st) = (outputs, d, sent) ->
    ~ In (COutputChorus (MOutputFinalized pv)) outputs.
  Proof.
    intros Hhandler Hfinalized.
    cbn in Hhandler.
    unfold cadence_input_handler in Hhandler.
    destruct
      (cadence_honest_input_handler
         validators cadence_validator_sign_fallback_entry
         cadence_validator_sign_commit_entries cadence_valid_mvba_input
         valid_mvba_certificate conductor_config acs_decision_delay
         me inp st)
      as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst d outputs sent.
    eapply cadence_combined_honest_input_handler_no_finalized_output;
      eauto.
  Qed.

  Lemma cadence_concrete_honest_startup_handler_no_finalized_output
      (me : Validator) (st : CadenceLocalStateT)
      (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT))
      (pv : @ProposalVector Validator Payload) :
    @startup_handler CadenceConcreteTimedParamsT
      me (CadenceHonestNodeState st) =
      (outputs, d, sent, timer_commands) ->
    ~ In (COutputChorus (MOutputFinalized pv)) outputs.
  Proof.
    intros Hhandler Hfinalized.
    destruct
      (@cadence_honest_startup_handler
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me st)
      as [[[honest_outputs honest_state'] honest_sent] honest_commands]
      eqn:Hhonest.
    cbn
      [startup_handler timed_protocol_params
       CadenceConcreteTimedParamsT CadenceTimedParams
       CadenceTimedProtocolParams]
      in Hhandler.
    unfold cadence_startup_handler in Hhandler.
    rewrite Hhonest in Hhandler.
    inversion Hhandler; subst d outputs sent timer_commands.
    eapply cadence_honest_startup_handler_no_chorus_output;
      eauto.
  Qed.

  Lemma cadence_concrete_honest_timer_handler_no_finalized_output
      (now : LocalTime) (me : Validator) (tm : CadenceTimerT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timer_commands : list (timer_command CadenceTimerT))
      (pv : @ProposalVector Validator Payload) :
    @handle_timer CadenceConcreteTimedParamsT
      now me tm (CadenceHonestNodeState st) =
      (outputs, d, sent, timer_commands) ->
    ~ In (COutputChorus (MOutputFinalized pv)) outputs.
  Proof.
    intros Hhandler Hfinalized.
    cbn in Hhandler.
    unfold cadence_timer_handler in Hhandler.
    destruct
      (cadence_honest_timer_handler
         validators network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share fallback_decoded_root
         cadence_validator_sign_proposal_root cadence_validator_sign_entry
         cadence_validator_sign_fallback_entry
         cadence_validator_sign_fallback_slot
         cadence_valid_fast_metablock cadence_valid_mvba_input
         cadence_try_fallback_metablock conductor_config acs_decision_delay
         now me tm st)
      as [[[honest_outputs honest_state'] honest_sent] honest_commands]
      eqn:Hhonest.
    inversion Hhandler; subst d outputs sent timer_commands.
    eapply
      (cadence_honest_timer_handler_no_finalized_output
         (FastCommitCert:=FastCommitCertT)
         (CadenceByzantineData:=CadenceByzantineDataT));
      eauto.
  Qed.

  Inductive cadence_honest_finalization_event_source
      (v : Validator) (pv : @ProposalVector Validator Payload)
      (ev : CadenceConcreteEventT) : Prop :=
  | CadenceHonestFinalizationEventFast
      (s : SlotT) (entries : list EntryT)
      (cert : list CommitVoteRecordT) :
      cadence_valid_fast_commit_certificate s entries cert = true ->
      pv = recover_proposals s entries ->
      (forall dst,
        In dst validators ->
        exists packet,
          In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) /\
          tp_src packet = v /\
          tp_dst packet = dst /\
          tp_body packet = CMsgChorus (MMsgFastCommitQC s entries cert)) ->
      cadence_honest_finalization_event_source
  | CadenceHonestFinalizationEventFallback
      (s : SlotT) (entries : list EntryT)
      (cert : list FallbackCommitVoteRecordT) :
      fallback_commit_certificate_valid
        validators cadence_validator_sign_fallback_entry
        cadence_validator_sign_commit_entries s entries cert = true ->
      pv = recover_proposals s entries ->
      (forall dst,
        In dst validators ->
        exists packet,
          In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) /\
          tp_src packet = v /\
          tp_dst packet = dst /\
          tp_body packet =
            CMsgChorus (MMsgFallbackCommitQC s entries cert)) ->
      cadence_honest_finalization_event_source.

  Lemma cadence_tagged_finalization_source
      (event_time next next' : nat) (sender : Validator)
      (pv : @ProposalVector Validator Payload)
      (sent : list (Validator * CadenceMessageT))
      (new_packets : list CadenceConcretePacketT)
      (ev : CadenceConcreteEventT) :
    @cadence_honest_combined_finalization_source pv sent ->
    @tag_packets_from CadenceConcreteTimedParamsT
      event_time next sender sent = (new_packets, next') ->
    @event_sent_packets CadenceConcreteTimedParamsT ev = new_packets ->
    @cadence_honest_finalization_event_source sender pv ev.
  Proof.
    intros Hsource Htag Hsent_packets.
    destruct Hsource as [mcp_sent [Hsource Hwrap]].
    destruct Hsource as
      [s entries cert Hvalid Hpv Hbroadcast |
       s entries cert Hvalid Hpv Hbroadcast].
    {
      eapply CadenceHonestFinalizationEventFast;
        [ exact Hvalid | exact Hpv | ].
      intros dst Hdst.
      destruct
        (@tag_packets_from_out CadenceConcreteTimedParamsT
           event_time next sender sent new_packets next' dst
           (CMsgChorus (MMsgFastCommitQC s entries cert))
           Htag (Hwrap dst _ (Hbroadcast dst Hdst)))
        as [packet [Hin [Hsrc [Hpacket_dst [Hbody _Hsent_at]]]]].
      exists packet.
      repeat split;
        try assumption.
      rewrite Hsent_packets.
      exact Hin.
    }
    {
      eapply CadenceHonestFinalizationEventFallback;
        [ exact Hvalid | exact Hpv | ].
      intros dst Hdst.
      destruct
        (@tag_packets_from_out CadenceConcreteTimedParamsT
           event_time next sender sent new_packets next' dst
           (CMsgChorus (MMsgFallbackCommitQC s entries cert))
           Htag (Hwrap dst _ (Hbroadcast dst Hdst)))
        as [packet [Hin [Hsrc [Hpacket_dst [Hbody _Hsent_at]]]]].
      exists packet.
      repeat split;
        try assumption.
      rewrite Hsent_packets.
      exact Hin.
    }
  Qed.

  Lemma cadence_timed_step_honest_finalization_source
      (net net' : CadenceConcreteNetworkT)
      (ev : CadenceConcreteEventT)
      (v : Validator) (st : CadenceLocalStateT)
      (pv : @ProposalVector Validator Payload) :
    @timed_step CadenceConcreteTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    @event_outputs CadenceConcreteTimedParamsT
      v (COutputChorus (MOutputFinalized pv)) ev ->
    @cadence_honest_finalization_event_source v pv ev.
  Proof.
    intros Hstep Hstate Houtput.
    destruct Hstep as
      [ net0 event_time pre post packet outputs d sent new_packets next_id'
        Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time node inp outputs d sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_commands_empty Htag
      | net0 event_time node inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htimer_commands Htag
      | net0 event_time node outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post packet Htime Hpackets
      | net0 event_time Htime ].
    {
      cbn [event_outputs] in Houtput.
      match type of Houtput with
      | context[match ?commands with [] => _ | _ :: _ => _ end] =>
          destruct commands
      end.
      all: cbn in Houtput.
      all: destruct Houtput as [Hdst Hfinalized].
      all: subst v.
      all: rewrite Hstate in Hhandler.
      all: assert
        (Hsource :
          @cadence_honest_combined_finalization_source pv sent) by
        (eapply cadence_concrete_honest_net_handler_finalization_source;
          eauto).
      all: eapply cadence_tagged_finalization_source;
        [ exact Hsource | exact Htag | reflexivity ].
    }
    {
      cbn [event_outputs] in Houtput.
      destruct Houtput as [Hnode Hfinalized].
      subst v.
      rewrite Hstate in Hhandler.
      exfalso.
      eapply cadence_concrete_honest_input_handler_no_finalized_output;
        eauto.
    }
    {
      cbn [event_outputs] in Houtput.
      destruct Houtput as [Hnode Hfinalized].
      subst v.
      rewrite Hstate in Hhandler.
      exfalso.
      eapply cadence_concrete_honest_input_handler_no_finalized_output;
        eauto.
    }
    {
      cbn [event_outputs] in Houtput.
      destruct Houtput as [Hnode Hfinalized].
      subst v.
      rewrite Hstate in Hhandler.
      exfalso.
      eapply cadence_concrete_honest_startup_handler_no_finalized_output;
        eauto.
    }
    {
      cbn [event_outputs] in Houtput.
      destruct Houtput as [Hnode Hfinalized].
      subst v.
      rewrite Hstate in Hhandler.
      exfalso.
      eapply cadence_concrete_honest_timer_handler_no_finalized_output;
        eauto.
    }
    all:
      contradiction.
  Qed.

  Theorem cadence_initialized_finalization_source
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (ev : CadenceConcreteEventT) (v : Validator)
      (pv : @ProposalVector Validator Payload) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    node_is_honest v = true ->
    In ev tr ->
    mcp_cadence_trace_observations.cadence_chorus_event_outputs
      v (MOutputFinalized pv) ev ->
    @cadence_honest_finalization_event_source v pv ev.
  Proof.
    intros Hexec Hhonest Hin Hfinalized.
    destruct
      (cadence_initialized_honest_event_pre_state
         (tr:=tr) (net:=net) ev v Hexec Hin Hhonest)
      as [pre [post [net_before [net_after [st_before
        [Htr [Hprefix [Hstep [Hsuffix Hstate]]]]]]]]].
    eapply cadence_timed_step_honest_finalization_source.
    {
      exact Hstep.
    }
    {
      exact Hstate.
    }
    {
      exact Hfinalized.
    }
  Qed.

  Lemma cadence_honest_first_round_signature_origin
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (signer : Validator) (entry : EntryT) (signature : Sig) :
    cadence_honest_signature_sent_by_time
      tr t signer (SignFirstRoundEntryPayload entry) signature ->
    exists ev packet vote signed,
      In ev tr /\
      te_time ev <= t /\
      In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) /\
      tp_sender packet = signer /\
      tp_body packet = CMsgChorus (MMsgVote vote) /\
      vote_message_voter vote = signer /\
      In signed (vote_message_entries vote) /\
      signed_entry_voter signed = signer /\
      signed_entry_entry signed = entry /\
      signed_entry_signature signed = signature.
  Proof.
    intros Horigin.
    destruct Horigin as [_ [ev [packet
      [Hev [Htime [Hpacket [Hsender Hdirect]]]]]]].
    inversion Hdirect; subst.
    exists ev, packet, vote, signed.
    repeat split; try assumption; try reflexivity.
    symmetry.
    assumption.
  Qed.

  Lemma cadence_signed_entries_for_vote_same_proposer
      (me : Validator) (s : SlotT) (chunks : list ChunkMessageT)
      (signed signed' : SignedEntryT) :
    In signed
      (signed_entries_for_vote
        cadence_validator_sign_entry me s chunks) ->
    In signed'
      (signed_entries_for_vote
        cadence_validator_sign_entry me s chunks) ->
    entry_proposer (signed_entry_entry signed) =
      entry_proposer (signed_entry_entry signed') ->
    signed_entry_entry signed = signed_entry_entry signed'.
  Proof.
    intros Hin Hin' Hproposer.
    unfold signed_entries_for_vote in Hin, Hin'.
    apply List.in_map_iff in Hin.
    apply List.in_map_iff in Hin'.
    destruct Hin as [proposer [<- _Hin]].
    destruct Hin' as [proposer' [<- _Hin']].
    cbn in Hproposer.
    subst proposer'.
    reflexivity.
  Qed.

  Lemma cadence_vote_message_for_same_proposer
      (me : Validator) (s : SlotT) (st : McpSlotStateT)
      (signed signed' : SignedEntryT) :
    In signed
      (vote_message_entries
        (vote_message_for
          decrypt_share cadence_validator_sign_entry me s st)) ->
    In signed'
      (vote_message_entries
        (vote_message_for
          decrypt_share cadence_validator_sign_entry me s st)) ->
    entry_proposer (signed_entry_entry signed) =
      entry_proposer (signed_entry_entry signed') ->
    signed_entry_entry signed = signed_entry_entry signed'.
  Proof.
    cbn [vote_message_for].
    apply cadence_signed_entries_for_vote_same_proposer.
  Qed.

  Lemma cadence_slot_vote_phase_own_vote_sticky
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpSlotStateT)
      (sent : list (Validator * McpMessageT)) :
    slot_vote_phase_step
      validators decrypt_share cadence_validator_sign_entry
      me now s st = (st', sent) ->
    mss_own_vote_sent st = true ->
    mss_own_vote_sent st' = true.
  Proof.
    intros Hstep Hsent.
    unfold slot_vote_phase_step in Hstep.
    case_bool_decide.
    {
      destruct_and!.
      congruence.
    }
    {
      inversion Hstep; subst.
      exact Hsent.
    }
  Qed.

  Lemma cadence_slot_fallback_phase_own_vote_preserved
      (gap : nat) (me : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpSlotStateT)
      (sent : list (Validator * McpMessageT)) :
    slot_fallback_phase_step
      validators gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      me now s st = (st', sent) ->
    mss_own_vote_sent st' = mss_own_vote_sent st.
  Proof.
    intros Hstep.
    unfold slot_fallback_phase_step in Hstep.
    destruct
      (bool_decide
         (slot_deadline s + gap <= now /\
          mss_path_vote st = PathVoteNone /\
          vote_quorum_reached validators (mss_votes st) = true)).
    {
      destruct
        (fallback_vote_and_messages_for
          validators fallback_reencoded_chunk
          fallback_reencoded_merkle_proof fallback_decoded_root
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot me s st).
      inversion Hstep; reflexivity.
    }
    {
      inversion Hstep; reflexivity.
    }
  Qed.

  Lemma cadence_slot_mvba_phase_own_vote_preserved
      (gap : nat) (now : LocalTime) (s : SlotT)
      (st st' : McpSlotStateT) (outputs : list McpOutputT) :
    slot_mvba_phase_step
      gap cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock now s st = (st', outputs) ->
    mss_own_vote_sent st' = mss_own_vote_sent st.
  Proof.
    intros Hstep.
    unfold slot_mvba_phase_step in Hstep.
    destruct
      (bool_decide
         (slot_deadline s + 2 * gap <= now /\
          mss_mvba_invoked st = false)).
    {
      destruct (fast_metablock_from_evidence s (mss_evidence st)) as [mb|].
      {
        case_bool_decide.
        {
          inversion Hstep; reflexivity.
        }
        {
          destruct
            (cadence_try_fallback_metablock s (mss_fallback_votes st))
            as [fallback_mb|].
          {
            case_bool_decide; inversion Hstep; reflexivity.
          }
          {
            inversion Hstep; reflexivity.
          }
        }
      }
      {
        destruct
          (cadence_try_fallback_metablock s (mss_fallback_votes st))
          as [mb|].
        {
          case_bool_decide; inversion Hstep; reflexivity.
        }
        {
          inversion Hstep; reflexivity.
        }
      }
    }
    {
      inversion Hstep; reflexivity.
    }
  Qed.

  Lemma cadence_slot_phase_own_vote_sticky
      (gap : nat) (me : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    slot_phase_step
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s st = (outputs, st', sent) ->
    mss_own_vote_sent (get_slot_state s st) = true ->
    mss_own_vote_sent (get_slot_state s st') = true.
  Proof.
    intros Hstep Hsent.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st).
    {
      destruct
        (slot_vote_phase_step
          validators decrypt_share cadence_validator_sign_entry
          me now s (get_slot_state s st))
        as [st_vote sent_vote] eqn:Hvote.
      destruct
        (slot_fallback_phase_step
          validators gap
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          fallback_decoded_root cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot me now s st_vote)
        as [st_fallback sent_fallback] eqn:Hfallback.
      destruct
        (slot_mvba_phase_step
          gap cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock now s st_fallback)
        as [st_mvba outputs_mvba] eqn:Hmvba.
      inversion Hstep; subst st' outputs sent; clear Hstep.
      rewrite cadence_get_put_slot_state_eq.
      rewrite
        (cadence_slot_mvba_phase_own_vote_preserved
          gap now s st_fallback
          (st':=st_mvba) (outputs:=outputs_mvba) Hmvba).
      rewrite
        (cadence_slot_fallback_phase_own_vote_preserved
          gap me now s st_vote
          (st':=st_fallback) (sent:=sent_fallback) Hfallback).
      eapply cadence_slot_vote_phase_own_vote_sticky; eauto.
    }
    {
      inversion Hstep; subst.
      exact Hsent.
    }
  Qed.

  Lemma cadence_slot_phase_any_own_vote_sticky
      (gap : nat) (me : Validator) (now : LocalTime)
      (updated target : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    slot_phase_step
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now updated st = (outputs, st', sent) ->
    mss_own_vote_sent (get_slot_state target st) = true ->
    mss_own_vote_sent (get_slot_state target st') = true.
  Proof.
    intros Hstep Hsent.
    destruct (decide (target = updated)) as [-> | Hneq].
    {
      eapply cadence_slot_phase_own_vote_sticky; eauto.
    }
    {
      rewrite
        (cadence_slot_phase_step_other_slot_state
          gap me now (updated:=updated) (target:=target) st
          (st':=st') (outputs:=outputs) (sent:=sent) Hneq Hstep).
      exact Hsent.
    }
  Qed.

  Lemma cadence_put_slot_state_own_vote_sticky
      (target updated : SlotT) (slot_state : McpSlotStateT)
      (st : McpLocalStateT) :
    mss_own_vote_sent (get_slot_state target st) = true ->
    (target = updated -> mss_own_vote_sent slot_state = true) ->
    mss_own_vote_sent
      (get_slot_state target (put_slot_state updated slot_state st)) = true.
  Proof.
    intros Hsent Hupdated.
    destruct (decide (target = updated)) as [Heq | Hneq].
    {
      subst target.
      rewrite cadence_get_put_slot_state_eq.
      apply Hupdated.
      reflexivity.
    }
    {
      rewrite cadence_get_put_slot_state_neq by exact Hneq.
      exact Hsent.
    }
  Qed.

  Lemma cadence_slot_phase_after_put_own_vote_sticky
      (gap : nat) (me : Validator) (now : LocalTime)
      (updated target : SlotT) (slot_state : McpSlotStateT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    (target = updated ->
      mss_own_vote_sent slot_state =
      mss_own_vote_sent (get_slot_state target st)) ->
    slot_phase_step
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now updated (put_slot_state updated slot_state st) =
      (outputs, st', sent) ->
    mss_own_vote_sent (get_slot_state target st) = true ->
    mss_own_vote_sent (get_slot_state target st') = true.
  Proof.
    intros Hslot Hphase Hsent.
    assert
      (Hput :
        mss_own_vote_sent
          (get_slot_state target (put_slot_state updated slot_state st)) =
        true).
    {
      eapply cadence_put_slot_state_own_vote_sticky.
      {
        exact Hsent.
      }
      {
        intros Heq.
        rewrite Hslot by exact Heq.
        exact Hsent.
      }
    }
    eapply cadence_slot_phase_any_own_vote_sticky; eauto.
  Qed.

  Lemma cadence_record_chunk_own_vote_preserved
      (eligible : bool) (chunk : ChunkMessageT) (st : McpSlotStateT) :
    mss_own_vote_sent (record_chunk eligible chunk st) =
    mss_own_vote_sent st.
  Proof.
    unfold record_chunk.
    destruct (chunk_seen chunk (mss_chunks st)); reflexivity.
  Qed.

  Lemma cadence_record_vote_own_vote_preserved
      (vote : VoteMessageT) (st : McpSlotStateT) :
    mss_own_vote_sent (record_vote vote st) = mss_own_vote_sent st.
  Proof.
    unfold record_vote.
    destruct (vote_seen vote (mss_votes st)); reflexivity.
  Qed.

  Lemma cadence_record_commit_vote_own_vote_preserved
      (vote : CommitVoteRecordT) (st : McpSlotStateT) :
    mss_own_vote_sent (record_commit_vote vote st) = mss_own_vote_sent st.
  Proof.
    unfold record_commit_vote.
    destruct (commit_vote_seen vote (mss_commit_votes st)); reflexivity.
  Qed.

  Lemma cadence_record_fallback_vote_own_vote_preserved
      (vote : FallbackVoteMessageT) (st : McpSlotStateT) :
    mss_own_vote_sent (record_fallback_vote vote st) =
    mss_own_vote_sent st.
  Proof.
    unfold record_fallback_vote.
    destruct (fallback_vote_seen vote (mss_fallback_votes st)); reflexivity.
  Qed.

  Lemma cadence_record_fallback_commit_vote_own_vote_preserved
      (vote : FallbackCommitVoteRecordT) (st : McpSlotStateT) :
    mss_own_vote_sent (record_fallback_commit_vote vote st) =
    mss_own_vote_sent st.
  Proof.
    unfold record_fallback_commit_vote.
    destruct
      (fallback_commit_vote_seen vote (mss_fallback_commit_votes st));
      reflexivity.
  Qed.

  Lemma cadence_set_path_vote_fast_own_vote_preserved
      (st : McpSlotStateT) :
    mss_own_vote_sent (set_path_vote_fast st) = mss_own_vote_sent st.
  Proof.
    reflexivity.
  Qed.

  Lemma cadence_process_fast_metablock_own_vote_preserved
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (st st' : McpSlotStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    process_fast_metablock
      validators recover_proposals cadence_validator_sign_commit_entries
      me s mb st = (st', outputs, sent) ->
    mss_own_vote_sent st' = mss_own_vote_sent st.
  Proof.
    intros Hstep.
    unfold process_fast_metablock in Hstep.
    cbn in Hstep.
    destruct (bool_decide (mss_fast_block_sent st = false)); cbn in Hstep.
    {
      destruct (bool_decide (mss_path_vote st = PathVoteNone)); cbn in Hstep.
      {
        inversion Hstep; subst; clear Hstep.
        rewrite cadence_set_path_vote_fast_own_vote_preserved.
        rewrite cadence_record_commit_vote_own_vote_preserved.
        reflexivity.
      }
      {
        inversion Hstep; reflexivity.
      }
    }
    {
      inversion Hstep; reflexivity.
    }
  Qed.

  Lemma cadence_process_fast_metablock_and_due_mvba_own_vote_preserved
      (gap : nat) (me : Validator) (now : LocalTime)
      (s : SlotT) (mb : MetaBlockT)
      (st st' : McpSlotStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    process_fast_metablock_and_due_mvba
      validators gap recover_proposals cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s mb st = (st', outputs, sent) ->
    mss_own_vote_sent st' = mss_own_vote_sent st.
  Proof.
    intros Hstep.
    unfold process_fast_metablock_and_due_mvba in Hstep.
    destruct
      (process_fast_metablock
        validators recover_proposals cadence_validator_sign_commit_entries
        me s mb st)
      as [[st_after_fast outputs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
        gap cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock now s st_after_fast)
      as [st_after_mvba outputs_mvba] eqn:Hmvba.
    inversion Hstep; subst st' outputs sent.
    rewrite
      (cadence_slot_mvba_phase_own_vote_preserved
        gap now s st_after_fast
        (st':=st_after_mvba) (outputs:=outputs_mvba) Hmvba).
    eapply cadence_process_fast_metablock_own_vote_preserved; eauto.
  Qed.

  Lemma cadence_put_slot_state_own_vote_preserved
      (target updated : SlotT) (slot_state : McpSlotStateT)
      (st : McpLocalStateT) :
    mss_own_vote_sent slot_state =
      mss_own_vote_sent (get_slot_state updated st) ->
    mss_own_vote_sent
      (get_slot_state target (put_slot_state updated slot_state st)) =
    mss_own_vote_sent (get_slot_state target st).
  Proof.
    intros Hslot.
    destruct (decide (target = updated)) as [-> | Hneq].
    {
      rewrite cadence_get_put_slot_state_eq.
      exact Hslot.
    }
    {
      rewrite cadence_get_put_slot_state_neq by exact Hneq.
      reflexivity.
    }
  Qed.

  Lemma cadence_update_slot_finalized_own_vote_preserved
      (target updated : SlotT) (st : McpLocalStateT) :
    mss_own_vote_sent
      (get_slot_state target
        (update_slot_state updated mark_slot_finalized st)) =
    mss_own_vote_sent (get_slot_state target st).
  Proof.
    unfold update_slot_state.
    apply cadence_put_slot_state_own_vote_preserved.
    reflexivity.
  Qed.

  Lemma cadence_honest_input_handler_own_vote_sticky
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (target : SlotT) :
    honest_input_handler
      validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_mvba_input valid_mvba_certificate
      me inp st = (outputs, st', sent) ->
    mss_own_vote_sent (get_slot_state target st) = true ->
    mss_own_vote_sent (get_slot_state target st') = true.
  Proof.
    intros Hhandler Hsent.
    unfold honest_input_handler in Hhandler.
    destruct inp as [proposal | opened | decision_slot mb cert].
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
      {
        rewrite cadence_get_slot_state_add_pending_proposal.
        exact Hsent.
      }
      {
        exact Hsent.
      }
    }
    {
      destruct (slot_opened opened st || slot_resolved opened st);
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
      {
        exact Hsent.
      }
      {
        rewrite cadence_get_slot_state_open_slot_and_skip_lower.
        exact Hsent.
      }
    }
    {
      case_bool_decide.
      {
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        eapply cadence_put_slot_state_own_vote_sticky.
        {
          exact Hsent.
        }
        {
          intros ->.
          exact Hsent.
        }
      }
      {
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        exact Hsent.
      }
    }
  Qed.

  Lemma cadence_honest_timer_handler_own_vote_sticky
      (now : LocalTime) (me : Validator)
      (tm : @McpTimer Validator)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (commands : list (timer_command (@McpTimer Validator)))
      (target : SlotT) :
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      now me tm st = (outputs, st', sent, commands) ->
    mss_own_vote_sent (get_slot_state target st) = true ->
    mss_own_vote_sent (get_slot_state target st') = true.
  Proof.
    intros Hhandler Hsent.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [phase_slot | phase_slot | phase_slot | phase_slot].
    {
      unfold slot_start_timer_step in Hhandler.
      destruct
        (partition_due_proposals
          validators network_delta proposal_root proposal_chunk
          proposal_merkle_proof cadence_validator_sign_proposal_root
          me now st (mls_pending_proposals st))
        as [remaining sent_proposals].
      inversion Hhandler; subst st' outputs sent commands; clear Hhandler.
      rewrite cadence_get_slot_state_set_pending_proposals.
      exact Hsent.
    }
    all:
      destruct
        (slot_phase_step
          validators phase_gap
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_entry cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock
          me now phase_slot st)
        as [[phase_outputs phase_state] phase_sent] eqn:Hphase;
      inversion Hhandler; subst st' outputs sent commands; clear Hhandler;
      eapply cadence_slot_phase_any_own_vote_sticky; eauto.
  Qed.

  Lemma cadence_honest_net_handler_own_vote_sticky
      (gap : nat) (now : LocalTime) (me src : Validator)
      (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (target : SlotT) :
    honest_net_handler
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    mss_own_vote_sent (get_slot_state target st) = true ->
    mss_own_vote_sent (get_slot_state target st') = true.
  Proof.
    intros Hhandler Hsent.
    unfold honest_net_handler in Hhandler.
    destruct msg as
      [chunk | vote | s mb | vote | s entries cert | vote | vote |
       s entries cert | s mb cert].
    {
      destruct (valid_chunk_message chunk).
      {
        case_bool_decide.
        {
          inversion Hhandler; subst st' outputs sent; clear Hhandler.
          eapply cadence_put_slot_state_own_vote_sticky.
          {
            exact Hsent.
          }
          {
            intros ->.
            rewrite cadence_record_chunk_own_vote_preserved.
            exact Hsent.
          }
        }
        {
          inversion Hhandler; subst; exact Hsent.
        }
      }
      {
        inversion Hhandler; subst; exact Hsent.
      }
    }
    {
      case_bool_decide.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then slot_state0
          else record_vote vote slot_state0).
        fold slot_state0 in Hhandler.
        fold slot_state in Hhandler.
        assert (Hslot_own :
          mss_own_vote_sent slot_state = mss_own_vote_sent slot_state0).
        {
          unfold slot_state.
          destruct (vote_seen vote (mss_votes slot_state0));
            [reflexivity | apply cadence_record_vote_own_vote_preserved].
        }
        destruct
          (cadence_try_fast_metablock
            (vote_message_slot vote) (mss_votes slot_state))
          as [fast_mb |] eqn:Hfast.
        {
          case_bool_decide.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                validators gap recover_proposals
                cadence_validator_sign_commit_entries
                cadence_valid_fast_metablock cadence_valid_mvba_input
                cadence_try_fallback_metablock
                me now (vote_message_slot vote) fast_mb slot_state)
              as [[slot_state' fast_outputs] fast_sent] eqn:Hprocess.
            inversion Hhandler; subst st' outputs sent; clear Hhandler.
            eapply cadence_put_slot_state_own_vote_sticky.
            {
              exact Hsent.
            }
            {
              intros ->.
              rewrite
                (cadence_process_fast_metablock_and_due_mvba_own_vote_preserved
                  gap me now (vote_message_slot vote) fast_mb slot_state
                  (st':=slot_state') (outputs:=fast_outputs)
                  (sent:=fast_sent) Hprocess).
              rewrite Hslot_own.
              exact Hsent.
            }
          }
          {
            destruct
              (slot_phase_step
                validators gap
                fallback_reencoded_chunk fallback_reencoded_merkle_proof
                decrypt_share fallback_decoded_root
                cadence_validator_sign_entry
                cadence_validator_sign_fallback_entry
                cadence_validator_sign_fallback_slot
                cadence_valid_fast_metablock cadence_valid_mvba_input
                cadence_try_fallback_metablock
                me now (vote_message_slot vote)
                (put_slot_state (vote_message_slot vote) slot_state st))
              as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
            inversion Hhandler; subst st' outputs sent; clear Hhandler.
            eapply (cadence_slot_phase_after_put_own_vote_sticky gap).
            {
              intros ->.
              exact Hslot_own.
            }
            {
              exact Hphase.
            }
            {
              exact Hsent.
            }
          }
        }
        {
          destruct
            (slot_phase_step
              validators gap
              fallback_reencoded_chunk fallback_reencoded_merkle_proof
              decrypt_share fallback_decoded_root
              cadence_validator_sign_entry
              cadence_validator_sign_fallback_entry
              cadence_validator_sign_fallback_slot
              cadence_valid_fast_metablock cadence_valid_mvba_input
              cadence_try_fallback_metablock
              me now (vote_message_slot vote)
              (put_slot_state (vote_message_slot vote) slot_state st))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          inversion Hhandler; subst st' outputs sent; clear Hhandler.
          eapply (cadence_slot_phase_after_put_own_vote_sticky gap).
          {
            intros ->.
            exact Hslot_own.
          }
          {
            exact Hphase.
          }
          {
            exact Hsent.
          }
        }
      }
      {
        inversion Hhandler; subst; exact Hsent.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (process_fast_metablock_and_due_mvba
            validators gap recover_proposals
            cadence_validator_sign_commit_entries
            cadence_valid_fast_metablock cadence_valid_mvba_input
            cadence_try_fallback_metablock
            me now s mb (get_slot_state s st))
          as [[slot_state' fast_outputs] fast_sent] eqn:Hprocess.
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        eapply cadence_put_slot_state_own_vote_sticky.
        {
          exact Hsent.
        }
        {
          intros ->.
          eapply cadence_process_fast_metablock_and_due_mvba_own_vote_preserved
            in Hprocess.
          rewrite Hprocess.
          exact Hsent.
        }
      }
      {
        inversion Hhandler; subst; exact Hsent.
      }
    }
    {
      case_bool_decide.
      {
        set (slot_state0 := get_slot_state (commit_vote_slot vote) st).
        set (slot_state := record_commit_vote vote slot_state0).
        fold slot_state0 in Hhandler.
        fold slot_state in Hhandler.
        assert (Hslot_own :
          mss_own_vote_sent slot_state = mss_own_vote_sent slot_state0).
        {
          apply cadence_record_commit_vote_own_vote_preserved.
        }
        destruct
          (cadence_try_fast_commit_certificate
            (commit_vote_slot vote) (commit_vote_entries vote)
            (mss_commit_votes slot_state)) as [commit_cert |] eqn:Hcert.
        {
          case_bool_decide.
          {
            set (base := put_slot_state (commit_vote_slot vote) slot_state st).
            set (commit_mb :=
              mkMetaBlock (commit_vote_slot vote)
                (List.map
                  (fun entry =>
                    (entry_proposer entry,
                     EvidenceFastQC entry (@nil SignedEntryT)))
                  (commit_vote_entries vote)) None).
            destruct (emit_commit_outputs recover_proposals
              (commit_vote_slot vote) commit_mb base)
              as [commit_outputs commit_state] eqn:Hemit.
            inversion Hhandler; subst st' outputs sent; clear Hhandler.
            rewrite cadence_update_slot_finalized_own_vote_preserved.
            change
              (mss_own_vote_sent (get_slot_state target base) = true).
            subst base.
            eapply cadence_put_slot_state_own_vote_sticky.
            {
              exact Hsent.
            }
            {
              intros ->.
              rewrite Hslot_own.
              exact Hsent.
            }
          }
          {
            inversion Hhandler; subst st' outputs sent; clear Hhandler.
            eapply cadence_put_slot_state_own_vote_sticky.
            {
              exact Hsent.
            }
            {
              intros ->.
              rewrite Hslot_own.
              exact Hsent.
            }
          }
        }
        {
          inversion Hhandler; subst st' outputs sent; clear Hhandler.
          eapply cadence_put_slot_state_own_vote_sticky.
          {
            exact Hsent.
          }
          {
            intros ->.
            rewrite Hslot_own.
            exact Hsent.
          }
        }
      }
      {
        inversion Hhandler; subst; exact Hsent.
      }
    }
    {
      case_bool_decide.
      {
        set (commit_mb :=
          mkMetaBlock s
            (List.map
              (fun entry =>
                (entry_proposer entry,
                 EvidenceFastQC entry (@nil SignedEntryT)))
              entries) None).
        destruct (emit_commit_outputs recover_proposals s commit_mb st)
          as [commit_outputs commit_state] eqn:Hemit.
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        rewrite cadence_update_slot_finalized_own_vote_preserved.
        change (mss_own_vote_sent (get_slot_state target st) = true).
        exact Hsent.
      }
      {
        inversion Hhandler; subst; exact Hsent.
      }
    }
    {
      case_bool_decide.
      {
        set (slot_state0 := get_slot_state (fallback_vote_slot vote) st).
        set (slot_state := record_fallback_vote vote slot_state0).
        fold slot_state0 in Hhandler.
        fold slot_state in Hhandler.
        assert (Hslot_own :
          mss_own_vote_sent slot_state = mss_own_vote_sent slot_state0).
        {
          apply cadence_record_fallback_vote_own_vote_preserved.
        }
        destruct
          (slot_phase_step
            validators gap
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share fallback_decoded_root
            cadence_validator_sign_entry cadence_validator_sign_fallback_entry
            cadence_validator_sign_fallback_slot
            cadence_valid_fast_metablock cadence_valid_mvba_input
            cadence_try_fallback_metablock
            me now (fallback_vote_slot vote)
            (put_slot_state (fallback_vote_slot vote) slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        eapply (cadence_slot_phase_after_put_own_vote_sticky gap).
        {
          intros ->.
          exact Hslot_own.
        }
        {
          exact Hphase.
        }
        {
          exact Hsent.
        }
      }
      {
        inversion Hhandler; subst; exact Hsent.
      }
    }
    {
      case_bool_decide.
      {
        set (slot_state0 := get_slot_state (fallback_commit_vote_slot vote) st).
        set (slot_state := record_fallback_commit_vote vote slot_state0).
        fold slot_state0 in Hhandler.
        fold slot_state in Hhandler.
        assert (Hslot_own :
          mss_own_vote_sent slot_state = mss_own_vote_sent slot_state0).
        {
          apply cadence_record_fallback_commit_vote_own_vote_preserved.
        }
        destruct
          (try_fallback_commit_certificate
            validators cadence_validator_sign_fallback_entry
            cadence_validator_sign_commit_entries
            (fallback_commit_vote_slot vote)
            (fallback_commit_vote_entries vote)
            (mss_fallback_commit_votes slot_state))
          as [commit_cert |] eqn:Hcert.
        {
          destruct
            (fallback_commit_certificate_valid
              validators cadence_validator_sign_fallback_entry
              cadence_validator_sign_commit_entries
              (fallback_commit_vote_slot vote)
              (fallback_commit_vote_entries vote) commit_cert) eqn:Hvalid.
          {
            set (base :=
              put_slot_state (fallback_commit_vote_slot vote) slot_state st).
            set (commit_mb :=
              mkMetaBlock (fallback_commit_vote_slot vote)
                (List.map
                  (fun entry =>
                    (entry_proposer entry,
                     EvidenceFallbackQC entry (@nil SignedEntryT)))
                  (fallback_commit_vote_entries vote)) (Some [])).
            destruct (emit_commit_outputs recover_proposals
              (fallback_commit_vote_slot vote) commit_mb base)
              as [commit_outputs commit_state] eqn:Hemit.
            inversion Hhandler; subst st' outputs sent; clear Hhandler.
            rewrite cadence_update_slot_finalized_own_vote_preserved.
            change
              (mss_own_vote_sent (get_slot_state target base) = true).
            subst base.
            eapply cadence_put_slot_state_own_vote_sticky.
            {
              exact Hsent.
            }
            {
              intros ->.
              rewrite Hslot_own.
              exact Hsent.
            }
          }
          {
            inversion Hhandler; subst st' outputs sent; clear Hhandler.
            eapply cadence_put_slot_state_own_vote_sticky.
            {
              exact Hsent.
            }
            {
              intros ->.
              rewrite Hslot_own.
              exact Hsent.
            }
          }
        }
        {
          inversion Hhandler; subst st' outputs sent; clear Hhandler.
          eapply cadence_put_slot_state_own_vote_sticky.
          {
            exact Hsent.
          }
          {
            intros ->.
            rewrite Hslot_own.
            exact Hsent.
          }
        }
      }
      {
        inversion Hhandler; subst; exact Hsent.
      }
    }
    {
      case_bool_decide.
      {
        set (commit_mb :=
          mkMetaBlock s
            (List.map
              (fun entry =>
                (entry_proposer entry,
                 EvidenceFallbackQC entry (@nil SignedEntryT))) entries)
            (Some [])).
        destruct (emit_commit_outputs recover_proposals s commit_mb st)
          as [commit_outputs commit_state] eqn:Hemit.
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        rewrite cadence_update_slot_finalized_own_vote_preserved.
        change (mss_own_vote_sent (get_slot_state target st) = true).
        exact Hsent.
      }
      {
        inversion Hhandler; subst; exact Hsent.
      }
    }
    {
      inversion Hhandler; subst; exact Hsent.
    }
  Qed.

  Lemma cadence_combined_honest_net_handler_own_vote_sticky
      (now : LocalTime) (me src : Validator) (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (target : SlotT) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    mss_own_vote_sent (get_slot_state target (cls_chorus st)) = true ->
    mss_own_vote_sent (get_slot_state target (cls_chorus st')) = true.
  Proof.
    intros Hhandler Hsent.
    destruct msg as [chorus_msg | acs_msg].
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (match chorus_msg with
         | MMsgFastCommitQC s _ _ | MMsgFallbackCommitQC s _ _ =>
             active_participating s (cls_chorus st)
         | _ => true
         end).
      {
        destruct
          (honest_net_handler
            validators network_delta
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share recover_proposals fallback_decoded_root
            cadence_validator_sign_entry
            cadence_validator_sign_fallback_entry
            cadence_validator_sign_fallback_slot
            cadence_validator_sign_commit_entries
            valid_chunk_message valid_vote_message cadence_valid_fast_metablock
            cadence_valid_commit_vote cadence_valid_fast_commit_certificate
            valid_fallback_vote cadence_valid_mvba_input
            cadence_try_fast_metablock cadence_try_fast_commit_certificate
            cadence_try_fallback_metablock
            now me src chorus_msg (cls_chorus st))
          as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
        destruct
          (cadence_finish_chorus_step
            validators conductor_config acs_decision_delay
            me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
          as [[[finished_outputs finished_state] routed_sent] routed_commands]
          eqn:Hfinish.
        inversion Hhandler; subst st' outputs sent; clear Hhandler.
        rewrite
          (cadence_finish_chorus_step_chorus
            (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
            (chorus:=chorus') (conductor:=cls_conductor st)
            (acs:=cls_acs st) (outputs:=finished_outputs)
            (st':=finished_state) (sent:=routed_sent)
            (commands:=routed_commands) Hfinish).
        eapply cadence_honest_net_handler_own_vote_sticky; eauto.
      }
      {
        inversion Hhandler; subst; exact Hsent.
      }
    }
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
          (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] commands] eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      rewrite
        (cadence_finish_acs_step_chorus
          now acs_outputs (cls_chorus st) (cls_conductor st) acs'
          (outputs:=finished_outputs) (st':=finished_state)
          (commands:=commands) Hfinish).
      exact Hsent.
    }
  Qed.

  Lemma cadence_combined_honest_input_handler_own_vote_sticky
      (me : Validator) (inp : CadenceInputT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (target : SlotT) :
    cadence_honest_input_handler
      validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      me inp st = (outputs, st', sent) ->
    mss_own_vote_sent (get_slot_state target (cls_chorus st)) = true ->
    mss_own_vote_sent (get_slot_state target (cls_chorus st')) = true.
  Proof.
    intros Hhandler Hsent.
    destruct inp as [proposal | now s mb cert].
    {
      cbn [cadence_honest_input_handler] in Hhandler.
      destruct
        (honest_input_handler
          validators cadence_validator_sign_fallback_entry
          cadence_validator_sign_commit_entries
          cadence_valid_mvba_input valid_mvba_certificate
          me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      cbn.
      eapply cadence_honest_input_handler_own_vote_sticky; eauto.
    }
    {
      cbn [cadence_honest_input_handler] in Hhandler.
      destruct
        (honest_input_handler
          validators cadence_validator_sign_fallback_entry
          cadence_validator_sign_commit_entries
          cadence_valid_mvba_input valid_mvba_certificate
          me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      rewrite
        (cadence_finish_chorus_step_chorus
          (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
          (chorus:=chorus') (conductor:=cls_conductor st)
          (acs:=cls_acs st) (outputs:=finished_outputs)
          (st':=finished_state) (sent:=routed_sent)
          (commands:=routed_commands) Hfinish).
      eapply cadence_honest_input_handler_own_vote_sticky; eauto.
    }
  Qed.

  Lemma cadence_combined_honest_startup_handler_own_vote_preserved
      (me : Validator) (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT))
      (target : SlotT) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, commands) ->
    mss_own_vote_sent (get_slot_state target (cls_chorus st')) =
    mss_own_vote_sent (get_slot_state target (cls_chorus st)).
  Proof.
    intros Hhandler.
    unfold cadence_honest_startup_handler in Hhandler.
    destruct (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'] eqn:Hstartup.
    remember
      (cadence_route_conductor_outputs
        validators conductor_config acs_decision_delay
        me 0 conductor_outputs conductor' (cls_acs st))
      as routed eqn:Hrouted in Hhandler.
    inversion Hhandler.
    reflexivity.
  Qed.

  Lemma cadence_combined_honest_timer_handler_own_vote_sticky
      (now : LocalTime) (me : Validator) (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT))
      (target : SlotT) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, commands) ->
    mss_own_vote_sent (get_slot_state target (cls_chorus st)) = true ->
    mss_own_vote_sent (get_slot_state target (cls_chorus st')) = true.
  Proof.
    intros Hhandler Hsent.
    destruct tm as [chorus_timer | open_slot | window].
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (honest_timer_handler
          validators network_delta phase_gap
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_proposal_root cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock
          now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent commands; clear Hhandler.
      rewrite
        (cadence_finish_chorus_step_chorus
          (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
          (chorus:=chorus') (conductor:=cls_conductor st)
          (acs:=cls_acs st) (outputs:=finished_outputs)
          (st':=finished_state) (sent:=routed_sent)
          (commands:=routed_commands) Hfinish).
      eapply cadence_honest_timer_handler_own_vote_sticky; eauto.
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (cadence_open_scheduled_prefix
          network_delta phase_gap clock_epsilon conductor_config
          me (slot_number open_slot)
          (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hopen.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent commands; clear Hhandler.
      rewrite
        (cadence_finish_chorus_step_chorus
          (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
          (chorus:=chorus') (conductor:=cls_conductor st)
          (acs:=cls_acs st) (outputs:=finished_outputs)
          (st':=finished_state) (sent:=routed_sent)
          (commands:=routed_commands) Hfinish).
      rewrite
        (cadence_open_scheduled_prefix_slot_state
          me (slot_number open_slot)
          (acs_scheduled_slots (cls_conductor st)) target
          (cls_chorus st) (st':=chorus') (outputs:=mcp_outputs)
          (sent:=mcp_sent) (commands:=mcp_commands) Hopen).
      exact Hsent.
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (cadence_acs_handle_decide_timer validators window (cls_acs st))
        as [acs_outputs acs'] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
          (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] routed_commands] eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent commands; clear Hhandler.
      rewrite
        (cadence_finish_acs_step_chorus
          now acs_outputs (cls_chorus st) (cls_conductor st) acs'
          (outputs:=finished_outputs) (st':=finished_state)
          (commands:=routed_commands) Hfinish).
      exact Hsent.
    }
  Qed.

  Lemma cadence_concrete_honest_net_handler_own_vote_sticky
      (now : LocalTime) (me src : Validator) (msg : CadenceMessageT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (target : SlotT) :
    @net_handlers CadenceConcreteTimedParamsT
      now me src msg (CadenceHonestNodeState st) = (outputs, d, sent) ->
    mss_own_vote_sent (get_slot_state target (cls_chorus st)) = true ->
    exists st',
      d = CadenceHonestNodeState st' /\
      mss_own_vote_sent (get_slot_state target (cls_chorus st')) = true.
  Proof.
    intros Hhandler Hsent.
    cbn in Hhandler.
    unfold cadence_net_handler in Hhandler.
    destruct
      (cadence_honest_net_handler
        validators network_delta
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        cadence_validator_sign_entry cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_validator_sign_commit_entries
        valid_chunk_message valid_vote_message cadence_valid_fast_metablock
        cadence_valid_commit_vote cadence_valid_fast_commit_certificate
        valid_fallback_vote cadence_valid_mvba_input
        cadence_try_fast_metablock cadence_try_fast_commit_certificate
        cadence_try_fallback_metablock conductor_config acs_decision_delay
        now me src msg st)
      as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst d outputs sent.
    exists honest_state'.
    split.
    {
      reflexivity.
    }
    {
      eapply cadence_combined_honest_net_handler_own_vote_sticky; eauto.
    }
  Qed.

  Lemma cadence_concrete_honest_input_handler_own_vote_sticky
      (me : Validator) (inp : CadenceInputT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (target : SlotT) :
    @input_handlers CadenceConcreteTimedParamsT
      me inp (CadenceHonestNodeState st) = (outputs, d, sent) ->
    mss_own_vote_sent (get_slot_state target (cls_chorus st)) = true ->
    exists st',
      d = CadenceHonestNodeState st' /\
      mss_own_vote_sent (get_slot_state target (cls_chorus st')) = true.
  Proof.
    intros Hhandler Hsent.
    cbn in Hhandler.
    unfold cadence_input_handler in Hhandler.
    destruct
      (cadence_honest_input_handler
        validators cadence_validator_sign_fallback_entry
        cadence_validator_sign_commit_entries
        cadence_valid_mvba_input valid_mvba_certificate
        conductor_config acs_decision_delay me inp st)
      as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst d outputs sent.
    exists honest_state'.
    split.
    {
      reflexivity.
    }
    {
      eapply cadence_combined_honest_input_handler_own_vote_sticky; eauto.
    }
  Qed.

  Lemma cadence_concrete_honest_startup_handler_own_vote_preserved
      (me : Validator) (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT))
      (target : SlotT) :
    @startup_handler CadenceConcreteTimedParamsT
      me (CadenceHonestNodeState st) = (outputs, d, sent, commands) ->
    exists st',
      d = CadenceHonestNodeState st' /\
      mss_own_vote_sent (get_slot_state target (cls_chorus st')) =
      mss_own_vote_sent (get_slot_state target (cls_chorus st)).
  Proof.
    intros Hhandler.
    cbn [cadence_startup_handler cadence_honest_startup_handler] in Hhandler.
    inversion Hhandler; subst d outputs sent commands.
    eexists.
    split; reflexivity.
  Qed.

  Lemma cadence_concrete_honest_timer_handler_own_vote_sticky
      (now : LocalTime) (me : Validator) (tm : CadenceTimerT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT))
      (target : SlotT) :
    @handle_timer CadenceConcreteTimedParamsT
      now me tm (CadenceHonestNodeState st) = (outputs, d, sent, commands) ->
    mss_own_vote_sent (get_slot_state target (cls_chorus st)) = true ->
    exists st',
      d = CadenceHonestNodeState st' /\
      mss_own_vote_sent (get_slot_state target (cls_chorus st')) = true.
  Proof.
    intros Hhandler Hsent.
    cbn in Hhandler.
    unfold cadence_timer_handler in Hhandler.
    destruct
      (cadence_honest_timer_handler
        validators network_delta phase_gap clock_epsilon
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root
        cadence_validator_sign_proposal_root cadence_validator_sign_entry
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock conductor_config acs_decision_delay
        now me tm st)
      as [[[honest_outputs honest_state'] honest_sent] honest_commands]
      eqn:Hhonest.
    inversion Hhandler; subst d outputs sent commands.
    exists honest_state'.
    split.
    {
      reflexivity.
    }
    {
      eapply cadence_combined_honest_timer_handler_own_vote_sticky; eauto.
    }
  Qed.

  Lemma cadence_timed_step_honest_own_vote_sticky
      (net net' : CadenceConcreteNetworkT) (ev : CadenceConcreteEventT)
      (v : Validator) (target : SlotT) (st : CadenceLocalStateT) :
    @timed_step CadenceConcreteTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    mss_own_vote_sent (get_slot_state target (cls_chorus st)) = true ->
    exists st',
      tn_state net' v = CadenceHonestNodeState st' /\
      mss_own_vote_sent (get_slot_state target (cls_chorus st')) = true.
  Proof.
    intros Hstep Hstate Hsent.
    destruct Hstep as
      [ net0 event_time pre post packet outputs d sent new_packets
        next_id' Htime Hqueue Hstarted Hhandler Htag
      | net0 event_time node inp outputs d sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_empty Htag
      | net0 event_time node inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htimers Htag
      | net0 event_time node outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent
        timer_commands new_packets next_id' Htime Htimers Hstarted
        Hdeadline Hhandler Htag
      | net0 event_time pre post packet Htime Hqueue
      | net0 event_time Htime ];
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst packet)) as [-> | Hneq].
      {
        rewrite Hstate in Hhandler.
        destruct
          (cadence_concrete_honest_net_handler_own_vote_sticky
            (local_time (tp_dst packet) event_time)
            (tp_dst packet) (tp_src packet) (tp_body packet) st
            (d:=d) (outputs:=outputs) (sent:=sent)
            target Hhandler Hsent)
          as [st' [Hd Hvote]].
        exists st'.
        split.
        {
          rewrite update_node_state_eq, Hd.
          reflexivity.
        }
        {
          exact Hvote.
        }
      }
      {
        exists st.
        split.
        {
          rewrite update_node_state_neq by exact Hneq.
          exact Hstate.
        }
        {
          exact Hsent.
        }
      }
    }
    all: try
      (destruct (decide (v = node)) as [-> | Hneq];
       [ rewrite Hstate in Hhandler
       | exists st; split;
         [ rewrite update_node_state_neq by exact Hneq; exact Hstate
         | exact Hsent ] ]).
    {
      destruct
        (cadence_concrete_honest_input_handler_own_vote_sticky
          node inp st (d:=d) (outputs:=outputs) (sent:=sent)
          target Hhandler Hsent)
        as [st' [Hd Hvote]].
      exists st'.
      split.
      {
        rewrite update_node_state_eq, Hd.
        reflexivity.
      }
      {
        exact Hvote.
      }
    }
    {
      destruct
        (cadence_concrete_honest_input_handler_own_vote_sticky
          node inp st (d:=d) (outputs:=outputs) (sent:=sent)
          target Hhandler Hsent)
        as [st' [Hd Hvote]].
      exists st'.
      split.
      {
        rewrite update_node_state_eq, Hd.
        reflexivity.
      }
      {
        exact Hvote.
      }
    }
    {
      destruct
        (cadence_concrete_honest_startup_handler_own_vote_preserved
          (me:=node) (st:=st) (d:=d) (outputs:=outputs) (sent:=sent)
          (commands:=timer_commands) target Hhandler)
        as [st' [Hd Hvote]].
      exists st'.
      split.
      {
        rewrite update_node_state_eq, Hd.
        reflexivity.
      }
      {
        rewrite Hvote.
        exact Hsent.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [-> | Hneq].
      {
        rewrite Hstate in Hhandler.
        destruct
          (cadence_concrete_honest_timer_handler_own_vote_sticky
            (local_time (st_owner scheduled) event_time)
            (st_owner scheduled) (st_timer scheduled) st
            (d:=d) (outputs:=outputs) (sent:=sent)
            (commands:=timer_commands) target Hhandler Hsent)
          as [st' [Hd Hvote]].
        exists st'.
        split.
        {
          rewrite update_node_state_eq, Hd.
          reflexivity.
        }
        {
          exact Hvote.
        }
      }
      {
        exists st.
        split.
        {
          rewrite update_node_state_neq by exact Hneq.
          exact Hstate.
        }
        {
          exact Hsent.
        }
      }
    }
    all: exists st; split; [exact Hstate | exact Hsent].
  Qed.

  Lemma cadence_timed_step_star_honest_own_vote_sticky
      (net net' : CadenceConcreteNetworkT) (tr : list CadenceConcreteEventT)
      (v : Validator) (target : SlotT) (st : CadenceLocalStateT) :
    @timed_step_star CadenceConcreteTimedParamsT net net' tr ->
    tn_state net v = CadenceHonestNodeState st ->
    mss_own_vote_sent (get_slot_state target (cls_chorus st)) = true ->
    exists st',
      tn_state net' v = CadenceHonestNodeState st' /\
      mss_own_vote_sent (get_slot_state target (cls_chorus st')) = true.
  Proof.
    intros Hsteps.
    revert st.
    induction Hsteps as [net0 | net1 net2 net3 ev rest Hstep Hrest IH];
      intros st Hstate Hsent.
    {
      exists st.
      split; assumption.
    }
    {
      destruct
        (cadence_timed_step_honest_own_vote_sticky
          (net:=net1) (net':=net2) (ev:=ev)
          v target (st:=st) Hstep Hstate Hsent)
        as [st2 [Hstate2 Hsent2]].
      destruct (IH st2 Hstate2 Hsent2) as [st' [Hstate' Hsent']].
      exists st'.
      split; assumption.
    }
  Qed.

  Lemma cadence_slot_vote_phase_sent_vote_facts
      (me dst : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpSlotStateT)
      (sent : list (Validator * McpMessageT))
      (vote : VoteMessageT) :
    slot_vote_phase_step
      validators decrypt_share cadence_validator_sign_entry
      me now s st = (st', sent) ->
    In (dst, MMsgVote vote) sent ->
    vote = vote_message_for
      decrypt_share cadence_validator_sign_entry me s st /\
    vote_message_slot vote = s /\
    vote_message_voter vote = me /\
    mss_own_vote_sent st = false /\
    mss_own_vote_sent st' = true.
  Proof.
    intros Hstep Hin.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (bool_decide
        (slot_deadline s <= now /\ mss_own_vote_sent st = false))
      eqn:Hguard.
    {
      apply bool_decide_eq_true_1 in Hguard.
      destruct Hguard as [_ Hnot_sent].
      inversion Hstep; subst st' sent; clear Hstep.
      unfold broadcast in Hin.
      apply List.in_map_iff in Hin.
      destruct Hin as [receiver [Heq _Hin]].
      inversion Heq; subst vote receiver.
      repeat split; try reflexivity; assumption.
    }
    {
      inversion Hstep; subst sent.
      contradiction.
    }
  Qed.

  Lemma cadence_fallback_redissemination_sends_no_first_round_vote
      (s : SlotT) (proposer dst : Validator) (root : Root)
      (proposer_sig : Sig) (vote : VoteMessageT) :
    ~ In (dst, (MMsgVote vote : McpMessageT))
        (fallback_redissemination_messages
          validators fallback_reencoded_chunk
          fallback_reencoded_merkle_proof
          s proposer root proposer_sig).
  Proof.
    intros Hin.
    unfold fallback_redissemination_messages in Hin.
    apply List.in_map_iff in Hin.
    destruct Hin as [receiver [Heq _Hin]].
    discriminate Heq.
  Qed.

  Lemma cadence_fallback_signed_evidence_messages_sends_no_first_round_vote
      (me dst : Validator) (s : SlotT) (st : McpSlotStateT)
      (proposer : Validator)
      (item : (Validator * EvidenceT) * list (Validator * McpMessageT))
      (vote : VoteMessageT) :
    fallback_signed_evidence_and_messages_for_proposer
      validators fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      cadence_validator_sign_fallback_entry
      me s st proposer = item ->
    ~ In (dst, (MMsgVote vote : McpMessageT)) (snd item).
  Proof.
    intros Hitem Hin.
    unfold fallback_signed_evidence_and_messages_for_proposer in Hitem.
    destruct
      (fallback_decoded_root me s proposer
        (mss_votes st) (mss_chunks st))
      as [[root proposer_sig] |].
    {
      inversion Hitem; subst item.
      eapply cadence_fallback_redissemination_sends_no_first_round_vote;
        eauto.
    }
    {
      inversion Hitem; subst item.
      contradiction.
    }
  Qed.

  Lemma cadence_fallback_evidence_messages_sends_no_first_round_vote
      (me dst : Validator) (s : SlotT) (st : McpSlotStateT)
      (proposers : list Validator)
      (evidence : list (Validator * EvidenceT))
      (messages : list (Validator * McpMessageT))
      (vote : VoteMessageT) :
    fallback_evidence_and_messages_for_proposers
      validators fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      cadence_validator_sign_fallback_entry
      me s st proposers = (evidence, messages) ->
    ~ In (dst, (MMsgVote vote : McpMessageT)) messages.
  Proof.
    revert evidence messages.
    induction proposers as [|proposer rest IH];
      intros evidence messages Hmessages Hin.
    {
      inversion Hmessages; subst messages.
      contradiction.
    }
    {
      cbn in Hmessages.
      destruct
        (fallback_evidence_and_messages_for_proposers
          validators fallback_reencoded_chunk
          fallback_reencoded_merkle_proof fallback_decoded_root
          cadence_validator_sign_fallback_entry me s st rest)
        as [rest_evidence rest_messages] eqn:Hrest.
      assert (Hrest_no : ~ In (dst, MMsgVote vote) rest_messages).
      {
        eapply IH; eauto.
      }
      destruct (lookup_evidence proposer (mss_evidence st))
        as [old |] eqn:Hlookup.
      2: {
        destruct
          (fallback_signed_evidence_and_messages_for_proposer
            validators fallback_reencoded_chunk
            fallback_reencoded_merkle_proof fallback_decoded_root
            cadence_validator_sign_fallback_entry me s st proposer)
          as [new_evidence new_messages] eqn:Hnew.
        inversion Hmessages; subst messages.
        apply List.in_app_iff in Hin.
        destruct Hin as [Hin | Hin].
        {
          eapply
            cadence_fallback_signed_evidence_messages_sends_no_first_round_vote;
            eauto.
        }
        {
          exact (Hrest_no Hin).
        }
      }
      destruct old.
      all: try
        (destruct
          (fallback_signed_evidence_and_messages_for_proposer
            validators fallback_reencoded_chunk
            fallback_reencoded_merkle_proof fallback_decoded_root
            cadence_validator_sign_fallback_entry me s st proposer)
          as [new_evidence new_messages] eqn:Hnew;
         inversion Hmessages; subst messages;
         apply List.in_app_iff in Hin;
         destruct Hin as [Hin | Hin];
         [ eapply
             cadence_fallback_signed_evidence_messages_sends_no_first_round_vote;
           eauto
         | exact (Hrest_no Hin) ]).
      inversion Hmessages; subst messages.
      exact (Hrest_no Hin).
    }
  Qed.

  Lemma cadence_fallback_vote_messages_sends_no_first_round_vote
      (me dst : Validator) (s : SlotT) (st : McpSlotStateT)
      (fallback_vote : FallbackVoteMessageT)
      (messages : list (Validator * McpMessageT))
      (vote : VoteMessageT) :
    fallback_vote_and_messages_for
      validators fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      me s st = (fallback_vote, messages) ->
    ~ In (dst, (MMsgVote vote : McpMessageT)) messages.
  Proof.
    intros Hmessages Hin.
    unfold fallback_vote_and_messages_for in Hmessages.
    destruct
      (fallback_evidence_and_messages_for_proposers
        validators fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        cadence_validator_sign_fallback_entry
        me s st (slot_proposers s))
      as [evidence sent] eqn:Hsent.
    inversion Hmessages; subst messages.
    eapply cadence_fallback_evidence_messages_sends_no_first_round_vote;
      eauto.
  Qed.

  Lemma cadence_slot_fallback_phase_sends_no_first_round_vote
      (gap : nat) (me dst : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpSlotStateT)
      (sent : list (Validator * McpMessageT))
      (vote : VoteMessageT) :
    slot_fallback_phase_step
      validators gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      me now s st = (st', sent) ->
    ~ In (dst, MMsgVote vote) sent.
  Proof.
    intros Hstep Hin.
    unfold slot_fallback_phase_step in Hstep.
    case_bool_decide.
    {
      destruct
        (fallback_vote_and_messages_for
          validators fallback_reencoded_chunk
          fallback_reencoded_merkle_proof fallback_decoded_root
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot me s st)
        as [fallback_vote sent_chunks] eqn:Hmessages.
      inversion Hstep; subst sent; clear Hstep.
      apply List.in_app_iff in Hin.
      destruct Hin as [Hin | Hin].
      {
        eapply cadence_fallback_vote_messages_sends_no_first_round_vote;
          eauto.
      }
      {
        unfold broadcast in Hin.
        apply List.in_map_iff in Hin.
        destruct Hin as [receiver [Heq _Hin]].
        discriminate Heq.
      }
    }
    {
      inversion Hstep; subst sent.
      contradiction.
    }
  Qed.

  Lemma cadence_slot_phase_sent_vote_facts
      (gap : nat) (me dst : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : VoteMessageT) :
    slot_phase_step
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s st = (outputs, st', sent) ->
    In (dst, MMsgVote vote) sent ->
    exists slot_state,
      vote = vote_message_for
        decrypt_share cadence_validator_sign_entry me s slot_state /\
      vote_message_slot vote = s /\
      vote_message_voter vote = me /\
      mss_own_vote_sent (get_slot_state s st) = false /\
      mss_own_vote_sent (get_slot_state s st') = true.
  Proof.
    intros Hstep Hin.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st).
    {
      destruct
        (slot_vote_phase_step
          validators decrypt_share cadence_validator_sign_entry
          me now s (get_slot_state s st))
        as [st_vote sent_vote] eqn:Hvote.
      destruct
        (slot_fallback_phase_step
          validators gap
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          fallback_decoded_root cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot me now s st_vote)
        as [st_fallback sent_fallback] eqn:Hfallback.
      destruct
        (slot_mvba_phase_step
          gap cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock now s st_fallback)
        as [st_mvba outputs_mvba] eqn:Hmvba.
      inversion Hstep; subst st' outputs sent; clear Hstep.
      apply List.in_app_iff in Hin.
      destruct Hin as [Hin | Hin].
      {
        destruct
          (cadence_slot_vote_phase_sent_vote_facts
            me dst now s (get_slot_state s st) vote Hvote Hin)
          as [Heq [Hslot [Hvoter [Hbefore Hafter_vote]]]].
        exists (get_slot_state s st).
        repeat split; try assumption.
        rewrite cadence_get_put_slot_state_eq.
        rewrite
          (cadence_slot_mvba_phase_own_vote_preserved
            gap now s st_fallback
            (st':=st_mvba) (outputs:=outputs_mvba) Hmvba).
        rewrite
          (cadence_slot_fallback_phase_own_vote_preserved
            gap me now s st_vote
            (st':=st_fallback) (sent:=sent_fallback) Hfallback).
        exact Hafter_vote.
      }
      {
        exfalso.
        eapply cadence_slot_fallback_phase_sends_no_first_round_vote; eauto.
      }
    }
    {
      inversion Hstep; subst sent.
      contradiction.
    }
  Qed.

  Lemma cadence_process_fast_metablock_sends_no_first_round_vote
      (me dst : Validator) (s : SlotT) (mb : MetaBlockT)
      (st st' : McpSlotStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : VoteMessageT) :
    process_fast_metablock
      validators recover_proposals cadence_validator_sign_commit_entries
      me s mb st = (st', outputs, sent) ->
    ~ In (dst, MMsgVote vote) sent.
  Proof.
    intros Hstep Hin.
    unfold process_fast_metablock in Hstep.
    cbn in Hstep.
    destruct (bool_decide (mss_fast_block_sent st = false)); cbn in Hstep.
    2: {
      inversion Hstep; subst sent.
      contradiction.
    }
    destruct (bool_decide (mss_path_vote st = PathVoteNone)); cbn in Hstep.
    {
      inversion Hstep; subst sent.
      apply List.in_app_iff in Hin.
      destruct Hin as [Hin | Hin].
      all: unfold broadcast in Hin; apply List.in_map_iff in Hin;
        destruct Hin as [receiver [Heq _Hin]]; discriminate Heq.
    }
    {
      inversion Hstep; subst sent.
      unfold broadcast in Hin.
      apply List.in_map_iff in Hin.
      destruct Hin as [receiver [Heq _Hin]].
      discriminate Heq.
    }
  Qed.

  Lemma cadence_process_fast_metablock_and_due_mvba_sends_no_first_round_vote
      (gap : nat) (me dst : Validator) (now : LocalTime)
      (s : SlotT) (mb : MetaBlockT)
      (st st' : McpSlotStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : VoteMessageT) :
    process_fast_metablock_and_due_mvba
      validators gap recover_proposals
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s mb st = (st', outputs, sent) ->
    ~ In (dst, MMsgVote vote) sent.
  Proof.
    intros Hstep Hin.
    unfold process_fast_metablock_and_due_mvba in Hstep.
    destruct
      (process_fast_metablock
        validators recover_proposals cadence_validator_sign_commit_entries
        me s mb st)
      as [[st_after_fast outputs_fast] sent_fast] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
        gap cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock now s st_after_fast)
      as [st_after_mvba outputs_mvba] eqn:Hmvba.
    inversion Hstep; subst sent.
    eapply cadence_process_fast_metablock_sends_no_first_round_vote; eauto.
  Qed.

  Lemma cadence_honest_timer_handler_sent_vote_facts
      (now : LocalTime) (me dst : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (commands : list (timer_command McpTimerT))
      (vote : VoteMessageT) :
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      now me tm st = (outputs, st', sent, commands) ->
    In (dst, MMsgVote vote) sent ->
    exists slot_state,
      vote = vote_message_for
        decrypt_share cadence_validator_sign_entry me
        (vote_message_slot vote) slot_state /\
      vote_message_voter vote = me /\
      mss_own_vote_sent
        (get_slot_state (vote_message_slot vote) st) = false /\
      mss_own_vote_sent
        (get_slot_state (vote_message_slot vote) st') = true.
  Proof.
    intros Hhandler Hin.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [phase_slot | phase_slot | phase_slot | phase_slot].
    {
      unfold slot_start_timer_step in Hhandler.
      destruct
        (partition_due_proposals
          validators network_delta proposal_root proposal_chunk
          proposal_merkle_proof cadence_validator_sign_proposal_root
          me now st (mls_pending_proposals st))
        as [remaining proposal_messages] eqn:Hpartition.
      inversion Hhandler; subst sent.
      clear Hhandler.
      destruct
        (cadence_partition_due_proposals_messages_are_chunks
          me now st (mls_pending_proposals st)
          (remaining:=remaining) (sent:=proposal_messages)
          Hpartition dst (MMsgVote vote) Hin)
        as [chunk Heq].
      discriminate Heq.
    }
    all:
      destruct
        (slot_phase_step
          validators phase_gap
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_entry cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock
          me now phase_slot st)
        as [[phase_outputs phase_state] phase_sent] eqn:Hphase;
      inversion Hhandler; subst st' outputs sent commands; clear Hhandler;
      destruct
        (cadence_slot_phase_sent_vote_facts
          phase_gap me dst now phase_slot st vote Hphase Hin)
        as [slot_state [Heq [Hslot [Hvoter [Hbefore Hafter]]]]];
      subst phase_slot;
      exists slot_state;
      repeat split; assumption.
  Qed.

  Lemma cadence_broadcast_first_round_vote_inv
      (msg : McpMessageT) (dst : Validator) (vote : VoteMessageT) :
    In (dst, MMsgVote vote) (broadcast validators msg) ->
    msg = MMsgVote vote.
  Proof.
    intros Hin.
    unfold broadcast in Hin.
    apply List.in_map_iff in Hin.
    destruct Hin as [receiver [Heq _Hin]].
    inversion Heq.
    reflexivity.
  Qed.

  Lemma cadence_honest_net_handler_sent_vote_facts
      (gap : nat) (now : LocalTime) (me src dst : Validator)
      (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : VoteMessageT) :
    honest_net_handler
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    In (dst, MMsgVote vote) sent ->
    exists slot_state,
      vote = vote_message_for
        decrypt_share cadence_validator_sign_entry me
        (vote_message_slot vote) slot_state /\
      vote_message_voter vote = me /\
      mss_own_vote_sent
        (get_slot_state (vote_message_slot vote) st) = false /\
      mss_own_vote_sent
        (get_slot_state (vote_message_slot vote) st') = true.
  Proof.
    intros Hhandler Hin.
    unfold honest_net_handler in Hhandler.
    destruct msg as
      [chunk | incoming_vote | fast_slot mb | incoming_commit_vote |
       qc_slot entries cert | incoming_fallback_vote |
       incoming_fallback_commit_vote | commit_slot entries cert |
       commit_slot mb cert].
    {
      destruct (valid_chunk_message chunk).
      {
        case_bool_decide.
        {
          inversion Hhandler; subst st' outputs sent.
          destruct
            (bool_decide (chunk_message_recipient chunk = me));
            simpl in Hin.
          {
            pose proof
              (cadence_broadcast_first_round_vote_inv
                (MMsgChunk chunk) dst vote Hin) as Heq.
            discriminate Heq.
          }
          {
            contradiction.
          }
        }
        {
          inversion Hhandler; subst sent; contradiction.
        }
      }
      {
        inversion Hhandler; subst sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        set (slot_state0 := get_slot_state (vote_message_slot incoming_vote) st).
        set (slot_state :=
          if vote_seen incoming_vote (mss_votes slot_state0)
          then slot_state0
          else record_vote incoming_vote slot_state0).
        fold slot_state0 in Hhandler.
        fold slot_state in Hhandler.
        assert (Hslot_own :
          mss_own_vote_sent slot_state = mss_own_vote_sent slot_state0).
        {
          unfold slot_state.
          destruct (vote_seen incoming_vote (mss_votes slot_state0));
            [reflexivity | apply cadence_record_vote_own_vote_preserved].
        }
        destruct
          (cadence_try_fast_metablock
            (vote_message_slot incoming_vote) (mss_votes slot_state))
          as [fast_mb |] eqn:Hfast.
        {
          case_bool_decide.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                validators gap recover_proposals
                cadence_validator_sign_commit_entries
                cadence_valid_fast_metablock cadence_valid_mvba_input
                cadence_try_fallback_metablock
                me now (vote_message_slot incoming_vote) fast_mb slot_state)
              as [[slot_state' fast_outputs] fast_sent] eqn:Hprocess.
            inversion Hhandler; subst sent.
            exfalso.
            eapply
              cadence_process_fast_metablock_and_due_mvba_sends_no_first_round_vote;
              eauto.
          }
          {
            destruct
              (slot_phase_step
                validators gap
                fallback_reencoded_chunk fallback_reencoded_merkle_proof
                decrypt_share fallback_decoded_root
                cadence_validator_sign_entry
                cadence_validator_sign_fallback_entry
                cadence_validator_sign_fallback_slot
                cadence_valid_fast_metablock cadence_valid_mvba_input
                cadence_try_fallback_metablock
                me now (vote_message_slot incoming_vote)
                (put_slot_state
                  (vote_message_slot incoming_vote) slot_state st))
              as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
            inversion Hhandler; subst st' outputs sent.
            destruct
              (cadence_slot_phase_sent_vote_facts
                gap me dst now (vote_message_slot incoming_vote)
                (put_slot_state
                  (vote_message_slot incoming_vote) slot_state st)
                vote Hphase Hin)
              as [source_state [Heq [Hslot [Hvoter [Hbefore Hafter]]]]].
            rewrite Hslot.
            exists source_state.
            repeat split; try assumption.
            rewrite cadence_get_put_slot_state_eq in Hbefore.
            rewrite Hslot_own in Hbefore.
            exact Hbefore.
          }
        }
        {
          destruct
            (slot_phase_step
              validators gap
              fallback_reencoded_chunk fallback_reencoded_merkle_proof
              decrypt_share fallback_decoded_root
              cadence_validator_sign_entry
              cadence_validator_sign_fallback_entry
              cadence_validator_sign_fallback_slot
              cadence_valid_fast_metablock cadence_valid_mvba_input
              cadence_try_fallback_metablock
              me now (vote_message_slot incoming_vote)
              (put_slot_state
                (vote_message_slot incoming_vote) slot_state st))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          inversion Hhandler; subst st' outputs sent.
          destruct
            (cadence_slot_phase_sent_vote_facts
              gap me dst now (vote_message_slot incoming_vote)
              (put_slot_state
                (vote_message_slot incoming_vote) slot_state st)
              vote Hphase Hin)
            as [source_state [Heq [Hslot [Hvoter [Hbefore Hafter]]]]].
          rewrite Hslot.
          exists source_state.
          repeat split; try assumption.
          rewrite cadence_get_put_slot_state_eq in Hbefore.
          rewrite Hslot_own in Hbefore.
          exact Hbefore.
        }
      }
      {
        inversion Hhandler; subst sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (process_fast_metablock_and_due_mvba
            validators gap recover_proposals
            cadence_validator_sign_commit_entries
            cadence_valid_fast_metablock cadence_valid_mvba_input
            cadence_try_fallback_metablock
            me now fast_slot mb (get_slot_state fast_slot st))
          as [[slot_state' fast_outputs] fast_sent] eqn:Hprocess.
        inversion Hhandler; subst sent.
        exfalso.
        eapply
          cadence_process_fast_metablock_and_due_mvba_sends_no_first_round_vote;
          eauto.
      }
      {
        inversion Hhandler; subst sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        set (slot_state := record_commit_vote incoming_commit_vote
          (get_slot_state (commit_vote_slot incoming_commit_vote) st)).
        fold slot_state in Hhandler.
        destruct
          (cadence_try_fast_commit_certificate
            (commit_vote_slot incoming_commit_vote)
            (commit_vote_entries incoming_commit_vote)
            (mss_commit_votes slot_state)) as [commit_cert |].
        all: try case_bool_decide.
        all: try
          (destruct (emit_commit_outputs recover_proposals
            (commit_vote_slot incoming_commit_vote)
            (mkMetaBlock (commit_vote_slot incoming_commit_vote)
              (List.map
                (fun entry =>
                  (entry_proposer entry,
                   EvidenceFastQC entry (@nil SignedEntryT)))
                (commit_vote_entries incoming_commit_vote)) None)
            (put_slot_state
              (commit_vote_slot incoming_commit_vote) slot_state st))).
        all: inversion Hhandler; subst sent; try contradiction.
        pose proof
          (cadence_broadcast_first_round_vote_inv
            (MMsgFastCommitQC
              (commit_vote_slot incoming_commit_vote)
              (commit_vote_entries incoming_commit_vote) commit_cert)
            dst vote Hin) as Heq.
        discriminate Heq.
      }
      {
        inversion Hhandler; subst sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        destruct (emit_commit_outputs recover_proposals qc_slot
          (mkMetaBlock qc_slot
            (List.map
              (fun entry =>
                (entry_proposer entry,
                 EvidenceFastQC entry (@nil SignedEntryT))) entries) None) st).
        inversion Hhandler; subst sent.
        pose proof
          (cadence_broadcast_first_round_vote_inv
            (MMsgFastCommitQC qc_slot entries cert) dst vote Hin) as Heq.
        discriminate Heq.
      }
      {
        inversion Hhandler; subst sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        set (slot_state := record_fallback_vote incoming_fallback_vote
          (get_slot_state (fallback_vote_slot incoming_fallback_vote) st)).
        fold slot_state in Hhandler.
        destruct
          (slot_phase_step
            validators gap
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share fallback_decoded_root
            cadence_validator_sign_entry cadence_validator_sign_fallback_entry
            cadence_validator_sign_fallback_slot
            cadence_valid_fast_metablock cadence_valid_mvba_input
            cadence_try_fallback_metablock
            me now (fallback_vote_slot incoming_fallback_vote)
            (put_slot_state
              (fallback_vote_slot incoming_fallback_vote) slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst st' outputs sent.
        destruct
          (cadence_slot_phase_sent_vote_facts
            gap me dst now (fallback_vote_slot incoming_fallback_vote)
            (put_slot_state
              (fallback_vote_slot incoming_fallback_vote) slot_state st)
            vote Hphase Hin)
          as [source_state [Heq [Hslot [Hvoter [Hbefore Hafter]]]]].
        rewrite Hslot.
        exists source_state.
        repeat split; try assumption.
        rewrite cadence_get_put_slot_state_eq in Hbefore.
        unfold slot_state in Hbefore.
        rewrite cadence_record_fallback_vote_own_vote_preserved in Hbefore.
        exact Hbefore.
      }
      {
        inversion Hhandler; subst sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        set (slot_state :=
          record_fallback_commit_vote incoming_fallback_commit_vote
            (get_slot_state
              (fallback_commit_vote_slot incoming_fallback_commit_vote) st)).
        fold slot_state in Hhandler.
        destruct
          (try_fallback_commit_certificate
            validators cadence_validator_sign_fallback_entry
            cadence_validator_sign_commit_entries
            (fallback_commit_vote_slot incoming_fallback_commit_vote)
            (fallback_commit_vote_entries incoming_fallback_commit_vote)
            (mss_fallback_commit_votes slot_state)) as [commit_cert |].
        all: try
          destruct
            (fallback_commit_certificate_valid
              validators cadence_validator_sign_fallback_entry
              cadence_validator_sign_commit_entries
              (fallback_commit_vote_slot incoming_fallback_commit_vote)
              (fallback_commit_vote_entries incoming_fallback_commit_vote)
              commit_cert).
        all: try
          (destruct (emit_commit_outputs recover_proposals
            (fallback_commit_vote_slot incoming_fallback_commit_vote)
            (mkMetaBlock
              (fallback_commit_vote_slot incoming_fallback_commit_vote)
              (List.map
                (fun entry =>
                  (entry_proposer entry,
                   EvidenceFallbackQC entry (@nil SignedEntryT)))
                (fallback_commit_vote_entries incoming_fallback_commit_vote))
              (Some []))
            (put_slot_state
              (fallback_commit_vote_slot incoming_fallback_commit_vote)
              slot_state st))).
        all: inversion Hhandler; subst sent; try contradiction.
        pose proof
          (cadence_broadcast_first_round_vote_inv
            (MMsgFallbackCommitQC
              (fallback_commit_vote_slot incoming_fallback_commit_vote)
              (fallback_commit_vote_entries incoming_fallback_commit_vote)
              commit_cert) dst vote Hin) as Heq.
        discriminate Heq.
      }
      {
        inversion Hhandler; subst sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        destruct (emit_commit_outputs recover_proposals commit_slot
          (mkMetaBlock commit_slot
            (List.map
              (fun entry =>
                (entry_proposer entry,
                 EvidenceFallbackQC entry (@nil SignedEntryT))) entries)
            (Some [])) st).
        inversion Hhandler; subst sent.
        pose proof
          (cadence_broadcast_first_round_vote_inv
            (MMsgFallbackCommitQC commit_slot entries cert)
            dst vote Hin) as Heq.
        discriminate Heq.
      }
      {
        inversion Hhandler; subst sent; contradiction.
      }
    }
    {
      inversion Hhandler; subst sent; contradiction.
    }
  Qed.

  Lemma cadence_combined_honest_net_handler_sent_vote_facts
      (now : LocalTime) (me src dst : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (vote : VoteMessageT) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    In (dst, CMsgChorus (MMsgVote vote)) sent ->
    exists slot_state,
      vote = vote_message_for
        decrypt_share cadence_validator_sign_entry me
        (vote_message_slot vote) slot_state /\
      vote_message_voter vote = me /\
      mss_own_vote_sent
        (get_slot_state (vote_message_slot vote) (cls_chorus st)) = false /\
      mss_own_vote_sent
        (get_slot_state (vote_message_slot vote) (cls_chorus st')) = true.
  Proof.
    intros Hhandler Hin.
    destruct msg as [chorus_msg | acs_msg].
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (match chorus_msg with
         | MMsgFastCommitQC s _ _ | MMsgFallbackCommitQC s _ _ =>
             active_participating s (cls_chorus st)
         | _ => true
         end) eqn:Hactive.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      destruct
        (honest_net_handler
          validators network_delta
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fallback_decoded_root
          cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_validator_sign_commit_entries
          valid_chunk_message valid_vote_message cadence_valid_fast_metablock
          cadence_valid_commit_vote cadence_valid_fast_commit_certificate
          valid_fallback_vote cadence_valid_mvba_input
          cadence_try_fast_metablock cadence_try_fast_commit_certificate
          cadence_try_fallback_metablock
          now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      apply List.in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        pose proof
          (cadence_wrap_mcp_sent_chorus_inv
            mcp_sent dst (MMsgVote vote) Hin) as Hmcp_sent.
        destruct
          (cadence_honest_net_handler_sent_vote_facts
            network_delta now me src dst chorus_msg (cls_chorus st)
            (st':=chorus') (outputs:=mcp_outputs) (sent:=mcp_sent)
            vote Hmcp Hmcp_sent)
          as [slot_state [Heq [Hvoter [Hbefore Hafter]]]].
        exists slot_state.
        repeat split; try assumption.
        rewrite
          (cadence_finish_chorus_step_chorus
            (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
            (chorus:=chorus') (conductor:=cls_conductor st)
            (acs:=cls_acs st) (outputs:=finished_outputs)
            (st':=finished_state) (sent:=routed_sent)
            (commands:=routed_commands) Hfinish).
        exact Hafter.
      }
      {
        exfalso.
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
    }
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
          (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] commands] eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent; clear Hhandler.
      exfalso.
      eapply cadence_wrap_acs_sent_no_chorus.
      exact Hin.
    }
  Qed.

  Lemma cadence_combined_honest_timer_handler_sent_vote_facts
      (now : LocalTime) (me dst : Validator) (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT))
      (vote : VoteMessageT) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, commands) ->
    In (dst, CMsgChorus (MMsgVote vote)) sent ->
    exists slot_state,
      vote = vote_message_for
        decrypt_share cadence_validator_sign_entry me
        (vote_message_slot vote) slot_state /\
      vote_message_voter vote = me /\
      mss_own_vote_sent
        (get_slot_state (vote_message_slot vote) (cls_chorus st)) = false /\
      mss_own_vote_sent
        (get_slot_state (vote_message_slot vote) (cls_chorus st')) = true.
  Proof.
    intros Hhandler Hin.
    destruct tm as [chorus_timer | open_slot | window].
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (honest_timer_handler
          validators network_delta phase_gap
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_proposal_root cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock
          now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent commands; clear Hhandler.
      apply List.in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        pose proof
          (cadence_wrap_mcp_sent_chorus_inv
            mcp_sent dst (MMsgVote vote) Hin) as Hmcp_sent.
        destruct
          (cadence_honest_timer_handler_sent_vote_facts
            now me dst chorus_timer (cls_chorus st)
            (st':=chorus') (outputs:=mcp_outputs) (sent:=mcp_sent)
            (commands:=mcp_commands) vote Hmcp Hmcp_sent)
          as [slot_state [Heq [Hvoter [Hbefore Hafter]]]].
        exists slot_state.
        repeat split; try assumption.
        rewrite
          (cadence_finish_chorus_step_chorus
            (me:=me) (now:=now) (mcp_outputs:=mcp_outputs)
            (chorus:=chorus') (conductor:=cls_conductor st)
            (acs:=cls_acs st) (outputs:=finished_outputs)
            (st':=finished_state) (sent:=routed_sent)
            (commands:=routed_commands) Hfinish).
        exact Hafter.
      }
      {
        exfalso.
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (cadence_open_scheduled_prefix
          network_delta phase_gap clock_epsilon conductor_config
          me (slot_number open_slot)
          (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hopen.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent commands; clear Hhandler.
      apply List.in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        assert (Hmcp_sent : mcp_sent = []).
        {
          eapply cadence_open_scheduled_prefix_sends_nothing.
          exact Hopen.
        }
        subst mcp_sent.
        cbn [wrap_mcp_sent] in Hin.
        contradiction.
      }
      {
        exfalso.
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct (cadence_acs_handle_decide_timer validators window (cls_acs st))
        as [acs_outputs acs'] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
          (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] routed_commands] eqn:Hfinish.
      inversion Hhandler; subst st' outputs sent commands.
      contradiction.
    }
  Qed.

  Lemma cadence_concrete_honest_net_handler_sent_vote_facts
      (now : LocalTime) (me src dst : Validator) (msg : CadenceMessageT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (vote : VoteMessageT) :
    @net_handlers CadenceConcreteTimedParamsT
      now me src msg (CadenceHonestNodeState st) = (outputs, d, sent) ->
    In (dst, CMsgChorus (MMsgVote vote)) sent ->
    exists st' slot_state,
      d = CadenceHonestNodeState st' /\
      vote = vote_message_for
        decrypt_share cadence_validator_sign_entry me
        (vote_message_slot vote) slot_state /\
      vote_message_voter vote = me /\
      mss_own_vote_sent
        (get_slot_state (vote_message_slot vote) (cls_chorus st)) = false /\
      mss_own_vote_sent
        (get_slot_state (vote_message_slot vote) (cls_chorus st')) = true.
  Proof.
    intros Hhandler Hin.
    cbn in Hhandler.
    unfold cadence_net_handler in Hhandler.
    destruct
      (cadence_honest_net_handler
        validators network_delta
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        cadence_validator_sign_entry cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_validator_sign_commit_entries
        valid_chunk_message valid_vote_message cadence_valid_fast_metablock
        cadence_valid_commit_vote cadence_valid_fast_commit_certificate
        valid_fallback_vote cadence_valid_mvba_input
        cadence_try_fast_metablock cadence_try_fast_commit_certificate
        cadence_try_fallback_metablock conductor_config acs_decision_delay
        now me src msg st)
      as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst d outputs sent.
    destruct
      (cadence_combined_honest_net_handler_sent_vote_facts
        now me src dst msg st (st':=honest_state')
        (outputs:=honest_outputs) (sent:=honest_sent)
        vote Hhonest Hin)
      as [slot_state [Heq [Hvoter [Hbefore Hafter]]]].
    exists honest_state', slot_state.
    repeat split; try assumption; reflexivity.
  Qed.

  Lemma cadence_concrete_honest_timer_handler_sent_vote_facts
      (now : LocalTime) (me dst : Validator) (tm : CadenceTimerT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT))
      (vote : VoteMessageT) :
    @handle_timer CadenceConcreteTimedParamsT
      now me tm (CadenceHonestNodeState st) = (outputs, d, sent, commands) ->
    In (dst, CMsgChorus (MMsgVote vote)) sent ->
    exists st' slot_state,
      d = CadenceHonestNodeState st' /\
      vote = vote_message_for
        decrypt_share cadence_validator_sign_entry me
        (vote_message_slot vote) slot_state /\
      vote_message_voter vote = me /\
      mss_own_vote_sent
        (get_slot_state (vote_message_slot vote) (cls_chorus st)) = false /\
      mss_own_vote_sent
        (get_slot_state (vote_message_slot vote) (cls_chorus st')) = true.
  Proof.
    intros Hhandler Hin.
    cbn in Hhandler.
    unfold cadence_timer_handler in Hhandler.
    destruct
      (cadence_honest_timer_handler
        validators network_delta phase_gap clock_epsilon
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root
        cadence_validator_sign_proposal_root cadence_validator_sign_entry
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock conductor_config acs_decision_delay
        now me tm st)
      as [[[honest_outputs honest_state'] honest_sent] honest_commands]
      eqn:Hhonest.
    inversion Hhandler; subst d outputs sent commands.
    destruct
      (cadence_combined_honest_timer_handler_sent_vote_facts
        now me dst tm st (st':=honest_state')
        (outputs:=honest_outputs) (sent:=honest_sent)
        (commands:=honest_commands) vote Hhonest Hin)
      as [slot_state [Heq [Hvoter [Hbefore Hafter]]]].
    exists honest_state', slot_state.
    repeat split; try assumption; reflexivity.
  Qed.

  Lemma cadence_timed_step_honest_first_round_packet_facts
      (net net' : CadenceConcreteNetworkT) (ev : CadenceConcreteEventT)
      (packet : CadenceConcretePacketT) (vote : VoteMessageT)
      (st : CadenceLocalStateT) :
    @timed_step CadenceConcreteTimedParamsT net net' ev ->
    tn_state net (tp_sender packet) = CadenceHonestNodeState st ->
    In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) ->
    tp_body packet = CMsgChorus (MMsgVote vote) ->
    exists st' slot_state,
      tn_state net' (tp_sender packet) = CadenceHonestNodeState st' /\
      vote = vote_message_for
        decrypt_share cadence_validator_sign_entry (tp_sender packet)
        (vote_message_slot vote) slot_state /\
      vote_message_voter vote = tp_sender packet /\
      mss_own_vote_sent
        (get_slot_state (vote_message_slot vote) (cls_chorus st)) = false /\
      mss_own_vote_sent
        (get_slot_state (vote_message_slot vote) (cls_chorus st')) = true.
  Proof.
    intros Hstep Hstate Hpacket Hbody.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs d sent new_packets
        next_id' Htime Hqueue Hstarted Hhandler Htag
      | net0 event_time node inp outputs d sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_empty Htag
      | net0 event_time node inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htimers Htag
      | net0 event_time node outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent
        timer_commands new_packets next_id' Htime Htimers Hstarted
        Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hqueue
      | net0 event_time Htime ];
      autorewrite with timed_network_state in *.
    {
      cbn [event_sent_packets] in Hpacket.
      destruct
        (net_timer_commands
          (local_time (tp_dst delivered) event_time)
          (tp_dst delivered) (tp_src delivered) (tp_body delivered)
          (tn_state net0 (tp_dst delivered)));
        cbn in Hpacket.
      all:
        pose proof
          (@tag_packets_from_sender CadenceConcreteTimedParamsT
            event_time (tn_next_id net0) (tp_dst delivered) sent
            new_packets next_id' packet Htag Hpacket) as Hsender;
        destruct
          (@tag_packets_from_in CadenceConcreteTimedParamsT
            event_time (tn_next_id net0) (tp_dst delivered) sent
            new_packets next_id' packet Htag Hpacket)
          as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]];
        rewrite Hsender in Hstate;
        rewrite Hstate in Hhandler;
        rewrite Hbody in Hpacket_body;
        subst body dst;
        destruct
          (cadence_concrete_honest_net_handler_sent_vote_facts
            (local_time (tp_dst delivered) event_time)
            (tp_dst delivered) (tp_src delivered) (tp_dst packet)
            (tp_body delivered) st (d:=d) (outputs:=outputs) (sent:=sent)
            vote Hhandler Hin)
          as [st' [slot_state
            [Hd [Heq [Hvoter [Hbefore Hafter]]]]]];
        exists st', slot_state;
        repeat split;
        try assumption;
        [ rewrite Hsender, update_node_state_eq, Hd; reflexivity
        | rewrite Hsender; exact Heq
        | rewrite Hsender; exact Hvoter ].
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      destruct
        (cadence_concrete_honest_input_handler_sent_is_fallback_commit
          node (tp_dst packet) inp st (d:=d) (outputs:=outputs) (sent:=sent)
          (MMsgVote vote) Hhandler Hin)
        as [st' [fallback_vote [_ Heq]]].
      discriminate Heq.
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      destruct
        (cadence_concrete_honest_input_handler_sent_is_fallback_commit
          node (tp_dst packet) inp st (d:=d) (outputs:=outputs) (sent:=sent)
          (MMsgVote vote) Hhandler Hin)
        as [st' [fallback_vote [_ Heq]]].
      discriminate Heq.
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      exfalso.
      eapply cadence_concrete_honest_startup_handler_sends_no_chorus;
        eauto.
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) (st_owner scheduled) sent
          new_packets next_id' packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) (st_owner scheduled) sent
          new_packets next_id' packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      destruct
        (cadence_concrete_honest_timer_handler_sent_vote_facts
          (local_time (st_owner scheduled) event_time)
          (st_owner scheduled) (tp_dst packet) (st_timer scheduled) st
          (d:=d) (outputs:=outputs) (sent:=sent) (commands:=timer_commands)
          vote Hhandler Hin)
        as [st' [slot_state
          [Hd [Heq [Hvoter [Hbefore Hafter]]]]]].
      exists st', slot_state.
      repeat split; try assumption.
      {
        rewrite Hsender, update_node_state_eq, Hd.
        reflexivity.
      }
      {
        rewrite Hsender.
        exact Heq.
      }
      {
        rewrite Hsender.
        exact Hvoter.
      }
    }
    all: cbn [event_sent_packets] in Hpacket; contradiction.
  Qed.

  Lemma cadence_initialized_honest_first_round_packet_source
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (ev : CadenceConcreteEventT) (packet : CadenceConcretePacketT)
      (vote : VoteMessageT) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    node_is_honest (tp_sender packet) = true ->
    In ev tr ->
    In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) ->
    tp_body packet = CMsgChorus (MMsgVote vote) ->
    exists pre post net_before net_after st_before st_after slot_state,
      tr = pre ++ ev :: post /\
      @timed_step_star CadenceConcreteTimedParamsT
        (@timed_init_network CadenceConcreteTimedParamsT) net_before pre /\
      @timed_step CadenceConcreteTimedParamsT net_before net_after ev /\
      @timed_step_star CadenceConcreteTimedParamsT net_after net post /\
      tn_state net_before (tp_sender packet) =
        CadenceHonestNodeState st_before /\
      tn_state net_after (tp_sender packet) =
        CadenceHonestNodeState st_after /\
      vote = vote_message_for
        decrypt_share cadence_validator_sign_entry (tp_sender packet)
        (vote_message_slot vote) slot_state /\
      vote_message_voter vote = tp_sender packet /\
      mss_own_vote_sent
        (get_slot_state (vote_message_slot vote) (cls_chorus st_before)) =
        false /\
      mss_own_vote_sent
        (get_slot_state (vote_message_slot vote) (cls_chorus st_after)) =
        true.
  Proof.
    intros Hexec Hhonest Hev Hpacket Hbody.
    destruct
      (cadence_initialized_honest_event_pre_state
        (tr:=tr) (net:=net) ev (tp_sender packet)
        Hexec Hev Hhonest)
      as [pre [post [net_before [net_after [st_before
        [Htr [Hprefix [Hstep [Hsuffix Hstate_before]]]]]]]]].
    destruct
      (cadence_timed_step_honest_first_round_packet_facts
        (net:=net_before) (net':=net_after) (ev:=ev)
        packet (vote:=vote) (st:=st_before)
        Hstep Hstate_before Hpacket Hbody)
      as [st_after [slot_state
        [Hstate_after [Heq [Hvoter [Hbefore Hafter]]]]]].
    exists pre, post, net_before, net_after, st_before, st_after, slot_state.
    repeat split; assumption.
  Qed.

  Lemma cadence_distinct_honest_first_round_events_exclusive
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (ev1 ev2 : CadenceConcreteEventT)
      (packet1 packet2 : CadenceConcretePacketT)
      (vote1 vote2 : VoteMessageT) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    node_is_honest (tp_sender packet1) = true ->
    tp_sender packet2 = tp_sender packet1 ->
    In ev1 tr ->
    In packet1 (@event_sent_packets CadenceConcreteTimedParamsT ev1) ->
    tp_body packet1 = CMsgChorus (MMsgVote vote1) ->
    In ev2 tr ->
    In packet2 (@event_sent_packets CadenceConcreteTimedParamsT ev2) ->
    tp_body packet2 = CMsgChorus (MMsgVote vote2) ->
    vote_message_slot vote2 = vote_message_slot vote1 ->
    ev1 <> ev2 ->
    False.
  Proof.
    intros Hexec Hhonest Hsender
      Hev1 Hpacket1 Hbody1 Hev2 Hpacket2 Hbody2 Hslot Hneq.
    destruct
      (cadence_initialized_honest_first_round_packet_source
        (tr:=tr) (net:=net) ev1 packet1 (vote:=vote1)
        Hexec Hhonest Hev1 Hpacket1 Hbody1)
      as (pre1 & post1 & net_before1 & net_after1 & st_before1 & st_after1
        & slot_state1 & Htr & Hprefix1 & Hstep1 & Hsuffix1
        & Hstate_before1 & Hstate_after1 & Hvote1 & Hvoter1
        & Hbefore1 & Hafter1).
    rewrite Htr in Hev2.
    apply in_app_iff in Hev2.
    destruct Hev2 as [Hev2_before | Hev2_at_or_after].
    {
      destruct
        (@timed_step_star_event_step CadenceConcreteTimedParamsT
          (@timed_init_network CadenceConcreteTimedParamsT)
          net_before1 pre1 ev2 Hprefix1 Hev2_before)
        as [pre2 [post2 [net_before2 [net_after2
          [Hpre1 [Hprefix2 [Hstep2 Hsuffix2]]]]]]].
      assert (Hhonest2 : node_is_honest (tp_sender packet2) = true).
      {
        rewrite Hsender.
        exact Hhonest.
      }
      destruct
        (@cadence_initial_honest_node_state_shape
          Validator Payload Root Chunk MerkleProof Share Sig
          CadenceByzantineDataT
          node_is_honest cadence_concrete_byzantine_init
          (tp_sender packet2) Hhonest2)
        as [st_initial Hstate_initial].
      destruct
        (cadence_timed_step_star_preserves_honest_state_shape_for_node
          (net:=@timed_init_network CadenceConcreteTimedParamsT)
          (net':=net_before2) (tr:=pre2) (st:=st_initial)
          (tp_sender packet2) Hprefix2 Hstate_initial)
        as [st_before2 Hstate_before2].
      destruct
        (cadence_timed_step_honest_first_round_packet_facts
          (net:=net_before2) (net':=net_after2) (ev:=ev2)
          packet2 (vote:=vote2) (st:=st_before2)
          Hstep2 Hstate_before2 Hpacket2 Hbody2)
        as [st_after2 [slot_state2
          [Hstate_after2 [Hvote2 [Hvoter2 [Hbefore2 Hafter2]]]]]].
      destruct
        (cadence_timed_step_star_honest_own_vote_sticky
          (net:=net_after2) (net':=net_before1) (tr:=post2)
          (tp_sender packet2) (vote_message_slot vote2) (st:=st_after2)
          Hsuffix2 Hstate_after2 Hafter2)
        as [st_before1' [Hstate_before1' Hsent_before1']].
      rewrite Hsender in Hstate_before1'.
      rewrite Hstate_before1 in Hstate_before1'.
      inversion Hstate_before1'; subst st_before1'.
      rewrite Hslot in Hsent_before1'.
      rewrite Hbefore1 in Hsent_before1'.
      discriminate Hsent_before1'.
    }
    {
      simpl in Hev2_at_or_after.
      destruct Hev2_at_or_after as [Heq | Hev2_after].
      {
        apply Hneq.
        exact Heq.
      }
      {
        destruct
          (@timed_step_star_event_step CadenceConcreteTimedParamsT
            net_after1 net post1 ev2 Hsuffix1 Hev2_after)
          as [pre2 [post2 [net_before2 [net_after2
            [Hpost1 [Hprefix2 [Hstep2 Hsuffix2]]]]]]].
        destruct
          (cadence_timed_step_star_honest_own_vote_sticky
            (net:=net_after1) (net':=net_before2) (tr:=pre2)
            (tp_sender packet1) (vote_message_slot vote1) (st:=st_after1)
            Hprefix2 Hstate_after1 Hafter1)
          as [st_before2 [Hstate_before2 Hsent_before2]].
        rewrite <- Hsender in Hstate_before2.
        destruct
          (cadence_timed_step_honest_first_round_packet_facts
            (net:=net_before2) (net':=net_after2) (ev:=ev2)
            packet2 (vote:=vote2) (st:=st_before2)
            Hstep2 Hstate_before2 Hpacket2 Hbody2)
          as [st_after2 [slot_state2
            [Hstate_after2 [Hvote2 [Hvoter2 [Hbefore2 Hafter2]]]]]].
        rewrite Hslot in Hbefore2.
        rewrite Hsent_before2 in Hbefore2.
        discriminate Hbefore2.
      }
    }
  Qed.

  Lemma cadence_slot_vote_phase_sent_votes_equal
      (me dst1 dst2 : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpSlotStateT)
      (sent : list (Validator * McpMessageT))
      (vote1 vote2 : VoteMessageT) :
    slot_vote_phase_step
      validators decrypt_share cadence_validator_sign_entry
      me now s st = (st', sent) ->
    In (dst1, MMsgVote vote1) sent ->
    In (dst2, MMsgVote vote2) sent ->
    vote1 = vote2.
  Proof.
    intros Hstep Hin1 Hin2.
    unfold slot_vote_phase_step in Hstep.
    case_bool_decide.
    {
      inversion Hstep; subst sent.
      unfold broadcast in Hin1, Hin2.
      apply List.in_map_iff in Hin1.
      apply List.in_map_iff in Hin2.
      destruct Hin1 as [receiver1 [Heq1 _Hin1]].
      destruct Hin2 as [receiver2 [Heq2 _Hin2]].
      inversion Heq1; inversion Heq2.
      reflexivity.
    }
    {
      inversion Hstep; subst sent.
      contradiction.
    }
  Qed.

  Lemma cadence_slot_phase_sent_votes_equal
      (gap : nat) (me dst1 dst2 : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote1 vote2 : VoteMessageT) :
    slot_phase_step
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s st = (outputs, st', sent) ->
    In (dst1, MMsgVote vote1) sent ->
    In (dst2, MMsgVote vote2) sent ->
    vote1 = vote2.
  Proof.
    intros Hstep Hin1 Hin2.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st).
    {
      destruct
        (slot_vote_phase_step
          validators decrypt_share cadence_validator_sign_entry
          me now s (get_slot_state s st))
        as [st_vote sent_vote] eqn:Hvote.
      destruct
        (slot_fallback_phase_step
          validators gap
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          fallback_decoded_root cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot me now s st_vote)
        as [st_fallback sent_fallback] eqn:Hfallback.
      destruct
        (slot_mvba_phase_step
          gap cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock now s st_fallback)
        as [st_mvba outputs_mvba] eqn:Hmvba.
      inversion Hstep; subst sent; clear Hstep.
      apply List.in_app_or in Hin1.
      apply List.in_app_or in Hin2.
      destruct Hin1 as [Hin1 | Hin1];
        destruct Hin2 as [Hin2 | Hin2].
      {
        eapply cadence_slot_vote_phase_sent_votes_equal; eauto.
      }
      {
        exfalso.
        eapply cadence_slot_fallback_phase_sends_no_first_round_vote; eauto.
      }
      {
        exfalso.
        eapply cadence_slot_fallback_phase_sends_no_first_round_vote; eauto.
      }
      {
        exfalso.
        eapply cadence_slot_fallback_phase_sends_no_first_round_vote; eauto.
      }
    }
    {
      inversion Hstep; subst sent.
      contradiction.
    }
  Qed.

  Lemma cadence_honest_timer_handler_sent_votes_equal
      (now : LocalTime) (me dst1 dst2 : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (commands : list (timer_command McpTimerT))
      (vote1 vote2 : VoteMessageT) :
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      now me tm st = (outputs, st', sent, commands) ->
    In (dst1, MMsgVote vote1) sent ->
    In (dst2, MMsgVote vote2) sent ->
    vote1 = vote2.
  Proof.
    intros Hhandler Hin1 Hin2.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [phase_slot | phase_slot | phase_slot | phase_slot].
    {
      unfold slot_start_timer_step in Hhandler.
      destruct
        (partition_due_proposals
          validators network_delta proposal_root proposal_chunk
          proposal_merkle_proof cadence_validator_sign_proposal_root
          me now st (mls_pending_proposals st))
        as [remaining proposal_messages] eqn:Hpartition.
      inversion Hhandler; subst sent.
      destruct
        (cadence_partition_due_proposals_messages_are_chunks
          me now st (mls_pending_proposals st)
          (remaining:=remaining) (sent:=proposal_messages)
          Hpartition dst1 (MMsgVote vote1) Hin1)
        as [chunk Heq].
      discriminate Heq.
    }
    all:
      destruct
        (slot_phase_step
          validators phase_gap
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_entry cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock
          me now phase_slot st)
        as [[phase_outputs phase_state] phase_sent] eqn:Hphase;
      inversion Hhandler; subst st' outputs sent commands; clear Hhandler;
      eapply cadence_slot_phase_sent_votes_equal; eauto.
  Qed.

  Lemma cadence_honest_net_handler_sent_votes_equal
      (gap : nat) (now : LocalTime) (me src dst1 dst2 : Validator)
      (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote1 vote2 : VoteMessageT) :
    honest_net_handler
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    In (dst1, MMsgVote vote1) sent ->
    In (dst2, MMsgVote vote2) sent ->
    vote1 = vote2.
  Proof.
    intros Hhandler Hin1 Hin2.
    unfold honest_net_handler in Hhandler.
    destruct msg as
      [chunk | incoming_vote | fast_slot mb | incoming_commit_vote |
       qc_slot entries cert | incoming_fallback_vote |
       incoming_fallback_commit_vote | commit_slot entries cert |
       commit_slot mb cert].
    {
      destruct (valid_chunk_message chunk).
      {
        case_bool_decide.
        {
          inversion Hhandler; subst sent.
          destruct
            (bool_decide (chunk_message_recipient chunk = me));
            simpl in Hin1.
          {
            pose proof
              (cadence_broadcast_first_round_vote_inv
                (MMsgChunk chunk) dst1 vote1 Hin1) as Heq.
            discriminate Heq.
          }
          {
            contradiction.
          }
        }
        {
          inversion Hhandler; subst sent; contradiction.
        }
      }
      {
        inversion Hhandler; subst sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        set (slot_state0 := get_slot_state (vote_message_slot incoming_vote) st).
        set (slot_state :=
          if vote_seen incoming_vote (mss_votes slot_state0)
          then slot_state0
          else record_vote incoming_vote slot_state0).
        fold slot_state0 in Hhandler.
        fold slot_state in Hhandler.
        destruct
          (cadence_try_fast_metablock
            (vote_message_slot incoming_vote) (mss_votes slot_state))
          as [fast_mb |] eqn:Hfast.
        {
          case_bool_decide.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                validators gap recover_proposals
                cadence_validator_sign_commit_entries
                cadence_valid_fast_metablock cadence_valid_mvba_input
                cadence_try_fallback_metablock
                me now (vote_message_slot incoming_vote) fast_mb slot_state)
              as [[slot_state' fast_outputs] fast_sent] eqn:Hprocess.
            inversion Hhandler; subst sent.
            exfalso.
            eapply
              cadence_process_fast_metablock_and_due_mvba_sends_no_first_round_vote;
              eauto.
          }
          {
            destruct
              (slot_phase_step
                validators gap
                fallback_reencoded_chunk fallback_reencoded_merkle_proof
                decrypt_share fallback_decoded_root
                cadence_validator_sign_entry
                cadence_validator_sign_fallback_entry
                cadence_validator_sign_fallback_slot
                cadence_valid_fast_metablock cadence_valid_mvba_input
                cadence_try_fallback_metablock
                me now (vote_message_slot incoming_vote)
                (put_slot_state
                  (vote_message_slot incoming_vote) slot_state st))
              as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
            inversion Hhandler; subst sent.
            eapply cadence_slot_phase_sent_votes_equal; eauto.
          }
        }
        {
          destruct
            (slot_phase_step
              validators gap
              fallback_reencoded_chunk fallback_reencoded_merkle_proof
              decrypt_share fallback_decoded_root
              cadence_validator_sign_entry
              cadence_validator_sign_fallback_entry
              cadence_validator_sign_fallback_slot
              cadence_valid_fast_metablock cadence_valid_mvba_input
              cadence_try_fallback_metablock
              me now (vote_message_slot incoming_vote)
              (put_slot_state
                (vote_message_slot incoming_vote) slot_state st))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          inversion Hhandler; subst sent.
          eapply cadence_slot_phase_sent_votes_equal; eauto.
        }
      }
      {
        inversion Hhandler; subst sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (process_fast_metablock_and_due_mvba
            validators gap recover_proposals
            cadence_validator_sign_commit_entries
            cadence_valid_fast_metablock cadence_valid_mvba_input
            cadence_try_fallback_metablock
            me now fast_slot mb (get_slot_state fast_slot st))
          as [[slot_state' fast_outputs] fast_sent] eqn:Hprocess.
        inversion Hhandler; subst sent.
        exfalso.
        eapply
          cadence_process_fast_metablock_and_due_mvba_sends_no_first_round_vote;
          eauto.
      }
      {
        inversion Hhandler; subst sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        set (slot_state := record_commit_vote incoming_commit_vote
          (get_slot_state (commit_vote_slot incoming_commit_vote) st)).
        fold slot_state in Hhandler.
        destruct
          (cadence_try_fast_commit_certificate
            (commit_vote_slot incoming_commit_vote)
            (commit_vote_entries incoming_commit_vote)
            (mss_commit_votes slot_state)) as [commit_cert |].
        all: try case_bool_decide.
        all: try
          (destruct (emit_commit_outputs recover_proposals
            (commit_vote_slot incoming_commit_vote)
            (mkMetaBlock (commit_vote_slot incoming_commit_vote)
              (List.map
                (fun entry =>
                  (entry_proposer entry,
                   EvidenceFastQC entry (@nil SignedEntryT)))
                (commit_vote_entries incoming_commit_vote)) None)
            (put_slot_state
              (commit_vote_slot incoming_commit_vote) slot_state st))).
        all: inversion Hhandler; subst sent; try contradiction.
        pose proof
          (cadence_broadcast_first_round_vote_inv
            (MMsgFastCommitQC
              (commit_vote_slot incoming_commit_vote)
              (commit_vote_entries incoming_commit_vote) commit_cert)
            dst1 vote1 Hin1) as Heq.
        discriminate Heq.
      }
      {
        inversion Hhandler; subst sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        destruct (emit_commit_outputs recover_proposals qc_slot
          (mkMetaBlock qc_slot
            (List.map
              (fun entry =>
                (entry_proposer entry,
                 EvidenceFastQC entry (@nil SignedEntryT))) entries) None) st).
        inversion Hhandler; subst sent.
        pose proof
          (cadence_broadcast_first_round_vote_inv
            (MMsgFastCommitQC qc_slot entries cert) dst1 vote1 Hin1) as Heq.
        discriminate Heq.
      }
      {
        inversion Hhandler; subst sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        set (slot_state := record_fallback_vote incoming_fallback_vote
          (get_slot_state (fallback_vote_slot incoming_fallback_vote) st)).
        fold slot_state in Hhandler.
        destruct
          (slot_phase_step
            validators gap
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share fallback_decoded_root
            cadence_validator_sign_entry cadence_validator_sign_fallback_entry
            cadence_validator_sign_fallback_slot
            cadence_valid_fast_metablock cadence_valid_mvba_input
            cadence_try_fallback_metablock
            me now (fallback_vote_slot incoming_fallback_vote)
            (put_slot_state
              (fallback_vote_slot incoming_fallback_vote) slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst sent.
        eapply cadence_slot_phase_sent_votes_equal; eauto.
      }
      {
        inversion Hhandler; subst sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        set (slot_state :=
          record_fallback_commit_vote incoming_fallback_commit_vote
            (get_slot_state
              (fallback_commit_vote_slot incoming_fallback_commit_vote) st)).
        fold slot_state in Hhandler.
        destruct
          (try_fallback_commit_certificate
            validators cadence_validator_sign_fallback_entry
            cadence_validator_sign_commit_entries
            (fallback_commit_vote_slot incoming_fallback_commit_vote)
            (fallback_commit_vote_entries incoming_fallback_commit_vote)
            (mss_fallback_commit_votes slot_state)) as [commit_cert |].
        all: try
          destruct
            (fallback_commit_certificate_valid
              validators cadence_validator_sign_fallback_entry
              cadence_validator_sign_commit_entries
              (fallback_commit_vote_slot incoming_fallback_commit_vote)
              (fallback_commit_vote_entries incoming_fallback_commit_vote)
              commit_cert).
        all: try
          (destruct (emit_commit_outputs recover_proposals
            (fallback_commit_vote_slot incoming_fallback_commit_vote)
            (mkMetaBlock
              (fallback_commit_vote_slot incoming_fallback_commit_vote)
              (List.map
                (fun entry =>
                  (entry_proposer entry,
                   EvidenceFallbackQC entry (@nil SignedEntryT)))
                (fallback_commit_vote_entries incoming_fallback_commit_vote))
              (Some []))
            (put_slot_state
              (fallback_commit_vote_slot incoming_fallback_commit_vote)
              slot_state st))).
        all: inversion Hhandler; subst sent; try contradiction.
        pose proof
          (cadence_broadcast_first_round_vote_inv
            (MMsgFallbackCommitQC
              (fallback_commit_vote_slot incoming_fallback_commit_vote)
              (fallback_commit_vote_entries incoming_fallback_commit_vote)
              commit_cert) dst1 vote1 Hin1) as Heq.
        discriminate Heq.
      }
      {
        inversion Hhandler; subst sent; contradiction.
      }
    }
    {
      case_bool_decide.
      {
        destruct (emit_commit_outputs recover_proposals commit_slot
          (mkMetaBlock commit_slot
            (List.map
              (fun entry =>
                (entry_proposer entry,
                 EvidenceFallbackQC entry (@nil SignedEntryT))) entries)
            (Some [])) st).
        inversion Hhandler; subst sent.
        pose proof
          (cadence_broadcast_first_round_vote_inv
            (MMsgFallbackCommitQC commit_slot entries cert)
            dst1 vote1 Hin1) as Heq.
        discriminate Heq.
      }
      {
        inversion Hhandler; subst sent; contradiction.
      }
    }
    {
      inversion Hhandler; subst sent; contradiction.
    }
  Qed.

  Lemma cadence_combined_honest_net_handler_sent_votes_equal
      (now : LocalTime) (me src dst1 dst2 : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (vote1 vote2 : VoteMessageT) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    In (dst1, CMsgChorus (MMsgVote vote1)) sent ->
    In (dst2, CMsgChorus (MMsgVote vote2)) sent ->
    vote1 = vote2.
  Proof.
    intros Hhandler Hin1 Hin2.
    destruct msg as [chorus_msg | acs_msg].
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (match chorus_msg with
         | MMsgFastCommitQC s _ _ | MMsgFallbackCommitQC s _ _ =>
             active_participating s (cls_chorus st)
         | _ => true
         end) eqn:Hactive.
      2: {
        inversion Hhandler; subst.
        contradiction.
      }
      destruct
        (honest_net_handler
          validators network_delta
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fallback_decoded_root
          cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_validator_sign_commit_entries
          valid_chunk_message valid_vote_message cadence_valid_fast_metablock
          cadence_valid_commit_vote cadence_valid_fast_commit_certificate
          valid_fallback_vote cadence_valid_mvba_input
          cadence_try_fast_metablock cadence_try_fast_commit_certificate
          cadence_try_fallback_metablock
          now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst sent.
      apply List.in_app_or in Hin1.
      apply List.in_app_or in Hin2.
      destruct Hin1 as [Hin1 | Hin1];
        destruct Hin2 as [Hin2 | Hin2].
      {
        apply cadence_wrap_mcp_sent_chorus_inv in Hin1.
        apply cadence_wrap_mcp_sent_chorus_inv in Hin2.
        eapply cadence_honest_net_handler_sent_votes_equal; eauto.
      }
      {
        exfalso.
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
      {
        exfalso.
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
      {
        exfalso.
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
    }
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
          (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] commands] eqn:Hfinish.
      inversion Hhandler; subst sent.
      exfalso.
      eapply cadence_wrap_acs_sent_no_chorus.
      exact Hin1.
    }
  Qed.

  Lemma cadence_combined_honest_timer_handler_sent_votes_equal
      (now : LocalTime) (me dst1 dst2 : Validator) (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT))
      (vote1 vote2 : VoteMessageT) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, commands) ->
    In (dst1, CMsgChorus (MMsgVote vote1)) sent ->
    In (dst2, CMsgChorus (MMsgVote vote2)) sent ->
    vote1 = vote2.
  Proof.
    intros Hhandler Hin1 Hin2.
    destruct tm as [chorus_timer | open_slot | window].
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (honest_timer_handler
          validators network_delta phase_gap
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_proposal_root cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock
          now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst sent.
      apply List.in_app_or in Hin1.
      apply List.in_app_or in Hin2.
      destruct Hin1 as [Hin1 | Hin1];
        destruct Hin2 as [Hin2 | Hin2].
      {
        apply cadence_wrap_mcp_sent_chorus_inv in Hin1.
        apply cadence_wrap_mcp_sent_chorus_inv in Hin2.
        eapply cadence_honest_timer_handler_sent_votes_equal; eauto.
      }
      {
        exfalso.
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
      {
        exfalso.
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
      {
        exfalso.
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (cadence_open_scheduled_prefix
          network_delta phase_gap clock_epsilon conductor_config
          me (slot_number open_slot)
          (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hopen.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst sent.
      apply List.in_app_or in Hin1.
      destruct Hin1 as [Hin1 | Hin1].
      {
        assert (Hmcp_sent : mcp_sent = []).
        {
          eapply cadence_open_scheduled_prefix_sends_nothing.
          exact Hopen.
        }
        subst mcp_sent.
        cbn [wrap_mcp_sent] in Hin1.
        contradiction.
      }
      {
        exfalso.
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct (cadence_acs_handle_decide_timer validators window (cls_acs st))
        as [acs_outputs acs'] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
          (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] routed_commands] eqn:Hfinish.
      inversion Hhandler; subst sent.
      contradiction.
    }
  Qed.

  Lemma cadence_concrete_honest_net_handler_sent_votes_equal
      (now : LocalTime) (me src dst1 dst2 : Validator)
      (msg : CadenceMessageT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (vote1 vote2 : VoteMessageT) :
    @net_handlers CadenceConcreteTimedParamsT
      now me src msg (CadenceHonestNodeState st) = (outputs, d, sent) ->
    In (dst1, CMsgChorus (MMsgVote vote1)) sent ->
    In (dst2, CMsgChorus (MMsgVote vote2)) sent ->
    vote1 = vote2.
  Proof.
    intros Hhandler Hin1 Hin2.
    cbn in Hhandler.
    unfold cadence_net_handler in Hhandler.
    destruct
      (cadence_honest_net_handler
        validators network_delta
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        cadence_validator_sign_entry cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_validator_sign_commit_entries
        valid_chunk_message valid_vote_message cadence_valid_fast_metablock
        cadence_valid_commit_vote cadence_valid_fast_commit_certificate
        valid_fallback_vote cadence_valid_mvba_input
        cadence_try_fast_metablock cadence_try_fast_commit_certificate
        cadence_try_fallback_metablock conductor_config acs_decision_delay
        now me src msg st)
      as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst sent.
    eapply cadence_combined_honest_net_handler_sent_votes_equal; eauto.
  Qed.

  Lemma cadence_concrete_honest_timer_handler_sent_votes_equal
      (now : LocalTime) (me dst1 dst2 : Validator) (tm : CadenceTimerT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT))
      (vote1 vote2 : VoteMessageT) :
    @handle_timer CadenceConcreteTimedParamsT
      now me tm (CadenceHonestNodeState st) = (outputs, d, sent, commands) ->
    In (dst1, CMsgChorus (MMsgVote vote1)) sent ->
    In (dst2, CMsgChorus (MMsgVote vote2)) sent ->
    vote1 = vote2.
  Proof.
    intros Hhandler Hin1 Hin2.
    cbn in Hhandler.
    unfold cadence_timer_handler in Hhandler.
    destruct
      (cadence_honest_timer_handler
        validators network_delta phase_gap clock_epsilon
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root
        cadence_validator_sign_proposal_root cadence_validator_sign_entry
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock conductor_config acs_decision_delay
        now me tm st)
      as [[[honest_outputs honest_state'] honest_sent] honest_commands]
      eqn:Hhonest.
    inversion Hhandler; subst sent.
    eapply cadence_combined_honest_timer_handler_sent_votes_equal; eauto.
  Qed.

  Lemma cadence_timed_step_honest_first_round_packets_same_vote
      (net net' : CadenceConcreteNetworkT) (ev : CadenceConcreteEventT)
      (packet1 packet2 : CadenceConcretePacketT)
      (vote1 vote2 : VoteMessageT) (st : CadenceLocalStateT) :
    @timed_step CadenceConcreteTimedParamsT net net' ev ->
    tn_state net (tp_sender packet1) = CadenceHonestNodeState st ->
    In packet1 (@event_sent_packets CadenceConcreteTimedParamsT ev) ->
    tp_body packet1 = CMsgChorus (MMsgVote vote1) ->
    In packet2 (@event_sent_packets CadenceConcreteTimedParamsT ev) ->
    tp_body packet2 = CMsgChorus (MMsgVote vote2) ->
    vote1 = vote2.
  Proof.
    intros Hstep Hstate Hpacket1 Hbody1 Hpacket2 Hbody2.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs d sent new_packets
        next_id' Htime Hqueue Hstarted Hhandler Htag
      | net0 event_time node inp outputs d sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_empty Htag
      | net0 event_time node inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htimers Htag
      | net0 event_time node outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent
        timer_commands new_packets next_id' Htime Htimers Hstarted
        Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hqueue
      | net0 event_time Htime ];
      autorewrite with timed_network_state in *.
    {
      cbn [event_sent_packets] in Hpacket1, Hpacket2.
      destruct
        (net_timer_commands
          (local_time (tp_dst delivered) event_time)
          (tp_dst delivered) (tp_src delivered) (tp_body delivered)
          (tn_state net0 (tp_dst delivered)));
        cbn in Hpacket1, Hpacket2.
      all:
        pose proof
          (@tag_packets_from_sender CadenceConcreteTimedParamsT
            event_time (tn_next_id net0) (tp_dst delivered) sent
            new_packets next_id' packet1 Htag Hpacket1) as Hsender1;
        destruct
          (@tag_packets_from_in CadenceConcreteTimedParamsT
            event_time (tn_next_id net0) (tp_dst delivered) sent
            new_packets next_id' packet1 Htag Hpacket1)
          as [dst1 [body1 [Hin1 [_ [Hdst1 [Hpacket_body1 _]]]]]];
        destruct
          (@tag_packets_from_in CadenceConcreteTimedParamsT
            event_time (tn_next_id net0) (tp_dst delivered) sent
            new_packets next_id' packet2 Htag Hpacket2)
          as [dst2 [body2 [Hin2 [_ [Hdst2 [Hpacket_body2 _]]]]]];
        rewrite Hsender1 in Hstate;
        rewrite Hstate in Hhandler;
        rewrite Hbody1 in Hpacket_body1;
        rewrite Hbody2 in Hpacket_body2;
        subst body1 body2 dst1 dst2;
        eapply cadence_concrete_honest_net_handler_sent_votes_equal;
        eauto.
    }
    {
      cbn [event_sent_packets] in Hpacket1.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet1 Htag Hpacket1) as Hsender1.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet1 Htag Hpacket1)
        as [dst1 [body1 [Hin1 [_ [Hdst1 [Hpacket_body1 _]]]]]].
      rewrite Hsender1 in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody1 in Hpacket_body1.
      subst body1 dst1.
      destruct
        (cadence_concrete_honest_input_handler_sent_is_fallback_commit
          node (tp_dst packet1) inp st (d:=d) (outputs:=outputs) (sent:=sent)
          (MMsgVote vote1) Hhandler Hin1)
        as [st' [fallback_vote [_ Heq]]].
      discriminate Heq.
    }
    {
      cbn [event_sent_packets] in Hpacket1.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet1 Htag Hpacket1) as Hsender1.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet1 Htag Hpacket1)
        as [dst1 [body1 [Hin1 [_ [Hdst1 [Hpacket_body1 _]]]]]].
      rewrite Hsender1 in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody1 in Hpacket_body1.
      subst body1 dst1.
      destruct
        (cadence_concrete_honest_input_handler_sent_is_fallback_commit
          node (tp_dst packet1) inp st (d:=d) (outputs:=outputs) (sent:=sent)
          (MMsgVote vote1) Hhandler Hin1)
        as [st' [fallback_vote [_ Heq]]].
      discriminate Heq.
    }
    {
      cbn [event_sent_packets] in Hpacket1.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet1 Htag Hpacket1) as Hsender1.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet1 Htag Hpacket1)
        as [dst1 [body1 [Hin1 [_ [Hdst1 [Hpacket_body1 _]]]]]].
      rewrite Hsender1 in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody1 in Hpacket_body1.
      subst body1 dst1.
      exfalso.
      eapply cadence_concrete_honest_startup_handler_sends_no_chorus;
        eauto.
    }
    {
      cbn [event_sent_packets] in Hpacket1, Hpacket2.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) (st_owner scheduled) sent
          new_packets next_id' packet1 Htag Hpacket1) as Hsender1.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) (st_owner scheduled) sent
          new_packets next_id' packet1 Htag Hpacket1)
        as [dst1 [body1 [Hin1 [_ [Hdst1 [Hpacket_body1 _]]]]]].
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) (st_owner scheduled) sent
          new_packets next_id' packet2 Htag Hpacket2)
        as [dst2 [body2 [Hin2 [_ [Hdst2 [Hpacket_body2 _]]]]]].
      rewrite Hsender1 in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody1 in Hpacket_body1.
      rewrite Hbody2 in Hpacket_body2.
      subst body1 body2 dst1 dst2.
      eapply cadence_concrete_honest_timer_handler_sent_votes_equal;
        eauto.
    }
    all: cbn [event_sent_packets] in Hpacket1; contradiction.
  Qed.

  Lemma cadence_vote_message_for_entry_slot
      (me : Validator) (s : SlotT) (st : McpSlotStateT)
      (signed : SignedEntryT) :
    In signed
      (vote_message_entries
        (vote_message_for
          decrypt_share cadence_validator_sign_entry me s st)) ->
    entry_slot (signed_entry_entry signed) = s.
  Proof.
    cbn [vote_message_for signed_entries_for_vote].
    intros Hin.
    apply List.in_map_iff in Hin.
    destruct Hin as [proposer [<- _Hin]].
    reflexivity.
  Qed.

  Theorem cadence_initialized_honest_first_round_entries_agree
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (t1 t2 : GlobalTime) (signer : Validator)
      (entry1 entry2 : EntryT) (signature1 signature2 : Sig) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    node_is_honest signer = true ->
    cadence_honest_signature_sent_by_time
      tr t1 signer (SignFirstRoundEntryPayload entry1) signature1 ->
    cadence_honest_signature_sent_by_time
      tr t2 signer (SignFirstRoundEntryPayload entry2) signature2 ->
    entry_slot entry1 = entry_slot entry2 ->
    entry_proposer entry1 = entry_proposer entry2 ->
    entry1 = entry2.
  Proof.
    intros Hexec Hhonest Horigin1 Horigin2 Hentry_slot Hentry_proposer.
    destruct
      (cadence_honest_first_round_signature_origin
        Horigin1)
      as (ev1 & packet1 & vote1 & signed1
        & Hev1 & Htime1 & Hpacket1 & Hsender1 & Hbody1 & Hvoter1
        & Hsigned1 & Hsigned_voter1 & Hsigned_entry1 & Hsignature1).
    destruct
      (cadence_honest_first_round_signature_origin
        Horigin2)
      as (ev2 & packet2 & vote2 & signed2
        & Hev2 & Htime2 & Hpacket2 & Hsender2 & Hbody2 & Hvoter2
        & Hsigned2 & Hsigned_voter2 & Hsigned_entry2 & Hsignature2).
    assert (Hhonest1 : node_is_honest (tp_sender packet1) = true).
    {
      rewrite Hsender1.
      exact Hhonest.
    }
    assert (Hhonest2 : node_is_honest (tp_sender packet2) = true).
    {
      rewrite Hsender2.
      exact Hhonest.
    }
    destruct
      (cadence_initialized_honest_first_round_packet_source
        (tr:=tr) (net:=net) ev1 packet1 (vote:=vote1)
        Hexec Hhonest1 Hev1 Hpacket1 Hbody1)
      as (pre1 & post1 & net_before1 & net_after1 & st_before1 & st_after1
        & slot_state1 & Htr1 & Hprefix1 & Hstep1 & Hsuffix1
        & Hstate_before1 & Hstate_after1 & Hvote_source1 & Hvote_voter1
        & Hbefore1 & Hafter1).
    destruct (decide (entry1 = entry2)) as [Hentries | Hentries].
    {
      exact Hentries.
    }
    assert (Hevents : ev1 <> ev2).
    {
      intros Hevents.
      subst ev2.
      assert (Hvotes : vote1 = vote2).
      {
        eapply cadence_timed_step_honest_first_round_packets_same_vote.
        {
          exact Hstep1.
        }
        {
          exact Hstate_before1.
        }
        {
          exact Hpacket1.
        }
        {
          exact Hbody1.
        }
        {
          exact Hpacket2.
        }
        {
          exact Hbody2.
        }
      }
      subst vote2.
      apply Hentries.
      rewrite Hvote_source1 in Hsigned1, Hsigned2.
      rewrite <- Hsigned_entry1, <- Hsigned_entry2.
      eapply cadence_vote_message_for_same_proposer; eauto.
      rewrite Hsigned_entry1, Hsigned_entry2.
      exact Hentry_proposer.
    }
    {
      destruct
        (cadence_initialized_honest_first_round_packet_source
          (tr:=tr) (net:=net) ev2 packet2 (vote:=vote2)
          Hexec Hhonest2 Hev2 Hpacket2 Hbody2)
        as (pre2 & post2 & net_before2 & net_after2 & st_before2 & st_after2
          & slot_state2 & Htr2 & Hprefix2 & Hstep2 & Hsuffix2
          & Hstate_before2 & Hstate_after2 & Hvote_source2 & Hvote_voter2
          & Hbefore2 & Hafter2).
      assert (Hvote_slot1 :
        entry_slot entry1 = vote_message_slot vote1).
      {
        rewrite <- Hsigned_entry1.
        rewrite Hvote_source1 in Hsigned1.
        eapply cadence_vote_message_for_entry_slot.
        exact Hsigned1.
      }
      assert (Hvote_slot2 :
        entry_slot entry2 = vote_message_slot vote2).
      {
        rewrite <- Hsigned_entry2.
        rewrite Hvote_source2 in Hsigned2.
        eapply cadence_vote_message_for_entry_slot.
        exact Hsigned2.
      }
      assert (Hpacket_sender : tp_sender packet2 = tp_sender packet1).
      {
        rewrite Hsender1, Hsender2.
        reflexivity.
      }
      assert (Hvote_slot :
        vote_message_slot vote2 = vote_message_slot vote1).
      {
        rewrite <- Hvote_slot2, <- Hvote_slot1.
        symmetry.
        exact Hentry_slot.
      }
      exfalso.
      eapply cadence_distinct_honest_first_round_events_exclusive.
      {
        exact Hexec.
      }
      {
        exact Hhonest1.
      }
      {
        exact Hpacket_sender.
      }
      {
        exact Hev1.
      }
      {
        exact Hpacket1.
      }
      {
        exact Hbody1.
      }
      {
        exact Hev2.
      }
      {
        exact Hpacket2.
      }
      {
        exact Hbody2.
      }
      {
        exact Hvote_slot.
      }
      {
        exact Hevents.
      }
    }
  Qed.

  Lemma cadence_forall2_self_forall
      {A : Type} (R : A -> A -> Prop) (xs : list A) :
    Forall2 R xs xs ->
    forall x, In x xs -> R x x.
  Proof.
    induction xs as [|head rest IH]; intros Hrelated x Hin.
    {
      contradiction.
    }
    {
      inversion Hrelated; subst.
      destruct Hin as [<- | Hin].
      {
        assumption.
      }
      {
        eapply IH; eauto.
      }
    }
  Qed.

  Lemma cadence_fast_qc_valid_facts
      (entry : EntryT) (votes : list SignedEntryT) :
    fast_qc_valid
      validators cadence_validator_sign_entry entry votes = true ->
    mcp_quorum_size validators <= length votes /\
    List.NoDup (List.map signed_entry_voter votes) /\
    Forall
      (fun signed =>
        In (signed_entry_voter signed) validators /\
        signed_entry_entry signed = entry /\
        signed_entry_signature signed =
          cadence_validator_sign_entry
            (signed_entry_voter signed) entry)
      votes.
  Proof.
    unfold fast_qc_valid.
    intros Hvalid.
    apply andb_true_iff in Hvalid as [Hvalid Hall].
    apply andb_true_iff in Hvalid as [Hquorum Hunique].
    split.
    {
      exact (bool_decide_eq_true_1 _ Hquorum).
    }
    split.
    {
      apply signed_entry_voters_unique_nodup.
      exact Hunique.
    }
    apply Forall_forall.
    intros signed Hin.
    apply List.forallb_forall with (x:=signed) in Hall; [|exact Hin].
    unfold signed_entry_matches in Hall.
    apply andb_true_iff in Hall as [Hall Hsignature].
    apply andb_true_iff in Hall as [Hmember Hentry].
    repeat split.
    {
      apply validator_member_true_iff.
      exact Hmember.
    }
    {
      exact (bool_decide_eq_true_1 _ Hentry).
    }
    {
      exact (bool_decide_eq_true_1 _ Hsignature).
    }
  Qed.

  Lemma cadence_signed_entry_relation_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (signed : SignedEntryT) :
    @SignedEntry_R Validator Root Sig Sig
      (cadence_safe_signature_relation
        (cadence_concrete_signature_safe tr t))
      signed signed ->
    cadence_concrete_signature_safe
      tr t (signed_entry_signature signed).
  Proof.
    intros Hrelated.
    destruct Hrelated as [_ _ Hsignature].
    exact (proj2 Hsignature).
  Qed.

  Lemma cadence_safe_valid_fast_qcs_agree
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (t : GlobalTime) (s : SlotT) (proposer : Validator)
      (entry1 entry2 : EntryT)
      (votes1 votes2 : list SignedEntryT) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    (forall v,
      registered_signer (validator_private_key v) = v) ->
    (forall key payload key' payload',
      sign key payload = sign key' payload' ->
      registered_signer key = registered_signer key' /\
      payload = payload') ->
    (forall byz,
      List.NoDup byz ->
      (forall v, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    entry_slot entry1 = s ->
    entry_proposer entry1 = proposer ->
    entry_slot entry2 = s ->
    entry_proposer entry2 = proposer ->
    fast_qc_valid
      validators cadence_validator_sign_entry entry1 votes1 = true ->
    fast_qc_valid
      validators cadence_validator_sign_entry entry2 votes2 = true ->
    Forall2
      (@SignedEntry_R Validator Root Sig Sig
        (cadence_safe_signature_relation
          (cadence_concrete_signature_safe tr t)))
      votes1 votes1 ->
    Forall2
      (@SignedEntry_R Validator Root Sig Sig
        (cadence_safe_signature_relation
          (cadence_concrete_signature_safe tr t)))
      votes2 votes2 ->
    entry1 = entry2.
  Proof.
    intros Hexec Hregistered Hbinding Hbyzantine_bound
      Hslot1 Hproposer1 Hslot2 Hproposer2
      Hvalid1 Hvalid2 Hsafe1 Hsafe2.
    pose proof (cadence_fast_qc_valid_facts entry1 votes1 Hvalid1)
      as [Hquorum1 [Hnodup1 Hfacts1]].
    pose proof (cadence_fast_qc_valid_facts entry2 votes2 Hvalid2)
      as [Hquorum2 [Hnodup2 Hfacts2]].
    assert (Hmapped_quorum1 :
      mcp_quorum_size validators <=
      length (List.map signed_entry_voter votes1)).
    {
      rewrite List.length_map.
      exact Hquorum1.
    }
    assert (Hmapped_quorum2 :
      mcp_quorum_size validators <=
      length (List.map signed_entry_voter votes2)).
    {
      rewrite List.length_map.
      exact Hquorum2.
    }
    destruct
      (cadence_quorum_intersection_contains_honest
        (validators:=validators) node_is_honest
        Hnodup1 Hnodup2
        (fun v _ => validators_all v)
        (fun v _ => validators_all v)
        Hmapped_quorum1 Hmapped_quorum2
        Hbyzantine_bound)
      as [voter [Hin1 [Hin2 Hhonest]]].
    apply List.in_map_iff in Hin1.
    apply List.in_map_iff in Hin2.
    destruct Hin1 as [signed1 [Hvoter1 Hin1]].
    destruct Hin2 as [signed2 [Hvoter2 Hin2]].
    apply Forall_forall with (x:=signed1) in Hfacts1; [|exact Hin1].
    apply Forall_forall with (x:=signed2) in Hfacts2; [|exact Hin2].
    destruct Hfacts1 as [_ [Hentry1 Hsignature1]].
    destruct Hfacts2 as [_ [Hentry2 Hsignature2]].
    pose proof
      (cadence_forall2_self_forall Hsafe1 signed1 Hin1)
      as Hsigned_safe1.
    pose proof
      (cadence_forall2_self_forall Hsafe2 signed2 Hin2)
      as Hsigned_safe2.
    pose proof
      (cadence_signed_entry_relation_safe Hsigned_safe1)
      as Hsignature_safe1.
    pose proof
      (cadence_signed_entry_relation_safe Hsigned_safe2)
      as Hsignature_safe2.
    assert (Horigin1 :
      cadence_honest_signature_sent_by_time
        tr t voter (SignFirstRoundEntryPayload entry1)
        (signed_entry_signature signed1)).
    {
      eapply cadence_safe_signature_as_honest_has_direct_origin.
      {
        exact Hregistered.
      }
      {
        exact Hbinding.
      }
      {
        exact Hhonest.
      }
      {
        exact Hsignature_safe1.
      }
      {
        unfold cadence_validator_sign_entry, sign_entry_with in Hsignature1.
        rewrite Hvoter1 in Hsignature1.
        exact Hsignature1.
      }
    }
    assert (Horigin2 :
      cadence_honest_signature_sent_by_time
        tr t voter (SignFirstRoundEntryPayload entry2)
        (signed_entry_signature signed2)).
    {
      eapply cadence_safe_signature_as_honest_has_direct_origin.
      {
        exact Hregistered.
      }
      {
        exact Hbinding.
      }
      {
        exact Hhonest.
      }
      {
        exact Hsignature_safe2.
      }
      {
        unfold cadence_validator_sign_entry, sign_entry_with in Hsignature2.
        rewrite Hvoter2 in Hsignature2.
        exact Hsignature2.
      }
    }
    eapply cadence_initialized_honest_first_round_entries_agree.
    {
      exact Hexec.
    }
    {
      exact Hhonest.
    }
    {
      exact Horigin1.
    }
    {
      exact Horigin2.
    }
    {
      rewrite Hslot1, Hslot2.
      reflexivity.
    }
    {
      rewrite Hproposer1, Hproposer2.
      reflexivity.
    }
  Qed.

  Lemma cadence_fast_evidence_valid_facts
      (s : SlotT) (proposer : Validator) (ev : EvidenceT) :
    fast_evidence_valid
      validators cadence_validator_sign_entry s proposer ev = true ->
    exists entry votes,
      ev = EvidenceFastQC entry votes /\
      entry_slot entry = s /\
      entry_proposer entry = proposer /\
      fast_qc_valid
        validators cadence_validator_sign_entry entry votes = true.
  Proof.
    destruct ev as
      [entry votes
      |entry voter signature proposer_signature
      |entry votes
      |slot proposer' root1 signature1 root2 signature2];
      simpl; try discriminate.
    intros Hvalid.
    apply andb_true_iff in Hvalid as [Hshape Hqc].
    apply bool_decide_eq_true_1 in Hshape.
    destruct Hshape as [Hslot Hproposer].
    exists entry, votes.
    repeat split; assumption.
  Qed.

  Lemma cadence_safe_fast_evidence_relation_votes
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (entry : EntryT) (votes : list SignedEntryT) :
    @Evidence_R Validator Root Sig Sig
      (cadence_safe_signature_relation
        (cadence_concrete_signature_safe tr t))
      (EvidenceFastQC entry votes) (EvidenceFastQC entry votes) ->
    Forall2
      (@SignedEntry_R Validator Root Sig Sig
        (cadence_safe_signature_relation
          (cadence_concrete_signature_safe tr t)))
      votes votes.
  Proof.
    intros Hsafe.
    inversion Hsafe; subst.
    assumption.
  Qed.

  Lemma cadence_safe_valid_fast_evidence_agree
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (t : GlobalTime) (s : SlotT) (proposer : Validator)
      (ev1 ev2 : EvidenceT) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    (forall v,
      registered_signer (validator_private_key v) = v) ->
    (forall key payload key' payload',
      sign key payload = sign key' payload' ->
      registered_signer key = registered_signer key' /\
      payload = payload') ->
    (forall byz,
      List.NoDup byz ->
      (forall v, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    fast_evidence_valid
      validators cadence_validator_sign_entry s proposer ev1 = true ->
    fast_evidence_valid
      validators cadence_validator_sign_entry s proposer ev2 = true ->
    @Evidence_R Validator Root Sig Sig
      (cadence_safe_signature_relation
        (cadence_concrete_signature_safe tr t)) ev1 ev1 ->
    @Evidence_R Validator Root Sig Sig
      (cadence_safe_signature_relation
        (cadence_concrete_signature_safe tr t)) ev2 ev2 ->
    evidence_entry ev1 = evidence_entry ev2.
  Proof.
    intros Hexec Hregistered Hbinding Hbyzantine_bound
      Hvalid1 Hvalid2 Hsafe1 Hsafe2.
    destruct (cadence_fast_evidence_valid_facts s proposer ev1 Hvalid1)
      as (entry1 & votes1 & -> & Hslot1 & Hproposer1 & Hqc1).
    destruct (cadence_fast_evidence_valid_facts s proposer ev2 Hvalid2)
      as (entry2 & votes2 & -> & Hslot2 & Hproposer2 & Hqc2).
    simpl.
    eapply cadence_safe_valid_fast_qcs_agree.
    {
      exact Hexec.
    }
    {
      exact Hregistered.
    }
    {
      exact Hbinding.
    }
    {
      exact Hbyzantine_bound.
    }
    {
      exact Hslot1.
    }
    {
      exact Hproposer1.
    }
    {
      exact Hslot2.
    }
    {
      exact Hproposer2.
    }
    {
      exact Hqc1.
    }
    {
      exact Hqc2.
    }
    {
      eapply cadence_safe_fast_evidence_relation_votes.
      exact Hsafe1.
    }
    {
      eapply cadence_safe_fast_evidence_relation_votes.
      exact Hsafe2.
    }
  Qed.

  Lemma cadence_all_fast_evidence_valid_facts
      (s : SlotT) (evidence : list (Validator * EvidenceT)) :
    all_fast_evidence_valid
      validators cadence_validator_sign_entry s evidence = true ->
    List.map fst evidence = slot_proposers s /\
    Forall
      (fun item =>
        fast_evidence_valid
          validators cadence_validator_sign_entry
          s (fst item) (snd item) = true)
      evidence.
  Proof.
    unfold all_fast_evidence_valid, evidence_covers_slot_proposers.
    intros Hvalid.
    apply andb_true_iff in Hvalid as [Hcover Hall].
    split.
    {
      exact (bool_decide_eq_true_1 _ Hcover).
    }
    {
      apply Forall_forall.
      intros item Hin.
      apply List.forallb_forall with (x:=item) in Hall; assumption.
    }
  Qed.

  Lemma cadence_safe_valid_fast_evidence_lists_agree
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (t : GlobalTime) (s : SlotT)
      (evidence1 evidence2 : list (Validator * EvidenceT)) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    (forall v,
      registered_signer (validator_private_key v) = v) ->
    (forall key payload key' payload',
      sign key payload = sign key' payload' ->
      registered_signer key = registered_signer key' /\
      payload = payload') ->
    (forall byz,
      List.NoDup byz ->
      (forall v, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    all_fast_evidence_valid
      validators cadence_validator_sign_entry s evidence1 = true ->
    all_fast_evidence_valid
      validators cadence_validator_sign_entry s evidence2 = true ->
    Forall2
      (@EvidenceItem_R Validator Root Sig Sig
        (cadence_safe_signature_relation
          (cadence_concrete_signature_safe tr t)))
      evidence1 evidence1 ->
    Forall2
      (@EvidenceItem_R Validator Root Sig Sig
        (cadence_safe_signature_relation
          (cadence_concrete_signature_safe tr t)))
      evidence2 evidence2 ->
    List.map (fun item => evidence_entry (snd item)) evidence1 =
    List.map (fun item => evidence_entry (snd item)) evidence2.
  Proof.
    intros Hexec Hregistered Hbinding Hbyzantine_bound
      Hvalid1 Hvalid2 Hsafe1 Hsafe2.
    destruct (cadence_all_fast_evidence_valid_facts s evidence1 Hvalid1)
      as [Hcover1 Hall1].
    destruct (cadence_all_fast_evidence_valid_facts s evidence2 Hvalid2)
      as [Hcover2 Hall2].
    assert (Hsame_proposers :
      List.map fst evidence1 = List.map fst evidence2).
    {
      rewrite Hcover1, Hcover2.
      reflexivity.
    }
    clear Hvalid1 Hvalid2.
    clear Hcover1 Hcover2.
    revert evidence2 Hsame_proposers Hall1 Hsafe1 Hall2 Hsafe2.
    induction evidence1 as [|item1 rest1 IH];
      intros evidence2 Hsame_proposers Hall1 Hsafe1 Hall2 Hsafe2.
    {
      destruct evidence2 as [|item2 rest2].
      {
        reflexivity.
      }
      {
        discriminate Hsame_proposers.
      }
    }
    {
      destruct evidence2 as [|item2 rest2].
      {
        discriminate Hsame_proposers.
      }
      {
        destruct item1 as [proposer1 ev1].
        destruct item2 as [proposer2 ev2].
        simpl in Hsame_proposers.
        injection Hsame_proposers as Hproposer Hsame_rest.
        subst proposer2.
        inversion Hall1 as [|item1' rest1' Hvalid_head1 Hall_rest1];
          subst item1' rest1'.
        inversion Hall2 as [|item2' rest2' Hvalid_head2 Hall_rest2];
          subst item2' rest2'.
        inversion Hsafe1 as
          [|item1_left item1_right rest1_left rest1_right
             Hsafe_head1 Hsafe_rest1]; subst.
        inversion Hsafe2 as
          [|item2_left item2_right rest2_left rest2_right
             Hsafe_head2 Hsafe_rest2]; subst.
        simpl.
        f_equal.
        {
          eapply cadence_safe_valid_fast_evidence_agree.
          {
            exact Hexec.
          }
          {
            exact Hregistered.
          }
          {
            exact Hbinding.
          }
          {
            exact Hbyzantine_bound.
          }
          {
            exact Hvalid_head1.
          }
          {
            exact Hvalid_head2.
          }
          {
            exact (proj2 Hsafe_head1).
          }
          {
            exact (proj2 Hsafe_head2).
          }
        }
        {
          eapply IH; eauto.
        }
      }
    }
  Qed.

  Theorem cadence_safe_valid_fast_metablocks_agree
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (t : GlobalTime) (mb1 mb2 : MetaBlockT) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    (forall v,
      registered_signer (validator_private_key v) = v) ->
    (forall key payload key' payload',
      sign key payload = sign key' payload' ->
      registered_signer key = registered_signer key' /\
      payload = payload') ->
    (forall byz,
      List.NoDup byz ->
      (forall v, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    cadence_valid_fast_metablock mb1 = true ->
    cadence_valid_fast_metablock mb2 = true ->
    @MetaBlock_R Validator Root Sig Sig
      (cadence_safe_signature_relation
        (cadence_concrete_signature_safe tr t)) mb1 mb1 ->
    @MetaBlock_R Validator Root Sig Sig
      (cadence_safe_signature_relation
        (cadence_concrete_signature_safe tr t)) mb2 mb2 ->
    metablock_slot mb1 = metablock_slot mb2 ->
    metablock_entries mb1 = metablock_entries mb2.
  Proof.
    intros Hexec Hregistered Hbinding Hbyzantine_bound
      Hvalid1 Hvalid2 Hsafe1 Hsafe2 Hslot.
    unfold cadence_valid_fast_metablock,
      concrete_valid_fast_metablock in Hvalid1, Hvalid2.
    destruct (metablock_fallback_certificate mb1) as [cert1 |]
      eqn:Hfallback1; try discriminate.
    destruct (metablock_fallback_certificate mb2) as [cert2 |]
      eqn:Hfallback2; try discriminate.
    destruct Hsafe1 as [_ Hsafe_evidence1 _].
    destruct Hsafe2 as [_ Hsafe_evidence2 _].
    unfold metablock_entries.
    eapply cadence_safe_valid_fast_evidence_lists_agree.
    {
      exact Hexec.
    }
    {
      exact Hregistered.
    }
    {
      exact Hbinding.
    }
    {
      exact Hbyzantine_bound.
    }
    {
      exact Hvalid1.
    }
    {
      rewrite Hslot.
      exact Hvalid2.
    }
    {
      exact Hsafe_evidence1.
    }
    {
      exact Hsafe_evidence2.
    }
  Qed.

  Lemma cadence_fast_block_message_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (mb : MetaBlockT) :
    cadence_message_signatures_safe
      (cadence_concrete_signature_safe tr t)
      ((CMsgChorus (MMsgFastBlock s mb)) : CadenceMessageT) ->
    @MetaBlock_R Validator Root Sig Sig
      (cadence_safe_signature_relation
        (cadence_concrete_signature_safe tr t)) mb mb.
  Proof.
    intros Hsafe.
    inversion Hsafe as [msgA msgB Hchorus |]; subst.
    inversion Hchorus; subst.
    assumption.
  Qed.

  Lemma cadence_mvba_proposal_output_safe
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (mb : MetaBlockT) :
    cadence_output_signatures_safe
      (cadence_concrete_signature_safe tr t)
      ((COutputChorus (MOutputMvbaPropose s mb)) : CadenceOutputT) ->
    @MetaBlock_R Validator Root Sig Sig
      (cadence_safe_signature_relation
        (cadence_concrete_signature_safe tr t)) mb mb.
  Proof.
    intros Hsafe.
    inversion Hsafe as [outA outB Hchorus | |]; subst.
    inversion Hchorus; subst.
    assumption.
  Qed.

  Definition cadence_fast_commit_authentication
      (cert : list CommitVoteRecordT) : list (Validator * Sig) :=
    List.map
      (fun vote =>
        (commit_vote_voter vote, commit_vote_signature vote))
      cert.

  Definition cadence_fallback_commit_authentication
      (cert : list FallbackCommitVoteRecordT) : list (Validator * Sig) :=
    List.map
      (fun vote =>
        (fallback_commit_vote_voter vote,
         fallback_commit_vote_entries_signature vote))
      cert.

  Definition cadence_commit_authentication_quorum
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (entries : list EntryT)
      (authentication : list (Validator * Sig)) : Prop :=
    mcp_quorum_size validators <= length authentication /\
    List.NoDup (List.map fst authentication) /\
    Forall
      (fun item =>
        In (fst item) validators /\
        snd item =
          cadence_validator_sign_commit_entries (fst item) s entries /\
        cadence_concrete_signature_safe tr t (snd item))
      authentication.

  Lemma cadence_fast_commit_authentication_quorum
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (entries : list EntryT)
      (cert : list CommitVoteRecordT) :
    cadence_valid_fast_commit_certificate s entries cert = true ->
    cadence_fast_commit_certificate_safe tr t cert ->
    cadence_commit_authentication_quorum
      tr t s entries (cadence_fast_commit_authentication cert).
  Proof.
    intros Hvalid Hsafe.
    destruct
      (fast_commit_certificate_valid_facts
        validators cadence_validator_sign_commit_entries
        s entries cert Hvalid)
      as [Hquorum [Hnodup Hfacts]].
    unfold cadence_commit_authentication_quorum,
      cadence_fast_commit_authentication.
    repeat split.
    {
      rewrite List.length_map.
      exact Hquorum.
    }
    {
      rewrite List.map_map.
      exact Hnodup.
    }
    {
      apply Forall_forall.
      intros item Hitem.
      apply List.in_map_iff in Hitem.
      destruct Hitem as [vote [<- Hvote]].
      apply Forall_forall with (x:=vote) in Hfacts; [|exact Hvote].
      apply Forall_forall with (x:=vote) in Hsafe; [|exact Hvote].
      destruct Hfacts as [Hmember [Hslot [Hentries Hsignature]]].
      simpl.
      repeat split; try assumption.
    }
  Qed.

  Lemma cadence_fallback_commit_authentication_quorum
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (entries : list EntryT)
      (cert : list FallbackCommitVoteRecordT) :
    fallback_commit_certificate_valid
      validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries s entries cert = true ->
    cadence_fallback_commit_certificate_safe tr t cert ->
    cadence_commit_authentication_quorum
      tr t s entries (cadence_fallback_commit_authentication cert).
  Proof.
    intros Hvalid Hsafe.
    destruct
      (fallback_commit_certificate_valid_facts
        validators cadence_validator_sign_fallback_entry
        cadence_validator_sign_commit_entries
        s entries cert Hvalid)
      as [Hquorum [Hnodup Hfacts]].
    unfold cadence_commit_authentication_quorum,
      cadence_fallback_commit_authentication.
    repeat split.
    {
      rewrite List.length_map.
      exact Hquorum.
    }
    {
      rewrite List.map_map.
      exact Hnodup.
    }
    {
      apply Forall_forall.
      intros item Hitem.
      apply List.in_map_iff in Hitem.
      destruct Hitem as [vote [<- Hvote]].
      apply Forall_forall with (x:=vote) in Hfacts; [|exact Hvote].
      apply Forall_forall with (x:=vote) in Hsafe; [|exact Hvote].
      destruct Hfacts as [_Hslot [_Hentries [_Hdomain Hsignature]]].
      simpl.
      repeat split; try assumption.
      exact (validators_all (fallback_commit_vote_voter vote)).
    }
  Qed.

  Lemma cadence_commit_authentication_quorum_honest_origin
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (entries : list EntryT)
      (authentication : list (Validator * Sig)) :
    (forall v,
      registered_signer (validator_private_key v) = v) ->
    (forall key payload key' payload',
      sign key payload = sign key' payload' ->
      registered_signer key = registered_signer key' /\
      payload = payload') ->
    (forall byz,
      List.NoDup byz ->
      (forall v, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    cadence_commit_authentication_quorum tr t s entries authentication ->
    exists voter signature,
      In (voter, signature) authentication /\
      node_is_honest voter = true /\
      cadence_honest_signature_sent_by_time
        tr t voter (SignCommitEntriesPayload s entries) signature.
  Proof.
    intros Hregistered Hbinding Hbyzantine_bound Hquorum.
    destruct Hquorum as [Hlength [Hnodup Hfacts]].
    assert (Hmapped_length :
      mcp_quorum_size validators <=
      length (List.map fst authentication)).
    {
      rewrite List.length_map.
      exact Hlength.
    }
    assert (Hmapped_in :
      incl (List.map fst authentication) validators).
    {
      intros voter Hin.
      apply List.in_map_iff in Hin.
      destruct Hin as [item [Hitem_voter Hitem]].
      apply Forall_forall with (x:=item) in Hfacts; [|exact Hitem].
      rewrite <- Hitem_voter.
      exact (proj1 Hfacts).
    }
    destruct
      (cadence_quorum_intersection_contains_honest
        (validators:=validators) node_is_honest
        Hnodup Hnodup
        Hmapped_in Hmapped_in
        Hmapped_length Hmapped_length Hbyzantine_bound)
      as [voter [Hin [_ Hhonest]]].
    apply List.in_map_iff in Hin.
    destruct Hin as [item [Hitem_voter Hitem]].
    destruct item as [item_voter signature].
    simpl in Hitem_voter.
    subst item_voter.
    apply Forall_forall with (x:=(voter, signature)) in Hfacts;
      [|exact Hitem].
    destruct Hfacts as [_ [Hsignature Hsafe]].
    exists voter, signature.
    repeat split; try assumption.
    eapply cadence_safe_signature_as_honest_has_direct_origin.
    {
      exact Hregistered.
    }
    {
      exact Hbinding.
    }
    {
      exact Hhonest.
    }
    {
      exact Hsafe.
    }
    {
      unfold cadence_validator_sign_commit_entries,
        sign_commit_entries_with in Hsignature.
      exact Hsignature.
    }
  Qed.

  Lemma cadence_concrete_honest_input_handler_sent_fallback_commit_facts
      (me dst : Validator) (inp : CadenceInputT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (vote : FallbackCommitVoteRecordT) :
    @input_handlers CadenceConcreteTimedParamsT
      me inp (CadenceHonestNodeState st) = (outputs, d, sent) ->
    In (dst, CMsgChorus (MMsgFallbackCommitVote vote)) sent ->
    exists st' now s mb cert,
      d = CadenceHonestNodeState st' /\
      inp = CInputMvbaDecision now s mb cert /\
      cadence_valid_mvba_input mb = true /\
      valid_mvba_certificate mb cert = true /\
      metablock_slot mb = s /\
      active_participating s (cls_chorus st) = true /\
      fallback_commit_vote_voter vote = me /\
      fallback_commit_vote_slot vote = s /\
      fallback_commit_vote_entries vote = metablock_entries mb.
  Proof.
    intros Hhandler Hin.
    cbn in Hhandler.
    unfold cadence_input_handler in Hhandler.
    destruct
      (cadence_honest_input_handler
        validators cadence_validator_sign_fallback_entry
        cadence_validator_sign_commit_entries
        cadence_valid_mvba_input valid_mvba_certificate
        conductor_config acs_decision_delay me inp st)
      as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst d outputs sent.
    destruct
      (cadence_combined_honest_input_handler_sent_fallback_commit_facts
        me dst inp st (st':=honest_state') (outputs:=honest_outputs)
        (sent:=honest_sent) vote Hhonest Hin)
      as [now [s [mb [cert
        [Hinput [Hvalid_input [Hvalid_cert
          [Hslot [Hactive
            [Hvoter [Hvote_slot Hentries]]]]]]]]]]].
    exists honest_state', now, s, mb, cert.
    repeat split; try assumption; reflexivity.
  Qed.

  Lemma cadence_broadcast_message_inv
      (msg sent_msg : McpMessageT) (dst : Validator) :
    In (dst, sent_msg) (broadcast validators msg) ->
    sent_msg = msg.
  Proof.
    intros Hin.
    unfold broadcast in Hin.
    apply List.in_map_iff in Hin.
    destruct Hin as [receiver [Heq _]].
    inversion Heq.
    reflexivity.
  Qed.

  Lemma cadence_slot_vote_phase_sends_no_fallback_commit
      (me dst : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpSlotStateT)
      (sent : list (Validator * McpMessageT))
      (vote : FallbackCommitVoteRecordT) :
    slot_vote_phase_step
      validators decrypt_share cadence_validator_sign_entry
      me now s st = (st', sent) ->
    ~ In (dst, MMsgFallbackCommitVote vote) sent.
  Proof.
    intros Hstep Hin.
    unfold slot_vote_phase_step in Hstep.
    case_bool_decide.
    {
      inversion Hstep; subst sent.
      pose proof
        (cadence_broadcast_message_inv
          (MMsgVote
            (vote_message_for
              decrypt_share cadence_validator_sign_entry me s st))
          (MMsgFallbackCommitVote vote) dst Hin) as Heq.
      discriminate Heq.
    }
    {
      inversion Hstep; subst sent.
      contradiction.
    }
  Qed.

  Lemma cadence_slot_fallback_phase_sends_no_fallback_commit
      (gap : nat) (me dst : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpSlotStateT)
      (sent : list (Validator * McpMessageT))
      (vote : FallbackCommitVoteRecordT) :
    slot_fallback_phase_step
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      me now s st = (st', sent) ->
    ~ In (dst, MMsgFallbackCommitVote vote) sent.
  Proof.
    intros Hstep Hin.
    unfold slot_fallback_phase_step in Hstep.
    case_bool_decide.
    2: {
      inversion Hstep; subst sent.
      contradiction.
    }
    destruct
      (fallback_vote_and_messages_for
        validators fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        me s st)
      as [fallback_vote extra_messages] eqn:Hfallback.
    inversion Hstep; subst sent.
    apply List.in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    {
      destruct
        (cadence_fallback_vote_extra_messages_are_chunks
          me s st (vote:=fallback_vote) (messages:=extra_messages) Hfallback
          dst (MMsgFallbackCommitVote vote) Hin)
        as [chunk Heq].
      discriminate Heq.
    }
    {
      pose proof
        (cadence_broadcast_message_inv
          (MMsgFallbackVote fallback_vote)
          (MMsgFallbackCommitVote vote) dst Hin) as Heq.
      discriminate Heq.
    }
  Qed.

  Lemma cadence_slot_phase_sends_no_fallback_commit
      (gap : nat) (me dst : Validator) (now : LocalTime) (s : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : FallbackCommitVoteRecordT) :
    slot_phase_step
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s st = (outputs, st', sent) ->
    ~ In (dst, MMsgFallbackCommitVote vote) sent.
  Proof.
    intros Hstep Hin.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s st).
    2: {
      inversion Hstep; subst sent.
      contradiction.
    }
    destruct
      (slot_vote_phase_step
        validators decrypt_share cadence_validator_sign_entry
        me now s (get_slot_state s st))
      as [vote_state vote_sent] eqn:Hvote.
    destruct
      (slot_fallback_phase_step
        validators gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        fallback_decoded_root
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        me now s vote_state)
      as [fallback_state fallback_sent] eqn:Hfallback.
    destruct
      (slot_mvba_phase_step
        gap cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock now s fallback_state)
      as [mvba_state mvba_outputs] eqn:Hmvba.
    inversion Hstep; subst sent.
    apply List.in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    {
      eapply cadence_slot_vote_phase_sends_no_fallback_commit; eauto.
    }
    {
      eapply cadence_slot_fallback_phase_sends_no_fallback_commit; eauto.
    }
  Qed.

  Lemma cadence_process_fast_metablock_sends_no_fallback_commit
      (me dst : Validator) (s : SlotT) (mb : MetaBlockT)
      (st st' : McpSlotStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : FallbackCommitVoteRecordT) :
    process_fast_metablock
      validators recover_proposals cadence_validator_sign_commit_entries
      me s mb st = (st', outputs, sent) ->
    ~ In (dst, MMsgFallbackCommitVote vote) sent.
  Proof.
    intros Hstep Hin.
    unfold process_fast_metablock in Hstep.
    case_bool_decide.
    2: {
      inversion Hstep; subst sent.
      contradiction.
    }
    case_bool_decide.
    {
      inversion Hstep; subst sent.
      apply List.in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        pose proof
          (cadence_broadcast_message_inv
            (MMsgFastBlock s mb) (MMsgFallbackCommitVote vote) dst Hin)
          as Heq.
        discriminate Heq.
      }
      {
        pose proof
          (cadence_broadcast_message_inv
            (MMsgCommitVote
              (mkCommitVoteRecord
                s me (metablock_entries mb)
                (cadence_validator_sign_commit_entries
                  me s (metablock_entries mb))))
            (MMsgFallbackCommitVote vote) dst Hin) as Heq.
        discriminate Heq.
      }
    }
    {
      inversion Hstep; subst sent.
      pose proof
        (cadence_broadcast_message_inv
          (MMsgFastBlock s mb) (MMsgFallbackCommitVote vote) dst Hin)
        as Heq.
      discriminate Heq.
    }
  Qed.

  Lemma cadence_process_fast_metablock_and_due_mvba_sends_no_fallback_commit
      (gap : nat) (me dst : Validator) (now : LocalTime)
      (s : SlotT) (mb : MetaBlockT)
      (st st' : McpSlotStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : FallbackCommitVoteRecordT) :
    process_fast_metablock_and_due_mvba
      validators gap recover_proposals
      cadence_validator_sign_commit_entries
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      me now s mb st = (st', outputs, sent) ->
    ~ In (dst, MMsgFallbackCommitVote vote) sent.
  Proof.
    intros Hstep Hin.
    unfold process_fast_metablock_and_due_mvba in Hstep.
    destruct
      (process_fast_metablock
        validators recover_proposals cadence_validator_sign_commit_entries
        me s mb st)
      as [[fast_state fast_outputs] fast_sent] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
        gap cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock now s fast_state)
      as [mvba_state mvba_outputs] eqn:Hmvba.
    inversion Hstep; subst sent.
    eapply cadence_process_fast_metablock_sends_no_fallback_commit; eauto.
  Qed.

  Lemma cadence_honest_timer_handler_sends_no_fallback_commit
      (now : LocalTime) (me dst : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (commands : list (timer_command McpTimerT))
      (vote : FallbackCommitVoteRecordT) :
    honest_timer_handler
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      now me tm st = (outputs, st', sent, commands) ->
    ~ In (dst, MMsgFallbackCommitVote vote) sent.
  Proof.
    intros Hhandler Hin.
    unfold honest_timer_handler, slot_phase_timer_step in Hhandler.
    destruct tm as [s | s | s | s].
    {
      unfold slot_start_timer_step in Hhandler.
      destruct
        (partition_due_proposals
          validators network_delta proposal_root proposal_chunk
          proposal_merkle_proof cadence_validator_sign_proposal_root
          me now st (mls_pending_proposals st))
        as [remaining proposal_messages] eqn:Hpartition.
      inversion Hhandler; subst sent.
      destruct
        (cadence_partition_due_proposals_messages_are_chunks
          me now st (mls_pending_proposals st)
          (remaining:=remaining) (sent:=proposal_messages)
          Hpartition dst (MMsgFallbackCommitVote vote) Hin)
        as [chunk Heq].
      discriminate Heq.
    }
    all:
      destruct
        (slot_phase_step
          validators phase_gap
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_entry cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock
          me now s st)
        as [[phase_outputs phase_state] phase_sent] eqn:Hphase;
      inversion Hhandler; subst sent;
      eapply cadence_slot_phase_sends_no_fallback_commit; eauto.
  Qed.

  Lemma cadence_combined_honest_timer_handler_sends_no_fallback_commit
      (now : LocalTime) (me dst : Validator) (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT))
      (vote : FallbackCommitVoteRecordT) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, commands) ->
    ~ In (dst, CMsgChorus (MMsgFallbackCommitVote vote)) sent.
  Proof.
    intros Hhandler Hin.
    destruct tm as [chorus_timer | open_slot | window].
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (honest_timer_handler
          validators network_delta phase_gap
          proposal_root proposal_chunk proposal_merkle_proof
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share fallback_decoded_root
          cadence_validator_sign_proposal_root cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_valid_fast_metablock cadence_valid_mvba_input
          cadence_try_fallback_metablock
          now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst sent.
      apply List.in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        apply cadence_wrap_mcp_sent_chorus_inv in Hin.
        eapply cadence_honest_timer_handler_sends_no_fallback_commit; eauto.
      }
      {
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (cadence_open_scheduled_prefix
          network_delta phase_gap clock_epsilon conductor_config
          me (slot_number open_slot)
          (acs_scheduled_slots (cls_conductor st)) (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hopen.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst sent.
      apply List.in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        assert (Hmcp_sent : mcp_sent = []).
        {
          eapply cadence_open_scheduled_prefix_sends_nothing.
          exact Hopen.
        }
        subst mcp_sent.
        cbn [wrap_mcp_sent] in Hin.
        contradiction.
      }
      {
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
    }
    {
      cbn [cadence_honest_timer_handler] in Hhandler.
      destruct
        (cadence_acs_handle_decide_timer validators window (cls_acs st))
        as [acs_outputs acs'] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
          (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] routed_commands] eqn:Hfinish.
      inversion Hhandler; subst sent.
      contradiction.
    }
  Qed.

  Lemma cadence_concrete_honest_timer_handler_sends_no_fallback_commit
      (now : LocalTime) (me dst : Validator) (tm : CadenceTimerT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (commands : list (timer_command CadenceTimerT))
      (vote : FallbackCommitVoteRecordT) :
    @handle_timer CadenceConcreteTimedParamsT
      now me tm (CadenceHonestNodeState st) = (outputs, d, sent, commands) ->
    ~ In (dst, CMsgChorus (MMsgFallbackCommitVote vote)) sent.
  Proof.
    intros Hhandler Hin.
    cbn in Hhandler.
    unfold cadence_timer_handler in Hhandler.
    destruct
      (cadence_honest_timer_handler
        validators network_delta phase_gap clock_epsilon
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root
        cadence_validator_sign_proposal_root cadence_validator_sign_entry
        cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_valid_fast_metablock cadence_valid_mvba_input
        cadence_try_fallback_metablock conductor_config acs_decision_delay
        now me tm st)
      as [[[honest_outputs honest_state'] honest_sent] honest_commands]
      eqn:Hhonest.
    inversion Hhandler; subst sent.
    eapply cadence_combined_honest_timer_handler_sends_no_fallback_commit;
      eauto.
  Qed.

  Lemma cadence_honest_net_handler_sends_no_fallback_commit
      (gap : nat) (now : LocalTime) (me src dst : Validator)
      (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (vote : FallbackCommitVoteRecordT) :
    honest_net_handler
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    ~ In (dst, MMsgFallbackCommitVote vote) sent.
  Proof.
    intros Hhandler Hin.
    unfold honest_net_handler in Hhandler.
    destruct msg as
      [chunk | incoming_vote | fast_slot mb | incoming_commit_vote |
       qc_slot entries cert | incoming_fallback_vote |
       incoming_fallback_commit_vote | fallback_qc_slot fallback_entries
       fallback_cert | commit_slot commit_mb commit_cert].
    {
      destruct (valid_chunk_message chunk).
      {
        case_bool_decide.
        {
          destruct (bool_decide (chunk_message_recipient chunk = me));
            inversion Hhandler; subst sent.
          {
            pose proof
              (cadence_broadcast_message_inv
                (MMsgChunk chunk) (MMsgFallbackCommitVote vote) dst Hin)
              as Heq.
            discriminate Heq.
          }
          {
            contradiction.
          }
        }
        {
          inversion Hhandler; subst sent.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst sent.
        contradiction.
      }
    }
    {
      case_bool_decide.
      2: {
        inversion Hhandler; subst sent.
        contradiction.
      }
      set (slot_state0 := get_slot_state (vote_message_slot incoming_vote) st).
      set (slot_state :=
        if vote_seen incoming_vote (mss_votes slot_state0)
        then slot_state0
        else record_vote incoming_vote slot_state0).
      fold slot_state0 in Hhandler.
      fold slot_state in Hhandler.
      destruct
        (cadence_try_fast_metablock
          (vote_message_slot incoming_vote) (mss_votes slot_state))
        as [fast_mb |] eqn:Hfast.
      {
        case_bool_decide.
        {
          destruct
            (process_fast_metablock_and_due_mvba
              validators gap recover_proposals
              cadence_validator_sign_commit_entries
              cadence_valid_fast_metablock cadence_valid_mvba_input
              cadence_try_fallback_metablock
              me now (vote_message_slot incoming_vote) fast_mb slot_state)
            as [[fast_state fast_outputs] fast_sent] eqn:Hprocess.
          inversion Hhandler; subst sent.
          eapply
            cadence_process_fast_metablock_and_due_mvba_sends_no_fallback_commit;
            eauto.
        }
        {
          destruct
            (slot_phase_step
              validators gap
              fallback_reencoded_chunk fallback_reencoded_merkle_proof
              decrypt_share fallback_decoded_root
              cadence_validator_sign_entry
              cadence_validator_sign_fallback_entry
              cadence_validator_sign_fallback_slot
              cadence_valid_fast_metablock cadence_valid_mvba_input
              cadence_try_fallback_metablock
              me now (vote_message_slot incoming_vote)
              (put_slot_state
                (vote_message_slot incoming_vote) slot_state st))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          inversion Hhandler; subst sent.
          eapply cadence_slot_phase_sends_no_fallback_commit; eauto.
        }
      }
      {
        destruct
          (slot_phase_step
            validators gap
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share fallback_decoded_root
            cadence_validator_sign_entry
            cadence_validator_sign_fallback_entry
            cadence_validator_sign_fallback_slot
            cadence_valid_fast_metablock cadence_valid_mvba_input
            cadence_try_fallback_metablock
            me now (vote_message_slot incoming_vote)
            (put_slot_state
              (vote_message_slot incoming_vote) slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst sent.
        eapply cadence_slot_phase_sends_no_fallback_commit; eauto.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (process_fast_metablock_and_due_mvba
            validators gap recover_proposals
            cadence_validator_sign_commit_entries
            cadence_valid_fast_metablock cadence_valid_mvba_input
            cadence_try_fallback_metablock
            me now fast_slot mb (get_slot_state fast_slot st))
          as [[fast_state fast_outputs] fast_sent] eqn:Hprocess.
        inversion Hhandler; subst sent.
        eapply
          cadence_process_fast_metablock_and_due_mvba_sends_no_fallback_commit;
          eauto.
      }
      {
        inversion Hhandler; subst sent.
        contradiction.
      }
    }
    {
      case_bool_decide.
      2: {
        inversion Hhandler; subst sent.
        contradiction.
      }
      set (slot_state :=
        record_commit_vote incoming_commit_vote
          (get_slot_state (commit_vote_slot incoming_commit_vote) st)).
      fold slot_state in Hhandler.
      destruct
        (cadence_try_fast_commit_certificate
          (commit_vote_slot incoming_commit_vote)
          (commit_vote_entries incoming_commit_vote)
          (mss_commit_votes slot_state)) as [commit_cert |].
      {
        case_bool_decide.
        {
          destruct
            (emit_commit_outputs recover_proposals
              (commit_vote_slot incoming_commit_vote)
              (mkMetaBlock
                (commit_vote_slot incoming_commit_vote)
                (List.map
                  (fun entry =>
                    (entry_proposer entry,
                     EvidenceFastQC entry (@nil SignedEntryT)))
                  (commit_vote_entries incoming_commit_vote))
                None)
              (put_slot_state
                (commit_vote_slot incoming_commit_vote) slot_state st)).
          inversion Hhandler; subst sent.
          pose proof
            (cadence_broadcast_message_inv
              (MMsgFastCommitQC
                (commit_vote_slot incoming_commit_vote)
                (commit_vote_entries incoming_commit_vote) commit_cert)
              (MMsgFallbackCommitVote vote) dst Hin) as Heq.
          discriminate Heq.
        }
        {
          inversion Hhandler; subst sent.
          contradiction.
        }
      }
      {
        inversion Hhandler; subst sent.
        contradiction.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (emit_commit_outputs recover_proposals qc_slot
            (mkMetaBlock qc_slot
              (List.map
                (fun entry =>
                  (entry_proposer entry,
                   EvidenceFastQC entry (@nil SignedEntryT)))
                entries)
              None)
            st).
        inversion Hhandler; subst sent.
        pose proof
          (cadence_broadcast_message_inv
            (MMsgFastCommitQC qc_slot entries cert)
            (MMsgFallbackCommitVote vote) dst Hin) as Heq.
        discriminate Heq.
      }
      {
        inversion Hhandler; subst sent.
        contradiction.
      }
    }
    {
      case_bool_decide.
      {
        set (slot_state :=
          record_fallback_vote incoming_fallback_vote
            (get_slot_state (fallback_vote_slot incoming_fallback_vote) st)).
        fold slot_state in Hhandler.
        destruct
          (slot_phase_step
            validators gap
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share fallback_decoded_root
            cadence_validator_sign_entry
            cadence_validator_sign_fallback_entry
            cadence_validator_sign_fallback_slot
            cadence_valid_fast_metablock cadence_valid_mvba_input
            cadence_try_fallback_metablock
            me now (fallback_vote_slot incoming_fallback_vote)
            (put_slot_state
              (fallback_vote_slot incoming_fallback_vote) slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst sent.
        eapply cadence_slot_phase_sends_no_fallback_commit; eauto.
      }
      {
        inversion Hhandler; subst sent.
        contradiction.
      }
    }
    {
      case_bool_decide.
      2: {
        inversion Hhandler; subst sent.
        contradiction.
      }
      set (slot_state :=
        record_fallback_commit_vote incoming_fallback_commit_vote
          (get_slot_state
            (fallback_commit_vote_slot incoming_fallback_commit_vote) st)).
      fold slot_state in Hhandler.
      destruct
        (try_fallback_commit_certificate
          validators cadence_validator_sign_fallback_entry
          cadence_validator_sign_commit_entries
          (fallback_commit_vote_slot incoming_fallback_commit_vote)
          (fallback_commit_vote_entries incoming_fallback_commit_vote)
          (mss_fallback_commit_votes slot_state)) as [commit_cert |].
      {
        destruct
          (fallback_commit_certificate_valid
            validators cadence_validator_sign_fallback_entry
            cadence_validator_sign_commit_entries
            (fallback_commit_vote_slot incoming_fallback_commit_vote)
            (fallback_commit_vote_entries incoming_fallback_commit_vote)
            commit_cert).
        2: {
          inversion Hhandler; subst sent.
          contradiction.
        }
        destruct
          (emit_commit_outputs recover_proposals
            (fallback_commit_vote_slot incoming_fallback_commit_vote)
            (mkMetaBlock
              (fallback_commit_vote_slot incoming_fallback_commit_vote)
              (List.map
                (fun entry =>
                  (entry_proposer entry,
                   EvidenceFallbackQC entry (@nil SignedEntryT)))
                (fallback_commit_vote_entries incoming_fallback_commit_vote))
              (Some []))
            (put_slot_state
              (fallback_commit_vote_slot incoming_fallback_commit_vote)
              slot_state st)).
        inversion Hhandler; subst sent.
        pose proof
          (cadence_broadcast_message_inv
            (MMsgFallbackCommitQC
              (fallback_commit_vote_slot incoming_fallback_commit_vote)
              (fallback_commit_vote_entries incoming_fallback_commit_vote)
              commit_cert)
            (MMsgFallbackCommitVote vote) dst Hin) as Heq.
        discriminate Heq.
      }
      {
        inversion Hhandler; subst sent.
        contradiction.
      }
    }
    {
      case_bool_decide.
      {
        destruct
          (emit_commit_outputs recover_proposals fallback_qc_slot
            (mkMetaBlock fallback_qc_slot
              (List.map
                (fun entry =>
                  (entry_proposer entry,
                   EvidenceFallbackQC entry (@nil SignedEntryT)))
                fallback_entries)
              (Some []))
            st).
        inversion Hhandler; subst sent.
        pose proof
          (cadence_broadcast_message_inv
            (MMsgFallbackCommitQC
              fallback_qc_slot fallback_entries fallback_cert)
            (MMsgFallbackCommitVote vote) dst Hin) as Heq.
        discriminate Heq.
      }
      {
        inversion Hhandler; subst sent.
        contradiction.
      }
    }
    {
      inversion Hhandler; subst sent.
      contradiction.
    }
  Qed.

  Lemma cadence_combined_honest_net_handler_sends_no_fallback_commit
      (now : LocalTime) (me src dst : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (vote : FallbackCommitVoteRecordT) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    ~ In (dst, CMsgChorus (MMsgFallbackCommitVote vote)) sent.
  Proof.
    intros Hhandler Hin.
    destruct msg as [chorus_msg | acs_msg].
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (match chorus_msg with
         | MMsgFastCommitQC s _ _ | MMsgFallbackCommitQC s _ _ =>
             active_participating s (cls_chorus st)
         | _ => true
         end) eqn:Hactive.
      2: {
        inversion Hhandler; subst sent.
        contradiction.
      }
      destruct
        (honest_net_handler
          validators network_delta
          fallback_reencoded_chunk fallback_reencoded_merkle_proof
          decrypt_share recover_proposals fallback_decoded_root
          cadence_validator_sign_entry
          cadence_validator_sign_fallback_entry
          cadence_validator_sign_fallback_slot
          cadence_validator_sign_commit_entries
          valid_chunk_message valid_vote_message cadence_valid_fast_metablock
          cadence_valid_commit_vote cadence_valid_fast_commit_certificate
          valid_fallback_vote cadence_valid_mvba_input
          cadence_try_fast_metablock cadence_try_fast_commit_certificate
          cadence_try_fallback_metablock
          now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
          validators conductor_config acs_decision_delay
          me now mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hhandler; subst sent.
      apply List.in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      {
        apply cadence_wrap_mcp_sent_chorus_inv in Hin.
        eapply cadence_honest_net_handler_sends_no_fallback_commit; eauto.
      }
      {
        eapply cadence_finish_chorus_step_no_chorus_sent; eauto.
      }
    }
    {
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent] eqn:Hacs.
      destruct
        (cadence_finish_acs_step conductor_config now acs_outputs
          (cls_chorus st) (cls_conductor st) acs')
        as [[finished_outputs finished_state] commands] eqn:Hfinish.
      inversion Hhandler; subst sent.
      eapply cadence_wrap_acs_sent_no_chorus.
      exact Hin.
    }
  Qed.

  Lemma cadence_concrete_honest_net_handler_sends_no_fallback_commit
      (now : LocalTime) (me src dst : Validator) (msg : CadenceMessageT)
      (st : CadenceLocalStateT) (d : CadenceNodeStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (vote : FallbackCommitVoteRecordT) :
    @net_handlers CadenceConcreteTimedParamsT
      now me src msg (CadenceHonestNodeState st) = (outputs, d, sent) ->
    ~ In (dst, CMsgChorus (MMsgFallbackCommitVote vote)) sent.
  Proof.
    intros Hhandler Hin.
    cbn in Hhandler.
    unfold cadence_net_handler in Hhandler.
    destruct
      (cadence_honest_net_handler
        validators network_delta
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fallback_decoded_root
        cadence_validator_sign_entry cadence_validator_sign_fallback_entry
        cadence_validator_sign_fallback_slot
        cadence_validator_sign_commit_entries
        valid_chunk_message valid_vote_message cadence_valid_fast_metablock
        cadence_valid_commit_vote cadence_valid_fast_commit_certificate
        valid_fallback_vote cadence_valid_mvba_input
        cadence_try_fast_metablock cadence_try_fast_commit_certificate
        cadence_try_fallback_metablock conductor_config acs_decision_delay
        now me src msg st)
      as [[honest_outputs honest_state'] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst sent.
    eapply cadence_combined_honest_net_handler_sends_no_fallback_commit;
      eauto.
  Qed.

  Lemma cadence_timed_step_honest_fallback_commit_packet_facts
      (net net' : CadenceConcreteNetworkT) (ev : CadenceConcreteEventT)
      (packet : CadenceConcretePacketT) (vote : FallbackCommitVoteRecordT)
      (st : CadenceLocalStateT) :
    @timed_step CadenceConcreteTimedParamsT net net' ev ->
    tn_state net (tp_sender packet) = CadenceHonestNodeState st ->
    In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) ->
    tp_body packet = CMsgChorus (MMsgFallbackCommitVote vote) ->
    exists now s mb cert,
      @event_input CadenceConcreteTimedParamsT
        (tp_sender packet) (CInputMvbaDecision now s mb cert) ev /\
      cadence_valid_mvba_input mb = true /\
      valid_mvba_certificate mb cert = true /\
      metablock_slot mb = s /\
      active_participating s (cls_chorus st) = true /\
      fallback_commit_vote_voter vote = tp_sender packet /\
      fallback_commit_vote_slot vote = s /\
      fallback_commit_vote_entries vote = metablock_entries mb.
  Proof.
    intros Hstep Hstate Hpacket Hbody.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs d sent new_packets
        next_id' Htime Hqueue Hstarted Hhandler Htag
      | net0 event_time node inp outputs d sent new_packets next_id'
        Htime Hstarted Hhandler Htimer_empty Htag
      | net0 event_time node inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Htimers Htag
      | net0 event_time node outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent
        timer_commands new_packets next_id' Htime Htimers Hstarted
        Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hqueue
      | net0 event_time Htime ];
      autorewrite with timed_network_state in *.
    {
      cbn [event_sent_packets] in Hpacket.
      destruct
        (net_timer_commands
          (local_time (tp_dst delivered) event_time)
          (tp_dst delivered) (tp_src delivered) (tp_body delivered)
          (tn_state net0 (tp_dst delivered)));
        cbn in Hpacket.
      all:
        pose proof
          (@tag_packets_from_sender CadenceConcreteTimedParamsT
            event_time (tn_next_id net0) (tp_dst delivered) sent
            new_packets next_id' packet Htag Hpacket) as Hsender;
        destruct
          (@tag_packets_from_in CadenceConcreteTimedParamsT
            event_time (tn_next_id net0) (tp_dst delivered) sent
            new_packets next_id' packet Htag Hpacket)
          as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]];
        rewrite Hsender in Hstate;
        rewrite Hstate in Hhandler;
        rewrite Hbody in Hpacket_body;
        subst body dst;
        exfalso;
        eapply cadence_concrete_honest_net_handler_sends_no_fallback_commit;
        eauto.
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      destruct
        (cadence_concrete_honest_input_handler_sent_fallback_commit_facts
          node (tp_dst packet) inp st (d:=d) (outputs:=outputs) (sent:=sent)
          vote Hhandler Hin)
        as [st' [now [s [mb [cert
          [_Hstate [Hinput [Hvalid_input [Hvalid_cert
            [Hslot [Hactive
              [Hvoter [Hvote_slot Hentries]]]]]]]]]]]]].
      subst inp.
      exists now, s, mb, cert.
      cbn [event_input].
      repeat split; try assumption; try reflexivity.
      {
        symmetry.
        exact Hsender.
      }
      {
        rewrite Hsender.
        exact Hvoter.
      }
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      destruct
        (cadence_concrete_honest_input_handler_sent_fallback_commit_facts
          node (tp_dst packet) inp st (d:=d) (outputs:=outputs) (sent:=sent)
          vote Hhandler Hin)
        as [st' [now [s [mb [cert
          [_Hstate [Hinput [Hvalid_input [Hvalid_cert
            [Hslot [Hactive
              [Hvoter [Hvote_slot Hentries]]]]]]]]]]]]].
      subst inp.
      exists now, s, mb, cert.
      cbn [event_input].
      repeat split; try assumption; try reflexivity.
      {
        symmetry.
        exact Hsender.
      }
      {
        rewrite Hsender.
        exact Hvoter.
      }
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) node sent new_packets next_id'
          packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      exfalso.
      eapply cadence_concrete_honest_startup_handler_sends_no_chorus; eauto.
    }
    {
      cbn [event_sent_packets] in Hpacket.
      pose proof
        (@tag_packets_from_sender CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) (st_owner scheduled) sent
          new_packets next_id' packet Htag Hpacket) as Hsender.
      destruct
        (@tag_packets_from_in CadenceConcreteTimedParamsT
          event_time (tn_next_id net0) (st_owner scheduled) sent
          new_packets next_id' packet Htag Hpacket)
        as [dst [body [Hin [_ [Hdst [Hpacket_body _]]]]]].
      rewrite Hsender in Hstate.
      rewrite Hstate in Hhandler.
      rewrite Hbody in Hpacket_body.
      subst body dst.
      exfalso.
      eapply cadence_concrete_honest_timer_handler_sends_no_fallback_commit;
        eauto.
    }
    all: cbn [event_sent_packets] in Hpacket; contradiction.
  Qed.

  Lemma cadence_initialized_honest_fallback_commit_packet_source
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (ev : CadenceConcreteEventT) (packet : CadenceConcretePacketT)
      (vote : FallbackCommitVoteRecordT) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    node_is_honest (tp_sender packet) = true ->
    In ev tr ->
    In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) ->
    tp_body packet = CMsgChorus (MMsgFallbackCommitVote vote) ->
    exists now s mb cert,
      @event_input CadenceConcreteTimedParamsT
        (tp_sender packet) (CInputMvbaDecision now s mb cert) ev /\
      cadence_valid_mvba_input mb = true /\
      valid_mvba_certificate mb cert = true /\
      metablock_slot mb = s /\
      fallback_commit_vote_voter vote = tp_sender packet /\
      fallback_commit_vote_slot vote = s /\
      fallback_commit_vote_entries vote = metablock_entries mb.
  Proof.
    intros Hexec Hhonest Hev Hpacket Hbody.
    destruct
      (cadence_initialized_honest_event_pre_state
        (tr:=tr) (net:=net) ev (tp_sender packet)
        Hexec Hev Hhonest)
      as [pre [post [net_before [net_after [st_before
        [Htr [Hprefix [Hstep [Hsuffix Hstate_before]]]]]]]]].
    destruct
      (cadence_timed_step_honest_fallback_commit_packet_facts
        (net:=net_before) (net':=net_after) (ev:=ev)
        packet (vote:=vote) (st:=st_before)
        Hstep Hstate_before Hpacket Hbody)
      as [now [s [mb [cert
        [Hinput [Hvalid_input [Hvalid_cert [Hslot
          [Hactive [Hvoter [Hvote_slot Hentries]]]]]]]]]]].
    exists now, s, mb, cert.
    repeat split; assumption.
  Qed.

  Inductive cadence_honest_commit_value_source
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (signer : Validator) (s : SlotT) (entries : list EntryT) : Prop :=
  | CadenceHonestCommitValueFast
      (ev : CadenceConcreteEventT)
      (packet : CadenceConcretePacketT)
      (vote : CommitVoteRecordT)
      (mb : MetaBlockT) :
      In ev tr ->
      In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) ->
      tp_sender packet = signer ->
      tp_body packet = CMsgChorus (MMsgCommitVote vote) ->
      commit_vote_voter vote = signer ->
      commit_vote_slot vote = s ->
      commit_vote_entries vote = entries ->
      cadence_valid_fast_metablock mb = true ->
      metablock_slot mb = s ->
      metablock_entries mb = entries ->
      @MetaBlock_R Validator Root Sig Sig
        (cadence_safe_signature_relation
          (cadence_concrete_signature_safe tr (tn_time net))) mb mb ->
      cadence_honest_commit_value_source
  | CadenceHonestCommitValueMvba
      (ev : CadenceConcreteEventT)
      (packet : CadenceConcretePacketT)
      (vote : FallbackCommitVoteRecordT)
      (now : GlobalTime)
      (mb : MetaBlockT)
      (cert : MvbaCert) :
      In ev tr ->
      In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) ->
      tp_sender packet = signer ->
      tp_body packet = CMsgChorus (MMsgFallbackCommitVote vote) ->
      fallback_commit_vote_voter vote = signer ->
      fallback_commit_vote_slot vote = s ->
      fallback_commit_vote_entries vote = entries ->
      @event_input CadenceConcreteTimedParamsT
        signer (CInputMvbaDecision now s mb cert) ev ->
      valid_mvba_certificate mb cert = true ->
      metablock_slot mb = s ->
      metablock_entries mb = entries ->
      @MetaBlock_R Validator Root Sig Sig
        (cadence_safe_signature_relation
          (cadence_concrete_signature_safe tr (tn_time net))) mb mb ->
      cadence_honest_commit_value_source.

  Lemma cadence_honest_commit_value_has_source
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (signer : Validator) (s : SlotT) (entries : list EntryT)
      (signature : Sig) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    cadence_trace_signatures_safe tr (tn_time net) ->
    (forall v current now s0 mb cert,
      In current tr ->
      @event_input CadenceConcreteTimedParamsT
        v (CInputMvbaDecision now s0 mb cert) current ->
      valid_mvba_certificate mb cert = true /\
      exists proposer proposal_event,
        cadence_public_event_before proposal_event current tr /\
        te_time proposal_event <= te_time current /\
        mcp_cadence_trace_observations.cadence_chorus_event_outputs
          proposer (MOutputMvbaPropose s0 mb) proposal_event) ->
    cadence_honest_signature_sent_by_time
      tr (tn_time net) signer
      (SignCommitEntriesPayload s entries) signature ->
    @cadence_honest_commit_value_source tr net signer s entries.
  Proof.
    intros Hexec Htrace Hcallback Horigin.
    destruct Htrace as [Hsent_safe Houtputs_safe].
    destruct
      (cadence_honest_commit_signature_origin_cases Horigin)
      as
        [[ev [packet [vote
          [Hev [_Htime [Hpacket [Hsender [Hbody
            [Hvoter [Hslot [Hentries Hsignature]]]]]]]]]]]
        |[ev [packet [vote
          [Hev [_Htime [Hpacket [Hsender [Hbody
            [Hvoter [Hslot [Hentries Hsignature]]]]]]]]]]]].
    {
      assert (Hhonest : node_is_honest (tp_sender packet) = true).
      {
        rewrite Hsender.
        exact (proj1 Horigin).
      }
      destruct
        (cadence_initialized_honest_commit_packet_source
          (tr:=tr) (net:=net) ev packet (vote:=vote)
          Hexec Hhonest Hev Hpacket Hbody)
        as [mb [fast_packet
          [Hvalid [Hmb_slot [Hmb_entries
            [Hvote_voter [Hfast_packet Hfast_body]]]]]]].
      assert (Hmb_safe :
        @MetaBlock_R Validator Root Sig Sig
          (cadence_safe_signature_relation
            (cadence_concrete_signature_safe tr (tn_time net))) mb mb).
      {
        eapply cadence_fast_block_message_safe.
        rewrite <- Hfast_body.
        eapply Hsent_safe.
        {
          exact Hev.
        }
        {
          exact Hfast_packet.
        }
      }
      refine
        (CadenceHonestCommitValueFast
          (tr:=tr) (signer:=signer)
          (s:=s) (entries:=entries)
          (vote:=vote) (mb:=mb) net ev packet
          Hev Hpacket Hsender Hbody Hvoter Hslot Hentries
          Hvalid _ _ Hmb_safe).
      {
        rewrite Hmb_slot, Hslot.
        reflexivity.
      }
      {
        rewrite <- Hentries.
        symmetry.
        exact Hmb_entries.
      }
    }
    {
      assert (Hhonest : node_is_honest (tp_sender packet) = true).
      {
        rewrite Hsender.
        exact (proj1 Horigin).
      }
      destruct
        (cadence_initialized_honest_fallback_commit_packet_source
          (tr:=tr) (net:=net) ev packet (vote:=vote)
          Hexec Hhonest Hev Hpacket Hbody)
        as [now [source_slot [mb [cert
          [Hinput [Hvalid_input [Hvalid_cert
            [Hmb_slot [Hvote_voter [Hvote_slot Hvote_entries]]]]]]]]]].
      assert (Hsource_slot : source_slot = s).
      {
        rewrite <- Hvote_slot.
        exact Hslot.
      }
      subst source_slot.
      subst s.
      destruct
        (Hcallback (tp_sender packet) ev now (metablock_slot mb) mb cert
          Hev Hinput)
        as [_Hcallback_valid [proposer [proposal_event
          [Hbefore [Hproposal_time Hproposal_output]]]]].
      assert (Hproposal_in : In proposal_event tr).
      {
        destruct Hbefore as
          [prefix [middle [suffix Htrace_order]]].
        rewrite Htrace_order.
        apply in_app_iff.
        right.
        simpl.
        left.
        reflexivity.
      }
      assert (Hmb_safe :
        @MetaBlock_R Validator Root Sig Sig
          (cadence_safe_signature_relation
            (cadence_concrete_signature_safe tr (tn_time net))) mb mb).
      {
        eapply cadence_mvba_proposal_output_safe.
        eapply Houtputs_safe.
        {
          exact Hproposal_in.
        }
        unfold
          mcp_cadence_trace_observations.cadence_chorus_event_outputs,
          mcp_cadence_trace_observations.cadence_event_outputs
          in Hproposal_output.
        exact Hproposal_output.
      }
      (* Preserve which protocol path produced the honest signature. *)
      refine
        (CadenceHonestCommitValueMvba
          (tr:=tr) (signer:=signer)
          (s:=fallback_commit_vote_slot vote) (entries:=entries)
          (vote:=vote) (mb:=mb) (cert:=cert) net ev packet now
          Hev Hpacket Hsender Hbody Hvoter eq_refl Hentries
          _ Hvalid_cert _ _ Hmb_safe).
      {
        rewrite Hvote_slot.
        rewrite Hsender in Hinput.
        exact Hinput.
      }
      {
        exact Hsource_slot.
      }
      {
        rewrite <- Hentries.
        symmetry.
        exact Hvote_entries.
      }
    }
  Qed.

  Definition cadence_fallback_path_authentication
      (cert : list (@FallbackPathVoteRecord Validator Sig))
      : list (Validator * Sig) :=
    List.map
      (fun vote =>
        (fallback_path_vote_voter vote, fallback_path_vote_signature vote))
      cert.

  Definition cadence_fallback_path_authentication_quorum
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (authentication : list (Validator * Sig)) : Prop :=
    mcp_quorum_size validators <= length authentication /\
    List.NoDup (List.map fst authentication) /\
    Forall
      (fun item =>
        In (fst item) validators /\
        snd item = cadence_validator_sign_fallback_slot (fst item) s /\
        cadence_concrete_signature_safe tr t (snd item))
      authentication.

  Lemma cadence_fallback_path_authentication_quorum_holds
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (cert : list (@FallbackPathVoteRecord Validator Sig)) :
    fallback_path_certificate_valid
      validators cadence_validator_sign_fallback_slot s cert = true ->
    cadence_fallback_path_certificate_safe tr t cert ->
    cadence_fallback_path_authentication_quorum
      tr t s (cadence_fallback_path_authentication cert).
  Proof.
    intros Hvalid Hsafe.
    destruct
      (fallback_path_certificate_valid_facts
        validators cadence_validator_sign_fallback_slot s cert Hvalid)
      as [Hquorum [Hnodup Hfacts]].
    unfold cadence_fallback_path_authentication_quorum,
      cadence_fallback_path_authentication.
    repeat split.
    {
      rewrite List.length_map.
      exact Hquorum.
    }
    {
      rewrite List.map_map.
      exact Hnodup.
    }
    {
      apply Forall_forall.
      intros item Hitem.
      apply List.in_map_iff in Hitem.
      destruct Hitem as [vote [<- Hvote]].
      apply Forall_forall with (x:=vote) in Hfacts; [|exact Hvote].
      apply Forall_forall with (x:=vote) in Hsafe; [|exact Hvote].
      destruct Hfacts as [Hmember [_Hslot Hsignature]].
      simpl.
      repeat split; assumption.
    }
  Qed.

  Lemma cadence_honest_fallback_path_signature_origin
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (signer : Validator) (s : SlotT) (signature : Sig) :
    cadence_honest_signature_sent_by_time
      tr t signer (SignFallbackSlotPayload s) signature ->
    exists ev packet vote,
      In ev tr /\
      te_time ev <= t /\
      In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) /\
      tp_sender packet = signer /\
      tp_body packet = CMsgChorus (MMsgFallbackVote vote) /\
      fallback_vote_voter vote = signer /\
      fallback_vote_slot vote = s /\
      fallback_vote_signature vote = signature.
  Proof.
    intros Horigin.
    destruct Horigin as [_ [ev [packet
      [Hev [Htime [Hpacket [Hsender Hdirect]]]]]]].
    inversion Hdirect; subst.
    exists ev, packet, vote.
    repeat split; try assumption; try reflexivity.
    symmetry.
    assumption.
  Qed.

  Lemma cadence_commit_fallback_path_quorums_honest_origins
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (s : SlotT) (entries : list EntryT)
      (commit_authentication path_authentication : list (Validator * Sig)) :
    (forall v,
      registered_signer (validator_private_key v) = v) ->
    (forall key payload key' payload',
      sign key payload = sign key' payload' ->
      registered_signer key = registered_signer key' /\
      payload = payload') ->
    (forall byz,
      List.NoDup byz ->
      (forall v, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    cadence_commit_authentication_quorum
      tr t s entries commit_authentication ->
    cadence_fallback_path_authentication_quorum
      tr t s path_authentication ->
    exists voter commit_signature path_signature,
      In (voter, commit_signature) commit_authentication /\
      In (voter, path_signature) path_authentication /\
      node_is_honest voter = true /\
      cadence_honest_signature_sent_by_time
        tr t voter (SignCommitEntriesPayload s entries) commit_signature /\
      cadence_honest_signature_sent_by_time
        tr t voter (SignFallbackSlotPayload s) path_signature.
  Proof.
    intros Hregistered Hbinding Hbyzantine_bound Hcommit Hpath.
    destruct Hcommit as
      [Hcommit_length [Hcommit_nodup Hcommit_facts]].
    destruct Hpath as [Hpath_length [Hpath_nodup Hpath_facts]].
    assert (Hcommit_mapped_length :
      mcp_quorum_size validators <=
      length (List.map fst commit_authentication)).
    {
      rewrite List.length_map.
      exact Hcommit_length.
    }
    assert (Hpath_mapped_length :
      mcp_quorum_size validators <=
      length (List.map fst path_authentication)).
    {
      rewrite List.length_map.
      exact Hpath_length.
    }
    assert (Hcommit_in :
      incl (List.map fst commit_authentication) validators).
    {
      intros voter Hin.
      apply List.in_map_iff in Hin.
      destruct Hin as [item [Hitem_voter Hitem]].
      apply Forall_forall with (x:=item) in Hcommit_facts;
        [|exact Hitem].
      rewrite <- Hitem_voter.
      exact (proj1 Hcommit_facts).
    }
    assert (Hpath_in :
      incl (List.map fst path_authentication) validators).
    {
      intros voter Hin.
      apply List.in_map_iff in Hin.
      destruct Hin as [item [Hitem_voter Hitem]].
      apply Forall_forall with (x:=item) in Hpath_facts;
        [|exact Hitem].
      rewrite <- Hitem_voter.
      exact (proj1 Hpath_facts).
    }
    destruct
      (cadence_quorum_intersection_contains_honest
        (validators:=validators) node_is_honest
        Hcommit_nodup Hpath_nodup Hcommit_in Hpath_in
        Hcommit_mapped_length Hpath_mapped_length Hbyzantine_bound)
      as [voter [Hcommit_voter [Hpath_voter Hhonest]]].
    apply List.in_map_iff in Hcommit_voter.
    apply List.in_map_iff in Hpath_voter.
    destruct Hcommit_voter as [commit_item [Hcommit_item Hcommit_item_in]].
    destruct Hpath_voter as [path_item [Hpath_item Hpath_item_in]].
    destruct commit_item as [commit_voter commit_signature].
    destruct path_item as [path_voter path_signature].
    simpl in Hcommit_item, Hpath_item.
    subst commit_voter path_voter.
    apply Forall_forall with (x:=(voter, commit_signature))
      in Hcommit_facts; [|exact Hcommit_item_in].
    apply Forall_forall with (x:=(voter, path_signature))
      in Hpath_facts; [|exact Hpath_item_in].
    destruct Hcommit_facts as [_ [Hcommit_signature Hcommit_safe]].
    destruct Hpath_facts as [_ [Hpath_signature Hpath_safe]].
    exists voter, commit_signature, path_signature.
    repeat split; try assumption.
    {
      eapply cadence_safe_signature_as_honest_has_direct_origin.
      {
        exact Hregistered.
      }
      {
        exact Hbinding.
      }
      {
        exact Hhonest.
      }
      {
        exact Hcommit_safe.
      }
      {
        unfold cadence_validator_sign_commit_entries,
          sign_commit_entries_with in Hcommit_signature.
        exact Hcommit_signature.
      }
    }
    {
      eapply cadence_safe_signature_as_honest_has_direct_origin.
      {
        exact Hregistered.
      }
      {
        exact Hbinding.
      }
      {
        exact Hhonest.
      }
      {
        exact Hpath_safe.
      }
      {
        unfold cadence_validator_sign_fallback_slot,
          sign_fallback_slot_with in Hpath_signature.
        exact Hpath_signature.
      }
    }
  Qed.

  Lemma cadence_valid_mvba_input_without_fallback_is_fast
      (mb : MetaBlockT) :
    cadence_valid_mvba_input mb = true ->
    metablock_fallback_certificate mb = None ->
    cadence_valid_fast_metablock mb = true.
  Proof.
    intros Hvalid Hfallback.
    unfold cadence_valid_mvba_input, concrete_valid_mvba_input in Hvalid.
    unfold cadence_valid_fast_metablock, concrete_valid_fast_metablock.
    rewrite Hfallback in Hvalid |- *.
    exact Hvalid.
  Qed.

  Lemma cadence_valid_mvba_input_fallback_path_valid
      (mb : MetaBlockT)
      (cert : list (@FallbackPathVoteRecord Validator Sig)) :
    cadence_valid_mvba_input mb = true ->
    metablock_fallback_certificate mb = Some cert ->
    fallback_path_certificate_valid
      validators cadence_validator_sign_fallback_slot
      (metablock_slot mb) cert = true.
  Proof.
    intros Hvalid Hfallback.
    unfold cadence_valid_mvba_input, concrete_valid_mvba_input in Hvalid.
    rewrite Hfallback in Hvalid.
    apply andb_true_iff in Hvalid as [_ Hpath].
    exact Hpath.
  Qed.

  Lemma cadence_safe_metablock_fallback_path_certificate
      (tr : list CadenceConcreteEventT) (t : GlobalTime)
      (mb : MetaBlockT)
      (cert : list (@FallbackPathVoteRecord Validator Sig)) :
    @MetaBlock_R Validator Root Sig Sig
      (cadence_safe_signature_relation
        (cadence_concrete_signature_safe tr t)) mb mb ->
    metablock_fallback_certificate mb = Some cert ->
    cadence_fallback_path_certificate_safe tr t cert.
  Proof.
    intros Hsafe Hfallback.
    destruct Hsafe as [_ _ Hcertificate_safe].
    unfold option_list_R in Hcertificate_safe.
    rewrite Hfallback in Hcertificate_safe.
    eapply cadence_concrete_fallback_path_certificate_relation_safe.
    exact Hcertificate_safe.
  Qed.

  Theorem cadence_commit_quorum_agrees_with_certified_mvba
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (s : SlotT) (entries : list EntryT)
      (authentication : list (Validator * Sig))
      (mb : MetaBlockT) (cert : MvbaCert) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    (forall v,
      registered_signer (validator_private_key v) = v) ->
    (forall key payload key' payload',
      sign key payload = sign key' payload' ->
      registered_signer key = registered_signer key' /\
      payload = payload') ->
    (forall byz,
      List.NoDup byz ->
      (forall v, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    (forall mb0 cert0,
      valid_mvba_certificate mb0 cert0 = true ->
      cadence_valid_mvba_input mb0 = true) ->
    (forall mb0 mb1 cert0 cert1,
      valid_mvba_certificate mb0 cert0 = true ->
      valid_mvba_certificate mb1 cert1 = true ->
      metablock_slot mb0 = metablock_slot mb1 ->
      metablock_entries mb0 = metablock_entries mb1) ->
    (forall v current now s0 mb0 cert0,
      In current tr ->
      @event_input CadenceConcreteTimedParamsT
        v (CInputMvbaDecision now s0 mb0 cert0) current ->
      valid_mvba_certificate mb0 cert0 = true /\
      exists proposer proposal_event,
        cadence_public_event_before proposal_event current tr /\
        te_time proposal_event <= te_time current /\
        mcp_cadence_trace_observations.cadence_chorus_event_outputs
          proposer (MOutputMvbaPropose s0 mb0) proposal_event) ->
    cadence_trace_signatures_safe tr (tn_time net) ->
    cadence_commit_authentication_quorum
      tr (tn_time net) s entries authentication ->
    valid_mvba_certificate mb cert = true ->
    metablock_slot mb = s ->
    @MetaBlock_R Validator Root Sig Sig
      (cadence_safe_signature_relation
        (cadence_concrete_signature_safe tr (tn_time net))) mb mb ->
    entries = metablock_entries mb.
  Proof.
    intros Hexec Hregistered Hbinding Hbyzantine_bound
      Hexternal_validity Hmvba_agreement Hcallback Htrace
      Hcommit_quorum Hvalid_cert Hslot Hmb_safe.
    pose proof (Hexternal_validity mb cert Hvalid_cert) as Hvalid_input.
    destruct (metablock_fallback_certificate mb) as [path_cert |]
      eqn:Hfallback.
    {
      assert (Hpath_valid :
        fallback_path_certificate_valid
          validators cadence_validator_sign_fallback_slot s path_cert = true).
      {
        rewrite <- Hslot.
        eapply cadence_valid_mvba_input_fallback_path_valid.
        {
          exact Hvalid_input.
        }
        {
          exact Hfallback.
        }
      }
      assert (Hpath_safe :
        cadence_fallback_path_certificate_safe tr (tn_time net) path_cert).
      {
        eapply cadence_safe_metablock_fallback_path_certificate.
        {
          exact Hmb_safe.
        }
        {
          exact Hfallback.
        }
      }
      pose proof
        (cadence_fallback_path_authentication_quorum_holds
          (tr:=tr) (t:=tn_time net) (cert:=path_cert)
          s Hpath_valid Hpath_safe)
        as Hpath_quorum.
      destruct
        (cadence_commit_fallback_path_quorums_honest_origins
          (tr:=tr) (t:=tn_time net) (s:=s) (entries:=entries)
          (commit_authentication:=authentication)
          (path_authentication:=cadence_fallback_path_authentication path_cert)
          Hregistered Hbinding Hbyzantine_bound
          Hcommit_quorum Hpath_quorum)
        as [voter [commit_signature [path_signature
          [_Hcommit_in [_Hpath_in [Hhonest
            [Hcommit_origin Hpath_origin]]]]]]].
      pose proof
        (cadence_honest_commit_value_has_source
          (tr:=tr) (net:=net) (signer:=voter) (s:=s) (entries:=entries)
          (signature:=commit_signature)
          Hexec Htrace Hcallback Hcommit_origin)
        as Hsource.
      destruct Hsource as
        [fast_ev fast_packet fast_vote fast_mb
          Hfast_ev Hfast_packet Hfast_sender Hfast_body Hfast_voter
          Hfast_slot Hfast_entries Hfast_valid Hfast_mb_slot
          Hfast_mb_entries Hfast_mb_safe
        |mvba_ev mvba_packet mvba_vote now source_mb source_cert
          Hmvba_ev Hmvba_packet Hmvba_sender Hmvba_body Hmvba_voter
          Hmvba_slot Hmvba_entries Hmvba_input Hsource_valid
          Hsource_slot Hsource_entries Hsource_safe].
      {
        destruct
          (cadence_honest_fallback_path_signature_origin Hpath_origin)
          as [fallback_ev [fallback_packet [fallback_vote
            [Hfallback_ev [_Hfallback_time
              [Hfallback_packet [Hfallback_sender
                [Hfallback_body [Hfallback_voter
                  [Hfallback_slot Hfallback_signature]]]]]]]]]].
        exfalso.
        eapply cadence_initialized_honest_fast_fallback_path_exclusive
          with
            (fast_ev:=fast_ev) (fallback_ev:=fallback_ev)
            (fast_packet:=fast_packet) (fallback_packet:=fallback_packet)
            (fast_vote:=fast_vote) (fallback_vote:=fallback_vote).
        {
          exact Hexec.
        }
        {
          rewrite Hfast_sender.
          exact Hhonest.
        }
        {
          rewrite Hfallback_sender, Hfast_sender.
          reflexivity.
        }
        {
          rewrite Hfast_slot, Hfallback_slot.
          reflexivity.
        }
        {
          exact Hfast_ev.
        }
        {
          exact Hfast_packet.
        }
        {
          exact Hfast_body.
        }
        {
          exact Hfallback_ev.
        }
        {
          exact Hfallback_packet.
        }
        {
          exact Hfallback_body.
        }
      }
      {
        rewrite <- Hsource_entries.
        eapply Hmvba_agreement.
        {
          exact Hsource_valid.
        }
        {
          exact Hvalid_cert.
        }
        {
          rewrite Hsource_slot, Hslot.
          reflexivity.
        }
      }
    }
    {
      assert (Hfast_valid : cadence_valid_fast_metablock mb = true).
      {
        eapply cadence_valid_mvba_input_without_fallback_is_fast.
        {
          exact Hvalid_input.
        }
        {
          exact Hfallback.
        }
      }
      destruct
        (cadence_commit_authentication_quorum_honest_origin
          (tr:=tr) (t:=tn_time net) (s:=s) (entries:=entries)
          (authentication:=authentication)
          Hregistered Hbinding Hbyzantine_bound Hcommit_quorum)
        as [voter [signature [_Hin [Hhonest Horigin]]]].
      pose proof
        (cadence_honest_commit_value_has_source
          (tr:=tr) (net:=net) (signer:=voter) (s:=s) (entries:=entries)
          (signature:=signature)
          Hexec Htrace Hcallback Horigin)
        as Hsource.
      destruct Hsource as
        [fast_ev fast_packet fast_vote fast_mb
          Hfast_ev Hfast_packet Hfast_sender Hfast_body Hfast_voter
          Hfast_slot Hfast_entries Hsource_fast_valid Hfast_mb_slot
          Hfast_mb_entries Hfast_mb_safe
        |mvba_ev mvba_packet mvba_vote now source_mb source_cert
          Hmvba_ev Hmvba_packet Hmvba_sender Hmvba_body Hmvba_voter
          Hmvba_slot Hmvba_entries Hmvba_input Hsource_valid
          Hsource_slot Hsource_entries Hsource_safe].
      {
        rewrite <- Hfast_mb_entries.
        eapply cadence_safe_valid_fast_metablocks_agree.
        {
          exact Hexec.
        }
        {
          exact Hregistered.
        }
        {
          exact Hbinding.
        }
        {
          exact Hbyzantine_bound.
        }
        {
          exact Hsource_fast_valid.
        }
        {
          exact Hfast_valid.
        }
        {
          exact Hfast_mb_safe.
        }
        {
          exact Hmb_safe.
        }
        {
          rewrite Hfast_mb_slot, Hslot.
          reflexivity.
        }
      }
      {
        rewrite <- Hsource_entries.
        eapply Hmvba_agreement.
        {
          exact Hsource_valid.
        }
        {
          exact Hvalid_cert.
        }
        {
          rewrite Hsource_slot, Hslot.
          reflexivity.
        }
      }
    }
  Qed.

  Theorem cadence_trace_safe_commit_quorums_agree
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (s : SlotT) (entries1 entries2 : list EntryT)
      (authentication1 authentication2 : list (Validator * Sig)) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    (forall v,
      registered_signer (validator_private_key v) = v) ->
    (forall key payload key' payload',
      sign key payload = sign key' payload' ->
      registered_signer key = registered_signer key' /\
      payload = payload') ->
    (forall byz,
      List.NoDup byz ->
      (forall v, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    (forall mb cert,
      valid_mvba_certificate mb cert = true ->
      cadence_valid_mvba_input mb = true) ->
    (forall mb mb' cert cert',
      valid_mvba_certificate mb cert = true ->
      valid_mvba_certificate mb' cert' = true ->
      metablock_slot mb = metablock_slot mb' ->
      metablock_entries mb = metablock_entries mb') ->
    (forall v current now s0 mb cert,
      In current tr ->
      @event_input CadenceConcreteTimedParamsT
        v (CInputMvbaDecision now s0 mb cert) current ->
      valid_mvba_certificate mb cert = true /\
      exists proposer proposal_event,
        cadence_public_event_before proposal_event current tr /\
        te_time proposal_event <= te_time current /\
        mcp_cadence_trace_observations.cadence_chorus_event_outputs
          proposer (MOutputMvbaPropose s0 mb) proposal_event) ->
    cadence_trace_signatures_safe tr (tn_time net) ->
    cadence_commit_authentication_quorum
      tr (tn_time net) s entries1 authentication1 ->
    cadence_commit_authentication_quorum
      tr (tn_time net) s entries2 authentication2 ->
    entries1 = entries2.
  Proof.
    intros Hexec Hregistered Hbinding Hbyzantine_bound
      Hexternal_validity Hmvba_agreement Hcallback Htrace
      Hquorum1 Hquorum2.
    destruct
      (cadence_commit_authentication_quorum_honest_origin
        (tr:=tr) (t:=tn_time net) (s:=s) (entries:=entries1)
        (authentication:=authentication1)
        Hregistered Hbinding Hbyzantine_bound Hquorum1)
      as [voter1 [signature1 [_Hin1 [Hhonest1 Horigin1]]]].
    pose proof
      (cadence_honest_commit_value_has_source
        (tr:=tr) (net:=net) (signer:=voter1)
        (s:=s) (entries:=entries1) (signature:=signature1)
        Hexec Htrace Hcallback Horigin1)
      as Hsource1.
    destruct Hsource1 as
      [fast_ev1 fast_packet1 fast_vote1 fast_mb1
        Hfast_ev1 Hfast_packet1 Hfast_sender1 Hfast_body1 Hfast_voter1
        Hfast_slot1 Hfast_entries1 Hfast_valid1 Hfast_mb_slot1
        Hfast_mb_entries1 Hfast_mb_safe1
      |mvba_ev1 mvba_packet1 mvba_vote1 now1 source_mb1 source_cert1
        Hmvba_ev1 Hmvba_packet1 Hmvba_sender1 Hmvba_body1 Hmvba_voter1
        Hmvba_slot1 Hmvba_entries1 Hmvba_input1 Hsource_valid1
        Hsource_slot1 Hsource_entries1 Hsource_safe1].
    {
      destruct
        (cadence_commit_authentication_quorum_honest_origin
          (tr:=tr) (t:=tn_time net) (s:=s) (entries:=entries2)
          (authentication:=authentication2)
          Hregistered Hbinding Hbyzantine_bound Hquorum2)
        as [voter2 [signature2 [_Hin2 [Hhonest2 Horigin2]]]].
      pose proof
        (cadence_honest_commit_value_has_source
          (tr:=tr) (net:=net) (signer:=voter2)
          (s:=s) (entries:=entries2) (signature:=signature2)
          Hexec Htrace Hcallback Horigin2)
        as Hsource2.
      destruct Hsource2 as
        [fast_ev2 fast_packet2 fast_vote2 fast_mb2
          Hfast_ev2 Hfast_packet2 Hfast_sender2 Hfast_body2 Hfast_voter2
          Hfast_slot2 Hfast_entries2 Hfast_valid2 Hfast_mb_slot2
          Hfast_mb_entries2 Hfast_mb_safe2
        |mvba_ev2 mvba_packet2 mvba_vote2 now2 source_mb2 source_cert2
          Hmvba_ev2 Hmvba_packet2 Hmvba_sender2 Hmvba_body2 Hmvba_voter2
          Hmvba_slot2 Hmvba_entries2 Hmvba_input2 Hsource_valid2
          Hsource_slot2 Hsource_entries2 Hsource_safe2].
      {
        rewrite <- Hfast_mb_entries1, <- Hfast_mb_entries2.
        eapply cadence_safe_valid_fast_metablocks_agree.
        {
          exact Hexec.
        }
        {
          exact Hregistered.
        }
        {
          exact Hbinding.
        }
        {
          exact Hbyzantine_bound.
        }
        {
          exact Hfast_valid1.
        }
        {
          exact Hfast_valid2.
        }
        {
          exact Hfast_mb_safe1.
        }
        {
          exact Hfast_mb_safe2.
        }
        {
          rewrite Hfast_mb_slot1, Hfast_mb_slot2.
          reflexivity.
        }
      }
      {
        rewrite <- Hsource_entries2.
        eapply cadence_commit_quorum_agrees_with_certified_mvba.
        {
          exact Hexec.
        }
        {
          exact Hregistered.
        }
        {
          exact Hbinding.
        }
        {
          exact Hbyzantine_bound.
        }
        {
          exact Hexternal_validity.
        }
        {
          exact Hmvba_agreement.
        }
        {
          exact Hcallback.
        }
        {
          exact Htrace.
        }
        {
          exact Hquorum1.
        }
        {
          exact Hsource_valid2.
        }
        {
          exact Hsource_slot2.
        }
        {
          exact Hsource_safe2.
        }
      }
    }
    {
      symmetry.
      rewrite <- Hsource_entries1.
      eapply cadence_commit_quorum_agrees_with_certified_mvba.
      {
        exact Hexec.
      }
      {
        exact Hregistered.
      }
      {
        exact Hbinding.
      }
      {
        exact Hbyzantine_bound.
      }
      {
        exact Hexternal_validity.
      }
      {
        exact Hmvba_agreement.
      }
      {
        exact Hcallback.
      }
      {
        exact Htrace.
      }
      {
        exact Hquorum2.
      }
      {
        exact Hsource_valid1.
      }
      {
        exact Hsource_slot1.
      }
      {
        exact Hsource_safe1.
      }
    }
  Qed.

  Definition cadence_exact_opened_slots_source
      (st : CadenceLocalStateT) (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT) : Prop :=
    forall s,
      In s (mls_open_slots (cls_chorus st')) ->
      In s (mls_open_slots (cls_chorus st)) \/
      In (COutputChorus (MOutputOpened s)) outputs.

  Lemma cadence_exact_opened_slots_source_trans_app
      (st mid st' : CadenceLocalStateT)
      (outputs1 outputs2 : list CadenceOutputT) :
    cadence_exact_opened_slots_source st outputs1 mid ->
    cadence_exact_opened_slots_source mid outputs2 st' ->
    cadence_exact_opened_slots_source st (outputs1 ++ outputs2) st'.
  Proof.
    intros Hleft Hright s Hopened.
    destruct (Hright s Hopened) as [Hmid | Hout].
    {
      destruct (Hleft s Hmid) as [Hold | Hout].
      {
        left.
        exact Hold.
      }
      {
        right.
        apply in_or_app.
        left.
        exact Hout.
      }
    }
    {
      right.
      apply in_or_app.
      right.
      exact Hout.
    }
  Qed.

  Lemma cadence_mcp_exact_opened_slots_source_without_logs
      (st st' : McpLocalStateT) (outputs : list McpOutputT) :
    exact_opened_slots_source st outputs st' ->
    exact_opened_slots_source st (mcp_outputs_without_logs outputs) st'.
  Proof.
    intros Hsource s Hopened.
    destruct (Hsource s Hopened) as [Hold | Hout].
    {
      left.
      exact Hold.
    }
    {
      right.
      apply mcp_outputs_without_logs_preserves_opened.
      exact Hout.
    }
  Qed.

  Lemma cadence_mcp_exact_opened_slots_source_trans_coalesce
      (st mid st' : McpLocalStateT)
      (outputs1 outputs2 : list McpOutputT) :
    exact_opened_slots_source st outputs1 mid ->
    exact_opened_slots_source mid outputs2 st' ->
    exact_opened_slots_source
      st (coalesce_prefix_open_outputs outputs1 outputs2) st'.
  Proof.
    intros Hleft Hright s Hopened.
    destruct (Hright s Hopened) as [Hmid | Hout].
    {
      destruct (Hleft s Hmid) as [Hold | Hout].
      {
        left.
        exact Hold.
      }
      {
        right.
        unfold coalesce_prefix_open_outputs.
        destruct (mcp_outputs_have_log outputs2).
        {
          apply in_or_app.
          left.
          apply mcp_outputs_without_logs_preserves_opened.
          exact Hout.
        }
        {
          apply in_or_app.
          left.
          exact Hout.
        }
      }
    }
    {
      right.
      unfold coalesce_prefix_open_outputs.
      destruct (mcp_outputs_have_log outputs2);
        apply in_or_app;
        right;
        exact Hout.
    }
  Qed.

  Lemma cadence_open_chorus_slot_exact_opened_slots_source
      (me : Validator) (s : SlotT) (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_chorus_slot
      network_delta phase_gap clock_epsilon me s chorus =
      (outputs, chorus', sent, timers) ->
    exact_opened_slots_source chorus outputs chorus'.
  Proof.
    intros Hopen.
    unfold cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus);
      inversion Hopen; subst; clear Hopen.
    {
      intros opened Hopened.
      left.
      exact Hopened.
    }
    {
      intros opened Hopened.
      destruct
        (open_slot_and_skip_lower_exact_opened_slots_source
           s chorus opened Hopened) as [Hold | Hout].
      {
        left.
        exact Hold.
      }
      {
        right.
        simpl in Hout.
        destruct Hout as [Hout | []].
        simpl.
        left.
        exact Hout.
      }
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_exact_opened_slots_source
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command McpTimerT)) :
    cadence_open_scheduled_prefix
      network_delta phase_gap clock_epsilon conductor_config
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    exact_opened_slots_source chorus outputs chorus'.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [|slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      intros opened Hopened.
      left.
      exact Hopened.
    }
    {
      simpl in Hprefix.
      destruct (bool_decide (slot_no <= target_slot_no)).
      {
        destruct
          (cadence_open_chorus_slot
             network_delta phase_gap clock_epsilon me
             (acs_slot_at conductor_config slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply cadence_mcp_exact_opened_slots_source_trans_coalesce.
        {
          eapply cadence_open_chorus_slot_exact_opened_slots_source.
          exact Hopen.
        }
        {
          eapply IH.
          exact Hrest.
        }
      }
      {
        destruct
          (cadence_open_scheduled_prefix
             network_delta phase_gap clock_epsilon conductor_config
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        rewrite coalesce_prefix_open_outputs_nil_left.
        eapply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma cadence_finish_chorus_step_exact_opened_slots_source
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus' : McpLocalStateT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus' (cls_conductor st) (cls_acs st) =
      (outputs, st', sent, timers) ->
    exact_opened_slots_source (cls_chorus st) mcp_outputs chorus' ->
    cadence_exact_opened_slots_source st outputs st'.
  Proof.
    intros Hfinish Hsource s Hopened.
    pose proof Hfinish as Hfinish_copy.
    inversion Hfinish; subst; clear Hfinish.
    simpl in Hopened.
    destruct (Hsource s Hopened) as [Hold | Hout].
    {
      left.
      exact Hold.
    }
    {
      right.
      eapply cadence_finish_chorus_step_preserves_mcp_output.
      {
        exact Hout.
      }
      {
        exact Hfinish_copy.
      }
    }
  Qed.

  Lemma cadence_honest_net_handler_exact_opened_slots_source
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    cadence_exact_opened_slots_source st outputs st'.
  Proof.
    intros Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      match type of Hhandler with
      | context[if ?active_transfer then _ else _] =>
          destruct active_transfer eqn:Hactive_transfer;
          cbn beta iota zeta in Hhandler
      end.
      2: {
        inversion Hhandler; subst; clear Hhandler.
        intros s Hopened.
        left.
        exact Hopened.
      }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message cadence_valid_fast_metablock
           cadence_valid_commit_vote cadence_valid_fast_commit_certificate
           valid_fallback_vote cadence_valid_mvba_input
           cadence_try_fast_metablock cadence_try_fast_commit_certificate
           cadence_try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_net_handler_exact_opened_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _ _ _ _ _
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message cadence_valid_fast_metablock
           cadence_valid_commit_vote cadence_valid_fast_commit_certificate
           valid_fallback_vote cadence_valid_mvba_input
           cadence_try_fast_metablock cadence_try_fast_commit_certificate
           cadence_try_fallback_metablock
           now me src chorus_msg (cls_chorus st)) as Hsource.
      rewrite Hchorus in Hsource.
      simpl in Hsource.
      eapply cadence_finish_chorus_step_exact_opened_slots_source; eauto.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      intros s Hopened.
      left.
      exact Hopened.
    }
  Qed.

  Lemma cadence_honest_input_handler_exact_opened_slots_source
      (me : Validator) (inp : CadenceInputT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    cadence_exact_opened_slots_source st outputs st'.
  Proof.
    intros Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (honest_input_handler
           validators cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_input_handler_exact_opened_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st)
           chorus' mcp_outputs mcp_sent Hchorus) as Hsource.
      intros opened Hopened.
      simpl in Hopened.
      destruct (Hsource opened Hopened) as [Hold | Hout].
      {
        left.
        exact Hold.
      }
      {
        right.
        apply in_map.
        exact Hout.
      }
    }
    {
      destruct
        (honest_input_handler
           validators cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_input_handler_exact_opened_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators cadence_validator_sign_fallback_entry
           cadence_validator_sign_commit_entries
           cadence_valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st)
           chorus' mcp_outputs mcp_sent Hchorus) as Hsource.
      eapply cadence_finish_chorus_step_exact_opened_slots_source; eauto.
    }
  Qed.

  Lemma cadence_honest_startup_handler_exact_opened_slots_source
      (me : Validator) (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    cadence_exact_opened_slots_source st outputs st'.
  Proof.
    intros Hhandler s Hopened.
    cbn [cadence_honest_startup_handler] in Hhandler.
    destruct (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    destruct
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCertT MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timer_commands].
    inversion Hhandler; subst; clear Hhandler.
    left.
    exact Hopened.
  Qed.

  Lemma cadence_honest_timer_handler_exact_opened_slots_source
      (now : LocalTime) (me : Validator) (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_proposal_root cadence_validator_sign_entry
      cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_valid_fast_metablock cadence_valid_mvba_input
      cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    cadence_exact_opened_slots_source st outputs st'.
  Proof.
    intros Hhandler.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           cadence_validator_sign_proposal_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_timer_handler_exact_opened_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           cadence_validator_sign_proposal_root cadence_validator_sign_entry
           cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock
           me now chorus_timer (cls_chorus st)) as Hsource.
      rewrite Hchorus in Hsource.
      simpl in Hsource.
      eapply cadence_finish_chorus_step_exact_opened_slots_source; eauto.
    }
    {
      destruct
        (cadence_open_scheduled_prefix
           network_delta phase_gap clock_epsilon conductor_config
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (cadence_finish_chorus_step
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply cadence_finish_chorus_step_exact_opened_slots_source.
      {
        exact Hfinish.
      }
      {
        eapply cadence_open_scheduled_prefix_exact_opened_slots_source.
        exact Hopen.
      }
    }
    {
      destruct
        (cadence_acs_handle_decide_timer validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      intros opened Hopened.
      left.
      exact Hopened.
    }
  Qed.

  Lemma cadence_in_open_slots_slot_opened
      (s : SlotT) (st : McpLocalStateT) :
    In s (mls_open_slots st) ->
    slot_opened s st = true.
  Proof.
    intros Hin.
    unfold slot_opened.
    apply List.existsb_exists.
    exists s.
    split.
    {
      exact Hin.
    }
    {
      apply bool_decide_eq_true_2.
      reflexivity.
    }
  Qed.

  Lemma cadence_timed_step_exact_opened_slots_source_for_node
      (net net' : CadenceConcreteNetworkT) (ev : CadenceConcreteEventT)
      (v : Validator) (st st' : CadenceLocalStateT) :
    @timed_step CadenceConcreteTimedParamsT net net' ev ->
    tn_state net v = CadenceHonestNodeState st ->
    tn_state net' v = CadenceHonestNodeState st' ->
    forall s,
      In s (mls_open_slots (cls_chorus st')) ->
      In s (mls_open_slots (cls_chorus st)) \/
      @event_outputs CadenceConcreteTimedParamsT
        v (COutputChorus (MOutputOpened s)) ev.
  Proof.
    intros Hstep Hstate Hstate_after s Hopened.
    pose proof Hstep as Hsource.
    eapply cadence_timed_step_slot_source_for_node
      with
        (marked := fun st0 _ =>
          slot_opened s (cls_chorus st0))
        (source_output := fun _ _ out =>
          out = COutputChorus (MOutputOpened s))
        (slot_no := 0)
      in Hsource.
    {
      destruct Hsource as [Hold | [out [Hout Houtputs]]].
      {
        left.
        exact (slot_opened_true_in s (cls_chorus st) Hold).
      }
      {
        subst out.
        right.
        exact Houtputs.
      }
    }
    {
      intros now me src msg st0 st1 outputs sent Hhandler _ Hmark.
      pose proof (slot_opened_true_in s (cls_chorus st1) Hmark)
        as Hopened1.
      destruct
        (cadence_honest_net_handler_exact_opened_slots_source
           (st':=st1) (outputs:=outputs) (sent:=sent)
           now me src msg st0 Hhandler s Hopened1)
        as [Hold | Hout].
      {
        left.
        exact (cadence_in_open_slots_slot_opened s (cls_chorus st0) Hold).
      }
      {
        right.
        exists (COutputChorus (MOutputOpened s)).
        split.
        {
          reflexivity.
        }
        {
          exact Hout.
        }
      }
    }
    {
      intros me inp st0 st1 outputs sent Hhandler _ Hmark.
      pose proof (slot_opened_true_in s (cls_chorus st1) Hmark)
        as Hopened1.
      destruct
        (cadence_honest_input_handler_exact_opened_slots_source
           (st':=st1) (outputs:=outputs) (sent:=sent)
           me inp st0 Hhandler s Hopened1)
        as [Hold | Hout].
      {
        left.
        exact (cadence_in_open_slots_slot_opened s (cls_chorus st0) Hold).
      }
      {
        right.
        exists (COutputChorus (MOutputOpened s)).
        split.
        {
          reflexivity.
        }
        {
          exact Hout.
        }
      }
    }
    {
      intros me st0 st1 outputs sent timer_commands Hhandler _ Hmark.
      pose proof (slot_opened_true_in s (cls_chorus st1) Hmark)
        as Hopened1.
      destruct
        (cadence_honest_startup_handler_exact_opened_slots_source
           (me:=me) (st:=st0) (st':=st1)
           (outputs:=outputs) (sent:=sent) (timers:=timer_commands)
           Hhandler s Hopened1)
        as [Hold | Hout].
      {
        left.
        exact (cadence_in_open_slots_slot_opened s (cls_chorus st0) Hold).
      }
      {
        right.
        exists (COutputChorus (MOutputOpened s)).
        split.
        {
          reflexivity.
        }
        {
          exact Hout.
        }
      }
    }
    {
      intros now me tm st0 st1 outputs sent timer_commands Hhandler _ Hmark.
      pose proof (slot_opened_true_in s (cls_chorus st1) Hmark)
        as Hopened1.
      destruct
        (cadence_honest_timer_handler_exact_opened_slots_source
           (st':=st1) (outputs:=outputs) (sent:=sent)
           (timers:=timer_commands) now me tm st0 Hhandler s Hopened1)
        as [Hold | Hout].
      {
        left.
        exact (cadence_in_open_slots_slot_opened s (cls_chorus st0) Hold).
      }
      {
        right.
        exists (COutputChorus (MOutputOpened s)).
        split.
        {
          reflexivity.
        }
        {
          exact Hout.
        }
      }
    }
    {
      exact Hstate.
    }
    {
      exact Hstate_after.
    }
    {
      exact (cadence_in_open_slots_slot_opened s (cls_chorus st') Hopened).
    }
  Qed.

  Lemma cadence_timed_step_star_exact_opened_slots_source_for_node
      (net net' : CadenceConcreteNetworkT)
      (tr : list CadenceConcreteEventT)
      (v : Validator) (st st' : CadenceLocalStateT) :
    @timed_step_star CadenceConcreteTimedParamsT net net' tr ->
    tn_state net v = CadenceHonestNodeState st ->
    tn_state net' v = CadenceHonestNodeState st' ->
    forall s,
      In s (mls_open_slots (cls_chorus st')) ->
      In s (mls_open_slots (cls_chorus st)) \/
      exists ev,
        In ev tr /\
        @event_outputs CadenceConcreteTimedParamsT
          v (COutputChorus (MOutputOpened s)) ev.
  Proof.
    intros Hstar.
    revert st st'.
    induction Hstar as
      [net0
      |net1 net2 net3 ev tr' Hstep Hstar IH];
      intros st0 st3 Hstate0 Hstate3 s Hopened.
    {
      rewrite Hstate0 in Hstate3.
      inversion Hstate3; subst st3.
      left.
      exact Hopened.
    }
    {
      destruct
        (cadence_timed_step_preserves_honest_state_shape_for_node
           (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
           v Hstep Hstate0)
        as [st2 Hstate2].
      destruct (IH st2 st3 Hstate2 Hstate3 s Hopened)
        as [Hopened_mid | [ev_done [Hin_done Hout_done]]].
      {
        destruct
          (cadence_timed_step_exact_opened_slots_source_for_node
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) (st':=st2)
             v Hstep Hstate0 Hstate2 s Hopened_mid)
          as [Hopened_initial | Hout_step].
        {
          left.
          exact Hopened_initial.
        }
        {
          right.
          exists ev.
          split.
          {
            simpl.
            left.
            reflexivity.
          }
          {
            exact Hout_step.
          }
        }
      }
      {
        right.
        exists ev_done.
        split.
        {
          simpl.
          right.
          exact Hin_done.
        }
        {
          exact Hout_done.
        }
      }
    }
  Qed.

  Lemma cadence_active_participating_opened_output_by_network_time
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (v : Validator) (s : SlotT) (st : CadenceLocalStateT) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    node_is_honest v = true ->
    tn_state net v = CadenceHonestNodeState st ->
    active_participating s (cls_chorus st) = true ->
    exists ev,
      In ev tr /\
      te_time ev <= tn_time net /\
      @event_outputs CadenceConcreteTimedParamsT
        v (COutputChorus (MOutputOpened s)) ev.
  Proof.
    intros Hexec Hhonest Hstate Hactive.
    assert
      (Hinit_state :
        tn_state (@timed_init_network CadenceConcreteTimedParamsT) v =
        CadenceHonestNodeState cadence_initial_local_state).
    {
      replace
        (tn_state (@timed_init_network CadenceConcreteTimedParamsT) v)
        with
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig
             CadenceByzantineDataT
             node_is_honest cadence_concrete_byzantine_init v)
        by reflexivity.
      unfold cadence_initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    pose proof
      (active_participating_opened s (cls_chorus st) Hactive) as Hopened.
    destruct
      (@cadence_timed_step_star_exact_opened_slots_source_for_node
         (@timed_init_network CadenceConcreteTimedParamsT) net tr v
         cadence_initial_local_state st
         Hexec Hinit_state Hstate s Hopened)
      as [Hinitial_opened | [ev [Hin Hout]]].
    {
      simpl in Hinitial_opened.
      contradiction.
    }
    {
      exists ev.
      split.
      {
        exact Hin.
      }
      split.
      {
        pose proof
          (@event_time_in_timed_step_star_bounds
             CadenceConcreteTimedParamsT
             (@timed_init_network CadenceConcreteTimedParamsT) net tr ev
             Hexec Hin) as [_ Hupper].
        exact Hupper.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Lemma cadence_exact_opened_observation_trace_source
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (v : Validator) (t : GlobalTime) (s : SlotT) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    node_is_honest v = true ->
    cadence_slot_opened_by_time tr t v s ->
    cadence_schedule_trace_source tr v s.
  Proof.
    intros Hexec Hhonest Hopened.
    destruct Hopened as [ev_fire [Hin_fire [_Htime_fire Hout_fire]]].
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step
         CadenceConcreteTimedParamsT
         (@timed_init_network CadenceConcreteTimedParamsT) net tr ev_fire
         Hexec Hin_fire)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep _Hsuffix]]]]]]].
    assert
      (Hinit_state :
        tn_state (@timed_init_network CadenceConcreteTimedParamsT) v =
        CadenceHonestNodeState cadence_initial_local_state).
    {
      replace
        (tn_state (@timed_init_network CadenceConcreteTimedParamsT) v)
        with
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig
             CadenceByzantineDataT
             node_is_honest cadence_concrete_byzantine_init v)
        by reflexivity.
      unfold cadence_initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (cadence_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network CadenceConcreteTimedParamsT)
         (net':=net_before) (tr:=pre)
         (st:=cadence_initial_local_state) v
         Hprefix Hinit_state)
      as [st_before Hstate_before].
    destruct
      (cadence_timed_step_honest_opened_output_scheduled_member_source
         (net:=net_before) (net':=net_after) (ev:=ev_fire)
         (st:=st_before) v s Hstep Hstate_before Hout_fire)
      as [slot_no [Hscheduled Hslot]].
    pose proof
      (cadence_acs_conductor_member_in_true
         slot_no (acs_scheduled_slots (cls_conductor st_before))
         Hscheduled) as Hscheduled_member.
    destruct
      (cadence_timed_step_star_conductor_scheduled_member_source_for_node
         (net:=@timed_init_network CadenceConcreteTimedParamsT)
         (net':=net_before) (tr:=pre)
         (st:=cadence_initial_local_state) (st':=st_before)
         v Hprefix Hinit_state Hstate_before slot_no Hscheduled_member)
      as [Hinitial_scheduled
         | [ev_sched [deadline [Hin_sched Hout_sched]]]].
    {
      simpl in Hinitial_scheduled.
      discriminate.
    }
    {
      subst s.
      eapply cadence_public_schedule_output_trace_source.
      {
        exact Hexec.
      }
      {
        exact Hhonest.
      }
      {
        rewrite Htr.
        eapply cadence_prefix_events_in_full.
        exact Hin_sched.
      }
      {
        exact Hout_sched.
      }
    }
  Qed.

  Lemma cadence_schedule_trace_source_in_schedule
      (tr : list CadenceConcreteEventT) (v : Validator) (s : SlotT) :
    (forall v0 ev window pairs,
      node_is_honest v0 = true ->
      In ev tr ->
      @event_outputs CadenceConcreteTimedParamsT
        v0 (COutputAcs (CAcsOutputDecided window pairs)) ev ->
      cadence_acs_decision_valid_by_time tr (te_time ev) window pairs) ->
    slot_schedule_wf (acs_slot_at conductor_config) ->
    node_is_honest v = true ->
    cadence_schedule_trace_source tr v s ->
    slot_in_schedule (acs_slot_at conductor_config) s.
  Proof.
    intros Hacs_valid Hschedule Hhonest Hsource.
    destruct Hschedule as [Hnumbers [_Hproposers _Hdeadlines]].
    destruct Hsource as
      [slot_no Hin_initial Hslot
      |ev window pairs slot_no Hin_decision Hdecision_output
         Hin_window Hslot].
    {
      subst s.
      assert (Hpositive : 0 < slot_no).
      {
        eapply
          (acs_conductor_window_slots_positive
             conductor_config (first:=1)).
        {
          lia.
        }
        {
          unfold acs_conductor_initial_window_slots in Hin_initial.
          exact Hin_initial.
        }
      }
      unfold slot_in_schedule.
      rewrite Hnumbers by exact Hpositive.
      split.
      {
        exact Hpositive.
      }
      {
        reflexivity.
      }
    }
    {
      assert
        (Hfirst_positive :
          0 < acs_conductor_decision_first_slot conductor_config pairs).
      {
        eapply cadence_acs_valid_decision_median_positive.
        eapply Hacs_valid.
        {
          exact Hhonest.
        }
        {
          exact Hin_decision.
        }
        {
          exact Hdecision_output.
        }
      }
      assert (Hpositive : 0 < slot_no).
      {
        eapply
          (acs_conductor_window_slots_positive
             conductor_config
             (first:=
                acs_conductor_decision_first_slot
                  conductor_config pairs)).
        {
          exact Hfirst_positive.
        }
        {
          exact Hin_window.
        }
      }
      subst s.
      unfold slot_in_schedule.
      rewrite Hnumbers by exact Hpositive.
      split.
      {
        exact Hpositive.
      }
      {
        reflexivity.
      }
    }
  Qed.

  Lemma cadence_initialized_honest_commit_packet_slot_opened
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (ev : CadenceConcreteEventT) (packet : CadenceConcretePacketT)
      (vote : CommitVoteRecordT) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    node_is_honest (tp_sender packet) = true ->
    In ev tr ->
    In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) ->
    tp_body packet = CMsgChorus (MMsgCommitVote vote) ->
    cadence_slot_opened_by_time
      tr (tn_time net) (tp_sender packet) (commit_vote_slot vote).
  Proof.
    intros Hexec Hhonest Hev Hpacket Hbody.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step CadenceConcreteTimedParamsT
        (@timed_init_network CadenceConcreteTimedParamsT) net tr ev
        Hexec Hev)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    pose proof
      (cadence_timed_step_star_preserves_network_state_shape_consistent
        Hprefix cadence_initial_network_state_shape_consistent)
      as Hshape.
    specialize (Hshape (tp_sender packet)).
    destruct (tn_state net_before (tp_sender packet))
      as [st_before | byzantine_state] eqn:Hstate.
    {
      destruct
        (cadence_timed_step_honest_commit_packet_facts
          (net:=net_before) (net':=net_after) (ev:=ev)
          packet (vote:=vote) (st:=st_before)
          Hstep Hstate Hpacket Hbody)
        as [st_after [mb [fast_packet [Hstate_after
          [Hvalid [Hslot [Hentries [Hfast_packet [Hfast_body
            [Hvoter [Hactive [Hbefore Hafter]]]]]]]]]]]].
      destruct
        (cadence_active_participating_opened_output_by_network_time
          (tr:=pre) (net:=net_before) (v:=tp_sender packet)
          (commit_vote_slot vote) (st:=st_before)
          Hprefix Hhonest Hstate Hactive)
        as [opened_ev [Hopened_in [_Hopened_time Hopened_output]]].
      assert (Hopened_full : In opened_ev tr).
      {
        rewrite Htr.
        eapply cadence_prefix_events_in_full.
        exact Hopened_in.
      }
      exists opened_ev.
      repeat split; try assumption.
      pose proof
        (@event_time_in_timed_step_star_bounds
          CadenceConcreteTimedParamsT
          (@timed_init_network CadenceConcreteTimedParamsT) net tr
          opened_ev Hexec Hopened_full) as [_ Hupper].
      exact Hupper.
    }
    {
      cbn [cadence_node_state_shape_consistent] in Hshape.
      rewrite Hhonest in Hshape.
      discriminate Hshape.
    }
  Qed.

  Lemma cadence_initialized_honest_fallback_commit_packet_slot_opened
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (ev : CadenceConcreteEventT) (packet : CadenceConcretePacketT)
      (vote : FallbackCommitVoteRecordT) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    node_is_honest (tp_sender packet) = true ->
    In ev tr ->
    In packet (@event_sent_packets CadenceConcreteTimedParamsT ev) ->
    tp_body packet = CMsgChorus (MMsgFallbackCommitVote vote) ->
    cadence_slot_opened_by_time
      tr (tn_time net) (tp_sender packet)
      (fallback_commit_vote_slot vote).
  Proof.
    intros Hexec Hhonest Hev Hpacket Hbody.
    unfold initialized_timed_execution in Hexec.
    destruct
      (@timed_step_star_event_step CadenceConcreteTimedParamsT
        (@timed_init_network CadenceConcreteTimedParamsT) net tr ev
        Hexec Hev)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    pose proof
      (cadence_timed_step_star_preserves_network_state_shape_consistent
        Hprefix cadence_initial_network_state_shape_consistent)
      as Hshape.
    specialize (Hshape (tp_sender packet)).
    destruct (tn_state net_before (tp_sender packet))
      as [st_before | byzantine_state] eqn:Hstate.
    {
      destruct
        (cadence_timed_step_honest_fallback_commit_packet_facts
          (net:=net_before) (net':=net_after) (ev:=ev)
          packet (vote:=vote) (st:=st_before)
          Hstep Hstate Hpacket Hbody)
        as [now [s [mb [cert
          [Hinput [Hvalid_input [Hvalid_cert [Hslot
            [Hactive [Hvoter [Hvote_slot Hentries]]]]]]]]]]].
      assert
        (Hactive_vote :
          active_participating
            (fallback_commit_vote_slot vote) (cls_chorus st_before) = true).
      {
        rewrite Hvote_slot.
        exact Hactive.
      }
      destruct
        (cadence_active_participating_opened_output_by_network_time
          (tr:=pre) (net:=net_before) (v:=tp_sender packet)
          (fallback_commit_vote_slot vote) (st:=st_before)
          Hprefix Hhonest Hstate Hactive_vote)
        as [opened_ev [Hopened_in [_Hopened_time Hopened_output]]].
      assert (Hopened_full : In opened_ev tr).
      {
        rewrite Htr.
        eapply cadence_prefix_events_in_full.
        exact Hopened_in.
      }
      exists opened_ev.
      repeat split; try assumption.
      pose proof
        (@event_time_in_timed_step_star_bounds
          CadenceConcreteTimedParamsT
          (@timed_init_network CadenceConcreteTimedParamsT) net tr
          opened_ev Hexec Hopened_full) as [_ Hupper].
      exact Hupper.
    }
    {
      cbn [cadence_node_state_shape_consistent] in Hshape.
      rewrite Hhonest in Hshape.
      discriminate Hshape.
    }
  Qed.

  Lemma cadence_initialized_finalization_authentication_source
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (ev : CadenceConcreteEventT) (v : Validator)
      (pv : @ProposalVector Validator Payload) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    cadence_trace_signatures_safe tr (tn_time net) ->
    node_is_honest v = true ->
    In ev tr ->
    mcp_cadence_trace_observations.cadence_chorus_event_outputs
      v (MOutputFinalized pv) ev ->
    exists s entries authentication,
      pv = recover_proposals s entries /\
      cadence_commit_authentication_quorum
        tr (tn_time net) s entries authentication.
  Proof.
    intros Hexec Htrace Hhonest Hev Hfinalized.
    pose proof
      (cadence_initialized_finalization_source
        (tr:=tr) (net:=net) (v:=v) ev pv
        Hexec Hhonest Hev Hfinalized) as Hsource.
    destruct Htrace as [Hsent_safe _Houtputs_safe].
    destruct Hsource as
      [s entries cert Hvalid Hpv Hbroadcast
      |s entries cert Hvalid Hpv Hbroadcast].
    {
      destruct (Hbroadcast v (validators_all v))
        as [packet [Hpacket [_Hsrc [_Hdst Hbody]]]].
      pose proof (Hsent_safe ev Hev packet Hpacket) as Hmessage_safe.
      rewrite Hbody in Hmessage_safe.
      pose proof
        (cadence_fast_commit_qc_message_safe
          Hmessage_safe) as Hcert_safe.
      exists s, entries, (cadence_fast_commit_authentication cert).
      split.
      {
        exact Hpv.
      }
      {
        eapply cadence_fast_commit_authentication_quorum; eauto.
      }
    }
    {
      destruct (Hbroadcast v (validators_all v))
        as [packet [Hpacket [_Hsrc [_Hdst Hbody]]]].
      pose proof (Hsent_safe ev Hev packet Hpacket) as Hmessage_safe.
      rewrite Hbody in Hmessage_safe.
      pose proof
        (cadence_fallback_commit_qc_message_safe
          Hmessage_safe) as Hcert_safe.
      exists s, entries, (cadence_fallback_commit_authentication cert).
      split.
      {
        exact Hpv.
      }
      {
        eapply cadence_fallback_commit_authentication_quorum; eauto.
      }
    }
  Qed.

  Lemma cadence_initialized_commit_authentication_slot_in_schedule
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT)
      (s : SlotT) (entries : list EntryT)
      (authentication : list (Validator * Sig)) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    (forall v,
      registered_signer (validator_private_key v) = v) ->
    (forall key payload key' payload',
      sign key payload = sign key' payload' ->
      registered_signer key = registered_signer key' /\
      payload = payload') ->
    (forall byz,
      List.NoDup byz ->
      (forall v, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    (forall v ev window pairs,
      node_is_honest v = true ->
      In ev tr ->
      @event_outputs CadenceConcreteTimedParamsT
        v (COutputAcs (CAcsOutputDecided window pairs)) ev ->
      cadence_acs_decision_valid_by_time tr (te_time ev) window pairs) ->
    slot_schedule_wf (acs_slot_at conductor_config) ->
    cadence_commit_authentication_quorum
      tr (tn_time net) s entries authentication ->
    slot_in_schedule (acs_slot_at conductor_config) s.
  Proof.
    intros Hexec Hregistered Hbinding Hbyzantine_bound
      Hacs_valid Hschedule Hquorum.
    destruct
      (cadence_commit_authentication_quorum_honest_origin
        Hregistered Hbinding Hbyzantine_bound Hquorum)
      as [voter [signature [_Hin [Hhonest Horigin]]]].
    destruct (cadence_honest_commit_signature_origin_cases Horigin)
      as [Hfast | Hfallback].
    {
      destruct Hfast as [ev [packet [vote
        [Hev [_Htime [Hpacket [Hsender [Hbody
          [_Hvoter [Hslot [_Hentries _Hsignature]]]]]]]]]]].
      assert (Hpacket_honest : node_is_honest (tp_sender packet) = true).
      {
        rewrite Hsender.
        exact Hhonest.
      }
      pose proof
        (cadence_initialized_honest_commit_packet_slot_opened
          (tr:=tr) (net:=net) (vote:=vote) ev packet
          Hexec Hpacket_honest Hev Hpacket Hbody) as Hopened.
      rewrite Hsender, Hslot in Hopened.
      pose proof
        (cadence_exact_opened_observation_trace_source
          (tr:=tr) (net:=net) (v:=voter)
          Hexec Hhonest Hopened) as Hsource.
      exact
        (cadence_schedule_trace_source_in_schedule
          (tr:=tr) (v:=voter)
          Hacs_valid Hschedule Hhonest Hsource).
    }
    {
      destruct Hfallback as [ev [packet [vote
        [Hev [_Htime [Hpacket [Hsender [Hbody
          [_Hvoter [Hslot [_Hentries _Hsignature]]]]]]]]]]].
      assert (Hpacket_honest : node_is_honest (tp_sender packet) = true).
      {
        rewrite Hsender.
        exact Hhonest.
      }
      pose proof
        (cadence_initialized_honest_fallback_commit_packet_slot_opened
          (tr:=tr) (net:=net) (vote:=vote) ev packet
          Hexec Hpacket_honest Hev Hpacket Hbody) as Hopened.
      rewrite Hsender, Hslot in Hopened.
      pose proof
        (cadence_exact_opened_observation_trace_source
          (tr:=tr) (net:=net) (v:=voter)
          Hexec Hhonest Hopened) as Hsource.
      exact
        (cadence_schedule_trace_source_in_schedule
          (tr:=tr) (v:=voter)
          Hacs_valid Hschedule Hhonest Hsource).
    }
  Qed.

  Theorem cadence_initialized_finalization_wf_property
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    cadence_trace_signatures_safe tr (tn_time net) ->
    (forall v,
      registered_signer (validator_private_key v) = v) ->
    (forall key payload key' payload',
      sign key payload = sign key' payload' ->
      registered_signer key = registered_signer key' /\
      payload = payload') ->
    (forall byz,
      List.NoDup byz ->
      (forall v, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    (forall v ev window pairs,
      node_is_honest v = true ->
      In ev tr ->
      @event_outputs CadenceConcreteTimedParamsT
        v (COutputAcs (CAcsOutputDecided window pairs)) ev ->
      cadence_acs_decision_valid_by_time tr (te_time ev) window pairs) ->
    slot_schedule_wf (acs_slot_at conductor_config) ->
    (forall s entries,
      pv_slot (recover_proposals s entries) = s) ->
    (forall s entries,
      proposal_vector_wf (recover_proposals s entries)) ->
    cadence_finalization_wf_property tr.
  Proof.
    intros Hexec Htrace Hregistered Hbinding Hbyzantine_bound
      Hacs_valid Hschedule Hrecover_slot Hrecover_wf.
    unfold cadence_finalization_wf_property, cadence_honest_node,
      cadence_slot_in_schedule.
    intros v t pv Hhonest Hfinalized.
    destruct Hfinalized as [ev [Hev [_Htime Houtput]]].
    destruct
      (cadence_initialized_finalization_authentication_source
        (tr:=tr) (net:=net) (v:=v) ev pv
        Hexec Htrace Hhonest Hev Houtput)
      as [s [entries [authentication [Hpv Hquorum]]]].
    pose proof
      (cadence_initialized_commit_authentication_slot_in_schedule
        (tr:=tr) (net:=net) (s:=s) (entries:=entries)
        (authentication:=authentication)
        Hexec Hregistered Hbinding Hbyzantine_bound
        Hacs_valid Hschedule Hquorum) as Hscheduled.
    split.
    {
      rewrite Hpv.
      apply Hrecover_wf.
    }
    {
      rewrite Hpv, Hrecover_slot.
      exact Hscheduled.
    }
  Qed.

  Theorem cadence_initialized_finalization_consistency_property
      (tr : list CadenceConcreteEventT) (net : CadenceConcreteNetworkT) :
    @initialized_timed_execution CadenceConcreteTimedParamsT tr net ->
    cadence_trace_signatures_safe tr (tn_time net) ->
    (forall v,
      registered_signer (validator_private_key v) = v) ->
    (forall key payload key' payload',
      sign key payload = sign key' payload' ->
      registered_signer key = registered_signer key' /\
      payload = payload') ->
    (forall byz,
      List.NoDup byz ->
      (forall v, In v byz -> node_is_honest v = false) ->
      length byz <= length validators / 3) ->
    (forall mb cert,
      valid_mvba_certificate mb cert = true ->
      cadence_valid_mvba_input mb = true) ->
    (forall mb mb' cert cert',
      valid_mvba_certificate mb cert = true ->
      valid_mvba_certificate mb' cert' = true ->
      metablock_slot mb = metablock_slot mb' ->
      metablock_entries mb = metablock_entries mb') ->
    (forall v current now s mb cert,
      In current tr ->
      @event_input CadenceConcreteTimedParamsT
        v (CInputMvbaDecision now s mb cert) current ->
      valid_mvba_certificate mb cert = true /\
      exists proposer proposal_event,
        cadence_public_event_before proposal_event current tr /\
        te_time proposal_event <= te_time current /\
        mcp_cadence_trace_observations.cadence_chorus_event_outputs
          proposer (MOutputMvbaPropose s mb) proposal_event) ->
    (forall v ev window pairs,
      node_is_honest v = true ->
      In ev tr ->
      @event_outputs CadenceConcreteTimedParamsT
        v (COutputAcs (CAcsOutputDecided window pairs)) ev ->
      cadence_acs_decision_valid_by_time tr (te_time ev) window pairs) ->
    slot_schedule_wf (acs_slot_at conductor_config) ->
    (forall s entries,
      pv_slot (recover_proposals s entries) = s) ->
    cadence_finalization_consistency_property tr.
  Proof.
    intros Hexec Htrace Hregistered Hbinding Hbyzantine_bound
      Hexternal_validity Hmvba_agreement Hcallback
      Hacs_valid Hschedule Hrecover_slot.
    unfold cadence_finalization_consistency_property, cadence_honest_node.
    intros v1 v2 t1 t2 pv1 pv2 Hhonest1 Hhonest2
      Hfinalized1 Hfinalized2 Hsame_number.
    destruct Hfinalized1 as [ev1 [Hev1 [_Htime1 Houtput1]]].
    destruct Hfinalized2 as [ev2 [Hev2 [_Htime2 Houtput2]]].
    destruct
      (cadence_initialized_finalization_authentication_source
        (tr:=tr) (net:=net) (v:=v1) ev1 pv1
        Hexec Htrace Hhonest1 Hev1 Houtput1)
      as [s1 [entries1 [authentication1 [Hpv1 Hquorum1]]]].
    destruct
      (cadence_initialized_finalization_authentication_source
        (tr:=tr) (net:=net) (v:=v2) ev2 pv2
        Hexec Htrace Hhonest2 Hev2 Houtput2)
      as [s2 [entries2 [authentication2 [Hpv2 Hquorum2]]]].
    pose proof
      (cadence_initialized_commit_authentication_slot_in_schedule
        (tr:=tr) (net:=net) (s:=s1) (entries:=entries1)
        (authentication:=authentication1)
        Hexec Hregistered Hbinding Hbyzantine_bound
        Hacs_valid Hschedule Hquorum1) as Hscheduled1.
    pose proof
      (cadence_initialized_commit_authentication_slot_in_schedule
        (tr:=tr) (net:=net) (s:=s2) (entries:=entries2)
        (authentication:=authentication2)
        Hexec Hregistered Hbinding Hbyzantine_bound
        Hacs_valid Hschedule Hquorum2) as Hscheduled2.
    rewrite Hpv1, Hpv2, !Hrecover_slot in Hsame_number.
    assert (Hsame_slot : s1 = s2).
    {
      destruct Hscheduled1 as [_ Hscheduled1].
      destruct Hscheduled2 as [_ Hscheduled2].
      rewrite <- Hscheduled1, <- Hscheduled2, Hsame_number.
      reflexivity.
    }
    subst s2.
    pose proof
      (cadence_trace_safe_commit_quorums_agree
        (tr:=tr) (net:=net) (s:=s1)
        (entries1:=entries1) (entries2:=entries2)
        (authentication1:=authentication1)
        (authentication2:=authentication2)
        Hexec Hregistered Hbinding Hbyzantine_bound
        Hexternal_validity Hmvba_agreement Hcallback Htrace
        Hquorum1 Hquorum2) as Hentries.
    subst entries2.
    rewrite Hpv1, Hpv2.
    apply proposal_vectors_identical_refl.
  Qed.

  Lemma cadence_emit_commit_outputs_finalized_vectors_source
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (pv : @ProposalVector Validator Payload) :
    emit_commit_outputs recover_proposals s mb st = (outputs, st') ->
    In pv (mls_finalized_vectors st') ->
    In pv (mls_finalized_vectors st) \/
    In (MOutputFinalized pv) outputs.
  Proof.
    unfold emit_commit_outputs.
    intros Hemit Hin.
    inversion Hemit; subst; clear Hemit.
    simpl in Hin.
    destruct Hin as [Heq | Hin].
    {
      right.
      subst pv.
      simpl.
      left.
      reflexivity.
    }
    {
      left.
      exact Hin.
    }
  Qed.

  Lemma cadence_add_pending_proposal_preserves_finalized_vectors
      (proposal : ProposalT) (st : McpLocalStateT) :
    mls_finalized_vectors (add_pending_proposal proposal st) =
    mls_finalized_vectors st.
  Proof.
    unfold add_pending_proposal.
    destruct
      (pending_proposal_seen proposal (mls_pending_proposals st));
      reflexivity.
  Qed.

  Lemma cadence_open_slot_and_skip_lower_preserves_finalized_vectors
      (s : SlotT) (st : McpLocalStateT) :
    mls_finalized_vectors (open_slot_and_skip_lower s st) =
    mls_finalized_vectors st.
  Proof.
    unfold open_slot_and_skip_lower, mark_skipped_many, add_open_slot.
    destruct (slot_opened s st);
      reflexivity.
  Qed.

  Lemma cadence_honest_input_handler_preserves_finalized_vectors
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    honest_input_handler
      validators cadence_validator_sign_fallback_entry
      cadence_validator_sign_commit_entries
      cadence_valid_mvba_input valid_mvba_certificate
      me inp st = (outputs, st', sent) ->
    mls_finalized_vectors st' = mls_finalized_vectors st.
  Proof.
    destruct inp as [proposal | s | s mb cert];
      cbn [honest_input_handler].
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        intros Hhandler;
        inversion Hhandler;
        subst;
        try reflexivity.
      apply cadence_add_pending_proposal_preserves_finalized_vectors.
    }
    {
      destruct (slot_opened s st || slot_resolved s st);
        intros Hhandler;
        inversion Hhandler;
        subst;
        try reflexivity.
      apply cadence_open_slot_and_skip_lower_preserves_finalized_vectors.
    }
    {
      destruct
        (bool_decide
           (cadence_valid_mvba_input mb = true /\
            valid_mvba_certificate mb cert = true /\
            metablock_slot mb = s /\
            active_participating s st = true /\
            mss_mvba_invoked (get_slot_state s st) = true /\
            slot_finalized s st = false));
        intros Hhandler;
        inversion Hhandler;
        reflexivity.
    }
  Qed.

  Lemma cadence_slot_phase_step_preserves_finalized_vectors
      (gap : nat) (me : Validator) (now : LocalTime)
      (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    slot_phase_step
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot cadence_valid_fast_metablock
      cadence_valid_mvba_input cadence_try_fallback_metablock
      me now s st = (outputs, st', sent) ->
    mls_finalized_vectors st' = mls_finalized_vectors st.
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st).
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share cadence_validator_sign_entry
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           me now s slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (slot_mvba_phase_step
           gap cadence_valid_fast_metablock cadence_valid_mvba_input
           cadence_try_fallback_metablock now s slot_state2)
        as [slot_state3 outputs_mvba].
      intros Hstep.
      inversion Hstep; subst; clear Hstep.
      reflexivity.
    }
    {
      intros Hstep.
      inversion Hstep; subst; clear Hstep.
      reflexivity.
    }
  Qed.

  Lemma cadence_honest_net_handler_finalized_vectors_source
      (gap : nat) (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (pv : @ProposalVector Validator Payload) :
    honest_net_handler
      validators gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      now me src msg st = (outputs, st', sent) ->
    In pv (mls_finalized_vectors st') ->
    In pv (mls_finalized_vectors st) \/
    In (MOutputFinalized pv) outputs.
  Proof.
    unfold honest_net_handler.
    destruct msg as
      [chunk | vote | s mb | vote | s entries cert | vote |
       vote | s entries cert | s mb cert];
      intros Hhandler Hin.
    {
      destruct (valid_chunk_message chunk);
        cbn in Hhandler.
      {
        destruct
          (bool_decide
             (active_participating
                (chunk_header_slot (chunk_message_header chunk)) st = true /\
              chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
                false));
          cbn in Hhandler.
        {
          destruct (bool_decide (chunk_message_recipient chunk = me));
            inversion Hhandler; subst; clear Hhandler;
            left; exact Hin.
        }
        {
          inversion Hhandler; subst; clear Hhandler.
          left.
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        left.
        exact Hin.
      }
    }
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true));
        cbn in Hhandler.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st)
          in Hhandler.
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then slot_state0
          else record_vote vote slot_state0) in Hhandler.
        destruct
          (cadence_try_fast_metablock
             (vote_message_slot vote) (mss_votes slot_state))
          as [fast_mb |] eqn:Hfast;
          cbn in Hhandler.
        {
          destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) fast_mb = true /\
                cadence_valid_fast_metablock fast_mb = true));
            cbn in Hhandler.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators gap recover_proposals
                 cadence_validator_sign_commit_entries
                 cadence_valid_fast_metablock cadence_valid_mvba_input
                 cadence_try_fallback_metablock me now
                 (vote_message_slot vote) fast_mb slot_state)
              as [[slot_state' fast_outputs] fast_sent].
            inversion Hhandler; subst; clear Hhandler.
            left.
            exact Hin.
          }
          {
            destruct
              (slot_phase_step
                 validators gap
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root
                 cadence_validator_sign_entry
                 cadence_validator_sign_fallback_entry
                 cadence_validator_sign_fallback_slot
                 cadence_valid_fast_metablock cadence_valid_mvba_input
                 cadence_try_fallback_metablock
                 me now (vote_message_slot vote)
                 (put_slot_state (vote_message_slot vote) slot_state st))
              as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
            inversion Hhandler; subst; clear Hhandler.
            left.
            pose proof
              (cadence_slot_phase_step_preserves_finalized_vectors
                 gap me now (vote_message_slot vote)
                 (put_slot_state (vote_message_slot vote) slot_state st)
                 Hphase) as Hpreserved.
            rewrite Hpreserved in Hin.
            exact Hin.
          }
        }
        {
          destruct
            (slot_phase_step
               validators gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root
               cadence_validator_sign_entry
               cadence_validator_sign_fallback_entry
               cadence_validator_sign_fallback_slot
               cadence_valid_fast_metablock cadence_valid_mvba_input
               cadence_try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          inversion Hhandler; subst; clear Hhandler.
          left.
          pose proof
            (cadence_slot_phase_step_preserves_finalized_vectors
               gap me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st)
               Hphase) as Hpreserved.
          rewrite Hpreserved in Hin.
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        left.
        exact Hin.
      }
    }
    {
      destruct
        (bool_decide
           (cadence_valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true));
        cbn in Hhandler.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators gap recover_proposals
             cadence_validator_sign_commit_entries
             cadence_valid_fast_metablock cadence_valid_mvba_input
             cadence_try_fallback_metablock me now s mb
             (get_slot_state s st))
          as [[slot_state' fast_outputs] fast_sent].
        inversion Hhandler; subst; clear Hhandler.
        left.
        exact Hin.
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        left.
        exact Hin.
      }
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            cadence_valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false));
        cbn in Hhandler.
      {
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)) in Hhandler.
        destruct
          (cadence_try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state))
          as [commit_cert |] eqn:Hcert;
          cbn in Hhandler.
        {
          set (st_before_commit :=
            put_slot_state (commit_vote_slot vote) slot_state st)
            in Hhandler.
          destruct
            (bool_decide
               (cadence_valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true));
            cbn in Hhandler.
          {
            destruct
              (emit_commit_outputs recover_proposals
                 (commit_vote_slot vote)
                 (mkMetaBlock
                    (commit_vote_slot vote)
                    (List.map
                       (fun entry =>
                         (entry_proposer entry, EvidenceFastQC entry []))
                       (commit_vote_entries vote))
                    None)
                 st_before_commit)
              as [commit_outputs commit_state] eqn:Hemit.
            inversion Hhandler; subst; clear Hhandler.
            rewrite update_slot_state_preserves_finalized_vectors in Hin.
            cbn in Hin.
            destruct Hin as [Hpv | Hin].
            {
              subst pv.
              right.
              cbn.
              auto.
            }
            {
              left.
              exact Hin.
            }
          }
          {
            inversion Hhandler; subst; clear Hhandler.
            left.
            exact Hin.
          }
        }
        {
          inversion Hhandler; subst; clear Hhandler.
          left.
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        left.
        exact Hin.
      }
    }
    {
      destruct
        (bool_decide
           (cadence_valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false));
        cbn in Hhandler.
      {
        destruct
          (emit_commit_outputs recover_proposals s
             (mkMetaBlock
                s
                (List.map
                   (fun entry =>
                     (entry_proposer entry, EvidenceFastQC entry []))
                   entries)
                None)
             st)
          as [commit_outputs commit_state] eqn:Hemit.
        inversion Hhandler; subst; clear Hhandler.
        rewrite update_slot_state_preserves_finalized_vectors in Hin.
        cbn in Hin.
        destruct Hin as [Hpv | Hin].
        {
          subst pv.
          right.
          cbn.
          auto.
        }
        {
          left.
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        left.
        exact Hin.
      }
    }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true /\
            fallback_vote_seen vote
              (mss_fallback_votes
                 (get_slot_state (fallback_vote_slot vote) st)) = false));
        cbn in Hhandler.
      {
        set (slot_state :=
          record_fallback_vote vote
            (get_slot_state (fallback_vote_slot vote) st)) in Hhandler.
        destruct
          (slot_phase_step
             validators gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root
             cadence_validator_sign_entry
             cadence_validator_sign_fallback_entry
             cadence_validator_sign_fallback_slot
             cadence_valid_fast_metablock cadence_valid_mvba_input
             cadence_try_fallback_metablock
             me now (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst; clear Hhandler.
        left.
        pose proof
          (cadence_slot_phase_step_preserves_finalized_vectors
             gap me now (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st)
             Hphase) as Hpreserved.
        rewrite Hpreserved in Hin.
        exact Hin.
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        left.
        exact Hin.
      }
    }
    {
      destruct
        (bool_decide
           (validator_member
              validators (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              cadence_validator_sign_fallback_entry
              cadence_validator_sign_commit_entries
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true /\
            fallback_commit_vote_seen vote
              (mss_fallback_commit_votes
                 (get_slot_state (fallback_commit_vote_slot vote) st)) =
              false));
        cbn in Hhandler.
      {
        set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st))
          in Hhandler.
        destruct
          (try_fallback_commit_certificate
             validators cadence_validator_sign_fallback_entry
             cadence_validator_sign_commit_entries
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state))
          as [fallback_cert |] eqn:Hcert;
          cbn in Hhandler.
        {
          set (st_before_commit :=
            put_slot_state (fallback_commit_vote_slot vote) slot_state st)
            in Hhandler.
          destruct
            (fallback_commit_certificate_valid
               validators cadence_validator_sign_fallback_entry
               cadence_validator_sign_commit_entries
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert);
            cbn in Hhandler.
          {
            destruct
              (emit_commit_outputs recover_proposals
                 (fallback_commit_vote_slot vote)
                 (mkMetaBlock
                    (fallback_commit_vote_slot vote)
                    (List.map
                       (fun entry =>
                         (entry_proposer entry,
                          EvidenceFallbackQC entry []))
                       (fallback_commit_vote_entries vote))
                    (Some []))
                 st_before_commit)
              as [commit_outputs commit_state] eqn:Hemit.
            inversion Hhandler; subst; clear Hhandler.
            rewrite update_slot_state_preserves_finalized_vectors in Hin.
            cbn in Hin.
            destruct Hin as [Hpv | Hin].
            {
              subst pv.
              right.
              cbn.
              auto.
            }
            {
              left.
              exact Hin.
            }
          }
          {
            inversion Hhandler; subst; clear Hhandler.
            left.
            exact Hin.
          }
        }
        {
          inversion Hhandler; subst; clear Hhandler.
          left.
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        left.
        exact Hin.
      }
    }
    {
      destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators cadence_validator_sign_fallback_entry
              cadence_validator_sign_commit_entries
              s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false));
        cbn in Hhandler.
      {
        destruct
          (emit_commit_outputs recover_proposals s
             (mkMetaBlock
                s
                (List.map
                   (fun entry =>
                     (entry_proposer entry, EvidenceFallbackQC entry []))
                   entries)
                (Some []))
             st)
          as [commit_outputs commit_state] eqn:Hemit.
        inversion Hhandler; subst; clear Hhandler.
        rewrite update_slot_state_preserves_finalized_vectors in Hin.
        cbn in Hin.
        destruct Hin as [Hpv | Hin].
        {
          subst pv.
          right.
          cbn.
          auto.
        }
        {
          left.
          exact Hin.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        left.
        exact Hin.
      }
    }
    {
      inversion Hhandler; subst; clear Hhandler.
      left.
      exact Hin.
    }
  Qed.

  Lemma cadence_combined_honest_net_handler_finalized_vectors_source
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (pv : @ProposalVector Validator Payload) :
    cadence_honest_net_handler
      validators network_delta
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      cadence_validator_sign_entry cadence_validator_sign_fallback_entry
      cadence_validator_sign_fallback_slot
      cadence_validator_sign_commit_entries
      valid_chunk_message valid_vote_message cadence_valid_fast_metablock
      cadence_valid_commit_vote cadence_valid_fast_commit_certificate
      valid_fallback_vote cadence_valid_mvba_input
      cadence_try_fast_metablock cadence_try_fast_commit_certificate
      cadence_try_fallback_metablock
      conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    In pv (mls_finalized_vectors (cls_chorus st')) ->
    In pv (mls_finalized_vectors (cls_chorus st)) \/
    In (COutputChorus (MOutputFinalized pv)) outputs.
  Proof.
    intros Hhandler Hin.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      match type of Hhandler with
      | context[if ?active_transfer then _ else _] =>
          destruct active_transfer eqn:Hactive_transfer;
          cbn beta iota zeta in Hhandler
      end.
      2: {
        inversion Hhandler; subst; clear Hhandler.
        left.
        exact Hin.
      }
      destruct
        (honest_net_handler
           validators network_delta
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fallback_decoded_root
           cadence_validator_sign_entry cadence_validator_sign_fallback_entry
           cadence_validator_sign_fallback_slot
           cadence_validator_sign_commit_entries
           valid_chunk_message valid_vote_message cadence_valid_fast_metablock
           cadence_valid_commit_vote cadence_valid_fast_commit_certificate
           valid_fallback_vote cadence_valid_mvba_input
           cadence_try_fast_metablock cadence_try_fast_commit_certificate
           cadence_try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (@cadence_finish_chorus_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCertT MvbaCert _
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof Hfinish as Hfinish_copy.
      inversion Hfinish; subst; clear Hfinish.
      simpl in Hin.
      destruct
        (cadence_honest_net_handler_finalized_vectors_source
           network_delta now me src chorus_msg (cls_chorus st)
           (st':=chorus')
           (outputs:=mcp_outputs) (sent:=mcp_sent)
           pv Hchorus Hin) as [Hold | Hout].
      {
        left.
        exact Hold.
      }
      {
        right.
        eapply cadence_finish_chorus_step_preserves_mcp_output.
        {
          exact Hout.
        }
        {
          exact Hfinish_copy.
        }
      }
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      left.
      exact Hin.
    }
  Qed.
End CadenceConcreteSafety.
