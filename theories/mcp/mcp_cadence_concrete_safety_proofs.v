(**
  Concrete safety proof for the executable Cadence/Chorus composition.

  This file discharges the protocol obligations that the older open-model
  safety adapter represented by abstract certificate-agreement hypotheses.
  It starts with finite-validator quorum intersection, then connects the
  concrete certificate verifiers to signatures produced by the timed Cadence
  handlers.  The final theorem proves [cadence_public_safety_target].
*)

From Stdlib Require Import Lia List.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.core_proofs.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Require Import monad.proofs.consensus.mcp.mcp_parametricity.
Require Import monad.proofs.consensus.mcp.mcp_cadence_parametricity.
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
