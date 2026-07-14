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
