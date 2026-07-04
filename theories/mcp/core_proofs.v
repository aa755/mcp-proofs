(**
  Basic proof facts for the MCP paper-level log model.

  This file proves algebraic facts about the definitions in [core.v]:
  extensional proposal-vector equality, log consistency, and append-only log
  extension.  These are deliberately independent of the executable protocol
  handlers, so later safety proofs can reuse them without depending on any
  particular network schedule or adversary model.
*)

From Stdlib Require Import Arith List Lia.
From stdpp Require Import base.
Require Import monad.proofs.consensus.mcp.core.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpCoreProofs.
  Context {Validator Payload : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.

  Lemma proposal_vectors_identical_refl
      (pv : ProposalVector Validator Payload) :
    proposal_vectors_identical pv pv.
  Proof.
    split; [reflexivity|].
    intros p _.
    reflexivity.
  Qed.

  Lemma strictly_increasing_slot_numbers_from_in_wf
      (previous : nat)
      (log : McpLog Validator Payload)
      (pv : ProposalVector Validator Payload) :
    strictly_increasing_slot_numbers_from previous log ->
    In pv log ->
    proposal_vector_wf pv.
  Proof.
    revert previous.
    induction log as [|head rest IH]; intros previous Hwf Hin.
    {
      contradiction.
    }
    {
      simpl in Hwf, Hin.
      destruct Hwf as [_Hslot [Hhead_wf Hrest_wf]].
      destruct Hin as [Heq | Hin].
      {
        subst head.
        exact Hhead_wf.
      }
      {
        eapply IH.
        {
          exact Hrest_wf.
        }
        {
          exact Hin.
        }
      }
    }
  Qed.

  Lemma log_wf_in_proposal_vector_wf
      (log : McpLog Validator Payload)
      (pv : ProposalVector Validator Payload) :
    log_wf log ->
    In pv log ->
    proposal_vector_wf pv.
  Proof.
    unfold log_wf.
    eapply strictly_increasing_slot_numbers_from_in_wf.
  Qed.

  Lemma log_contains_vector_in
      (log : McpLog Validator Payload)
      (pv : ProposalVector Validator Payload) :
    In pv log ->
    log_contains_vector pv log.
  Proof.
    induction log as [|head rest IH].
    {
      contradiction.
    }
    {
      simpl.
      intros [Heq | Hin].
      {
        subst head.
        left.
        apply proposal_vectors_identical_refl.
      }
      {
        right.
        apply IH.
        exact Hin.
      }
    }
  Qed.

  Lemma strictly_increasing_slot_numbers_from_contains_vector_wf
      (previous : nat)
      (log : McpLog Validator Payload)
      (pv : ProposalVector Validator Payload) :
    strictly_increasing_slot_numbers_from previous log ->
    log_contains_vector pv log ->
    exists pv',
      In pv' log /\
      proposal_vectors_identical pv pv' /\
      proposal_vector_wf pv'.
  Proof.
    revert previous.
    induction log as [|head rest IH]; intros previous Hwf Hcontains.
    {
      contradiction.
    }
    {
      simpl in Hwf, Hcontains.
      destruct Hwf as [_Hslot [Hhead_wf Hrest_wf]].
      destruct Hcontains as [Hcontains | Hcontains].
      {
        exists head.
        split.
        {
          left.
          reflexivity.
        }
        split.
        {
          exact Hcontains.
        }
        {
          exact Hhead_wf.
        }
      }
      {
        destruct (IH _ Hrest_wf Hcontains)
          as [pv' [Hin [Hidentical Hwf]]].
        exists pv'.
        split.
        {
          right.
          exact Hin.
        }
        split.
        {
          exact Hidentical.
        }
        {
          exact Hwf.
        }
      }
    }
  Qed.

  Lemma log_wf_contains_vector_wf
      (log : McpLog Validator Payload)
      (pv : ProposalVector Validator Payload) :
    log_wf log ->
    log_contains_vector pv log ->
    exists pv',
      In pv' log /\
      proposal_vectors_identical pv pv' /\
      proposal_vector_wf pv'.
  Proof.
    unfold log_wf.
    eapply strictly_increasing_slot_numbers_from_contains_vector_wf.
  Qed.

  Lemma proposal_vectors_identical_sym
      (left right : ProposalVector Validator Payload) :
    proposal_vectors_identical left right ->
    proposal_vectors_identical right left.
  Proof.
    intros [Hslot Hlookup].
    split; [symmetry; exact Hslot|].
    intros p Hp.
    symmetry.
    apply Hlookup.
    rewrite Hslot.
    exact Hp.
  Qed.

  Lemma proposal_vectors_identical_trans
      (left middle right : ProposalVector Validator Payload) :
    proposal_vectors_identical left middle ->
    proposal_vectors_identical middle right ->
    proposal_vectors_identical left right.
  Proof.
    intros [Hslot_lm Hlookup_lm] [Hslot_mr Hlookup_mr].
    split.
    { etransitivity; eauto. }
    intros p Hp.
    transitivity (proposal_vector_lookup middle p).
    { apply Hlookup_lm. exact Hp. }
    apply Hlookup_mr.
    rewrite <- Hslot_lm.
    exact Hp.
  Qed.

  Lemma logs_consistent_refl (log : McpLog Validator Payload) :
    logs_consistent log log.
  Proof.
    induction log as [|pv rest IH]; simpl; auto.
    split; [apply proposal_vectors_identical_refl|exact IH].
  Qed.

  Lemma logs_consistent_sym
      (left right : McpLog Validator Payload) :
    logs_consistent left right ->
    logs_consistent right left.
  Proof.
    revert right.
    induction left as [|pv_left left IH]; intros right H;
      destruct right as [|pv_right right]; simpl in *; auto.
    destruct H as [Hhead Htail].
    split.
    { apply proposal_vectors_identical_sym. exact Hhead. }
    apply IH.
    exact Htail.
  Qed.

  Lemma logs_consistent_trans_prefix
      (left middle right : McpLog Validator Payload) :
    logs_consistent left middle ->
    logs_consistent middle right ->
    length left <= length middle ->
    length middle <= length right ->
    logs_consistent left right.
  Proof.
    revert middle right.
    induction left as [|pv_left left IH];
      intros middle right Hlm Hmr Hlen_lm Hlen_mr; simpl; auto.
    destruct middle as [|pv_middle middle]; simpl in Hlen_lm; [lia|].
    destruct right as [|pv_right right]; simpl in Hlen_mr; [lia|].
    simpl in *.
    destruct Hlm as [Hlm_head Hlm_tail].
    destruct Hmr as [Hmr_head Hmr_tail].
    split.
    { eapply proposal_vectors_identical_trans; eauto. }
    eapply IH; eauto; lia.
  Qed.

  Lemma log_extends_refl (log : McpLog Validator Payload) :
    log_extends log log.
  Proof.
    split.
    { apply logs_consistent_refl. }
    lia.
  Qed.

  Lemma log_extends_trans
      (first second third : McpLog Validator Payload) :
    log_extends first second ->
    log_extends second third ->
    log_extends first third.
  Proof.
    intros [H12 Hlen12] [H23 Hlen23].
    split.
    { eapply logs_consistent_trans_prefix; eauto; lia. }
    lia.
  Qed.

  Lemma logs_consistent_app_right
      (prefix suffix : McpLog Validator Payload) :
    logs_consistent prefix (prefix ++ suffix).
  Proof.
    induction prefix as [|pv prefix IH]; simpl; auto.
    split; [apply proposal_vectors_identical_refl|exact IH].
  Qed.

  Lemma log_extends_app_right
      (prefix suffix : McpLog Validator Payload) :
    log_extends prefix (prefix ++ suffix).
  Proof.
    split.
    { apply logs_consistent_app_right. }
    rewrite List.length_app.
    lia.
  Qed.
End McpCoreProofs.
