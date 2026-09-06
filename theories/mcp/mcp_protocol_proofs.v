(**
  Local proof facts about the executable MCP/Cadence handlers.

  This file starts with the log-flushing code because that is the first
  protocol-level ingredient needed for safety: a handler may reveal additional
  completed proposal vectors, but it must not rewrite an already emitted log
  prefix.
*)

From Stdlib Require Import Arith List Lia.
From stdpp Require Import base decidable.
Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.core_proofs.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

#[local] Hint Unfold buffer_message_for_slot : core.

(* Split the new pending-recovery case before reusing the successful-output
   proof. [missing] must discharge the no-output, unchanged-state branch. *)
Ltac expose_finalization_recovery handler missing :=
  lazymatch type of handler with
  | context [finalize_retained_certificate _ _ _ _ _] =>
      unfold finalize_retained_certificate in handler;
      lazymatch type of handler with
      | context [match ?call with Some _ => _ | None => _ end] =>
          destruct call; [idtac | solve [missing]]
      end
  | _ => idtac
  end.

Ltac expose_finalization_recovery_goal missing :=
  lazymatch goal with
  | |- context [finalize_retained_certificate _ _ _ _ _] =>
      unfold finalize_retained_certificate;
      lazymatch goal with
      | |- context [match ?call with Some _ => _ | None => _ end] =>
          let Hrecovery := fresh "Hrecovery" in
          destruct call eqn:Hrecovery; [simpl | solve [simpl; missing]]
      end
  | _ => idtac
  end.

Section McpProtocolProofs.
  Context {Validator Payload : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.

  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let McpLogT : Type := McpLog Validator Payload.

  Definition log_uses_slots
      (slot_ok : Slot Validator -> Prop) (log : McpLogT) : Prop :=
    forall pv,
      In pv log ->
      slot_ok (pv_slot pv).

  Definition vectors_use_slots
      (slot_ok : Slot Validator -> Prop)
      (vectors : list ProposalVectorT) : Prop :=
    forall pv,
      In pv vectors ->
      slot_ok (pv_slot pv).

  Definition log_vectors_satisfy
      (P : ProposalVectorT -> Prop) (log : McpLogT) : Prop :=
    forall pv,
      In pv log ->
      P pv.

  Definition vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (vectors : list ProposalVectorT) : Prop :=
    forall pv,
      In pv vectors ->
      P pv.

  Definition skipped_between
      (lower upper : nat) (skipped : list nat) : Prop :=
    forall slot_no,
      lower < slot_no ->
      slot_no < upper ->
      slot_number_skipped slot_no skipped = true.

  Fixpoint log_slots_resolved_from
      (previous : nat) (log : McpLogT)
      (completed skipped : list nat) : Prop :=
    match log with
    | [] => True
    | pv :: rest =>
        skipped_between previous (slot_number (pv_slot pv)) skipped /\
        slot_number_completed
          (slot_number (pv_slot pv)) completed = true /\
        slot_number_skipped
          (slot_number (pv_slot pv)) skipped = false /\
        log_slots_resolved_from
          (slot_number (pv_slot pv)) rest completed skipped
    end.

  Definition log_slots_resolved
      (log : McpLogT) (completed skipped : list nat) : Prop :=
    log_slots_resolved_from 0 log completed skipped.

  Definition completed_slots_have_finalized_vectors
      (completed skipped : list nat)
      (finalized : list ProposalVectorT) : Prop :=
    forall slot_no,
      slot_number_completed slot_no completed = true ->
      slot_number_skipped slot_no skipped = false ->
      exists pv,
        finalized_vector_for_slot slot_no finalized = Some pv.

  Lemma flush_completed_log_from_appends
      (fuel next_slot : nat)
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) :
    exists suffix,
      flush_completed_log_from
        fuel next_slot completed skipped finalized log =
      log ++ suffix.
  Proof.
    revert next_slot log.
    induction fuel as [|fuel IH]; intros next_slot log; simpl.
    { exists [].
      rewrite List.app_nil_r.
      reflexivity. }
    destruct (slot_number_resolved next_slot completed skipped) eqn:Hresolved.
    { destruct (slot_number_skipped next_slot skipped) eqn:Hskipped.
      { apply IH. }
      destruct (finalized_vector_for_slot next_slot finalized) as [pv|]
        eqn:Hfinalized.
      { destruct (IH (S next_slot) (log ++ [pv])) as [suffix Hsuffix].
        exists (pv :: suffix).
        rewrite Hsuffix.
        rewrite <- List.app_assoc.
        reflexivity. }
      apply IH. }
    exists [].
    rewrite List.app_nil_r.
    reflexivity.
  Qed.

  Lemma flush_completed_log_from_extends
      (fuel next_slot : nat)
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) :
    log_extends log
      (flush_completed_log_from
         fuel next_slot completed skipped finalized log).
  Proof.
    destruct (flush_completed_log_from_appends
                fuel next_slot completed skipped finalized log)
      as [suffix Hflush].
    rewrite Hflush.
    apply log_extends_app_right.
  Qed.

  Lemma flush_completed_log_extends
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) :
    log_extends log
      (flush_completed_log completed skipped finalized log).
  Proof.
    unfold flush_completed_log.
    apply flush_completed_log_from_extends.
  Qed.

  Lemma flush_completed_log_from_unresolved_next
      (fuel next_slot : nat)
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) :
    slot_number_resolved next_slot completed skipped = false ->
    flush_completed_log_from
      fuel next_slot completed skipped finalized log = log.
  Proof.
    destruct fuel as [|fuel]; simpl.
    {
      reflexivity.
    }
    {
      intros Hunresolved.
      rewrite Hunresolved.
      reflexivity.
    }
  Qed.

  Lemma flush_completed_log_unresolved_next
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) :
    slot_number_resolved
      (S (last_log_slot_number log)) completed skipped = false ->
    flush_completed_log completed skipped finalized log = log.
  Proof.
    unfold flush_completed_log.
    apply flush_completed_log_from_unresolved_next.
  Qed.

  Fixpoint log_last_slot_number_from
      (previous : nat) (log : McpLogT) : nat :=
    match log with
    | [] => previous
    | pv :: rest =>
        log_last_slot_number_from
          (slot_number (pv_slot pv)) rest
    end.

  Lemma log_last_slot_number_from_app_one
      (previous : nat) (log : McpLogT) (pv : ProposalVectorT) :
    log_last_slot_number_from previous (log ++ [pv]) =
    slot_number (pv_slot pv).
  Proof.
    revert previous.
    induction log as [|pv_head log IH]; intros previous; simpl.
    { reflexivity. }
    apply IH.
  Qed.

  Lemma log_last_slot_number_from_0_eq_last_log_slot_number
      (log : McpLogT) :
    log_last_slot_number_from 0 log = last_log_slot_number log.
  Proof.
    apply List.rev_ind with (l := log).
    { reflexivity. }
    intros prefix pv IH.
    rewrite log_last_slot_number_from_app_one.
    unfold last_log_slot_number.
    rewrite List.rev_app_distr.
    simpl.
    reflexivity.
  Qed.

  Lemma skipped_between_empty
      (slot_no : nat) (skipped : list nat) :
    skipped_between slot_no (S slot_no) skipped.
  Proof.
    unfold skipped_between.
    intros n Hlower Hupper.
    lia.
  Qed.

  Lemma skipped_between_step
      (lower next_slot : nat) (skipped : list nat) :
    skipped_between lower next_slot skipped ->
    slot_number_skipped next_slot skipped = true ->
    skipped_between lower (S next_slot) skipped.
  Proof.
    unfold skipped_between.
    intros Hbetween Hskipped n Hlower Hupper.
    destruct (Nat.eq_dec n next_slot) as [Heq | Hneq].
    { subst n.
      exact Hskipped. }
    apply Hbetween; [exact Hlower|lia].
  Qed.

  Lemma strictly_increasing_slot_numbers_from_app_one
      (previous : nat) (log : McpLogT) (pv : ProposalVectorT) :
    strictly_increasing_slot_numbers_from previous log ->
    log_last_slot_number_from previous log <
      slot_number (pv_slot pv) ->
    proposal_vector_wf pv ->
    strictly_increasing_slot_numbers_from previous (log ++ [pv]).
  Proof.
    revert previous.
    induction log as [|pv_head log IH]; intros previous Hwf Hlast Hpv_wf;
      simpl in *.
    {
      split; [exact Hlast|].
      split; [exact Hpv_wf|exact I].
    }
    {
      destruct Hwf as [Hprev [Hhead_wf Htail_wf]].
      split; [exact Hprev|].
      split; [exact Hhead_wf|].
      eapply IH; eauto.
    }
  Qed.

  Lemma log_uses_slots_app_one
      (slot_ok : Slot Validator -> Prop)
      (log : McpLogT) (pv : ProposalVectorT) :
    log_uses_slots slot_ok log ->
    slot_ok (pv_slot pv) ->
    log_uses_slots slot_ok (log ++ [pv]).
  Proof.
    unfold log_uses_slots.
    intros Hlog Hpv pv' Hin.
    apply List.in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    {
      apply Hlog.
      exact Hin.
    }
    {
      simpl in Hin.
      destruct Hin as [Heq | []].
      subst pv'.
      exact Hpv.
    }
  Qed.

  Lemma log_vectors_satisfy_app_one
      (P : ProposalVectorT -> Prop)
      (log : McpLogT) (pv : ProposalVectorT) :
    log_vectors_satisfy P log ->
    P pv ->
    log_vectors_satisfy P (log ++ [pv]).
  Proof.
    unfold log_vectors_satisfy.
    intros Hlog Hpv pv' Hin.
    apply List.in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    { exact (Hlog pv' Hin). }
    simpl in Hin.
    destruct Hin as [Heq | []].
    subst pv'.
    exact Hpv.
  Qed.

  Lemma log_wf_app_one
      (log : McpLogT) (pv : ProposalVectorT) :
    log_wf log ->
    last_log_slot_number log < slot_number (pv_slot pv) ->
    proposal_vector_wf pv ->
    log_wf (log ++ [pv]).
  Proof.
    unfold log_wf.
    intros Hwf Hlast Hpv_wf.
    eapply strictly_increasing_slot_numbers_from_app_one; eauto.
    rewrite log_last_slot_number_from_0_eq_last_log_slot_number.
    exact Hlast.
  Qed.

  Lemma log_slots_resolved_from_app_one
      (previous : nat) (log : McpLogT) (pv : ProposalVectorT)
      (completed skipped : list nat) :
    log_slots_resolved_from previous log completed skipped ->
    skipped_between
      (log_last_slot_number_from previous log)
      (slot_number (pv_slot pv)) skipped ->
    slot_number_completed (slot_number (pv_slot pv)) completed = true ->
    slot_number_skipped (slot_number (pv_slot pv)) skipped = false ->
    log_slots_resolved_from
      previous (log ++ [pv]) completed skipped.
  Proof.
    revert previous.
    induction log as [|pv_head log IH]; intros previous Hlog Hbetween
      Hcompleted Hskipped; simpl in *.
    {
      repeat split; try assumption.
    }
    {
      destruct Hlog as [Hhead_between [Hhead_completed
        [Hhead_skipped Htail]]].
      repeat split; try assumption.
      apply IH; assumption.
    }
  Qed.

  Lemma finalized_vector_for_slot_some
      (slot_no : nat) (finalized : list ProposalVectorT)
      (pv : ProposalVectorT) :
    finalized_vector_for_slot slot_no finalized = Some pv ->
    In pv finalized /\ slot_number (pv_slot pv) = slot_no.
  Proof.
    induction finalized as [|pv_head finalized IH]; simpl.
    { discriminate. }
    case_bool_decide; subst.
    {
      intros Hsome.
      inversion Hsome; subst; clear Hsome.
      split; [left; reflexivity|reflexivity].
    }
    {
      intros Hsome.
      destruct (IH Hsome) as [Hin Hslot].
      split; [right; exact Hin|exact Hslot].
    }
  Qed.

  Lemma finalized_vector_for_slot_satisfy
      (P : ProposalVectorT -> Prop)
      (slot_no : nat) (finalized : list ProposalVectorT)
      (pv : ProposalVectorT) :
    vectors_satisfy P finalized ->
    finalized_vector_for_slot slot_no finalized = Some pv ->
    P pv.
  Proof.
    intros Hfinalized Hfound.
    apply Hfinalized.
    apply (proj1 (finalized_vector_for_slot_some _ _ Hfound)).
  Qed.

  Lemma resolved_not_skipped_completed
      (slot_no : nat) (completed skipped : list nat) :
    slot_number_resolved slot_no completed skipped = true ->
    slot_number_skipped slot_no skipped = false ->
    slot_number_completed slot_no completed = true.
  Proof.
    unfold slot_number_resolved.
    intros Hresolved Hskipped.
    rewrite Hskipped in Hresolved.
    rewrite Bool.orb_false_r in Hresolved.
    exact Hresolved.
  Qed.

  Lemma flush_completed_log_from_slots_resolved
      (previous fuel next_slot : nat)
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) :
    log_slots_resolved_from previous log completed skipped ->
    skipped_between
      (log_last_slot_number_from previous log) next_slot skipped ->
    completed_slots_have_finalized_vectors completed skipped finalized ->
    log_slots_resolved_from previous
      (flush_completed_log_from
         fuel next_slot completed skipped finalized log)
      completed skipped.
  Proof.
    revert next_slot log.
    induction fuel as [|fuel IH]; intros next_slot log Hlog Hbetween
      Hcompleted_finalized; simpl.
    { exact Hlog. }
    destruct (slot_number_resolved next_slot completed skipped)
      eqn:Hresolved.
    {
      destruct (slot_number_skipped next_slot skipped) eqn:Hskipped.
      {
        apply IH; [exact Hlog| |exact Hcompleted_finalized].
        apply skipped_between_step; assumption.
      }
      pose proof
        (resolved_not_skipped_completed
           next_slot completed skipped Hresolved Hskipped)
        as Hcompleted.
      destruct
        (Hcompleted_finalized next_slot Hcompleted Hskipped)
        as [pv Hfound].
      rewrite Hfound.
      apply IH.
      {
        pose proof
          (finalized_vector_for_slot_some _ _ Hfound)
          as [_ Hpv_slot].
        apply log_slots_resolved_from_app_one.
        { exact Hlog. }
        { rewrite Hpv_slot.
          exact Hbetween. }
        { rewrite Hpv_slot.
          exact Hcompleted. }
        { rewrite Hpv_slot.
          exact Hskipped. }
      }
      {
        rewrite log_last_slot_number_from_app_one.
        pose proof
          (finalized_vector_for_slot_some _ _ Hfound)
          as [_ Hpv_slot].
        rewrite Hpv_slot.
        apply skipped_between_empty.
      }
      exact Hcompleted_finalized.
    }
    exact Hlog.
  Qed.

  Lemma flush_completed_log_slots_resolved
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) :
    log_slots_resolved log completed skipped ->
    completed_slots_have_finalized_vectors completed skipped finalized ->
    log_slots_resolved
      (flush_completed_log completed skipped finalized log)
      completed skipped.
  Proof.
    unfold flush_completed_log, log_slots_resolved.
    intros Hlog Hcompleted_finalized.
    eapply flush_completed_log_from_slots_resolved; eauto.
    rewrite log_last_slot_number_from_0_eq_last_log_slot_number.
    apply skipped_between_empty.
  Qed.

  Lemma flush_completed_log_from_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (fuel next_slot : nat)
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) :
    log_vectors_satisfy P log ->
    vectors_satisfy P finalized ->
    log_vectors_satisfy P
      (flush_completed_log_from
         fuel next_slot completed skipped finalized log).
  Proof.
    revert next_slot log.
    induction fuel as [|fuel IH]; intros next_slot log Hlog Hfinalized.
    { exact Hlog. }
    simpl.
    destruct (slot_number_resolved next_slot completed skipped).
    {
      destruct (slot_number_skipped next_slot skipped).
      { apply IH; assumption. }
      destruct (finalized_vector_for_slot next_slot finalized) as [pv|]
        eqn:Hfound.
      {
        apply IH.
        {
          apply log_vectors_satisfy_app_one.
          { exact Hlog. }
          eapply finalized_vector_for_slot_satisfy; eauto.
        }
        { exact Hfinalized. }
      }
      apply IH; assumption.
    }
    exact Hlog.
  Qed.

  Lemma flush_completed_log_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) :
    log_vectors_satisfy P log ->
    vectors_satisfy P finalized ->
    log_vectors_satisfy P
      (flush_completed_log completed skipped finalized log).
  Proof.
    unfold flush_completed_log.
    apply flush_completed_log_from_vectors_satisfy.
  Qed.

  Lemma flush_completed_log_from_uses_slots
      (slot_ok : Slot Validator -> Prop)
      (fuel next_slot : nat)
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) :
    log_uses_slots slot_ok log ->
    vectors_use_slots slot_ok finalized ->
    log_uses_slots slot_ok
      (flush_completed_log_from
         fuel next_slot completed skipped finalized log).
  Proof.
    revert next_slot log.
    induction fuel as [|fuel IH]; intros next_slot log Hlog Hfinalized.
    { exact Hlog. }
    simpl.
    destruct (slot_number_resolved next_slot completed skipped).
    {
      destruct (slot_number_skipped next_slot skipped).
      { apply IH; assumption. }
      destruct (finalized_vector_for_slot next_slot finalized) as [pv|]
        eqn:Hfound.
      {
        apply IH.
        {
          apply log_uses_slots_app_one.
          { exact Hlog. }
          apply Hfinalized.
          apply (proj1 (finalized_vector_for_slot_some _ _ Hfound)).
        }
        { exact Hfinalized. }
      }
      apply IH; assumption.
    }
    exact Hlog.
  Qed.

  Lemma flush_completed_log_uses_slots
      (slot_ok : Slot Validator -> Prop)
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) :
    log_uses_slots slot_ok log ->
    vectors_use_slots slot_ok finalized ->
    log_uses_slots slot_ok
      (flush_completed_log completed skipped finalized log).
  Proof.
    unfold flush_completed_log.
    apply flush_completed_log_from_uses_slots.
  Qed.

  Lemma flush_completed_log_from_wf
      (fuel next_slot : nat)
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) :
    log_wf log ->
    log_last_slot_number_from 0 log < next_slot ->
    (forall pv,
      In pv finalized ->
      proposal_vector_wf pv) ->
    log_wf
      (flush_completed_log_from
         fuel next_slot completed skipped finalized log).
  Proof.
    revert next_slot log.
    induction fuel as [|fuel IH]; intros next_slot log Hlog Hlast Hfinalized.
    { exact Hlog. }
    simpl.
    destruct (slot_number_resolved next_slot completed skipped).
    {
      destruct (slot_number_skipped next_slot skipped).
      {
        eapply IH; eauto; lia.
      }
      destruct (finalized_vector_for_slot next_slot finalized) as [pv|]
        eqn:Hfound.
      {
        destruct
          (finalized_vector_for_slot_some
             next_slot finalized (pv:=pv) Hfound)
          as [Hin Hslot].
        eapply IH.
        {
          apply log_wf_app_one.
          { exact Hlog. }
          {
            rewrite Hslot.
            rewrite <- log_last_slot_number_from_0_eq_last_log_slot_number.
            exact Hlast.
          }
          { apply Hfinalized. exact Hin. }
        }
        {
          rewrite log_last_slot_number_from_app_one.
          rewrite Hslot.
          lia.
        }
        {
          exact Hfinalized.
        }
      }
      eapply IH; eauto; lia.
    }
    exact Hlog.
  Qed.

  Lemma flush_completed_log_wf
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) :
    log_wf log ->
    (forall pv,
      In pv finalized ->
      proposal_vector_wf pv) ->
    log_wf (flush_completed_log completed skipped finalized log).
  Proof.
    intros Hlog Hfinalized.
    unfold flush_completed_log.
    eapply flush_completed_log_from_wf; eauto.
    rewrite log_last_slot_number_from_0_eq_last_log_slot_number.
    lia.
  Qed.
End McpProtocolProofs.

Section McpLocalStateProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.

  Let SlotT : Type := Slot Validator.
  Let ProposalT : Type := Proposal Validator Payload.
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let McpLogT : Type := McpLog Validator Payload.
  Let McpSlotStateT : Type :=
    @McpSlotState Validator Root Chunk MerkleProof Share Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.

  Definition finalized_vectors_wf (st : McpLocalStateT) : Prop :=
    forall pv,
      In pv (mls_finalized_vectors st) ->
      proposal_vector_wf pv.

  Definition finalized_vectors_use_slots
      (slot_ok : SlotT -> Prop) (st : McpLocalStateT) : Prop :=
    vectors_use_slots slot_ok (mls_finalized_vectors st).

  Definition mcp_local_state_wf (st : McpLocalStateT) : Prop :=
    log_wf (mls_log st) /\ finalized_vectors_wf st.

  Definition mcp_local_state_uses_slots
      (slot_ok : SlotT -> Prop) (st : McpLocalStateT) : Prop :=
    log_uses_slots slot_ok (mls_log st) /\
    finalized_vectors_use_slots slot_ok st.

  Definition mcp_local_state_vectors_satisfy
      (P : ProposalVectorT -> Prop) (st : McpLocalStateT) : Prop :=
    log_vectors_satisfy P (mls_log st) /\
    vectors_satisfy P (mls_finalized_vectors st).

  Definition finalized_vectors_cover_completed
      (st : McpLocalStateT) : Prop :=
    completed_slots_have_finalized_vectors
      (mls_completed_slots st) (mls_skipped_slots st)
      (mls_finalized_vectors st).

  Definition mcp_local_state_log_slots_resolved
      (st : McpLocalStateT) : Prop :=
    log_slots_resolved
      (mls_log st) (mls_completed_slots st)
      (mls_skipped_slots st).

  Definition mcp_local_state_log_resolution_wf
      (st : McpLocalStateT) : Prop :=
    mcp_local_state_log_slots_resolved st /\
    finalized_vectors_cover_completed st.

  Lemma remember_finalization_certificate_preserves_log
      (cert :
        @RetainedFinalizationCertificate
          Validator Root Share Sig FastCommitCert)
      (st : McpLocalStateT) :
    mls_log (remember_finalization_certificate cert st) = mls_log st.
  Proof.
    reflexivity.
  Qed.

  Lemma remember_finalization_certificate_preserves_finalized_vectors
      (cert :
        @RetainedFinalizationCertificate
          Validator Root Share Sig FastCommitCert)
      (st : McpLocalStateT) :
    mls_finalized_vectors (remember_finalization_certificate cert st) =
    mls_finalized_vectors st.
  Proof.
    reflexivity.
  Qed.

  Lemma log_slots_resolved_from_completed_cons
      (previous : nat) (log : McpLogT)
      (slot_no : nat) (completed skipped : list nat) :
    log_slots_resolved_from previous log completed skipped ->
    log_slots_resolved_from previous log (slot_no :: completed) skipped.
  Proof.
    revert previous.
    induction log as [|pv log IH]; intros previous Hlog; simpl in *.
    { exact I. }
    destruct Hlog as [Hbetween [Hcompleted [Hskipped Htail]]].
    repeat split; try assumption.
    {
      simpl.
      destruct
        (bool_decide
           (slot_number (pv_slot pv) = slot_no)) eqn:Heq.
      {
        apply bool_decide_eq_true_1 in Heq.
        subst slot_no.
        simpl.
        rewrite bool_decide_eq_true_2 by reflexivity.
        reflexivity.
      }
      rewrite Hcompleted.
      destruct
        (bool_decide
           (slot_no = slot_number (pv_slot pv)));
        reflexivity.
    }
    apply IH.
    exact Htail.
  Qed.

  Lemma log_slots_resolved_completed_cons
      (log : McpLogT)
      (slot_no : nat) (completed skipped : list nat) :
    log_slots_resolved log completed skipped ->
    log_slots_resolved log (slot_no :: completed) skipped.
  Proof.
    apply log_slots_resolved_from_completed_cons.
  Qed.

  Lemma completed_slots_have_finalized_vectors_cons
      (slot_no : nat) (pv : ProposalVectorT)
      (completed skipped : list nat)
      (finalized : list ProposalVectorT) :
    slot_number (pv_slot pv) = slot_no ->
    completed_slots_have_finalized_vectors completed skipped finalized ->
    completed_slots_have_finalized_vectors
      (slot_no :: completed) skipped (pv :: finalized).
  Proof.
    unfold completed_slots_have_finalized_vectors.
    intros Hpv_slot Hcover n Hcompleted Hskipped.
    simpl in Hcompleted.
    destruct (bool_decide (n = slot_no)) eqn:Heq.
    {
      apply bool_decide_eq_true_1 in Heq.
      subst n.
      exists pv.
      simpl.
      rewrite bool_decide_eq_true_2 by exact Hpv_slot.
      reflexivity.
    }
    {
      simpl.
      destruct (bool_decide (slot_number (pv_slot pv) = n))
        eqn:Hpv_head.
      {
        exists pv.
        reflexivity.
      }
      apply bool_decide_eq_false_1 in Heq.
      rewrite bool_decide_eq_false_2 in Hcompleted by congruence.
      simpl in Hcompleted.
      apply Hcover; assumption.
    }
  Qed.

  Lemma slot_number_skipped_app_true_r
      (slot_no : nat) (new_skipped skipped : list nat) :
    slot_number_skipped slot_no skipped = true ->
    slot_number_skipped slot_no (new_skipped ++ skipped) = true.
  Proof.
    unfold slot_number_skipped.
    rewrite List.existsb_app.
    intros Hskipped.
    rewrite Hskipped.
    apply Bool.orb_true_r.
  Qed.

  Lemma slot_number_skipped_app_true_l
      (slot_no : nat) (new_skipped skipped : list nat) :
    slot_number_skipped slot_no new_skipped = true ->
    slot_number_skipped slot_no (new_skipped ++ skipped) = true.
  Proof.
    unfold slot_number_skipped.
    rewrite List.existsb_app.
    intros Hskipped.
    rewrite Hskipped.
    reflexivity.
  Qed.

  Lemma slot_number_skipped_app_false
      (slot_no : nat) (new_skipped skipped : list nat) :
    slot_number_skipped slot_no new_skipped = false ->
    slot_number_skipped slot_no skipped = false ->
    slot_number_skipped slot_no (new_skipped ++ skipped) = false.
  Proof.
    unfold slot_number_skipped.
    rewrite List.existsb_app.
    intros Hnew Hskipped.
    rewrite Hnew, Hskipped.
    reflexivity.
  Qed.

  Lemma skipped_between_app_r
      (previous current : nat) (new_skipped skipped : list nat) :
    skipped_between previous current skipped ->
    skipped_between previous current (new_skipped ++ skipped).
  Proof.
    unfold skipped_between.
    intros Hbetween slot_no Hlower Hupper.
    apply slot_number_skipped_app_true_r.
    apply Hbetween; assumption.
  Qed.

  Lemma completed_slots_have_finalized_vectors_skipped_app
      (new_skipped completed skipped : list nat)
      (finalized : list ProposalVectorT) :
    completed_slots_have_finalized_vectors completed skipped finalized ->
    completed_slots_have_finalized_vectors
      completed (new_skipped ++ skipped) finalized.
  Proof.
    unfold completed_slots_have_finalized_vectors.
    intros Hcover slot_no Hcompleted Hskipped_app.
    apply Hcover.
    { exact Hcompleted. }
    {
      unfold slot_number_skipped in Hskipped_app |- *.
      rewrite List.existsb_app in Hskipped_app.
      apply Bool.orb_false_iff in Hskipped_app as [_ Hskipped].
      exact Hskipped.
    }
  Qed.

  Lemma slot_number_skipped_false_of_completed_excluded
      (slot_no : nat) (skipped completed : list nat) :
    (forall n,
      In n skipped ->
      slot_number_completed n completed = false) ->
    slot_number_completed slot_no completed = true ->
    slot_number_skipped slot_no skipped = false.
  Proof.
    intros Hexcluded Hcompleted.
    destruct (slot_number_skipped slot_no skipped) eqn:Hskipped.
    {
      unfold slot_number_skipped in Hskipped.
      apply List.existsb_exists in Hskipped.
      destruct Hskipped as [n [Hin Heq]].
      apply bool_decide_eq_true_1 in Heq.
      subst n.
      pose proof (Hexcluded slot_no Hin) as Hexcluded_slot.
      rewrite Hcompleted in Hexcluded_slot.
      discriminate.
    }
    reflexivity.
  Qed.

  Lemma log_slots_resolved_from_skipped_app
      (new_skipped completed skipped : list nat)
      (previous : nat) (log : McpLogT) :
    (forall slot_no,
      slot_number_completed slot_no completed = true ->
      slot_number_skipped slot_no new_skipped = false) ->
    log_slots_resolved_from previous log completed skipped ->
    log_slots_resolved_from previous log completed (new_skipped ++ skipped).
  Proof.
    revert previous.
    induction log as [|pv log IH]; intros previous Hnew Hlog; simpl in *.
    { exact I. }
    destruct Hlog as [Hbetween [Hcompleted [Hskipped Htail]]].
    split.
    { apply skipped_between_app_r.
      exact Hbetween. }
    split.
    { exact Hcompleted. }
    split.
    {
      apply slot_number_skipped_app_false.
      { apply Hnew.
        exact Hcompleted. }
      exact Hskipped.
    }
    apply IH.
    { exact Hnew. }
    exact Htail.
  Qed.

  Lemma log_slots_resolved_skipped_app
      (new_skipped completed skipped : list nat)
      (log : McpLogT) :
    (forall slot_no,
      slot_number_completed slot_no completed = true ->
      slot_number_skipped slot_no new_skipped = false) ->
    log_slots_resolved log completed skipped ->
    log_slots_resolved log completed (new_skipped ++ skipped).
  Proof.
    unfold log_slots_resolved.
    apply log_slots_resolved_from_skipped_app.
  Qed.

  Lemma implicit_skipped_numbers_from_not_completed
      (fuel next_slot upper_slot : nat)
      (opened : list SlotT) (completed : list nat)
      (slot_no : nat) :
    In slot_no
      (implicit_skipped_numbers_from
         fuel next_slot upper_slot opened completed) ->
    slot_number_completed slot_no completed = false.
  Proof.
    revert next_slot.
    induction fuel as [|fuel IH]; intros next_slot Hin; simpl in Hin.
    { contradiction. }
    destruct (bool_decide (next_slot < upper_slot)) eqn:Hlt.
    { destruct
      (slot_number_opened next_slot opened ||
       slot_number_completed next_slot completed) eqn:Hresolved.
      { apply (IH (S next_slot)).
        exact Hin. }
      destruct Hin as [Hin | Hin].
      {
        subst slot_no.
        apply Bool.orb_false_iff in Hresolved as [_ Hcompleted].
        exact Hcompleted.
      }
      apply (IH (S next_slot)).
      exact Hin. }
    contradiction.
  Qed.

  Lemma implicit_skipped_numbers_not_completed
      (opened_slot : SlotT)
      (opened : list SlotT) (completed : list nat)
      (slot_no : nat) :
    In slot_no
      (implicit_skipped_numbers opened_slot opened completed) ->
    slot_number_completed slot_no completed = false.
  Proof.
    unfold implicit_skipped_numbers.
    apply implicit_skipped_numbers_from_not_completed.
  Qed.

  Lemma implicit_skipped_numbers_from_lt
      (fuel next_slot upper_slot : nat)
      (opened : list SlotT) (completed : list nat)
      (slot_no : nat) :
    In slot_no
      (implicit_skipped_numbers_from
         fuel next_slot upper_slot opened completed) ->
    slot_no < upper_slot.
  Proof.
    revert next_slot.
    induction fuel as [|fuel IH]; intros next_slot Hin; simpl in Hin.
    { contradiction. }
    destruct (bool_decide (next_slot < upper_slot)) eqn:Hlt.
    {
      apply bool_decide_eq_true_1 in Hlt.
      destruct
        (slot_number_opened next_slot opened ||
         slot_number_completed next_slot completed) eqn:Hresolved.
      {
        apply (IH (S next_slot)).
        exact Hin.
      }
      destruct Hin as [Hin | Hin].
      {
        subst slot_no.
        exact Hlt.
      }
      apply (IH (S next_slot)).
      exact Hin.
    }
    contradiction.
  Qed.

  Lemma implicit_skipped_numbers_lt
      (opened_slot : SlotT)
      (opened : list SlotT) (completed : list nat)
      (slot_no : nat) :
    In slot_no
      (implicit_skipped_numbers opened_slot opened completed) ->
    slot_no < slot_number opened_slot.
  Proof.
    unfold implicit_skipped_numbers.
    apply implicit_skipped_numbers_from_lt.
  Qed.

  Lemma implicit_skipped_numbers_from_not_opened
      (fuel next_slot upper_slot : nat)
      (opened : list SlotT) (completed : list nat)
      (slot_no : nat) :
    In slot_no
      (implicit_skipped_numbers_from
         fuel next_slot upper_slot opened completed) ->
    slot_number_opened slot_no opened = false.
  Proof.
    revert next_slot.
    induction fuel as [|fuel IH]; intros next_slot Hin; simpl in Hin.
    { contradiction. }
    destruct (bool_decide (next_slot < upper_slot)) eqn:Hlt.
    {
      destruct
        (slot_number_opened next_slot opened ||
         slot_number_completed next_slot completed) eqn:Hresolved.
      {
        apply (IH (S next_slot)).
        exact Hin.
      }
      destruct Hin as [Hin | Hin].
      {
        subst slot_no.
        apply Bool.orb_false_iff in Hresolved as [Hopened _].
        exact Hopened.
      }
      apply (IH (S next_slot)).
      exact Hin.
    }
    contradiction.
  Qed.

  Lemma implicit_skipped_numbers_not_opened
      (opened_slot : SlotT)
      (opened : list SlotT) (completed : list nat)
      (slot_no : nat) :
    In slot_no
      (implicit_skipped_numbers opened_slot opened completed) ->
    slot_number_opened slot_no opened = false.
  Proof.
    unfold implicit_skipped_numbers.
    apply implicit_skipped_numbers_from_not_opened.
  Qed.

  Lemma implicit_skipped_numbers_from_contains
      (fuel next_slot upper_slot : nat)
      (opened : list SlotT) (completed : list nat)
      (slot_no : nat) :
    next_slot <= slot_no ->
    slot_no < upper_slot ->
    slot_no < next_slot + fuel ->
    slot_number_opened slot_no opened = false ->
    slot_number_completed slot_no completed = false ->
    In slot_no
      (implicit_skipped_numbers_from
         fuel next_slot upper_slot opened completed).
  Proof.
    revert next_slot slot_no.
    induction fuel as [|fuel IH]; intros next_slot slot_no Hge Hlt Hfuel
      Hnot_opened Hnot_completed; simpl in *.
    {
      lia.
    }
    rewrite bool_decide_eq_true_2 by lia.
    destruct
      (slot_number_opened next_slot opened ||
       slot_number_completed next_slot completed) eqn:Hresolved.
    {
      destruct (Nat.eq_dec slot_no next_slot) as [Heq | Hneq].
      {
        subst slot_no.
        rewrite Hnot_opened, Hnot_completed in Hresolved.
        discriminate.
      }
      apply IH; try exact Hnot_opened; try exact Hnot_completed; lia.
    }
    destruct (Nat.eq_dec slot_no next_slot) as [Heq | Hneq].
    {
      subst slot_no.
      left.
      reflexivity.
    }
    right.
    apply IH; try exact Hnot_opened; try exact Hnot_completed; lia.
  Qed.

  Lemma implicit_skipped_numbers_contains
      (opened_slot : SlotT)
      (opened : list SlotT) (completed : list nat)
      (slot_no : nat) :
    1 <= slot_no ->
    slot_no < slot_number opened_slot ->
    slot_number_opened slot_no opened = false ->
    slot_number_completed slot_no completed = false ->
    In slot_no
      (implicit_skipped_numbers opened_slot opened completed).
  Proof.
    unfold implicit_skipped_numbers.
    intros Hlower Hupper Hnot_opened Hnot_completed.
    eapply implicit_skipped_numbers_from_contains.
    { exact Hlower. }
    { exact Hupper. }
    { lia. }
    { exact Hnot_opened. }
    { exact Hnot_completed. }
  Qed.

  Lemma slot_number_opened_cons_true
      (s : SlotT) (opened : list SlotT) :
    slot_number_opened (slot_number s) (s :: opened) = true.
  Proof.
    unfold slot_number_opened.
    simpl.
    rewrite bool_decide_eq_true_2 by reflexivity.
    reflexivity.
  Qed.

  Lemma slot_number_skipped_app_true_inv
      (slot_no : nat) (left right : list nat) :
    slot_number_skipped slot_no (left ++ right) = true ->
    slot_number_skipped slot_no left = true \/
    slot_number_skipped slot_no right = true.
  Proof.
    unfold slot_number_skipped.
    rewrite List.existsb_app.
    intros Hskipped.
    apply Bool.orb_true_iff in Hskipped.
    exact Hskipped.
  Qed.

  Lemma slot_number_skipped_true_in
      (slot_no : nat) (skipped : list nat) :
    slot_number_skipped slot_no skipped = true ->
    In slot_no skipped.
  Proof.
    unfold slot_number_skipped.
    intros Hskipped.
    apply List.existsb_exists in Hskipped.
    destruct Hskipped as [n [Hin Heq]].
    apply bool_decide_eq_true_1 in Heq.
    subst n.
    exact Hin.
  Qed.

  Lemma slot_number_completed_cons_true
      (slot_no : nat) (completed : list nat) :
    slot_number_completed slot_no (slot_no :: completed) = true.
  Proof.
    unfold slot_number_completed.
    simpl.
    rewrite bool_decide_eq_true_2 by reflexivity.
    reflexivity.
  Qed.

  Lemma slot_number_completed_cons_inv slot_no head completed :
    slot_number_completed slot_no (head :: completed) = true ->
    head = slot_no \/ slot_number_completed slot_no completed = true.
  Proof.
    unfold slot_number_completed.
    simpl.
    case_bool_decide; simpl.
    {
      intros _.
      left.
      assumption.
    }
    {
      intros Hcompleted.
      right.
      exact Hcompleted.
    }
  Qed.

  Lemma finalization_certificate_for_slot
      (s : SlotT)
      (certificates :
        list
          (@RetainedFinalizationCertificate
             Validator Root Share Sig FastCommitCert))
      (cert :
        @RetainedFinalizationCertificate
          Validator Root Share Sig FastCommitCert) :
    finalization_certificate_for s certificates = Some cert ->
    retained_finalization_slot cert = s.
  Proof.
    induction certificates as [|head rest IH]; simpl.
    { discriminate. }
    case_bool_decide.
    { intros Hlookup.
      inversion Hlookup; subst cert.
      assumption. }
    apply IH.
  Qed.

  Lemma slot_number_opened_cons_inv
      (slot_no : nat) (head : SlotT) (opened : list SlotT) :
    slot_number_opened slot_no (head :: opened) = true ->
    slot_number head = slot_no \/
    slot_number_opened slot_no opened = true.
  Proof.
    unfold slot_number_opened.
    simpl.
    case_bool_decide.
    {
      intros _.
      left.
      assumption.
    }
    {
      intros Hopened.
      right.
      exact Hopened.
    }
  Qed.

  Lemma slot_opened_true_in (s : SlotT) (st : McpLocalStateT) :
    slot_opened s st = true ->
    In s (mls_open_slots st).
  Proof.
    unfold slot_opened.
    intros Hopened.
    apply List.existsb_exists in Hopened.
    destruct Hopened as [s' [Hin Heq]].
    apply bool_decide_eq_true_1 in Heq.
    subst s'.
    exact Hin.
  Qed.

  Lemma active_participating_opened
      (s : SlotT) (st : McpLocalStateT) :
    active_participating s st = true ->
    In s (mls_open_slots st).
  Proof.
    unfold active_participating.
    destruct (slot_opened s st) eqn:Hopened.
    {
      intros _.
      exact (slot_opened_true_in s st Hopened).
    }
    {
      simpl.
      discriminate.
    }
  Qed.

  Lemma slot_number_opened_in
      (slot_no : nat) (s : SlotT) (opened : list SlotT) :
    slot_number s = slot_no ->
    In s opened ->
    slot_number_opened slot_no opened = true.
  Proof.
    intros Hslot Hin.
    induction opened as [|head rest IH].
    {
      contradiction.
    }
    {
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      {
        subst head.
        unfold slot_number_opened.
        simpl.
        rewrite bool_decide_eq_true_2 by assumption.
        reflexivity.
      }
      {
        unfold slot_number_opened.
        simpl.
        destruct (bool_decide (slot_number head = slot_no)).
        {
          reflexivity.
        }
        {
          simpl.
          fold (slot_number_opened slot_no rest).
          exact (IH Hin).
        }
      }
    }
  Qed.

  Lemma active_participating_slot_number_opened
      (s : SlotT) (st : McpLocalStateT) :
    active_participating s st = true ->
    slot_number_opened
      (slot_number s) (mls_open_slots st) = true.
  Proof.
    intros Hactive.
    eapply slot_number_opened_in.
    {
      reflexivity.
    }
    {
      exact (active_participating_opened s st Hactive).
    }
  Qed.

  Lemma active_participating_not_finalized
      (s : SlotT) (st : McpLocalStateT) :
    active_participating s st = true ->
    slot_finalized s st = false.
  Proof.
    unfold active_participating.
    destruct (slot_opened s st) eqn:Hopened.
    {
      simpl.
      destruct (slot_finalized s st) eqn:Hfinalized.
      {
        simpl.
        discriminate.
      }
      {
        intros _.
        reflexivity.
      }
    }
    {
      simpl.
      discriminate.
    }
  Qed.

  Lemma active_participating_not_skipped
      (s : SlotT) (st : McpLocalStateT) :
    active_participating s st = true ->
    slot_skipped s st = false.
  Proof.
    unfold active_participating.
    destruct (slot_opened s st) eqn:Hopened.
    {
      simpl.
      destruct (slot_finalized s st) eqn:Hfinalized.
      {
        simpl.
        discriminate.
      }
      {
        simpl.
        destruct (slot_skipped s st) eqn:Hskipped.
        {
          simpl.
          discriminate.
        }
        {
          intros _.
          reflexivity.
        }
      }
    }
    {
      simpl.
      discriminate.
    }
  Qed.

  Definition completed_slots_source
      (st : McpLocalStateT) (outs : list McpOutputT)
      (st' : McpLocalStateT) : Prop :=
    forall slot_no,
      slot_number_completed slot_no (mls_completed_slots st') = true ->
      slot_number_completed slot_no (mls_completed_slots st) = true \/
      In (MOutputCompleted slot_no) outs.

  Definition opened_slots_source
      (st : McpLocalStateT) (outs : list McpOutputT)
      (st' : McpLocalStateT) : Prop :=
    forall slot_no,
      slot_number_opened slot_no (mls_open_slots st') = true ->
      slot_number_opened slot_no (mls_open_slots st) = true \/
      exists opened,
        slot_number opened = slot_no /\
        In (MOutputOpened opened) outs.

  Definition exact_opened_slots_source
      (st : McpLocalStateT) (outs : list McpOutputT)
      (st' : McpLocalStateT) : Prop :=
    forall s,
      In s (mls_open_slots st') ->
      In s (mls_open_slots st) \/ In (MOutputOpened s) outs.

  Definition skipped_slots_source
      (st : McpLocalStateT) (outs : list McpOutputT)
      (st' : McpLocalStateT) : Prop :=
    forall slot_no,
      slot_number_skipped slot_no (mls_skipped_slots st') = true ->
      slot_number_skipped slot_no (mls_skipped_slots st) = true \/
      exists opened,
        slot_no < slot_number opened /\
        slot_number_opened slot_no (mls_open_slots st) = false /\
        slot_number_completed slot_no (mls_completed_slots st) = false /\
        In (MOutputOpened opened) outs.

  Lemma put_slot_state_completed_slots_source
      (s : SlotT) (slot_state : McpSlotStateT) (st : McpLocalStateT) :
    completed_slots_source st [] (put_slot_state s slot_state st).
  Proof.
    intros slot_no Hcompleted.
    left.
    exact Hcompleted.
  Qed.

  Lemma update_slot_state_completed_slots_source
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st : McpLocalStateT) :
    completed_slots_source st [] (update_slot_state s f st).
  Proof.
    unfold update_slot_state.
    apply put_slot_state_completed_slots_source.
  Qed.

  Lemma set_pending_proposals_completed_slots_source
      (pending : list ProposalT) (st : McpLocalStateT) :
    completed_slots_source st [] (set_pending_proposals pending st).
  Proof.
    intros slot_no Hcompleted.
    left.
    exact Hcompleted.
  Qed.

  Lemma add_pending_proposal_completed_slots_source
      (proposal : ProposalT) (st : McpLocalStateT) :
    completed_slots_source st [] (add_pending_proposal proposal st).
  Proof.
    unfold add_pending_proposal.
    destruct (pending_proposal_seen proposal (mls_pending_proposals st)).
    {
      intros slot_no Hcompleted.
      left.
      exact Hcompleted.
    }
    apply set_pending_proposals_completed_slots_source.
  Qed.

  Lemma add_open_slot_completed_slots_source
      (s : SlotT) (st : McpLocalStateT) :
    completed_slots_source st [] (add_open_slot s st).
  Proof.
    unfold add_open_slot.
    destruct (slot_opened s st).
    all:
      intros slot_no Hcompleted;
      left;
      exact Hcompleted.
  Qed.

  Lemma put_slot_state_exact_opened_slots_source
      (s : SlotT) (slot_state : McpSlotStateT) (st : McpLocalStateT) :
    exact_opened_slots_source st [] (put_slot_state s slot_state st).
  Proof.
    intros opened Hopened.
    left.
    exact Hopened.
  Qed.

  Lemma update_slot_state_exact_opened_slots_source
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st : McpLocalStateT) :
    exact_opened_slots_source st [] (update_slot_state s f st).
  Proof.
    unfold update_slot_state.
    apply put_slot_state_exact_opened_slots_source.
  Qed.

  Lemma set_pending_proposals_exact_opened_slots_source
      (pending : list ProposalT) (st : McpLocalStateT) :
    exact_opened_slots_source st [] (set_pending_proposals pending st).
  Proof.
    intros opened Hopened.
    left.
    exact Hopened.
  Qed.

  Lemma add_pending_proposal_exact_opened_slots_source
      (proposal : ProposalT) (st : McpLocalStateT) :
    exact_opened_slots_source st [] (add_pending_proposal proposal st).
  Proof.
    unfold add_pending_proposal.
    destruct (pending_proposal_seen proposal (mls_pending_proposals st)).
    {
      intros opened Hopened.
      left.
      exact Hopened.
    }
    apply set_pending_proposals_exact_opened_slots_source.
  Qed.

  Lemma add_open_slot_exact_opened_slots_source
      (s : SlotT) (st : McpLocalStateT) :
    exact_opened_slots_source st [MOutputOpened s] (add_open_slot s st).
  Proof.
    unfold add_open_slot.
    destruct (slot_opened s st).
    {
      intros opened Hopened.
      left.
      exact Hopened.
    }
    {
      intros opened Hopened.
      simpl in Hopened.
      destruct Hopened as [Hopened | Hopened].
      {
        subst opened.
        right.
        simpl.
        left.
        reflexivity.
      }
      {
        left.
        exact Hopened.
      }
    }
  Qed.

  Lemma mark_skipped_many_exact_opened_slots_source
      (slot_nos : list nat) (st : McpLocalStateT) :
    exact_opened_slots_source st [] (mark_skipped_many slot_nos st).
  Proof.
    intros opened Hopened.
    left.
    exact Hopened.
  Qed.

  Lemma open_slot_and_skip_lower_exact_opened_slots_source
      (s : SlotT) (st : McpLocalStateT) :
    exact_opened_slots_source
      st [MOutputOpened s] (open_slot_and_skip_lower s st).
  Proof.
    unfold open_slot_and_skip_lower.
    intros opened Hopened.
    pose proof
      (mark_skipped_many_exact_opened_slots_source
         (implicit_skipped_numbers
            s (mls_open_slots (add_open_slot s st))
            (mls_completed_slots (add_open_slot s st)))
         (add_open_slot s st) opened Hopened) as Hsource.
    destruct Hsource as [Hopened_open | Hin].
    {
      exact (add_open_slot_exact_opened_slots_source s st opened Hopened_open).
    }
    {
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma exact_opened_slots_source_weaken_outputs
      (st st' : McpLocalStateT) (outs : list McpOutputT) :
    exact_opened_slots_source st [] st' ->
    exact_opened_slots_source st outs st'.
  Proof.
    unfold exact_opened_slots_source.
    intros Hsource opened Hopened.
    destruct (Hsource opened Hopened) as [Hold | []].
    left.
    exact Hold.
  Qed.

  Lemma exact_opened_slots_source_trans_nil_left
      (st mid st' : McpLocalStateT) (outs : list McpOutputT) :
    exact_opened_slots_source st [] mid ->
    exact_opened_slots_source mid outs st' ->
    exact_opened_slots_source st outs st'.
  Proof.
    unfold exact_opened_slots_source.
    intros Hleft Hright opened Hopened.
    destruct (Hright opened Hopened) as [Hmid | Hout].
    {
      destruct (Hleft opened Hmid) as [Hold | []].
      left.
      exact Hold.
    }
    {
      right.
      exact Hout.
    }
  Qed.

  Lemma exact_opened_slots_source_update_after
      (st mid : McpLocalStateT) (outs : list McpOutputT)
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT) :
    exact_opened_slots_source st outs mid ->
    exact_opened_slots_source st outs (update_slot_state s f mid).
  Proof.
    unfold exact_opened_slots_source in *.
    intros Hsource opened Hopened.
    destruct
      (update_slot_state_exact_opened_slots_source
         s f mid opened Hopened) as [Hmid | []].
    exact (Hsource opened Hmid).
  Qed.

  Lemma exact_opened_slots_source_put_after
      (st mid : McpLocalStateT) (outs : list McpOutputT)
      (s : SlotT) (slot_state : McpSlotStateT) :
    exact_opened_slots_source st outs mid ->
    exact_opened_slots_source st outs (put_slot_state s slot_state mid).
  Proof.
    unfold exact_opened_slots_source in *.
    intros Hsource opened Hopened.
    destruct
      (put_slot_state_exact_opened_slots_source
         s slot_state mid opened Hopened) as [Hmid | []].
    exact (Hsource opened Hmid).
  Qed.

  Lemma mark_skipped_many_completed_slots_source
      (slot_nos : list nat) (st : McpLocalStateT) :
    completed_slots_source st [] (mark_skipped_many slot_nos st).
  Proof.
    intros slot_no Hcompleted.
    left.
    exact Hcompleted.
  Qed.

  Lemma open_slot_and_skip_lower_completed_slots_source
      (s : SlotT) (st : McpLocalStateT) :
    completed_slots_source st [] (open_slot_and_skip_lower s st).
  Proof.
    unfold open_slot_and_skip_lower.
    intros slot_no Hcompleted.
    pose proof
      (mark_skipped_many_completed_slots_source
         (implicit_skipped_numbers
            s (mls_open_slots (add_open_slot s st))
            (mls_completed_slots (add_open_slot s st)))
         (add_open_slot s st) slot_no Hcompleted) as [Hcompleted_open | []].
    pose proof
      (add_open_slot_completed_slots_source s st slot_no Hcompleted_open)
      as [Hcompleted_initial | []].
    left.
    exact Hcompleted_initial.
  Qed.

  Lemma put_slot_state_skipped_slots_source
      (s : SlotT) (slot_state : McpSlotStateT) (st : McpLocalStateT) :
    skipped_slots_source st [] (put_slot_state s slot_state st).
  Proof.
    intros slot_no Hskipped.
    left.
    exact Hskipped.
  Qed.

  Lemma update_slot_state_skipped_slots_source
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st : McpLocalStateT) :
    skipped_slots_source st [] (update_slot_state s f st).
  Proof.
    unfold update_slot_state.
    apply put_slot_state_skipped_slots_source.
  Qed.

  Lemma set_pending_proposals_skipped_slots_source
      (pending : list ProposalT) (st : McpLocalStateT) :
    skipped_slots_source st [] (set_pending_proposals pending st).
  Proof.
    intros slot_no Hskipped.
    left.
    exact Hskipped.
  Qed.

  Lemma add_pending_proposal_skipped_slots_source
      (proposal : ProposalT) (st : McpLocalStateT) :
    skipped_slots_source st [] (add_pending_proposal proposal st).
  Proof.
    unfold add_pending_proposal.
    destruct (pending_proposal_seen proposal (mls_pending_proposals st)).
    {
      intros slot_no Hskipped.
      left.
      exact Hskipped.
    }
    apply set_pending_proposals_skipped_slots_source.
  Qed.

  Lemma add_open_slot_skipped_slots_source
      (s : SlotT) (st : McpLocalStateT) :
    skipped_slots_source st [] (add_open_slot s st).
  Proof.
    unfold add_open_slot.
    destruct (slot_opened s st);
      intros slot_no Hskipped;
      left;
      exact Hskipped.
  Qed.

  Lemma open_slot_and_skip_lower_skipped_slots_source
      (s : SlotT) (st : McpLocalStateT) :
    skipped_slots_source
      st [MOutputOpened s] (open_slot_and_skip_lower s st).
  Proof.
    unfold open_slot_and_skip_lower.
    set (st_open := add_open_slot s st).
    unfold mark_skipped_many.
    intros slot_no Hskipped.
    simpl in Hskipped.
    pose proof
      (slot_number_skipped_app_true_inv
         slot_no
         (implicit_skipped_numbers
            s (mls_open_slots st_open) (mls_completed_slots st_open))
         (mls_skipped_slots st_open)
         Hskipped)
      as [Hnew | Hold_open].
    {
      right.
      exists s.
      apply slot_number_skipped_true_in in Hnew.
      repeat split.
      {
        eapply implicit_skipped_numbers_lt.
        exact Hnew.
      }
      {
        pose proof
          (implicit_skipped_numbers_not_opened
             s (mls_open_slots st_open) (mls_completed_slots st_open)
             slot_no Hnew) as Hnot_opened.
        unfold st_open, add_open_slot in Hnot_opened.
        destruct (slot_opened s st); simpl in Hnot_opened.
        { exact Hnot_opened. }
        unfold slot_number_opened in Hnot_opened |- *.
        simpl in Hnot_opened.
        apply Bool.orb_false_iff in Hnot_opened as [_ Hnot_opened].
        exact Hnot_opened.
      }
      {
        pose proof
          (implicit_skipped_numbers_not_completed
             s (mls_open_slots st_open) (mls_completed_slots st_open)
             slot_no Hnew) as Hnot_completed.
        unfold st_open, add_open_slot in Hnot_completed.
        destruct (slot_opened s st); simpl in Hnot_completed;
          exact Hnot_completed.
      }
      {
        simpl.
        left.
        reflexivity.
      }
    }
    {
      pose proof
        (add_open_slot_skipped_slots_source
           s st slot_no Hold_open) as [Hold | [opened [_ [_ [_ Hin]]]]].
      {
        left.
        exact Hold.
      }
      {
        simpl in Hin.
        contradiction.
      }
    }
  Qed.

  Lemma completed_slots_source_weaken_outputs
      (st st' : McpLocalStateT) (outs : list McpOutputT) :
    completed_slots_source st [] st' ->
    completed_slots_source st outs st'.
  Proof.
    unfold completed_slots_source.
    intros Hsource slot_no Hcompleted.
    pose proof (Hsource slot_no Hcompleted) as [Hold | []].
    left.
    exact Hold.
  Qed.

  Lemma completed_slots_source_trans_nil_left
      (st mid st' : McpLocalStateT) (outs : list McpOutputT) :
    completed_slots_source st [] mid ->
    completed_slots_source mid outs st' ->
    completed_slots_source st outs st'.
  Proof.
    unfold completed_slots_source.
    intros Hleft Hright slot_no Hcompleted.
    pose proof (Hright slot_no Hcompleted) as [Hmid | Hout].
    {
      pose proof (Hleft slot_no Hmid) as [Hold | []].
      left.
      exact Hold.
    }
    {
      right.
      exact Hout.
    }
  Qed.

  Lemma completed_slots_source_update_after
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st mid : McpLocalStateT) (outs : list McpOutputT) :
    completed_slots_source st outs mid ->
    completed_slots_source st outs (update_slot_state s f mid).
  Proof.
    intros Hsource.
    unfold completed_slots_source in *.
    intros slot_no Hcompleted.
    pose proof
      (update_slot_state_completed_slots_source
         s f mid slot_no Hcompleted) as [Hmid | []].
    exact (Hsource slot_no Hmid).
  Qed.

  Lemma completed_slots_source_put_after
      (s : SlotT) (slot_state : McpSlotStateT)
      (st mid : McpLocalStateT) (outs : list McpOutputT) :
    completed_slots_source st outs mid ->
    completed_slots_source st outs (put_slot_state s slot_state mid).
  Proof.
    intros Hsource.
    unfold completed_slots_source in *.
    intros slot_no Hcompleted.
    pose proof
      (put_slot_state_completed_slots_source
         s slot_state mid slot_no Hcompleted) as [Hmid | []].
    exact (Hsource slot_no Hmid).
  Qed.

  Lemma completed_slots_source_nil_update_after
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st mid : McpLocalStateT) :
    completed_slots_source st [] mid ->
    completed_slots_source st [] (update_slot_state s f mid).
  Proof.
    apply completed_slots_source_update_after.
  Qed.

  Lemma completed_slots_source_nil_put_after
      (s : SlotT) (slot_state : McpSlotStateT)
      (st mid : McpLocalStateT) :
    completed_slots_source st [] mid ->
    completed_slots_source st [] (put_slot_state s slot_state mid).
  Proof.
    apply completed_slots_source_put_after.
  Qed.

  Lemma completed_slots_source_nil_chain
      (st mid st' : McpLocalStateT) :
    completed_slots_source st [] mid ->
    completed_slots_source mid [] st' ->
    completed_slots_source st [] st'.
  Proof.
    intros Hleft Hright.
    eapply completed_slots_source_trans_nil_left.
    {
      exact Hleft.
    }
    exact Hright.
  Qed.

  Lemma put_slot_state_opened_slots_source
      (s : SlotT) (slot_state : McpSlotStateT) (st : McpLocalStateT) :
    opened_slots_source st [] (put_slot_state s slot_state st).
  Proof.
    intros slot_no Hopened.
    left.
    exact Hopened.
  Qed.

  Lemma update_slot_state_opened_slots_source
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st : McpLocalStateT) :
    opened_slots_source st [] (update_slot_state s f st).
  Proof.
    unfold update_slot_state.
    apply put_slot_state_opened_slots_source.
  Qed.

  Lemma set_pending_proposals_opened_slots_source
      (pending : list ProposalT) (st : McpLocalStateT) :
    opened_slots_source st [] (set_pending_proposals pending st).
  Proof.
    intros slot_no Hopened.
    left.
    exact Hopened.
  Qed.

  Lemma add_pending_proposal_opened_slots_source
      (proposal : ProposalT) (st : McpLocalStateT) :
    opened_slots_source st [] (add_pending_proposal proposal st).
  Proof.
    unfold add_pending_proposal.
    destruct (pending_proposal_seen proposal (mls_pending_proposals st)).
    {
      intros slot_no Hopened.
      left.
      exact Hopened.
    }
    apply set_pending_proposals_opened_slots_source.
  Qed.

  Lemma add_open_slot_opened_slots_source
      (s : SlotT) (st : McpLocalStateT) :
    opened_slots_source st [MOutputOpened s] (add_open_slot s st).
  Proof.
    unfold add_open_slot.
    destruct (slot_opened s st) eqn:Hopened_exact.
    {
      intros slot_no Hopened.
      left.
      exact Hopened.
    }
    {
      intros slot_no Hopened.
      simpl in Hopened.
      apply slot_number_opened_cons_inv in Hopened.
      destruct Hopened as [Hslot | Hopened_old].
      {
        right.
        exists s.
        split.
        {
          exact Hslot.
        }
        {
          simpl.
          left.
          reflexivity.
        }
      }
      {
        left.
        exact Hopened_old.
      }
    }
  Qed.

  Lemma mark_skipped_many_opened_slots_source
      (slot_nos : list nat) (st : McpLocalStateT) :
    opened_slots_source st [] (mark_skipped_many slot_nos st).
  Proof.
    intros slot_no Hopened.
    left.
    exact Hopened.
  Qed.

  Lemma open_slot_and_skip_lower_opened_slots_source
      (s : SlotT) (st : McpLocalStateT) :
    opened_slots_source
      st [MOutputOpened s] (open_slot_and_skip_lower s st).
  Proof.
    unfold open_slot_and_skip_lower.
    intros slot_no Hopened.
    pose proof
      (mark_skipped_many_opened_slots_source
         (implicit_skipped_numbers
            s (mls_open_slots (add_open_slot s st))
            (mls_completed_slots (add_open_slot s st)))
         (add_open_slot s st) slot_no Hopened) as Hsource.
    destruct Hsource as [Hopened_open | [opened [_ Hin]]].
    {
      exact (add_open_slot_opened_slots_source s st slot_no Hopened_open).
    }
    {
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma opened_slots_source_weaken_outputs
      (st st' : McpLocalStateT) (outs : list McpOutputT) :
    opened_slots_source st [] st' ->
    opened_slots_source st outs st'.
  Proof.
    unfold opened_slots_source.
    intros Hsource slot_no Hopened.
    pose proof (Hsource slot_no Hopened) as [Hold | [opened [_ Hin]]].
    {
      left.
      exact Hold.
    }
    {
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma opened_slots_source_trans_nil_left
      (st mid st' : McpLocalStateT) (outs : list McpOutputT) :
    opened_slots_source st [] mid ->
    opened_slots_source mid outs st' ->
    opened_slots_source st outs st'.
  Proof.
    unfold opened_slots_source.
    intros Hleft Hright slot_no Hopened.
    pose proof (Hright slot_no Hopened)
      as [Hmid | [opened [Hslot Hout]]].
    {
      pose proof (Hleft slot_no Hmid)
        as [Hold | [opened [Hslot Hout]]].
      {
        left.
        exact Hold.
      }
      {
        simpl in Hout.
        contradiction.
      }
    }
    {
      right.
      exists opened.
      split.
      {
        exact Hslot.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Lemma opened_slots_source_update_after
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st mid : McpLocalStateT) (outs : list McpOutputT) :
    opened_slots_source st outs mid ->
    opened_slots_source st outs (update_slot_state s f mid).
  Proof.
    intros Hsource.
    unfold opened_slots_source in *.
    intros slot_no Hopened.
    pose proof
      (update_slot_state_opened_slots_source
         s f mid slot_no Hopened) as [Hmid | [opened [_ Hin]]].
    {
      exact (Hsource slot_no Hmid).
    }
    {
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma opened_slots_source_put_after
      (s : SlotT) (slot_state : McpSlotStateT)
      (st mid : McpLocalStateT) (outs : list McpOutputT) :
    opened_slots_source st outs mid ->
    opened_slots_source st outs (put_slot_state s slot_state mid).
  Proof.
    intros Hsource.
    unfold opened_slots_source in *.
    intros slot_no Hopened.
    pose proof
      (put_slot_state_opened_slots_source
         s slot_state mid slot_no Hopened) as [Hmid | [opened [_ Hin]]].
    {
      exact (Hsource slot_no Hmid).
    }
    {
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma opened_slots_source_nil_update_after
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st mid : McpLocalStateT) :
    opened_slots_source st [] mid ->
    opened_slots_source st [] (update_slot_state s f mid).
  Proof.
    apply opened_slots_source_update_after.
  Qed.

  Lemma opened_slots_source_nil_put_after
      (s : SlotT) (slot_state : McpSlotStateT)
      (st mid : McpLocalStateT) :
    opened_slots_source st [] mid ->
    opened_slots_source st [] (put_slot_state s slot_state mid).
  Proof.
    apply opened_slots_source_put_after.
  Qed.

  Lemma opened_slots_source_nil_chain
      (st mid st' : McpLocalStateT) :
    opened_slots_source st [] mid ->
    opened_slots_source mid [] st' ->
    opened_slots_source st [] st'.
  Proof.
    intros Hleft Hright.
    eapply opened_slots_source_trans_nil_left.
    {
      exact Hleft.
    }
    exact Hright.
  Qed.

  Lemma skipped_slots_source_weaken_outputs
      (st st' : McpLocalStateT) (outs : list McpOutputT) :
    skipped_slots_source st [] st' ->
    skipped_slots_source st outs st'.
  Proof.
    unfold skipped_slots_source.
    intros Hsource slot_no Hskipped.
    pose proof (Hsource slot_no Hskipped)
      as [Hold | [opened [_ [_ [_ Hin]]]]].
    {
      left.
      exact Hold.
    }
    {
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma skipped_slots_source_weaken_outputs_incl
      (st st' : McpLocalStateT) (outs outs' : list McpOutputT) :
    (forall out,
      In out outs ->
      In out outs') ->
    skipped_slots_source st outs st' ->
    skipped_slots_source st outs' st'.
  Proof.
    unfold skipped_slots_source.
    intros Hincl Hsource slot_no Hskipped.
    pose proof (Hsource slot_no Hskipped)
      as [Hold | [opened [Hlt [Hnot_opened [Hnot_completed Hout]]]]].
    {
      left.
      exact Hold.
    }
    {
      right.
      exists opened.
      repeat split; try assumption.
      apply Hincl.
      exact Hout.
    }
  Qed.

  Lemma skipped_slots_source_update_after
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st mid : McpLocalStateT) (outs : list McpOutputT) :
    skipped_slots_source st outs mid ->
    skipped_slots_source st outs (update_slot_state s f mid).
  Proof.
    intros Hsource.
    unfold skipped_slots_source in *.
    intros slot_no Hskipped.
    pose proof
      (update_slot_state_skipped_slots_source
         s f mid slot_no Hskipped) as [Hmid | [opened [_ [_ [_ Hin]]]]].
    {
      exact (Hsource slot_no Hmid).
    }
    {
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma skipped_slots_source_put_after
      (s : SlotT) (slot_state : McpSlotStateT)
      (st mid : McpLocalStateT) (outs : list McpOutputT) :
    skipped_slots_source st outs mid ->
    skipped_slots_source st outs (put_slot_state s slot_state mid).
  Proof.
    intros Hsource.
    unfold skipped_slots_source in *.
    intros slot_no Hskipped.
    pose proof
      (put_slot_state_skipped_slots_source
         s slot_state mid slot_no Hskipped)
      as [Hmid | [opened [_ [_ [_ Hin]]]]].
    {
      exact (Hsource slot_no Hmid).
    }
    {
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma skipped_slots_source_nil_update_after
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st mid : McpLocalStateT) :
    skipped_slots_source st [] mid ->
    skipped_slots_source st [] (update_slot_state s f mid).
  Proof.
    apply skipped_slots_source_update_after.
  Qed.

  Lemma skipped_slots_source_nil_put_after
      (s : SlotT) (slot_state : McpSlotStateT)
      (st mid : McpLocalStateT) :
    skipped_slots_source st [] mid ->
    skipped_slots_source st [] (put_slot_state s slot_state mid).
  Proof.
    apply skipped_slots_source_put_after.
  Qed.

  Lemma skipped_slots_source_nil_chain
      (st mid st' : McpLocalStateT) :
    skipped_slots_source st [] mid ->
    skipped_slots_source mid [] st' ->
    skipped_slots_source st [] st'.
  Proof.
    unfold skipped_slots_source.
    intros Hleft Hright slot_no Hskipped.
    pose proof (Hright slot_no Hskipped)
      as [Hmid | [opened [_ [_ [_ Hin]]]]].
    {
      pose proof (Hleft slot_no Hmid)
        as [Hold | [opened [_ [_ [_ Hin_left]]]]].
      {
        left.
        exact Hold.
      }
      simpl in Hin_left.
      contradiction.
    }
    simpl in Hin.
    contradiction.
  Qed.

  Definition completed_slots_preserved
      (st st' : McpLocalStateT) : Prop :=
    forall slot_no,
      slot_number_completed slot_no (mls_completed_slots st) = true ->
      slot_number_completed slot_no (mls_completed_slots st') = true.

  Definition opened_slots_preserved
      (st st' : McpLocalStateT) : Prop :=
    forall slot_no,
      slot_number_opened slot_no (mls_open_slots st) = true ->
      slot_number_opened slot_no (mls_open_slots st') = true.

  Definition skipped_slots_preserved
      (st st' : McpLocalStateT) : Prop :=
    forall slot_no,
      slot_number_skipped slot_no (mls_skipped_slots st) = true ->
      slot_number_skipped slot_no (mls_skipped_slots st') = true.

  Lemma completed_slots_preserved_refl
      (st : McpLocalStateT) :
    completed_slots_preserved st st.
  Proof.
    intros slot_no Hcompleted.
    exact Hcompleted.
  Qed.

  Lemma opened_slots_preserved_refl
      (st : McpLocalStateT) :
    opened_slots_preserved st st.
  Proof.
    intros slot_no Hopened.
    exact Hopened.
  Qed.

  Lemma skipped_slots_preserved_refl
      (st : McpLocalStateT) :
    skipped_slots_preserved st st.
  Proof.
    intros slot_no Hskipped.
    exact Hskipped.
  Qed.

  Lemma completed_slots_preserved_trans
      (st mid st' : McpLocalStateT) :
    completed_slots_preserved st mid ->
    completed_slots_preserved mid st' ->
    completed_slots_preserved st st'.
  Proof.
    intros Hleft Hright slot_no Hcompleted.
    apply Hright.
    apply Hleft.
    exact Hcompleted.
  Qed.

  Lemma opened_slots_preserved_trans
      (st mid st' : McpLocalStateT) :
    opened_slots_preserved st mid ->
    opened_slots_preserved mid st' ->
    opened_slots_preserved st st'.
  Proof.
    intros Hleft Hright slot_no Hopened.
    apply Hright.
    apply Hleft.
    exact Hopened.
  Qed.

  Lemma skipped_slots_preserved_trans
      (st mid st' : McpLocalStateT) :
    skipped_slots_preserved st mid ->
    skipped_slots_preserved mid st' ->
    skipped_slots_preserved st st'.
  Proof.
    intros Hleft Hright slot_no Hskipped.
    apply Hright.
    apply Hleft.
    exact Hskipped.
  Qed.

  Lemma put_slot_state_completed_slots_preserved
      (s : SlotT) (slot_state : McpSlotStateT) (st : McpLocalStateT) :
    completed_slots_preserved st (put_slot_state s slot_state st).
  Proof.
    intros slot_no Hcompleted.
    exact Hcompleted.
  Qed.

  Lemma put_slot_state_opened_slots_preserved
      (s : SlotT) (slot_state : McpSlotStateT) (st : McpLocalStateT) :
    opened_slots_preserved st (put_slot_state s slot_state st).
  Proof.
    intros slot_no Hopened.
    exact Hopened.
  Qed.

  Lemma put_slot_state_skipped_slots_preserved
      (s : SlotT) (slot_state : McpSlotStateT) (st : McpLocalStateT) :
    skipped_slots_preserved st (put_slot_state s slot_state st).
  Proof.
    intros slot_no Hskipped.
    exact Hskipped.
  Qed.

  Lemma update_slot_state_completed_slots_preserved
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st : McpLocalStateT) :
    completed_slots_preserved st (update_slot_state s f st).
  Proof.
    unfold update_slot_state.
    apply put_slot_state_completed_slots_preserved.
  Qed.

  Lemma update_slot_state_opened_slots_preserved
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st : McpLocalStateT) :
    opened_slots_preserved st (update_slot_state s f st).
  Proof.
    unfold update_slot_state.
    apply put_slot_state_opened_slots_preserved.
  Qed.

  Lemma update_slot_state_skipped_slots_preserved
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st : McpLocalStateT) :
    skipped_slots_preserved st (update_slot_state s f st).
  Proof.
    unfold update_slot_state.
    apply put_slot_state_skipped_slots_preserved.
  Qed.

  Lemma set_pending_proposals_completed_slots_preserved
      (pending : list ProposalT) (st : McpLocalStateT) :
    completed_slots_preserved st (set_pending_proposals pending st).
  Proof.
    intros slot_no Hcompleted.
    exact Hcompleted.
  Qed.

  Lemma set_pending_proposals_opened_slots_preserved
      (pending : list ProposalT) (st : McpLocalStateT) :
    opened_slots_preserved st (set_pending_proposals pending st).
  Proof.
    intros slot_no Hopened.
    exact Hopened.
  Qed.

  Lemma set_pending_proposals_skipped_slots_preserved
      (pending : list ProposalT) (st : McpLocalStateT) :
    skipped_slots_preserved st (set_pending_proposals pending st).
  Proof.
    intros slot_no Hskipped.
    exact Hskipped.
  Qed.

  Lemma add_pending_proposal_completed_slots_preserved
      (proposal : ProposalT) (st : McpLocalStateT) :
    completed_slots_preserved st (add_pending_proposal proposal st).
  Proof.
    unfold add_pending_proposal.
    destruct (pending_proposal_seen proposal (mls_pending_proposals st)).
    {
      apply completed_slots_preserved_refl.
    }
    {
      apply set_pending_proposals_completed_slots_preserved.
    }
  Qed.

  Lemma add_pending_proposal_opened_slots_preserved
      (proposal : ProposalT) (st : McpLocalStateT) :
    opened_slots_preserved st (add_pending_proposal proposal st).
  Proof.
    unfold add_pending_proposal.
    destruct (pending_proposal_seen proposal (mls_pending_proposals st)).
    {
      apply opened_slots_preserved_refl.
    }
    {
      apply set_pending_proposals_opened_slots_preserved.
    }
  Qed.

  Lemma add_pending_proposal_skipped_slots_preserved
      (proposal : ProposalT) (st : McpLocalStateT) :
    skipped_slots_preserved st (add_pending_proposal proposal st).
  Proof.
    unfold add_pending_proposal.
    destruct (pending_proposal_seen proposal (mls_pending_proposals st)).
    {
      apply skipped_slots_preserved_refl.
    }
    {
      apply set_pending_proposals_skipped_slots_preserved.
    }
  Qed.

  Lemma add_open_slot_completed_slots_preserved
      (s : SlotT) (st : McpLocalStateT) :
    completed_slots_preserved st (add_open_slot s st).
  Proof.
    unfold add_open_slot.
    destruct (slot_opened s st).
    {
      apply completed_slots_preserved_refl.
    }
    {
      intros slot_no Hcompleted.
      exact Hcompleted.
    }
  Qed.

  Lemma add_open_slot_opened_slots_preserved
      (s : SlotT) (st : McpLocalStateT) :
    opened_slots_preserved st (add_open_slot s st).
  Proof.
    unfold add_open_slot.
    destruct (slot_opened s st).
    {
      apply opened_slots_preserved_refl.
    }
    {
      intros slot_no Hopened.
      simpl.
      rewrite Hopened.
      destruct (bool_decide (slot_number s = slot_no)); reflexivity.
    }
  Qed.

  Lemma add_open_slot_skipped_slots_preserved
      (s : SlotT) (st : McpLocalStateT) :
    skipped_slots_preserved st (add_open_slot s st).
  Proof.
    unfold add_open_slot.
    destruct (slot_opened s st).
    {
      apply skipped_slots_preserved_refl.
    }
    {
      intros slot_no Hskipped.
      exact Hskipped.
    }
  Qed.

  Lemma mark_skipped_many_completed_slots_preserved
      (slot_nos : list nat) (st : McpLocalStateT) :
    completed_slots_preserved st (mark_skipped_many slot_nos st).
  Proof.
    intros slot_no Hcompleted.
    exact Hcompleted.
  Qed.

  Lemma mark_skipped_many_opened_slots_preserved
      (slot_nos : list nat) (st : McpLocalStateT) :
    opened_slots_preserved st (mark_skipped_many slot_nos st).
  Proof.
    intros slot_no Hopened.
    exact Hopened.
  Qed.

  Lemma mark_skipped_many_skipped_slots_preserved
      (slot_nos : list nat) (st : McpLocalStateT) :
    skipped_slots_preserved st (mark_skipped_many slot_nos st).
  Proof.
    unfold mark_skipped_many.
    intros slot_no Hskipped.
    simpl.
    apply slot_number_skipped_app_true_r.
    exact Hskipped.
  Qed.

  Lemma slot_number_skipped_mark_skipped_many_of_in
      (slot_no : nat) (slot_nos : list nat)
      (st : McpLocalStateT) :
    In slot_no slot_nos ->
    slot_number_skipped
      slot_no (mls_skipped_slots (mark_skipped_many slot_nos st)) = true.
  Proof.
    unfold mark_skipped_many.
    simpl.
    intros Hin.
    apply slot_number_skipped_app_true_l.
    unfold slot_number_skipped.
    apply List.existsb_exists.
    exists slot_no.
    split.
    { exact Hin. }
    apply bool_decide_eq_true_2.
    reflexivity.
  Qed.

  Lemma open_slot_and_skip_lower_completed_slots_preserved
      (s : SlotT) (st : McpLocalStateT) :
    completed_slots_preserved st (open_slot_and_skip_lower s st).
  Proof.
    unfold open_slot_and_skip_lower.
    eapply completed_slots_preserved_trans.
    {
      apply add_open_slot_completed_slots_preserved.
    }
    {
      apply mark_skipped_many_completed_slots_preserved.
    }
  Qed.

  Lemma open_slot_and_skip_lower_opened_slots_preserved
      (s : SlotT) (st : McpLocalStateT) :
    opened_slots_preserved st (open_slot_and_skip_lower s st).
  Proof.
    unfold open_slot_and_skip_lower.
    eapply opened_slots_preserved_trans.
    {
      apply add_open_slot_opened_slots_preserved.
    }
    {
      apply mark_skipped_many_opened_slots_preserved.
    }
  Qed.

  Lemma open_slot_and_skip_lower_skipped_slots_preserved
      (s : SlotT) (st : McpLocalStateT) :
    skipped_slots_preserved st (open_slot_and_skip_lower s st).
  Proof.
    unfold open_slot_and_skip_lower.
    eapply skipped_slots_preserved_trans.
    {
      apply add_open_slot_skipped_slots_preserved.
    }
    {
      apply mark_skipped_many_skipped_slots_preserved.
    }
  Qed.

  Lemma mark_completed_completed_slots_preserved
      (slot_no : nat) (st : McpLocalStateT) :
    completed_slots_preserved st (mark_completed slot_no st).
  Proof.
    unfold mark_completed.
    intros completed_slot Hcompleted.
    simpl.
    rewrite Hcompleted.
    destruct (bool_decide (slot_no = completed_slot)); reflexivity.
  Qed.

  Lemma mark_completed_opened_slots_preserved
      (slot_no : nat) (st : McpLocalStateT) :
    opened_slots_preserved st (mark_completed slot_no st).
  Proof.
    intros opened_slot Hopened.
    exact Hopened.
  Qed.

  Lemma mark_completed_skipped_slots_preserved
      (slot_no : nat) (st : McpLocalStateT) :
    skipped_slots_preserved st (mark_completed slot_no st).
  Proof.
    intros skipped_slot Hskipped.
    exact Hskipped.
  Qed.

  Lemma slot_number_opened_add_open_slot
      (s : SlotT) (st : McpLocalStateT) :
    slot_number_opened
      (slot_number s) (mls_open_slots (add_open_slot s st)) = true.
  Proof.
    unfold add_open_slot.
    destruct (slot_opened s st) eqn:Hopened.
    {
      unfold slot_opened in Hopened.
      unfold slot_number_opened.
      apply List.existsb_exists in Hopened.
      destruct Hopened as [s' [Hin Heq]].
      apply bool_decide_eq_true_1 in Heq.
      subst s'.
      apply List.existsb_exists.
      exists s.
      split; [exact Hin|].
      apply bool_decide_eq_true_2.
      reflexivity.
    }
    simpl.
    apply slot_number_opened_cons_true.
  Qed.

  Lemma slot_number_opened_add_open_slot_lower_false
      (s : SlotT) (st : McpLocalStateT) (slot_no : nat) :
    slot_no < slot_number s ->
    slot_number_opened slot_no (mls_open_slots st) = false ->
    slot_number_opened
      slot_no (mls_open_slots (add_open_slot s st)) = false.
  Proof.
    intros Hlt Hnot_opened.
    unfold add_open_slot.
    destruct (slot_opened s st).
    { exact Hnot_opened. }
    unfold slot_number_opened in Hnot_opened |- *.
    simpl.
    rewrite bool_decide_eq_false_2 by lia.
    exact Hnot_opened.
  Qed.

  Lemma slot_number_completed_add_open_slot_false
      (s : SlotT) (st : McpLocalStateT) (slot_no : nat) :
    slot_number_completed slot_no (mls_completed_slots st) = false ->
    slot_number_completed
      slot_no (mls_completed_slots (add_open_slot s st)) = false.
  Proof.
    intros Hnot_completed.
    unfold add_open_slot.
    destruct (slot_opened s st); exact Hnot_completed.
  Qed.

  Lemma slot_number_opened_mark_skipped_many
      (slot_no : nat) (slot_nos : list nat) (st : McpLocalStateT) :
    slot_number_opened slot_no (mls_open_slots st) = true ->
    slot_number_opened
      slot_no (mls_open_slots (mark_skipped_many slot_nos st)) = true.
  Proof.
    unfold mark_skipped_many.
    simpl.
    exact (fun Hopened => Hopened).
  Qed.

  Lemma slot_number_opened_open_slot_and_skip_lower
      (s : SlotT) (st : McpLocalStateT) :
    slot_number_opened
      (slot_number s)
      (mls_open_slots (open_slot_and_skip_lower s st)) = true.
  Proof.
    unfold open_slot_and_skip_lower.
    apply slot_number_opened_mark_skipped_many.
    apply slot_number_opened_add_open_slot.
  Qed.

  Lemma open_slot_and_skip_lower_skips_lower_unopened_uncompleted
      (s : SlotT) (st : McpLocalStateT) (slot_no : nat) :
    1 <= slot_no ->
    slot_no < slot_number s ->
    slot_number_opened slot_no (mls_open_slots st) = false ->
    slot_number_completed slot_no (mls_completed_slots st) = false ->
    slot_number_skipped
      slot_no (mls_skipped_slots (open_slot_and_skip_lower s st)) = true.
  Proof.
    intros Hlower Hupper Hnot_opened Hnot_completed.
    unfold open_slot_and_skip_lower.
    set (st_open := add_open_slot s st).
    apply slot_number_skipped_mark_skipped_many_of_in.
    apply implicit_skipped_numbers_contains.
    {
      exact Hlower.
    }
    {
      exact Hupper.
    }
    {
      unfold st_open.
      apply slot_number_opened_add_open_slot_lower_false; assumption.
    }
    {
      unfold st_open.
      apply slot_number_completed_add_open_slot_false.
      exact Hnot_completed.
    }
  Qed.

  Lemma put_slot_state_preserves_log
      (s : SlotT) (slot_state : McpSlotStateT)
      (st : McpLocalStateT) :
    mls_log (put_slot_state s slot_state st) = mls_log st.
  Proof.
    reflexivity.
  Qed.

  Lemma put_slot_state_finalized_vectors_wf
      (s : SlotT) (slot_state : McpSlotStateT)
      (st : McpLocalStateT) :
    finalized_vectors_wf st ->
    finalized_vectors_wf (put_slot_state s slot_state st).
  Proof.
    exact (fun Hwf => Hwf).
  Qed.

  Lemma put_slot_state_local_state_wf
      (s : SlotT) (slot_state : McpSlotStateT)
      (st : McpLocalStateT) :
    mcp_local_state_wf st ->
    mcp_local_state_wf (put_slot_state s slot_state st).
  Proof.
    intros [Hlog Hfinalized].
    split.
    {
      rewrite put_slot_state_preserves_log.
      exact Hlog.
    }
    {
      apply put_slot_state_finalized_vectors_wf.
      exact Hfinalized.
    }
  Qed.

  Lemma put_slot_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (s : SlotT) (slot_state : McpSlotStateT)
      (st : McpLocalStateT) :
    mcp_local_state_uses_slots slot_ok st ->
    mcp_local_state_uses_slots slot_ok
      (put_slot_state s slot_state st).
  Proof.
    intros [Hlog Hfinalized].
    split.
    {
      rewrite put_slot_state_preserves_log.
      exact Hlog.
    }
    {
      exact Hfinalized.
    }
  Qed.

  Lemma put_slot_state_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (s : SlotT) (slot_state : McpSlotStateT)
      (st : McpLocalStateT) :
    mcp_local_state_vectors_satisfy P st ->
    mcp_local_state_vectors_satisfy P
      (put_slot_state s slot_state st).
  Proof.
    intros [Hlog Hfinalized].
    split.
    {
      rewrite put_slot_state_preserves_log.
      exact Hlog.
    }
    {
      exact Hfinalized.
    }
  Qed.

  Lemma put_slot_state_log_resolution_wf
      (s : SlotT) (slot_state : McpSlotStateT)
      (st : McpLocalStateT) :
    mcp_local_state_log_resolution_wf st ->
    mcp_local_state_log_resolution_wf
      (put_slot_state s slot_state st).
  Proof.
    exact (fun Hresolution => Hresolution).
  Qed.

  Lemma update_slot_state_preserves_log
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st : McpLocalStateT) :
    mls_log (update_slot_state s f st) = mls_log st.
  Proof.
    reflexivity.
  Qed.

  Lemma update_slot_state_preserves_finalized_vectors
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st : McpLocalStateT) :
    mls_finalized_vectors (update_slot_state s f st) =
    mls_finalized_vectors st.
  Proof.
    reflexivity.
  Qed.

  Lemma update_slot_state_finalized_vectors_wf
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st : McpLocalStateT) :
    finalized_vectors_wf st ->
    finalized_vectors_wf (update_slot_state s f st).
  Proof.
    exact (fun Hwf => Hwf).
  Qed.

  Lemma update_slot_state_local_state_wf
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st : McpLocalStateT) :
    mcp_local_state_wf st ->
    mcp_local_state_wf (update_slot_state s f st).
  Proof.
    intros [Hlog Hfinalized].
    split.
    {
      rewrite update_slot_state_preserves_log.
      exact Hlog.
    }
    {
      apply update_slot_state_finalized_vectors_wf.
      exact Hfinalized.
    }
  Qed.

  Lemma update_slot_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st : McpLocalStateT) :
    mcp_local_state_uses_slots slot_ok st ->
    mcp_local_state_uses_slots slot_ok (update_slot_state s f st).
  Proof.
    intros [Hlog Hfinalized].
    split.
    {
      rewrite update_slot_state_preserves_log.
      exact Hlog.
    }
    {
      exact Hfinalized.
    }
  Qed.

  Lemma update_slot_state_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st : McpLocalStateT) :
    mcp_local_state_vectors_satisfy P st ->
    mcp_local_state_vectors_satisfy P (update_slot_state s f st).
  Proof.
    intros [Hlog Hfinalized].
    split.
    {
      rewrite update_slot_state_preserves_log.
      exact Hlog.
    }
    {
      exact Hfinalized.
    }
  Qed.

  Lemma update_slot_state_log_resolution_wf
      (s : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (st : McpLocalStateT) :
    mcp_local_state_log_resolution_wf st ->
    mcp_local_state_log_resolution_wf (update_slot_state s f st).
  Proof.
    exact (fun Hresolution => Hresolution).
  Qed.

  Lemma set_pending_proposals_preserves_log
      (pending : list ProposalT) (st : McpLocalStateT) :
    mls_log (set_pending_proposals pending st) = mls_log st.
  Proof.
    reflexivity.
  Qed.

  Lemma set_pending_proposals_finalized_vectors_wf
      (pending : list ProposalT) (st : McpLocalStateT) :
    finalized_vectors_wf st ->
    finalized_vectors_wf (set_pending_proposals pending st).
  Proof.
    exact (fun Hwf => Hwf).
  Qed.

  Lemma set_pending_proposals_uses_slots
      (slot_ok : SlotT -> Prop)
      (pending : list ProposalT) (st : McpLocalStateT) :
    mcp_local_state_uses_slots slot_ok st ->
    mcp_local_state_uses_slots slot_ok (set_pending_proposals pending st).
  Proof.
    intros [Hlog Hfinalized].
    split.
    {
      rewrite set_pending_proposals_preserves_log.
      exact Hlog.
    }
    {
      exact Hfinalized.
    }
  Qed.

  Lemma set_pending_proposals_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (pending : list ProposalT) (st : McpLocalStateT) :
    mcp_local_state_vectors_satisfy P st ->
    mcp_local_state_vectors_satisfy P (set_pending_proposals pending st).
  Proof.
    intros [Hlog Hfinalized].
    split.
    {
      rewrite set_pending_proposals_preserves_log.
      exact Hlog.
    }
    {
      exact Hfinalized.
    }
  Qed.

  Lemma set_pending_proposals_log_resolution_wf
      (pending : list ProposalT) (st : McpLocalStateT) :
    mcp_local_state_log_resolution_wf st ->
    mcp_local_state_log_resolution_wf
      (set_pending_proposals pending st).
  Proof.
    exact (fun Hresolution => Hresolution).
  Qed.

  Lemma add_pending_proposal_preserves_log
      (proposal : ProposalT) (st : McpLocalStateT) :
    mls_log (add_pending_proposal proposal st) = mls_log st.
  Proof.
    unfold add_pending_proposal.
    destruct (pending_proposal_seen proposal (mls_pending_proposals st));
      reflexivity.
  Qed.

  Lemma add_pending_proposal_finalized_vectors_wf
      (proposal : ProposalT) (st : McpLocalStateT) :
    finalized_vectors_wf st ->
    finalized_vectors_wf (add_pending_proposal proposal st).
  Proof.
    unfold add_pending_proposal.
    destruct (pending_proposal_seen proposal (mls_pending_proposals st));
      simpl; auto.
  Qed.

  Lemma add_pending_proposal_uses_slots
      (slot_ok : SlotT -> Prop)
      (proposal : ProposalT) (st : McpLocalStateT) :
    mcp_local_state_uses_slots slot_ok st ->
    mcp_local_state_uses_slots slot_ok (add_pending_proposal proposal st).
  Proof.
    unfold add_pending_proposal.
    destruct (pending_proposal_seen proposal (mls_pending_proposals st)).
    { exact (fun Huses => Huses). }
    apply set_pending_proposals_uses_slots.
  Qed.

  Lemma add_pending_proposal_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (proposal : ProposalT) (st : McpLocalStateT) :
    mcp_local_state_vectors_satisfy P st ->
    mcp_local_state_vectors_satisfy P (add_pending_proposal proposal st).
  Proof.
    unfold add_pending_proposal.
    destruct (pending_proposal_seen proposal (mls_pending_proposals st)).
    { exact (fun Hsatisfy => Hsatisfy). }
    apply set_pending_proposals_vectors_satisfy.
  Qed.

  Lemma add_pending_proposal_log_resolution_wf
      (proposal : ProposalT) (st : McpLocalStateT) :
    mcp_local_state_log_resolution_wf st ->
    mcp_local_state_log_resolution_wf (add_pending_proposal proposal st).
  Proof.
    unfold add_pending_proposal.
    destruct (pending_proposal_seen proposal (mls_pending_proposals st)).
    { exact (fun Hresolution => Hresolution). }
    apply set_pending_proposals_log_resolution_wf.
  Qed.

  Lemma mark_completed_log_extends
      (slot_no : nat) (st : McpLocalStateT) :
    log_extends (mls_log st) (mls_log (mark_completed slot_no st)).
  Proof.
    unfold mark_completed.
    simpl.
    apply flush_completed_log_extends.
  Qed.

  Lemma mark_completed_log_wf
      (slot_no : nat) (st : McpLocalStateT) :
    log_wf (mls_log st) ->
    (forall pv,
      In pv (mls_finalized_vectors st) ->
      proposal_vector_wf pv) ->
    log_wf (mls_log (mark_completed slot_no st)).
  Proof.
    unfold mark_completed.
    simpl.
    apply flush_completed_log_wf.
  Qed.

  Lemma mark_completed_log_uses_slots
      (slot_ok : SlotT -> Prop)
      (slot_no : nat) (st : McpLocalStateT) :
    log_uses_slots slot_ok (mls_log st) ->
    finalized_vectors_use_slots slot_ok st ->
    log_uses_slots slot_ok (mls_log (mark_completed slot_no st)).
  Proof.
    unfold mark_completed.
    simpl.
    apply flush_completed_log_uses_slots.
  Qed.

  Lemma mark_completed_finalized_vectors_wf
      (slot_no : nat) (st : McpLocalStateT) :
    finalized_vectors_wf st ->
    finalized_vectors_wf (mark_completed slot_no st).
  Proof.
    exact (fun Hwf => Hwf).
  Qed.

  Lemma mark_completed_local_state_wf
      (slot_no : nat) (st : McpLocalStateT) :
    mcp_local_state_wf st ->
    mcp_local_state_wf (mark_completed slot_no st).
  Proof.
    intros [Hlog Hfinalized].
    split.
    { apply mark_completed_log_wf; assumption. }
    { apply mark_completed_finalized_vectors_wf; assumption. }
  Qed.

  Lemma mark_completed_uses_slots
      (slot_ok : SlotT -> Prop)
      (slot_no : nat) (st : McpLocalStateT) :
    mcp_local_state_uses_slots slot_ok st ->
    mcp_local_state_uses_slots slot_ok (mark_completed slot_no st).
  Proof.
    intros [Hlog Hfinalized].
    split.
    { apply mark_completed_log_uses_slots; assumption. }
    { exact Hfinalized. }
  Qed.

  Lemma mark_completed_log_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (slot_no : nat) (st : McpLocalStateT) :
    log_vectors_satisfy P (mls_log st) ->
    vectors_satisfy P (mls_finalized_vectors st) ->
    log_vectors_satisfy P (mls_log (mark_completed slot_no st)).
  Proof.
    unfold mark_completed.
    simpl.
    apply flush_completed_log_vectors_satisfy.
  Qed.

  Lemma mark_completed_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (slot_no : nat) (st : McpLocalStateT) :
    mcp_local_state_vectors_satisfy P st ->
    mcp_local_state_vectors_satisfy P (mark_completed slot_no st).
  Proof.
    intros [Hlog Hfinalized].
    split.
    { apply mark_completed_log_vectors_satisfy; assumption. }
    { exact Hfinalized. }
  Qed.

  Lemma mark_skipped_many_log_extends
      (slot_nos : list nat) (st : McpLocalStateT) :
    log_extends (mls_log st) (mls_log (mark_skipped_many slot_nos st)).
  Proof.
    unfold mark_skipped_many.
    simpl.
    apply flush_completed_log_extends.
  Qed.

  Lemma mark_skipped_many_log_wf
      (slot_nos : list nat) (st : McpLocalStateT) :
    log_wf (mls_log st) ->
    (forall pv,
      In pv (mls_finalized_vectors st) ->
      proposal_vector_wf pv) ->
    log_wf (mls_log (mark_skipped_many slot_nos st)).
  Proof.
    unfold mark_skipped_many.
    simpl.
    apply flush_completed_log_wf.
  Qed.

  Lemma mark_skipped_many_log_uses_slots
      (slot_ok : SlotT -> Prop)
      (slot_nos : list nat) (st : McpLocalStateT) :
    log_uses_slots slot_ok (mls_log st) ->
    finalized_vectors_use_slots slot_ok st ->
    log_uses_slots slot_ok (mls_log (mark_skipped_many slot_nos st)).
  Proof.
    unfold mark_skipped_many.
    simpl.
    apply flush_completed_log_uses_slots.
  Qed.

  Lemma mark_skipped_many_finalized_vectors_wf
      (slot_nos : list nat) (st : McpLocalStateT) :
    finalized_vectors_wf st ->
    finalized_vectors_wf (mark_skipped_many slot_nos st).
  Proof.
    exact (fun Hwf => Hwf).
  Qed.

  Lemma mark_skipped_many_local_state_wf
      (slot_nos : list nat) (st : McpLocalStateT) :
    mcp_local_state_wf st ->
    mcp_local_state_wf (mark_skipped_many slot_nos st).
  Proof.
    intros [Hlog Hfinalized].
    split.
    { apply mark_skipped_many_log_wf; assumption. }
    { apply mark_skipped_many_finalized_vectors_wf; assumption. }
  Qed.

  Lemma mark_skipped_many_uses_slots
      (slot_ok : SlotT -> Prop)
      (slot_nos : list nat) (st : McpLocalStateT) :
    mcp_local_state_uses_slots slot_ok st ->
    mcp_local_state_uses_slots slot_ok (mark_skipped_many slot_nos st).
  Proof.
    intros [Hlog Hfinalized].
    split.
    { apply mark_skipped_many_log_uses_slots; assumption. }
    { exact Hfinalized. }
  Qed.

  Lemma mark_skipped_many_log_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (slot_nos : list nat) (st : McpLocalStateT) :
    log_vectors_satisfy P (mls_log st) ->
    vectors_satisfy P (mls_finalized_vectors st) ->
    log_vectors_satisfy P (mls_log (mark_skipped_many slot_nos st)).
  Proof.
    unfold mark_skipped_many.
    simpl.
    apply flush_completed_log_vectors_satisfy.
  Qed.

  Lemma mark_skipped_many_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (slot_nos : list nat) (st : McpLocalStateT) :
    mcp_local_state_vectors_satisfy P st ->
    mcp_local_state_vectors_satisfy P (mark_skipped_many slot_nos st).
  Proof.
    intros [Hlog Hfinalized].
    split.
    { apply mark_skipped_many_log_vectors_satisfy; assumption. }
    { exact Hfinalized. }
  Qed.

  Lemma mark_skipped_many_log_resolution_wf
      (slot_nos : list nat) (st : McpLocalStateT) :
    (forall slot_no,
      In slot_no slot_nos ->
      slot_number_completed slot_no (mls_completed_slots st) = false) ->
    mcp_local_state_log_resolution_wf st ->
    mcp_local_state_log_resolution_wf
      (mark_skipped_many slot_nos st).
  Proof.
    unfold mark_skipped_many.
    intros Hexcluded [Hlog Hcover].
    simpl.
    assert
      (Hnew_skipped :
        forall slot_no,
          slot_number_completed
            slot_no (mls_completed_slots st) = true ->
          slot_number_skipped slot_no slot_nos = false).
    {
      intros slot_no Hcompleted.
      apply slot_number_skipped_false_of_completed_excluded
        with (completed:=mls_completed_slots st).
      { exact Hexcluded. }
      exact Hcompleted.
    }
    split.
    {
      apply flush_completed_log_slots_resolved.
      {
        apply log_slots_resolved_skipped_app.
        { exact Hnew_skipped. }
        exact Hlog.
      }
      {
        apply completed_slots_have_finalized_vectors_skipped_app.
        exact Hcover.
      }
    }
    {
      apply completed_slots_have_finalized_vectors_skipped_app.
      exact Hcover.
    }
  Qed.

  Lemma add_open_slot_preserves_log
      (s : SlotT) (st : McpLocalStateT) :
    mls_log (add_open_slot s st) = mls_log st.
  Proof.
    unfold add_open_slot.
    destruct (slot_opened s st); reflexivity.
  Qed.

  Lemma add_open_slot_finalized_vectors_wf
      (s : SlotT) (st : McpLocalStateT) :
    finalized_vectors_wf st ->
    finalized_vectors_wf (add_open_slot s st).
  Proof.
    unfold add_open_slot.
    destruct (slot_opened s st); simpl; auto.
  Qed.

  Lemma add_open_slot_local_state_wf
      (s : SlotT) (st : McpLocalStateT) :
    mcp_local_state_wf st ->
    mcp_local_state_wf (add_open_slot s st).
  Proof.
    intros [Hlog Hfinalized].
    split.
    {
      rewrite add_open_slot_preserves_log.
      exact Hlog.
    }
    {
      apply add_open_slot_finalized_vectors_wf.
      exact Hfinalized.
    }
  Qed.

  Lemma add_open_slot_uses_slots
      (slot_ok : SlotT -> Prop)
      (s : SlotT) (st : McpLocalStateT) :
    mcp_local_state_uses_slots slot_ok st ->
    mcp_local_state_uses_slots slot_ok (add_open_slot s st).
  Proof.
    intros [Hlog Hfinalized].
    split.
    {
      rewrite add_open_slot_preserves_log.
      exact Hlog.
    }
    {
      unfold finalized_vectors_use_slots, vectors_use_slots in *.
      unfold add_open_slot.
      destruct (slot_opened s st); simpl; exact Hfinalized.
    }
  Qed.

  Lemma add_open_slot_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (s : SlotT) (st : McpLocalStateT) :
    mcp_local_state_vectors_satisfy P st ->
    mcp_local_state_vectors_satisfy P (add_open_slot s st).
  Proof.
    intros [Hlog Hfinalized].
    split.
    {
      rewrite add_open_slot_preserves_log.
      exact Hlog.
    }
    {
      unfold add_open_slot.
      destruct (slot_opened s st); simpl; exact Hfinalized.
    }
  Qed.

  Lemma add_open_slot_log_resolution_wf
      (s : SlotT) (st : McpLocalStateT) :
    mcp_local_state_log_resolution_wf st ->
    mcp_local_state_log_resolution_wf (add_open_slot s st).
  Proof.
    unfold add_open_slot.
    destruct (slot_opened s st); simpl.
    { exact (fun Hresolution => Hresolution). }
    { exact (fun Hresolution => Hresolution). }
  Qed.

  Lemma open_slot_and_skip_lower_log_extends
      (s : SlotT) (st : McpLocalStateT) :
    log_extends
      (mls_log st)
      (mls_log (open_slot_and_skip_lower s st)).
  Proof.
    unfold open_slot_and_skip_lower.
    pose proof
      (mark_skipped_many_log_extends
         (implicit_skipped_numbers
            s
            (mls_open_slots (add_open_slot s st))
            (mls_completed_slots (add_open_slot s st)))
         (add_open_slot s st)) as Hextends.
    rewrite add_open_slot_preserves_log in Hextends.
    exact Hextends.
  Qed.

  Lemma open_slot_and_skip_lower_log_wf
      (s : SlotT) (st : McpLocalStateT) :
    log_wf (mls_log st) ->
    (forall pv,
      In pv (mls_finalized_vectors st) ->
      proposal_vector_wf pv) ->
    log_wf (mls_log (open_slot_and_skip_lower s st)).
  Proof.
    unfold open_slot_and_skip_lower, mark_skipped_many.
    intros Hlog Hfinalized.
    simpl.
    rewrite add_open_slot_preserves_log.
    apply flush_completed_log_wf.
    { exact Hlog. }
    intros pv Hin.
    unfold add_open_slot in Hin.
    destruct (slot_opened s st); simpl in Hin; eauto.
  Qed.

  Lemma open_slot_and_skip_lower_finalized_vectors_wf
      (s : SlotT) (st : McpLocalStateT) :
    finalized_vectors_wf st ->
    finalized_vectors_wf (open_slot_and_skip_lower s st).
  Proof.
    unfold open_slot_and_skip_lower.
    intros Hfinalized.
    apply mark_skipped_many_finalized_vectors_wf.
    apply add_open_slot_finalized_vectors_wf.
    exact Hfinalized.
  Qed.

  Lemma open_slot_and_skip_lower_local_state_wf
      (s : SlotT) (st : McpLocalStateT) :
    mcp_local_state_wf st ->
    mcp_local_state_wf (open_slot_and_skip_lower s st).
  Proof.
    intros [Hlog Hfinalized].
    split.
    { apply open_slot_and_skip_lower_log_wf; assumption. }
    { apply open_slot_and_skip_lower_finalized_vectors_wf; assumption. }
  Qed.

  Lemma open_slot_and_skip_lower_uses_slots
      (slot_ok : SlotT -> Prop)
      (s : SlotT) (st : McpLocalStateT) :
    mcp_local_state_uses_slots slot_ok st ->
    mcp_local_state_uses_slots slot_ok (open_slot_and_skip_lower s st).
  Proof.
    unfold open_slot_and_skip_lower.
    intros Huses.
    apply mark_skipped_many_uses_slots.
    apply add_open_slot_uses_slots.
    exact Huses.
  Qed.

  Lemma open_slot_and_skip_lower_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (s : SlotT) (st : McpLocalStateT) :
    mcp_local_state_vectors_satisfy P st ->
    mcp_local_state_vectors_satisfy P (open_slot_and_skip_lower s st).
  Proof.
    unfold open_slot_and_skip_lower.
    intros Hsatisfy.
    apply mark_skipped_many_vectors_satisfy.
    apply add_open_slot_vectors_satisfy.
    exact Hsatisfy.
  Qed.

  Lemma open_slot_and_skip_lower_log_resolution_wf
      (s : SlotT) (st : McpLocalStateT) :
    mcp_local_state_log_resolution_wf st ->
    mcp_local_state_log_resolution_wf (open_slot_and_skip_lower s st).
  Proof.
    unfold open_slot_and_skip_lower.
    intros Hresolution.
    apply mark_skipped_many_log_resolution_wf.
    {
      intros slot_no Hin.
      exact
        (implicit_skipped_numbers_not_completed
           s
           (mls_open_slots (add_open_slot s st))
           (mls_completed_slots (add_open_slot s st))
           slot_no Hin).
    }
    apply add_open_slot_log_resolution_wf.
    exact Hresolution.
  Qed.
End McpLocalStateProofs.

Section McpCommitOutputProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.

  Let SlotT : Type := Slot Validator.
  Let EntryT : Type := @Entry Validator Root.
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let McpLogT : Type := McpLog Validator Payload.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.

  Variable recover_proposals :
    SlotT -> list EntryT -> ProposalVectorT.

  Lemma emit_commit_outputs_log_extends
      (s : SlotT) (mb : MetaBlockT) (st : McpLocalStateT) :
    log_extends
      (mls_log st)
      (mls_log
         (snd
            (@emit_commit_outputs
               Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
               recover_proposals s mb st))).
  Proof.
    unfold emit_commit_outputs.
    simpl.
    apply flush_completed_log_extends.
  Qed.

  (**
    Completing a higher slot is not enough to make it externally visible in the
    log.  If the next slot number after the current log prefix is still neither
    completed nor skipped, [flush_completed_log] stops immediately: the handler
    emits finalization and completion outputs for [s], but the emitted log is
    exactly the old log.
  *)
  Lemma emit_commit_outputs_log_unchanged_when_next_unresolved
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    slot_number_resolved
      (S (last_log_slot_number (mls_log st)))
      (slot_number s :: mls_completed_slots st)
      (mls_skipped_slots st) = false ->
    outs =
      [ MOutputFinalized (recover_proposals s (metablock_entries mb));
        MOutputLog (mls_log st);
        MOutputCompleted (slot_number s) ] /\
    mls_log st' = mls_log st.
  Proof.
    intros Hemit Hunresolved.
    unfold emit_commit_outputs in Hemit.
    inversion Hemit; subst; clear Hemit.
    match goal with
    | |- context[flush_completed_log ?completed ?skipped ?finalized ?log] =>
        assert
          (Hflush :
            flush_completed_log completed skipped finalized log = log)
    end.
    {
      apply flush_completed_log_unresolved_next.
      exact Hunresolved.
    }
    rewrite Hflush.
    split; reflexivity.
  Qed.

  Lemma emit_commit_outputs_recovered_vector_not_logged_when_next_unresolved
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    slot_number_resolved
      (S (last_log_slot_number (mls_log st)))
      (slot_number s :: mls_completed_slots st)
      (mls_skipped_slots st) = false ->
    ~ log_contains_vector
        (recover_proposals s (metablock_entries mb)) (mls_log st) ->
    ~ log_contains_vector
        (recover_proposals s (metablock_entries mb)) (mls_log st').
  Proof.
    intros Hemit Hunresolved Hnot_logged Hlogged_after.
    destruct
      (emit_commit_outputs_log_unchanged_when_next_unresolved
         Hemit Hunresolved)
      as [_ Hlog].
    rewrite Hlog in Hlogged_after.
    exact (Hnot_logged Hlogged_after).
  Qed.

  Lemma emit_commit_outputs_log_wf
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    log_wf (mls_log st) ->
    proposal_vector_wf
      (recover_proposals s (metablock_entries mb)) ->
    (forall pv,
      In pv (mls_finalized_vectors st) ->
      proposal_vector_wf pv) ->
    log_wf (mls_log st').
  Proof.
    unfold emit_commit_outputs.
    intros Hemit Hlog Hpv_wf Hfinalized.
    inversion Hemit; subst; clear Hemit.
    simpl.
    apply flush_completed_log_wf.
    { exact Hlog. }
    intros pv Hin.
    simpl in Hin.
    destruct Hin as [Hin | Hin].
    {
      subst pv.
      exact Hpv_wf.
    }
    {
      apply Hfinalized.
      exact Hin.
    }
  Qed.

  Lemma emit_commit_outputs_finalized_vectors_wf
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    proposal_vector_wf
      (recover_proposals s (metablock_entries mb)) ->
    finalized_vectors_wf st ->
    finalized_vectors_wf st'.
  Proof.
    unfold emit_commit_outputs.
    intros Hemit Hpv_wf Hfinalized.
    inversion Hemit; subst; clear Hemit.
    simpl.
    intros pv Hin.
    destruct Hin as [Hin | Hin].
    {
      subst pv.
      exact Hpv_wf.
    }
    {
      apply Hfinalized.
      exact Hin.
    }
  Qed.

  Lemma emit_commit_outputs_local_state_wf
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    mcp_local_state_wf st ->
    proposal_vector_wf
      (recover_proposals s (metablock_entries mb)) ->
    mcp_local_state_wf st'.
  Proof.
    intros Hemit [Hlog Hfinalized] Hpv_wf.
    split.
    {
      eapply emit_commit_outputs_log_wf; eauto.
    }
    {
      eapply emit_commit_outputs_finalized_vectors_wf; eauto.
    }
  Qed.

  Lemma emit_commit_outputs_log_uses_slots
      (slot_ok : SlotT -> Prop)
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    log_uses_slots slot_ok (mls_log st) ->
    finalized_vectors_use_slots slot_ok st ->
    pv_slot (recover_proposals s (metablock_entries mb)) = s ->
    slot_ok s ->
    log_uses_slots slot_ok (mls_log st').
  Proof.
    unfold emit_commit_outputs.
    intros Hemit Hlog Hfinalized Hpv_slot Hslot.
    inversion Hemit; subst; clear Hemit.
    simpl.
    apply flush_completed_log_uses_slots.
    {
      exact Hlog.
    }
    {
      unfold finalized_vectors_use_slots, vectors_use_slots in *.
      intros pv Hin.
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      {
        subst pv.
        rewrite Hpv_slot.
        exact Hslot.
      }
      {
        apply Hfinalized.
        exact Hin.
      }
    }
  Qed.

  Lemma emit_commit_outputs_finalized_vectors_use_slots
      (slot_ok : SlotT -> Prop)
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    finalized_vectors_use_slots slot_ok st ->
    pv_slot (recover_proposals s (metablock_entries mb)) = s ->
    slot_ok s ->
    finalized_vectors_use_slots slot_ok st'.
  Proof.
    unfold emit_commit_outputs.
    intros Hemit Hfinalized Hpv_slot Hslot.
    inversion Hemit; subst; clear Hemit.
    unfold finalized_vectors_use_slots, vectors_use_slots in *.
    simpl.
    intros pv Hin.
    destruct Hin as [Hin | Hin].
    {
      subst pv.
      rewrite Hpv_slot.
      exact Hslot.
    }
    {
      apply Hfinalized.
      exact Hin.
    }
  Qed.

  Lemma emit_commit_outputs_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    mcp_local_state_uses_slots slot_ok st ->
    pv_slot (recover_proposals s (metablock_entries mb)) = s ->
    slot_ok s ->
    mcp_local_state_uses_slots slot_ok st'.
  Proof.
    intros Hemit [Hlog Hfinalized] Hpv_slot Hslot.
    split.
    {
      eapply emit_commit_outputs_log_uses_slots; eauto.
    }
    {
      eapply emit_commit_outputs_finalized_vectors_use_slots; eauto.
    }
  Qed.

  Lemma emit_commit_outputs_log_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    log_vectors_satisfy P (mls_log st) ->
    vectors_satisfy P (mls_finalized_vectors st) ->
    P (recover_proposals s (metablock_entries mb)) ->
    log_vectors_satisfy P (mls_log st').
  Proof.
    unfold emit_commit_outputs.
    intros Hemit Hlog Hfinalized Hpv.
    inversion Hemit; subst; clear Hemit.
    simpl.
    apply flush_completed_log_vectors_satisfy.
    {
      exact Hlog.
    }
    {
      intros pv Hin.
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      { subst pv.
        exact Hpv. }
      exact (Hfinalized pv Hin).
    }
  Qed.

  Lemma emit_commit_outputs_finalized_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    vectors_satisfy P (mls_finalized_vectors st) ->
    P (recover_proposals s (metablock_entries mb)) ->
    vectors_satisfy P (mls_finalized_vectors st').
  Proof.
    unfold emit_commit_outputs.
    intros Hemit Hfinalized Hpv.
    inversion Hemit; subst; clear Hemit.
    simpl.
    intros pv Hin.
    destruct Hin as [Hin | Hin].
    { subst pv.
      exact Hpv. }
    exact (Hfinalized pv Hin).
  Qed.

  Lemma emit_commit_outputs_local_state_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    mcp_local_state_vectors_satisfy P st ->
    P (recover_proposals s (metablock_entries mb)) ->
    mcp_local_state_vectors_satisfy P st'.
  Proof.
    intros Hemit [Hlog Hfinalized] Hpv.
    split.
    {
      eapply emit_commit_outputs_log_vectors_satisfy; eauto.
    }
    {
      eapply emit_commit_outputs_finalized_vectors_satisfy; eauto.
    }
  Qed.

  Lemma emit_commit_outputs_log_resolution_wf
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    mcp_local_state_log_resolution_wf st ->
    pv_slot (recover_proposals s (metablock_entries mb)) = s ->
    mcp_local_state_log_resolution_wf st'.
  Proof.
    unfold emit_commit_outputs.
    intros Hemit [Hlog_resolved Hcompleted_finalized] Hpv_slot.
    inversion Hemit; subst; clear Hemit.
    split.
    {
      simpl.
      apply flush_completed_log_slots_resolved.
      {
        apply log_slots_resolved_completed_cons.
        exact Hlog_resolved.
      }
      {
        apply completed_slots_have_finalized_vectors_cons.
        { rewrite Hpv_slot.
          reflexivity. }
        exact Hcompleted_finalized.
      }
    }
    {
      simpl.
      apply completed_slots_have_finalized_vectors_cons.
      { rewrite Hpv_slot.
        reflexivity. }
      exact Hcompleted_finalized.
    }
  Qed.

  Lemma emit_commit_outputs_completes_slot
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    slot_number_completed
      (slot_number s) (mls_completed_slots st') = true.
  Proof.
    unfold emit_commit_outputs.
    intros Hemit.
    inversion Hemit; subst; clear Hemit.
    simpl.
    apply slot_number_completed_cons_true.
  Qed.

  Lemma emit_commit_outputs_contains_completed_output
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    In (MOutputCompleted (slot_number s)) outs.
  Proof.
    unfold emit_commit_outputs.
    intros Hemit.
    inversion Hemit; subst; clear Hemit.
    simpl.
    right.
    right.
    left.
      reflexivity.
  Qed.

  Lemma emit_commit_outputs_exact_opened_slots_source
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    exact_opened_slots_source st outs st'.
  Proof.
    unfold emit_commit_outputs, exact_opened_slots_source.
    intros Hemit opened Hopened.
    inversion Hemit; subst; clear Hemit.
    simpl in Hopened.
    left.
    exact Hopened.
  Qed.

  Lemma emit_commit_outputs_completed_slots_source
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    completed_slots_source st outs st'.
  Proof.
    unfold emit_commit_outputs, completed_slots_source.
    intros Hemit slot_no Hcompleted.
    inversion Hemit; subst; clear Hemit.
    simpl in Hcompleted.
    apply slot_number_completed_cons_inv in Hcompleted.
    destruct Hcompleted as [Hnew | Hold].
    {
      subst slot_no.
      right.
      simpl.
      right.
      right.
      left.
      reflexivity.
    }
    {
      left.
      exact Hold.
    }
  Qed.

  Lemma emit_commit_outputs_opened_slots_source
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    opened_slots_source st outs st'.
  Proof.
    unfold emit_commit_outputs, opened_slots_source.
    intros Hemit slot_no Hopened.
    inversion Hemit; subst; clear Hemit.
    simpl in Hopened.
    left.
    exact Hopened.
  Qed.

  Lemma emit_commit_outputs_completed_slots_preserved
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    completed_slots_preserved st st'.
  Proof.
    unfold emit_commit_outputs.
    intros Hemit slot_no Hcompleted.
    inversion Hemit; subst; clear Hemit.
    simpl.
    rewrite Hcompleted.
    destruct (bool_decide (slot_number s = slot_no)); reflexivity.
  Qed.

  Lemma emit_commit_outputs_opened_slots_preserved
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    opened_slots_preserved st st'.
  Proof.
    unfold emit_commit_outputs.
    intros Hemit slot_no Hopened.
    inversion Hemit; subst; clear Hemit.
    simpl.
    exact Hopened.
  Qed.

  Lemma emit_commit_outputs_skipped_slots_preserved
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    skipped_slots_preserved st st'.
  Proof.
    unfold emit_commit_outputs.
    intros Hemit slot_no Hskipped.
    inversion Hemit; subst; clear Hemit.
    simpl.
    exact Hskipped.
  Qed.

  Lemma emit_commit_outputs_skipped_slots_source
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    skipped_slots_source st outs st'.
  Proof.
    unfold emit_commit_outputs, skipped_slots_source.
    intros Hemit slot_no Hskipped.
    inversion Hemit; subst; clear Hemit.
    simpl in Hskipped.
    left.
    exact Hskipped.
  Qed.

  Lemma emit_commit_outputs_skipped_slots_source_nil
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    skipped_slots_source st [] st'.
  Proof.
    unfold emit_commit_outputs, skipped_slots_source.
    intros Hemit slot_no Hskipped.
    inversion Hemit; subst; clear Hemit.
    simpl in Hskipped.
    left.
    exact Hskipped.
  Qed.

  Lemma emit_commit_outputs_log_output_matches_state
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (log : McpLogT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    In (MOutputLog log) outs ->
    log = mls_log st'.
  Proof.
    unfold emit_commit_outputs.
    intros Hemit Hin.
    inversion Hemit; subst; clear Hemit.
    simpl in Hin.
    destruct Hin as [Hin | [Hin | [Hin | []]]].
    { discriminate. }
    { inversion Hin.
      reflexivity. }
    { discriminate. }
  Qed.

  Lemma emit_commit_outputs_finalized_output_matches_state
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (pv : ProposalVectorT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    In (MOutputFinalized pv) outs ->
    In pv (mls_finalized_vectors st').
  Proof.
    unfold emit_commit_outputs.
    intros Hemit Hin.
    inversion Hemit; subst; clear Hemit.
    simpl in Hin.
    destruct Hin as [Hin | [Hin | [Hin | []]]].
    {
      inversion Hin; subst.
      simpl.
      left.
      reflexivity.
    }
    {
      discriminate.
    }
    {
      discriminate.
    }
  Qed.

  Lemma emit_commit_outputs_log_output_omits_recovered_vector_when_next_unresolved
      (s : SlotT) (mb : MetaBlockT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (log : McpLogT) :
    @emit_commit_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      recover_proposals s mb st = (outs, st') ->
    slot_number_resolved
      (S (last_log_slot_number (mls_log st)))
      (slot_number s :: mls_completed_slots st)
      (mls_skipped_slots st) = false ->
    ~ log_contains_vector
        (recover_proposals s (metablock_entries mb)) (mls_log st) ->
    In (MOutputLog log) outs ->
    ~ log_contains_vector
        (recover_proposals s (metablock_entries mb)) log.
  Proof.
    intros Hemit Hunresolved Hnot_logged Hlog_output Hlogged.
    pose proof
      (emit_commit_outputs_log_output_matches_state
         (s:=s) (mb:=mb) (st:=st) (st':=st') (outs:=outs)
         log Hemit Hlog_output)
      as Hlog_state.
    subst log.
    eapply emit_commit_outputs_recovered_vector_not_logged_when_next_unresolved;
      eauto.
  Qed.
End McpCommitOutputProofs.

Section McpCertifiedVectorProofs.
  Context {Validator Payload Root Sig FastCommitCert MvbaCert : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.

  Let SlotT : Type := Slot Validator.
  Let EntryT : Type := @Entry Validator Root.
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.

  Variable recovered : SlotT -> list EntryT -> ProposalVectorT -> Prop.
  Variable valid_fast_commit_certificate :
    SlotT -> list EntryT -> FastCommitCert -> bool.
  Variable valid_mvba_certificate :
    MetaBlockT -> MvbaCert -> bool.

  Inductive recovered_vector_certified : ProposalVectorT -> Prop :=
  | RecoveredVectorFast
      (s : SlotT) (entries : list EntryT) (cert : FastCommitCert)
      (vector : ProposalVectorT)
      (certificate_valid :
        valid_fast_commit_certificate s entries cert = true)
      (recovery_success : recovered s entries vector) :
      recovered_vector_certified vector
  | RecoveredVectorMvba
      (mb : MetaBlockT) (cert : MvbaCert)
      (vector : ProposalVectorT)
      (certificate_valid : valid_mvba_certificate mb cert = true)
      (recovery_success :
        recovered (metablock_slot mb) (metablock_entries mb) vector) :
      recovered_vector_certified vector.

  Lemma recovered_vector_certified_same_slot_identical
      (fast_certificate_agreement :
        forall s entries entries' cert cert',
          valid_fast_commit_certificate s entries cert = true ->
          valid_fast_commit_certificate s entries' cert' = true ->
          entries = entries')
      (mvba_certificate_agreement :
        forall mb mb' cert cert',
          valid_mvba_certificate mb cert = true ->
          valid_mvba_certificate mb' cert' = true ->
          metablock_slot mb = metablock_slot mb' ->
          metablock_entries mb = metablock_entries mb')
      (fast_mvba_certificate_agreement :
        forall s entries cert mb mvba_cert,
          valid_fast_commit_certificate s entries cert = true ->
          valid_mvba_certificate mb mvba_cert = true ->
          metablock_slot mb = s ->
          entries = metablock_entries mb)
      (recovered_slot :
        forall s entries vector, recovered s entries vector -> pv_slot vector = s)
      (recovered_agreement :
        forall s entries left right,
          recovered s entries left -> recovered s entries right -> left = right)
      (left right : ProposalVectorT) :
    recovered_vector_certified left ->
    recovered_vector_certified right ->
    pv_slot left = pv_slot right ->
    proposal_vectors_identical left right.
  Proof.
    intros Hleft Hright Hsame_slot.
    destruct Hleft as
      [s_left entries_left cert_left left Hfast_left Hrecovered_left
      |mb_left cert_left left Hmvba_left Hrecovered_left];
      destruct Hright as
      [s_right entries_right cert_right right Hfast_right Hrecovered_right
      |mb_right cert_right right Hmvba_right Hrecovered_right];
      rewrite (recovered_slot _ _ _ Hrecovered_left),
        (recovered_slot _ _ _ Hrecovered_right) in Hsame_slot;
      try subst s_right.
    {
      pose proof
        (fast_certificate_agreement
           s_left entries_left entries_right
           cert_left cert_right Hfast_left Hfast_right)
        as Hentries.
      subst entries_right.
      assert (left = right) by (eapply recovered_agreement; eauto).
      subst right. apply proposal_vectors_identical_refl.
    }
    {
      pose proof
        (fast_mvba_certificate_agreement
           s_left entries_left cert_left mb_right cert_right
           Hfast_left Hmvba_right (eq_sym Hsame_slot))
        as Hentries.
      rewrite Hsame_slot, Hentries in Hrecovered_left.
      assert (left = right) by (eapply recovered_agreement; eauto).
      subst right. apply proposal_vectors_identical_refl.
    }
    {
      pose proof
        (fast_mvba_certificate_agreement
           (metablock_slot mb_left) entries_right cert_right mb_left cert_left
           Hfast_right Hmvba_left eq_refl)
        as Hentries.
      rewrite Hentries in Hrecovered_right.
      assert (left = right) by (eapply recovered_agreement; eauto).
      subst right. apply proposal_vectors_identical_refl.
    }
    {
      pose proof
        (mvba_certificate_agreement
           mb_left mb_right cert_left cert_right
           Hmvba_left Hmvba_right Hsame_slot)
        as Hentries.
      rewrite Hentries, Hsame_slot in Hrecovered_left.
      assert (left = right) by (eapply recovered_agreement; eauto).
      subst right. apply proposal_vectors_identical_refl.
    }
  Qed.
End McpCertifiedVectorProofs.

Section McpResolvedLogConsistencyProofs.
  Context {Validator Payload Root Sig FastCommitCert MvbaCert : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.

  Let SlotT : Type := Slot Validator.
  Let EntryT : Type := @Entry Validator Root.
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpLogT : Type := McpLog Validator Payload.

  Variable recovered : SlotT -> list EntryT -> ProposalVectorT -> Prop.
  Variable valid_fast_commit_certificate :
    SlotT -> list EntryT -> FastCommitCert -> bool.
  Variable valid_mvba_certificate :
    MetaBlockT -> MvbaCert -> bool.

  Definition completed_skipped_cross_conflict_free
      (completed skipped : list nat) : Prop :=
    forall slot_no,
      slot_number_completed slot_no completed = true ->
      slot_number_skipped slot_no skipped = true ->
      False.

  Lemma logs_consistent_from_resolved_certified_from
      (slot_ok : SlotT -> Prop)
      (slot_ok_same_number :
        forall s s',
          slot_ok s ->
          slot_ok s' ->
          slot_number s = slot_number s' ->
          s = s')
      (fast_certificate_agreement :
        forall s entries entries' cert cert',
          valid_fast_commit_certificate s entries cert = true ->
          valid_fast_commit_certificate s entries' cert' = true ->
          entries = entries')
      (mvba_certificate_agreement :
        forall mb mb' cert cert',
          valid_mvba_certificate mb cert = true ->
          valid_mvba_certificate mb' cert' = true ->
          metablock_slot mb = metablock_slot mb' ->
          metablock_entries mb = metablock_entries mb')
      (fast_mvba_certificate_agreement :
        forall s entries cert mb mvba_cert,
          valid_fast_commit_certificate s entries cert = true ->
          valid_mvba_certificate mb mvba_cert = true ->
          metablock_slot mb = s ->
          entries = metablock_entries mb)
      (recovered_slot :
        forall s entries vector, recovered s entries vector -> pv_slot vector = s)
      (recovered_agreement :
        forall s entries left right,
          recovered s entries left -> recovered s entries right -> left = right)
      (previous : nat)
      (left right : McpLogT)
      (completed_left skipped_left completed_right skipped_right : list nat) :
    log_slots_resolved_from previous left completed_left skipped_left ->
    log_slots_resolved_from previous right completed_right skipped_right ->
    strictly_increasing_slot_numbers_from previous left ->
    strictly_increasing_slot_numbers_from previous right ->
    log_uses_slots slot_ok left ->
    log_uses_slots slot_ok right ->
    log_vectors_satisfy
      (recovered_vector_certified
         recovered valid_fast_commit_certificate
         valid_mvba_certificate) left ->
    log_vectors_satisfy
      (recovered_vector_certified
         recovered valid_fast_commit_certificate
         valid_mvba_certificate) right ->
    completed_skipped_cross_conflict_free completed_left skipped_right ->
    completed_skipped_cross_conflict_free completed_right skipped_left ->
    logs_consistent left right.
  Proof.
    revert previous right.
    induction left as [|pv_left left IH];
      intros previous right Hresolved_left Hresolved_right
        Hwf_left Hwf_right
        Huses_left Huses_right Hcert_left Hcert_right
        Hleft_completed_right_skipped Hright_completed_left_skipped.
    {
      simpl.
      exact I.
    }
    destruct right as [|pv_right right].
    {
      simpl.
      exact I.
    }
    simpl in Hresolved_left, Hresolved_right.
    simpl in Hwf_left, Hwf_right.
    destruct Hresolved_left as
      [Hskipped_left
        [Hcompleted_left [_ Hresolved_left]]].
    destruct Hresolved_right as
      [Hskipped_right
        [Hcompleted_right [_ Hresolved_right]]].
    destruct Hwf_left as [Hprevious_left [_ Hwf_left]].
    destruct Hwf_right as [Hprevious_right [_ Hwf_right]].
    assert
      (Hsame_slot_number :
        slot_number (pv_slot pv_left) =
        slot_number (pv_slot pv_right)).
    {
      destruct
        (Nat.ltb
           (slot_number (pv_slot pv_left))
           (slot_number (pv_slot pv_right))) eqn:Hlt.
      {
        apply Nat.ltb_lt in Hlt.
        exfalso.
        eapply Hleft_completed_right_skipped.
        { exact Hcompleted_left. }
        apply Hskipped_right; lia.
      }
      destruct
        (Nat.ltb
           (slot_number (pv_slot pv_right))
           (slot_number (pv_slot pv_left))) eqn:Hgt.
      {
        apply Nat.ltb_lt in Hgt.
        exfalso.
        eapply Hright_completed_left_skipped.
        { exact Hcompleted_right. }
        apply Hskipped_left; lia.
      }
      apply Nat.ltb_ge in Hlt.
      apply Nat.ltb_ge in Hgt.
      lia.
    }
    assert (Hsame_slot : pv_slot pv_left = pv_slot pv_right).
    {
      apply slot_ok_same_number.
      {
        apply Huses_left.
        simpl.
        left.
        reflexivity.
      }
      {
        apply Huses_right.
        simpl.
        left.
        reflexivity.
      }
      exact Hsame_slot_number.
    }
    simpl.
    split.
    {
      eapply recovered_vector_certified_same_slot_identical; eauto.
      {
        apply Hcert_left.
        simpl.
        left.
        reflexivity.
      }
      {
        apply Hcert_right.
        simpl.
        left.
        reflexivity.
      }
    }
    eapply IH.
    {
      exact Hresolved_left.
    }
    {
      rewrite <- Hsame_slot_number in Hresolved_right.
      exact Hresolved_right.
    }
    {
      exact Hwf_left.
    }
    {
      rewrite <- Hsame_slot_number in Hwf_right.
      exact Hwf_right.
    }
    {
      intros pv Hin.
      apply Huses_left.
      simpl.
      right.
      exact Hin.
    }
    {
      intros pv Hin.
      apply Huses_right.
      simpl.
      right.
      exact Hin.
    }
    {
      intros pv Hin.
      apply Hcert_left.
      simpl.
      right.
      exact Hin.
    }
    {
      intros pv Hin.
      apply Hcert_right.
      simpl.
      right.
      exact Hin.
    }
    { exact Hleft_completed_right_skipped. }
    { exact Hright_completed_left_skipped. }
  Qed.

  Lemma logs_consistent_from_resolved_certified
      (slot_ok : SlotT -> Prop)
      (slot_ok_same_number :
        forall s s',
          slot_ok s ->
          slot_ok s' ->
          slot_number s = slot_number s' ->
          s = s')
      (fast_certificate_agreement :
        forall s entries entries' cert cert',
          valid_fast_commit_certificate s entries cert = true ->
          valid_fast_commit_certificate s entries' cert' = true ->
          entries = entries')
      (mvba_certificate_agreement :
        forall mb mb' cert cert',
          valid_mvba_certificate mb cert = true ->
          valid_mvba_certificate mb' cert' = true ->
          metablock_slot mb = metablock_slot mb' ->
          metablock_entries mb = metablock_entries mb')
      (fast_mvba_certificate_agreement :
        forall s entries cert mb mvba_cert,
          valid_fast_commit_certificate s entries cert = true ->
          valid_mvba_certificate mb mvba_cert = true ->
          metablock_slot mb = s ->
          entries = metablock_entries mb)
      (recovered_slot :
        forall s entries vector, recovered s entries vector -> pv_slot vector = s)
      (recovered_agreement :
        forall s entries left right,
          recovered s entries left -> recovered s entries right -> left = right)
      (left right : McpLogT)
      (completed_left skipped_left completed_right skipped_right : list nat) :
    log_slots_resolved left completed_left skipped_left ->
    log_slots_resolved right completed_right skipped_right ->
    log_wf left ->
    log_wf right ->
    log_uses_slots slot_ok left ->
    log_uses_slots slot_ok right ->
    log_vectors_satisfy
      (recovered_vector_certified
         recovered valid_fast_commit_certificate
         valid_mvba_certificate) left ->
    log_vectors_satisfy
      (recovered_vector_certified
         recovered valid_fast_commit_certificate
         valid_mvba_certificate) right ->
    completed_skipped_cross_conflict_free completed_left skipped_right ->
    completed_skipped_cross_conflict_free completed_right skipped_left ->
    logs_consistent left right.
  Proof.
    unfold log_slots_resolved.
    intros.
    eapply logs_consistent_from_resolved_certified_from; eauto.
  Qed.
End McpResolvedLogConsistencyProofs.

Section McpTimerHandlerProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Share}.
  Context `{!EqDecision Sig}.

  Let SlotT : Type := Slot Validator.
  Let ProposalT : Type := Proposal Validator Payload.
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let CommitVoteRecordT : Type :=
    @CommitVoteRecord Validator Root Share Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let McpTimerT : Type := @McpTimer Validator.
  Let McpSlotStateT : Type :=
    @McpSlotState Validator Root Chunk MerkleProof Share Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.

  Variable validators : list Validator.
  Variable network_delta phase_gap : nat.
  Variable proposal_root : ProposalT -> Root.
  Variable proposal_chunk : ProposalT -> Validator -> Chunk.
  Variable proposal_merkle_proof : ProposalT -> Validator -> MerkleProof.
  Variable fallback_reencoded_chunk :
    SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> Chunk.
  Variable fallback_reencoded_merkle_proof :
    SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> MerkleProof.
  Variable decrypt_share : Validator -> SlotT -> Share.
  Variable fallback_decoded_root :
    Validator -> SlotT -> Validator ->
    list VoteMessageT -> list ChunkMessageT -> option (Root * Sig).
  Variable sign_proposal_root : Validator -> SlotT -> Root -> Sig.
  Variable sign_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_slot : Validator -> SlotT -> Sig.
  Variable sign_commit_entries :
    Validator -> SlotT -> list EntryT -> Sig.
  Variable valid_commit_vote : Validator -> CommitVoteRecordT -> bool.
  Variable valid_fast_metablock : MetaBlockT -> bool.
  Variable valid_mvba_input : MetaBlockT -> bool.
  Variable try_fast_commit_certificate :
    SlotT -> list EntryT -> list CommitVoteRecordT ->
    option FastCommitCert.
  Variable try_fallback_metablock :
    SlotT -> list FallbackVoteMessageT -> option MetaBlockT.

  Lemma partition_due_proposals_sends_due_proposal
      (me : Validator) (now : LocalTime) (st : McpLocalStateT)
      (pending : list ProposalT)
      (remaining : list ProposalT) (sent : list (Validator * McpMessageT))
      (proposal : ProposalT) (msg : Validator * McpMessageT) :
    partition_due_proposals
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof sign_proposal_root
      me now st pending = (remaining, sent) ->
    In proposal pending ->
    slot_resolved (proposal_slot proposal) st = false ->
    own_slot_proposal me proposal = true ->
    active_participating (proposal_slot proposal) st = true ->
    slot_start network_delta (proposal_slot proposal) <= now ->
    In msg
      (dissemination_messages
         validators proposal_root proposal_chunk proposal_merkle_proof
         sign_proposal_root proposal) ->
    In msg sent.
  Proof.
    revert remaining sent proposal msg.
    induction pending as [|head rest IH];
      intros remaining sent proposal msg Hpartition Hin Hresolved
        Hown Hactive Hstart Hmsg; simpl in Hin.
    {
      contradiction.
    }
    simpl in Hpartition.
    destruct
      (partition_due_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root
         me now st rest) as [remaining_rest sent_rest] eqn:Hrest.
    destruct Hin as [Heq | Hin].
    {
      subst head.
      rewrite bool_decide_eq_false_2 in Hpartition by congruence.
      rewrite bool_decide_eq_true_2 in Hpartition
        by (repeat split; assumption).
      inversion Hpartition; subst; clear Hpartition.
      apply in_or_app.
      left.
      exact Hmsg.
    }
    destruct (bool_decide (slot_resolved (proposal_slot head) st = true)).
    {
      inversion Hpartition; subst; clear Hpartition.
      eapply IH; eauto.
    }
    destruct
      (bool_decide
         (own_slot_proposal me head = true /\
          active_participating (proposal_slot head) st = true /\
          slot_start network_delta (proposal_slot head) <= now)).
    {
      inversion Hpartition; subst; clear Hpartition.
      apply in_or_app.
      right.
      eapply IH; eauto.
    }
    {
      inversion Hpartition; subst; clear Hpartition.
      eapply IH; eauto.
    }
  Qed.

  Lemma partition_slot_start_proposals_sends_due_proposal
      (me : Validator) (now : LocalTime) (timer_slot : SlotT)
      (st : McpLocalStateT) (pending : list ProposalT)
      (remaining : list ProposalT) (sent : list (Validator * McpMessageT))
      (proposal : ProposalT) (msg : Validator * McpMessageT) :
    partition_slot_start_proposals
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof sign_proposal_root
      me now timer_slot st pending = (remaining, sent) ->
    In proposal pending ->
    proposal_slot proposal = timer_slot ->
    slot_resolved (proposal_slot proposal) st = false ->
    own_slot_proposal me proposal = true ->
    active_participating (proposal_slot proposal) st = true ->
    slot_start network_delta (proposal_slot proposal) <= now ->
    In msg
      (dissemination_messages
         validators proposal_root proposal_chunk proposal_merkle_proof
         sign_proposal_root proposal) ->
    In msg sent.
  Proof.
    revert remaining sent proposal msg.
    induction pending as [|head rest IH];
      intros remaining sent proposal msg Hpartition Hin Hslot Hresolved
        Hown Hactive Hstart Hmsg; simpl in Hin.
    {
      contradiction.
    }
    simpl in Hpartition.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root
         me now timer_slot st rest)
      as [remaining_rest sent_rest] eqn:Hrest.
    destruct Hin as [Heq | Hin].
    {
      subst head.
      rewrite bool_decide_eq_true_2 in Hpartition by exact Hslot.
      rewrite bool_decide_eq_false_2 in Hpartition by congruence.
      rewrite bool_decide_eq_true_2 in Hpartition
        by (repeat split; assumption).
      inversion Hpartition; subst; clear Hpartition.
      apply in_or_app.
      left.
      exact Hmsg.
    }
    destruct (bool_decide (proposal_slot head = timer_slot)).
    {
      destruct
        (bool_decide (slot_resolved (proposal_slot head) st = true)).
      {
        inversion Hpartition; subst; clear Hpartition.
        eapply IH; eauto.
      }
      destruct
        (bool_decide
           (own_slot_proposal me head = true /\
            active_participating (proposal_slot head) st = true /\
            slot_start network_delta (proposal_slot head) <= now)).
      {
        inversion Hpartition; subst; clear Hpartition.
        apply in_or_app.
        right.
        eapply IH; eauto.
      }
      {
        inversion Hpartition; subst; clear Hpartition.
        eapply IH; eauto.
      }
    }
    {
      inversion Hpartition; subst; clear Hpartition.
      eapply IH; eauto.
    }
  Qed.

  Lemma slot_start_timer_step_sends_due_pending_proposal
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT)
      (proposal : ProposalT) (msg : Validator * McpMessageT) :
    In proposal (mls_pending_proposals st) ->
    proposal_slot proposal = s ->
    slot_resolved (proposal_slot proposal) st = false ->
    own_slot_proposal me proposal = true ->
    active_participating (proposal_slot proposal) st = true ->
    slot_start network_delta (proposal_slot proposal) <= now ->
    In msg
      (dissemination_messages
         validators proposal_root proposal_chunk proposal_merkle_proof
         sign_proposal_root proposal) ->
    let '(_, _, sent, _) :=
      @slot_start_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta proposal_root proposal_chunk
        proposal_merkle_proof sign_proposal_root me now s st in
    In msg sent.
  Proof.
    intros Hin Hslot Hresolved Hown Hactive Hstart Hmsg.
    unfold slot_start_timer_step.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root
         me now s st (mls_pending_proposals st))
      as [remaining sent] eqn:Hpartition.
    simpl.
    eapply partition_slot_start_proposals_sends_due_proposal; eauto.
  Qed.

  Lemma slot_phase_step_preserves_log
      (me : Validator) (now : nat) (s : SlotT)
      (st : McpLocalStateT) :
    let '(_, st', _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    mls_log st' = mls_log st.
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st) eqn:Hactive.
    { destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s st)) as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      reflexivity. }
    reflexivity.
  Qed.

  Lemma slot_phase_step_finalized_vectors_wf
      (me : Validator) (now : nat) (s : SlotT)
      (st : McpLocalStateT) :
    finalized_vectors_wf st ->
    let '(_, st', _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    finalized_vectors_wf st'.
  Proof.
    unfold slot_phase_step.
    intros Hfinalized.
    destruct (active_participating s st) eqn:Hactive; simpl.
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s st)) as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      apply put_slot_state_finalized_vectors_wf.
      exact Hfinalized.
    }
    exact Hfinalized.
  Qed.

  Lemma slot_phase_step_local_state_wf
      (me : Validator) (now : nat) (s : SlotT)
      (st : McpLocalStateT) :
    mcp_local_state_wf st ->
    let '(_, st', _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    mcp_local_state_wf st'.
  Proof.
    pose proof (slot_phase_step_preserves_log me now s st) as Hlog.
    pose proof
      (slot_phase_step_finalized_vectors_wf
         me now s (st:=st)) as Hfinalized.
    destruct
      (@slot_phase_step
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share fallback_decoded_root sign_entry
         sign_fallback_entry sign_fallback_slot valid_fast_metablock
         valid_mvba_input try_fallback_metablock me now s st)
      as [[outs st'] sent].
    simpl in Hlog, Hfinalized.
    intros [Hlog_wf Hfinalized_wf].
    split.
    {
      rewrite Hlog.
      exact Hlog_wf.
    }
    {
      apply Hfinalized.
      exact Hfinalized_wf.
    }
  Qed.

  Lemma slot_phase_step_finalized_vectors_use_slots
      (slot_ok : SlotT -> Prop)
      (me : Validator) (now : nat) (s : SlotT)
      (st : McpLocalStateT) :
    finalized_vectors_use_slots slot_ok st ->
    let '(_, st', _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    finalized_vectors_use_slots slot_ok st'.
  Proof.
    unfold slot_phase_step.
    intros Hfinalized.
    destruct (active_participating s st) eqn:Hactive; simpl.
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s st)) as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      exact Hfinalized.
    }
    exact Hfinalized.
  Qed.

  Lemma slot_phase_step_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (me : Validator) (now : nat) (s : SlotT)
      (st : McpLocalStateT) :
    mcp_local_state_uses_slots slot_ok st ->
    let '(_, st', _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    mcp_local_state_uses_slots slot_ok st'.
  Proof.
    unfold slot_phase_step.
    intros Huses.
    destruct (active_participating s st) eqn:Hactive; simpl.
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s st)) as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      apply put_slot_state_uses_slots.
      exact Huses.
    }
    exact Huses.
  Qed.

  Lemma slot_phase_step_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (me : Validator) (now : nat) (s : SlotT)
      (st : McpLocalStateT) :
    mcp_local_state_vectors_satisfy P st ->
    let '(_, st', _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    mcp_local_state_vectors_satisfy P st'.
  Proof.
    unfold slot_phase_step.
    intros Hsatisfy.
    destruct (active_participating s st) eqn:Hactive; simpl.
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s st)) as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      apply put_slot_state_vectors_satisfy.
      exact Hsatisfy.
    }
    exact Hsatisfy.
  Qed.

  Lemma slot_phase_step_log_resolution_wf
      (me : Validator) (now : nat) (s : SlotT)
      (st : McpLocalStateT) :
    mcp_local_state_log_resolution_wf st ->
    let '(_, st', _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    mcp_local_state_log_resolution_wf st'.
  Proof.
    unfold slot_phase_step.
    intros Hresolution.
    destruct (active_participating s st) eqn:Hactive; simpl.
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s st)) as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      apply put_slot_state_log_resolution_wf.
      exact Hresolution.
    }
    exact Hresolution.
  Qed.

  Lemma slot_phase_step_completed_slots_source
      (me : Validator) (now : nat) (s : SlotT)
      (st : McpLocalStateT) :
    let '(outs, st', _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    completed_slots_source st outs st'.
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st) eqn:Hactive; simpl.
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s st)) as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      apply completed_slots_source_weaken_outputs.
      apply put_slot_state_completed_slots_source.
    }
    intros slot_no Hcompleted.
    left.
    exact Hcompleted.
  Qed.

  Lemma slot_phase_step_opened_slots_source
      (me : Validator) (now : nat) (s : SlotT)
      (st : McpLocalStateT) :
    let '(outs, st', _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    opened_slots_source st outs st'.
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st) eqn:Hactive; simpl.
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s st)) as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      apply opened_slots_source_weaken_outputs.
      apply put_slot_state_opened_slots_source.
    }
    intros slot_no Hopened.
    left.
    exact Hopened.
  Qed.

  Lemma slot_phase_step_completed_slots_preserved
      (me : Validator) (now : nat) (s : SlotT)
      (st : McpLocalStateT) :
    let '(_, st', _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    completed_slots_preserved st st'.
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st) eqn:Hactive; simpl.
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s st)) as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      apply put_slot_state_completed_slots_preserved.
    }
    apply completed_slots_preserved_refl.
  Qed.

  Lemma slot_phase_step_opened_slots_preserved
      (me : Validator) (now : nat) (s : SlotT)
      (st : McpLocalStateT) :
    let '(_, st', _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    opened_slots_preserved st st'.
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st) eqn:Hactive; simpl.
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s st)) as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      apply put_slot_state_opened_slots_preserved.
    }
    apply opened_slots_preserved_refl.
  Qed.

  Lemma slot_phase_step_skipped_slots_preserved
      (me : Validator) (now : nat) (s : SlotT)
      (st : McpLocalStateT) :
    let '(_, st', _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    skipped_slots_preserved st st'.
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st) eqn:Hactive; simpl.
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s st)) as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      apply put_slot_state_skipped_slots_preserved.
    }
    apply skipped_slots_preserved_refl.
  Qed.

  Lemma slot_phase_step_skipped_slots_source_nil
      (me : Validator) (now : nat) (s : SlotT)
      (st : McpLocalStateT) :
    let '(_, st', _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    skipped_slots_source st [] st'.
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st) eqn:Hactive; simpl.
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s st)) as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      apply put_slot_state_skipped_slots_source.
    }
    intros slot_no Hskipped.
    left.
    exact Hskipped.
  Qed.

  Lemma slot_phase_step_skipped_slots_source
      (me : Validator) (now : nat) (s : SlotT)
      (st : McpLocalStateT) :
    let '(outs, st', _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    skipped_slots_source st outs st'.
  Proof.
    pose proof (slot_phase_step_skipped_slots_source_nil me now s st)
      as Hsource.
    destruct
      (@slot_phase_step
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share fallback_decoded_root sign_entry
         sign_fallback_entry sign_fallback_slot valid_fast_metablock
         valid_mvba_input try_fallback_metablock me now s st)
      as [[outs st'] sent].
    simpl in Hsource |- *.
    apply skipped_slots_source_weaken_outputs.
    exact Hsource.
  Qed.

  Lemma slot_start_timer_step_preserves_log
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @slot_start_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta proposal_root proposal_chunk
        proposal_merkle_proof sign_proposal_root me now s st in
    mls_log st' = mls_log st.
  Proof.
    unfold slot_start_timer_step.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root me now s st
         (mls_pending_proposals st)) as [remaining sent].
    simpl.
    reflexivity.
  Qed.

  Lemma slot_start_timer_step_finalized_vectors_wf
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) :
    finalized_vectors_wf st ->
    let '(_, st', _, _) :=
      @slot_start_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta proposal_root proposal_chunk
        proposal_merkle_proof sign_proposal_root me now s st in
    finalized_vectors_wf st'.
  Proof.
    unfold slot_start_timer_step.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root me now s st
         (mls_pending_proposals st)) as [remaining sent].
    simpl.
    apply set_pending_proposals_finalized_vectors_wf.
  Qed.

  Lemma slot_start_timer_step_local_state_wf
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) :
    mcp_local_state_wf st ->
    let '(_, st', _, _) :=
      @slot_start_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta proposal_root proposal_chunk
        proposal_merkle_proof sign_proposal_root me now s st in
    mcp_local_state_wf st'.
  Proof.
    pose proof (slot_start_timer_step_preserves_log me now s st) as Hlog.
    pose proof
      (slot_start_timer_step_finalized_vectors_wf
         me now s (st:=st))
      as Hfinalized.
    destruct
      (@slot_start_timer_step
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root me now s st)
      as [[[outs st'] sent] timer_commands].
    simpl in Hlog, Hfinalized.
    intros [Hlog_wf Hfinalized_wf].
    split.
    {
      rewrite Hlog.
      exact Hlog_wf.
    }
    {
      apply Hfinalized.
      exact Hfinalized_wf.
    }
  Qed.

  Lemma slot_start_timer_step_finalized_vectors_use_slots
      (slot_ok : SlotT -> Prop)
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) :
    finalized_vectors_use_slots slot_ok st ->
    let '(_, st', _, _) :=
      @slot_start_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta proposal_root proposal_chunk
        proposal_merkle_proof sign_proposal_root me now s st in
    finalized_vectors_use_slots slot_ok st'.
  Proof.
    unfold slot_start_timer_step.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root me now s st
         (mls_pending_proposals st)) as [remaining sent].
    simpl.
    exact (fun Huses => Huses).
  Qed.

  Lemma slot_start_timer_step_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) :
    mcp_local_state_uses_slots slot_ok st ->
    let '(_, st', _, _) :=
      @slot_start_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta proposal_root proposal_chunk
        proposal_merkle_proof sign_proposal_root me now s st in
    mcp_local_state_uses_slots slot_ok st'.
  Proof.
    unfold slot_start_timer_step.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root me now s st
         (mls_pending_proposals st)) as [remaining sent].
    simpl.
    apply set_pending_proposals_uses_slots.
  Qed.

  Lemma slot_start_timer_step_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) :
    mcp_local_state_vectors_satisfy P st ->
    let '(_, st', _, _) :=
      @slot_start_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta proposal_root proposal_chunk
        proposal_merkle_proof sign_proposal_root me now s st in
    mcp_local_state_vectors_satisfy P st'.
  Proof.
    unfold slot_start_timer_step.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root me now s st
         (mls_pending_proposals st)) as [remaining sent].
    simpl.
    apply set_pending_proposals_vectors_satisfy.
  Qed.

  Lemma slot_start_timer_step_log_resolution_wf
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) :
    mcp_local_state_log_resolution_wf st ->
    let '(_, st', _, _) :=
      @slot_start_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta proposal_root proposal_chunk
        proposal_merkle_proof sign_proposal_root me now s st in
    mcp_local_state_log_resolution_wf st'.
  Proof.
    unfold slot_start_timer_step.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root me now s st
         (mls_pending_proposals st)) as [remaining sent].
    simpl.
    apply set_pending_proposals_log_resolution_wf.
  Qed.

  Lemma slot_start_timer_step_completed_slots_source
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) :
    let '(outs, st', _, _) :=
      @slot_start_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta proposal_root proposal_chunk
        proposal_merkle_proof sign_proposal_root me now s st in
    completed_slots_source st outs st'.
  Proof.
    unfold slot_start_timer_step.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root me now s st
         (mls_pending_proposals st)) as [remaining sent].
    simpl.
    apply set_pending_proposals_completed_slots_source.
  Qed.

  Lemma slot_start_timer_step_opened_slots_source
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) :
    let '(outs, st', _, _) :=
      @slot_start_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta proposal_root proposal_chunk
        proposal_merkle_proof sign_proposal_root me now s st in
    opened_slots_source st outs st'.
  Proof.
    unfold slot_start_timer_step.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root me now s st
         (mls_pending_proposals st)) as [remaining sent].
    simpl.
    apply set_pending_proposals_opened_slots_source.
  Qed.

  Lemma slot_start_timer_step_completed_slots_preserved
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @slot_start_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta proposal_root proposal_chunk
        proposal_merkle_proof sign_proposal_root me now s st in
    completed_slots_preserved st st'.
  Proof.
    unfold slot_start_timer_step.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root me now s st
         (mls_pending_proposals st)) as [remaining sent].
    simpl.
    apply set_pending_proposals_completed_slots_preserved.
  Qed.

  Lemma slot_start_timer_step_opened_slots_preserved
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @slot_start_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta proposal_root proposal_chunk
        proposal_merkle_proof sign_proposal_root me now s st in
    opened_slots_preserved st st'.
  Proof.
    unfold slot_start_timer_step.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root me now s st
         (mls_pending_proposals st)) as [remaining sent].
    simpl.
    apply set_pending_proposals_opened_slots_preserved.
  Qed.

  Lemma slot_start_timer_step_skipped_slots_preserved
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @slot_start_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta proposal_root proposal_chunk
        proposal_merkle_proof sign_proposal_root me now s st in
    skipped_slots_preserved st st'.
  Proof.
    unfold slot_start_timer_step.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root me now s st
         (mls_pending_proposals st)) as [remaining sent].
    simpl.
    apply set_pending_proposals_skipped_slots_preserved.
  Qed.

  Lemma slot_start_timer_step_skipped_slots_source
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) :
    let '(outs, st', _, _) :=
      @slot_start_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta proposal_root proposal_chunk
        proposal_merkle_proof sign_proposal_root me now s st in
    skipped_slots_source st outs st'.
  Proof.
    unfold slot_start_timer_step.
    destruct
      (partition_slot_start_proposals
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root me now s st
         (mls_pending_proposals st)) as [remaining sent].
    simpl.
    apply set_pending_proposals_skipped_slots_source.
  Qed.

  Lemma slot_phase_timer_step_preserves_log
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @slot_phase_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock me now tm st in
    mls_log st' = mls_log st.
  Proof.
    destruct tm as [s|s|s|s]; simpl.
    { apply slot_start_timer_step_preserves_log. }
    all:
      pose proof
        (slot_phase_step_preserves_log me now s st) as Hpreserves;
      destruct
        (@slot_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock me now s st)
        as [[outs st'] sent];
      simpl in *;
      exact Hpreserves.
  Qed.

  Lemma slot_phase_timer_step_local_state_wf
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    mcp_local_state_wf st ->
    let '(_, st', _, _) :=
      @slot_phase_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock me now tm st in
    mcp_local_state_wf st'.
  Proof.
    destruct tm as [s|s|s|s]; simpl.
    { apply slot_start_timer_step_local_state_wf. }
    all:
      pose proof
        (slot_phase_step_local_state_wf me now s (st:=st)) as Hwf;
      destruct
        (@slot_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock me now s st)
        as [[outs st'] sent];
      simpl in Hwf |- *;
      exact Hwf.
  Qed.

  Lemma slot_phase_timer_step_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    mcp_local_state_uses_slots slot_ok st ->
    let '(_, st', _, _) :=
      @slot_phase_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock me now tm st in
    mcp_local_state_uses_slots slot_ok st'.
  Proof.
    destruct tm as [s|s|s|s]; simpl.
    { apply slot_start_timer_step_local_state_uses_slots. }
    all:
      pose proof
        (slot_phase_step_local_state_uses_slots
           (slot_ok:=slot_ok) me now s) as Huses;
      specialize (Huses st);
      destruct
        (@slot_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock me now s st)
        as [[outs st'] sent];
      simpl in Huses |- *;
      exact Huses.
  Qed.

  Lemma slot_phase_timer_step_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    mcp_local_state_vectors_satisfy P st ->
    let '(_, st', _, _) :=
      @slot_phase_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock me now tm st in
    mcp_local_state_vectors_satisfy P st'.
  Proof.
    destruct tm as [s|s|s|s]; simpl.
    { apply slot_start_timer_step_vectors_satisfy. }
    all:
      pose proof
        (slot_phase_step_vectors_satisfy
           (P:=P) me now s) as Hsatisfy;
      specialize (Hsatisfy st);
      destruct
        (@slot_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock me now s st)
        as [[outs st'] sent];
      simpl in Hsatisfy |- *;
      exact Hsatisfy.
  Qed.

  Lemma slot_phase_timer_step_log_resolution_wf
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    mcp_local_state_log_resolution_wf st ->
    let '(_, st', _, _) :=
      @slot_phase_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock me now tm st in
    mcp_local_state_log_resolution_wf st'.
  Proof.
    destruct tm as [s|s|s|s]; simpl.
    { apply slot_start_timer_step_log_resolution_wf. }
    all:
      pose proof
        (slot_phase_step_log_resolution_wf me now s (st:=st))
        as Hresolution;
      destruct
        (@slot_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock me now s st)
        as [[outs st'] sent];
      simpl in Hresolution |- *;
      exact Hresolution.
  Qed.

  Lemma slot_phase_timer_step_completed_slots_source
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    let '(outs, st', _, _) :=
      @slot_phase_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock me now tm st in
    completed_slots_source st outs st'.
  Proof.
    destruct tm as [s|s|s|s]; simpl.
    {
      apply slot_start_timer_step_completed_slots_source.
    }
    all:
      pose proof
        (slot_phase_step_completed_slots_source me now s st)
        as Hsource;
      destruct
        (@slot_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock me now s st)
        as [[outs st'] sent];
      simpl in Hsource |- *;
      exact Hsource.
  Qed.

  Lemma slot_phase_timer_step_opened_slots_source
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    let '(outs, st', _, _) :=
      @slot_phase_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock me now tm st in
    opened_slots_source st outs st'.
  Proof.
    destruct tm as [s|s|s|s]; simpl.
    {
      apply slot_start_timer_step_opened_slots_source.
    }
    all:
      pose proof
        (slot_phase_step_opened_slots_source me now s st)
        as Hsource;
      destruct
        (@slot_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock me now s st)
        as [[outs st'] sent];
      simpl in Hsource |- *;
	      exact Hsource.
  Qed.

  Lemma slot_phase_step_exact_opened_slots_source
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) :
    let '(outs, st', _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    exact_opened_slots_source st outs st'.
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st) eqn:Hactive; simpl.
    {
      destruct
        (@slot_vote_phase_step
           Validator Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators decrypt_share sign_entry
           me now s (get_slot_state s st))
        as [slot_state1 sent_vote].
      destruct
        (@slot_fallback_phase_step
           Validator Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (@slot_mvba_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig _
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      intros opened Hopened.
      left.
      exact Hopened.
    }
    {
      intros opened Hopened.
      left.
      exact Hopened.
    }
  Qed.

  Lemma slot_start_timer_step_exact_opened_slots_source
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) :
    let '(outs, st', _, _) :=
      @slot_start_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta proposal_root proposal_chunk
        proposal_merkle_proof sign_proposal_root me now s st in
    exact_opened_slots_source st outs st'.
  Proof.
    unfold slot_start_timer_step.
    destruct
      (@partition_slot_start_proposals
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root me now s st
         (mls_pending_proposals st))
      as [remaining sent].
    apply set_pending_proposals_exact_opened_slots_source.
  Qed.

  Lemma slot_phase_timer_step_exact_opened_slots_source
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    let '(outs, st', _, _) :=
      @slot_phase_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock me now tm st in
    exact_opened_slots_source st outs st'.
  Proof.
    destruct tm as [s|s|s|s]; simpl.
    {
      apply slot_start_timer_step_exact_opened_slots_source.
    }
    all:
      pose proof
        (slot_phase_step_exact_opened_slots_source me now s st)
        as Hsource;
      destruct
        (@slot_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock me now s st)
        as [[outs st'] sent];
      simpl in Hsource |- *;
      exact Hsource.
  Qed.

  Lemma slot_phase_timer_step_completed_slots_preserved
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @slot_phase_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock me now tm st in
    completed_slots_preserved st st'.
  Proof.
    destruct tm as [s|s|s|s]; simpl.
    {
      apply slot_start_timer_step_completed_slots_preserved.
    }
    all:
      pose proof
        (slot_phase_step_completed_slots_preserved me now s st)
        as Hpreserved;
      destruct
        (@slot_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock me now s st)
        as [[outs st'] sent];
      simpl in Hpreserved |- *;
      exact Hpreserved.
  Qed.

  Lemma slot_phase_timer_step_opened_slots_preserved
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @slot_phase_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock me now tm st in
    opened_slots_preserved st st'.
  Proof.
    destruct tm as [s|s|s|s]; simpl.
    {
      apply slot_start_timer_step_opened_slots_preserved.
    }
    all:
      pose proof
        (slot_phase_step_opened_slots_preserved me now s st)
        as Hpreserved;
      destruct
        (@slot_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock me now s st)
        as [[outs st'] sent];
      simpl in Hpreserved |- *;
      exact Hpreserved.
  Qed.

  Lemma slot_phase_timer_step_skipped_slots_preserved
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @slot_phase_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock me now tm st in
    skipped_slots_preserved st st'.
  Proof.
    destruct tm as [s|s|s|s]; simpl.
    {
      apply slot_start_timer_step_skipped_slots_preserved.
    }
    all:
      pose proof
        (slot_phase_step_skipped_slots_preserved me now s st)
        as Hpreserved;
      destruct
        (@slot_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock me now s st)
        as [[outs st'] sent];
      simpl in Hpreserved |- *;
      exact Hpreserved.
  Qed.

  Lemma slot_phase_timer_step_skipped_slots_source
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    let '(outs, st', _, _) :=
      @slot_phase_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock me now tm st in
    skipped_slots_source st outs st'.
  Proof.
    destruct tm as [s|s|s|s]; simpl.
    {
      apply slot_start_timer_step_skipped_slots_source.
    }
    all:
      pose proof
        (slot_phase_step_skipped_slots_source me now s st)
        as Hsource;
      destruct
        (@slot_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock me now s st)
        as [[outs st'] sent];
      simpl in Hsource |- *;
      exact Hsource.
  Qed.

  Lemma honest_timer_handler_preserves_log
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock now me tm st in
    mls_log st' = mls_log st.
  Proof.
    unfold honest_timer_handler.
    apply slot_phase_timer_step_preserves_log.
  Qed.

  Lemma honest_timer_handler_exact_opened_slots_source
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    let '(outs, st', _, _) :=
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock now me tm st in
    exact_opened_slots_source st outs st'.
  Proof.
    unfold honest_timer_handler.
    apply slot_phase_timer_step_exact_opened_slots_source.
  Qed.

  Lemma honest_timer_handler_local_state_wf
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    mcp_local_state_wf st ->
    let '(_, st', _, _) :=
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock now me tm st in
    mcp_local_state_wf st'.
  Proof.
    unfold honest_timer_handler.
    apply slot_phase_timer_step_local_state_wf.
  Qed.

  Lemma honest_timer_handler_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    mcp_local_state_uses_slots slot_ok st ->
    let '(_, st', _, _) :=
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock now me tm st in
    mcp_local_state_uses_slots slot_ok st'.
  Proof.
    unfold honest_timer_handler.
    apply slot_phase_timer_step_local_state_uses_slots.
  Qed.

  Lemma honest_timer_handler_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    mcp_local_state_vectors_satisfy P st ->
    let '(_, st', _, _) :=
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock now me tm st in
    mcp_local_state_vectors_satisfy P st'.
  Proof.
    unfold honest_timer_handler.
    apply slot_phase_timer_step_vectors_satisfy.
  Qed.

  Lemma honest_timer_handler_log_resolution_wf
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    mcp_local_state_log_resolution_wf st ->
    let '(_, st', _, _) :=
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock now me tm st in
    mcp_local_state_log_resolution_wf st'.
  Proof.
    unfold honest_timer_handler.
    apply slot_phase_timer_step_log_resolution_wf.
  Qed.

  Lemma honest_timer_handler_completed_slots_source
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    let '(outs, st', _, _) :=
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock now me tm st in
    completed_slots_source st outs st'.
  Proof.
    unfold honest_timer_handler.
    apply slot_phase_timer_step_completed_slots_source.
  Qed.

  Lemma honest_timer_handler_opened_slots_source
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    let '(outs, st', _, _) :=
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock now me tm st in
    opened_slots_source st outs st'.
  Proof.
    unfold honest_timer_handler.
    apply slot_phase_timer_step_opened_slots_source.
  Qed.

  Lemma honest_timer_handler_completed_slots_preserved
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock now me tm st in
    completed_slots_preserved st st'.
  Proof.
    unfold honest_timer_handler.
    apply slot_phase_timer_step_completed_slots_preserved.
  Qed.

  Lemma honest_timer_handler_opened_slots_preserved
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock now me tm st in
    opened_slots_preserved st st'.
  Proof.
    unfold honest_timer_handler.
    apply slot_phase_timer_step_opened_slots_preserved.
  Qed.

  Lemma honest_timer_handler_skipped_slots_preserved
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock now me tm st in
    skipped_slots_preserved st st'.
  Proof.
    unfold honest_timer_handler.
    apply slot_phase_timer_step_skipped_slots_preserved.
  Qed.

  Lemma honest_timer_handler_skipped_slots_source
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) :
    let '(outs, st', _, _) :=
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock now me tm st in
    skipped_slots_source st outs st'.
  Proof.
    unfold honest_timer_handler.
    apply slot_phase_timer_step_skipped_slots_source.
  Qed.

  Lemma broadcast_length (msg : McpMessageT) :
    length (broadcast validators msg) = length validators.
  Proof.
    unfold broadcast.
    rewrite List.length_map.
    reflexivity.
  Qed.

  Lemma broadcast_message_body
      (dst : Validator) (body msg : McpMessageT) :
    In (dst, body) (broadcast validators msg) ->
    body = msg.
  Proof.
    unfold broadcast.
    intros Hin.
    apply List.in_map_iff in Hin.
    destruct Hin as [dst' [Heq _]].
    inversion Heq.
    reflexivity.
  Qed.

  Lemma dissemination_messages_length (proposal : ProposalT) :
    length
      (@dissemination_messages
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         validators proposal_root proposal_chunk proposal_merkle_proof
         sign_proposal_root proposal) =
    length validators.
  Proof.
    unfold dissemination_messages.
    rewrite List.length_map.
    reflexivity.
  Qed.

  Definition pending_proposal_due_for_dissemination
      (me : Validator) (now : LocalTime) (st : McpLocalStateT)
      (proposal : ProposalT) : bool :=
    negb (slot_resolved (proposal_slot proposal) st) &&
    own_slot_proposal me proposal &&
    active_participating (proposal_slot proposal) st &&
    bool_decide (slot_start network_delta (proposal_slot proposal) <= now).

  Lemma pending_proposal_due_not_resolved
      (me : Validator) (now : LocalTime) (st : McpLocalStateT)
      (proposal : ProposalT) :
    pending_proposal_due_for_dissemination me now st proposal = true ->
    slot_resolved (proposal_slot proposal) st = false.
  Proof.
    unfold pending_proposal_due_for_dissemination.
    rewrite !andb_true_iff.
    intros [[[Hnot_resolved _Hown] _Hactive] _Hstart].
    apply Bool.negb_true_iff in Hnot_resolved.
    exact Hnot_resolved.
  Qed.

  Lemma pending_proposal_due_active_participating
      (me : Validator) (now : LocalTime) (st : McpLocalStateT)
      (proposal : ProposalT) :
    pending_proposal_due_for_dissemination me now st proposal = true ->
    active_participating (proposal_slot proposal) st = true.
  Proof.
    unfold pending_proposal_due_for_dissemination.
    rewrite !andb_true_iff.
    intros [[[_Hnot_resolved _Hown] Hactive] _Hstart].
    exact Hactive.
  Qed.

  Lemma partition_due_proposals_sent_length_le_due
      (me : Validator) (now : LocalTime) (st : McpLocalStateT)
      (pending : list ProposalT)
      (remaining : list ProposalT) (sent : list (Validator * McpMessageT)) :
    @partition_due_proposals
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof sign_proposal_root
      me now st pending = (remaining, sent) ->
    length sent <=
    length
      (List.filter
         (pending_proposal_due_for_dissemination me now st) pending) *
    length validators.
  Proof.
    revert remaining sent.
    induction pending as [|proposal rest IH];
      intros remaining sent Hpartition; simpl in Hpartition.
    {
      inversion Hpartition; subst; simpl.
      lia.
    }
    destruct
      (@partition_due_proposals
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root
         me now st rest) as [remaining_rest sent_rest] eqn:Hrest.
    pose proof (IH remaining_rest sent_rest eq_refl) as Hrest_bound.
    unfold pending_proposal_due_for_dissemination at 1.
    destruct (slot_resolved (proposal_slot proposal) st) eqn:Hresolved.
    {
      rewrite bool_decide_eq_true_2 in Hpartition by reflexivity.
      inversion Hpartition; subst; clear Hpartition.
      simpl.
      rewrite Hresolved.
      simpl.
      exact Hrest_bound.
    }
    rewrite bool_decide_eq_false_2 in Hpartition by discriminate.
    destruct (own_slot_proposal me proposal) eqn:Hown.
    {
      destruct (active_participating (proposal_slot proposal) st) eqn:Hactive.
      {
        destruct
          (bool_decide
             (slot_start network_delta (proposal_slot proposal) <= now))
          eqn:Hstart.
        {
          rewrite bool_decide_eq_true_2 in Hpartition
            by (repeat split;
                try reflexivity;
                exact (bool_decide_eq_true_1 _ Hstart)).
          inversion Hpartition; subst; clear Hpartition.
          simpl.
          rewrite Hresolved, Hown, Hactive, Hstart.
          simpl.
          rewrite List.length_app.
          rewrite dissemination_messages_length.
          fold (pending_proposal_due_for_dissemination me now st).
          apply Nat.add_le_mono_l.
          exact Hrest_bound.
        }
        {
          rewrite bool_decide_eq_false_2 in Hpartition
            by (intros [_ [_ Hle]];
                exact (bool_decide_eq_false_1 _ Hstart Hle)).
          inversion Hpartition; subst; clear Hpartition.
          simpl.
          rewrite Hresolved, Hown, Hactive, Hstart.
          simpl.
          exact Hrest_bound.
        }
      }
      {
        rewrite bool_decide_eq_false_2 in Hpartition
          by (intros [_ [Hactive_true _]]; congruence).
        inversion Hpartition; subst; clear Hpartition.
        simpl.
        rewrite Hresolved, Hown, Hactive.
        simpl.
        exact Hrest_bound.
      }
    }
    {
      rewrite bool_decide_eq_false_2 in Hpartition
        by (intros [Hown_true _]; congruence).
      inversion Hpartition; subst; clear Hpartition.
      simpl.
      rewrite Hresolved, Hown.
      simpl.
      exact Hrest_bound.
    }
  Qed.

  Lemma partition_slot_start_proposals_sent_length_le_due
      (me : Validator) (now : LocalTime) (timer_slot : SlotT)
      (st : McpLocalStateT) (pending : list ProposalT)
      (remaining : list ProposalT) (sent : list (Validator * McpMessageT)) :
    @partition_slot_start_proposals
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof sign_proposal_root
      me now timer_slot st pending = (remaining, sent) ->
    length sent <=
    length
      (List.filter
         (pending_proposal_due_for_dissemination me now st) pending) *
    length validators.
  Proof.
    revert remaining sent.
    induction pending as [|proposal rest IH];
      intros remaining sent Hpartition; simpl in Hpartition.
    {
      inversion Hpartition; subst; simpl.
      lia.
    }
    destruct
      (@partition_slot_start_proposals
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root
         me now timer_slot st rest)
      as [remaining_rest sent_rest] eqn:Hrest.
    pose proof (IH remaining_rest sent_rest eq_refl) as Hrest_bound.
    destruct
      (bool_decide (proposal_slot proposal = timer_slot))
      eqn:Htimer_slot.
    2: {
      inversion Hpartition; subst; clear Hpartition.
      simpl.
      destruct
        (pending_proposal_due_for_dissemination me now st proposal);
        simpl;
        lia.
    }
    unfold pending_proposal_due_for_dissemination at 1.
    destruct (slot_resolved (proposal_slot proposal) st) eqn:Hresolved.
    {
      rewrite bool_decide_eq_true_2 in Hpartition by reflexivity.
      inversion Hpartition; subst; clear Hpartition.
      simpl.
      rewrite Hresolved.
      simpl.
      exact Hrest_bound.
    }
    rewrite bool_decide_eq_false_2 in Hpartition by discriminate.
    destruct (own_slot_proposal me proposal) eqn:Hown.
    {
      destruct (active_participating (proposal_slot proposal) st) eqn:Hactive.
      {
        destruct
          (bool_decide
             (slot_start network_delta (proposal_slot proposal) <= now))
          eqn:Hstart.
        {
          rewrite bool_decide_eq_true_2 in Hpartition
            by (repeat split;
                try reflexivity;
                exact (bool_decide_eq_true_1 _ Hstart)).
          inversion Hpartition; subst; clear Hpartition.
          simpl.
          rewrite Hresolved, Hown, Hactive, Hstart.
          simpl.
          rewrite List.length_app.
          rewrite dissemination_messages_length.
          fold (pending_proposal_due_for_dissemination me now st).
          apply Nat.add_le_mono_l.
          exact Hrest_bound.
        }
        {
          rewrite bool_decide_eq_false_2 in Hpartition
            by (intros [_ [_ Hle]];
                exact (bool_decide_eq_false_1 _ Hstart Hle)).
          inversion Hpartition; subst; clear Hpartition.
          simpl.
          rewrite Hresolved, Hown, Hactive, Hstart.
          simpl.
          exact Hrest_bound.
        }
      }
      {
        rewrite bool_decide_eq_false_2 in Hpartition
          by (intros [_ [Hactive_true _]]; congruence).
        inversion Hpartition; subst; clear Hpartition.
        simpl.
        rewrite Hresolved, Hown, Hactive.
        simpl.
        exact Hrest_bound.
      }
    }
    {
      rewrite bool_decide_eq_false_2 in Hpartition
        by (intros [Hown_true _]; congruence).
      inversion Hpartition; subst; clear Hpartition.
      simpl.
      rewrite Hresolved, Hown.
      simpl.
      exact Hrest_bound.
    }
  Qed.

  Lemma slot_start_timer_step_sent_length_le_due
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) :
    let '(_, _, sent, _) :=
      @slot_start_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta proposal_root proposal_chunk
        proposal_merkle_proof sign_proposal_root me now s st in
    length sent <=
    length
      (List.filter
         (pending_proposal_due_for_dissemination me now st)
         (mls_pending_proposals st)) *
    length validators.
  Proof.
    unfold slot_start_timer_step.
    destruct
      (@partition_slot_start_proposals
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta proposal_root proposal_chunk
         proposal_merkle_proof sign_proposal_root
         me now s st (mls_pending_proposals st))
      as [remaining sent] eqn:Hpartition.
    simpl.
    eapply partition_slot_start_proposals_sent_length_le_due.
    exact Hpartition.
  Qed.

  Lemma fallback_redissemination_messages_length
      (s : SlotT) (proposer : Validator) (root : Root)
      (proposer_sig : Sig) (input_chunks : list ChunkMessageT) :
    length
      (@fallback_redissemination_messages
         Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
         validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
         s proposer root proposer_sig input_chunks) =
    length validators.
  Proof.
    unfold fallback_redissemination_messages.
    rewrite List.length_map.
    reflexivity.
  Qed.

  Lemma fallback_signed_evidence_and_messages_for_proposer_messages_length
      (me : Validator) (s : SlotT) (slot_state : McpSlotStateT)
      (proposer : Validator) :
    length
      (snd
         (@fallback_signed_evidence_and_messages_for_proposer
            Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
            validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
            fallback_decoded_root sign_fallback_entry
            me s slot_state proposer)) <=
    length validators.
  Proof.
    unfold fallback_signed_evidence_and_messages_for_proposer.
    destruct
      (fallback_decoded_root
         me s proposer (mss_votes slot_state) (mss_chunks slot_state))
      as [[root proposer_sig]|] eqn:Hdecoded;
      simpl.
    {
      rewrite fallback_redissemination_messages_length.
      lia.
    }
    {
      lia.
    }
  Qed.

  Lemma fallback_evidence_and_messages_for_proposers_messages_length
      (me : Validator) (s : SlotT) (slot_state : McpSlotStateT)
      (proposers : list Validator) :
    length
      (snd
         (@fallback_evidence_and_messages_for_proposers
            Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
            validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
            fallback_decoded_root sign_fallback_entry
            me s slot_state proposers)) <=
    length proposers * length validators.
  Proof.
    induction proposers as [|proposer rest IH].
    {
      simpl.
      lia.
    }
    simpl.
    destruct
      (@fallback_evidence_and_messages_for_proposers
         Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
         validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
         fallback_decoded_root sign_fallback_entry me s slot_state rest)
      as [rest_evidence rest_messages] eqn:Hrest.
    simpl in IH.
    destruct (lookup_evidence proposer (mss_evidence slot_state))
      as [ev|] eqn:Hlookup;
      simpl.
    {
      destruct ev;
        simpl.
      {
        lia.
      }
      {
        destruct
          (@fallback_signed_evidence_and_messages_for_proposer
             Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
             validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
             fallback_decoded_root sign_fallback_entry me s slot_state proposer)
          as [ev messages] eqn:Hone.
        simpl.
        rewrite List.length_app.
        assert (Hone_length : length messages <= length validators).
        {
          pose proof
            (fallback_signed_evidence_and_messages_for_proposer_messages_length
               me s slot_state proposer) as Hlength.
          rewrite Hone in Hlength.
          exact Hlength.
        }
        lia.
      }
      {
        destruct
          (@fallback_signed_evidence_and_messages_for_proposer
             Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
             validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
             fallback_decoded_root sign_fallback_entry me s slot_state proposer)
          as [ev messages] eqn:Hone.
        simpl.
        rewrite List.length_app.
        assert (Hone_length : length messages <= length validators).
        {
          pose proof
            (fallback_signed_evidence_and_messages_for_proposer_messages_length
               me s slot_state proposer) as Hlength.
          rewrite Hone in Hlength.
          exact Hlength.
        }
        lia.
      }
      {
        destruct
          (@fallback_signed_evidence_and_messages_for_proposer
             Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
             validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
             fallback_decoded_root sign_fallback_entry me s slot_state proposer)
          as [ev messages] eqn:Hone.
        simpl.
        rewrite List.length_app.
        assert (Hone_length : length messages <= length validators).
        {
          pose proof
            (fallback_signed_evidence_and_messages_for_proposer_messages_length
               me s slot_state proposer) as Hlength.
          rewrite Hone in Hlength.
          exact Hlength.
        }
        lia.
      }
    }
    {
      destruct
        (@fallback_signed_evidence_and_messages_for_proposer
           Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
           validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root sign_fallback_entry me s slot_state proposer)
        as [ev messages] eqn:Hone.
      simpl.
      rewrite List.length_app.
      assert (Hone_length : length messages <= length validators).
      {
        pose proof
          (fallback_signed_evidence_and_messages_for_proposer_messages_length
             me s slot_state proposer) as Hlength.
        rewrite Hone in Hlength.
        exact Hlength.
      }
      lia.
    }
  Qed.

  Lemma fallback_vote_and_messages_for_messages_length
      (me : Validator) (s : SlotT) (slot_state : McpSlotStateT) :
    length
      (snd
         (@fallback_vote_and_messages_for
            Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
            validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
            fallback_decoded_root sign_fallback_entry sign_fallback_slot
            me s slot_state)) <=
    length (slot_proposers s) * length validators.
  Proof.
    unfold fallback_vote_and_messages_for.
    pose proof
      (fallback_evidence_and_messages_for_proposers_messages_length
         me s slot_state (slot_proposers s)) as Hlength.
    destruct
      (@fallback_evidence_and_messages_for_proposers
         Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
         validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
         fallback_decoded_root sign_fallback_entry
         me s slot_state (slot_proposers s))
      as [evidence messages].
    simpl in Hlength |- *.
    exact Hlength.
  Qed.

  Lemma slot_vote_phase_step_sent_length_le
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state : McpSlotStateT) :
    let '(_, sent) :=
      @slot_vote_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators decrypt_share sign_entry me now s slot_state in
    length sent <= length validators.
  Proof.
    unfold slot_vote_phase_step.
    destruct
      (bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false));
      simpl.
    {
      rewrite broadcast_length.
      lia.
    }
    {
      lia.
    }
  Qed.

  Lemma slot_fallback_phase_step_sent_length_le
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state : McpSlotStateT) :
    let '(_, sent) :=
      @slot_fallback_phase_step
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
        validators phase_gap fallback_reencoded_chunk
        fallback_reencoded_merkle_proof fallback_decoded_root
        sign_fallback_entry sign_fallback_slot
        me now s slot_state in
    length sent <= (length (slot_proposers s) + 1) * length validators.
  Proof.
    unfold slot_fallback_phase_step.
    destruct
      (bool_decide
         (slot_deadline s + phase_gap <= now /\
          mss_path_vote slot_state = PathVoteNone /\
          vote_quorum_reached validators (mss_votes slot_state) = true));
      simpl.
    {
      destruct
        (@fallback_vote_and_messages_for
           Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
           validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root sign_fallback_entry sign_fallback_slot
           me s slot_state)
        as [fallback_vote sent_chunks] eqn:Hfallback.
      simpl.
      rewrite List.length_app.
      rewrite broadcast_length.
      assert
        (Hchunks :
          length sent_chunks <=
          length (slot_proposers s) * length validators).
      {
        pose proof
          (fallback_vote_and_messages_for_messages_length
             me s slot_state) as Hlength.
        rewrite Hfallback in Hlength.
        simpl in Hlength.
        exact Hlength.
      }
      lia.
    }
    {
      lia.
    }
  Qed.

  Lemma slot_phase_step_sent_length_le
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) :
    let '(_, _, sent) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    length sent <= (length (slot_proposers s) + 2) * length validators.
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st) eqn:Hactive;
      simpl.
    {
      destruct
        (@slot_vote_phase_step
           Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
           validators decrypt_share sign_entry me now s
           (get_slot_state s st))
        as [slot_state1 sent_vote] eqn:Hvote.
      destruct
        (@slot_fallback_phase_step
           Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback.
      destruct
        (@slot_mvba_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig _
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      simpl.
      rewrite List.length_app.
      assert (Hvote_length : length sent_vote <= length validators).
      {
        pose proof
          (slot_vote_phase_step_sent_length_le
             me now s (get_slot_state s st)) as Hlength.
        rewrite Hvote in Hlength.
        simpl in Hlength.
        exact Hlength.
      }
      assert
        (Hfallback_length :
          length sent_fallback <=
          (length (slot_proposers s) + 1) * length validators).
      {
        pose proof
          (slot_fallback_phase_step_sent_length_le
             me now s slot_state1) as Hlength.
        rewrite Hfallback in Hlength.
        simpl in Hlength.
        exact Hlength.
      }
      lia.
    }
    {
      lia.
    }
  Qed.

  Lemma slot_phase_timer_step_sent_length_le_with_due_bound
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) (active_slot_bound : nat) :
    (forall s : SlotT, length (slot_proposers s) <= length validators) ->
    length
      (List.filter
         (pending_proposal_due_for_dissemination me now st)
         (mls_pending_proposals st)) <= active_slot_bound ->
    let '(_, _, sent, _) :=
      @slot_phase_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock me now tm st in
    length sent <=
    (active_slot_bound + length validators + 9) * length validators.
  Proof.
    intros Hproposers Hdue.
    destruct tm as [s|s|s|s]; simpl.
    {
      pose proof
        (slot_start_timer_step_sent_length_le_due me now s st) as Hstart.
      destruct
        (@slot_start_timer_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta proposal_root proposal_chunk
           proposal_merkle_proof sign_proposal_root me now s st)
        as [[[outs st'] sent] timer_commands].
      simpl in Hstart |- *.
      eapply Nat.le_trans.
      {
        exact Hstart.
      }
      eapply Nat.le_trans.
      {
        apply Nat.mul_le_mono_r.
        exact Hdue.
      }
      nia.
    }
    all:
      pose proof (slot_phase_step_sent_length_le me now s st) as Hstep;
      destruct
        (@slot_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock me now s st)
        as [[outs st'] sent] eqn:Hphase;
      simpl in Hstep |- *;
      assert
        (Hslot_bound :
          length (slot_proposers s) + 2 <= length validators + 2)
        by (pose proof (Hproposers s); lia);
      nia.
  Qed.

  Lemma slot_phase_timer_step_sent_length_le_with_active_due_bound
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) (active_slot_bound : nat) :
    (forall s : SlotT,
      active_participating s st = true ->
      length (slot_proposers s) <= length validators) ->
    length
      (List.filter
         (pending_proposal_due_for_dissemination me now st)
         (mls_pending_proposals st)) <= active_slot_bound ->
    let '(_, _, sent, _) :=
      @slot_phase_timer_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock me now tm st in
    length sent <=
    (active_slot_bound + length validators + 9) * length validators.
  Proof.
    intros Hproposers Hdue.
    destruct tm as [s|s|s|s]; simpl.
    {
      pose proof
        (slot_start_timer_step_sent_length_le_due me now s st) as Hstart.
      destruct
        (@slot_start_timer_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta proposal_root proposal_chunk
           proposal_merkle_proof sign_proposal_root me now s st)
        as [[[outs st'] sent] timer_commands].
      simpl in Hstart |- *.
      eapply Nat.le_trans.
      {
        exact Hstart.
      }
      eapply Nat.le_trans.
      {
        apply Nat.mul_le_mono_r.
        exact Hdue.
      }
      nia.
    }
    all:
      (destruct (active_participating s st) eqn:Hactive;
       [ pose proof (slot_phase_step_sent_length_le me now s st) as Hstep;
         destruct
           (@slot_phase_step
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCert MvbaCert _
              validators phase_gap
              fallback_reencoded_chunk fallback_reencoded_merkle_proof
              decrypt_share fallback_decoded_root sign_entry
              sign_fallback_entry sign_fallback_slot valid_fast_metablock
              valid_mvba_input try_fallback_metablock me now s st)
           as [[outs st'] sent] eqn:Hphase;
         simpl in Hstep |- *;
         assert
           (Hslot_bound :
             length (slot_proposers s) + 2 <= length validators + 2)
           by (pose proof (Hproposers s Hactive); lia);
         nia
       | unfold slot_phase_step;
         rewrite Hactive;
         simpl;
         lia ]).
  Qed.

  Lemma honest_timer_handler_sent_length_le_with_due_bound
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) (active_slot_bound : nat) :
    (forall s : SlotT, length (slot_proposers s) <= length validators) ->
    length
      (List.filter
         (pending_proposal_due_for_dissemination me now st)
         (mls_pending_proposals st)) <= active_slot_bound ->
    let '(_, _, sent, _) :=
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock now me tm st in
    length sent <=
    (active_slot_bound + length validators + 9) * length validators.
  Proof.
    intros Hproposers Hdue.
    unfold honest_timer_handler.
    apply slot_phase_timer_step_sent_length_le_with_due_bound;
      assumption.
  Qed.

  Lemma honest_timer_handler_sent_length_le_with_active_due_bound
      (me : Validator) (now : LocalTime) (tm : McpTimerT)
      (st : McpLocalStateT) (active_slot_bound : nat) :
    (forall s : SlotT,
      active_participating s st = true ->
      length (slot_proposers s) <= length validators) ->
    length
      (List.filter
         (pending_proposal_due_for_dissemination me now st)
         (mls_pending_proposals st)) <= active_slot_bound ->
    let '(_, _, sent, _) :=
      @honest_timer_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators network_delta phase_gap
        proposal_root proposal_chunk proposal_merkle_proof
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_proposal_root sign_entry
        sign_fallback_entry sign_fallback_slot
        valid_fast_metablock valid_mvba_input
        try_fallback_metablock now me tm st in
    length sent <=
    (active_slot_bound + length validators + 9) * length validators.
  Proof.
    intros Hproposers Hdue.
    unfold honest_timer_handler.
    apply slot_phase_timer_step_sent_length_le_with_active_due_bound;
      assumption.
  Qed.
End McpTimerHandlerProofs.

Section McpInputHandlerProofs.
  Ltac missing_input_recovery handler :=
    inversion handler; subst;
    repeat match goal with
    | H : In _ [] |- _ => contradiction
    | H : In _ (_ :: _) |- _ => simpl in H
    | H : MOutputOpened _ = _ \/ _ |- _ => destruct H as [H|H]
    | H : _ \/ False |- _ => destruct H as [H|H]; [|contradiction]
    | H : MOutputOpened _ = MOutputOpened _ |- _ => inversion H; clear H; subst
    | H : MOutputOpened _ = MOutputFinalized _ |- _ => discriminate H
    | H : MOutputOpened _ = MOutputCompleted _ |- _ => discriminate H
    | H : MOutputOpened _ = MOutputLog _ |- _ => discriminate H
    | H : MOutputLog _ = MOutputLog _ |- _ => inversion H; clear H; subst
    | H : MOutputLog _ = MOutputFinalized _ |- _ => discriminate H
    | H : MOutputLog _ = MOutputCompleted _ |- _ => discriminate H
    | H : MOutputLog _ = MOutputOpened _ |- _ => discriminate H
    | H : slot_number_completed ?n
            (mls_completed_slots (open_slot_and_skip_lower ?s ?st)) = true |- _ =>
        let Hprevious := fresh "Hprevious" in
        destruct (open_slot_and_skip_lower_completed_slots_source s st n H)
          as [Hprevious | []]; clear H
    end;
    eauto using in_eq, slot_number_opened_open_slot_and_skip_lower,
      open_slot_and_skip_lower_skips_lower_unopened_uncompleted,
      open_slot_and_skip_lower_opened_slots_source,
      open_slot_and_skip_lower_exact_opened_slots_source,
      open_slot_and_skip_lower_completed_slots_source,
      open_slot_and_skip_lower_skipped_slots_source,
      open_slot_and_skip_lower_completed_slots_preserved,
      open_slot_and_skip_lower_opened_slots_preserved,
      open_slot_and_skip_lower_skipped_slots_preserved,
      open_slot_and_skip_lower_local_state_wf,
      open_slot_and_skip_lower_uses_slots,
      open_slot_and_skip_lower_vectors_satisfy,
      open_slot_and_skip_lower_log_resolution_wf.

  Context {Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Sig}.

  Let SlotT : Type := Slot Validator.
  Let EntryT : Type := @Entry Validator Root.
  Let EvidenceT : Type := @Evidence Validator Root Sig.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpInputT : Type :=
    @McpInput Validator Payload Root Sig MvbaCert.
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let McpLogT : Type := McpLog Validator Payload.
  Let McpSlotStateT : Type :=
    @McpSlotState Validator Root Chunk MerkleProof Share Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.

  Variable validators : list Validator.
  Variable sign_fallback_entry : Validator -> EntryT -> Sig.
  Variable sign_commit_entries :
    Validator -> SlotT -> list EntryT -> Sig.
  Variable valid_commit_vote :
    Validator -> @CommitVoteRecord Validator Root Share Sig -> bool.
  Variable decrypt_share : Validator -> SlotT -> Share.
  Variable recover_proposals :
    SlotT -> list EntryT ->
    list (@ChunkMessage Validator Root Chunk MerkleProof Sig) ->
    list (Validator * Share) ->
    option ProposalVectorT.
  Variable fast_certificate_shares : FastCommitCert -> list (Validator * Share).
  Variable valid_fast_commit_certificate :
    SlotT -> list EntryT -> FastCommitCert -> bool.
  Variable valid_mvba_input : MetaBlockT -> bool.
  Variable valid_mvba_certificate : MetaBlockT -> MvbaCert -> bool.

  Lemma ready_finalization_certificate_for_spec
      (s : SlotT) (st : McpLocalStateT)
      (certificates :
        list
          (@RetainedFinalizationCertificate
             Validator Root Share Sig FastCommitCert))
      (cert :
        @RetainedFinalizationCertificate
          Validator Root Share Sig FastCommitCert) :
    ready_finalization_certificate_for
      validators sign_fallback_entry sign_commit_entries valid_commit_vote
      valid_fast_commit_certificate s st certificates = Some cert ->
    retained_finalization_slot cert = s /\
    retained_finalization_recovery_ready
      validators sign_fallback_entry sign_commit_entries valid_commit_vote
      valid_fast_commit_certificate cert st = true.
  Proof.
    induction certificates as [|head rest IH]; simpl.
    {
      discriminate.
    }
    destruct
      (decidable.bool_decide (retained_finalization_slot head = s) &&
       retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate head st) eqn:Hhead.
    {
      intros Hselected.
      inversion Hselected; subst cert.
      apply Bool.andb_true_iff in Hhead.
      destruct Hhead as [Hslot Hready].
      apply decidable.bool_decide_eq_true_1 in Hslot.
      split; assumption.
    }
    apply IH.
  Qed.

  Arguments ready_finalization_certificate_for_spec
    {s st certificates cert} _.

  Lemma honest_input_handler_proposal_outputs_no_messages
      (me : Validator) (proposal : @Proposal Validator Payload)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      valid_mvba_certificate me (MInputProposal proposal) st =
      (outs, st', sent) ->
    outs = [] /\ sent = [].
  Proof.
    simpl.
    destruct
      (own_slot_proposal me proposal &&
       negb (slot_resolved (proposal_slot proposal) st));
      intros Hhandler;
      inversion Hhandler; subst; auto.
  Qed.

  Lemma honest_input_handler_log_extends
      (me : Validator) (inp : McpInputT) (st : McpLocalStateT) :
    let '(_, st', _) :=
      @honest_input_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _
        validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
        valid_commit_vote valid_fast_commit_certificate valid_mvba_input
        valid_mvba_certificate me inp st in
    log_extends (mls_log st) (mls_log st').
  Proof.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler honest_open_slot_handler].
    { destruct
        (own_slot_proposal me proposal && negb (slot_resolved (proposal_slot proposal) st));
        simpl.
      { unfold add_pending_proposal.
        destruct (pending_proposal_seen proposal (mls_pending_proposals st));
        simpl.
        { apply log_extends_refl. }
        { apply log_extends_refl. } }
      apply log_extends_refl. }
    { unfold honest_open_slot_handler.
      destruct (slot_opened s st || slot_resolved s st); simpl.
      { apply log_extends_refl. }
      destruct
        (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [cert|] eqn:Hcert;
        simpl.
      {
        destruct
          (retained_finalization_certificate_valid
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate cert);
          simpl.
        {
          destruct
            (retained_finalization_recovery_ready
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate cert
               (open_slot_and_skip_lower s st));
            simpl.
          {
            unfold finalize_retained_certificate.
            match goal with
            | |- context [recover_proposals ?s ?entries ?chunks ?shares] =>
                destruct (recover_proposals s entries chunks shares)
            end; simpl.
            2: { apply open_slot_and_skip_lower_log_extends. }
            eapply log_extends_trans.
            { apply open_slot_and_skip_lower_log_extends. }
            unfold finalize_retained_certificate, emit_finalization_outputs.
            simpl.
            apply flush_completed_log_extends.
          }
          apply open_slot_and_skip_lower_log_extends.
        }
        apply open_slot_and_skip_lower_log_extends.
      }
      apply open_slot_and_skip_lower_log_extends. }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl.
    { apply log_extends_refl. }
    apply log_extends_refl.
  Qed.

  Lemma honest_input_handler_open_guard_outputs_opened
      (me : Validator) (s : SlotT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    slot_opened s st || slot_resolved s st = false ->
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate
      me (MInputOpenSlot s) st = (outs, st', sent) ->
    In (MOutputOpened s) outs.
  Proof.
    intros Hopen_guard Hhandler.
    cbn [honest_input_handler honest_open_slot_handler] in Hhandler.
    unfold honest_open_slot_handler in Hhandler.
    rewrite Hopen_guard in Hhandler.
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s (open_slot_and_skip_lower s st)
         (mls_finalization_certificates (open_slot_and_skip_lower s st))) as [retained |] eqn:Hretained.
    {
      destruct (finalize_retained_certificate validators recover_proposals
        fast_certificate_shares retained (open_slot_and_skip_lower s st))
        as [[final_outputs final_state] final_sent] eqn:Hfinal.
      destruct
        (retained_finalization_certificate_valid
           validators sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate retained)
        eqn:Hvalid.
      {
        destruct
          (retained_finalization_recovery_ready
             validators sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate retained
             (open_slot_and_skip_lower s st));
          inversion Hhandler; subst; simpl; auto.
      }
      inversion Hhandler; subst; simpl; auto.
    }
    inversion Hhandler; subst; simpl; auto.
  Qed.

  Lemma honest_input_handler_log_output_matches_state
      (me : Validator) (inp : McpInputT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (log : McpLogT) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      valid_mvba_certificate me inp st = (outs, st', sent) ->
    In (MOutputLog log) outs ->
    log = mls_log st'.
  Proof.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler honest_open_slot_handler];
      intros Hhandler Hin.
    { destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst; simpl in Hin; contradiction. }
    { unfold honest_open_slot_handler in Hhandler.
      destruct (slot_opened s st || slot_resolved s st).
      { inversion Hhandler; subst; simpl in Hin; contradiction. }
      simpl in Hhandler.
      destruct
        (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [retained|] eqn:Hretained.
      {
        destruct
          (retained_finalization_certificate_valid
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate retained) eqn:Hvalid.
        {
          destruct
            (retained_finalization_recovery_ready
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate retained
               (open_slot_and_skip_lower s st)) eqn:Hready.
          2: {
            inversion Hhandler; subst; simpl in Hin.
            destruct Hin as [Hin | [Hin | []]]; inversion Hin; reflexivity.
          }
          unfold finalize_retained_certificate in Hhandler.
          match type of Hhandler with
          | context [recover_proposals ?s ?entries ?chunks ?shares] =>
              destruct (recover_proposals s entries chunks shares)
          end;
            inversion Hhandler; subst; simpl in Hin.
          {
            destruct Hin as [Hin | [Hin | [Hin | [Hin | []]]]].
            { discriminate. }
            { discriminate. }
            { inversion Hin; reflexivity. }
            discriminate.
          }
          destruct Hin as [Hin | [Hin | []]]; inversion Hin; reflexivity.
        }
        inversion Hhandler; subst; simpl in Hin.
        destruct Hin as [Hin | [Hin | []]].
        { discriminate. }
        inversion Hin.
        reflexivity.
      }
      inversion Hhandler; subst; simpl in Hin.
      destruct Hin as [Hin | [Hin | []]].
      { discriminate. }
      inversion Hin.
      reflexivity. }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl in Hhandler.
    { inversion Hhandler; subst; simpl in Hin; contradiction. }
    inversion Hhandler; subst; simpl in Hin; contradiction.
  Qed.

  Lemma honest_input_handler_mvba_decision_log_output_omits_recovered_vector_when_next_unresolved
      (vector : ProposalVectorT)
      (me : Validator) (s : SlotT) (mb : MetaBlockT) (cert : MvbaCert)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (log : McpLogT) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      valid_mvba_certificate me (MInputMvbaDecision s mb cert) st =
      (outs, st', sent) ->
    valid_mvba_input mb = true ->
    valid_mvba_certificate mb cert = true ->
    metablock_slot mb = s ->
    active_participating s st = true ->
    mss_mvba_invoked (get_slot_state s st) = true ->
    slot_finalized s st = false ->
    slot_number_resolved
      (S (last_log_slot_number (mls_log st)))
      (slot_number s :: mls_completed_slots st)
      (mls_skipped_slots st) = false ->
    ~ log_contains_vector
        vector (mls_log st) ->
    In (MOutputLog log) outs ->
    ~ log_contains_vector
        vector log.
  Proof.
    intros Hhandler Hvalid Hcert Hslot Hactive Hmvba_invoked
      Hnot_finalized Hunresolved Hnot_logged Hlog_output.
    simpl in Hhandler.
    rewrite decidable.bool_decide_eq_true_2 in Hhandler by
      (repeat split; assumption).
    inversion Hhandler; subst; simpl in Hlog_output; contradiction.
  Qed.

  Lemma honest_input_handler_opened_output_matches_state
      (me : Validator) (inp : McpInputT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (opened : SlotT) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      valid_mvba_certificate me inp st = (outs, st', sent) ->
    In (MOutputOpened opened) outs ->
    slot_number_opened
      (slot_number opened) (mls_open_slots st') = true.
  Proof.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler];
      try unfold honest_open_slot_handler in *;
      simpl; intros Hhandler Hin.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct (slot_opened s st || slot_resolved s st).
      { inversion Hhandler; subst; simpl in Hin; contradiction. }
      destruct
        (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [retained|] eqn:Hretained.
      {
        destruct
          (retained_finalization_certificate_valid
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate retained) eqn:Hvalid.
        {
          destruct
            (retained_finalization_recovery_ready
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate retained
               (open_slot_and_skip_lower s st));
            expose_finalization_recovery Hhandler ltac:(
              inversion Hhandler; subst; simpl in Hin;
              destruct Hin as [Hin | [Hin | []]];
              [inversion Hin; subst opened;
               apply slot_number_opened_open_slot_and_skip_lower | discriminate]);
            inversion Hhandler; subst; simpl in Hin.
          {
            destruct Hin as [Hin | [Hin | [Hin | [Hin | []]]]].
            2-4: discriminate.
            inversion Hin; subst opened.
            apply slot_number_opened_open_slot_and_skip_lower.
          }
          destruct Hin as [Hin | [Hin | []]].
          { inversion Hin; subst opened.
            apply slot_number_opened_open_slot_and_skip_lower. }
          discriminate.
        }
        inversion Hhandler; subst; simpl in Hin.
        destruct Hin as [Hin | [Hin | []]].
        { inversion Hin; subst opened.
          apply slot_number_opened_open_slot_and_skip_lower. }
        discriminate.
      }
      inversion Hhandler; subst; simpl in Hin.
      destruct Hin as [Hin | [Hin | []]].
      { inversion Hin; subst opened.
        apply slot_number_opened_open_slot_and_skip_lower. }
      discriminate.
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl in Hhandler.
    all: inversion Hhandler; subst; simpl in Hin; contradiction.
  Qed.

  Lemma honest_input_handler_finalized_output_matches_state
      (me : Validator) (inp : McpInputT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (pv : ProposalVectorT) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      valid_mvba_certificate me inp st = (outs, st', sent) ->
    In (MOutputFinalized pv) outs ->
    In pv (mls_finalized_vectors st').
  Proof.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler];
      try unfold honest_open_slot_handler in *;
      simpl; intros Hhandler Hin.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct (slot_opened s st || slot_resolved s st).
      { expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin; contradiction. }
      destruct
        (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [retained|] eqn:Hretained.
      {
        destruct
          (retained_finalization_certificate_valid
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate retained) eqn:Hvalid.
        {
          destruct
            (retained_finalization_recovery_ready
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate retained
               (open_slot_and_skip_lower s st));
            expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin.
          {
            destruct Hin as [Hin | [Hin | [Hin | [Hin | []]]]].
            { discriminate. }
            { inversion Hin; subst; simpl; auto. }
            all: discriminate.
          }
          destruct Hin as [Hin | [Hin | []]]; discriminate.
        }
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin.
        destruct Hin as [Hin | [Hin | []]]; discriminate.
      }
      expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin.
      destruct Hin as [Hin | [Hin | []]]; discriminate.
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl in Hhandler.
    all: expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin; contradiction.
  Qed.

  Lemma honest_input_handler_opened_output_skips_lower_unresolved
      (me : Validator) (inp : McpInputT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (opened : SlotT) (slot_no : nat) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      valid_mvba_certificate me inp st = (outs, st', sent) ->
    In (MOutputOpened opened) outs ->
    1 <= slot_no ->
    slot_no < slot_number opened ->
    slot_number_opened slot_no (mls_open_slots st) = false ->
    slot_number_completed slot_no (mls_completed_slots st) = false ->
    slot_number_skipped slot_no (mls_skipped_slots st') = true.
  Proof.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler];
      try unfold honest_open_slot_handler in *;
      simpl;
      intros Hhandler Hin Hlower Hupper Hnot_opened Hnot_completed.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct (slot_opened s st || slot_resolved s st).
      { expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin; contradiction. }
      destruct
        (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [retained|] eqn:Hretained.
      {
        destruct
          (retained_finalization_certificate_valid
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate retained) eqn:Hvalid.
        {
          destruct
            (retained_finalization_recovery_ready
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate retained
               (open_slot_and_skip_lower s st));
            expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin.
          {
            destruct Hin as [Hin | [Hin | [Hin | [Hin | []]]]].
            2-4: discriminate.
            inversion Hin; subst opened.
            eapply open_slot_and_skip_lower_skips_lower_unopened_uncompleted;
              eauto.
          }
          destruct Hin as [Hin | [Hin | []]].
          { inversion Hin; subst opened.
            eapply open_slot_and_skip_lower_skips_lower_unopened_uncompleted;
              eauto. }
          discriminate.
        }
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin.
        destruct Hin as [Hin | [Hin | []]].
        { inversion Hin; subst opened.
          eapply open_slot_and_skip_lower_skips_lower_unopened_uncompleted;
            eauto. }
        discriminate.
      }
      expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin.
      destruct Hin as [Hin | [Hin | []]].
      { inversion Hin; subst opened.
        eapply open_slot_and_skip_lower_skips_lower_unopened_uncompleted;
          eauto. }
      discriminate.
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl in Hhandler.
    all: expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin; contradiction.
  Qed.

  Lemma honest_input_handler_opened_slots_source
      (me : Validator) (inp : McpInputT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      valid_mvba_certificate me inp st = (outs, st', sent) ->
    opened_slots_source st outs st'.
  Proof.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler];
      try unfold honest_open_slot_handler in *;
      simpl; intros Hhandler.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st)).
      {
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        apply add_pending_proposal_opened_slots_source.
      }
      {
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        intros slot_no Hopened.
        left.
        exact Hopened.
      }
    }
    {
      destruct (slot_opened s st || slot_resolved s st) eqn:Hguard.
      {
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        intros slot_no Hopened.
        left.
        exact Hopened.
      }
      {
        assert (Hopen_source :
          forall (outputs : list McpOutputT) (next : McpLocalStateT),
            In (MOutputOpened s) outputs ->
            mls_open_slots next =
              mls_open_slots (open_slot_and_skip_lower s st) ->
            opened_slots_source st outputs next).
        {
          intros outputs next Houtput Hslots slot_no Hopened.
          rewrite Hslots in Hopened.
          pose proof
            (open_slot_and_skip_lower_opened_slots_source
               s st slot_no Hopened) as [Hopened_old | [opened [Hslot Hin]]].
          { left. exact Hopened_old. }
          right.
          exists opened.
          split.
          { exact Hslot. }
          simpl in Hin.
          destruct Hin as [Hin | []].
          inversion Hin; subst opened.
          exact Houtput.
        }
        destruct
          (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [retained|] eqn:Hretained.
        {
          destruct
            (retained_finalization_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained) eqn:Hvalid.
          {
            destruct
              (retained_finalization_recovery_ready
                 validators sign_fallback_entry sign_commit_entries
                 valid_commit_vote valid_fast_commit_certificate retained
                 (open_slot_and_skip_lower s st)).
            all: expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
            all: apply Hopen_source; simpl; auto.
          }
          expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
          apply Hopen_source; simpl; auto.
        }
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        apply Hopen_source; simpl; auto.
      }
    }
    {
      destruct
        (bool_decide
           (valid_mvba_input mb = true /\
            valid_mvba_certificate mb cert = true /\
            metablock_slot mb = s /\
            active_participating s st = true /\
            mss_mvba_invoked (get_slot_state s st) = true /\
            slot_finalized s st = false)) eqn:Hcommit_guard;
        simpl in Hhandler.
      {
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        intros slot_no Hopened.
        left.
        exact Hopened.
      }
      {
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        intros slot_no Hopened.
        left.
        exact Hopened.
      }
    }
  Qed.

  Lemma honest_input_handler_exact_opened_slots_source
      (me : Validator) (inp : McpInputT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      valid_mvba_certificate me inp st = (outs, st', sent) ->
    exact_opened_slots_source st outs st'.
  Proof.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler];
      try unfold honest_open_slot_handler in *;
      simpl; intros Hhandler.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st)).
      {
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        apply add_pending_proposal_exact_opened_slots_source.
      }
      {
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        intros opened Hopened.
        left.
        exact Hopened.
      }
    }
    {
      destruct (slot_opened s st || slot_resolved s st).
      {
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        intros opened Hopened.
        left.
        exact Hopened.
      }
      {
        assert (Hopen_source :
          forall (outputs : list McpOutputT) (next : McpLocalStateT),
            In (MOutputOpened s) outputs ->
            mls_open_slots next =
              mls_open_slots (open_slot_and_skip_lower s st) ->
            exact_opened_slots_source st outputs next).
        {
          intros outputs next Houtput Hslots opened Hopened.
          rewrite Hslots in Hopened.
          destruct
            (open_slot_and_skip_lower_exact_opened_slots_source
               s st opened Hopened) as [Hopened_old | Hopened_out].
          { left. exact Hopened_old. }
          right.
          simpl in Hopened_out.
          destruct Hopened_out as [Hopened_out | []].
          inversion Hopened_out; subst opened.
          exact Houtput.
        }
        destruct
          (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [retained|] eqn:Hretained.
        {
          destruct
            (retained_finalization_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained) eqn:Hvalid.
          {
            destruct
              (retained_finalization_recovery_ready
                 validators sign_fallback_entry sign_commit_entries
                 valid_commit_vote valid_fast_commit_certificate retained
                 (open_slot_and_skip_lower s st)).
            all: expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
            all: apply Hopen_source; simpl; auto.
          }
          expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
          apply Hopen_source; simpl; auto.
        }
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        apply Hopen_source; simpl; auto.
      }
    }
    {
      destruct
        (bool_decide
           (valid_mvba_input mb = true /\
            valid_mvba_certificate mb cert = true /\
            metablock_slot mb = s /\
            active_participating s st = true /\
            mss_mvba_invoked (get_slot_state s st) = true /\
            slot_finalized s st = false)) eqn:Hcommit_guard;
        simpl in Hhandler.
      {
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        intros opened Hopened.
        left.
        exact Hopened.
      }
      {
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        intros opened Hopened.
        left.
        exact Hopened.
      }
    }
  Qed.

  Lemma honest_input_handler_completed_output_matches_state
      (me : Validator) (inp : McpInputT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (slot_no : nat) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      valid_mvba_certificate me inp st = (outs, st', sent) ->
    In (MOutputCompleted slot_no) outs ->
    slot_number_completed slot_no (mls_completed_slots st') = true.
  Proof.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler];
      try unfold honest_open_slot_handler in *;
      simpl; intros Hhandler Hin.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct (slot_opened s st || slot_resolved s st).
      { expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin; contradiction. }
      destruct
        (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [retained|] eqn:Hretained.
      {
        destruct
          (retained_finalization_certificate_valid
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate retained) eqn:Hvalid.
        {
          destruct
            (retained_finalization_recovery_ready
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate retained
               (open_slot_and_skip_lower s st));
            expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin.
          {
            destruct Hin as [Hin | [Hin | [Hin | [Hin | []]]]].
            1-3: discriminate.
            inversion Hin; subst slot_no.
            apply slot_number_completed_cons_true.
          }
          destruct Hin as [Hin | [Hin | []]]; discriminate.
        }
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin.
        destruct Hin as [Hin | [Hin | []]]; discriminate.
      }
      expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin.
      destruct Hin as [Hin | [Hin | []]]; discriminate.
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl in Hhandler.
    all: expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin; contradiction.
  Qed.

  Lemma honest_input_handler_completed_output_opened_or_opened_now
      (me : Validator) (inp : McpInputT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (slot_no : nat) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      valid_mvba_certificate me inp st = (outs, st', sent) ->
    In (MOutputCompleted slot_no) outs ->
    slot_number_opened slot_no (mls_open_slots st) = true \/
    exists opened,
      slot_number opened = slot_no /\
      In (MOutputOpened opened) outs.
  Proof.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler];
      try unfold honest_open_slot_handler in *;
      simpl; intros Hhandler Hin.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct (slot_opened s st || slot_resolved s st).
      { expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin; contradiction. }
      destruct
        (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [retained|] eqn:Hretained.
      {
        destruct
          (retained_finalization_certificate_valid
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate retained) eqn:Hvalid.
        {
          destruct
            (retained_finalization_recovery_ready
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate retained
               (open_slot_and_skip_lower s st));
            expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin.
          {
            destruct Hin as [Hin | [Hin | [Hin | [Hin | []]]]].
            1-3: discriminate.
            inversion Hin; subst slot_no.
            right.
            exists s.
            split.
            { destruct
                (ready_finalization_certificate_for_spec Hretained)
                as [Hslot _].
              rewrite Hslot.
              reflexivity. }
            simpl; auto.
          }
          destruct Hin as [Hin | [Hin | []]]; discriminate.
        }
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin.
        destruct Hin as [Hin | [Hin | []]]; discriminate.
      }
      expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin.
      destruct Hin as [Hin | [Hin | []]]; discriminate.
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl in Hhandler.
    all: expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin; contradiction.
  Qed.

  Lemma honest_input_handler_completed_output_not_skipped_before
      (me : Validator) (inp : McpInputT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (slot_no : nat) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      valid_mvba_certificate me inp st = (outs, st', sent) ->
    In (MOutputCompleted slot_no) outs ->
    slot_number_skipped slot_no (mls_skipped_slots st) = false.
  Proof.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler];
      try unfold honest_open_slot_handler in *;
      simpl; intros Hhandler Hin.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct (slot_opened s st || slot_resolved s st) eqn:Hguard.
      { expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin; contradiction. }
      destruct
        (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [retained|] eqn:Hretained.
      {
        destruct
          (retained_finalization_certificate_valid
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate retained) eqn:Hvalid.
        {
          destruct
            (retained_finalization_recovery_ready
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate retained
               (open_slot_and_skip_lower s st));
            expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin.
          {
            destruct Hin as [Hin | [Hin | [Hin | [Hin | []]]]].
            1-3: discriminate.
            inversion Hin; subst slot_no.
            destruct
              (ready_finalization_certificate_for_spec Hretained)
              as [Hslot _].
            rewrite Hslot.
            apply Bool.orb_false_iff in Hguard as [_ Hresolved].
            unfold slot_resolved, slot_number_resolved in Hresolved.
            apply Bool.orb_false_iff in Hresolved as [_ Hnot_skipped].
            exact Hnot_skipped.
          }
          destruct Hin as [Hin | [Hin | []]]; discriminate.
        }
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin.
        destruct Hin as [Hin | [Hin | []]]; discriminate.
      }
      expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin.
      destruct Hin as [Hin | [Hin | []]]; discriminate.
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl in Hhandler.
    all: expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; simpl in Hin; contradiction.
  Qed.

  Lemma honest_input_handler_completed_slots_source
      (me : Validator) (inp : McpInputT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      valid_mvba_certificate me inp st = (outs, st', sent) ->
    completed_slots_source st outs st'.
  Proof.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler];
      try unfold honest_open_slot_handler in *;
      simpl;
      intros Hhandler slot_no Hcompleted.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st)) eqn:Hguard.
      {
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        pose proof
          (add_pending_proposal_completed_slots_source
             proposal st slot_no Hcompleted) as [Hold | []].
        left.
        exact Hold.
      }
      expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
      left.
      exact Hcompleted.
    }
    {
      destruct (slot_opened s st || slot_resolved s st) eqn:Hguard.
      {
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        left.
        exact Hcompleted.
      }
      destruct
        (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [retained|] eqn:Hretained.
      {
        destruct
          (retained_finalization_certificate_valid
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate retained) eqn:Hvalid.
        {
          destruct
            (retained_finalization_recovery_ready
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate retained
               (open_slot_and_skip_lower s st)).
          {
            expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
            simpl in Hcompleted.
            apply slot_number_completed_cons_inv in Hcompleted as [Hnew | Hold].
            {
              right.
              simpl.
              right; right; right; left.
              f_equal.
              exact Hnew.
            }
            pose proof
              (open_slot_and_skip_lower_completed_slots_source
                 s st slot_no Hold) as [Hold' | []].
            left.
            exact Hold'.
          }
          expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
          pose proof
            (open_slot_and_skip_lower_completed_slots_source
               s st slot_no Hcompleted) as [Hold | []].
          left.
          exact Hold.
        }
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        pose proof
          (open_slot_and_skip_lower_completed_slots_source
             s st slot_no Hcompleted) as [Hold | []].
        left.
        exact Hold.
      }
      {
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        pose proof
          (open_slot_and_skip_lower_completed_slots_source
             s st slot_no Hcompleted) as [Hold | []].
        left.
        exact Hold.
      }
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl in Hhandler.
    all: expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler;
      left; exact Hcompleted.
  Qed.

  Lemma honest_input_handler_completed_slots_preserved
      (me : Validator) (inp : McpInputT) (st : McpLocalStateT) :
    let '(_, st', _) :=
      @honest_input_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _
        validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
        valid_commit_vote valid_fast_commit_certificate valid_mvba_input
        valid_mvba_certificate me inp st in
    completed_slots_preserved st st'.
  Proof.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler];
      try unfold honest_open_slot_handler in *;
      simpl.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st)).
      {
        apply add_pending_proposal_completed_slots_preserved.
      }
      {
        apply completed_slots_preserved_refl.
      }
    }
    {
      destruct (slot_opened s st || slot_resolved s st).
      {
        apply completed_slots_preserved_refl.
      }
      {
        destruct
          (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [retained|] eqn:Hretained.
        {
          destruct
            (retained_finalization_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained).
          {
            destruct
              (retained_finalization_recovery_ready
                 validators sign_fallback_entry sign_commit_entries
                 valid_commit_vote valid_fast_commit_certificate retained
                 (open_slot_and_skip_lower s st)); simpl;
              expose_finalization_recovery_goal ltac:(apply open_slot_and_skip_lower_completed_slots_preserved).
            {
              intros slot_no Hcompleted.
              pose proof
                (add_open_slot_completed_slots_preserved
                   s st slot_no Hcompleted) as Hcompleted'.
              unfold slot_number_completed in *.
              simpl.
              rewrite Hcompleted'.
              apply Bool.orb_true_r.
            }
            apply open_slot_and_skip_lower_completed_slots_preserved.
          }
          simpl.
          apply open_slot_and_skip_lower_completed_slots_preserved.
        }
        simpl.
        apply open_slot_and_skip_lower_completed_slots_preserved.
      }
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl.
    {
      apply put_slot_state_completed_slots_preserved.
    }
    {
      apply completed_slots_preserved_refl.
    }
  Qed.

  Lemma honest_input_handler_opened_slots_preserved
      (me : Validator) (inp : McpInputT) (st : McpLocalStateT) :
    let '(_, st', _) :=
      @honest_input_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _
        validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
        valid_commit_vote valid_fast_commit_certificate valid_mvba_input
        valid_mvba_certificate me inp st in
    opened_slots_preserved st st'.
  Proof.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler];
      try unfold honest_open_slot_handler in *;
      simpl.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st)).
      {
        apply add_pending_proposal_opened_slots_preserved.
      }
      {
        unfold opened_slots_preserved.
        intros slot_no Hopened.
        exact Hopened.
      }
    }
    {
      destruct (slot_opened s st || slot_resolved s st).
      {
        apply opened_slots_preserved_refl.
      }
      {
        destruct
          (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [retained|] eqn:Hretained.
        {
          destruct
            (retained_finalization_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained).
          {
            destruct
              (retained_finalization_recovery_ready
                 validators sign_fallback_entry sign_commit_entries
                 valid_commit_vote valid_fast_commit_certificate retained
                 (open_slot_and_skip_lower s st)); simpl;
              expose_finalization_recovery_goal ltac:(apply open_slot_and_skip_lower_opened_slots_preserved);
              apply open_slot_and_skip_lower_opened_slots_preserved.
          }
          simpl.
          apply open_slot_and_skip_lower_opened_slots_preserved.
        }
        simpl.
        apply open_slot_and_skip_lower_opened_slots_preserved.
      }
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl.
    {
      apply put_slot_state_opened_slots_preserved.
    }
    {
      apply opened_slots_preserved_refl.
    }
  Qed.

  Lemma honest_input_handler_skipped_slots_preserved
      (me : Validator) (inp : McpInputT) (st : McpLocalStateT) :
    let '(_, st', _) :=
      @honest_input_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _
        validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
        valid_commit_vote valid_fast_commit_certificate valid_mvba_input
        valid_mvba_certificate me inp st in
    skipped_slots_preserved st st'.
  Proof.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler];
      try unfold honest_open_slot_handler in *;
      simpl.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st)).
      {
        apply add_pending_proposal_skipped_slots_preserved.
      }
      {
        apply skipped_slots_preserved_refl.
      }
    }
    {
      destruct (slot_opened s st || slot_resolved s st).
      {
        apply skipped_slots_preserved_refl.
      }
      {
        destruct
          (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [retained|] eqn:Hretained.
        {
          destruct
            (retained_finalization_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained).
          {
            destruct
              (retained_finalization_recovery_ready
                 validators sign_fallback_entry sign_commit_entries
                 valid_commit_vote valid_fast_commit_certificate retained
                 (open_slot_and_skip_lower s st)); simpl;
              expose_finalization_recovery_goal ltac:(apply open_slot_and_skip_lower_skipped_slots_preserved);
              apply open_slot_and_skip_lower_skipped_slots_preserved.
          }
          simpl.
          apply open_slot_and_skip_lower_skipped_slots_preserved.
        }
        simpl.
        apply open_slot_and_skip_lower_skipped_slots_preserved.
      }
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl.
    {
      apply put_slot_state_skipped_slots_preserved.
    }
    {
      apply skipped_slots_preserved_refl.
    }
  Qed.

  Lemma honest_input_handler_skipped_slots_source
      (me : Validator) (inp : McpInputT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      valid_mvba_certificate me inp st = (outs, st', sent) ->
    skipped_slots_source st outs st'.
  Proof.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler];
      try unfold honest_open_slot_handler in *;
      simpl; intros Hhandler.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st)) eqn:Hguard.
      {
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        apply add_pending_proposal_skipped_slots_source.
      }
      {
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        intros slot_no Hskipped.
        left.
        exact Hskipped.
      }
    }
    {
      destruct (slot_opened s st || slot_resolved s st) eqn:Hguard.
      {
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        intros slot_no Hskipped.
        left.
        exact Hskipped.
      }
      {
        assert (Hskip_source :
          forall (outputs : list McpOutputT) (next : McpLocalStateT),
            In (MOutputOpened s) outputs ->
            mls_skipped_slots next =
              mls_skipped_slots (open_slot_and_skip_lower s st) ->
            skipped_slots_source st outputs next).
        {
          intros outputs next Houtput Hslots slot_no Hskipped.
          rewrite Hslots in Hskipped.
          destruct
            (open_slot_and_skip_lower_skipped_slots_source
               s st slot_no Hskipped)
            as [Hskipped_old |
                [opened [Hlt [Hnot_opened [Hnot_completed Hin]]]]].
          { left. exact Hskipped_old. }
          right.
          exists opened.
          repeat split; try assumption.
          simpl in Hin.
          destruct Hin as [Hin | []].
          inversion Hin; subst opened.
          exact Houtput.
        }
        destruct
          (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [retained|] eqn:Hretained.
        {
          destruct
            (retained_finalization_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained).
          {
            destruct
              (retained_finalization_recovery_ready
                 validators sign_fallback_entry sign_commit_entries
                 valid_commit_vote valid_fast_commit_certificate retained
                 (open_slot_and_skip_lower s st)).
            all: expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
            all: apply Hskip_source; simpl; auto.
          }
          expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
          apply Hskip_source; simpl; auto.
        }
        expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
        apply Hskip_source; simpl; auto.
      }
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl in Hhandler.
    {
      expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
      apply put_slot_state_skipped_slots_source.
    }
    expose_finalization_recovery Hhandler ltac:(missing_input_recovery Hhandler);
            inversion Hhandler; subst; clear Hhandler.
    intros slot_no Hskipped; left; exact Hskipped.
  Qed.

  Lemma honest_input_handler_local_state_wf
      (me : Validator) (inp : McpInputT) (st : McpLocalStateT) :
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      proposal_vector_wf vector) ->
    mcp_local_state_wf st ->
    let '(_, st', _) :=
      @honest_input_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _
        validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
        valid_commit_vote valid_fast_commit_certificate valid_mvba_input
        valid_mvba_certificate me inp st in
    mcp_local_state_wf st'.
  Proof.
    intros Hrecover Hwf.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler];
      try unfold honest_open_slot_handler in *;
      simpl.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st)); simpl.
      {
        destruct Hwf as [Hlog Hfinalized].
        split.
        {
          rewrite add_pending_proposal_preserves_log.
          exact Hlog.
        }
        {
          apply add_pending_proposal_finalized_vectors_wf.
          exact Hfinalized.
        }
      }
      exact Hwf.
    }
    {
      destruct (slot_opened s st || slot_resolved s st); simpl.
      { exact Hwf. }
      destruct
        (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [retained|] eqn:Hretained.
      {
        destruct
          (retained_finalization_certificate_valid
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate retained).
        {
          destruct
            (retained_finalization_recovery_ready
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate retained
               (open_slot_and_skip_lower s st)); simpl.
          {
            expose_finalization_recovery_goal ltac:(
              eapply open_slot_and_skip_lower_local_state_wf; eauto).
            pose proof
              (open_slot_and_skip_lower_local_state_wf
                 s (st:=st) Hwf)
              as [Hlog Hfinalized].
            split.
            {
              apply flush_completed_log_wf.
              { exact Hlog. }
              intros pv Hin.
              destruct Hin as [Hin | Hin].
              { subst pv.
                eapply Hrecover; eauto. }
              apply Hfinalized.
              exact Hin.
            }
            intros pv Hin.
            destruct Hin as [Hin | Hin].
            { subst pv.
              eapply Hrecover; eauto. }
            apply Hfinalized.
            exact Hin.
          }
          apply open_slot_and_skip_lower_local_state_wf.
          exact Hwf.
        }
        simpl.
        apply open_slot_and_skip_lower_local_state_wf.
        exact Hwf.
      }
      simpl.
      apply open_slot_and_skip_lower_local_state_wf.
      exact Hwf.
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl.
    all: exact Hwf.
  Qed.

  Lemma honest_input_handler_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (me : Validator) (inp : McpInputT) (st : McpLocalStateT) :
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      pv_slot vector = s) ->
    (forall mb cert,
      valid_mvba_certificate mb cert = true ->
      slot_ok (metablock_slot mb)) ->
    (forall s,
      inp = MInputOpenSlot s ->
      slot_opened s st || slot_resolved s st = false ->
      slot_ok s) ->
    mcp_local_state_uses_slots slot_ok st ->
    let '(_, st', _) :=
      @honest_input_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _
        validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
        valid_commit_vote valid_fast_commit_certificate valid_mvba_input
        valid_mvba_certificate me inp st in
    mcp_local_state_uses_slots slot_ok st'.
  Proof.
    intros Hrecover_slot Hmvba_slot Hopen_slot Huses.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler];
      try unfold honest_open_slot_handler in *;
      simpl.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st)); simpl.
      {
        apply add_pending_proposal_uses_slots.
        exact Huses.
      }
      exact Huses.
    }
    {
      destruct (slot_opened s st || slot_resolved s st)
        eqn:Hopen_guard; simpl.
      { exact Huses. }
      destruct
        (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [retained|] eqn:Hretained.
      {
        destruct
          (retained_finalization_certificate_valid
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate retained).
        {
          destruct
            (retained_finalization_recovery_ready
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate retained
               (open_slot_and_skip_lower s st)); simpl.
          {
            expose_finalization_recovery_goal ltac:(
              eapply open_slot_and_skip_lower_uses_slots; eauto).
            pose proof
              (open_slot_and_skip_lower_uses_slots
                 (slot_ok:=slot_ok) s (st:=st) Huses)
              as [Hlog Hfinalized].
            destruct
              (ready_finalization_certificate_for_spec Hretained)
              as [Hcert_slot _].
            pose proof
              (Hrecover_slot
                 (retained_finalization_slot retained)
                 (retained_finalization_entries retained)
                 _ _ _ Hrecovery) as Hpv_slot.
            assert (Hslot_ok : slot_ok s).
            {
              eapply Hopen_slot.
              { reflexivity. }
              { exact Hopen_guard. }
            }
            split.
            {
              apply flush_completed_log_uses_slots.
              { exact Hlog. }
              unfold finalized_vectors_use_slots, vectors_use_slots in *.
              intros pv Hin.
              destruct Hin as [Hin | Hin].
              { subst pv.
                rewrite Hpv_slot, Hcert_slot.
                exact Hslot_ok. }
              apply Hfinalized.
              exact Hin.
            }
            unfold finalized_vectors_use_slots, vectors_use_slots in *.
            intros pv Hin.
            destruct Hin as [Hin | Hin].
            { subst pv.
              rewrite Hpv_slot, Hcert_slot.
              exact Hslot_ok. }
            apply Hfinalized.
            exact Hin.
          }
          apply open_slot_and_skip_lower_uses_slots.
          exact Huses.
        }
        simpl.
        apply open_slot_and_skip_lower_uses_slots.
        exact Huses.
      }
      simpl.
      apply open_slot_and_skip_lower_uses_slots.
      exact Huses.
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl.
    all: exact Huses.
  Qed.

  Lemma honest_input_handler_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (me : Validator) (inp : McpInputT) (st : McpLocalStateT) :
    (forall s entries cert chunks shares vector,
      valid_fast_commit_certificate s entries cert = true ->
      recover_proposals s entries chunks shares = Some vector ->
      P vector) ->
    (forall s entries
       (cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)) chunks shares vector,
      fallback_commit_certificate_valid
        validators sign_fallback_entry sign_commit_entries valid_commit_vote
        s entries cert = true ->
      recover_proposals s entries chunks shares = Some vector ->
      P vector) ->
    (forall mb cert chunks shares vector,
      valid_mvba_certificate mb cert = true ->
      recover_proposals (metablock_slot mb) (metablock_entries mb) chunks shares = Some vector ->
      P vector) ->
    mcp_local_state_vectors_satisfy P st ->
    let '(_, st', _) :=
      @honest_input_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _
        validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
        valid_commit_vote valid_fast_commit_certificate valid_mvba_input
        valid_mvba_certificate me inp st in
    mcp_local_state_vectors_satisfy P st'.
  Proof.
    intros Hfast_vector Hfallback_vector Hmvba_vector Hsatisfy.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler];
      try unfold honest_open_slot_handler in *;
      simpl.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st)); simpl.
      {
        apply add_pending_proposal_vectors_satisfy.
        exact Hsatisfy.
      }
      exact Hsatisfy.
    }
    {
      destruct (slot_opened s st || slot_resolved s st); simpl.
      { exact Hsatisfy. }
      destruct
        (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [retained|] eqn:Hretained.
      {
        destruct
          (retained_finalization_certificate_valid
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate retained) eqn:Hvalid.
        {
          destruct
            (retained_finalization_recovery_ready
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate retained
               (open_slot_and_skip_lower s st)); simpl.
          {
            expose_finalization_recovery_goal ltac:(
              eapply open_slot_and_skip_lower_vectors_satisfy; eauto).
            lazymatch type of Hrecovery with
            | _ = Some ?vector =>
                assert (Hnew : P vector) by
                  (destruct retained; simpl in Hvalid, Hrecovery; eauto)
            end.
            pose proof
              (open_slot_and_skip_lower_vectors_satisfy
                 (P:=P) s Hsatisfy) as [Hlog Hfinalized].
            split.
            {
              apply flush_completed_log_vectors_satisfy.
              { exact Hlog. }
              intros pv Hin.
              destruct Hin as [Hin | Hin].
              { subst pv. exact Hnew. }
              apply Hfinalized.
              exact Hin.
            }
            intros pv Hin.
            destruct Hin as [Hin | Hin].
            { subst pv. exact Hnew. }
            apply Hfinalized.
            exact Hin.
          }
          apply open_slot_and_skip_lower_vectors_satisfy.
          exact Hsatisfy.
        }
        simpl.
        apply open_slot_and_skip_lower_vectors_satisfy.
        exact Hsatisfy.
      }
      apply open_slot_and_skip_lower_vectors_satisfy.
      exact Hsatisfy.
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl.
    all: exact Hsatisfy.
  Qed.

  Lemma honest_input_handler_log_resolution_wf
      (me : Validator) (inp : McpInputT) (st : McpLocalStateT) :
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      pv_slot vector = s) ->
    mcp_local_state_log_resolution_wf st ->
    let '(_, st', _) :=
      @honest_input_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _
        validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
        valid_commit_vote valid_fast_commit_certificate valid_mvba_input
        valid_mvba_certificate me inp st in
    mcp_local_state_log_resolution_wf st'.
  Proof.
    intros Hrecover_slot Hresolution.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler];
      try unfold honest_open_slot_handler in *;
      simpl.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st)); simpl.
      {
        apply add_pending_proposal_log_resolution_wf.
        exact Hresolution.
      }
      exact Hresolution.
    }
    {
      destruct (slot_opened s st || slot_resolved s st); simpl.
      { exact Hresolution. }
      destruct
        (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [retained|] eqn:Hretained.
      {
        destruct
          (retained_finalization_certificate_valid
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate retained).
        {
          destruct
            (retained_finalization_recovery_ready
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate retained
               (open_slot_and_skip_lower s st)); simpl.
          {
            expose_finalization_recovery_goal ltac:(
              eapply open_slot_and_skip_lower_log_resolution_wf; eauto).
            pose proof
              (open_slot_and_skip_lower_log_resolution_wf
                 s (st:=st) Hresolution)
              as [Hlog_resolved Hcompleted_finalized].
            apply update_slot_state_log_resolution_wf.
            split.
            {
              apply flush_completed_log_slots_resolved.
              {
                apply log_slots_resolved_completed_cons.
                exact Hlog_resolved.
              }
              apply completed_slots_have_finalized_vectors_cons.
              {
                rewrite (Hrecover_slot _ _ _ _ _ Hrecovery).
                reflexivity.
              }
              exact Hcompleted_finalized.
            }
            apply completed_slots_have_finalized_vectors_cons.
            {
              rewrite (Hrecover_slot _ _ _ _ _ Hrecovery).
              reflexivity.
            }
            exact Hcompleted_finalized.
          }
          apply open_slot_and_skip_lower_log_resolution_wf.
          exact Hresolution.
        }
        simpl.
        apply open_slot_and_skip_lower_log_resolution_wf.
        exact Hresolution.
      }
      apply open_slot_and_skip_lower_log_resolution_wf.
      exact Hresolution.
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false)) eqn:Hcommit_guard;
      simpl.
    all: exact Hresolution.
  Qed.

  Lemma fallback_commit_assigned_chunks_length_le
      (me : Validator) (evidence : list (Validator * EvidenceT))
      (chunks selected : list ChunkMessageT) :
    fallback_commit_assigned_chunks me evidence chunks = Some selected ->
    length selected <= length evidence.
  Proof.
    revert selected.
    induction evidence as [|[proposer ev] evidence IH];
      intros selected Hselected; simpl in Hselected.
    {
      inversion Hselected; subst.
      reflexivity.
    }
    destruct ev as
      [entry votes
      | entry voter signature proposer_signature
      | entry votes
      | equiv_slot equiv_proposer root1 signature1 root2 signature2];
      simpl in Hselected |- *.
    1, 2, 4: specialize (IH selected Hselected); lia.
    destruct (entry_root entry) as [root|].
    {
      destruct (assigned_chunk_for_entry me entry chunks) as [chunk|];
        try discriminate.
      destruct (fallback_commit_assigned_chunks me evidence chunks)
        as [rest|] eqn:Hrest; try discriminate.
      inversion Hselected; subst selected.
      specialize (IH rest eq_refl).
      simpl.
      lia.
    }
    specialize (IH selected Hselected).
    lia.
  Qed.

  Lemma chunk_broadcasts_length
      (chunks : list ChunkMessageT) :
    length
      (@chunk_broadcasts
         Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
         validators chunks) =
    length chunks * length validators.
  Proof.
    induction chunks as [|chunk chunks IH]; simpl.
    { reflexivity. }
    unfold broadcast at 1.
    rewrite List.length_app, List.length_map, IH.
    lia.
  Qed.

  Lemma try_emit_pending_fallback_commit_sent_length_le
      (me : Validator) (s : SlotT) (slot_state : McpSlotStateT) :
    length
      (snd
         (@try_emit_pending_fallback_commit
            Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
            _ _ validators decrypt_share sign_fallback_entry sign_commit_entries
            me s slot_state)) <=
    S (length validators) * length validators.
  Proof.
    unfold try_emit_pending_fallback_commit.
    destruct (mss_pending_mvba_decision slot_state) as [mb|] eqn:Hpending;
      simpl.
    2: lia.
    destruct
      (bool_decide
         (metablock_slot mb = s /\
          mss_finalized slot_state = false /\
          length (metablock_evidence mb) <= length validators))
      eqn:Hguard; simpl.
    2: lia.
    pose proof (bool_decide_eq_true_1 _ Hguard) as [_ [_ Hevidence]].
    destruct
      (fallback_commit_assigned_chunks
         me (metablock_evidence mb) (mss_chunks slot_state))
      as [chunks|] eqn:Hchunks; simpl.
    2: lia.
    rewrite List.length_app, chunk_broadcasts_length.
    unfold broadcast.
    rewrite List.length_map.
    pose proof
      (fallback_commit_assigned_chunks_length_le
         me (metablock_evidence mb) (mss_chunks slot_state)
         (selected:=chunks) Hchunks)
      as Hlength.
    rewrite
      (Nat.add_comm
         (length validators)
         (length validators * length validators)).
    apply Nat.add_le_mono_r.
    apply Nat.mul_le_mono_r.
    eapply Nat.le_trans.
    { apply filter_length_le. }
    exact (Nat.le_trans _ _ _ Hlength Hevidence).
  Qed.

  Lemma honest_input_handler_sent_length_le
      (me : Validator) (inp : McpInputT) (st : McpLocalStateT) :
    let '(_, _, sent) :=
      @honest_input_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _
        validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
        valid_commit_vote valid_fast_commit_certificate valid_mvba_input
        valid_mvba_certificate me inp st in
    length sent <=
      S (length validators) * length validators +
      match inp with
      | MInputOpenSlot s =>
          length
            (mss_buffered_messages
               (get_slot_state s (open_slot_and_skip_lower s st)))
      | _ => 0
      end.
  Proof.
    destruct inp as [proposal|s|s mb cert];
      cbn [honest_input_handler];
      try unfold honest_open_slot_handler in *;
      simpl.
    {
      destruct
        (own_slot_proposal me proposal &&
         negb (slot_resolved (proposal_slot proposal) st));
        simpl; lia.
    }
    {
      destruct (slot_opened s st || slot_resolved s st); simpl.
      { lia. }
      destruct
        (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate
           s (open_slot_and_skip_lower s st)
           (mls_finalization_certificates (add_open_slot s st))) as [retained|].
      {
        destruct
          (retained_finalization_certificate_valid
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate retained).
        {
          destruct
            (retained_finalization_recovery_ready
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate retained
               (open_slot_and_skip_lower s st)); simpl.
          {
            expose_finalization_recovery_goal ltac:(
              unfold broadcast; rewrite List.length_map; lia).
            unfold broadcast, buffered_messages_for_replay.
            rewrite List.length_map.
            lia.
          }
          unfold broadcast, buffered_messages_for_replay.
          rewrite List.length_app, !List.length_map.
          pose proof
            (filter_length_le
               (fun buffered : Validator * BufferedMcpMessage =>
                  bool_decide (buffered_mcp_message_slot (snd buffered) = s))
               (rev
                  (mss_buffered_messages
                     (get_slot_state s (open_slot_and_skip_lower s st)))))
            as Hfilter.
          rewrite List.length_rev in Hfilter.
          nia.
        }
        simpl.
        unfold buffered_messages_for_replay.
        rewrite List.length_map.
        etransitivity.
        { apply filter_length_le. }
        rewrite List.length_rev.
        lia.
      }
      unfold buffered_messages_for_replay.
      rewrite List.length_map.
      etransitivity.
      { apply filter_length_le. }
      rewrite List.length_rev.
      lia.
    }
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s st = true /\
          mss_mvba_invoked (get_slot_state s st) = true /\
          slot_finalized s st = false));
      simpl.
    {
      pose proof
        (try_emit_pending_fallback_commit_sent_length_le
           me s
           (set_pending_mvba_decision mb (get_slot_state s st)))
        as Hsent.
      nia.
    }
    {
      lia.
    }
  Qed.
End McpInputHandlerProofs.

Section McpInputTimerCommandProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Sig}.

  Let SlotT : Type := Slot Validator.
  Let EntryT : Type := @Entry Validator Root.
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpInputT : Type :=
    @McpInput Validator Payload Root Sig MvbaCert.
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.
  Let McpTimerT : Type := @McpTimer Validator.

  Variable validators : list Validator.
  Variable network_delta phase_gap clock_epsilon : nat.
  Variable sign_fallback_entry : Validator -> EntryT -> Sig.
  Variable sign_commit_entries :
    Validator -> SlotT -> list EntryT -> Sig.
  Variable valid_commit_vote :
    Validator -> @CommitVoteRecord Validator Root Share Sig -> bool.
  Variable decrypt_share : Validator -> SlotT -> Share.
  Variable recover_proposals :
    SlotT -> list EntryT ->
    list (@ChunkMessage Validator Root Chunk MerkleProof Sig) ->
    list (Validator * Share) ->
    option ProposalVectorT.
  Variable fast_certificate_shares : FastCommitCert -> list (Validator * Share).
  Variable valid_fast_commit_certificate :
    SlotT -> list EntryT -> FastCommitCert -> bool.
  Variable valid_mvba_input : MetaBlockT -> bool.
  Variable valid_mvba_certificate : MetaBlockT -> MvbaCert -> bool.

  Lemma honest_proposal_input_timer_commands_empty
      (me : Validator) (proposal : @Proposal Validator Payload)
      (st : McpLocalStateT) :
    honest_input_timer_commands (MvbaCert:=MvbaCert)
      network_delta phase_gap clock_epsilon
      me (MInputProposal proposal) st = [].
  Proof.
    reflexivity.
  Qed.

  Lemma honest_open_slot_output_timer_commands
      (me : Validator) (s : SlotT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    @honest_input_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      valid_mvba_certificate me (MInputOpenSlot s) st =
      (outs, st', sent) ->
    In (MOutputOpened s) outs ->
    honest_input_timer_commands (MvbaCert:=MvbaCert)
      network_delta phase_gap clock_epsilon
      me (MInputOpenSlot s) st =
    slot_phase_timer_commands network_delta phase_gap clock_epsilon s.
  Proof.
    simpl.
    destruct (slot_opened s st || slot_resolved s st) eqn:Hguard;
      intros Hhandler Hopened.
    {
      unfold honest_input_handler, honest_open_slot_handler in Hhandler.
      rewrite Hguard in Hhandler.
      inversion Hhandler; subst; simpl in Hopened.
      contradiction.
    }
    reflexivity.
  Qed.
End McpInputTimerCommandProofs.

Section McpNetHandlerProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Chunk}.
  Context `{!EqDecision MerkleProof}.
  Context `{!EqDecision Share}.
  Context `{!EqDecision Sig}.

  Let SlotT : Type := Slot Validator.
  Let ProposalT : Type := Proposal Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let CommitVoteRecordT : Type :=
    @CommitVoteRecord Validator Root Share Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpSlotStateT : Type :=
    @McpSlotState Validator Root Chunk MerkleProof Share Sig.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let McpLogT : Type := McpLog Validator Payload.
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.

  Variable validators : list Validator.
  Variable phase_gap : nat.
  Variable fallback_reencoded_chunk :
    SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> Chunk.
  Variable fallback_reencoded_merkle_proof :
    SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> MerkleProof.
  Variable decrypt_share : Validator -> SlotT -> Share.
  Variable recover_proposals :
    SlotT -> list EntryT ->
    list (@ChunkMessage Validator Root Chunk MerkleProof Sig) ->
    list (Validator * Share) ->
    option ProposalVectorT.
  Variable fast_certificate_shares : FastCommitCert -> list (Validator * Share).
  Variable fallback_decoded_root :
    Validator -> SlotT -> Validator ->
    list VoteMessageT -> list ChunkMessageT -> option (Root * Sig).
  Variable sign_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_slot : Validator -> SlotT -> Sig.
  Variable sign_commit_entries :
    Validator -> SlotT -> list EntryT -> Sig.
  Variable valid_chunk_message : ChunkMessageT -> bool.
  Variable valid_vote_message : Validator -> VoteMessageT -> bool.
  Variable valid_fast_metablock : MetaBlockT -> bool.
  Variable valid_commit_vote : Validator -> CommitVoteRecordT -> bool.
  Variable valid_fast_commit_certificate :
    SlotT -> list EntryT -> FastCommitCert -> bool.
  Variable valid_fallback_vote : Validator -> FallbackVoteMessageT -> bool.
  Variable valid_mvba_input : MetaBlockT -> bool.
  Variable try_fast_metablock :
    SlotT -> list VoteMessageT -> option MetaBlockT.
  Variable try_fast_commit_certificate :
    SlotT -> list EntryT -> list CommitVoteRecordT ->
    option FastCommitCert.
  Variable try_fallback_metablock :
    SlotT -> list FallbackVoteMessageT -> option MetaBlockT.

  Lemma metablock_entries_fast_qc_entries
      (s : SlotT) (entries : list EntryT) :
    @metablock_entries Validator Root Sig
      (mkMetaBlock
         s
         (List.map
            (fun entry =>
              (entry_proposer entry, EvidenceFastQC entry []))
            entries)
         None) = entries.
  Proof.
    unfold metablock_entries.
    induction entries as [|entry entries IH]; simpl.
    { reflexivity. }
    f_equal.
    exact IH.
  Qed.

  Lemma metablock_entries_fallback_qc_entries
      (s : SlotT) (entries : list EntryT) :
    @metablock_entries Validator Root Sig
      (mkMetaBlock
         s
         (List.map
            (fun entry =>
              (entry_proposer entry, EvidenceFallbackQC entry []))
            entries)
         (Some [])) = entries.
  Proof.
    unfold metablock_entries.
    induction entries as [|entry entries IH]; simpl.
    { reflexivity. }
    f_equal.
    exact IH.
  Qed.

  Lemma mcp_net_broadcast_length (msg : McpMessageT) :
    length (broadcast validators msg) = length validators.
  Proof.
    unfold broadcast.
    rewrite List.length_map.
    reflexivity.
  Qed.

  Lemma process_fast_metablock_sent_length_le
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state : McpSlotStateT) :
    let '(_, _, sent) :=
      @process_fast_metablock
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators decrypt_share recover_proposals sign_commit_entries
        valid_fast_metablock valid_commit_vote
        me s mb slot_state in
    length sent <= 2 * length validators.
  Proof.
    unfold process_fast_metablock.
    destruct (bool_decide (mss_fast_block_sent _ = false)); simpl.
    {
      destruct (bool_decide (mss_path_vote _ = PathVoteNone)); simpl.
      {
        rewrite List.length_app.
        repeat rewrite mcp_net_broadcast_length.
        lia.
      }
      {
        rewrite mcp_net_broadcast_length.
        lia.
      }
    }
    {
      lia.
    }
  Qed.

  Lemma process_fast_metablock_and_due_mvba_sent_length_le
      (me : Validator) (now : LocalTime) (s : SlotT) (mb : MetaBlockT)
      (slot_state : McpSlotStateT) :
    let '(_, _, sent) :=
      @process_fast_metablock_and_due_mvba
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators phase_gap decrypt_share recover_proposals
        sign_commit_entries valid_fast_metablock valid_commit_vote
        valid_mvba_input try_fallback_metablock
        me now s mb slot_state in
    length sent <= 2 * length validators.
  Proof.
    unfold process_fast_metablock_and_due_mvba.
    destruct
      (@process_fast_metablock
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
         _ _ _ validators decrypt_share recover_proposals sign_commit_entries
         valid_fast_metablock valid_commit_vote
         me s mb slot_state)
      as [[slot_state1 outs_fast] sent_fast] eqn:Hfast.
    destruct
      (@slot_mvba_phase_step
         Validator Payload Root Chunk MerkleProof Share Sig _
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s slot_state1)
      as [slot_state2 outs_mvba].
    simpl.
    pose proof
      (process_fast_metablock_sent_length_le me s mb slot_state)
      as Hlength.
    rewrite Hfast in Hlength.
    simpl in Hlength.
    exact Hlength.
  Qed.

  Lemma slot_phase_step_sent_length_le_with_validator_bound
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) :
    length (slot_proposers s) <= length validators ->
    let '(_, _, sent) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    length sent <= (length validators + 2) * length validators.
  Proof.
    intros Hproposers.
    pose proof
      (@slot_phase_step_sent_length_le
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share fallback_decoded_root sign_entry
         sign_fallback_entry sign_fallback_slot valid_fast_metablock
         valid_mvba_input try_fallback_metablock me now s st) as Hlength.
    destruct
      (@slot_phase_step
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share fallback_decoded_root sign_entry
         sign_fallback_entry sign_fallback_slot valid_fast_metablock
         valid_mvba_input try_fallback_metablock me now s st)
      as [[outs st'] sent] eqn:Hstep.
    eapply PeanoNat.Nat.le_trans.
    {
      exact Hlength.
    }
    apply PeanoNat.Nat.mul_le_mono_r.
    lia.
  Qed.

  Lemma two_broadcasts_le_net_handler_budget :
    2 * length validators <=
    (2 * length validators + 6) * length validators.
  Proof.
    apply PeanoNat.Nat.mul_le_mono_r.
    lia.
  Qed.

  Lemma slot_phase_budget_le_net_handler_budget :
    (length validators + 2) * length validators <=
    (2 * length validators + 6) * length validators.
  Proof.
    apply PeanoNat.Nat.mul_le_mono_r.
    lia.
  Qed.

  Lemma retry_retained_finalization_sent_length_le
      (s : SlotT) (st : McpLocalStateT) :
    let '(_, _, sent) :=
      @retry_retained_finalization
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate s st in
    length sent <= length validators.
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl; [lia|].
    destruct (slot_skipped s st); simpl; [lia|].
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|]; simpl; [|lia].
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st); simpl; [|lia].
    expose_finalization_recovery_goal ltac:(
      unfold broadcast; rewrite List.length_map; reflexivity).
    unfold broadcast.
    rewrite List.length_map.
    reflexivity.
  Qed.

  Lemma process_retained_finalization_certificate_sent_length_le
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st : McpLocalStateT) :
    let '(_, _, sent) :=
      @process_retained_finalization_certificate
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate
        cert st in
    length sent <= length validators.
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st); simpl.
    {
      expose_finalization_recovery_goal ltac:(
        unfold broadcast; rewrite List.length_map; reflexivity).
      unfold broadcast.
      rewrite List.length_map.
      reflexivity.
    }
    unfold broadcast.
    rewrite List.length_map.
    reflexivity.
  Qed.

  Lemma continue_after_chunk_progress_sent_length_le
      (me : Validator) (s : SlotT)
      (outputs : list McpOutputT) (st : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) :
    let '(_, _, sent') :=
      @continue_after_chunk_progress
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate
        me s (outputs, st, sent) in
    length sent' <=
      length sent +
      (S (length validators) * length validators + length validators).
  Proof.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state fallback_sent] eqn:Hfallback.
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s
         (put_slot_state s slot_state st))
      as [[recovery_outputs st'] recovery_sent] eqn:Hrecovery.
    simpl.
    rewrite !List.length_app.
    pose proof
      (@try_emit_pending_fallback_commit_sent_length_le
         Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
         _ _ validators sign_fallback_entry sign_commit_entries decrypt_share
         me s (get_slot_state s st)) as Hfallback_length.
    rewrite Hfallback in Hfallback_length.
    simpl in Hfallback_length.
    pose proof
      (retry_retained_finalization_sent_length_le
         s (put_slot_state s slot_state st)) as Hrecovery_length.
    rewrite Hrecovery in Hrecovery_length.
    simpl in Hrecovery_length.
    apply Nat.add_le_mono_l.
    apply Nat.add_le_mono; assumption.
  Qed.

  Lemma continue_after_chunk_progress_net_handler_budget
      (me : Validator) (s : SlotT)
      (outputs : list McpOutputT) (st : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) :
    length sent <= (length validators + 2) * length validators ->
    let '(_, _, sent') :=
      @continue_after_chunk_progress
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate
        me s (outputs, st, sent) in
    length sent' <=
      (2 * length validators + 6) * length validators.
  Proof.
    intros Hsent.
    destruct
      (@continue_after_chunk_progress
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
         _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
         sign_commit_entries valid_commit_vote valid_fast_commit_certificate
         me s (outputs, st, sent))
      as [[outputs' st'] sent'] eqn:Hprogress.
    simpl.
    pose proof
      (continue_after_chunk_progress_sent_length_le
         me s outputs st sent) as Hprogress_length.
    rewrite Hprogress in Hprogress_length.
    simpl in Hprogress_length.
    eapply Nat.le_trans.
    { exact Hprogress_length. }
    eapply Nat.le_trans.
    {
      eapply Nat.add_le_mono.
      { exact Hsent. }
      { reflexivity. }
    }
    nia.
  Qed.

  Lemma honest_net_handler_sent_length_le
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st : McpLocalStateT) :
    (forall s,
      active_participating s st = true ->
      length (slot_proposers s) <= length validators) ->
    let '(_, _, sent) :=
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote
        valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input try_fast_metablock
        try_fast_commit_certificate try_fallback_metablock
        now me src msg st in
    length sent <=
      (2 * length validators + 6) * length validators.
  Proof.
    intros Hproposer_bound.
    unfold honest_net_handler.
    pose proof (effective_received_message_ordinary src msg)
      as Heffective_ordinary.
    destruct (effective_received_message src msg)
      as [effective_src effective_msg].
    destruct effective_msg as
      [chunk|vote|s mb|vote|s entries cert|vote|vote|s entries cert
      |retained chunks|s mb cert|replay_src replay_msg];
      simpl in Heffective_ordinary; try contradiction;
      simpl.
    {
      destruct (valid_chunk_message chunk); simpl.
      {
        destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)).
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl;
            try lia.
          change
            (let '(_, _, sent') :=
               @continue_after_chunk_progress
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _ _ _
                 validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate me
                 (chunk_header_slot (chunk_message_header chunk))
                 ([],
                  put_slot_state
                    (chunk_header_slot (chunk_message_header chunk))
                    (record_chunk
                       (bool_decide
                          (now <=
                           slot_deadline
                             (chunk_header_slot (chunk_message_header chunk))))
                       chunk
                       (get_slot_state
                          (chunk_header_slot (chunk_message_header chunk)) st))
                    st,
                  []) in
             length sent' <=
               (length validators + (length validators + 0) + 6) *
                 length validators).
          replace
            ((length validators + (length validators + 0) + 6) *
               length validators)
            with ((2 * length validators + 6) * length validators)
            by nia.
          apply continue_after_chunk_progress_net_handler_budget.
          simpl; lia.
        }
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl;
            try lia.
          change
            (let '(_, _, sent') :=
               @continue_after_chunk_progress
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _ _ _
                 validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate me
                 (chunk_header_slot (chunk_message_header chunk))
                 ([], st, []) in
             length sent' <=
               (length validators + (length validators + 0) + 6) *
                 length validators).
          replace
            ((length validators + (length validators + 0) + 6) *
               length validators)
            with ((2 * length validators + 6) * length validators)
            by nia.
          apply continue_after_chunk_progress_net_handler_budget.
          simpl; lia.
        }
      }
      {
        lia.
      }
    }
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        pose proof (bool_decide_eq_true_1 _ Hguard)
          as [_ [_ Hactive]].
        pose proof
          (Hproposer_bound (vote_message_slot vote) Hactive)
          as Hproposers.
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then
            (record_valid_vote_chunks
               valid_chunk_message
               (bool_decide (now <= slot_deadline (vote_message_slot vote)))
               (vote_message_chunks vote) slot_state0)
          else
            record_vote vote
              (record_valid_vote_chunks
                 valid_chunk_message
                 (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                 (vote_message_chunks vote) slot_state0)).
        destruct
          (try_fast_metablock
             (vote_message_slot vote) (mss_votes slot_state))
          as [mb|] eqn:Hfast;
          simpl.
        {
          destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true));
            simpl.
          {
            destruct
              (@process_fast_metablock_and_due_mvba
                 Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _ _ _
        validators phase_gap decrypt_share recover_proposals sign_commit_entries
        valid_fast_metablock valid_commit_vote valid_mvba_input try_fallback_metablock
                 me now (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs] sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_fast_metablock_and_due_mvba_sent_length_le
                 me now (vote_message_slot vote) mb slot_state)
              as Hlength.
            rewrite Hprocess in Hlength.
            simpl in Hlength.
            apply continue_after_chunk_progress_net_handler_budget.
            eapply PeanoNat.Nat.le_trans.
            {
              exact Hlength.
            }
            rewrite Nat.add_0_r.
            replace
              (length validators + length validators)
              with (2 * length validators) by lia.
            apply PeanoNat.Nat.mul_le_mono_r.
            lia.
          }
          {
            pose proof
              (slot_phase_step_sent_length_le_with_validator_bound
                 me now (vote_message_slot vote)
                 (put_slot_state (vote_message_slot vote) slot_state st)
                 Hproposers) as Hlength.
            destruct
              (@slot_phase_step
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _
                 validators phase_gap
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root sign_entry
                 sign_fallback_entry sign_fallback_slot valid_fast_metablock
                 valid_mvba_input try_fallback_metablock me now
                 (vote_message_slot vote)
                 (put_slot_state (vote_message_slot vote) slot_state st))
              as [[outs_phase st_phase] sent_phase] eqn:Hphase.
            try rewrite Hphase in Hlength.
            simpl in Hlength |- *.
            apply continue_after_chunk_progress_net_handler_budget.
            exact Hlength.
          }
        }
        {
          pose proof
            (slot_phase_step_sent_length_le_with_validator_bound
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st)
               Hproposers) as Hlength.
          destruct
            (@slot_phase_step
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock me now
               (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          try rewrite Hphase in Hlength.
          simpl in Hlength |- *.
          apply continue_after_chunk_progress_net_handler_budget.
          exact Hlength.
        }
      }
      {
        lia.
      }
    }
    {
      destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true))
        eqn:Hguard;
        simpl.
      {
        destruct
          (@process_fast_metablock_and_due_mvba
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _ _ _
        validators phase_gap decrypt_share recover_proposals sign_commit_entries
        valid_fast_metablock valid_commit_vote valid_mvba_input try_fallback_metablock
             me now s mb (get_slot_state s st))
          as [[slot_state' outs] sent] eqn:Hprocess.
        simpl.
        pose proof
          (process_fast_metablock_and_due_mvba_sent_length_le
             me now s mb (get_slot_state s st)) as Hlength.
        rewrite Hprocess in Hlength.
        simpl in Hlength.
        eapply PeanoNat.Nat.le_trans.
        {
          exact Hlength.
        }
        exact two_broadcasts_le_net_handler_budget.
      }
      {
        lia.
      }
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false));
        simpl.
      {
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state))
          as [commit_cert|];
          simpl.
        {
          destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true));
            simpl.
          {
            destruct
              (@process_retained_finalization_certificate
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _ _ _ validators recover_proposals fast_certificate_shares
                 sign_fallback_entry sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote) (commit_vote_entries vote) commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote) (commit_vote_entries vote) commit_cert)
                    (put_slot_state (commit_vote_slot vote) slot_state st)))
              as [[outs st_commit] sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_retained_finalization_certificate_sent_length_le
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote) (commit_vote_entries vote) commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote) (commit_vote_entries vote) commit_cert)
                    (put_slot_state (commit_vote_slot vote) slot_state st)))
              as Hlength.
            rewrite Hprocess in Hlength.
            simpl in Hlength.
            eapply Nat.le_trans.
            { exact Hlength. }
            nia.
          }
          {
            lia.
          }
        }
        {
          lia.
        }
      }
      {
        lia.
      }
    }
    {
      destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false));
        simpl.
      {
        destruct (active_participating s st); simpl.
        {
          destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate
               (RetainedFastCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFastCommitCertificate s entries cert) st))
            as [[outputs st'] sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_sent_length_le
               (RetainedFastCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFastCommitCertificate s entries cert) st))
            as Hlength.
          rewrite Hprocess in Hlength.
          simpl in Hlength.
          eapply Nat.le_trans.
          { exact Hlength. }
          nia.
        }
        lia.
      }
      {
        lia.
      }
    }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        pose proof (bool_decide_eq_true_1 _ Hguard)
          as [_ [_ Hactive]].
        pose proof
          (Hproposer_bound (fallback_vote_slot vote) Hactive)
          as Hproposers.
        remember
          (record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st))
          as slot_state.
        pose proof
          (slot_phase_step_sent_length_le_with_validator_bound
             me now (fallback_vote_slot vote)
             (put_slot_state
                (fallback_vote_slot vote)
                slot_state
                st)
             Hproposers) as Hlength.
        destruct
          (@slot_phase_step
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (fallback_vote_slot vote)
             (put_slot_state
                (fallback_vote_slot vote)
                slot_state
                st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        try rewrite Hphase in Hlength.
        simpl in Hlength |- *.
        eapply PeanoNat.Nat.le_trans.
        {
          exact Hlength.
        }
        exact slot_phase_budget_le_net_handler_budget.
      }
      {
        lia.
      }
    }
    {
      destruct
        (bool_decide
           (validator_member
              validators (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true));
        simpl.
      {
        set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st)).
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state)) as [fallback_cert|];
          simpl.
        {
          destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert);
            simpl.
          {
            destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st)))
              as [[outs st_commit] sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_retained_finalization_certificate_sent_length_le
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st)))
              as Hlength.
            rewrite Hprocess in Hlength.
            simpl in Hlength.
            eapply Nat.le_trans.
            { exact Hlength. }
            nia.
          }
          lia.
        }
        lia.
      }
      lia.
    }
    {
      destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries valid_commit_vote
              s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false));
        simpl.
      {
        destruct (active_participating s st); simpl.
        {
          destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st))
            as [[outputs st'] sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_sent_length_le
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st))
            as Hlength.
          rewrite Hprocess in Hlength.
          simpl in Hlength.
          eapply Nat.le_trans.
          { exact Hlength. }
          nia.
        }
        lia.
      }
      lia.
    }
    {
      destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate retained chunks = true /\
            slot_finalized (retained_finalization_slot retained) st = false /\
            slot_skipped (retained_finalization_slot retained) st = false));
        simpl.
      {
        destruct
          (active_participating (retained_finalization_slot retained) st);
          simpl.
        {
          destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st)))
            as [[outputs st'] sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_sent_length_le
               retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st)))
            as Hlength.
          rewrite Hprocess in Hlength.
          simpl in Hlength.
          eapply Nat.le_trans.
          { exact Hlength. }
          nia.
        }
        lia.
      }
      lia.
    }
    lia.
  Qed.

  Lemma slot_mvba_phase_step_no_log_output
      (now : LocalTime) (s : SlotT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (log : McpLogT) :
    let '(_, outs) :=
      @slot_mvba_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        _
        phase_gap valid_fast_metablock
        valid_mvba_input try_fallback_metablock now s slot_state in
    In (MOutputLog log) outs ->
    False.
  Proof.
    unfold slot_mvba_phase_step.
    destruct
      (bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false)); simpl.
    { destruct
        (fast_metablock_from_evidence s (mss_evidence slot_state))
        as [mb|].
          { destruct
            (bool_decide
             (valid_fast_metablock mb = true /\
              valid_mvba_input mb = true)); simpl.
        { intros [Hin | []].
          discriminate. }
        destruct
          (try_fallback_metablock s (mss_fallback_votes slot_state))
          as [fallback_mb|].
        { destruct
            (bool_decide
               (metablock_for_slot s fallback_mb = true /\
                valid_mvba_input fallback_mb = true)); simpl.
          { intros [Hin | []].
            discriminate. }
          contradiction. }
        contradiction. }
      destruct
        (try_fallback_metablock s (mss_fallback_votes slot_state))
        as [mb|].
      { destruct
          (bool_decide
             (metablock_for_slot s mb = true /\
              valid_mvba_input mb = true)); simpl.
        { intros [Hin | []].
          discriminate. }
        contradiction. }
      contradiction. }
    contradiction.
  Qed.

  Lemma slot_mvba_phase_step_no_completed_output
      (now : LocalTime) (s : SlotT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (slot_no : nat) :
    let '(_, outs) :=
      @slot_mvba_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        _
        phase_gap valid_fast_metablock
        valid_mvba_input try_fallback_metablock now s slot_state in
    In (MOutputCompleted slot_no) outs ->
    False.
  Proof.
    unfold slot_mvba_phase_step.
    destruct
      (bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false)); simpl.
    { destruct
        (fast_metablock_from_evidence s (mss_evidence slot_state))
        as [mb|].
      { destruct
          (bool_decide
             (valid_fast_metablock mb = true /\
              valid_mvba_input mb = true)); simpl.
        { intros [Hin | []].
          discriminate. }
        destruct
          (try_fallback_metablock s (mss_fallback_votes slot_state))
          as [fallback_mb|].
        { destruct
            (bool_decide
               (metablock_for_slot s fallback_mb = true /\
                valid_mvba_input fallback_mb = true)); simpl.
          { intros [Hin | []].
            discriminate. }
          contradiction. }
        contradiction. }
      destruct
        (try_fallback_metablock s (mss_fallback_votes slot_state))
        as [mb|].
      { destruct
          (bool_decide
             (metablock_for_slot s mb = true /\
              valid_mvba_input mb = true)); simpl.
        { intros [Hin | []].
          discriminate. }
        contradiction. }
      contradiction. }
    contradiction.
  Qed.

  Lemma slot_mvba_phase_step_no_opened_output
      (now : LocalTime) (s : SlotT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (opened : SlotT) :
    let '(_, outs) :=
      @slot_mvba_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        _
        phase_gap valid_fast_metablock
        valid_mvba_input try_fallback_metablock now s slot_state in
    In (MOutputOpened opened) outs ->
    False.
  Proof.
    unfold slot_mvba_phase_step.
    destruct
      (bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false)); simpl.
    { destruct
        (fast_metablock_from_evidence s (mss_evidence slot_state))
        as [mb|].
      { destruct
          (bool_decide
             (valid_fast_metablock mb = true /\
              valid_mvba_input mb = true)); simpl.
        { intros [Hin | []].
          discriminate. }
        destruct
          (try_fallback_metablock s (mss_fallback_votes slot_state))
          as [fallback_mb|].
        { destruct
            (bool_decide
               (metablock_for_slot s fallback_mb = true /\
                valid_mvba_input fallback_mb = true)); simpl.
          { intros [Hin | []].
            discriminate. }
          contradiction. }
        contradiction. }
      destruct
        (try_fallback_metablock s (mss_fallback_votes slot_state))
        as [mb|].
      { destruct
          (bool_decide
             (metablock_for_slot s mb = true /\
              valid_mvba_input mb = true)); simpl.
        { intros [Hin | []].
          discriminate. }
        contradiction. }
      contradiction. }
    contradiction.
  Qed.

  Lemma slot_mvba_phase_step_no_finalized_output
      (now : LocalTime) (s : SlotT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (pv : ProposalVectorT) :
    let '(_, outs) :=
      @slot_mvba_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        _
        phase_gap valid_fast_metablock
        valid_mvba_input try_fallback_metablock now s slot_state in
    In (MOutputFinalized pv) outs ->
    False.
  Proof.
    unfold slot_mvba_phase_step.
    destruct
      (bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false)); simpl.
    { destruct
        (fast_metablock_from_evidence s (mss_evidence slot_state))
        as [mb|].
      { destruct
          (bool_decide
             (valid_fast_metablock mb = true /\
              valid_mvba_input mb = true)); simpl.
        { intros [Hin | []].
          discriminate. }
        destruct
          (try_fallback_metablock s (mss_fallback_votes slot_state))
          as [fallback_mb|].
        { destruct
            (bool_decide
               (metablock_for_slot s fallback_mb = true /\
                valid_mvba_input fallback_mb = true)); simpl.
          { intros [Hin | []].
            discriminate. }
          contradiction. }
        contradiction. }
      destruct
        (try_fallback_metablock s (mss_fallback_votes slot_state))
        as [mb|].
      { destruct
          (bool_decide
             (metablock_for_slot s mb = true /\
              valid_mvba_input mb = true)); simpl.
        { intros [Hin | []].
          discriminate. }
        contradiction. }
      contradiction. }
    contradiction.
  Qed.

  Lemma slot_phase_step_no_log_output
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) (log : McpLogT) :
    let '(outs, _, _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    In (MOutputLog log) outs ->
    False.
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st) eqn:Hactive; simpl.
    { destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s st)) as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      pose proof
        (slot_mvba_phase_step_no_log_output now s slot_state2 log)
        as Hno_log.
      destruct
        (@slot_mvba_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           _
           phase_gap valid_fast_metablock
           valid_mvba_input try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      simpl in Hno_log.
      exact Hno_log. }
    contradiction.
  Qed.

  Lemma slot_phase_step_no_completed_output
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) (slot_no : nat) :
    let '(outs, _, _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    In (MOutputCompleted slot_no) outs ->
    False.
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st) eqn:Hactive; simpl.
    { destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s st)) as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      pose proof
        (slot_mvba_phase_step_no_completed_output
           now s slot_state2 slot_no)
        as Hno_completed.
      destruct
        (@slot_mvba_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           _
           phase_gap valid_fast_metablock
           valid_mvba_input try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      simpl in Hno_completed.
      exact Hno_completed. }
    contradiction.
  Qed.

  Lemma slot_phase_step_no_opened_output
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) (opened : SlotT) :
    let '(outs, _, _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    In (MOutputOpened opened) outs ->
    False.
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st) eqn:Hactive; simpl.
    { destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s st)) as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      pose proof
        (slot_mvba_phase_step_no_opened_output now s slot_state2 opened)
        as Hno_opened.
      destruct
        (@slot_mvba_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           _
           phase_gap valid_fast_metablock
           valid_mvba_input try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      simpl in Hno_opened.
      exact Hno_opened. }
    contradiction.
  Qed.

  Lemma slot_phase_step_no_finalized_output
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) (pv : ProposalVectorT) :
    let '(outs, _, _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    In (MOutputFinalized pv) outs ->
    False.
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st) eqn:Hactive; simpl.
    { destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s st)) as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      pose proof
        (slot_mvba_phase_step_no_finalized_output now s slot_state2 pv)
        as Hno_finalized.
      destruct
        (@slot_mvba_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           _
           phase_gap valid_fast_metablock
           valid_mvba_input try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      simpl in Hno_finalized.
      exact Hno_finalized. }
    contradiction.
  Qed.

  Lemma speculative_fast_output_if_ready_only_speculative
      (s : SlotT) (mb : MetaBlockT) (slot_state : McpSlotStateT)
      (out : McpOutputT) :
    In out
      (speculative_fast_output_if_ready
         validators decrypt_share recover_proposals
         valid_fast_metablock valid_commit_vote s mb slot_state) ->
    exists pv, out = MOutputSpeculative pv.
  Proof.
    unfold speculative_fast_output_if_ready.
    destruct (_ && _); simpl; [| contradiction].
    match goal with |- context [recover_proposals ?s ?es ?cs ?ss] =>
      destruct (recover_proposals s es cs ss) end; simpl; [|contradiction].
    intros [Heq | []].
    inversion Heq.
    eauto.
  Qed.

  Lemma speculative_fast_output_on_new_share_quorum_only_speculative
      (s : SlotT) (entries : list EntryT)
      (before after : McpSlotStateT) (out : McpOutputT) :
    In out
      (speculative_fast_output_on_new_share_quorum
         validators decrypt_share recover_proposals
         valid_fast_metablock valid_commit_vote
         s entries before after) ->
    exists pv, out = MOutputSpeculative pv.
  Proof.
    unfold speculative_fast_output_on_new_share_quorum.
    destruct (fast_commit_share_quorum_reached _ _ _ _ _ _);
      [contradiction |].
    destruct (fast_metablock_from_evidence _ _) as [mb |];
      [| contradiction].
    destruct (bool_decide _); [| contradiction].
    apply speculative_fast_output_if_ready_only_speculative.
  Qed.

  Lemma process_fast_metablock_no_log_output
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (log : McpLogT) :
    let '(_, outs, _) :=
      @process_fast_metablock
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _ _ _
         validators decrypt_share recover_proposals sign_commit_entries
         valid_fast_metablock valid_commit_vote
        me s mb slot_state in
    In (MOutputLog log) outs ->
    False.
  Proof.
    unfold process_fast_metablock.
    destruct (bool_decide _); simpl; [| contradiction].
    all:
      destruct (bool_decide _); simpl;
      unfold speculative_fast_output_if_ready;
      destruct (_ && _); simpl;
      try match goal with |- context [recover_proposals ?s ?es ?cs ?ss] =>
        destruct (recover_proposals s es cs ss) end; simpl; intuition discriminate.
  Qed.

  Lemma process_fast_metablock_no_completed_output
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (slot_no : nat) :
    let '(_, outs, _) :=
      @process_fast_metablock
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _ _ _
         validators decrypt_share recover_proposals sign_commit_entries
         valid_fast_metablock valid_commit_vote
        me s mb slot_state in
    In (MOutputCompleted slot_no) outs ->
    False.
  Proof.
    unfold process_fast_metablock.
    destruct (bool_decide _); simpl; [| contradiction].
    all:
      destruct (bool_decide _); simpl;
      unfold speculative_fast_output_if_ready;
      destruct (_ && _); simpl;
      try match goal with |- context [recover_proposals ?s ?es ?cs ?ss] =>
        destruct (recover_proposals s es cs ss) end; simpl; intuition discriminate.
  Qed.

  Lemma process_fast_metablock_no_opened_output
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (opened : SlotT) :
    let '(_, outs, _) :=
      @process_fast_metablock
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _ _ _
         validators decrypt_share recover_proposals sign_commit_entries
         valid_fast_metablock valid_commit_vote
        me s mb slot_state in
    In (MOutputOpened opened) outs ->
    False.
  Proof.
    unfold process_fast_metablock.
    destruct (bool_decide _); simpl; [| contradiction].
    all:
      destruct (bool_decide _); simpl;
      unfold speculative_fast_output_if_ready;
      destruct (_ && _); simpl;
      try match goal with |- context [recover_proposals ?s ?es ?cs ?ss] =>
        destruct (recover_proposals s es cs ss) end; simpl; intuition discriminate.
  Qed.

  Lemma process_fast_metablock_no_finalized_output
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (pv : ProposalVectorT) :
    let '(_, outs, _) :=
      @process_fast_metablock
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _ _ _
         validators decrypt_share recover_proposals sign_commit_entries
         valid_fast_metablock valid_commit_vote
        me s mb slot_state in
    In (MOutputFinalized pv) outs ->
    False.
  Proof.
    unfold process_fast_metablock.
    destruct (bool_decide _); simpl; [| contradiction].
    all:
      destruct (bool_decide _); simpl;
      unfold speculative_fast_output_if_ready;
      destruct (_ && _); simpl;
      try match goal with |- context [recover_proposals ?s ?es ?cs ?ss] =>
        destruct (recover_proposals s es cs ss) end; simpl; intuition discriminate.
  Qed.

  Lemma process_fast_metablock_and_due_mvba_no_log_output
      (me : Validator) (now : LocalTime) (s : SlotT) (mb : MetaBlockT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (log : McpLogT) :
    let '(_, outs, _) :=
      @process_fast_metablock_and_due_mvba
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _ _ _
        validators phase_gap decrypt_share recover_proposals sign_commit_entries
        valid_fast_metablock valid_commit_vote valid_mvba_input try_fallback_metablock
        me now s mb slot_state in
    In (MOutputLog log) outs ->
    False.
  Proof.
    unfold process_fast_metablock_and_due_mvba.
    pose proof
      (process_fast_metablock_no_log_output me s mb slot_state log)
      as Hfast_no_log.
    destruct
      (@process_fast_metablock
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _ _ _
         validators decrypt_share recover_proposals sign_commit_entries
         valid_fast_metablock valid_commit_vote
         me s mb slot_state)
      as [[slot_state1 outs_fast] sent_fast] eqn:Hfast.
    simpl in Hfast_no_log.
    pose proof
      (slot_mvba_phase_step_no_log_output now s slot_state1 log)
      as Hmvba_no_log.
    destruct
      (@slot_mvba_phase_step
         Validator Payload Root Chunk MerkleProof Share Sig
         _
         phase_gap valid_fast_metablock
         valid_mvba_input try_fallback_metablock now s slot_state1)
      as [slot_state2 outs_mvba] eqn:Hmvba.
    simpl in Hmvba_no_log.
    simpl.
    rewrite List.in_app_iff.
    intros [Hin | Hin].
    { apply Hfast_no_log.
      exact Hin. }
    apply Hmvba_no_log.
    exact Hin.
  Qed.

  Lemma process_fast_metablock_and_due_mvba_no_completed_output
      (me : Validator) (now : LocalTime) (s : SlotT) (mb : MetaBlockT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (slot_no : nat) :
    let '(_, outs, _) :=
      @process_fast_metablock_and_due_mvba
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _ _ _
        validators phase_gap decrypt_share recover_proposals sign_commit_entries
        valid_fast_metablock valid_commit_vote valid_mvba_input try_fallback_metablock
        me now s mb slot_state in
    In (MOutputCompleted slot_no) outs ->
    False.
  Proof.
    unfold process_fast_metablock_and_due_mvba.
    pose proof
      (process_fast_metablock_no_completed_output
         me s mb slot_state slot_no)
      as Hfast_no_completed.
    destruct
      (@process_fast_metablock
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _ _ _
         validators decrypt_share recover_proposals sign_commit_entries
         valid_fast_metablock valid_commit_vote
         me s mb slot_state)
      as [[slot_state1 outs_fast] sent_fast] eqn:Hfast.
    simpl in Hfast_no_completed.
    pose proof
      (slot_mvba_phase_step_no_completed_output now s slot_state1 slot_no)
      as Hmvba_no_completed.
    destruct
      (@slot_mvba_phase_step
         Validator Payload Root Chunk MerkleProof Share Sig
         _
         phase_gap valid_fast_metablock
         valid_mvba_input try_fallback_metablock now s slot_state1)
      as [slot_state2 outs_mvba] eqn:Hmvba.
    simpl in Hmvba_no_completed.
    simpl.
    rewrite List.in_app_iff.
    intros [Hin | Hin].
    { apply Hfast_no_completed.
      exact Hin. }
    apply Hmvba_no_completed.
    exact Hin.
  Qed.

  Lemma process_fast_metablock_and_due_mvba_no_opened_output
      (me : Validator) (now : LocalTime) (s : SlotT) (mb : MetaBlockT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (opened : SlotT) :
    let '(_, outs, _) :=
      @process_fast_metablock_and_due_mvba
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _ _ _
        validators phase_gap decrypt_share recover_proposals sign_commit_entries
        valid_fast_metablock valid_commit_vote valid_mvba_input try_fallback_metablock
        me now s mb slot_state in
    In (MOutputOpened opened) outs ->
    False.
  Proof.
    unfold process_fast_metablock_and_due_mvba.
    pose proof
      (process_fast_metablock_no_opened_output me s mb slot_state opened)
      as Hfast_no_opened.
    destruct
      (@process_fast_metablock
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _ _ _
         validators decrypt_share recover_proposals sign_commit_entries
         valid_fast_metablock valid_commit_vote
         me s mb slot_state)
      as [[slot_state1 outs_fast] sent_fast] eqn:Hfast.
    simpl in Hfast_no_opened.
    pose proof
      (slot_mvba_phase_step_no_opened_output now s slot_state1 opened)
      as Hmvba_no_opened.
    destruct
      (@slot_mvba_phase_step
         Validator Payload Root Chunk MerkleProof Share Sig
         _
         phase_gap valid_fast_metablock
         valid_mvba_input try_fallback_metablock now s slot_state1)
      as [slot_state2 outs_mvba] eqn:Hmvba.
    simpl in Hmvba_no_opened.
    simpl.
    rewrite List.in_app_iff.
    intros [Hin | Hin].
    { apply Hfast_no_opened.
      exact Hin. }
    apply Hmvba_no_opened.
    exact Hin.
  Qed.

  Lemma process_fast_metablock_and_due_mvba_no_finalized_output
      (me : Validator) (now : LocalTime) (s : SlotT) (mb : MetaBlockT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (pv : ProposalVectorT) :
    let '(_, outs, _) :=
      @process_fast_metablock_and_due_mvba
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _ _ _
        validators phase_gap decrypt_share recover_proposals sign_commit_entries
        valid_fast_metablock valid_commit_vote valid_mvba_input try_fallback_metablock
        me now s mb slot_state in
    In (MOutputFinalized pv) outs ->
    False.
  Proof.
    unfold process_fast_metablock_and_due_mvba.
    pose proof
      (process_fast_metablock_no_finalized_output me s mb slot_state pv)
      as Hfast_no_finalized.
    destruct
      (@process_fast_metablock
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _ _ _
         validators decrypt_share recover_proposals sign_commit_entries
         valid_fast_metablock valid_commit_vote
         me s mb slot_state)
      as [[slot_state1 outs_fast] sent_fast] eqn:Hfast.
    simpl in Hfast_no_finalized.
    pose proof
      (slot_mvba_phase_step_no_finalized_output now s slot_state1 pv)
      as Hmvba_no_finalized.
    destruct
      (@slot_mvba_phase_step
         Validator Payload Root Chunk MerkleProof Share Sig
         _
         phase_gap valid_fast_metablock
         valid_mvba_input try_fallback_metablock now s slot_state1)
      as [slot_state2 outs_mvba] eqn:Hmvba.
    simpl in Hmvba_no_finalized.
    simpl.
    rewrite List.in_app_iff.
    intros [Hin | Hin].
    { apply Hfast_no_finalized.
      exact Hin. }
    apply Hmvba_no_finalized.
    exact Hin.
  Qed.

  Lemma slot_phase_step_log_extends_from_put_slot
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (st : McpLocalStateT) :
    let st0 := put_slot_state s slot_state st in
    let '(_, st', _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st0 in
    log_extends (mls_log st) (mls_log st').
  Proof.
    unfold slot_phase_step.
    destruct
      (active_participating s (put_slot_state s slot_state st))
      eqn:Hactive; simpl.
    { destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s (put_slot_state s slot_state st)))
        as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      repeat rewrite put_slot_state_preserves_log.
      apply log_extends_refl. }
    repeat rewrite put_slot_state_preserves_log.
    apply log_extends_refl.
  Qed.

  Lemma finalize_retained_certificate_log_extends
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st : McpLocalStateT) :
    let '(_, st', _) :=
      @finalize_retained_certificate
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ validators recover_proposals fast_certificate_shares cert st in
    log_extends (mls_log st) (mls_log st').
  Proof.
    expose_finalization_recovery_goal ltac:(apply log_extends_refl).
    unfold finalize_retained_certificate, emit_finalization_outputs.
    simpl.
    apply flush_completed_log_extends.
  Qed.

  Lemma process_retained_finalization_certificate_log_extends
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st : McpLocalStateT) :
    let '(_, st', _) :=
      @process_retained_finalization_certificate
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate
        cert st in
    log_extends (mls_log st) (mls_log st').
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st); simpl.
    { apply finalize_retained_certificate_log_extends. }
    apply log_extends_refl.
  Qed.

  Lemma retry_retained_finalization_log_extends
      (s : SlotT) (st : McpLocalStateT) :
    let '(_, st', _) :=
      @retry_retained_finalization
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate s st in
    log_extends (mls_log st) (mls_log st').
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl; [apply log_extends_refl|].
    destruct (slot_skipped s st); simpl; [apply log_extends_refl|].
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|]; simpl; [|apply log_extends_refl].
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st); simpl.
    { apply finalize_retained_certificate_log_extends. }
    apply log_extends_refl.
  Qed.

  Lemma continue_after_chunk_progress_log_extends
      (me : Validator) (s : SlotT)
      (result : list McpOutputT * McpLocalStateT *
        list (Validator * McpMessageT))
      (before : McpLocalStateT) :
    (let '(_, st, _) := result in
     log_extends (mls_log before) (mls_log st)) ->
    let '(_, st', _) :=
      @continue_after_chunk_progress
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate
        me s result in
    log_extends (mls_log before) (mls_log st').
  Proof.
    destruct result as [[outputs st] sent].
    intros Hbase.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state fallback_sent].
    pose proof
      (retry_retained_finalization_log_extends
         s (put_slot_state s slot_state st)) as Hretry.
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s
         (put_slot_state s slot_state st))
      as [[recovery_outputs st'] recovery_sent].
    simpl in Hretry |- *.
    eapply log_extends_trans.
    { exact Hbase. }
    exact Hretry.
  Qed.

  Lemma honest_net_handler_log_extends
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st : McpLocalStateT) :
    let '(_, st', _) :=
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote
        valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input try_fast_metablock
        try_fast_commit_certificate try_fallback_metablock
        now me src msg st in
    log_extends (mls_log st) (mls_log st').
  Proof.
    unfold honest_net_handler.
    pose proof (effective_received_message_ordinary src msg)
      as Heffective_ordinary.
    destruct (effective_received_message src msg)
      as [effective_src effective_msg].
    destruct effective_msg as
      [chunk|vote|s mb|vote|s entries cert|vote|vote|s entries cert
      |retained chunks|s mb cert|replay_src replay_msg];
      simpl in Heffective_ordinary; try contradiction;
      simpl.
    { destruct (valid_chunk_message chunk) eqn:Hvalid; simpl.
      { destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl.
        { set (s := chunk_header_slot (chunk_message_header chunk)).
          set (st_chunk :=
            put_slot_state s
              (record_chunk (bool_decide (now <= slot_deadline s)) chunk
                 (get_slot_state s st)) st).
          destruct (active_participating s st) eqn:Hactive; simpl.
          { change
              (let '(_, st', _) :=
                 @continue_after_chunk_progress
                   Validator Payload Root Chunk MerkleProof Share Sig
                   FastCommitCert MvbaCert _ _ _
                   validators decrypt_share recover_proposals fast_certificate_shares
                   sign_fallback_entry sign_commit_entries valid_commit_vote
                   valid_fast_commit_certificate me s ([], st_chunk, []) in
               log_extends (mls_log st) (mls_log st')).
            apply continue_after_chunk_progress_log_extends.
            unfold st_chunk.
            rewrite put_slot_state_preserves_log.
            apply log_extends_refl. }
          apply log_extends_refl. }
        { destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { change
              (let '(_, st', _) :=
                 @continue_after_chunk_progress
                   Validator Payload Root Chunk MerkleProof Share Sig
                   FastCommitCert MvbaCert _ _ _
                   validators decrypt_share recover_proposals fast_certificate_shares
                   sign_fallback_entry sign_commit_entries valid_commit_vote
                   valid_fast_commit_certificate me
                   (chunk_header_slot (chunk_message_header chunk))
                   ([], st, []) in
               log_extends (mls_log st) (mls_log st'))
              .
            apply continue_after_chunk_progress_log_extends.
            apply log_extends_refl. }
          apply log_extends_refl. } }
      apply log_extends_refl. }
    { destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl.
      { set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then
            (record_valid_vote_chunks
               valid_chunk_message
               (bool_decide (now <= slot_deadline (vote_message_slot vote)))
               (vote_message_chunks vote) slot_state0)
          else
            record_vote vote
              (record_valid_vote_chunks
                 valid_chunk_message
                 (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                 (vote_message_chunks vote) slot_state0)).
        apply continue_after_chunk_progress_log_extends.
        destruct (try_fast_metablock
                    (vote_message_slot vote) (mss_votes slot_state))
          as [mb|] eqn:Hfast.
        { destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl.
          { destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap decrypt_share recover_proposals sign_commit_entries
                 valid_fast_metablock valid_commit_vote valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs] sent].
            simpl.
            repeat rewrite put_slot_state_preserves_log.
            apply log_extends_refl. }
          apply slot_phase_step_log_extends_from_put_slot. }
        apply slot_phase_step_log_extends_from_put_slot. }
      apply log_extends_refl. }
    { destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true)) eqn:Hguard;
        simpl.
      { destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_mvba_input
             try_fallback_metablock me now s mb (get_slot_state s st))
          as [[slot_state' outs] sent].
        simpl.
        repeat rewrite put_slot_state_preserves_log.
        apply log_extends_refl. }
      apply log_extends_refl. }
    { destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl.
      { set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|] eqn:Hcert;
          simpl.
        { destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true)) eqn:Hcert_valid;
            simpl.
          { set (retained :=
              RetainedFastCommitCertificate
                (commit_vote_slot vote) (commit_vote_entries vote) commit_cert).
            set (st_cert :=
              remember_finalization_certificate retained
                (put_slot_state (commit_vote_slot vote) slot_state st)).
            destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate retained st_cert)
              as [[outputs st'] sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_retained_finalization_certificate_log_extends
                 retained st_cert) as Hlog.
            rewrite Hprocess in Hlog.
            simpl in Hlog.
            exact Hlog. }
          repeat rewrite put_slot_state_preserves_log.
          apply log_extends_refl. }
        repeat rewrite put_slot_state_preserves_log.
        apply log_extends_refl. }
      apply log_extends_refl. }
    { destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
        simpl.
      { destruct
          (active_participating s st);
          simpl.
        { pose proof
            (process_retained_finalization_certificate_log_extends
               (RetainedFastCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFastCommitCertificate s entries cert) st))
            as Hlog.
          simpl in Hlog.
          exact Hlog. }
        apply log_extends_refl. }
      apply log_extends_refl. }
    { destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true))
        eqn:Hguard;
        simpl.
      { apply slot_phase_step_log_extends_from_put_slot. }
      apply log_extends_refl. }
    { destruct
        (bool_decide
           (validator_member
              validators (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true))
        eqn:Hguard;
        simpl.
      { set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st)).
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state)) as [fallback_cert|];
          simpl.
        { destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert);
          simpl.
          { pose proof
              (process_retained_finalization_certificate_log_extends
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st)))
              as Hlog.
            simpl in Hlog.
            exact Hlog. }
          repeat rewrite put_slot_state_preserves_log.
          apply log_extends_refl. }
        repeat rewrite put_slot_state_preserves_log.
        apply log_extends_refl. }
      apply log_extends_refl. }
    { destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries valid_commit_vote
              s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false));
        simpl.
      { destruct
          (active_participating s st);
          simpl.
        { pose proof
            (process_retained_finalization_certificate_log_extends
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st))
            as Hlog.
          simpl in Hlog.
          exact Hlog. }
        apply log_extends_refl. }
      apply log_extends_refl. }
    { destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate retained chunks = true /\
            slot_finalized (retained_finalization_slot retained) st = false /\
            slot_skipped (retained_finalization_slot retained) st = false));
        simpl.
      { destruct
          (active_participating (retained_finalization_slot retained) st);
          simpl.
        { pose proof
            (process_retained_finalization_certificate_log_extends
               retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st))) as Hlog.
          simpl in Hlog.
          exact Hlog. }
        apply log_extends_refl. }
      apply log_extends_refl. }
    apply log_extends_refl.
  Qed.

  Lemma finalize_retained_certificate_log_output_matches_state
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) (log : McpLogT) :
    @finalize_retained_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ validators recover_proposals fast_certificate_shares cert st = (outputs, st', sent) ->
    In (MOutputLog log) outputs ->
    log = mls_log st'.
  Proof.
    expose_finalization_recovery_goal ltac:(
      intros Hhandler Hin; inversion Hhandler; subst; simpl in Hin;
      intuition congruence).
    unfold finalize_retained_certificate, emit_finalization_outputs.
    simpl.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    simpl in Hin.
    destruct Hin as [Hin | [Hin | [Hin | []]]].
    { discriminate. }
    { inversion Hin. reflexivity. }
    discriminate.
  Qed.

  Lemma process_retained_finalization_certificate_log_output_matches_state
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) (log : McpLogT) :
    @process_retained_finalization_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      cert st = (outputs, st', sent) ->
    In (MOutputLog log) outputs ->
    log = mls_log st'.
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st).
    { eapply finalize_retained_certificate_log_output_matches_state. }
    simpl; intros Hhandler Hin.
    inversion Hhandler; subst; contradiction.
  Qed.

  Lemma retry_retained_finalization_log_output_matches_state
      (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) (log : McpLogT) :
    @retry_retained_finalization
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      s st = (outputs, st', sent) ->
    In (MOutputLog log) outputs ->
    log = mls_log st'.
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    { intros Hhandler Hin. inversion Hhandler; subst; contradiction. }
    destruct (slot_skipped s st); simpl.
    { intros Hhandler Hin. inversion Hhandler; subst; contradiction. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|]; simpl.
    { destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate cert st).
      { eapply finalize_retained_certificate_log_output_matches_state. }
      intros Hhandler Hin; inversion Hhandler; subst; contradiction. }
    intros Hhandler Hin; inversion Hhandler; subst; contradiction.
  Qed.

  Lemma continue_after_chunk_progress_log_output_matches_state
      (me : Validator) (s : SlotT)
      (base_outputs : list McpOutputT) (base_st : McpLocalStateT)
      (base_sent : list (Validator * McpMessageT))
      (outputs : list McpOutputT) (st' : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) (log : McpLogT) :
    (forall log', ~ In (MOutputLog log') base_outputs) ->
    @continue_after_chunk_progress
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      me s (base_outputs, base_st, base_sent) = (outputs, st', sent) ->
    In (MOutputLog log) outputs ->
    log = mls_log st'.
  Proof.
    intros Hbase_no_log.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s base_st))
      as [slot_state fallback_sent].
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s
         (put_slot_state s slot_state base_st))
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    simpl.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    apply List.in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    { exfalso. eapply Hbase_no_log. exact Hin. }
    eapply retry_retained_finalization_log_output_matches_state; eauto.
  Qed.

  Lemma process_retained_finalization_certificate_with_prefix_log_output_matches_state
      (prefix : list McpOutputT)
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (before : McpLocalStateT)
      (outputs : list McpOutputT) (st' : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) (log : McpLogT) :
    (forall log', ~ In (MOutputLog log') prefix) ->
    (let '(recovery_outputs, recovery_st, recovery_sent) :=
       @process_retained_finalization_certificate
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ validators recover_proposals fast_certificate_shares
         sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert before in
     (prefix ++ recovery_outputs, recovery_st, recovery_sent)) =
      (outputs, st', sent) ->
    In (MOutputLog log) outputs ->
    log = mls_log st'.
  Proof.
    intros Hprefix.
    destruct
      (process_retained_finalization_certificate
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate cert before)
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hprocess.
    simpl.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    apply List.in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    { exfalso. eapply Hprefix. exact Hin. }
    eapply process_retained_finalization_certificate_log_output_matches_state;
      eauto.
  Qed.

  Lemma honest_net_handler_log_output_matches_state
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (log : McpLogT) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outs, st', sent) ->
    In (MOutputLog log) outs ->
    log = mls_log st'.
  Proof.
    unfold honest_net_handler.
    pose proof (effective_received_message_ordinary src msg)
      as Heffective_ordinary.
    destruct (effective_received_message src msg)
      as [effective_src effective_msg].
    destruct effective_msg as
      [chunk|vote|s mb|vote|s entries cert|vote|vote|s entries cert
      |retained chunks|s mb cert|replay_src replay_msg];
      simpl in Heffective_ordinary; try contradiction;
      simpl; intros Hhandler Hin.
    { destruct (valid_chunk_message chunk) eqn:Hvalid; simpl in Hhandler.
      { destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl in Hhandler.
        { set (s := chunk_header_slot (chunk_message_header chunk)).
          set (st_chunk :=
            put_slot_state s
              (record_chunk (bool_decide (now <= slot_deadline s)) chunk
                 (get_slot_state s st)) st).
          fold s st_chunk in Hhandler.
          destruct (active_participating s st) eqn:Hactive;
            simpl in Hhandler.
          { eapply
              (continue_after_chunk_progress_log_output_matches_state
                 me s [] st_chunk []
                 (outputs := outs) (st' := st') (sent := sent) log).
            { intros log' Hin'. contradiction. }
            { exact Hhandler. }
            exact Hin. }
          inversion Hhandler; subst; simpl in Hin; contradiction. }
        { set (s := chunk_header_slot (chunk_message_header chunk)).
          fold s in Hhandler.
          destruct (active_participating s st) eqn:Hactive;
            simpl in Hhandler.
          { eapply
              (continue_after_chunk_progress_log_output_matches_state
                 me s [] st []
                 (outputs := outs) (st' := st') (sent := sent) log).
            { intros log' Hin'. contradiction. }
            { exact Hhandler. }
            exact Hin. }
          inversion Hhandler; subst; simpl in Hin; contradiction. } }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
    { destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl in Hhandler.
      { set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then
            (record_valid_vote_chunks
               valid_chunk_message
               (bool_decide (now <= slot_deadline (vote_message_slot vote)))
               (vote_message_chunks vote) slot_state0)
          else
            record_vote vote
              (record_valid_vote_chunks
                 valid_chunk_message
                 (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                 (vote_message_chunks vote) slot_state0)).
        fold slot_state0 in Hhandler.
        fold slot_state in Hhandler.
        destruct (try_fast_metablock
                    (vote_message_slot vote) (mss_votes slot_state))
          as [mb|] eqn:Hfast;
          simpl in Hhandler.
        { destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl in Hhandler.
          { destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap decrypt_share recover_proposals sign_commit_entries
                 valid_fast_metablock valid_commit_vote valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs_fast] sent_fast] eqn:Hfast_step.
            simpl in Hhandler.
            eapply
              (continue_after_chunk_progress_log_output_matches_state
                 me (vote_message_slot vote) outs_fast
                 (put_slot_state
                    (vote_message_slot vote) slot_state' st)
                 sent_fast (outputs := outs) (st' := st') (sent := sent) log).
            { intros log' Hin'.
              pose proof
                (process_fast_metablock_and_due_mvba_no_log_output
                   me now (vote_message_slot vote) mb slot_state log')
                as Hno_log.
              rewrite Hfast_step in Hno_log.
              simpl in Hno_log.
              exact (Hno_log Hin'). }
            { exact Hhandler. }
            exact Hin. }
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock me now
               (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          simpl in Hhandler.
          eapply
            (continue_after_chunk_progress_log_output_matches_state
               me (vote_message_slot vote) outs_phase st_phase sent_phase
               (outputs := outs) (st' := st') (sent := sent) log).
          { intros log' Hin'.
            pose proof
              (slot_phase_step_no_log_output
                 me now (vote_message_slot vote)
                 (put_slot_state (vote_message_slot vote) slot_state st)
                 log') as Hno_log.
            rewrite Hphase in Hno_log.
            simpl in Hno_log.
            exact (Hno_log Hin'). }
          { simpl. exact Hhandler. }
          exact Hin. }
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hhandler.
        eapply
          (continue_after_chunk_progress_log_output_matches_state
             me (vote_message_slot vote) outs_phase st_phase sent_phase
             (outputs := outs) (st' := st') (sent := sent) log).
        { intros log' Hin'.
          pose proof
            (slot_phase_step_no_log_output
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st)
               log') as Hno_log.
          rewrite Hphase in Hno_log.
          simpl in Hno_log.
          exact (Hno_log Hin'). }
        { exact Hhandler. }
        exact Hin. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
    { destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true)) eqn:Hguard;
        simpl in Hhandler.
      { pose proof
          (process_fast_metablock_and_due_mvba_no_log_output
             me now s mb (get_slot_state s st) log)
          as Hno_log.
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_mvba_input
             try_fallback_metablock me now s mb (get_slot_state s st))
          as [[slot_state' outs_fast] sent_fast] eqn:Hfast_step.
        simpl in Hno_log.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        apply Hno_log.
        exact Hin. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
    { destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl in Hhandler.
      { set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        fold slot_state in Hhandler.
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|] eqn:Hcert;
          simpl in Hhandler.
        { set (st_before_commit :=
            put_slot_state (commit_vote_slot vote) slot_state st).
          fold st_before_commit in Hhandler.
          destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true)) eqn:Hcert_valid;
            simpl in Hhandler.
          { eapply
              (process_retained_finalization_certificate_with_prefix_log_output_matches_state
                 (speculative_fast_output_on_new_share_quorum
                    validators decrypt_share recover_proposals
                    valid_fast_metablock valid_commit_vote
                    (commit_vote_slot vote) (commit_vote_entries vote)
                    (get_slot_state (commit_vote_slot vote) st) slot_state)
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote) (commit_vote_entries vote)
                    commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote) (commit_vote_entries vote)
                       commit_cert)
                    st_before_commit)
                 (outputs := outs) (st' := st') (sent := sent) log).
            { intros log' Hin'.
              destruct
                (speculative_fast_output_on_new_share_quorum_only_speculative
                   _ _ _ _ _ Hin') as [spec_pv Heq].
              subst; discriminate. }
            { exact Hhandler. }
            exact Hin. }
          simpl in Hhandler.
          inversion Hhandler; subst; clear Hhandler.
          destruct
            (speculative_fast_output_on_new_share_quorum_only_speculative
               _ _ _ _ _ Hin) as [spec_pv Heq].
          subst; discriminate. }
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        destruct
          (speculative_fast_output_on_new_share_quorum_only_speculative
             _ _ _ _ _ Hin) as [spec_pv Heq].
        subst; discriminate. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
      { destruct
          (bool_decide
             (valid_fast_commit_certificate s entries cert = true /\
              slot_finalized s st = false /\
              slot_skipped s st = false)) eqn:Hguard;
          simpl in Hhandler.
      { destruct (active_participating s st) eqn:Hactive;
          simpl in Hhandler.
        { eapply
            process_retained_finalization_certificate_log_output_matches_state;
            eauto. }
        inversion Hhandler; subst; simpl in Hin; contradiction. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
    { destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true))
        eqn:Hguard;
        simpl in Hhandler.
      { set (slot_state :=
          record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st)).
        fold slot_state in Hhandler.
        pose proof
          (slot_phase_step_no_log_output
             me now (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st)
             log) as Hno_log.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hno_log.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        apply Hno_log.
        exact Hin. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
    { destruct
        (bool_decide
           (validator_member
              validators (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true)) eqn:Hguard;
        simpl in Hhandler.
      { set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st)).
        fold slot_state in Hhandler.
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state)) as [fallback_cert|];
          simpl in Hhandler.
        { set (st_before_commit :=
            put_slot_state (fallback_commit_vote_slot vote) slot_state st).
          fold st_before_commit in Hhandler.
          destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert);
            simpl in Hhandler.
          { destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    st_before_commit))
              as [[recovery_outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl in Hhandler.
            inversion Hhandler; subst; clear Hhandler.
            eapply process_retained_finalization_certificate_log_output_matches_state;
              eauto. }
          inversion Hhandler; subst; simpl in Hin; contradiction. }
        inversion Hhandler; subst; simpl in Hin; contradiction. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
      { destruct
          (bool_decide
             (fallback_commit_certificate_valid
                validators sign_fallback_entry sign_commit_entries valid_commit_vote
                s entries cert = true /\
              slot_finalized s st = false /\
              slot_skipped s st = false));
          simpl in Hhandler.
      { destruct (active_participating s st) eqn:Hactive;
          simpl in Hhandler.
        { eapply
            process_retained_finalization_certificate_log_output_matches_state;
            eauto. }
        inversion Hhandler; subst; simpl in Hin; contradiction. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
    { destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate retained chunks = true /\
            slot_finalized (retained_finalization_slot retained) st = false /\
            slot_skipped (retained_finalization_slot retained) st = false));
        simpl in Hhandler.
      { destruct
          (active_participating (retained_finalization_slot retained) st);
          simpl in Hhandler.
        { eapply
            process_retained_finalization_certificate_log_output_matches_state;
            eauto. }
        inversion Hhandler; subst; simpl in Hin; contradiction. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
    inversion Hhandler; subst; simpl in Hin; contradiction.
  Qed.

  Lemma finalize_retained_certificate_finalized_output_matches_state
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) (pv : ProposalVectorT) :
    @finalize_retained_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ validators recover_proposals fast_certificate_shares cert st = (outputs, st', sent) ->
    In (MOutputFinalized pv) outputs ->
    In pv (mls_finalized_vectors st').
  Proof.
    expose_finalization_recovery_goal ltac:(
      intros Hhandler Hin; inversion Hhandler; subst; simpl in Hin;
      intuition congruence).
    unfold finalize_retained_certificate, emit_finalization_outputs.
    simpl.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    simpl in Hin.
    destruct Hin as [Hin | [Hin | [Hin | []]]].
    { inversion Hin; subst. simpl. left. reflexivity. }
    { discriminate. }
    discriminate.
  Qed.

  Lemma process_retained_finalization_certificate_finalized_output_matches_state
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) (pv : ProposalVectorT) :
    @process_retained_finalization_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      cert st = (outputs, st', sent) ->
    In (MOutputFinalized pv) outputs ->
    In pv (mls_finalized_vectors st').
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st).
    { eapply finalize_retained_certificate_finalized_output_matches_state. }
    simpl; intros Hhandler Hin.
    inversion Hhandler; subst; contradiction.
  Qed.

  Lemma retry_retained_finalization_finalized_output_matches_state
      (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) (pv : ProposalVectorT) :
    @retry_retained_finalization
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      s st = (outputs, st', sent) ->
    In (MOutputFinalized pv) outputs ->
    In pv (mls_finalized_vectors st').
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    { intros Hhandler Hin. inversion Hhandler; subst; contradiction. }
    destruct (slot_skipped s st); simpl.
    { intros Hhandler Hin. inversion Hhandler; subst; contradiction. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|]; simpl.
    { destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate cert st).
      { eapply finalize_retained_certificate_finalized_output_matches_state. }
      intros Hhandler Hin; inversion Hhandler; subst; contradiction. }
    intros Hhandler Hin; inversion Hhandler; subst; contradiction.
  Qed.

  Lemma continue_after_chunk_progress_finalized_output_matches_state
      (me : Validator) (s : SlotT)
      (base_outputs : list McpOutputT) (base_st : McpLocalStateT)
      (base_sent : list (Validator * McpMessageT))
      (outputs : list McpOutputT) (st' : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) (pv : ProposalVectorT) :
    (forall pv', ~ In (MOutputFinalized pv') base_outputs) ->
    @continue_after_chunk_progress
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      me s (base_outputs, base_st, base_sent) = (outputs, st', sent) ->
    In (MOutputFinalized pv) outputs ->
    In pv (mls_finalized_vectors st').
  Proof.
    intros Hbase_no_finalized.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s base_st))
      as [slot_state fallback_sent].
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s
         (put_slot_state s slot_state base_st))
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    simpl.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    apply List.in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    { exfalso. eapply Hbase_no_finalized. exact Hin. }
    eapply retry_retained_finalization_finalized_output_matches_state; eauto.
  Qed.

  Lemma process_retained_finalization_certificate_with_prefix_finalized_output_matches_state
      (prefix : list McpOutputT)
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (before : McpLocalStateT)
      (outputs : list McpOutputT) (st' : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) (pv : ProposalVectorT) :
    (forall pv', ~ In (MOutputFinalized pv') prefix) ->
    (let '(recovery_outputs, recovery_st, recovery_sent) :=
       @process_retained_finalization_certificate
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ validators recover_proposals fast_certificate_shares
         sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert before in
     (prefix ++ recovery_outputs, recovery_st, recovery_sent)) =
      (outputs, st', sent) ->
    In (MOutputFinalized pv) outputs ->
    In pv (mls_finalized_vectors st').
  Proof.
    intros Hprefix.
    destruct
      (process_retained_finalization_certificate
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate cert before)
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hprocess.
    simpl.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    apply List.in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    { exfalso. eapply Hprefix. exact Hin. }
    eapply process_retained_finalization_certificate_finalized_output_matches_state;
      eauto.
  Qed.

  Lemma honest_net_handler_finalized_output_matches_state
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (pv : ProposalVectorT) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outs, st', sent) ->
    In (MOutputFinalized pv) outs ->
    In pv (mls_finalized_vectors st').
  Proof.
    unfold honest_net_handler.
    pose proof (effective_received_message_ordinary src msg)
      as Heffective_ordinary.
    destruct (effective_received_message src msg)
      as [effective_src effective_msg].
    destruct effective_msg as
      [chunk|vote|s mb|vote|s entries cert|vote|vote|s entries cert
      |retained chunks|s mb cert|replay_src replay_msg];
      simpl in Heffective_ordinary; try contradiction;
      simpl; intros Hhandler Hin.
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid; simpl in Hhandler.
      {
        destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl in Hhandler.
        {
          set (s := chunk_header_slot (chunk_message_header chunk)).
          set (st_chunk :=
            put_slot_state s
              (record_chunk (bool_decide (now <= slot_deadline s)) chunk
                 (get_slot_state s st)) st).
          fold s st_chunk in Hhandler.
          destruct (active_participating s st) eqn:Hactive;
            simpl in Hhandler.
          { eapply
              (continue_after_chunk_progress_finalized_output_matches_state
                 me s [] st_chunk []
                 (outputs := outs) (st' := st') (sent := sent) pv).
            { intros pv' Hin'. contradiction. }
            { exact Hhandler. }
            exact Hin. }
          inversion Hhandler; subst; simpl in Hin; contradiction.
        }
        {
          set (s := chunk_header_slot (chunk_message_header chunk)).
          fold s in Hhandler.
          destruct (active_participating s st) eqn:Hactive;
            simpl in Hhandler.
          { eapply
              (continue_after_chunk_progress_finalized_output_matches_state
                 me s [] st []
                 (outputs := outs) (st' := st') (sent := sent) pv).
            { intros pv' Hin'. contradiction. }
            { exact Hhandler. }
            exact Hin. }
          inversion Hhandler; subst; simpl in Hin; contradiction.
        }
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then
            (record_valid_vote_chunks
               valid_chunk_message
               (bool_decide (now <= slot_deadline (vote_message_slot vote)))
               (vote_message_chunks vote) slot_state0)
          else
            record_vote vote
              (record_valid_vote_chunks
                 valid_chunk_message
                 (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                 (vote_message_chunks vote) slot_state0)).
        fold slot_state0 in Hhandler.
        fold slot_state in Hhandler.
        destruct (try_fast_metablock
                    (vote_message_slot vote) (mss_votes slot_state))
          as [mb|] eqn:Hfast;
          simpl in Hhandler.
        {
          destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl in Hhandler.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap decrypt_share recover_proposals sign_commit_entries
                 valid_fast_metablock valid_commit_vote valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs_fast] sent_fast] eqn:Hfast_step.
            simpl in Hhandler.
            eapply
              (continue_after_chunk_progress_finalized_output_matches_state
                 me (vote_message_slot vote) outs_fast
                 (put_slot_state
                    (vote_message_slot vote) slot_state' st)
                 sent_fast (outputs := outs) (st' := st') (sent := sent) pv).
            { intros pv' Hin'.
              pose proof
                (process_fast_metablock_and_due_mvba_no_finalized_output
                   me now (vote_message_slot vote) mb slot_state pv')
                as Hno_finalized.
              rewrite Hfast_step in Hno_finalized.
              simpl in Hno_finalized.
              exact (Hno_finalized Hin'). }
            { exact Hhandler. }
            exact Hin.
          }
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock me now
               (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          simpl in Hhandler.
          eapply
            (continue_after_chunk_progress_finalized_output_matches_state
               me (vote_message_slot vote) outs_phase st_phase sent_phase
               (outputs := outs) (st' := st') (sent := sent) pv).
          { intros pv' Hin'.
            pose proof
              (slot_phase_step_no_finalized_output
                 me now (vote_message_slot vote)
                 (put_slot_state (vote_message_slot vote) slot_state st)
                 pv') as Hno_finalized.
            rewrite Hphase in Hno_finalized.
            simpl in Hno_finalized.
            exact (Hno_finalized Hin'). }
          { exact Hhandler. }
          exact Hin.
        }
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hhandler.
        eapply
          (continue_after_chunk_progress_finalized_output_matches_state
             me (vote_message_slot vote) outs_phase st_phase sent_phase
             (outputs := outs) (st' := st') (sent := sent) pv).
        { intros pv' Hin'.
          pose proof
            (slot_phase_step_no_finalized_output
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st)
               pv') as Hno_finalized.
          rewrite Hphase in Hno_finalized.
          simpl in Hno_finalized.
          exact (Hno_finalized Hin'). }
        { exact Hhandler. }
        exact Hin.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true)) eqn:Hguard;
        simpl in Hhandler.
      {
        pose proof
          (process_fast_metablock_and_due_mvba_no_finalized_output
             me now s mb (get_slot_state s st) pv)
          as Hno_finalized.
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_mvba_input
             try_fallback_metablock me now s mb (get_slot_state s st))
          as [[slot_state' outs_fast] sent_fast] eqn:Hfast_step.
        simpl in Hno_finalized.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        apply Hno_finalized.
        exact Hin.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        fold slot_state in Hhandler.
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|] eqn:Hcert;
          simpl in Hhandler.
        {
          set (st_before_commit :=
            put_slot_state (commit_vote_slot vote) slot_state st).
          fold st_before_commit in Hhandler.
          destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true)) eqn:Hcert_valid;
            simpl in Hhandler.
          {
            eapply
              (process_retained_finalization_certificate_with_prefix_finalized_output_matches_state
                 (speculative_fast_output_on_new_share_quorum
                    validators decrypt_share recover_proposals
                    valid_fast_metablock valid_commit_vote
                    (commit_vote_slot vote) (commit_vote_entries vote)
                    (get_slot_state (commit_vote_slot vote) st) slot_state)
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote) (commit_vote_entries vote)
                    commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote) (commit_vote_entries vote)
                       commit_cert)
                    st_before_commit)
                 (outputs := outs) (st' := st') (sent := sent) pv).
            { intros pv' Hin'.
              destruct
                (speculative_fast_output_on_new_share_quorum_only_speculative
                   _ _ _ _ _ Hin') as [spec_pv Heq].
              subst; discriminate. }
            { exact Hhandler. }
            exact Hin.
          }
          inversion Hhandler; subst; clear Hhandler.
          destruct
            (speculative_fast_output_on_new_share_quorum_only_speculative
               _ _ _ _ _ Hin) as [spec_pv Heq].
          subst; discriminate.
        }
        inversion Hhandler; subst; clear Hhandler.
        destruct
          (speculative_fast_output_on_new_share_quorum_only_speculative
             _ _ _ _ _ Hin) as [spec_pv Heq].
        subst; discriminate.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
        simpl in Hhandler.
      {
        destruct (active_participating s st) eqn:Hactive;
          simpl in Hhandler.
        { eapply
            process_retained_finalization_certificate_finalized_output_matches_state;
            eauto. }
        inversion Hhandler; subst; simpl in Hin; contradiction.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true))
        eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state :=
          record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st)).
        fold slot_state in Hhandler.
        pose proof
          (slot_phase_step_no_finalized_output
             me now (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st)
             pv) as Hno_finalized.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hno_finalized.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        apply Hno_finalized.
        exact Hin.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    { destruct
        (bool_decide
           (validator_member
              validators (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true)) eqn:Hguard;
        simpl in Hhandler.
      { set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st)).
        fold slot_state in Hhandler.
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state)) as [fallback_cert|];
          simpl in Hhandler.
        { set (st_before_commit :=
            put_slot_state (fallback_commit_vote_slot vote) slot_state st).
          fold st_before_commit in Hhandler.
          destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert);
            simpl in Hhandler.
          { eapply
              process_retained_finalization_certificate_finalized_output_matches_state;
              eauto. }
          inversion Hhandler; subst; simpl in Hin; contradiction. }
        inversion Hhandler; subst; simpl in Hin; contradiction. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
      { destruct
          (bool_decide
           (fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries valid_commit_vote
              s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false));
          simpl in Hhandler.
      { destruct (active_participating s st) eqn:Hactive;
          simpl in Hhandler.
        { eapply
            process_retained_finalization_certificate_finalized_output_matches_state;
            eauto. }
        inversion Hhandler; subst; simpl in Hin; contradiction. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
    { destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate retained chunks = true /\
            slot_finalized (retained_finalization_slot retained) st = false /\
            slot_skipped (retained_finalization_slot retained) st = false));
        simpl in Hhandler.
      { destruct
          (active_participating (retained_finalization_slot retained) st);
          simpl in Hhandler.
        { eapply
            process_retained_finalization_certificate_finalized_output_matches_state;
            eauto. }
        inversion Hhandler; subst; simpl in Hin; contradiction. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
    inversion Hhandler; subst; simpl in Hin; contradiction.
  Qed.

  Lemma finalize_retained_certificate_completed_output_matches_state
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) (slot_no : nat) :
    @finalize_retained_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ validators recover_proposals fast_certificate_shares cert st = (outputs, st', sent) ->
    In (MOutputCompleted slot_no) outputs ->
    slot_number_completed slot_no (mls_completed_slots st') = true.
  Proof.
    expose_finalization_recovery_goal ltac:(
      intros Hhandler Hin; inversion Hhandler; subst; simpl in Hin;
      intuition congruence).
    unfold finalize_retained_certificate, emit_finalization_outputs.
    simpl.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    simpl in Hin.
    destruct Hin as [Hin | [Hin | [Hin | []]]].
    { discriminate. }
    { discriminate. }
    inversion Hin; subst slot_no.
    simpl.
    apply slot_number_completed_cons_true.
  Qed.

  Lemma process_retained_finalization_certificate_completed_output_matches_state
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) (slot_no : nat) :
    @process_retained_finalization_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      cert st = (outputs, st', sent) ->
    In (MOutputCompleted slot_no) outputs ->
    slot_number_completed slot_no (mls_completed_slots st') = true.
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st).
    { eapply finalize_retained_certificate_completed_output_matches_state. }
    simpl; intros Hhandler Hin.
    inversion Hhandler; subst; contradiction.
  Qed.

  Lemma retry_retained_finalization_completed_output_matches_state
      (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) (slot_no : nat) :
    @retry_retained_finalization
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      s st = (outputs, st', sent) ->
    In (MOutputCompleted slot_no) outputs ->
    slot_number_completed slot_no (mls_completed_slots st') = true.
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    { intros Hhandler Hin. inversion Hhandler; subst; contradiction. }
    destruct (slot_skipped s st); simpl.
    { intros Hhandler Hin. inversion Hhandler; subst; contradiction. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|]; simpl.
    { destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate cert st).
      { eapply finalize_retained_certificate_completed_output_matches_state. }
      intros Hhandler Hin; inversion Hhandler; subst; contradiction. }
    intros Hhandler Hin; inversion Hhandler; subst; contradiction.
  Qed.

  Lemma continue_after_chunk_progress_completed_output_matches_state
      (me : Validator) (s : SlotT)
      (base_outputs : list McpOutputT) (base_st : McpLocalStateT)
      (base_sent : list (Validator * McpMessageT))
      (outputs : list McpOutputT) (st' : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) (slot_no : nat) :
    (forall slot_no', ~ In (MOutputCompleted slot_no') base_outputs) ->
    @continue_after_chunk_progress
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      me s (base_outputs, base_st, base_sent) = (outputs, st', sent) ->
    In (MOutputCompleted slot_no) outputs ->
    slot_number_completed slot_no (mls_completed_slots st') = true.
  Proof.
    intros Hbase_no_completed.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s base_st))
      as [slot_state fallback_sent].
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s
         (put_slot_state s slot_state base_st))
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    simpl.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    apply List.in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    { exfalso. eapply Hbase_no_completed. exact Hin. }
    eapply retry_retained_finalization_completed_output_matches_state; eauto.
  Qed.

  Lemma process_retained_finalization_certificate_with_prefix_completed_output_matches_state
      (prefix : list McpOutputT)
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (before : McpLocalStateT)
      (outputs : list McpOutputT) (st' : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) (slot_no : nat) :
    (forall slot_no', ~ In (MOutputCompleted slot_no') prefix) ->
    (let '(recovery_outputs, recovery_st, recovery_sent) :=
       @process_retained_finalization_certificate
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ validators recover_proposals fast_certificate_shares
         sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert before in
     (prefix ++ recovery_outputs, recovery_st, recovery_sent)) =
      (outputs, st', sent) ->
    In (MOutputCompleted slot_no) outputs ->
    slot_number_completed slot_no (mls_completed_slots st') = true.
  Proof.
    intros Hprefix.
    destruct
      (process_retained_finalization_certificate
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate cert before)
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hprocess.
    simpl.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    apply List.in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    { exfalso. eapply Hprefix. exact Hin. }
    eapply process_retained_finalization_certificate_completed_output_matches_state;
      eauto.
  Qed.

  Lemma honest_net_handler_completed_output_matches_state
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (slot_no : nat) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outs, st', sent) ->
    In (MOutputCompleted slot_no) outs ->
    slot_number_completed slot_no (mls_completed_slots st') = true.
  Proof.
    unfold honest_net_handler.
    pose proof (effective_received_message_ordinary src msg)
      as Heffective_ordinary.
    destruct (effective_received_message src msg)
      as [effective_src effective_msg].
    destruct effective_msg as
      [chunk|vote|s mb|vote|s entries cert|vote|vote|s entries cert
      |retained chunks|s mb cert|replay_src replay_msg];
      simpl in Heffective_ordinary; try contradiction;
      simpl; intros Hhandler Hin.
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid; simpl in Hhandler.
      {
        destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl in Hhandler.
        {
          set (s := chunk_header_slot (chunk_message_header chunk)).
          set (st_chunk :=
            put_slot_state s
              (record_chunk (bool_decide (now <= slot_deadline s)) chunk
                 (get_slot_state s st)) st).
          fold s st_chunk in Hhandler.
          destruct (active_participating s st) eqn:Hactive;
            simpl in Hhandler.
          { eapply
              (continue_after_chunk_progress_completed_output_matches_state
                 me s [] st_chunk []
                 (outputs := outs) (st' := st') (sent := sent) slot_no).
            { intros slot_no' Hin'. contradiction. }
            { exact Hhandler. }
            exact Hin. }
          inversion Hhandler; subst; simpl in Hin; contradiction.
        }
        {
          set (s := chunk_header_slot (chunk_message_header chunk)).
          fold s in Hhandler.
          destruct (active_participating s st) eqn:Hactive;
            simpl in Hhandler.
          { eapply
              (continue_after_chunk_progress_completed_output_matches_state
                 me s [] st []
                 (outputs := outs) (st' := st') (sent := sent) slot_no).
            { intros slot_no' Hin'. contradiction. }
            { exact Hhandler. }
            exact Hin. }
          inversion Hhandler; subst; simpl in Hin; contradiction.
        }
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then
            (record_valid_vote_chunks
               valid_chunk_message
               (bool_decide (now <= slot_deadline (vote_message_slot vote)))
               (vote_message_chunks vote) slot_state0)
          else
            record_vote vote
              (record_valid_vote_chunks
                 valid_chunk_message
                 (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                 (vote_message_chunks vote) slot_state0)).
        fold slot_state0 in Hhandler.
        fold slot_state in Hhandler.
        destruct (try_fast_metablock
                    (vote_message_slot vote) (mss_votes slot_state))
          as [mb|] eqn:Hfast;
          simpl in Hhandler.
        {
          destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl in Hhandler.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap decrypt_share recover_proposals sign_commit_entries
                 valid_fast_metablock valid_commit_vote valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs_fast] sent_fast] eqn:Hfast_step.
            simpl in Hhandler.
            eapply
              (continue_after_chunk_progress_completed_output_matches_state
                 me (vote_message_slot vote) outs_fast
                 (put_slot_state
                    (vote_message_slot vote) slot_state' st)
                 sent_fast (outputs := outs) (st' := st') (sent := sent) slot_no).
            { intros slot_no' Hin'.
              pose proof
                (process_fast_metablock_and_due_mvba_no_completed_output
                   me now (vote_message_slot vote) mb slot_state slot_no')
                as Hno_completed.
              rewrite Hfast_step in Hno_completed.
              simpl in Hno_completed.
              exact (Hno_completed Hin'). }
            { exact Hhandler. }
            exact Hin.
          }
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock me now
               (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          simpl in Hhandler.
          eapply
            (continue_after_chunk_progress_completed_output_matches_state
               me (vote_message_slot vote) outs_phase st_phase sent_phase
               (outputs := outs) (st' := st') (sent := sent) slot_no).
          { intros slot_no' Hin'.
            pose proof
              (slot_phase_step_no_completed_output
                 me now (vote_message_slot vote)
                 (put_slot_state (vote_message_slot vote) slot_state st)
                 slot_no') as Hno_completed.
            rewrite Hphase in Hno_completed.
            simpl in Hno_completed.
            exact (Hno_completed Hin'). }
          { exact Hhandler. }
          exact Hin.
        }
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hhandler.
        eapply
          (continue_after_chunk_progress_completed_output_matches_state
             me (vote_message_slot vote) outs_phase st_phase sent_phase
             (outputs := outs) (st' := st') (sent := sent) slot_no).
        { intros slot_no' Hin'.
          pose proof
            (slot_phase_step_no_completed_output
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st)
               slot_no') as Hno_completed.
          rewrite Hphase in Hno_completed.
          simpl in Hno_completed.
          exact (Hno_completed Hin'). }
        { exact Hhandler. }
        exact Hin.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true)) eqn:Hguard;
        simpl in Hhandler.
      {
        pose proof
          (process_fast_metablock_and_due_mvba_no_completed_output
             me now s mb (get_slot_state s st) slot_no)
          as Hno_completed.
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_mvba_input
             try_fallback_metablock me now s mb (get_slot_state s st))
          as [[slot_state' outs_fast] sent_fast] eqn:Hfast_step.
        simpl in Hno_completed.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        apply Hno_completed.
        exact Hin.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        fold slot_state in Hhandler.
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|] eqn:Hcert;
          simpl in Hhandler.
        {
          set (st_before_commit :=
            put_slot_state (commit_vote_slot vote) slot_state st).
          fold st_before_commit in Hhandler.
          destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true)) eqn:Hcert_valid;
            simpl in Hhandler.
          {
            eapply
              (process_retained_finalization_certificate_with_prefix_completed_output_matches_state
                 (speculative_fast_output_on_new_share_quorum
                    validators decrypt_share recover_proposals
                    valid_fast_metablock valid_commit_vote
                    (commit_vote_slot vote) (commit_vote_entries vote)
                    (get_slot_state (commit_vote_slot vote) st) slot_state)
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote) (commit_vote_entries vote)
                    commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote) (commit_vote_entries vote)
                       commit_cert)
                    st_before_commit)
                 (outputs := outs) (st' := st') (sent := sent) slot_no).
            { intros slot_no' Hin'.
              destruct
                (speculative_fast_output_on_new_share_quorum_only_speculative
                   _ _ _ _ _ Hin') as [spec_pv Heq].
              subst; discriminate. }
            { exact Hhandler. }
            exact Hin.
          }
          inversion Hhandler; subst; clear Hhandler.
          destruct
            (speculative_fast_output_on_new_share_quorum_only_speculative
               _ _ _ _ _ Hin) as [spec_pv Heq].
          subst; discriminate.
        }
        inversion Hhandler; subst; clear Hhandler.
        destruct
          (speculative_fast_output_on_new_share_quorum_only_speculative
             _ _ _ _ _ Hin) as [spec_pv Heq].
        subst; discriminate.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
        simpl in Hhandler.
      {
        destruct (active_participating s st) eqn:Hactive;
          simpl in Hhandler.
        { eapply
            process_retained_finalization_certificate_completed_output_matches_state;
            eauto. }
        inversion Hhandler; subst; simpl in Hin; contradiction.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true))
        eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state :=
          record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st)).
        fold slot_state in Hhandler.
        pose proof
          (slot_phase_step_no_completed_output
             me now (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st)
             slot_no) as Hno_completed.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hno_completed.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        apply Hno_completed.
        exact Hin.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
      { destruct
          (bool_decide
           (validator_member
              validators (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true)) eqn:Hguard;
        simpl in Hhandler.
      { set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st)).
        fold slot_state in Hhandler.
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state)) as [fallback_cert|];
          simpl in Hhandler.
        { set (st_before_commit :=
            put_slot_state (fallback_commit_vote_slot vote) slot_state st).
          fold st_before_commit in Hhandler.
          destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert);
            simpl in Hhandler.
          { eapply
              process_retained_finalization_certificate_completed_output_matches_state;
              eauto. }
          inversion Hhandler; subst; simpl in Hin; contradiction. }
        inversion Hhandler; subst; simpl in Hin; contradiction. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
    { destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries valid_commit_vote
              s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false));
          simpl in Hhandler.
      { destruct (active_participating s st) eqn:Hactive;
          simpl in Hhandler.
        { eapply
            process_retained_finalization_certificate_completed_output_matches_state;
            eauto. }
        inversion Hhandler; subst; simpl in Hin; contradiction. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
    { destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate retained chunks = true /\
            slot_finalized (retained_finalization_slot retained) st = false /\
            slot_skipped (retained_finalization_slot retained) st = false));
        simpl in Hhandler.
      { destruct
          (active_participating (retained_finalization_slot retained) st);
          simpl in Hhandler.
        { eapply
            process_retained_finalization_certificate_completed_output_matches_state;
            eauto. }
        inversion Hhandler; subst; simpl in Hin; contradiction. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
    inversion Hhandler; subst; simpl in Hin; contradiction.
  Qed.

  Lemma finalize_retained_certificate_completed_output_slot
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) (slot_no : nat) :
    @finalize_retained_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ validators recover_proposals fast_certificate_shares cert st = (outputs, st', sent) ->
    In (MOutputCompleted slot_no) outputs ->
    slot_no = slot_number (retained_finalization_slot cert).
  Proof.
    expose_finalization_recovery_goal ltac:(
      intros Hhandler Hin; inversion Hhandler; subst; simpl in Hin;
      intuition congruence).
    unfold finalize_retained_certificate, emit_finalization_outputs.
    simpl.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    simpl in Hin.
    destruct Hin as [Hin | [Hin | [Hin | []]]]; try discriminate.
    inversion Hin.
    reflexivity.
  Qed.

  Arguments finalize_retained_certificate_completed_output_slot
    {cert st st' outputs sent} slot_no _ _.

  Lemma process_retained_finalization_certificate_completed_output_slot
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) (slot_no : nat) :
    @process_retained_finalization_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      cert st = (outputs, st', sent) ->
    In (MOutputCompleted slot_no) outputs ->
    slot_no = slot_number (retained_finalization_slot cert).
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st).
    { eapply finalize_retained_certificate_completed_output_slot. }
    simpl; intros Hhandler Hin.
    inversion Hhandler; subst; contradiction.
  Qed.

  Lemma retry_retained_finalization_completed_output_not_skipped_before
      (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) (slot_no : nat) :
    @retry_retained_finalization
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      s st = (outputs, st', sent) ->
    In (MOutputCompleted slot_no) outputs ->
    slot_number_skipped slot_no (mls_skipped_slots st) = false.
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    { intros Hhandler Hin. inversion Hhandler; subst; contradiction. }
    destruct (slot_skipped s st) eqn:Hnot_skipped; simpl.
    { intros Hhandler Hin. inversion Hhandler; subst; contradiction. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|] eqn:Hcert; simpl.
    { destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate cert st).
      { intros Hhandler Hin.
        pose proof
          (finalize_retained_certificate_completed_output_slot
             (cert := cert) (st := st) (st' := st')
             (outputs := outputs) (sent := sent)
             slot_no Hhandler Hin) as Hslot.
        rewrite Hslot.
        destruct
          (ready_finalization_certificate_for_spec
             validators sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate
             s st (mls_finalization_certificates st) Hcert)
          as [Hcert_slot _].
        rewrite Hcert_slot.
        exact Hnot_skipped. }
      intros Hhandler Hin; inversion Hhandler; subst; contradiction. }
    intros Hhandler Hin; inversion Hhandler; subst; contradiction.
  Qed.

  Lemma continue_after_chunk_progress_completed_output_not_skipped_before
      (me : Validator) (s : SlotT)
      (base_outputs : list McpOutputT) (base_st before : McpLocalStateT)
      (base_sent : list (Validator * McpMessageT))
      (outputs : list McpOutputT) (st' : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) (slot_no : nat) :
    (forall slot_no', ~ In (MOutputCompleted slot_no') base_outputs) ->
    skipped_slots_preserved before base_st ->
    @continue_after_chunk_progress
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      me s (base_outputs, base_st, base_sent) = (outputs, st', sent) ->
    In (MOutputCompleted slot_no) outputs ->
    slot_number_skipped slot_no (mls_skipped_slots before) = false.
  Proof.
    intros Hbase_no_completed Hskipped_preserved.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s base_st))
      as [slot_state fallback_sent].
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s
         (put_slot_state s slot_state base_st))
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    simpl.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    apply List.in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    { exfalso. eapply Hbase_no_completed. exact Hin. }
    pose proof
      (retry_retained_finalization_completed_output_not_skipped_before
         s (put_slot_state s slot_state base_st)
         (st' := st') (outputs := recovery_outputs) (sent := recovery_sent)
         slot_no Hretry Hin) as Hnot_skipped.
    simpl in Hnot_skipped.
    destruct
      (slot_number_skipped slot_no (mls_skipped_slots before)) eqn:Hbefore;
      [|reflexivity].
    pose proof (Hskipped_preserved slot_no Hbefore) as Hbase_skipped.
    rewrite Hbase_skipped in Hnot_skipped.
    discriminate.
  Qed.

  Lemma process_retained_finalization_certificate_with_prefix_completed_output_slot
      (prefix : list McpOutputT)
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (before : McpLocalStateT)
      (outputs : list McpOutputT) (st' : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) (slot_no : nat) :
    (forall slot_no', ~ In (MOutputCompleted slot_no') prefix) ->
    (let '(recovery_outputs, recovery_st, recovery_sent) :=
       @process_retained_finalization_certificate
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ validators recover_proposals fast_certificate_shares
         sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert before in
     (prefix ++ recovery_outputs, recovery_st, recovery_sent)) =
      (outputs, st', sent) ->
    In (MOutputCompleted slot_no) outputs ->
    slot_no = slot_number (retained_finalization_slot cert).
  Proof.
    intros Hprefix.
    destruct
      (process_retained_finalization_certificate
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate cert before)
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hprocess.
    simpl.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    apply List.in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    { exfalso. eapply Hprefix. exact Hin. }
    eapply process_retained_finalization_certificate_completed_output_slot;
      eauto.
  Qed.

  Lemma honest_net_handler_completed_output_not_skipped_before
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (slot_no : nat) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outs, st', sent) ->
    In (MOutputCompleted slot_no) outs ->
    slot_number_skipped slot_no (mls_skipped_slots st) = false.
  Proof.
    unfold honest_net_handler.
    pose proof (effective_received_message_ordinary src msg)
      as Heffective_ordinary.
    destruct (effective_received_message src msg)
      as [effective_src effective_msg].
    destruct effective_msg as
      [chunk|vote|s mb|vote|s entries cert|vote|vote|s entries cert
      |retained chunks|s mb cert|replay_src replay_msg];
      simpl in Heffective_ordinary; try contradiction;
      simpl; intros Hhandler Hin.
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid; simpl in Hhandler.
      {
        destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl in Hhandler.
        {
          set (s := chunk_header_slot (chunk_message_header chunk)).
          set (st_chunk :=
            put_slot_state s
              (record_chunk (bool_decide (now <= slot_deadline s)) chunk
                 (get_slot_state s st)) st).
          fold s st_chunk in Hhandler.
          destruct (active_participating s st) eqn:Hactive;
            simpl in Hhandler.
          { eapply
              (continue_after_chunk_progress_completed_output_not_skipped_before
                 me s [] (base_st := st_chunk) (before := st) []
                 (outputs := outs) (st' := st') (sent := sent) slot_no).
            { intros slot_no' Hin'. contradiction. }
            { unfold st_chunk. apply put_slot_state_skipped_slots_preserved. }
            { exact Hhandler. }
            exact Hin. }
          inversion Hhandler; subst; simpl in Hin; contradiction.
        }
        {
          set (s := chunk_header_slot (chunk_message_header chunk)).
          fold s in Hhandler.
          destruct (active_participating s st) eqn:Hactive;
            simpl in Hhandler.
          { eapply
              (continue_after_chunk_progress_completed_output_not_skipped_before
                 me s [] (base_st := st) (before := st) []
                 (outputs := outs) (st' := st') (sent := sent) slot_no).
            { intros slot_no' Hin'. contradiction. }
            { apply skipped_slots_preserved_refl. }
            { exact Hhandler. }
            exact Hin. }
          inversion Hhandler; subst; simpl in Hin; contradiction.
        }
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then
            (record_valid_vote_chunks
               valid_chunk_message
               (bool_decide (now <= slot_deadline (vote_message_slot vote)))
               (vote_message_chunks vote) slot_state0)
          else
            record_vote vote
              (record_valid_vote_chunks
                 valid_chunk_message
                 (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                 (vote_message_chunks vote) slot_state0)).
        fold slot_state0 in Hhandler.
        fold slot_state in Hhandler.
        destruct (try_fast_metablock
                    (vote_message_slot vote) (mss_votes slot_state))
          as [mb|] eqn:Hfast;
          simpl in Hhandler.
        {
          destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl in Hhandler.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap decrypt_share recover_proposals sign_commit_entries
                 valid_fast_metablock valid_commit_vote valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs_fast] sent_fast] eqn:Hfast_step.
            simpl in Hhandler.
            eapply
              (continue_after_chunk_progress_completed_output_not_skipped_before
                 me (vote_message_slot vote) outs_fast
                 (base_st := put_slot_state
                    (vote_message_slot vote) slot_state' st)
                 (before := st) sent_fast
                 (outputs := outs) (st' := st') (sent := sent)
                 slot_no).
            { intros slot_no' Hin'.
              pose proof
                (process_fast_metablock_and_due_mvba_no_completed_output
                   me now (vote_message_slot vote) mb slot_state slot_no')
                as Hno_completed.
              rewrite Hfast_step in Hno_completed.
              simpl in Hno_completed.
              exact (Hno_completed Hin'). }
            { apply put_slot_state_skipped_slots_preserved. }
            { exact Hhandler. }
            exact Hin.
          }
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock me now
               (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          simpl in Hhandler.
          eapply
            (continue_after_chunk_progress_completed_output_not_skipped_before
               me (vote_message_slot vote) outs_phase
               (base_st := st_phase) (before := st) sent_phase
               (outputs := outs) (st' := st') (sent := sent) slot_no).
          { intros slot_no' Hin'.
            pose proof
              (slot_phase_step_no_completed_output
                 me now (vote_message_slot vote)
                 (put_slot_state (vote_message_slot vote) slot_state st)
                 slot_no') as Hno_completed.
            rewrite Hphase in Hno_completed.
            simpl in Hno_completed.
            exact (Hno_completed Hin'). }
          { pose proof
              (@slot_phase_step_skipped_slots_preserved
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _
                 validators phase_gap
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root sign_entry
                 sign_fallback_entry sign_fallback_slot valid_fast_metablock
                 valid_mvba_input try_fallback_metablock
                 me now (vote_message_slot vote)
                 (put_slot_state (vote_message_slot vote) slot_state st))
              as Hpreserved.
            rewrite Hphase in Hpreserved.
            simpl in Hpreserved.
            eapply skipped_slots_preserved_trans.
            { apply put_slot_state_skipped_slots_preserved. }
            exact Hpreserved. }
          { exact Hhandler. }
          exact Hin.
        }
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hhandler.
        eapply
          (continue_after_chunk_progress_completed_output_not_skipped_before
             me (vote_message_slot vote) outs_phase
             (base_st := st_phase) (before := st) sent_phase
             (outputs := outs) (st' := st') (sent := sent) slot_no).
        { intros slot_no' Hin'.
          pose proof
            (slot_phase_step_no_completed_output
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st)
               slot_no') as Hno_completed.
          rewrite Hphase in Hno_completed.
          simpl in Hno_completed.
          exact (Hno_completed Hin'). }
        { pose proof
            (@slot_phase_step_skipped_slots_preserved
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as Hpreserved.
          rewrite Hphase in Hpreserved.
          simpl in Hpreserved.
          eapply skipped_slots_preserved_trans.
          { apply put_slot_state_skipped_slots_preserved. }
          exact Hpreserved. }
        { exact Hhandler. }
        exact Hin.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true)) eqn:Hguard;
        simpl in Hhandler.
      {
        pose proof
          (process_fast_metablock_and_due_mvba_no_completed_output
             me now s mb (get_slot_state s st) slot_no)
          as Hno_completed.
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_mvba_input
             try_fallback_metablock me now s mb (get_slot_state s st))
          as [[slot_state' outs_fast] sent_fast] eqn:Hfast_step.
        simpl in Hno_completed.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        apply Hno_completed.
        exact Hin.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl in Hhandler.
      {
        apply bool_decide_eq_true_1 in Hguard.
        destruct Hguard as [_ [_ [Hactive _]]].
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        fold slot_state in Hhandler.
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|] eqn:Hcert;
          simpl in Hhandler.
        {
          set (st_before_commit :=
            put_slot_state (commit_vote_slot vote) slot_state st).
          fold st_before_commit in Hhandler.
          destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true)) eqn:Hcert_valid;
            simpl in Hhandler.
          {
            pose proof
              (process_retained_finalization_certificate_with_prefix_completed_output_slot
                 (speculative_fast_output_on_new_share_quorum
                    validators decrypt_share recover_proposals
                    valid_fast_metablock valid_commit_vote
                    (commit_vote_slot vote) (commit_vote_entries vote)
                    (get_slot_state (commit_vote_slot vote) st) slot_state)
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote) (commit_vote_entries vote)
                    commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote) (commit_vote_entries vote)
                       commit_cert)
                    st_before_commit)
                 (outputs := outs) (st' := st') (sent := sent) slot_no)
              as Hslot.
            assert (Hno_completed :
              forall slot_no',
                ~ In (MOutputCompleted slot_no')
                    (speculative_fast_output_on_new_share_quorum
                       validators decrypt_share recover_proposals
                       valid_fast_metablock valid_commit_vote
                       (commit_vote_slot vote) (commit_vote_entries vote)
                       (get_slot_state (commit_vote_slot vote) st) slot_state)).
            { intros slot_no' Hin'.
              destruct
                (speculative_fast_output_on_new_share_quorum_only_speculative
                   _ _ _ _ _ Hin') as [spec_pv Heq].
              subst; discriminate. }
            specialize (Hslot Hno_completed Hhandler Hin).
            simpl in Hslot.
            subst slot_no.
            exact
              (active_participating_not_skipped
                 (commit_vote_slot vote) st Hactive).
          }
          inversion Hhandler; subst; clear Hhandler.
          destruct
            (speculative_fast_output_on_new_share_quorum_only_speculative
               _ _ _ _ _ Hin) as [spec_pv Heq].
          subst; discriminate.
        }
        inversion Hhandler; subst; clear Hhandler.
        destruct
          (speculative_fast_output_on_new_share_quorum_only_speculative
             _ _ _ _ _ Hin) as [spec_pv Heq].
        subst; discriminate.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
        simpl in Hhandler.
      {
        apply bool_decide_eq_true_1 in Hguard.
        destruct Hguard as [_ [_ Hnot_skipped]].
        destruct (active_participating s st) eqn:Hactive;
          simpl in Hhandler.
        { pose proof
            (process_retained_finalization_certificate_completed_output_slot
               (RetainedFastCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFastCommitCertificate s entries cert) st)
               slot_no Hhandler Hin) as Hslot.
          simpl in Hslot.
          subst slot_no.
          exact Hnot_skipped. }
        inversion Hhandler; subst; simpl in Hin; contradiction.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true))
        eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state :=
          record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st)).
        fold slot_state in Hhandler.
        pose proof
          (slot_phase_step_no_completed_output
             me now (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st)
             slot_no) as Hno_completed.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hno_completed.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exfalso.
        apply Hno_completed.
        exact Hin.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    { destruct
        (bool_decide
           (validator_member
              validators (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true)) eqn:Hguard;
        simpl in Hhandler.
      { apply bool_decide_eq_true_1 in Hguard.
        destruct Hguard as [_ [_ Hactive]].
        set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st)).
        fold slot_state in Hhandler.
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state)) as [fallback_cert|];
          simpl in Hhandler.
        { set (st_before_commit :=
            put_slot_state (fallback_commit_vote_slot vote) slot_state st).
          fold st_before_commit in Hhandler.
          destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert);
            simpl in Hhandler.
          { pose proof
              (process_retained_finalization_certificate_completed_output_slot
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    st_before_commit)
                 slot_no Hhandler Hin) as Hslot.
            simpl in Hslot.
            subst slot_no.
            exact
              (active_participating_not_skipped
                 (fallback_commit_vote_slot vote) st Hactive). }
          inversion Hhandler; subst; simpl in Hin; contradiction. }
        inversion Hhandler; subst; simpl in Hin; contradiction. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
    { destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries valid_commit_vote
              s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
        simpl in Hhandler.
      { apply bool_decide_eq_true_1 in Hguard.
        destruct Hguard as [_ [_ Hnot_skipped]].
        destruct (active_participating s st) eqn:Hactive;
          simpl in Hhandler.
        { pose proof
            (process_retained_finalization_certificate_completed_output_slot
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st)
               slot_no Hhandler Hin) as Hslot.
          simpl in Hslot.
          subst slot_no.
          exact Hnot_skipped. }
        inversion Hhandler; subst; simpl in Hin; contradiction. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
    { destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate retained chunks = true /\
            slot_finalized (retained_finalization_slot retained) st = false /\
            slot_skipped (retained_finalization_slot retained) st = false))
        eqn:Hguard;
        simpl in Hhandler.
      { apply bool_decide_eq_true_1 in Hguard.
        destruct Hguard as [_ [_ Hnot_skipped]].
        destruct
          (active_participating (retained_finalization_slot retained) st);
          simpl in Hhandler.
        { pose proof
            (process_retained_finalization_certificate_completed_output_slot
               retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st))
               slot_no Hhandler Hin) as Hslot.
          subst slot_no.
          exact Hnot_skipped. }
        inversion Hhandler; subst; simpl in Hin; contradiction. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
    inversion Hhandler; subst; simpl in Hin; contradiction.
  Qed.

  Lemma finalize_retained_certificate_no_opened_output
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) (opened : SlotT) :
    @finalize_retained_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ validators recover_proposals fast_certificate_shares cert st = (outputs, st', sent) ->
    ~ In (MOutputOpened opened) outputs.
  Proof.
    expose_finalization_recovery_goal ltac:(
      intros Hhandler Hin; inversion Hhandler; subst; simpl in Hin;
      intuition congruence).
    unfold finalize_retained_certificate, emit_finalization_outputs.
    simpl.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    simpl in Hin.
    destruct Hin as [Hin | [Hin | [Hin | []]]]; discriminate.
  Qed.

  Lemma process_retained_finalization_certificate_no_opened_output
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) (opened : SlotT) :
    @process_retained_finalization_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      cert st = (outputs, st', sent) ->
    ~ In (MOutputOpened opened) outputs.
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st).
    { eapply finalize_retained_certificate_no_opened_output. }
    simpl; intros Hhandler Hin.
    inversion Hhandler; subst; contradiction.
  Qed.

  Lemma retry_retained_finalization_no_opened_output
      (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) (opened : SlotT) :
    @retry_retained_finalization
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      s st = (outputs, st', sent) ->
    ~ In (MOutputOpened opened) outputs.
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    { intros Hhandler Hin. inversion Hhandler; subst; contradiction. }
    destruct (slot_skipped s st); simpl.
    { intros Hhandler Hin. inversion Hhandler; subst; contradiction. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|]; simpl.
    { destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate cert st).
      { eapply finalize_retained_certificate_no_opened_output. }
      intros Hhandler Hin; inversion Hhandler; subst; contradiction. }
    intros Hhandler Hin; inversion Hhandler; subst; contradiction.
  Qed.

  Lemma continue_after_chunk_progress_no_opened_output
      (me : Validator) (s : SlotT)
      (base_outputs : list McpOutputT) (base_st : McpLocalStateT)
      (base_sent : list (Validator * McpMessageT))
      (outputs : list McpOutputT) (st' : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) (opened : SlotT) :
    (forall opened', ~ In (MOutputOpened opened') base_outputs) ->
    @continue_after_chunk_progress
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      me s (base_outputs, base_st, base_sent) = (outputs, st', sent) ->
    ~ In (MOutputOpened opened) outputs.
  Proof.
    intros Hbase_no_opened.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s base_st))
      as [slot_state fallback_sent].
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s
         (put_slot_state s slot_state base_st))
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    simpl.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    apply List.in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    { eapply Hbase_no_opened. exact Hin. }
    eapply retry_retained_finalization_no_opened_output; eauto.
  Qed.

  Lemma process_retained_finalization_certificate_with_prefix_no_opened_output
      (prefix : list McpOutputT)
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (before : McpLocalStateT)
      (outputs : list McpOutputT) (st' : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) (opened : SlotT) :
    (forall opened', ~ In (MOutputOpened opened') prefix) ->
    (let '(recovery_outputs, recovery_st, recovery_sent) :=
       @process_retained_finalization_certificate
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ validators recover_proposals fast_certificate_shares
         sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert before in
     (prefix ++ recovery_outputs, recovery_st, recovery_sent)) =
      (outputs, st', sent) ->
    ~ In (MOutputOpened opened) outputs.
  Proof.
    intros Hprefix.
    destruct
      (process_retained_finalization_certificate
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate cert before)
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hprocess.
    simpl.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    apply List.in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    { eapply Hprefix. exact Hin. }
    eapply process_retained_finalization_certificate_no_opened_output; eauto.
  Qed.

  Lemma honest_net_handler_no_opened_output
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (opened : SlotT) :
    @honest_net_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_chunk_message valid_vote_message
      valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      now me src msg st = (outs, st', sent) ->
    ~ In (MOutputOpened opened) outs.
  Proof.
    unfold honest_net_handler.
    pose proof (effective_received_message_ordinary src msg)
      as Heffective_ordinary.
    destruct (effective_received_message src msg)
      as [effective_src effective_msg].
    destruct effective_msg as
      [chunk|vote|s mb|vote|s entries cert|vote|vote|s entries cert
      |retained chunks|s mb cert|replay_src replay_msg];
      simpl in Heffective_ordinary; try contradiction;
      simpl; intros Hhandler Hin.
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid; simpl in Hhandler.
      {
        destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl in Hhandler.
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st)
            eqn:Hactive;
            simpl in Hhandler.
          { eapply
              (continue_after_chunk_progress_no_opened_output
                 me
                 (chunk_header_slot (chunk_message_header chunk))
                 []
                 (
                    put_slot_state
                      (chunk_header_slot (chunk_message_header chunk))
                      (record_chunk
                         (bool_decide
                            (now <=
                             slot_deadline
                               (chunk_header_slot
                                  (chunk_message_header chunk))))
                         chunk
                         (get_slot_state
                            (chunk_header_slot (chunk_message_header chunk)) st))
                      st)
                 []
                 (outputs := outs) (st' := st') (sent := sent)
                 opened).
            { intros opened' Hin'. contradiction. }
            { exact Hhandler. }
            exact Hin. }
          inversion Hhandler; subst; simpl in Hin; contradiction.
        }
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st)
            eqn:Hactive;
            simpl in Hhandler.
          { eapply
              (continue_after_chunk_progress_no_opened_output
                 me (chunk_header_slot (chunk_message_header chunk)) [] st []
                 (outputs := outs) (st' := st') (sent := sent) opened).
            { intros opened' Hin'. contradiction. }
            { exact Hhandler. }
            exact Hin. }
          inversion Hhandler; subst; simpl in Hin; contradiction.
        }
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then
            (record_valid_vote_chunks valid_chunk_message
               (bool_decide
                  (now <= slot_deadline (vote_message_slot vote)))
               (vote_message_chunks vote) slot_state0)
          else
            record_vote vote
              (record_valid_vote_chunks valid_chunk_message
                 (bool_decide
                    (now <= slot_deadline (vote_message_slot vote)))
                 (vote_message_chunks vote) slot_state0)).
        fold slot_state0 in Hhandler.
        fold slot_state in Hhandler.
        destruct (try_fast_metablock
                    (vote_message_slot vote) (mss_votes slot_state))
          as [mb|] eqn:Hfast;
          simpl in Hhandler.
        {
          destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl in Hhandler.
          {
            pose proof
              (process_fast_metablock_and_due_mvba_no_opened_output
                 me now (vote_message_slot vote) mb slot_state opened)
              as Hno_opened.
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap decrypt_share recover_proposals sign_commit_entries
                 valid_fast_metablock valid_commit_vote valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs_fast] sent_fast] eqn:Hfast_step.
            simpl in Hno_opened.
            simpl in Hhandler.
            eapply
              (continue_after_chunk_progress_no_opened_output
                 me (vote_message_slot vote) outs_fast
                 (put_slot_state (vote_message_slot vote) slot_state' st)
                 sent_fast (outputs := outs) (st' := st') (sent := sent)
                 opened).
            { intros opened' Hin'.
              pose proof
                (process_fast_metablock_and_due_mvba_no_opened_output
                   me now (vote_message_slot vote) mb slot_state opened')
                as Hno_opened'.
              rewrite Hfast_step in Hno_opened'.
              simpl in Hno_opened'.
              exact (Hno_opened' Hin'). }
            { exact Hhandler. }
            exact Hin.
          }
          pose proof
            (slot_phase_step_no_opened_output
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st)
               opened) as Hno_opened.
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock me now
               (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          simpl in Hno_opened.
          simpl in Hhandler.
          eapply
            (continue_after_chunk_progress_no_opened_output
               me (vote_message_slot vote) outs_phase st_phase sent_phase
               (outputs := outs) (st' := st') (sent := sent) opened).
          { intros opened' Hin'.
            pose proof
              (slot_phase_step_no_opened_output
                 me now (vote_message_slot vote)
                 (put_slot_state (vote_message_slot vote) slot_state st)
                 opened') as Hno_opened'.
            rewrite Hphase in Hno_opened'.
            simpl in Hno_opened'.
            exact (Hno_opened' Hin'). }
          { exact Hhandler. }
          exact Hin.
        }
        pose proof
          (slot_phase_step_no_opened_output
             me now (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st)
             opened) as Hno_opened.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hno_opened.
        simpl in Hhandler.
        eapply
          (continue_after_chunk_progress_no_opened_output
             me (vote_message_slot vote) outs_phase st_phase sent_phase
             (outputs := outs) (st' := st') (sent := sent) opened).
        { intros opened' Hin'.
          pose proof
            (slot_phase_step_no_opened_output
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st)
               opened') as Hno_opened'.
          rewrite Hphase in Hno_opened'.
          simpl in Hno_opened'.
          exact (Hno_opened' Hin'). }
        { exact Hhandler. }
        exact Hin.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true)) eqn:Hguard;
        simpl in Hhandler.
      {
        pose proof
          (process_fast_metablock_and_due_mvba_no_opened_output
             me now s mb (get_slot_state s st) opened)
          as Hno_opened.
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_mvba_input
             try_fallback_metablock me now s mb (get_slot_state s st))
          as [[slot_state' outs_fast] sent_fast] eqn:Hfast_step.
        simpl in Hno_opened.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exact (Hno_opened Hin).
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        fold slot_state in Hhandler.
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|] eqn:Hcert;
          simpl in Hhandler.
        {
          set (st_before_commit :=
            put_slot_state (commit_vote_slot vote) slot_state st).
          fold st_before_commit in Hhandler.
          destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true)) eqn:Hcert_valid;
            simpl in Hhandler.
          {
            eapply
              (process_retained_finalization_certificate_with_prefix_no_opened_output
                 (speculative_fast_output_on_new_share_quorum
                    validators decrypt_share recover_proposals
                    valid_fast_metablock valid_commit_vote
                    (commit_vote_slot vote) (commit_vote_entries vote)
                    (get_slot_state (commit_vote_slot vote) st) slot_state)
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote) (commit_vote_entries vote)
                    commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote) (commit_vote_entries vote)
                       commit_cert)
                    st_before_commit)
                 (outputs := outs) (st' := st') (sent := sent) opened).
            { intros opened' Hin'.
              destruct
                (speculative_fast_output_on_new_share_quorum_only_speculative
                   _ _ _ _ _ Hin') as [spec_pv Heq].
              subst; discriminate. }
            { exact Hhandler. }
            exact Hin.
          }
          inversion Hhandler; subst; clear Hhandler.
          destruct
            (speculative_fast_output_on_new_share_quorum_only_speculative
               _ _ _ _ _ Hin) as [spec_pv Heq].
          subst; discriminate.
        }
        inversion Hhandler; subst; clear Hhandler.
        destruct
          (speculative_fast_output_on_new_share_quorum_only_speculative
             _ _ _ _ _ Hin) as [spec_pv Heq].
        subst; discriminate.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
        simpl in Hhandler.
      {
        destruct (active_participating s st) eqn:Hactive;
          simpl in Hhandler.
        { eapply process_retained_finalization_certificate_no_opened_output;
            eauto. }
        inversion Hhandler; subst; simpl in Hin; contradiction.
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true))
        eqn:Hguard;
        simpl in Hhandler.
      {
        set (slot_state :=
          record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st)).
        fold slot_state in Hhandler.
        pose proof
          (slot_phase_step_no_opened_output
             me now (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st)
             opened) as Hno_opened.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (fallback_vote_slot vote)
             (put_slot_state (fallback_vote_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hno_opened.
        simpl in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exact (Hno_opened Hin).
      }
      inversion Hhandler; subst; simpl in Hin; contradiction.
    }
      { destruct
          (bool_decide
           (validator_member
              validators (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true));
        simpl in Hhandler.
      { set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st)).
        fold slot_state in Hhandler.
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state)) as [fallback_cert|];
          simpl in Hhandler.
        { destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert);
            simpl in Hhandler.
          { eapply process_retained_finalization_certificate_no_opened_output;
              eauto. }
          inversion Hhandler; subst; simpl in Hin; contradiction. }
        inversion Hhandler; subst; simpl in Hin; contradiction. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
    { destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries valid_commit_vote
              s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false));
          simpl in Hhandler.
      { destruct (active_participating s st) eqn:Hactive;
          simpl in Hhandler.
        { eapply process_retained_finalization_certificate_no_opened_output;
            eauto. }
        inversion Hhandler; subst; simpl in Hin; contradiction. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
    { destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate retained chunks = true /\
            slot_finalized (retained_finalization_slot retained) st = false /\
            slot_skipped (retained_finalization_slot retained) st = false));
        simpl in Hhandler.
      { destruct
          (active_participating (retained_finalization_slot retained) st);
          simpl in Hhandler.
        { eapply process_retained_finalization_certificate_no_opened_output;
            eauto. }
        inversion Hhandler; subst; simpl in Hin; contradiction. }
      inversion Hhandler; subst; simpl in Hin; contradiction. }
    inversion Hhandler; subst; simpl in Hin; contradiction.
  Qed.

  Lemma emit_finalization_outputs_local_state_wf
      (s : SlotT) (pv : ProposalVectorT)
      (st st' : McpLocalStateT) (outputs : list McpOutputT) :
    @emit_finalization_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      s pv st = (outputs, st') ->
    mcp_local_state_wf st ->
    proposal_vector_wf pv ->
    mcp_local_state_wf st'.
  Proof.
    unfold emit_finalization_outputs.
    intros Hhandler [Hlog Hfinalized] Hpv.
    inversion Hhandler; subst; clear Hhandler.
    split; simpl.
    { apply flush_completed_log_wf.
      { exact Hlog. }
      intros pv' Hin.
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      { subst pv'. exact Hpv. }
      exact (Hfinalized pv' Hin). }
    intros pv' Hin.
    simpl in Hin.
    destruct Hin as [Hin | Hin].
    { subst pv'. exact Hpv. }
    exact (Hfinalized pv' Hin).
  Qed.

  Lemma finalize_retained_certificate_local_state_wf
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @finalize_retained_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ validators recover_proposals fast_certificate_shares cert st = (outputs, st', sent) ->
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      proposal_vector_wf vector) ->
    mcp_local_state_wf st ->
    mcp_local_state_wf st'.
  Proof.
    unfold finalize_retained_certificate.
    lazymatch goal with
    | |- context [recover_proposals ?s ?entries ?chunks ?shares] =>
        destruct (recover_proposals s entries chunks shares) as [vector|] eqn:Hrecovery
    end.
    2: { intros Hhandler; inversion Hhandler; subst; tauto. }
    destruct
      (emit_finalization_outputs
         (retained_finalization_slot cert)
         vector st)
      as [outputs0 st0] eqn:Hemit.
    simpl.
    intros Hhandler Hrecover Hwf.
    inversion Hhandler; subst; clear Hhandler.
    apply update_slot_state_local_state_wf.
    eapply emit_finalization_outputs_local_state_wf; eauto.
  Qed.

  Lemma process_retained_finalization_certificate_local_state_wf
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @process_retained_finalization_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      cert st = (outputs, st', sent) ->
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      proposal_vector_wf vector) ->
    mcp_local_state_wf st ->
    mcp_local_state_wf st'.
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st).
    { eapply finalize_retained_certificate_local_state_wf. }
    intros Hhandler _ Hwf.
    inversion Hhandler; subst; exact Hwf.
  Qed.

  Lemma retry_retained_finalization_local_state_wf
      (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @retry_retained_finalization
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      s st = (outputs, st', sent) ->
    (forall s' entries chunks shares vector,
      recover_proposals s' entries chunks shares = Some vector ->
      proposal_vector_wf vector) ->
    mcp_local_state_wf st ->
    mcp_local_state_wf st'.
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    { intros Hhandler _ Hwf. inversion Hhandler; subst; exact Hwf. }
    destruct (slot_skipped s st); simpl.
    { intros Hhandler _ Hwf. inversion Hhandler; subst; exact Hwf. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|]; simpl.
    { destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate cert st).
      { eapply finalize_retained_certificate_local_state_wf. }
      intros Hhandler _ Hwf. inversion Hhandler; subst; exact Hwf. }
    intros Hhandler _ Hwf. inversion Hhandler; subst; exact Hwf.
  Qed.

  Lemma continue_after_chunk_progress_local_state_wf
      (me : Validator) (s : SlotT)
      (outputs : list McpOutputT) (st : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) :
    (forall s' entries chunks shares vector,
      recover_proposals s' entries chunks shares = Some vector ->
      proposal_vector_wf vector) ->
    mcp_local_state_wf st ->
    let '(_, st', _) :=
      @continue_after_chunk_progress
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate
        me s (outputs, st, sent) in
    mcp_local_state_wf st'.
  Proof.
    intros Hrecover Hwf.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state fallback_sent].
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s
         (put_slot_state s slot_state st))
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    simpl.
    eapply retry_retained_finalization_local_state_wf.
    { exact Hretry. }
    { exact Hrecover. }
    apply put_slot_state_local_state_wf.
    exact Hwf.
  Qed.

  Lemma honest_net_handler_local_state_wf
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st : McpLocalStateT) :
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      proposal_vector_wf vector) ->
    mcp_local_state_wf st ->
    let '(_, st', _) :=
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote
        valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input try_fast_metablock
        try_fast_commit_certificate try_fallback_metablock
        now me src msg st in
    mcp_local_state_wf st'.
  Proof.
    intros Hrecover Hwf.
    unfold honest_net_handler.
    pose proof (effective_received_message_ordinary src msg)
      as Heffective_ordinary.
    destruct (effective_received_message src msg)
      as [effective_src effective_msg].
    destruct effective_msg as
      [chunk|vote|s mb|vote|s entries cert|vote|vote|s entries cert
      |retained chunks|s mb cert|replay_src replay_msg];
      simpl in Heffective_ordinary; try contradiction;
      simpl.
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid; simpl.
      {
        destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl.
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_local_state_wf
                 me (chunk_header_slot (chunk_message_header chunk)) []
                 (st := put_slot_state
                    (chunk_header_slot (chunk_message_header chunk))
                    (record_chunk
                       (bool_decide
                          (now <=
                           slot_deadline
                             (chunk_header_slot (chunk_message_header chunk))))
                       chunk
                       (get_slot_state
                          (chunk_header_slot (chunk_message_header chunk)) st))
                    st)
                 []).
            { exact Hrecover. }
            apply put_slot_state_local_state_wf.
            exact Hwf. }
          apply put_slot_state_local_state_wf.
          exact Hwf.
        }
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_local_state_wf
                 me (chunk_header_slot (chunk_message_header chunk)) []
                 (st := st) []).
            { exact Hrecover. }
            exact Hwf. }
          exact Hwf.
        }
      }
      exact Hwf.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then
            (record_valid_vote_chunks valid_chunk_message
               (bool_decide
                  (now <= slot_deadline (vote_message_slot vote)))
               (vote_message_chunks vote) slot_state0)
          else
            record_vote vote
              (record_valid_vote_chunks valid_chunk_message
                 (bool_decide
                    (now <= slot_deadline (vote_message_slot vote)))
                 (vote_message_chunks vote) slot_state0)).
        destruct (try_fast_metablock
                    (vote_message_slot vote) (mss_votes slot_state))
          as [mb|] eqn:Hfast;
          simpl.
        {
          destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap decrypt_share recover_proposals sign_commit_entries
                 valid_fast_metablock valid_commit_vote valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs] sent].
            simpl.
            apply
              (continue_after_chunk_progress_local_state_wf
                 me (vote_message_slot vote) outs
                 (st := put_slot_state
                    (vote_message_slot vote) slot_state' st)
                 sent).
            { exact Hrecover. }
            apply put_slot_state_local_state_wf.
            exact Hwf.
          }
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock me now
               (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          simpl.
          apply
            (continue_after_chunk_progress_local_state_wf
               me (vote_message_slot vote) outs_phase
               (st := st_phase) sent_phase).
          { exact Hrecover. }
          pose proof
            (@slot_phase_step_local_state_wf
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st)
               (put_slot_state_local_state_wf
                  (vote_message_slot vote) slot_state (st := st) Hwf))
            as Hphase_wf.
          rewrite Hphase in Hphase_wf.
          simpl in Hphase_wf.
          exact Hphase_wf.
        }
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl.
        apply
          (continue_after_chunk_progress_local_state_wf
             me (vote_message_slot vote) outs_phase
             (st := st_phase) sent_phase).
        { exact Hrecover. }
        pose proof
          (@slot_phase_step_local_state_wf
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st)
             (put_slot_state_local_state_wf
                (vote_message_slot vote) slot_state (st := st) Hwf))
          as Hphase_wf.
        rewrite Hphase in Hphase_wf.
        simpl in Hphase_wf.
        exact Hphase_wf.
      }
      exact Hwf.
    }
    {
      destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true)) eqn:Hguard;
        simpl.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_mvba_input
             try_fallback_metablock me now s mb (get_slot_state s st))
          as [[slot_state' outs] sent].
        simpl.
        apply put_slot_state_local_state_wf.
        exact Hwf.
      }
      exact Hwf.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl.
      {
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|] eqn:Hcert;
          simpl.
        {
          destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true)) eqn:Hcert_valid;
            simpl.
          {
            destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote) (commit_vote_entries vote)
                    commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote) (commit_vote_entries vote)
                       commit_cert)
                    (put_slot_state (commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            eapply process_retained_finalization_certificate_local_state_wf.
            { exact Hprocess. }
            { exact Hrecover. }
            change
              (mcp_local_state_wf
                 (put_slot_state (commit_vote_slot vote) slot_state st)).
            apply put_slot_state_local_state_wf.
            exact Hwf.
          }
          apply put_slot_state_local_state_wf.
          exact Hwf.
        }
        apply put_slot_state_local_state_wf.
        exact Hwf.
      }
      exact Hwf.
    }
    {
      destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
        simpl.
      {
        destruct (active_participating s st) eqn:Hactive;
          simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate
               (RetainedFastCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFastCommitCertificate s entries cert) st))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          eapply process_retained_finalization_certificate_local_state_wf.
          { exact Hprocess. }
          { exact Hrecover. }
          change (mcp_local_state_wf st).
          exact Hwf. }
        exact Hwf.
      }
      exact Hwf.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        apply slot_phase_step_local_state_wf.
        apply put_slot_state_local_state_wf.
        exact Hwf.
      }
      exact Hwf.
    }
    { destruct
        (bool_decide
           (validator_member
              validators (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true));
        simpl.
      { set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st)).
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state)) as [fallback_cert|];
          simpl.
        { destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert);
            simpl.
          { destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            eapply process_retained_finalization_certificate_local_state_wf.
            { exact Hprocess. }
            { exact Hrecover. }
            change
              (mcp_local_state_wf
                 (put_slot_state
                    (fallback_commit_vote_slot vote) slot_state st)).
            apply put_slot_state_local_state_wf.
            exact Hwf. }
          apply put_slot_state_local_state_wf. exact Hwf. }
        apply put_slot_state_local_state_wf. exact Hwf. }
      exact Hwf. }
    { destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries valid_commit_vote
              s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false));
        simpl.
      { destruct (active_participating s st) eqn:Hactive;
          simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          eapply process_retained_finalization_certificate_local_state_wf.
          { exact Hprocess. }
          { exact Hrecover. }
          change (mcp_local_state_wf st).
          exact Hwf. }
        exact Hwf. }
      exact Hwf. }
    { destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate retained chunks = true /\
            slot_finalized (retained_finalization_slot retained) st = false /\
            slot_skipped (retained_finalization_slot retained) st = false));
        simpl.
      { destruct
          (active_participating (retained_finalization_slot retained) st);
          simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st)))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          eapply process_retained_finalization_certificate_local_state_wf.
          { exact Hprocess. }
          { exact Hrecover. }
          change (mcp_local_state_wf st).
          exact Hwf. }
        exact Hwf. }
      exact Hwf. }
    exact Hwf.
  Qed.

  Lemma emit_finalization_outputs_local_state_uses_slots
      (slot_ok : SlotT -> Prop) (s : SlotT) (pv : ProposalVectorT)
      (st st' : McpLocalStateT) (outputs : list McpOutputT) :
    @emit_finalization_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      s pv st = (outputs, st') ->
    mcp_local_state_uses_slots slot_ok st ->
    pv_slot pv = s ->
    slot_ok s ->
    mcp_local_state_uses_slots slot_ok st'.
  Proof.
    unfold emit_finalization_outputs.
    intros Hhandler [Hlog Hfinalized] Hpv_slot Hslot.
    inversion Hhandler; subst; clear Hhandler.
    split; simpl.
    { apply flush_completed_log_uses_slots.
      { exact Hlog. }
      unfold finalized_vectors_use_slots, vectors_use_slots in *.
      intros pv' Hin.
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      { subst pv'. exact Hslot. }
      exact (Hfinalized pv' Hin). }
    unfold finalized_vectors_use_slots, vectors_use_slots in *.
    intros pv' Hin.
    simpl in Hin.
    destruct Hin as [Hin | Hin].
    { subst pv'. exact Hslot. }
    exact (Hfinalized pv' Hin).
  Qed.

  Lemma finalize_retained_certificate_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @finalize_retained_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ validators recover_proposals fast_certificate_shares cert st = (outputs, st', sent) ->
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      pv_slot vector = s) ->
    slot_ok (retained_finalization_slot cert) ->
    mcp_local_state_uses_slots slot_ok st ->
    mcp_local_state_uses_slots slot_ok st'.
  Proof.
    unfold finalize_retained_certificate.
    lazymatch goal with
    | |- context [recover_proposals ?s ?entries ?chunks ?shares] =>
        destruct (recover_proposals s entries chunks shares) as [vector|] eqn:Hrecovery
    end.
    2: { intros Hhandler; inversion Hhandler; subst; tauto. }
    destruct
      (emit_finalization_outputs
         (retained_finalization_slot cert)
         vector st)
      as [outputs0 st0] eqn:Hemit.
    simpl.
    intros Hhandler Hrecover Hslot Huses.
    inversion Hhandler; subst; clear Hhandler.
    apply update_slot_state_uses_slots.
    eapply emit_finalization_outputs_local_state_uses_slots; eauto.
  Qed.

  Lemma process_retained_finalization_certificate_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @process_retained_finalization_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      cert st = (outputs, st', sent) ->
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      pv_slot vector = s) ->
    (forall s entries fast_cert,
      valid_fast_commit_certificate s entries fast_cert = true -> slot_ok s) ->
    (forall s entries
      (fallback_cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)),
      fallback_commit_certificate_valid
        validators sign_fallback_entry sign_commit_entries valid_commit_vote
        s entries fallback_cert = true -> slot_ok s) ->
    mcp_local_state_uses_slots slot_ok st ->
    mcp_local_state_uses_slots slot_ok st'.
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st) eqn:Hready.
    { intros Hhandler Hrecover Hfast Hfallback Huses.
      apply andb_true_iff in Hready as [Hvalid _].
      eapply finalize_retained_certificate_local_state_uses_slots; eauto.
      destruct cert; simpl in Hvalid; eauto. }
    intros Hhandler _ _ _ Huses.
    inversion Hhandler; subst; exact Huses.
  Qed.

  Lemma retry_retained_finalization_local_state_uses_slots
      (slot_ok : SlotT -> Prop) (s : SlotT)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @retry_retained_finalization
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      s st = (outputs, st', sent) ->
    (forall s' entries chunks shares vector,
      recover_proposals s' entries chunks shares = Some vector ->
      pv_slot vector = s') ->
    (forall s' entries fast_cert,
      valid_fast_commit_certificate s' entries fast_cert = true -> slot_ok s') ->
    (forall s' entries
      (fallback_cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)),
      fallback_commit_certificate_valid
        validators sign_fallback_entry sign_commit_entries valid_commit_vote
        s' entries fallback_cert = true -> slot_ok s') ->
    mcp_local_state_uses_slots slot_ok st ->
    mcp_local_state_uses_slots slot_ok st'.
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    { intros Hhandler _ _ _ Huses. inversion Hhandler; subst; exact Huses. }
    destruct (slot_skipped s st); simpl.
    { intros Hhandler _ _ _ Huses. inversion Hhandler; subst; exact Huses. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|]; simpl.
    { destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate cert st) eqn:Hready.
      { intros Hhandler Hrecover Hfast Hfallback Huses.
        apply andb_true_iff in Hready as [Hvalid _].
        eapply finalize_retained_certificate_local_state_uses_slots; eauto.
        destruct cert; simpl in Hvalid; eauto. }
      intros Hhandler _ _ _ Huses. inversion Hhandler; subst; exact Huses. }
    intros Hhandler _ _ _ Huses. inversion Hhandler; subst; exact Huses.
  Qed.

  Lemma continue_after_chunk_progress_local_state_uses_slots
      (slot_ok : SlotT -> Prop) (me : Validator) (s : SlotT)
      (outputs : list McpOutputT) (st : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) :
    (forall s' entries chunks shares vector,
      recover_proposals s' entries chunks shares = Some vector ->
      pv_slot vector = s') ->
    (forall s' entries fast_cert,
      valid_fast_commit_certificate s' entries fast_cert = true -> slot_ok s') ->
    (forall s' entries
      (fallback_cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)),
      fallback_commit_certificate_valid
        validators sign_fallback_entry sign_commit_entries valid_commit_vote
        s' entries fallback_cert = true -> slot_ok s') ->
    mcp_local_state_uses_slots slot_ok st ->
    let '(_, st', _) :=
      @continue_after_chunk_progress
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate
        me s (outputs, st, sent) in
    mcp_local_state_uses_slots slot_ok st'.
  Proof.
    intros Hrecover Hfast Hfallback Huses.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state fallback_sent].
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s
         (put_slot_state s slot_state st))
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    simpl.
    eapply retry_retained_finalization_local_state_uses_slots.
    { exact Hretry. }
    { exact Hrecover. }
    { exact Hfast. }
    { exact Hfallback. }
    apply put_slot_state_uses_slots.
    exact Huses.
  Qed.

  Lemma honest_net_handler_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st : McpLocalStateT) :
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      pv_slot vector = s) ->
    (forall s entries cert,
      valid_fast_commit_certificate s entries cert = true ->
      slot_ok s) ->
    (forall s entries
      (cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)),
      fallback_commit_certificate_valid
        validators sign_fallback_entry sign_commit_entries valid_commit_vote
        s entries cert = true ->
      slot_ok s) ->
    mcp_local_state_uses_slots slot_ok st ->
    let '(_, st', _) :=
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote
        valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input try_fast_metablock
        try_fast_commit_certificate try_fallback_metablock
        now me src msg st in
    mcp_local_state_uses_slots slot_ok st'.
  Proof.
    intros Hrecover_slot Hfast_slot Hfallback_slot Huses.
    unfold honest_net_handler.
    pose proof (effective_received_message_ordinary src msg)
      as Heffective_ordinary.
    destruct (effective_received_message src msg)
      as [effective_src effective_msg].
    destruct effective_msg as
      [chunk|vote|s mb|vote|s entries cert|vote|vote|s entries cert
      |retained chunks|s mb cert|replay_src replay_msg];
      simpl in Heffective_ordinary; try contradiction;
      simpl.
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid; simpl.
      {
        destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl.
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_local_state_uses_slots
                 (slot_ok := slot_ok)
                 me (chunk_header_slot (chunk_message_header chunk)) []
                 (st := put_slot_state
                    (chunk_header_slot (chunk_message_header chunk))
                    (record_chunk
                       (bool_decide
                          (now <=
                           slot_deadline
                             (chunk_header_slot (chunk_message_header chunk))))
                       chunk
                       (get_slot_state
                          (chunk_header_slot (chunk_message_header chunk)) st))
                    st)
                 []).
            { exact Hrecover_slot. }
            { exact Hfast_slot. }
            { exact Hfallback_slot. }
            apply put_slot_state_uses_slots.
            exact Huses. }
          apply put_slot_state_uses_slots.
          exact Huses.
        }
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_local_state_uses_slots
                 (slot_ok := slot_ok)
                 me (chunk_header_slot (chunk_message_header chunk)) []
                 (st := st) []).
            { exact Hrecover_slot. }
            { exact Hfast_slot. }
            { exact Hfallback_slot. }
            exact Huses. }
          exact Huses.
        }
      }
      exact Huses.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then
            (record_valid_vote_chunks valid_chunk_message
               (bool_decide
                  (now <= slot_deadline (vote_message_slot vote)))
               (vote_message_chunks vote) slot_state0)
          else
            record_vote vote
              (record_valid_vote_chunks valid_chunk_message
                 (bool_decide
                    (now <= slot_deadline (vote_message_slot vote)))
                 (vote_message_chunks vote) slot_state0)).
        destruct (try_fast_metablock
                    (vote_message_slot vote) (mss_votes slot_state))
          as [mb|] eqn:Hfast;
          simpl.
        {
          destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap decrypt_share recover_proposals sign_commit_entries
                 valid_fast_metablock valid_commit_vote valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs] sent].
            simpl.
            apply
              (continue_after_chunk_progress_local_state_uses_slots
                 (slot_ok := slot_ok) me (vote_message_slot vote) outs
                 (st := put_slot_state
                    (vote_message_slot vote) slot_state' st)
                 sent).
            { exact Hrecover_slot. }
            { exact Hfast_slot. }
            { exact Hfallback_slot. }
            apply put_slot_state_uses_slots.
            exact Huses.
          }
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock me now
               (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          simpl.
          apply
            (continue_after_chunk_progress_local_state_uses_slots
               (slot_ok := slot_ok) me (vote_message_slot vote) outs_phase
               (st := st_phase) sent_phase).
          { exact Hrecover_slot. }
          { exact Hfast_slot. }
          { exact Hfallback_slot. }
          pose proof
            (@slot_phase_step_local_state_uses_slots
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock slot_ok
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st)
               (put_slot_state_uses_slots
                  (slot_ok := slot_ok) (vote_message_slot vote) slot_state
                  (st := st) Huses)) as Hphase_uses.
          rewrite Hphase in Hphase_uses.
          simpl in Hphase_uses.
          exact Hphase_uses.
        }
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl.
        apply
          (continue_after_chunk_progress_local_state_uses_slots
             (slot_ok := slot_ok) me (vote_message_slot vote) outs_phase
             (st := st_phase) sent_phase).
        { exact Hrecover_slot. }
        { exact Hfast_slot. }
        { exact Hfallback_slot. }
        pose proof
          (@slot_phase_step_local_state_uses_slots
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock slot_ok
             me now (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st)
             (put_slot_state_uses_slots
                (slot_ok := slot_ok) (vote_message_slot vote) slot_state
                (st := st) Huses)) as Hphase_uses.
        rewrite Hphase in Hphase_uses.
        simpl in Hphase_uses.
        exact Hphase_uses.
      }
      exact Huses.
    }
    {
      destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true)) eqn:Hguard;
        simpl.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_mvba_input
             try_fallback_metablock me now s mb (get_slot_state s st))
          as [[slot_state' outs] sent].
        simpl.
        apply put_slot_state_uses_slots.
        exact Huses.
      }
      exact Huses.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl.
      {
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|] eqn:Hcert;
          simpl.
        {
          destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true)) eqn:Hcert_valid;
            simpl.
          {
            destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote) (commit_vote_entries vote)
                    commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote) (commit_vote_entries vote)
                       commit_cert)
                    (put_slot_state (commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            eapply process_retained_finalization_certificate_local_state_uses_slots.
            { exact Hprocess. }
            { exact Hrecover_slot. }
            { exact Hfast_slot. }
            { exact Hfallback_slot. }
            change
              (mcp_local_state_uses_slots slot_ok
                 (put_slot_state (commit_vote_slot vote) slot_state st)).
            apply put_slot_state_uses_slots.
            exact Huses.
          }
          apply put_slot_state_uses_slots.
          exact Huses.
        }
        apply put_slot_state_uses_slots.
        exact Huses.
      }
      exact Huses.
    }
    {
      destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
        simpl.
      {
        destruct (active_participating s st) eqn:Hactive;
          simpl.
        {
        destruct
          (process_retained_finalization_certificate
             validators recover_proposals fast_certificate_shares sign_fallback_entry
             sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate
             (RetainedFastCommitCertificate s entries cert)
             (remember_finalization_certificate
                (RetainedFastCommitCertificate s entries cert) st))
          as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
        simpl.
        eapply process_retained_finalization_certificate_local_state_uses_slots.
        { exact Hprocess. }
        { exact Hrecover_slot. }
        { exact Hfast_slot. }
        { exact Hfallback_slot. }
        change (mcp_local_state_uses_slots slot_ok st).
        exact Huses.
        }
        exact Huses.
      }
      exact Huses.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        apply slot_phase_step_local_state_uses_slots.
        apply put_slot_state_uses_slots.
        exact Huses.
      }
      exact Huses.
    }
    { destruct
        (bool_decide
           (validator_member
              validators (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true));
        simpl.
      { set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st)).
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state)) as [fallback_cert|];
          simpl.
        { destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert)
            eqn:Hcert_valid;
            simpl.
          { destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            eapply process_retained_finalization_certificate_local_state_uses_slots.
            { exact Hprocess. }
            { exact Hrecover_slot. }
            { exact Hfast_slot. }
            { exact Hfallback_slot. }
            change
              (mcp_local_state_uses_slots slot_ok
                 (put_slot_state
                    (fallback_commit_vote_slot vote) slot_state st)).
            apply put_slot_state_uses_slots.
            exact Huses. }
          apply put_slot_state_uses_slots. exact Huses. }
        apply put_slot_state_uses_slots. exact Huses. }
      exact Huses. }
    { destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries valid_commit_vote
              s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
        simpl.
      { pose proof (bool_decide_eq_true_1 _ Hguard) as [Hcert [_ _]].
        destruct (active_participating s st) eqn:Hactive;
          simpl.
        {
        destruct
          (process_retained_finalization_certificate
             validators recover_proposals fast_certificate_shares sign_fallback_entry
             sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate
             (RetainedFallbackCommitCertificate s entries cert)
             (remember_finalization_certificate
                (RetainedFallbackCommitCertificate s entries cert) st))
          as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
        simpl.
        eapply process_retained_finalization_certificate_local_state_uses_slots.
        { exact Hprocess. }
        { exact Hrecover_slot. }
        { exact Hfast_slot. }
        { exact Hfallback_slot. }
        change (mcp_local_state_uses_slots slot_ok st).
        exact Huses. }
        exact Huses. }
      exact Huses. }
    { destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate retained chunks = true /\
            slot_finalized (retained_finalization_slot retained) st = false /\
            slot_skipped (retained_finalization_slot retained) st = false));
        simpl.
      { destruct
          (active_participating (retained_finalization_slot retained) st);
          simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st)))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          eapply process_retained_finalization_certificate_local_state_uses_slots.
          { exact Hprocess. }
          { exact Hrecover_slot. }
          { exact Hfast_slot. }
          { exact Hfallback_slot. }
          change (mcp_local_state_uses_slots slot_ok st).
          exact Huses. }
        exact Huses. }
      exact Huses. }
    exact Huses.
  Qed.

  Lemma emit_finalization_outputs_local_state_vectors_satisfy
      (P : ProposalVectorT -> Prop) (s : SlotT) (pv : ProposalVectorT)
      (st st' : McpLocalStateT) (outputs : list McpOutputT) :
    @emit_finalization_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      s pv st = (outputs, st') ->
    mcp_local_state_vectors_satisfy P st ->
    P pv ->
    mcp_local_state_vectors_satisfy P st'.
  Proof.
    unfold emit_finalization_outputs.
    intros Hhandler [Hlog Hfinalized] Hpv.
    inversion Hhandler; subst; clear Hhandler.
    split; simpl.
    { apply flush_completed_log_vectors_satisfy.
      { exact Hlog. }
      intros pv' Hin.
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      { subst pv'. exact Hpv. }
      exact (Hfinalized pv' Hin). }
    intros pv' Hin.
    simpl in Hin.
    destruct Hin as [Hin | Hin].
    { subst pv'. exact Hpv. }
    exact (Hfinalized pv' Hin).
  Qed.

  Lemma finalize_retained_certificate_local_state_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @finalize_retained_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ validators recover_proposals fast_certificate_shares cert st = (outputs, st', sent) ->
    (forall chunks shares vector,
      recover_proposals
        (retained_finalization_slot cert)
        (retained_finalization_entries cert) chunks shares = Some vector ->
      P vector) ->
    mcp_local_state_vectors_satisfy P st ->
    mcp_local_state_vectors_satisfy P st'.
  Proof.
    unfold finalize_retained_certificate.
    lazymatch goal with
    | |- context [recover_proposals ?s ?entries ?chunks ?shares] =>
        destruct (recover_proposals s entries chunks shares) as [vector|] eqn:Hrecovery
    end.
    2: { intros Hhandler; inversion Hhandler; subst; tauto. }
    destruct
      (emit_finalization_outputs
         (retained_finalization_slot cert)
         vector st)
      as [outputs0 st0] eqn:Hemit.
    simpl.
    intros Hhandler Hpv Hsatisfy.
    inversion Hhandler; subst; clear Hhandler.
    apply update_slot_state_vectors_satisfy.
    eapply emit_finalization_outputs_local_state_vectors_satisfy; eauto.
  Qed.

  Lemma process_retained_finalization_certificate_local_state_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @process_retained_finalization_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      cert st = (outputs, st', sent) ->
    (forall s entries fast_cert chunks shares vector,
      valid_fast_commit_certificate s entries fast_cert = true ->
      recover_proposals s entries chunks shares = Some vector ->
      P vector) ->
    (forall s entries
      (fallback_cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)) chunks shares vector,
      fallback_commit_certificate_valid
        validators sign_fallback_entry sign_commit_entries valid_commit_vote
        s entries fallback_cert = true ->
      recover_proposals s entries chunks shares = Some vector ->
      P vector) ->
    mcp_local_state_vectors_satisfy P st ->
    mcp_local_state_vectors_satisfy P st'.
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st) eqn:Hready.
    { intros Hhandler Hfast Hfallback Hsatisfy.
      apply andb_true_iff in Hready as [Hvalid _].
      eapply finalize_retained_certificate_local_state_vectors_satisfy; eauto.
      destruct cert; simpl in Hvalid; eauto. }
    intros Hhandler _ _ Hsatisfy.
    inversion Hhandler; subst; exact Hsatisfy.
  Qed.

  Lemma retry_retained_finalization_local_state_vectors_satisfy
      (P : ProposalVectorT -> Prop) (s : SlotT)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @retry_retained_finalization
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      s st = (outputs, st', sent) ->
    (forall s' entries fast_cert chunks shares vector,
      valid_fast_commit_certificate s' entries fast_cert = true ->
      recover_proposals s' entries chunks shares = Some vector ->
      P vector) ->
    (forall s' entries
      (fallback_cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)) chunks shares vector,
      fallback_commit_certificate_valid
        validators sign_fallback_entry sign_commit_entries valid_commit_vote
        s' entries fallback_cert = true ->
      recover_proposals s' entries chunks shares = Some vector ->
      P vector) ->
    mcp_local_state_vectors_satisfy P st ->
    mcp_local_state_vectors_satisfy P st'.
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    { intros Hhandler _ _ Hsatisfy. inversion Hhandler; subst; exact Hsatisfy. }
    destruct (slot_skipped s st); simpl.
    { intros Hhandler _ _ Hsatisfy. inversion Hhandler; subst; exact Hsatisfy. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|]; simpl.
    { destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate cert st) eqn:Hready.
      { intros Hhandler Hfast Hfallback Hsatisfy.
        apply andb_true_iff in Hready as [Hvalid _].
        eapply finalize_retained_certificate_local_state_vectors_satisfy; eauto.
        destruct cert; simpl in Hvalid; eauto. }
      intros Hhandler _ _ Hsatisfy. inversion Hhandler; subst; exact Hsatisfy. }
    intros Hhandler _ _ Hsatisfy. inversion Hhandler; subst; exact Hsatisfy.
  Qed.

  Lemma continue_after_chunk_progress_local_state_vectors_satisfy
      (P : ProposalVectorT -> Prop) (me : Validator) (s : SlotT)
      (outputs : list McpOutputT) (st : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) :
    (forall s' entries fast_cert chunks shares vector,
      valid_fast_commit_certificate s' entries fast_cert = true ->
      recover_proposals s' entries chunks shares = Some vector ->
      P vector) ->
    (forall s' entries
      (fallback_cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)) chunks shares vector,
      fallback_commit_certificate_valid
        validators sign_fallback_entry sign_commit_entries valid_commit_vote
        s' entries fallback_cert = true ->
      recover_proposals s' entries chunks shares = Some vector ->
      P vector) ->
    mcp_local_state_vectors_satisfy P st ->
    let '(_, st', _) :=
      @continue_after_chunk_progress
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate
        me s (outputs, st, sent) in
    mcp_local_state_vectors_satisfy P st'.
  Proof.
    intros Hfast Hfallback Hsatisfy.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state fallback_sent].
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s
         (put_slot_state s slot_state st))
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    simpl.
    eapply retry_retained_finalization_local_state_vectors_satisfy.
    { exact Hretry. }
    { exact Hfast. }
    { exact Hfallback. }
    apply put_slot_state_vectors_satisfy.
    exact Hsatisfy.
  Qed.

  Lemma honest_net_handler_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st : McpLocalStateT) :
    (forall s entries cert chunks shares vector,
      valid_fast_commit_certificate s entries cert = true ->
      recover_proposals s entries chunks shares = Some vector ->
      P vector) ->
    (forall s entries
      (cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)) chunks shares vector,
      fallback_commit_certificate_valid
        validators sign_fallback_entry sign_commit_entries valid_commit_vote
        s entries cert = true ->
      recover_proposals s entries chunks shares = Some vector ->
      P vector) ->
    mcp_local_state_vectors_satisfy P st ->
    let '(_, st', _) :=
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote
        valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input try_fast_metablock
        try_fast_commit_certificate try_fallback_metablock
        now me src msg st in
    mcp_local_state_vectors_satisfy P st'.
  Proof.
    intros Hfast_vector Hfallback_vector Hsatisfy.
    unfold honest_net_handler.
    pose proof (effective_received_message_ordinary src msg)
      as Heffective_ordinary.
    destruct (effective_received_message src msg)
      as [effective_src effective_msg].
    destruct effective_msg as
      [chunk|vote|s mb|vote|s entries cert|vote|vote|s entries cert
      |retained chunks|s mb cert|replay_src replay_msg];
      simpl in Heffective_ordinary; try contradiction;
      simpl.
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid; simpl.
      {
        destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl.
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_local_state_vectors_satisfy
                 (P := P) me (chunk_header_slot (chunk_message_header chunk)) []
                 (st := put_slot_state
                    (chunk_header_slot (chunk_message_header chunk))
                    (record_chunk
                       (bool_decide
                          (now <=
                           slot_deadline
                             (chunk_header_slot (chunk_message_header chunk))))
                       chunk
                       (get_slot_state
                          (chunk_header_slot (chunk_message_header chunk)) st))
                    st)
                 []).
            { exact Hfast_vector. }
            { exact Hfallback_vector. }
            apply put_slot_state_vectors_satisfy.
            exact Hsatisfy. }
          apply put_slot_state_vectors_satisfy.
          exact Hsatisfy.
        }
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_local_state_vectors_satisfy
                 (P := P) me
                 (chunk_header_slot (chunk_message_header chunk)) []
                 (st := st) []).
            { exact Hfast_vector. }
            { exact Hfallback_vector. }
            exact Hsatisfy. }
          exact Hsatisfy.
        }
      }
      exact Hsatisfy.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then
            (record_valid_vote_chunks valid_chunk_message
               (bool_decide (now <= slot_deadline (vote_message_slot vote)))
               (vote_message_chunks vote) slot_state0)
          else
            record_vote vote
              (record_valid_vote_chunks valid_chunk_message
                 (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                 (vote_message_chunks vote) slot_state0)).
        destruct (try_fast_metablock
                    (vote_message_slot vote) (mss_votes slot_state))
          as [mb|] eqn:Hfast;
          simpl.
        {
          destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap decrypt_share recover_proposals sign_commit_entries
                 valid_fast_metablock valid_commit_vote valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs] sent].
            simpl.
            apply
              (continue_after_chunk_progress_local_state_vectors_satisfy
                 (P := P) me (vote_message_slot vote) outs
                 (st := put_slot_state
                    (vote_message_slot vote) slot_state' st)
                 sent).
            { exact Hfast_vector. }
            { exact Hfallback_vector. }
            apply put_slot_state_vectors_satisfy.
            exact Hsatisfy.
          }
          destruct
            (slot_phase_step
               validators phase_gap fallback_reencoded_chunk
               fallback_reencoded_merkle_proof decrypt_share
               fallback_decoded_root sign_entry sign_fallback_entry
               sign_fallback_slot valid_fast_metablock valid_mvba_input
               try_fallback_metablock me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outputs_phase st_phase] sent_phase] eqn:Hphase.
          simpl.
          apply
            (continue_after_chunk_progress_local_state_vectors_satisfy
               (P := P) me (vote_message_slot vote) outputs_phase
               (st := st_phase) sent_phase).
          { exact Hfast_vector. }
          { exact Hfallback_vector. }
          pose proof
            (@slot_phase_step_vectors_satisfy
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap fallback_reencoded_chunk
               fallback_reencoded_merkle_proof decrypt_share
               fallback_decoded_root sign_entry sign_fallback_entry
               sign_fallback_slot valid_fast_metablock valid_mvba_input
               try_fallback_metablock P me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st)
               (put_slot_state_vectors_satisfy
                  (P := P) (vote_message_slot vote) slot_state
                  (st := st) Hsatisfy))
            as Hphase_satisfy.
          rewrite Hphase in Hphase_satisfy.
          exact Hphase_satisfy.
        }
        destruct
          (slot_phase_step
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot valid_fast_metablock valid_mvba_input
             try_fallback_metablock me now (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[outputs_phase st_phase] sent_phase] eqn:Hphase.
        simpl.
        apply
          (continue_after_chunk_progress_local_state_vectors_satisfy
             (P := P) me (vote_message_slot vote) outputs_phase
             (st := st_phase) sent_phase).
        { exact Hfast_vector. }
        { exact Hfallback_vector. }
        pose proof
          (@slot_phase_step_vectors_satisfy
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot valid_fast_metablock valid_mvba_input
             try_fallback_metablock P me now (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st)
             (put_slot_state_vectors_satisfy
                (P := P) (vote_message_slot vote) slot_state
                (st := st) Hsatisfy))
          as Hphase_satisfy.
        rewrite Hphase in Hphase_satisfy.
        exact Hphase_satisfy.
      }
      exact Hsatisfy.
    }
    {
      destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true)) eqn:Hguard;
        simpl.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_mvba_input
             try_fallback_metablock me now s mb (get_slot_state s st))
          as [[slot_state' outs] sent].
        simpl.
        apply put_slot_state_vectors_satisfy.
        exact Hsatisfy.
      }
      exact Hsatisfy.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl.
      {
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|] eqn:Hcert;
          simpl.
        {
          destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true)) eqn:Hcert_valid;
            simpl.
          {
            destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote)
                    (commit_vote_entries vote) commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote)
                       (commit_vote_entries vote) commit_cert)
                    (put_slot_state
                       (commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            eapply process_retained_finalization_certificate_local_state_vectors_satisfy.
            { exact Hprocess. }
            { exact Hfast_vector. }
            { exact Hfallback_vector. }
            change
              (mcp_local_state_vectors_satisfy P
                 (put_slot_state (commit_vote_slot vote) slot_state st)).
            apply put_slot_state_vectors_satisfy.
            exact Hsatisfy.
          }
          apply put_slot_state_vectors_satisfy.
          exact Hsatisfy.
        }
        apply put_slot_state_vectors_satisfy.
        exact Hsatisfy.
      }
      exact Hsatisfy.
    }
    {
      destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
        simpl.
      {
        destruct (active_participating s st) eqn:Hactive;
          simpl.
        {
        destruct
          (process_retained_finalization_certificate
             validators recover_proposals fast_certificate_shares sign_fallback_entry
             sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate
             (RetainedFastCommitCertificate s entries cert)
             (remember_finalization_certificate
                (RetainedFastCommitCertificate s entries cert) st))
          as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
        simpl.
        eapply process_retained_finalization_certificate_local_state_vectors_satisfy.
        { exact Hprocess. }
        { exact Hfast_vector. }
        { exact Hfallback_vector. }
        change (mcp_local_state_vectors_satisfy P st).
        exact Hsatisfy.
        }
        exact Hsatisfy.
      }
      exact Hsatisfy.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        apply slot_phase_step_vectors_satisfy.
        apply put_slot_state_vectors_satisfy.
        exact Hsatisfy.
      }
      exact Hsatisfy.
    }
    { destruct
        (bool_decide
           (validator_member
              validators (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true));
        simpl.
      { set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st)).
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state)) as [fallback_cert|];
          simpl.
        { destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert)
            eqn:Hcert_valid;
            simpl.
          { destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            eapply process_retained_finalization_certificate_local_state_vectors_satisfy.
            { exact Hprocess. }
            { exact Hfast_vector. }
            { exact Hfallback_vector. }
            change
              (mcp_local_state_vectors_satisfy P
                 (put_slot_state
                    (fallback_commit_vote_slot vote) slot_state st)).
            apply put_slot_state_vectors_satisfy.
            exact Hsatisfy. }
          apply put_slot_state_vectors_satisfy. exact Hsatisfy. }
        apply put_slot_state_vectors_satisfy. exact Hsatisfy. }
      exact Hsatisfy. }
    { destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries valid_commit_vote
              s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
        simpl.
      { pose proof (bool_decide_eq_true_1 _ Hguard) as [Hcert [_ _]].
        destruct (active_participating s st) eqn:Hactive;
          simpl.
        {
        destruct
          (process_retained_finalization_certificate
             validators recover_proposals fast_certificate_shares sign_fallback_entry
             sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate
             (RetainedFallbackCommitCertificate s entries cert)
             (remember_finalization_certificate
                (RetainedFallbackCommitCertificate s entries cert) st))
          as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
        simpl.
        eapply process_retained_finalization_certificate_local_state_vectors_satisfy.
        { exact Hprocess. }
        { exact Hfast_vector. }
        { exact Hfallback_vector. }
        change (mcp_local_state_vectors_satisfy P st).
        exact Hsatisfy. }
        exact Hsatisfy. }
      exact Hsatisfy. }
    { destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate retained chunks = true /\
            slot_finalized (retained_finalization_slot retained) st = false /\
            slot_skipped (retained_finalization_slot retained) st = false));
        simpl.
      { destruct
          (active_participating (retained_finalization_slot retained) st);
          simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st)))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          eapply
            process_retained_finalization_certificate_local_state_vectors_satisfy.
          { exact Hprocess. }
          { exact Hfast_vector. }
          { exact Hfallback_vector. }
          change (mcp_local_state_vectors_satisfy P st).
          exact Hsatisfy. }
        exact Hsatisfy. }
      exact Hsatisfy. }
    exact Hsatisfy.
  Qed.

  Lemma emit_finalization_outputs_log_resolution_wf
      (s : SlotT) (pv : ProposalVectorT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT) :
    @emit_finalization_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      s pv st = (outputs, st') ->
    mcp_local_state_log_resolution_wf st ->
    pv_slot pv = s ->
    mcp_local_state_log_resolution_wf st'.
  Proof.
    unfold emit_finalization_outputs.
    intros Hhandler [Hlog_resolved Hcompleted_finalized] Hpv_slot.
    inversion Hhandler; subst; clear Hhandler.
    split; simpl.
    { apply flush_completed_log_slots_resolved.
      { apply log_slots_resolved_completed_cons. exact Hlog_resolved. }
      apply completed_slots_have_finalized_vectors_cons.
      { reflexivity. }
      exact Hcompleted_finalized. }
    apply completed_slots_have_finalized_vectors_cons.
    { reflexivity. }
    exact Hcompleted_finalized.
  Qed.

  Lemma finalize_retained_certificate_log_resolution_wf
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @finalize_retained_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ validators recover_proposals fast_certificate_shares cert st = (outputs, st', sent) ->
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      pv_slot vector = s) ->
    mcp_local_state_log_resolution_wf st ->
    mcp_local_state_log_resolution_wf st'.
  Proof.
    unfold finalize_retained_certificate.
    lazymatch goal with
    | |- context [recover_proposals ?s ?entries ?chunks ?shares] =>
        destruct (recover_proposals s entries chunks shares) as [vector|] eqn:Hrecovery
    end.
    2: { intros Hhandler; inversion Hhandler; subst; tauto. }
    destruct
      (emit_finalization_outputs
         (retained_finalization_slot cert)
         vector st)
      as [outputs0 st0] eqn:Hemit.
    simpl.
    intros Hhandler Hrecover Hresolution.
    inversion Hhandler; subst; clear Hhandler.
    apply update_slot_state_log_resolution_wf.
    eapply emit_finalization_outputs_log_resolution_wf; eauto.
  Qed.

  Lemma process_retained_finalization_certificate_log_resolution_wf
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @process_retained_finalization_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      cert st = (outputs, st', sent) ->
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      pv_slot vector = s) ->
    mcp_local_state_log_resolution_wf st ->
    mcp_local_state_log_resolution_wf st'.
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st).
    { eapply finalize_retained_certificate_log_resolution_wf. }
    intros Hhandler _ Hresolution.
    inversion Hhandler; subst; exact Hresolution.
  Qed.

  Lemma retry_retained_finalization_log_resolution_wf
      (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @retry_retained_finalization
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      s st = (outputs, st', sent) ->
    (forall s' entries chunks shares vector,
      recover_proposals s' entries chunks shares = Some vector ->
      pv_slot vector = s') ->
    mcp_local_state_log_resolution_wf st ->
    mcp_local_state_log_resolution_wf st'.
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    { intros Hhandler _ Hresolution. inversion Hhandler; subst; exact Hresolution. }
    destruct (slot_skipped s st); simpl.
    { intros Hhandler _ Hresolution. inversion Hhandler; subst; exact Hresolution. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|]; simpl.
    { destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate cert st).
      { eapply finalize_retained_certificate_log_resolution_wf. }
      intros Hhandler _ Hresolution.
      inversion Hhandler; subst; exact Hresolution. }
    intros Hhandler _ Hresolution.
    inversion Hhandler; subst; exact Hresolution.
  Qed.

  Lemma continue_after_chunk_progress_log_resolution_wf
      (me : Validator) (s : SlotT)
      (outputs : list McpOutputT) (st : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) :
    (forall s' entries chunks shares vector,
      recover_proposals s' entries chunks shares = Some vector ->
      pv_slot vector = s') ->
    mcp_local_state_log_resolution_wf st ->
    let '(_, st', _) :=
      @continue_after_chunk_progress
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate
        me s (outputs, st, sent) in
    mcp_local_state_log_resolution_wf st'.
  Proof.
    intros Hrecover Hresolution.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state fallback_sent].
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s
         (put_slot_state s slot_state st))
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    simpl.
    eapply retry_retained_finalization_log_resolution_wf.
    { exact Hretry. }
    { exact Hrecover. }
    apply put_slot_state_log_resolution_wf.
    exact Hresolution.
  Qed.

  Lemma honest_net_handler_log_resolution_wf
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st : McpLocalStateT) :
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      pv_slot vector = s) ->
    mcp_local_state_log_resolution_wf st ->
    let '(_, st', _) :=
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote
        valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input try_fast_metablock
        try_fast_commit_certificate try_fallback_metablock
        now me src msg st in
    mcp_local_state_log_resolution_wf st'.
  Proof.
    intros Hrecover_slot Hresolution.
    unfold honest_net_handler.
    pose proof (effective_received_message_ordinary src msg)
      as Heffective_ordinary.
    destruct (effective_received_message src msg)
      as [effective_src effective_msg].
    destruct effective_msg as
      [chunk|vote|s mb|vote|s entries cert|vote|vote|s entries cert
      |retained chunks|s mb cert|replay_src replay_msg];
      simpl in Heffective_ordinary; try contradiction;
      simpl.
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid; simpl.
      {
        destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl.
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_log_resolution_wf
                 me (chunk_header_slot (chunk_message_header chunk)) []
                 (st := put_slot_state
                    (chunk_header_slot (chunk_message_header chunk))
                    (record_chunk
                       (bool_decide
                          (now <=
                           slot_deadline
                             (chunk_header_slot (chunk_message_header chunk))))
                       chunk
                       (get_slot_state
                          (chunk_header_slot (chunk_message_header chunk)) st))
                    st)
                 []).
            { exact Hrecover_slot. }
            apply put_slot_state_log_resolution_wf.
            exact Hresolution. }
          apply put_slot_state_log_resolution_wf.
          exact Hresolution.
        }
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_log_resolution_wf
                 me (chunk_header_slot (chunk_message_header chunk)) []
                 (st := st) []).
            { exact Hrecover_slot. }
            exact Hresolution. }
          exact Hresolution.
        }
      }
      exact Hresolution.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then
            (record_valid_vote_chunks valid_chunk_message
               (bool_decide (now <= slot_deadline (vote_message_slot vote)))
               (vote_message_chunks vote) slot_state0)
          else
            record_vote vote
              (record_valid_vote_chunks valid_chunk_message
                 (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                 (vote_message_chunks vote) slot_state0)).
        destruct (try_fast_metablock
                    (vote_message_slot vote) (mss_votes slot_state))
          as [mb|] eqn:Hfast;
          simpl.
        {
          destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap decrypt_share recover_proposals sign_commit_entries
                 valid_fast_metablock valid_commit_vote valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs] sent].
            simpl.
            apply
              (continue_after_chunk_progress_log_resolution_wf
                 me (vote_message_slot vote) outs
                 (st := put_slot_state
                    (vote_message_slot vote) slot_state' st)
                 sent).
            { exact Hrecover_slot. }
            apply put_slot_state_log_resolution_wf.
            exact Hresolution.
          }
          destruct
            (slot_phase_step
               validators phase_gap fallback_reencoded_chunk
               fallback_reencoded_merkle_proof decrypt_share
               fallback_decoded_root sign_entry sign_fallback_entry
               sign_fallback_slot valid_fast_metablock valid_mvba_input
               try_fallback_metablock me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outputs_phase st_phase] sent_phase] eqn:Hphase.
          simpl.
          apply
            (continue_after_chunk_progress_log_resolution_wf
               me (vote_message_slot vote) outputs_phase
               (st := st_phase) sent_phase).
          { exact Hrecover_slot. }
          pose proof
            (@slot_phase_step_log_resolution_wf
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap fallback_reencoded_chunk
               fallback_reencoded_merkle_proof decrypt_share
               fallback_decoded_root sign_entry sign_fallback_entry
               sign_fallback_slot valid_fast_metablock valid_mvba_input
               try_fallback_metablock me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st)
               (put_slot_state_log_resolution_wf
                  (vote_message_slot vote) slot_state
                  (st := st) Hresolution))
            as Hphase_resolution.
          rewrite Hphase in Hphase_resolution.
          simpl in Hphase_resolution.
          exact Hphase_resolution.
        }
        destruct
          (slot_phase_step
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot valid_fast_metablock valid_mvba_input
             try_fallback_metablock me now (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[outputs_phase st_phase] sent_phase] eqn:Hphase.
        simpl.
        apply
          (continue_after_chunk_progress_log_resolution_wf
             me (vote_message_slot vote) outputs_phase
             (st := st_phase) sent_phase).
        { exact Hrecover_slot. }
        pose proof
          (@slot_phase_step_log_resolution_wf
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot valid_fast_metablock valid_mvba_input
             try_fallback_metablock me now (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st)
             (put_slot_state_log_resolution_wf
                (vote_message_slot vote) slot_state
                (st := st) Hresolution))
          as Hphase_resolution.
        rewrite Hphase in Hphase_resolution.
        simpl in Hphase_resolution.
        exact Hphase_resolution.
      }
      exact Hresolution.
    }
    {
      destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true)) eqn:Hguard;
        simpl.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_mvba_input
             try_fallback_metablock me now s mb (get_slot_state s st))
          as [[slot_state' outs] sent].
        simpl.
        apply put_slot_state_log_resolution_wf.
        exact Hresolution.
      }
      exact Hresolution.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl.
      {
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|] eqn:Hcert;
          simpl.
        {
          destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true)) eqn:Hcert_valid;
            simpl.
          {
            destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote)
                    (commit_vote_entries vote) commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote)
                       (commit_vote_entries vote) commit_cert)
                    (put_slot_state
                       (commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            eapply process_retained_finalization_certificate_log_resolution_wf.
            { exact Hprocess. }
            { exact Hrecover_slot. }
            change
              (mcp_local_state_log_resolution_wf
                 (put_slot_state (commit_vote_slot vote) slot_state st)).
            apply put_slot_state_log_resolution_wf.
            exact Hresolution.
          }
          apply put_slot_state_log_resolution_wf.
          exact Hresolution.
        }
        apply put_slot_state_log_resolution_wf.
        exact Hresolution.
      }
      exact Hresolution.
    }
    {
      destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
        simpl.
      {
        destruct (active_participating s st) eqn:Hactive;
          simpl.
        {
        destruct
          (process_retained_finalization_certificate
             validators recover_proposals fast_certificate_shares sign_fallback_entry
             sign_commit_entries valid_commit_vote
             valid_fast_commit_certificate
             (RetainedFastCommitCertificate s entries cert)
             (remember_finalization_certificate
                (RetainedFastCommitCertificate s entries cert) st))
          as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
        simpl.
        eapply process_retained_finalization_certificate_log_resolution_wf.
        { exact Hprocess. }
        { exact Hrecover_slot. }
        change (mcp_local_state_log_resolution_wf st).
        exact Hresolution.
        }
        exact Hresolution.
      }
      exact Hresolution.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        apply slot_phase_step_log_resolution_wf.
        apply put_slot_state_log_resolution_wf.
        exact Hresolution.
      }
      exact Hresolution.
    }
    { destruct
        (bool_decide
           (validator_member
              validators (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true));
        simpl.
      { set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st)).
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state)) as [fallback_cert|];
          simpl.
        { destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert);
            simpl.
          { destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            eapply process_retained_finalization_certificate_log_resolution_wf.
            { exact Hprocess. }
            { exact Hrecover_slot. }
            change
              (mcp_local_state_log_resolution_wf
                 (put_slot_state
                    (fallback_commit_vote_slot vote) slot_state st)).
            apply put_slot_state_log_resolution_wf.
            exact Hresolution. }
          apply put_slot_state_log_resolution_wf. exact Hresolution. }
        apply put_slot_state_log_resolution_wf. exact Hresolution. }
      exact Hresolution. }
    { destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries valid_commit_vote
              s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false));
        simpl.
      { destruct (active_participating s st) eqn:Hactive;
          simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          eapply process_retained_finalization_certificate_log_resolution_wf.
          { exact Hprocess. }
          { exact Hrecover_slot. }
          change (mcp_local_state_log_resolution_wf st).
          exact Hresolution. }
        exact Hresolution. }
      exact Hresolution. }
    { destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate retained chunks = true /\
            slot_finalized (retained_finalization_slot retained) st = false /\
            slot_skipped (retained_finalization_slot retained) st = false));
        simpl.
      { destruct
          (active_participating (retained_finalization_slot retained) st);
          simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st)))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          eapply process_retained_finalization_certificate_log_resolution_wf.
          { exact Hprocess. }
          { exact Hrecover_slot. }
          change (mcp_local_state_log_resolution_wf st).
          exact Hresolution. }
        exact Hresolution. }
      exact Hresolution. }
    exact Hresolution.
  Qed.

  Lemma emit_finalization_outputs_completed_slots_source
      (s : SlotT) (pv : ProposalVectorT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT) :
    @emit_finalization_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      s pv st = (outputs, st') ->
    completed_slots_source st outputs st'.
  Proof.
    unfold emit_finalization_outputs, completed_slots_source.
    intros Hhandler slot_no Hcompleted.
    inversion Hhandler; subst; clear Hhandler.
    simpl in Hcompleted.
    apply slot_number_completed_cons_inv in Hcompleted.
    destruct Hcompleted as [Hnew | Hold].
    { subst slot_no. right. simpl. tauto. }
    left. exact Hold.
  Qed.

  Lemma finalize_retained_certificate_completed_slots_source
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @finalize_retained_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ validators recover_proposals fast_certificate_shares cert st = (outputs, st', sent) ->
    completed_slots_source st outputs st'.
  Proof.
    unfold finalize_retained_certificate.
    lazymatch goal with
    | |- context [recover_proposals ?s ?entries ?chunks ?shares] =>
        destruct (recover_proposals s entries chunks shares) as [vector|]
    end.
    2: { intros Hhandler; inversion Hhandler; subst;
         intros slot_no Hslot; left; exact Hslot. }
    destruct
      (emit_finalization_outputs
         (retained_finalization_slot cert)
         vector st)
      as [outputs0 st0] eqn:Hemit.
    simpl.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    apply completed_slots_source_update_after.
    eapply emit_finalization_outputs_completed_slots_source; eauto.
  Qed.

  Lemma process_retained_finalization_certificate_completed_slots_source
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @process_retained_finalization_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      cert st = (outputs, st', sent) ->
    completed_slots_source st outputs st'.
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st).
    { eapply finalize_retained_certificate_completed_slots_source. }
    intros Hhandler.
    inversion Hhandler; subst.
    intros slot_no Hcompleted. left. exact Hcompleted.
  Qed.

  Lemma retry_retained_finalization_completed_slots_source
      (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @retry_retained_finalization
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      s st = (outputs, st', sent) ->
    completed_slots_source st outputs st'.
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    { intros Hhandler. inversion Hhandler; subst.
      intros slot_no Hcompleted. left. exact Hcompleted. }
    destruct (slot_skipped s st); simpl.
    { intros Hhandler. inversion Hhandler; subst.
      intros slot_no Hcompleted. left. exact Hcompleted. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|]; simpl.
    { destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate cert st).
      { eapply finalize_retained_certificate_completed_slots_source. }
      intros Hhandler. inversion Hhandler; subst.
      intros slot_no Hcompleted. left. exact Hcompleted. }
    intros Hhandler. inversion Hhandler; subst.
    intros slot_no Hcompleted. left. exact Hcompleted.
  Qed.

  Lemma continue_after_chunk_progress_completed_slots_source
      (initial : McpLocalStateT) (me : Validator) (s : SlotT)
      (outputs : list McpOutputT) (st : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) :
    completed_slots_source initial outputs st ->
    let '(outputs', st', _) :=
      @continue_after_chunk_progress
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate
        me s (outputs, st, sent) in
    completed_slots_source initial outputs' st'.
  Proof.
    intros Hbase.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state fallback_sent].
    set (st1 := put_slot_state s slot_state st).
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s st1)
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    simpl.
    pose proof
      (retry_retained_finalization_completed_slots_source
         s st1 (st' := recovery_st)
         (outputs := recovery_outputs) (sent := recovery_sent) Hretry)
      as Hrecovery.
    unfold completed_slots_source in *.
    intros slot_no Hcompleted.
    destruct (Hrecovery slot_no Hcompleted) as [Hbefore_retry | Hrecovery_out].
    { subst st1.
      pose proof
        (put_slot_state_completed_slots_source
           s slot_state st slot_no Hbefore_retry) as [Hbefore_put | []].
      destruct (Hbase slot_no Hbefore_put) as [Hinitial | Hbase_out].
      { left. exact Hinitial. }
      right. apply in_or_app. left. exact Hbase_out. }
    right. apply in_or_app. right. exact Hrecovery_out.
  Qed.

  Lemma completed_slots_source_prefix_outputs
      (st st' : McpLocalStateT) (prefix outputs : list McpOutputT) :
    completed_slots_source st outputs st' ->
    completed_slots_source st (prefix ++ outputs) st'.
  Proof.
    unfold completed_slots_source.
    intros Hsource slot_no Hcompleted.
    destruct (Hsource slot_no Hcompleted) as [Hold | Houtput].
    { left. exact Hold. }
    right. apply in_or_app. right. exact Houtput.
  Qed.

  Lemma honest_net_handler_completed_slots_source
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st : McpLocalStateT) :
    let '(outs, st', _) :=
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote
        valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input try_fast_metablock
        try_fast_commit_certificate try_fallback_metablock
        now me src msg st in
    completed_slots_source st outs st'.
  Proof.
    unfold honest_net_handler.
    pose proof (effective_received_message_ordinary src msg)
      as Heffective_ordinary.
    destruct (effective_received_message src msg)
      as [effective_src effective_msg].
    destruct effective_msg as
      [chunk|vote|s mb|vote|s entries cert|vote|vote|s entries cert
      |retained chunks|s mb cert|replay_src replay_msg];
      simpl in Heffective_ordinary; try contradiction;
      simpl.
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid; simpl.
      {
        destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl.
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_completed_slots_source
                 (initial := st) me
                 (chunk_header_slot (chunk_message_header chunk)) []
                 (outputs := [])
                 (st := put_slot_state
                    (chunk_header_slot (chunk_message_header chunk))
                    (record_chunk
                       (bool_decide
                          (now <=
                           slot_deadline
                             (chunk_header_slot (chunk_message_header chunk))))
                       chunk
                       (get_slot_state
                          (chunk_header_slot (chunk_message_header chunk)) st))
                    st)).
            apply put_slot_state_completed_slots_source. }
          apply put_slot_state_completed_slots_source.
        }
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_completed_slots_source
                 (initial := st) me
                 (chunk_header_slot (chunk_message_header chunk)) []
                 (outputs := []) (st := st)).
            intros slot_no Hcompleted; left; exact Hcompleted. }
          intros slot_no Hcompleted; left; exact Hcompleted.
        }
      }
      intros slot_no Hcompleted; left; exact Hcompleted.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then
            (record_valid_vote_chunks valid_chunk_message
               (bool_decide (now <= slot_deadline (vote_message_slot vote)))
               (vote_message_chunks vote) slot_state0)
          else
            record_vote vote
              (record_valid_vote_chunks valid_chunk_message
                 (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                 (vote_message_chunks vote) slot_state0)).
        destruct (try_fast_metablock
                    (vote_message_slot vote) (mss_votes slot_state))
          as [mb|] eqn:Hfast;
          simpl.
        {
          destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap decrypt_share recover_proposals sign_commit_entries
                 valid_fast_metablock valid_commit_vote valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs] sent].
            simpl.
            apply
              (continue_after_chunk_progress_completed_slots_source
                 (initial := st) me (vote_message_slot vote) sent
                 (outputs := outs)
                 (st := put_slot_state
                    (vote_message_slot vote) slot_state' st)).
            apply completed_slots_source_weaken_outputs.
            apply put_slot_state_completed_slots_source.
          }
          pose proof
            (@slot_phase_step_completed_slots_source
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as Hphase_source.
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock me now
               (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          simpl in Hphase_source |- *.
          apply
            (continue_after_chunk_progress_completed_slots_source
               (initial := st) me (vote_message_slot vote) sent_phase
               (outputs := outs_phase) (st := st_phase)).
          eapply completed_slots_source_trans_nil_left.
          { apply put_slot_state_completed_slots_source. }
          exact Hphase_source.
        }
        pose proof
          (@slot_phase_step_completed_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as Hphase_source.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hphase_source |- *.
        apply
          (continue_after_chunk_progress_completed_slots_source
             (initial := st) me (vote_message_slot vote) sent_phase
             (outputs := outs_phase) (st := st_phase)).
        eapply completed_slots_source_trans_nil_left.
        { apply put_slot_state_completed_slots_source. }
        exact Hphase_source.
      }
      intros slot_no Hcompleted; left; exact Hcompleted.
    }
    {
      destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true)) eqn:Hguard;
        simpl.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_mvba_input
             try_fallback_metablock me now s mb (get_slot_state s st))
          as [[slot_state' outs] sent].
        simpl.
        apply completed_slots_source_weaken_outputs.
        apply put_slot_state_completed_slots_source.
      }
      intros slot_no Hcompleted; left; exact Hcompleted.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl.
      {
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|] eqn:Hcert;
          simpl.
        {
          destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true)) eqn:Hcert_valid;
            simpl.
          {
            destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote)
                    (commit_vote_entries vote) commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote)
                       (commit_vote_entries vote) commit_cert)
                    (put_slot_state
                       (commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_retained_finalization_certificate_completed_slots_source
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote)
                    (commit_vote_entries vote) commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote)
                       (commit_vote_entries vote) commit_cert)
                    (put_slot_state
                       (commit_vote_slot vote) slot_state st))
                 (st' := recovery_st) (outputs := outputs)
                 (sent := recovery_sent) Hprocess) as Hprocess_source.
            change
              (completed_slots_source
                 (put_slot_state (commit_vote_slot vote) slot_state st)
                 outputs recovery_st) in Hprocess_source.
            eapply completed_slots_source_trans_nil_left.
            { apply put_slot_state_completed_slots_source. }
            apply completed_slots_source_prefix_outputs.
            exact Hprocess_source.
          }
          intros slot_no Hcompleted; left; exact Hcompleted.
        }
        intros slot_no Hcompleted; left; exact Hcompleted.
      }
      intros slot_no Hcompleted; left; exact Hcompleted.
    }
      {
        destruct
          (bool_decide
             (valid_fast_commit_certificate s entries cert = true /\
              slot_finalized s st = false /\
              slot_skipped s st = false)) eqn:Hguard;
          simpl.
        {
          destruct (active_participating s st) eqn:Hactive; simpl.
          {
            destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFastCommitCertificate s entries cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate s entries cert) st))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_retained_finalization_certificate_completed_slots_source
                 (RetainedFastCommitCertificate s entries cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate s entries cert) st)
                 (st' := recovery_st) (outputs := outputs)
                 (sent := recovery_sent) Hprocess) as Hprocess_source.
            change
              (completed_slots_source st outputs recovery_st)
              in Hprocess_source.
            exact Hprocess_source.
          }
          intros slot_no Hcompleted; left; exact Hcompleted.
        }
        intros slot_no Hcompleted; left; exact Hcompleted.
      }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        pose proof
          (@slot_phase_step_completed_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (fallback_vote_slot vote)
             (put_slot_state
                (fallback_vote_slot vote)
                (record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st))
                st))
          as Hphase_source.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (fallback_vote_slot vote)
             (put_slot_state
                (fallback_vote_slot vote)
                (record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st))
                st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hphase_source |- *.
        eapply completed_slots_source_trans_nil_left.
        {
          apply put_slot_state_completed_slots_source.
        }
        exact Hphase_source.
      }
      intros slot_no Hcompleted; left; exact Hcompleted.
    }
    { destruct
        (bool_decide
           (validator_member
              validators (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true));
        simpl.
      { set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st)).
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state)) as [fallback_cert|];
          simpl.
        { destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert);
            simpl.
          { destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_retained_finalization_certificate_completed_slots_source
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st))
                 (st' := recovery_st) (outputs := outputs)
                 (sent := recovery_sent) Hprocess) as Hprocess_source.
            change
              (completed_slots_source
                 (put_slot_state
                    (fallback_commit_vote_slot vote) slot_state st)
                 outputs recovery_st) in Hprocess_source.
            eapply completed_slots_source_trans_nil_left.
            { apply put_slot_state_completed_slots_source. }
            exact Hprocess_source. }
          apply put_slot_state_completed_slots_source. }
        apply put_slot_state_completed_slots_source. }
      intros slot_no Hcompleted; left; exact Hcompleted. }
      { destruct
          (bool_decide
             (fallback_commit_certificate_valid
                validators sign_fallback_entry sign_commit_entries valid_commit_vote
                s entries cert = true /\
              slot_finalized s st = false /\
              slot_skipped s st = false));
          simpl.
      { destruct (active_participating s st) eqn:Hactive; simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_completed_slots_source
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st)
               (st' := recovery_st) (outputs := outputs)
               (sent := recovery_sent) Hprocess) as Hprocess_source.
          change
            (completed_slots_source st outputs recovery_st)
            in Hprocess_source.
          exact Hprocess_source. }
        intros slot_no Hcompleted; left; exact Hcompleted. }
      intros slot_no Hcompleted; left; exact Hcompleted. }
    { destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate retained chunks = true /\
            slot_finalized (retained_finalization_slot retained) st = false /\
            slot_skipped (retained_finalization_slot retained) st = false));
        simpl.
      { destruct
          (active_participating (retained_finalization_slot retained) st);
          simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st)))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_completed_slots_source
               retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st))
               (st' := recovery_st) (outputs := outputs)
               (sent := recovery_sent) Hprocess) as Hprocess_source.
          change (completed_slots_source st outputs recovery_st)
            in Hprocess_source.
          exact Hprocess_source. }
        intros slot_no Hcompleted; left; exact Hcompleted. }
      intros slot_no Hcompleted; left; exact Hcompleted. }
    intros slot_no Hcompleted; left; exact Hcompleted.
  Qed.

  Lemma emit_finalization_outputs_opened_slots_source_nil
      (s : SlotT) (pv : ProposalVectorT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT) :
    @emit_finalization_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      s pv st = (outputs, st') ->
    opened_slots_source st [] st'.
  Proof.
    unfold emit_finalization_outputs, opened_slots_source.
    intros Hhandler slot_no Hopened.
    inversion Hhandler; subst; clear Hhandler.
    left. exact Hopened.
  Qed.

  Lemma finalize_retained_certificate_opened_slots_source_nil
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @finalize_retained_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ validators recover_proposals fast_certificate_shares cert st = (outputs, st', sent) ->
    opened_slots_source st [] st'.
  Proof.
    unfold finalize_retained_certificate.
    lazymatch goal with
    | |- context [recover_proposals ?s ?entries ?chunks ?shares] =>
        destruct (recover_proposals s entries chunks shares) as [vector|]
    end.
    2: { intros Hhandler; inversion Hhandler; subst;
         intros slot_no Hslot; left; exact Hslot. }
    destruct
      (emit_finalization_outputs
         (retained_finalization_slot cert)
         vector st)
      as [outputs0 st0] eqn:Hemit.
    simpl.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    eapply opened_slots_source_nil_update_after.
    eapply emit_finalization_outputs_opened_slots_source_nil; eauto.
  Qed.

  Lemma process_retained_finalization_certificate_opened_slots_source_nil
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @process_retained_finalization_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      cert st = (outputs, st', sent) ->
    opened_slots_source st [] st'.
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st).
    { eapply finalize_retained_certificate_opened_slots_source_nil. }
    intros Hhandler. inversion Hhandler; subst.
    intros slot_no Hopened. left. exact Hopened.
  Qed.

  Lemma retry_retained_finalization_opened_slots_source_nil
      (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @retry_retained_finalization
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      s st = (outputs, st', sent) ->
    opened_slots_source st [] st'.
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    { intros Hhandler. inversion Hhandler; subst.
      intros slot_no Hopened. left. exact Hopened. }
    destruct (slot_skipped s st); simpl.
    { intros Hhandler. inversion Hhandler; subst.
      intros slot_no Hopened. left. exact Hopened. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|]; simpl.
    { destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate cert st).
      { eapply finalize_retained_certificate_opened_slots_source_nil. }
      intros Hhandler. inversion Hhandler; subst.
      intros slot_no Hopened. left. exact Hopened. }
    intros Hhandler. inversion Hhandler; subst.
    intros slot_no Hopened. left. exact Hopened.
  Qed.

  Lemma continue_after_chunk_progress_opened_slots_source
      (initial : McpLocalStateT) (me : Validator) (s : SlotT)
      (outputs : list McpOutputT) (st : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) :
    opened_slots_source initial outputs st ->
    let '(outputs', st', _) :=
      @continue_after_chunk_progress
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate
        me s (outputs, st, sent) in
    opened_slots_source initial outputs' st'.
  Proof.
    intros Hbase.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state fallback_sent].
    set (st1 := put_slot_state s slot_state st).
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s st1)
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    simpl.
    pose proof
      (retry_retained_finalization_opened_slots_source_nil
         s st1 (st' := recovery_st)
         (outputs := recovery_outputs) (sent := recovery_sent) Hretry)
      as Hrecovery.
    unfold opened_slots_source in *.
    intros slot_no Hopened.
    destruct (Hrecovery slot_no Hopened)
      as [Hbefore_retry | [opened [_ Hnone]]].
    2: { simpl in Hnone. contradiction. }
    subst st1.
    pose proof
      (put_slot_state_opened_slots_source
         s slot_state st slot_no Hbefore_retry)
      as [Hbefore_put | [opened [_ Hnone]]].
    2: { simpl in Hnone. contradiction. }
    destruct (Hbase slot_no Hbefore_put) as [Hinitial | Hbase_out].
    { left. exact Hinitial. }
    right.
    destruct Hbase_out as [opened [Hslot Hin]].
    exists opened. split; [exact Hslot|].
    apply in_or_app. left. exact Hin.
  Qed.

  Lemma honest_net_handler_opened_slots_source
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st : McpLocalStateT) :
    let '(outs, st', _) :=
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote
        valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input try_fast_metablock
        try_fast_commit_certificate try_fallback_metablock
        now me src msg st in
    opened_slots_source st outs st'.
  Proof.
    unfold honest_net_handler.
    pose proof (effective_received_message_ordinary src msg)
      as Heffective_ordinary.
    destruct (effective_received_message src msg)
      as [effective_src effective_msg].
    destruct effective_msg as
      [chunk|vote|s mb|vote|s entries cert|vote|vote|s entries cert
      |retained chunks|s mb cert|replay_src replay_msg];
      simpl in Heffective_ordinary; try contradiction;
      simpl.
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid; simpl.
      {
        destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl.
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_opened_slots_source
                 (initial := st) me
                 (chunk_header_slot (chunk_message_header chunk)) []
                 (outputs := [])
                 (st := put_slot_state
                    (chunk_header_slot (chunk_message_header chunk))
                    (record_chunk
                       (bool_decide
                          (now <=
                           slot_deadline
                             (chunk_header_slot (chunk_message_header chunk))))
                       chunk
                       (get_slot_state
                          (chunk_header_slot (chunk_message_header chunk)) st))
                    st)).
            apply put_slot_state_opened_slots_source. }
          apply put_slot_state_opened_slots_source.
        }
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_opened_slots_source
                 (initial := st) me
                 (chunk_header_slot (chunk_message_header chunk)) []
                 (outputs := []) (st := st)).
            intros slot_no Hopened; left; exact Hopened. }
          intros slot_no Hopened; left; exact Hopened.
        }
      }
      intros slot_no Hopened; left; exact Hopened.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then
            (record_valid_vote_chunks valid_chunk_message
               (bool_decide (now <= slot_deadline (vote_message_slot vote)))
               (vote_message_chunks vote) slot_state0)
          else
            record_vote vote
              (record_valid_vote_chunks valid_chunk_message
                 (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                 (vote_message_chunks vote) slot_state0)).
        destruct (try_fast_metablock
                    (vote_message_slot vote) (mss_votes slot_state))
          as [mb|] eqn:Hfast;
          simpl.
        {
          destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap decrypt_share recover_proposals sign_commit_entries
                 valid_fast_metablock valid_commit_vote valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs] sent].
            simpl.
            apply
              (continue_after_chunk_progress_opened_slots_source
                 (initial := st) me (vote_message_slot vote) sent
                 (outputs := outs)
                 (st := put_slot_state
                    (vote_message_slot vote) slot_state' st)).
            apply opened_slots_source_weaken_outputs.
            apply put_slot_state_opened_slots_source.
          }
          pose proof
            (@slot_phase_step_opened_slots_source
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as Hphase_source.
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock me now
               (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          simpl in Hphase_source |- *.
          apply
            (continue_after_chunk_progress_opened_slots_source
               (initial := st) me (vote_message_slot vote) sent_phase
               (outputs := outs_phase) (st := st_phase)).
          eapply opened_slots_source_trans_nil_left.
          { apply put_slot_state_opened_slots_source. }
          exact Hphase_source.
        }
        pose proof
          (@slot_phase_step_opened_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as Hphase_source.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hphase_source |- *.
        apply
          (continue_after_chunk_progress_opened_slots_source
             (initial := st) me (vote_message_slot vote) sent_phase
             (outputs := outs_phase) (st := st_phase)).
        eapply opened_slots_source_trans_nil_left.
        { apply put_slot_state_opened_slots_source. }
        exact Hphase_source.
      }
      intros slot_no Hopened; left; exact Hopened.
    }
    {
      destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true)) eqn:Hguard;
        simpl.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_mvba_input
             try_fallback_metablock me now s mb (get_slot_state s st))
          as [[slot_state' outs] sent].
        simpl.
        apply opened_slots_source_weaken_outputs.
        apply put_slot_state_opened_slots_source.
      }
      intros slot_no Hopened; left; exact Hopened.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl.
      {
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|] eqn:Hcert;
          simpl.
        {
          destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true)) eqn:Hcert_valid;
            simpl.
          {
            destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote)
                    (commit_vote_entries vote) commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote)
                       (commit_vote_entries vote) commit_cert)
                    (put_slot_state
                       (commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_retained_finalization_certificate_opened_slots_source_nil
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote)
                    (commit_vote_entries vote) commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote)
                       (commit_vote_entries vote) commit_cert)
                    (put_slot_state
                       (commit_vote_slot vote) slot_state st))
                 (st' := recovery_st) (outputs := outputs)
                 (sent := recovery_sent) Hprocess) as Hprocess_source.
            change
              (opened_slots_source
                 (put_slot_state (commit_vote_slot vote) slot_state st)
                 [] recovery_st) in Hprocess_source.
            eapply opened_slots_source_trans_nil_left.
            { apply put_slot_state_opened_slots_source. }
            apply opened_slots_source_weaken_outputs.
            exact Hprocess_source.
          }
          intros slot_no Hopened; left; exact Hopened.
        }
        intros slot_no Hopened; left; exact Hopened.
      }
      intros slot_no Hopened; left; exact Hopened.
    }
    {
      destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
          simpl.
        {
          destruct (active_participating s st) eqn:Hactive; simpl.
          {
            destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFastCommitCertificate s entries cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate s entries cert) st))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_retained_finalization_certificate_opened_slots_source_nil
                 (RetainedFastCommitCertificate s entries cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate s entries cert) st)
                 (st' := recovery_st) (outputs := outputs)
                 (sent := recovery_sent) Hprocess) as Hprocess_source.
            change (opened_slots_source st [] recovery_st) in Hprocess_source.
            apply opened_slots_source_weaken_outputs.
            exact Hprocess_source.
          }
          intros slot_no Hopened; left; exact Hopened.
        }
      intros slot_no Hopened; left; exact Hopened.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        pose proof
          (@slot_phase_step_opened_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (fallback_vote_slot vote)
             (put_slot_state
                (fallback_vote_slot vote)
                (record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st))
                st))
          as Hphase_source.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (fallback_vote_slot vote)
             (put_slot_state
                (fallback_vote_slot vote)
                (record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st))
                st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hphase_source |- *.
        eapply opened_slots_source_trans_nil_left.
        {
          apply put_slot_state_opened_slots_source.
        }
        exact Hphase_source.
      }
      intros slot_no Hopened; left; exact Hopened.
    }
    { destruct
        (bool_decide
           (validator_member
              validators (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true));
        simpl.
      { set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st)).
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state)) as [fallback_cert|];
          simpl.
        { destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert);
            simpl.
          { destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_retained_finalization_certificate_opened_slots_source_nil
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st))
                 (st' := recovery_st) (outputs := outputs)
                 (sent := recovery_sent) Hprocess) as Hprocess_source.
            change
              (opened_slots_source
                 (put_slot_state
                    (fallback_commit_vote_slot vote) slot_state st)
                 [] recovery_st) in Hprocess_source.
            eapply opened_slots_source_trans_nil_left.
            { apply put_slot_state_opened_slots_source. }
            apply opened_slots_source_weaken_outputs.
            exact Hprocess_source. }
          apply put_slot_state_opened_slots_source. }
        apply put_slot_state_opened_slots_source. }
      intros slot_no Hopened; left; exact Hopened. }
    { destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries valid_commit_vote
              s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false));
          simpl.
      { destruct (active_participating s st) eqn:Hactive; simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_opened_slots_source_nil
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st)
               (st' := recovery_st) (outputs := outputs)
               (sent := recovery_sent) Hprocess) as Hprocess_source.
          change (opened_slots_source st [] recovery_st) in Hprocess_source.
          apply opened_slots_source_weaken_outputs.
          exact Hprocess_source. }
        intros slot_no Hopened; left; exact Hopened. }
      intros slot_no Hopened; left; exact Hopened. }
    { destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate retained chunks = true /\
            slot_finalized (retained_finalization_slot retained) st = false /\
            slot_skipped (retained_finalization_slot retained) st = false));
        simpl.
      { destruct
          (active_participating (retained_finalization_slot retained) st);
          simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st)))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_opened_slots_source_nil
               retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st))
               (st' := recovery_st) (outputs := outputs)
               (sent := recovery_sent) Hprocess) as Hprocess_source.
          change (opened_slots_source st [] recovery_st) in Hprocess_source.
          apply opened_slots_source_weaken_outputs.
          exact Hprocess_source. }
        intros slot_no Hopened; left; exact Hopened. }
      intros slot_no Hopened; left; exact Hopened. }
    intros slot_no Hopened; left; exact Hopened.
  Qed.

  Lemma emit_finalization_outputs_completed_slots_preserved
      (s : SlotT) (pv : ProposalVectorT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT) :
    @emit_finalization_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      s pv st = (outputs, st') ->
    completed_slots_preserved st st'.
  Proof.
    unfold emit_finalization_outputs, completed_slots_preserved.
    intros Hhandler slot_no Hcompleted.
    inversion Hhandler; subst; clear Hhandler.
    simpl. rewrite Hcompleted.
    destruct (bool_decide (slot_number s = slot_no)); reflexivity.
  Qed.

  Lemma emit_finalization_outputs_opened_slots_preserved
      (s : SlotT) (pv : ProposalVectorT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT) :
    @emit_finalization_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      s pv st = (outputs, st') ->
    opened_slots_preserved st st'.
  Proof.
    unfold emit_finalization_outputs, opened_slots_preserved.
    intros Hhandler slot_no Hopened.
    inversion Hhandler; subst; clear Hhandler.
    exact Hopened.
  Qed.

  Lemma emit_finalization_outputs_skipped_slots_preserved
      (s : SlotT) (pv : ProposalVectorT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT) :
    @emit_finalization_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      s pv st = (outputs, st') ->
    skipped_slots_preserved st st'.
  Proof.
    unfold emit_finalization_outputs, skipped_slots_preserved.
    intros Hhandler slot_no Hskipped.
    inversion Hhandler; subst; clear Hhandler.
    exact Hskipped.
  Qed.

  Lemma finalize_retained_certificate_completed_slots_preserved
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @finalize_retained_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ validators recover_proposals fast_certificate_shares cert st = (outputs, st', sent) ->
    completed_slots_preserved st st'.
  Proof.
    unfold finalize_retained_certificate.
    lazymatch goal with
    | |- context [recover_proposals ?s ?entries ?chunks ?shares] =>
        destruct (recover_proposals s entries chunks shares) as [vector|]
    end.
    2: { intros Hhandler; inversion Hhandler; subst;
         intros slot_no Hslot; exact Hslot. }
    destruct
      (emit_finalization_outputs
         (retained_finalization_slot cert)
         vector st)
      as [outputs0 st0] eqn:Hemit.
    simpl. intros Hhandler. inversion Hhandler; subst; clear Hhandler.
    eapply completed_slots_preserved_trans.
    { eapply emit_finalization_outputs_completed_slots_preserved; eauto. }
    apply update_slot_state_completed_slots_preserved.
  Qed.

  Lemma finalize_retained_certificate_opened_slots_preserved
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @finalize_retained_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ validators recover_proposals fast_certificate_shares cert st = (outputs, st', sent) ->
    opened_slots_preserved st st'.
  Proof.
    unfold finalize_retained_certificate.
    lazymatch goal with
    | |- context [recover_proposals ?s ?entries ?chunks ?shares] =>
        destruct (recover_proposals s entries chunks shares) as [vector|]
    end.
    2: { intros Hhandler; inversion Hhandler; subst;
         intros slot_no Hslot; exact Hslot. }
    destruct
      (emit_finalization_outputs
         (retained_finalization_slot cert)
         vector st)
      as [outputs0 st0] eqn:Hemit.
    simpl. intros Hhandler. inversion Hhandler; subst; clear Hhandler.
    eapply opened_slots_preserved_trans.
    { eapply emit_finalization_outputs_opened_slots_preserved; eauto. }
    apply update_slot_state_opened_slots_preserved.
  Qed.

  Lemma finalize_retained_certificate_skipped_slots_preserved
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @finalize_retained_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ validators recover_proposals fast_certificate_shares cert st = (outputs, st', sent) ->
    skipped_slots_preserved st st'.
  Proof.
    unfold finalize_retained_certificate.
    lazymatch goal with
    | |- context [recover_proposals ?s ?entries ?chunks ?shares] =>
        destruct (recover_proposals s entries chunks shares) as [vector|]
    end.
    2: { intros Hhandler; inversion Hhandler; subst;
         intros slot_no Hslot; exact Hslot. }
    destruct
      (emit_finalization_outputs
         (retained_finalization_slot cert)
         vector st)
      as [outputs0 st0] eqn:Hemit.
    simpl. intros Hhandler. inversion Hhandler; subst; clear Hhandler.
    eapply skipped_slots_preserved_trans.
    { eapply emit_finalization_outputs_skipped_slots_preserved; eauto. }
    apply update_slot_state_skipped_slots_preserved.
  Qed.

  Lemma process_retained_finalization_certificate_completed_slots_preserved
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @process_retained_finalization_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      cert st = (outputs, st', sent) ->
    completed_slots_preserved st st'.
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st).
    { eapply finalize_retained_certificate_completed_slots_preserved. }
    intros Hhandler. inversion Hhandler; subst.
    apply completed_slots_preserved_refl.
  Qed.

  Lemma process_retained_finalization_certificate_opened_slots_preserved
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @process_retained_finalization_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      cert st = (outputs, st', sent) ->
    opened_slots_preserved st st'.
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st).
    { eapply finalize_retained_certificate_opened_slots_preserved. }
    intros Hhandler. inversion Hhandler; subst.
    apply opened_slots_preserved_refl.
  Qed.

  Lemma process_retained_finalization_certificate_skipped_slots_preserved
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @process_retained_finalization_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      cert st = (outputs, st', sent) ->
    skipped_slots_preserved st st'.
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st).
    { eapply finalize_retained_certificate_skipped_slots_preserved. }
    intros Hhandler. inversion Hhandler; subst.
    apply skipped_slots_preserved_refl.
  Qed.

  Lemma retry_retained_finalization_completed_slots_preserved
      (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @retry_retained_finalization
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      s st = (outputs, st', sent) ->
    completed_slots_preserved st st'.
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    { intros Hhandler. inversion Hhandler; subst.
      apply completed_slots_preserved_refl. }
    destruct (slot_skipped s st); simpl.
    { intros Hhandler. inversion Hhandler; subst.
      apply completed_slots_preserved_refl. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|]; simpl.
    { destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate cert st).
      { eapply finalize_retained_certificate_completed_slots_preserved. }
      intros Hhandler. inversion Hhandler; subst.
      apply completed_slots_preserved_refl. }
    intros Hhandler. inversion Hhandler; subst.
    apply completed_slots_preserved_refl.
  Qed.

  Lemma retry_retained_finalization_opened_slots_preserved
      (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @retry_retained_finalization
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      s st = (outputs, st', sent) ->
    opened_slots_preserved st st'.
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    { intros Hhandler. inversion Hhandler; subst.
      apply opened_slots_preserved_refl. }
    destruct (slot_skipped s st); simpl.
    { intros Hhandler. inversion Hhandler; subst.
      apply opened_slots_preserved_refl. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|]; simpl.
    { destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate cert st).
      { eapply finalize_retained_certificate_opened_slots_preserved. }
      intros Hhandler. inversion Hhandler; subst.
      apply opened_slots_preserved_refl. }
    intros Hhandler. inversion Hhandler; subst.
    apply opened_slots_preserved_refl.
  Qed.

  Lemma retry_retained_finalization_skipped_slots_preserved
      (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @retry_retained_finalization
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      s st = (outputs, st', sent) ->
    skipped_slots_preserved st st'.
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    { intros Hhandler. inversion Hhandler; subst.
      apply skipped_slots_preserved_refl. }
    destruct (slot_skipped s st); simpl.
    { intros Hhandler. inversion Hhandler; subst.
      apply skipped_slots_preserved_refl. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|]; simpl.
    { destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate cert st).
      { eapply finalize_retained_certificate_skipped_slots_preserved. }
      intros Hhandler. inversion Hhandler; subst.
      apply skipped_slots_preserved_refl. }
    intros Hhandler. inversion Hhandler; subst.
    apply skipped_slots_preserved_refl.
  Qed.

  Lemma continue_after_chunk_progress_completed_slots_preserved
      (me : Validator) (s : SlotT)
      (outputs : list McpOutputT) (st : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) :
    let '(_, st', _) :=
      @continue_after_chunk_progress
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate
        me s (outputs, st, sent) in
    completed_slots_preserved st st'.
  Proof.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state fallback_sent].
    set (st1 := put_slot_state s slot_state st).
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s st1)
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    simpl.
    eapply completed_slots_preserved_trans.
    { subst st1. apply put_slot_state_completed_slots_preserved. }
    eapply retry_retained_finalization_completed_slots_preserved; eauto.
  Qed.

  Lemma continue_after_chunk_progress_opened_slots_preserved
      (me : Validator) (s : SlotT)
      (outputs : list McpOutputT) (st : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) :
    let '(_, st', _) :=
      @continue_after_chunk_progress
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate
        me s (outputs, st, sent) in
    opened_slots_preserved st st'.
  Proof.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state fallback_sent].
    set (st1 := put_slot_state s slot_state st).
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s st1)
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    simpl.
    eapply opened_slots_preserved_trans.
    { subst st1. apply put_slot_state_opened_slots_preserved. }
    eapply retry_retained_finalization_opened_slots_preserved; eauto.
  Qed.

  Lemma continue_after_chunk_progress_skipped_slots_preserved
      (me : Validator) (s : SlotT)
      (outputs : list McpOutputT) (st : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) :
    let '(_, st', _) :=
      @continue_after_chunk_progress
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate
        me s (outputs, st, sent) in
    skipped_slots_preserved st st'.
  Proof.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state fallback_sent].
    set (st1 := put_slot_state s slot_state st).
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s st1)
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    simpl.
    eapply skipped_slots_preserved_trans.
    { subst st1. apply put_slot_state_skipped_slots_preserved. }
    eapply retry_retained_finalization_skipped_slots_preserved; eauto.
  Qed.

  Lemma continue_after_chunk_progress_completed_slots_preserved_from
      (initial : McpLocalStateT) (me : Validator) (s : SlotT)
      (outputs : list McpOutputT) (st : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) :
    completed_slots_preserved initial st ->
    let '(_, st', _) :=
      @continue_after_chunk_progress
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate
        me s (outputs, st, sent) in
    completed_slots_preserved initial st'.
  Proof.
    intros Hbase.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state fallback_sent].
    set (st1 := put_slot_state s slot_state st).
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s st1)
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    simpl.
    eapply completed_slots_preserved_trans.
    { exact Hbase. }
    eapply completed_slots_preserved_trans.
    { subst st1. apply put_slot_state_completed_slots_preserved. }
    eapply retry_retained_finalization_completed_slots_preserved; eauto.
  Qed.

  Lemma continue_after_chunk_progress_opened_slots_preserved_from
      (initial : McpLocalStateT) (me : Validator) (s : SlotT)
      (outputs : list McpOutputT) (st : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) :
    opened_slots_preserved initial st ->
    let '(_, st', _) :=
      @continue_after_chunk_progress
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate
        me s (outputs, st, sent) in
    opened_slots_preserved initial st'.
  Proof.
    intros Hbase.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state fallback_sent].
    set (st1 := put_slot_state s slot_state st).
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s st1)
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    simpl.
    eapply opened_slots_preserved_trans.
    { exact Hbase. }
    eapply opened_slots_preserved_trans.
    { subst st1. apply put_slot_state_opened_slots_preserved. }
    eapply retry_retained_finalization_opened_slots_preserved; eauto.
  Qed.

  Lemma continue_after_chunk_progress_skipped_slots_preserved_from
      (initial : McpLocalStateT) (me : Validator) (s : SlotT)
      (outputs : list McpOutputT) (st : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) :
    skipped_slots_preserved initial st ->
    let '(_, st', _) :=
      @continue_after_chunk_progress
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate
        me s (outputs, st, sent) in
    skipped_slots_preserved initial st'.
  Proof.
    intros Hbase.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state fallback_sent].
    set (st1 := put_slot_state s slot_state st).
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s st1)
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    simpl.
    eapply skipped_slots_preserved_trans.
    { exact Hbase. }
    eapply skipped_slots_preserved_trans.
    { subst st1. apply put_slot_state_skipped_slots_preserved. }
    eapply retry_retained_finalization_skipped_slots_preserved; eauto.
  Qed.

  Lemma honest_net_handler_completed_slots_preserved
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st : McpLocalStateT) :
    let '(_, st', _) :=
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote
        valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input try_fast_metablock
        try_fast_commit_certificate try_fallback_metablock
        now me src msg st in
    completed_slots_preserved st st'.
  Proof.
    unfold honest_net_handler.
    pose proof (effective_received_message_ordinary src msg)
      as Heffective_ordinary.
    destruct (effective_received_message src msg)
      as [effective_src effective_msg].
    destruct effective_msg as
      [chunk|vote|s mb|vote|s entries cert|vote|vote|s entries cert
      |retained chunks|s mb cert|replay_src replay_msg];
      simpl in Heffective_ordinary; try contradiction;
      simpl.
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid; simpl.
      {
        destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl.
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_completed_slots_preserved_from
                 (initial := st) me
                 (chunk_header_slot (chunk_message_header chunk)) []
                 (st := put_slot_state
                    (chunk_header_slot (chunk_message_header chunk))
                    (record_chunk
                       (bool_decide
                          (now <=
                           slot_deadline
                             (chunk_header_slot (chunk_message_header chunk))))
                       chunk
                       (get_slot_state
                          (chunk_header_slot (chunk_message_header chunk)) st))
                    st) []).
            apply put_slot_state_completed_slots_preserved. }
          apply put_slot_state_completed_slots_preserved.
        }
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_completed_slots_preserved_from
                 (initial := st) me
                 (chunk_header_slot (chunk_message_header chunk)) []
                 (st := st) []).
            apply completed_slots_preserved_refl. }
          apply completed_slots_preserved_refl.
        }
      }
      apply completed_slots_preserved_refl.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then
            (record_valid_vote_chunks valid_chunk_message
               (bool_decide (now <= slot_deadline (vote_message_slot vote)))
               (vote_message_chunks vote) slot_state0)
          else
            record_vote vote
              (record_valid_vote_chunks valid_chunk_message
                 (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                 (vote_message_chunks vote) slot_state0)).
        destruct (try_fast_metablock
                    (vote_message_slot vote) (mss_votes slot_state))
          as [mb|] eqn:Hfast;
          simpl.
        {
          destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap decrypt_share recover_proposals sign_commit_entries
                 valid_fast_metablock valid_commit_vote valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs] sent].
            simpl.
            apply
              (continue_after_chunk_progress_completed_slots_preserved_from
                 (initial := st) me (vote_message_slot vote) outs
                 (st := put_slot_state
                    (vote_message_slot vote) slot_state' st)
                 sent).
            apply put_slot_state_completed_slots_preserved.
          }
          pose proof
            (@slot_phase_step_completed_slots_preserved
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as Hphase_preserved.
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock me now
               (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          simpl in Hphase_preserved |- *.
          apply
            (continue_after_chunk_progress_completed_slots_preserved_from
               (initial := st) me (vote_message_slot vote) outs_phase
               (st := st_phase) sent_phase).
          eapply completed_slots_preserved_trans.
          { apply put_slot_state_completed_slots_preserved. }
          exact Hphase_preserved.
        }
        pose proof
          (@slot_phase_step_completed_slots_preserved
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as Hphase_preserved.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hphase_preserved |- *.
        apply
          (continue_after_chunk_progress_completed_slots_preserved_from
             (initial := st) me (vote_message_slot vote) outs_phase
             (st := st_phase) sent_phase).
        eapply completed_slots_preserved_trans.
        { apply put_slot_state_completed_slots_preserved. }
        exact Hphase_preserved.
      }
      unfold buffer_message_for_slot.
      apply put_slot_state_completed_slots_preserved.
    }
    {
      destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true)) eqn:Hguard;
        simpl.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_mvba_input
             try_fallback_metablock me now s mb (get_slot_state s st))
          as [[slot_state' outs] sent].
        simpl.
        apply put_slot_state_completed_slots_preserved.
      }
      unfold buffer_message_for_slot.
      apply put_slot_state_completed_slots_preserved.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl.
      {
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|] eqn:Hcert;
          simpl.
        {
          destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true)) eqn:Hcert_valid;
            simpl.
          {
            destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote)
                    (commit_vote_entries vote) commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote)
                       (commit_vote_entries vote) commit_cert)
                    (put_slot_state
                       (commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_retained_finalization_certificate_completed_slots_preserved
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote)
                    (commit_vote_entries vote) commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote)
                       (commit_vote_entries vote) commit_cert)
                    (put_slot_state
                       (commit_vote_slot vote) slot_state st))
                 (st' := recovery_st) (outputs := outputs)
                 (sent := recovery_sent) Hprocess) as Hprocess_preserved.
            change
              (completed_slots_preserved
                 (put_slot_state (commit_vote_slot vote) slot_state st)
                 recovery_st) in Hprocess_preserved.
            eapply completed_slots_preserved_trans.
            { apply put_slot_state_completed_slots_preserved. }
            exact Hprocess_preserved.
          }
          apply put_slot_state_completed_slots_preserved.
        }
        apply put_slot_state_completed_slots_preserved.
      }
      unfold buffer_message_for_slot.
      apply put_slot_state_completed_slots_preserved.
    }
    {
      destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
          simpl.
      {
        destruct (active_participating s st) eqn:Hactive; simpl.
        {
          destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate
               (RetainedFastCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFastCommitCertificate s entries cert) st))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_completed_slots_preserved
               (RetainedFastCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFastCommitCertificate s entries cert) st)
               (st' := recovery_st) (outputs := outputs)
               (sent := recovery_sent) Hprocess) as Hprocess_preserved.
          change (completed_slots_preserved st recovery_st)
            in Hprocess_preserved.
          exact Hprocess_preserved.
        }
        unfold completed_slots_preserved.
        intros slot_no Hcompleted.
        exact Hcompleted.
      }
      apply completed_slots_preserved_refl.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        pose proof
          (@slot_phase_step_completed_slots_preserved
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (fallback_vote_slot vote)
             (put_slot_state
                (fallback_vote_slot vote)
                (record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st))
                st))
          as Hphase_preserved.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (fallback_vote_slot vote)
             (put_slot_state
                (fallback_vote_slot vote)
                (record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st))
                st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hphase_preserved |- *.
        eapply completed_slots_preserved_trans.
        {
          apply put_slot_state_completed_slots_preserved.
        }
        exact Hphase_preserved.
      }
      unfold buffer_message_for_slot.
      apply put_slot_state_completed_slots_preserved.
    }
    { destruct
        (bool_decide
           (validator_member
              validators (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true));
        simpl.
      { set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st)).
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state)) as [fallback_cert|];
          simpl.
        { destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert);
            simpl.
          { destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_retained_finalization_certificate_completed_slots_preserved
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st))
                 (st' := recovery_st) (outputs := outputs)
                 (sent := recovery_sent) Hprocess) as Hprocess_preserved.
            change
              (completed_slots_preserved
                 (put_slot_state
                    (fallback_commit_vote_slot vote) slot_state st)
                 recovery_st) in Hprocess_preserved.
            eapply completed_slots_preserved_trans.
            { apply put_slot_state_completed_slots_preserved. }
            exact Hprocess_preserved. }
          apply put_slot_state_completed_slots_preserved. }
        apply put_slot_state_completed_slots_preserved. }
      unfold buffer_message_for_slot.
      apply put_slot_state_completed_slots_preserved. }
    { destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries valid_commit_vote
              s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false));
          simpl.
      { destruct (active_participating s st) eqn:Hactive; simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_completed_slots_preserved
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st)
               (st' := recovery_st) (outputs := outputs)
               (sent := recovery_sent) Hprocess) as Hprocess_preserved.
          change (completed_slots_preserved st recovery_st)
            in Hprocess_preserved.
          exact Hprocess_preserved. }
        unfold completed_slots_preserved.
        intros slot_no Hcompleted.
        exact Hcompleted. }
      apply completed_slots_preserved_refl. }
    { destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate retained chunks = true /\
            slot_finalized (retained_finalization_slot retained) st = false /\
            slot_skipped (retained_finalization_slot retained) st = false));
        simpl.
      { destruct
          (active_participating (retained_finalization_slot retained) st);
          simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st)))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_completed_slots_preserved
               retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st))
               (st' := recovery_st) (outputs := outputs)
               (sent := recovery_sent) Hprocess) as Hprocess_preserved.
          change (completed_slots_preserved st recovery_st)
            in Hprocess_preserved.
          exact Hprocess_preserved. }
        change
          (completed_slots_preserved st
             (put_slot_state
                (retained_finalization_slot retained)
                (record_valid_vote_chunks valid_chunk_message false chunks
                   (get_slot_state (retained_finalization_slot retained) st))
                st)).
        apply put_slot_state_completed_slots_preserved. }
      apply completed_slots_preserved_refl. }
    apply completed_slots_preserved_refl.
  Qed.

  Lemma honest_net_handler_opened_slots_preserved
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st : McpLocalStateT) :
    let '(_, st', _) :=
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote
        valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input try_fast_metablock
        try_fast_commit_certificate try_fallback_metablock
        now me src msg st in
    opened_slots_preserved st st'.
  Proof.
    unfold honest_net_handler.
    pose proof (effective_received_message_ordinary src msg)
      as Heffective_ordinary.
    destruct (effective_received_message src msg)
      as [effective_src effective_msg].
    destruct effective_msg as
      [chunk|vote|s mb|vote|s entries cert|vote|vote|s entries cert
      |retained chunks|s mb cert|replay_src replay_msg];
      simpl in Heffective_ordinary; try contradiction;
      simpl.
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid; simpl.
      {
        destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl.
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_opened_slots_preserved_from
                 (initial := st) me
                 (chunk_header_slot (chunk_message_header chunk)) []
                 (st := put_slot_state
                    (chunk_header_slot (chunk_message_header chunk))
                    (record_chunk
                       (bool_decide
                          (now <=
                           slot_deadline
                             (chunk_header_slot (chunk_message_header chunk))))
                       chunk
                       (get_slot_state
                          (chunk_header_slot (chunk_message_header chunk)) st))
                    st) []).
            apply put_slot_state_opened_slots_preserved. }
          apply put_slot_state_opened_slots_preserved.
        }
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_opened_slots_preserved_from
                 (initial := st) me
                 (chunk_header_slot (chunk_message_header chunk)) []
                 (st := st) []).
            apply opened_slots_preserved_refl. }
          apply opened_slots_preserved_refl.
        }
      }
      apply opened_slots_preserved_refl.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then
            (record_valid_vote_chunks valid_chunk_message
               (bool_decide (now <= slot_deadline (vote_message_slot vote)))
               (vote_message_chunks vote) slot_state0)
          else
            record_vote vote
              (record_valid_vote_chunks valid_chunk_message
                 (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                 (vote_message_chunks vote) slot_state0)).
        destruct (try_fast_metablock
                    (vote_message_slot vote) (mss_votes slot_state))
          as [mb|] eqn:Hfast;
          simpl.
        {
          destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap decrypt_share recover_proposals sign_commit_entries
                 valid_fast_metablock valid_commit_vote valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs] sent].
            simpl.
            apply
              (continue_after_chunk_progress_opened_slots_preserved_from
                 (initial := st) me (vote_message_slot vote) outs
                 (st := put_slot_state
                    (vote_message_slot vote) slot_state' st)
                 sent).
            apply put_slot_state_opened_slots_preserved.
          }
          pose proof
            (@slot_phase_step_opened_slots_preserved
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as Hphase_preserved.
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock me now
               (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          simpl in Hphase_preserved |- *.
          apply
            (continue_after_chunk_progress_opened_slots_preserved_from
               (initial := st) me (vote_message_slot vote) outs_phase
               (st := st_phase) sent_phase).
          eapply opened_slots_preserved_trans.
          { apply put_slot_state_opened_slots_preserved. }
          exact Hphase_preserved.
        }
        pose proof
          (@slot_phase_step_opened_slots_preserved
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as Hphase_preserved.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hphase_preserved |- *.
        apply
          (continue_after_chunk_progress_opened_slots_preserved_from
             (initial := st) me (vote_message_slot vote) outs_phase
             (st := st_phase) sent_phase).
        eapply opened_slots_preserved_trans.
        { apply put_slot_state_opened_slots_preserved. }
        exact Hphase_preserved.
      }
      unfold buffer_message_for_slot.
      apply put_slot_state_opened_slots_preserved.
    }
    {
      destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true)) eqn:Hguard;
        simpl.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_mvba_input
             try_fallback_metablock me now s mb (get_slot_state s st))
          as [[slot_state' outs] sent].
        simpl.
        apply put_slot_state_opened_slots_preserved.
      }
      unfold buffer_message_for_slot.
      apply put_slot_state_opened_slots_preserved.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl.
      {
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|] eqn:Hcert;
          simpl.
        {
          destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true)) eqn:Hcert_valid;
            simpl.
          {
            destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote)
                    (commit_vote_entries vote) commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote)
                       (commit_vote_entries vote) commit_cert)
                    (put_slot_state
                       (commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_retained_finalization_certificate_opened_slots_preserved
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote)
                    (commit_vote_entries vote) commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote)
                       (commit_vote_entries vote) commit_cert)
                    (put_slot_state
                       (commit_vote_slot vote) slot_state st))
                 (st' := recovery_st) (outputs := outputs)
                 (sent := recovery_sent) Hprocess) as Hprocess_preserved.
            change
              (opened_slots_preserved
                 (put_slot_state (commit_vote_slot vote) slot_state st)
                 recovery_st) in Hprocess_preserved.
            eapply opened_slots_preserved_trans.
            { apply put_slot_state_opened_slots_preserved. }
            exact Hprocess_preserved.
          }
          apply put_slot_state_opened_slots_preserved.
        }
        apply put_slot_state_opened_slots_preserved.
      }
      unfold buffer_message_for_slot.
      apply put_slot_state_opened_slots_preserved.
    }
    {
      destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
          simpl.
      {
        destruct (active_participating s st) eqn:Hactive; simpl.
        {
          destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate
               (RetainedFastCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFastCommitCertificate s entries cert) st))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_opened_slots_preserved
               (RetainedFastCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFastCommitCertificate s entries cert) st)
               (st' := recovery_st) (outputs := outputs)
               (sent := recovery_sent) Hprocess) as Hprocess_preserved.
          change (opened_slots_preserved st recovery_st)
            in Hprocess_preserved.
          exact Hprocess_preserved.
        }
        unfold opened_slots_preserved.
        intros slot_no Hopened.
        exact Hopened.
      }
      apply opened_slots_preserved_refl.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        pose proof
          (@slot_phase_step_opened_slots_preserved
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (fallback_vote_slot vote)
             (put_slot_state
                (fallback_vote_slot vote)
                (record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st))
                st))
          as Hphase_preserved.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (fallback_vote_slot vote)
             (put_slot_state
                (fallback_vote_slot vote)
                (record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st))
                st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hphase_preserved |- *.
        eapply opened_slots_preserved_trans.
        {
          apply put_slot_state_opened_slots_preserved.
        }
        exact Hphase_preserved.
      }
      unfold buffer_message_for_slot.
      apply put_slot_state_opened_slots_preserved.
    }
    { destruct
        (bool_decide
           (validator_member
              validators (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true));
        simpl.
      { set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st)).
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state)) as [fallback_cert|];
          simpl.
        { destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert);
            simpl.
          { destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_retained_finalization_certificate_opened_slots_preserved
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st))
                 (st' := recovery_st) (outputs := outputs)
                 (sent := recovery_sent) Hprocess) as Hprocess_preserved.
            change
              (opened_slots_preserved
                 (put_slot_state
                    (fallback_commit_vote_slot vote) slot_state st)
                 recovery_st) in Hprocess_preserved.
            eapply opened_slots_preserved_trans.
            { apply put_slot_state_opened_slots_preserved. }
            exact Hprocess_preserved. }
          apply put_slot_state_opened_slots_preserved. }
        apply put_slot_state_opened_slots_preserved. }
      unfold buffer_message_for_slot.
      apply put_slot_state_opened_slots_preserved. }
    { destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries valid_commit_vote
              s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false));
          simpl.
      { destruct (active_participating s st) eqn:Hactive; simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_opened_slots_preserved
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st)
               (st' := recovery_st) (outputs := outputs)
               (sent := recovery_sent) Hprocess) as Hprocess_preserved.
          change (opened_slots_preserved st recovery_st)
            in Hprocess_preserved.
          exact Hprocess_preserved. }
        unfold opened_slots_preserved.
        intros slot_no Hopened.
        exact Hopened. }
      apply opened_slots_preserved_refl. }
    { destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate retained chunks = true /\
            slot_finalized (retained_finalization_slot retained) st = false /\
            slot_skipped (retained_finalization_slot retained) st = false));
        simpl.
      { destruct
          (active_participating (retained_finalization_slot retained) st);
          simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st)))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_opened_slots_preserved
               retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st))
               (st' := recovery_st) (outputs := outputs)
               (sent := recovery_sent) Hprocess) as Hprocess_preserved.
          change (opened_slots_preserved st recovery_st)
            in Hprocess_preserved.
          exact Hprocess_preserved. }
        change
          (opened_slots_preserved st
             (put_slot_state
                (retained_finalization_slot retained)
                (record_valid_vote_chunks valid_chunk_message false chunks
                   (get_slot_state (retained_finalization_slot retained) st))
                st)).
        apply put_slot_state_opened_slots_preserved. }
      apply opened_slots_preserved_refl. }
    apply opened_slots_preserved_refl.
  Qed.

  Lemma honest_net_handler_skipped_slots_preserved
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st : McpLocalStateT) :
    let '(_, st', _) :=
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote
        valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input try_fast_metablock
        try_fast_commit_certificate try_fallback_metablock
        now me src msg st in
    skipped_slots_preserved st st'.
  Proof.
    unfold honest_net_handler.
    pose proof (effective_received_message_ordinary src msg)
      as Heffective_ordinary.
    destruct (effective_received_message src msg)
      as [effective_src effective_msg].
    destruct effective_msg as
      [chunk|vote|s mb|vote|s entries cert|vote|vote|s entries cert
      |retained chunks|s mb cert|replay_src replay_msg];
      simpl in Heffective_ordinary; try contradiction;
      simpl.
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid; simpl.
      {
        destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl.
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_skipped_slots_preserved_from
                 (initial := st) me
                 (chunk_header_slot (chunk_message_header chunk)) []
                 (st := put_slot_state
                    (chunk_header_slot (chunk_message_header chunk))
                    (record_chunk
                       (bool_decide
                          (now <=
                           slot_deadline
                             (chunk_header_slot (chunk_message_header chunk))))
                       chunk
                       (get_slot_state
                          (chunk_header_slot (chunk_message_header chunk)) st))
                    st) []).
            apply put_slot_state_skipped_slots_preserved. }
          apply put_slot_state_skipped_slots_preserved.
        }
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_skipped_slots_preserved_from
                 (initial := st) me
                 (chunk_header_slot (chunk_message_header chunk)) []
                 (st := st) []).
            apply skipped_slots_preserved_refl. }
          apply skipped_slots_preserved_refl.
        }
      }
      apply skipped_slots_preserved_refl.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then
            (record_valid_vote_chunks valid_chunk_message
               (bool_decide (now <= slot_deadline (vote_message_slot vote)))
               (vote_message_chunks vote) slot_state0)
          else
            record_vote vote
              (record_valid_vote_chunks valid_chunk_message
                 (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                 (vote_message_chunks vote) slot_state0)).
        destruct (try_fast_metablock
                    (vote_message_slot vote) (mss_votes slot_state))
          as [mb|] eqn:Hfast;
          simpl.
        {
          destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap decrypt_share recover_proposals sign_commit_entries
                 valid_fast_metablock valid_commit_vote valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs] sent].
            simpl.
            apply
              (continue_after_chunk_progress_skipped_slots_preserved_from
                 (initial := st) me (vote_message_slot vote) outs
                 (st := put_slot_state
                    (vote_message_slot vote) slot_state' st)
                 sent).
            apply put_slot_state_skipped_slots_preserved.
          }
          pose proof
            (@slot_phase_step_skipped_slots_preserved
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as Hphase_preserved.
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock me now
               (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          simpl in Hphase_preserved |- *.
          apply
            (continue_after_chunk_progress_skipped_slots_preserved_from
               (initial := st) me (vote_message_slot vote) outs_phase
               (st := st_phase) sent_phase).
          eapply skipped_slots_preserved_trans.
          { apply put_slot_state_skipped_slots_preserved. }
          exact Hphase_preserved.
        }
        pose proof
          (@slot_phase_step_skipped_slots_preserved
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as Hphase_preserved.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hphase_preserved |- *.
        apply
          (continue_after_chunk_progress_skipped_slots_preserved_from
             (initial := st) me (vote_message_slot vote) outs_phase
             (st := st_phase) sent_phase).
        eapply skipped_slots_preserved_trans.
        { apply put_slot_state_skipped_slots_preserved. }
        exact Hphase_preserved.
      }
      unfold buffer_message_for_slot.
      apply put_slot_state_skipped_slots_preserved.
    }
    {
      destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true)) eqn:Hguard;
        simpl.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_mvba_input
             try_fallback_metablock me now s mb (get_slot_state s st))
          as [[slot_state' outs] sent].
        simpl.
        apply put_slot_state_skipped_slots_preserved.
      }
      unfold buffer_message_for_slot.
      apply put_slot_state_skipped_slots_preserved.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl.
      {
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|] eqn:Hcert;
          simpl.
        {
          destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true)) eqn:Hcert_valid;
            simpl.
          {
            destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote)
                    (commit_vote_entries vote) commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote)
                       (commit_vote_entries vote) commit_cert)
                    (put_slot_state
                       (commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_retained_finalization_certificate_skipped_slots_preserved
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote)
                    (commit_vote_entries vote) commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote)
                       (commit_vote_entries vote) commit_cert)
                    (put_slot_state
                       (commit_vote_slot vote) slot_state st))
                 (st' := recovery_st) (outputs := outputs)
                 (sent := recovery_sent) Hprocess) as Hprocess_preserved.
            change
              (skipped_slots_preserved
                 (put_slot_state (commit_vote_slot vote) slot_state st)
                 recovery_st) in Hprocess_preserved.
            eapply skipped_slots_preserved_trans.
            { apply put_slot_state_skipped_slots_preserved. }
            exact Hprocess_preserved.
          }
          apply put_slot_state_skipped_slots_preserved.
        }
        apply put_slot_state_skipped_slots_preserved.
      }
      unfold buffer_message_for_slot.
      apply put_slot_state_skipped_slots_preserved.
    }
    {
      destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
          simpl.
      {
        destruct (active_participating s st) eqn:Hactive; simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate
               (RetainedFastCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFastCommitCertificate s entries cert) st))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_skipped_slots_preserved
               (RetainedFastCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFastCommitCertificate s entries cert) st)
               (st' := recovery_st) (outputs := outputs)
               (sent := recovery_sent) Hprocess) as Hprocess_preserved.
          change (skipped_slots_preserved st recovery_st)
            in Hprocess_preserved.
          exact Hprocess_preserved. }
        unfold skipped_slots_preserved.
        intros slot_no Hskipped.
        exact Hskipped.
      }
      apply skipped_slots_preserved_refl.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        pose proof
          (@slot_phase_step_skipped_slots_preserved
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (fallback_vote_slot vote)
             (put_slot_state
                (fallback_vote_slot vote)
                (record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st))
                st))
          as Hphase_preserved.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (fallback_vote_slot vote)
             (put_slot_state
                (fallback_vote_slot vote)
                (record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st))
                st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hphase_preserved |- *.
        eapply skipped_slots_preserved_trans.
        {
          apply put_slot_state_skipped_slots_preserved.
        }
        exact Hphase_preserved.
      }
      unfold buffer_message_for_slot.
      apply put_slot_state_skipped_slots_preserved.
    }
    { destruct
        (bool_decide
           (validator_member
              validators (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true));
        simpl.
      { set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st)).
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state)) as [fallback_cert|];
          simpl.
        { destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert);
            simpl.
          { destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_retained_finalization_certificate_skipped_slots_preserved
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st))
                 (st' := recovery_st) (outputs := outputs)
                 (sent := recovery_sent) Hprocess) as Hprocess_preserved.
            change
              (skipped_slots_preserved
                 (put_slot_state
                    (fallback_commit_vote_slot vote) slot_state st)
                 recovery_st) in Hprocess_preserved.
            eapply skipped_slots_preserved_trans.
            { apply put_slot_state_skipped_slots_preserved. }
            exact Hprocess_preserved. }
          apply put_slot_state_skipped_slots_preserved. }
        apply put_slot_state_skipped_slots_preserved. }
      unfold buffer_message_for_slot.
      apply put_slot_state_skipped_slots_preserved. }
    { destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries valid_commit_vote
              s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false));
          simpl.
      { destruct (active_participating s st) eqn:Hactive; simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_skipped_slots_preserved
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st)
               (st' := recovery_st) (outputs := outputs)
               (sent := recovery_sent) Hprocess) as Hprocess_preserved.
          change (skipped_slots_preserved st recovery_st)
            in Hprocess_preserved.
          exact Hprocess_preserved. }
        unfold skipped_slots_preserved.
        intros slot_no Hskipped.
        exact Hskipped. }
      apply skipped_slots_preserved_refl. }
    { destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate retained chunks = true /\
            slot_finalized (retained_finalization_slot retained) st = false /\
            slot_skipped (retained_finalization_slot retained) st = false));
        simpl.
      { destruct
          (active_participating (retained_finalization_slot retained) st);
          simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st)))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_skipped_slots_preserved
               retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st))
               (st' := recovery_st) (outputs := outputs)
               (sent := recovery_sent) Hprocess) as Hprocess_preserved.
          change (skipped_slots_preserved st recovery_st)
            in Hprocess_preserved.
          exact Hprocess_preserved. }
        change
          (skipped_slots_preserved st
             (put_slot_state
                (retained_finalization_slot retained)
                (record_valid_vote_chunks valid_chunk_message false chunks
                   (get_slot_state (retained_finalization_slot retained) st))
                st)).
        apply put_slot_state_skipped_slots_preserved. }
      apply skipped_slots_preserved_refl. }
    apply skipped_slots_preserved_refl.
  Qed.

  Lemma emit_finalization_outputs_exact_opened_slots_source_nil
      (s : SlotT) (pv : ProposalVectorT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT) :
    @emit_finalization_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      s pv st = (outputs, st') ->
    exact_opened_slots_source st [] st'.
  Proof.
    unfold emit_finalization_outputs, exact_opened_slots_source.
    intros Hhandler opened Hopened.
    inversion Hhandler; subst; clear Hhandler.
    left. exact Hopened.
  Qed.

  Lemma finalize_retained_certificate_exact_opened_slots_source_nil
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @finalize_retained_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ validators recover_proposals fast_certificate_shares cert st = (outputs, st', sent) ->
    exact_opened_slots_source st [] st'.
  Proof.
    unfold finalize_retained_certificate.
    lazymatch goal with
    | |- context [recover_proposals ?s ?entries ?chunks ?shares] =>
        destruct (recover_proposals s entries chunks shares) as [vector|]
    end.
    2: { intros Hhandler; inversion Hhandler; subst;
         intros slot_no Hslot; left; exact Hslot. }
    destruct
      (emit_finalization_outputs
         (retained_finalization_slot cert)
         vector st)
      as [outputs0 st0] eqn:Hemit.
    simpl. intros Hhandler. inversion Hhandler; subst; clear Hhandler.
    eapply exact_opened_slots_source_trans_nil_left.
    { eapply emit_finalization_outputs_exact_opened_slots_source_nil; eauto. }
    unfold update_slot_state.
    apply put_slot_state_exact_opened_slots_source.
  Qed.

  Lemma process_retained_finalization_certificate_exact_opened_slots_source_nil
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @process_retained_finalization_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      cert st = (outputs, st', sent) ->
    exact_opened_slots_source st [] st'.
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st).
    { eapply finalize_retained_certificate_exact_opened_slots_source_nil. }
    intros Hhandler. inversion Hhandler; subst.
    intros opened Hopened. left. exact Hopened.
  Qed.

  Lemma retry_retained_finalization_exact_opened_slots_source_nil
      (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @retry_retained_finalization
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      s st = (outputs, st', sent) ->
    exact_opened_slots_source st [] st'.
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    { intros Hhandler. inversion Hhandler; subst.
      intros opened Hopened. left. exact Hopened. }
    destruct (slot_skipped s st); simpl.
    { intros Hhandler. inversion Hhandler; subst.
      intros opened Hopened. left. exact Hopened. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|]; simpl.
    { destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate cert st).
      { eapply finalize_retained_certificate_exact_opened_slots_source_nil. }
      intros Hhandler. inversion Hhandler; subst.
      intros opened Hopened. left. exact Hopened. }
    intros Hhandler. inversion Hhandler; subst.
    intros opened Hopened. left. exact Hopened.
  Qed.

  Lemma continue_after_chunk_progress_exact_opened_slots_source
      (initial : McpLocalStateT) (me : Validator) (s : SlotT)
      (outputs : list McpOutputT) (st : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) :
    exact_opened_slots_source initial outputs st ->
    let '(outputs', st', _) :=
      @continue_after_chunk_progress
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate
        me s (outputs, st, sent) in
    exact_opened_slots_source initial outputs' st'.
  Proof.
    intros Hbase.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state fallback_sent].
    set (st1 := put_slot_state s slot_state st).
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s st1)
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    simpl.
    pose proof
      (retry_retained_finalization_exact_opened_slots_source_nil
         s st1 (st' := recovery_st)
         (outputs := recovery_outputs) (sent := recovery_sent) Hretry)
      as Hrecovery.
    unfold exact_opened_slots_source in *.
    intros opened Hopened.
    destruct (Hrecovery opened Hopened) as [Hbefore_retry | Hnone].
    2: { simpl in Hnone. contradiction. }
    subst st1.
    pose proof
      (put_slot_state_exact_opened_slots_source
         s slot_state st opened Hbefore_retry)
      as [Hbefore_put | Hnone].
    2: { simpl in Hnone. contradiction. }
    destruct (Hbase opened Hbefore_put) as [Hinitial | Hbase_out].
    { left. exact Hinitial. }
    right. apply in_or_app. left. exact Hbase_out.
  Qed.

  Lemma honest_net_handler_exact_opened_slots_source
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st : McpLocalStateT) :
    let '(outs, st', _) :=
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote
        valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input try_fast_metablock
        try_fast_commit_certificate try_fallback_metablock
        now me src msg st in
    exact_opened_slots_source st outs st'.
  Proof.
    unfold honest_net_handler.
    pose proof (effective_received_message_ordinary src msg)
      as Heffective_ordinary.
    destruct (effective_received_message src msg)
      as [effective_src effective_msg].
    destruct effective_msg as
      [chunk|vote|s mb|vote|s entries cert|vote|vote|s entries cert
      |retained chunks|s mb cert|replay_src replay_msg];
      simpl in Heffective_ordinary; try contradiction;
      simpl.
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid; simpl.
      {
        destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl.
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_exact_opened_slots_source
                 (initial := st) me
                 (chunk_header_slot (chunk_message_header chunk)) []
                 (outputs := [])
                 (st := put_slot_state
                    (chunk_header_slot (chunk_message_header chunk))
                    (record_chunk
                       (bool_decide
                          (now <=
                           slot_deadline
                             (chunk_header_slot (chunk_message_header chunk))))
                       chunk
                       (get_slot_state
                          (chunk_header_slot (chunk_message_header chunk)) st))
                    st)).
            apply put_slot_state_exact_opened_slots_source. }
          apply put_slot_state_exact_opened_slots_source.
        }
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_exact_opened_slots_source
                 (initial := st) me
                 (chunk_header_slot (chunk_message_header chunk)) []
                 (outputs := []) (st := st)).
            intros opened Hopened; left; exact Hopened. }
          intros opened Hopened; left; exact Hopened.
        }
      }
      intros opened Hopened; left; exact Hopened.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then
            (record_valid_vote_chunks valid_chunk_message
               (bool_decide (now <= slot_deadline (vote_message_slot vote)))
               (vote_message_chunks vote) slot_state0)
          else
            record_vote vote
              (record_valid_vote_chunks valid_chunk_message
                 (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                 (vote_message_chunks vote) slot_state0)).
        destruct (try_fast_metablock
                    (vote_message_slot vote) (mss_votes slot_state))
          as [mb|] eqn:Hfast;
          simpl.
        {
          destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap decrypt_share recover_proposals sign_commit_entries
                 valid_fast_metablock valid_commit_vote valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs] sent].
            simpl.
            apply
              (continue_after_chunk_progress_exact_opened_slots_source
                 (initial := st) me (vote_message_slot vote) sent
                 (outputs := outs)
                 (st := put_slot_state
                    (vote_message_slot vote) slot_state' st)).
            apply exact_opened_slots_source_weaken_outputs.
            apply put_slot_state_exact_opened_slots_source.
          }
          pose proof
            (@slot_phase_step_exact_opened_slots_source
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as Hphase_source.
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock me now
               (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          simpl in Hphase_source |- *.
          apply
            (continue_after_chunk_progress_exact_opened_slots_source
               (initial := st) me (vote_message_slot vote) sent_phase
               (outputs := outs_phase) (st := st_phase)).
          eapply exact_opened_slots_source_trans_nil_left.
          { apply put_slot_state_exact_opened_slots_source. }
          exact Hphase_source.
        }
        pose proof
          (@slot_phase_step_exact_opened_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as Hphase_source.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hphase_source |- *.
        apply
          (continue_after_chunk_progress_exact_opened_slots_source
             (initial := st) me (vote_message_slot vote) sent_phase
             (outputs := outs_phase) (st := st_phase)).
        eapply exact_opened_slots_source_trans_nil_left.
        { apply put_slot_state_exact_opened_slots_source. }
        exact Hphase_source.
      }
      intros opened Hopened; left; exact Hopened.
    }
    {
      destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true)) eqn:Hguard;
        simpl.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_mvba_input
             try_fallback_metablock me now s mb (get_slot_state s st))
          as [[slot_state' outs] sent].
        simpl.
        apply exact_opened_slots_source_weaken_outputs.
        apply put_slot_state_exact_opened_slots_source.
      }
      intros opened Hopened; left; exact Hopened.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl.
      {
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|] eqn:Hcert;
          simpl.
        {
          destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true)) eqn:Hcert_valid;
            simpl.
          {
            destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote)
                    (commit_vote_entries vote) commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote)
                       (commit_vote_entries vote) commit_cert)
                    (put_slot_state
                       (commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_retained_finalization_certificate_exact_opened_slots_source_nil
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote)
                    (commit_vote_entries vote) commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote)
                       (commit_vote_entries vote) commit_cert)
                    (put_slot_state
                       (commit_vote_slot vote) slot_state st))
                 (st' := recovery_st) (outputs := outputs)
                 (sent := recovery_sent) Hprocess) as Hprocess_source.
            change
              (exact_opened_slots_source
                 (put_slot_state (commit_vote_slot vote) slot_state st)
                 [] recovery_st) in Hprocess_source.
            eapply exact_opened_slots_source_trans_nil_left.
            { apply put_slot_state_exact_opened_slots_source. }
            apply exact_opened_slots_source_weaken_outputs.
            exact Hprocess_source.
          }
          intros opened Hopened; left; exact Hopened.
        }
        intros opened Hopened; left; exact Hopened.
      }
      intros opened Hopened; left; exact Hopened.
    }
    {
      destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
          simpl.
      {
        destruct (active_participating s st) eqn:Hactive; simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate
               (RetainedFastCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFastCommitCertificate s entries cert) st))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_exact_opened_slots_source_nil
               (RetainedFastCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFastCommitCertificate s entries cert) st)
               (st' := recovery_st) (outputs := outputs)
               (sent := recovery_sent) Hprocess) as Hprocess_source.
          change (exact_opened_slots_source st [] recovery_st)
            in Hprocess_source.
          apply exact_opened_slots_source_weaken_outputs.
          exact Hprocess_source. }
        intros opened Hopened. left. exact Hopened.
      }
      intros opened Hopened; left; exact Hopened.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        pose proof
          (@slot_phase_step_exact_opened_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (fallback_vote_slot vote)
             (put_slot_state
                (fallback_vote_slot vote)
                (record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st))
                st))
          as Hphase_source.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (fallback_vote_slot vote)
             (put_slot_state
                (fallback_vote_slot vote)
                (record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st))
                st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hphase_source |- *.
        eapply exact_opened_slots_source_trans_nil_left.
        {
          apply put_slot_state_exact_opened_slots_source.
        }
        exact Hphase_source.
      }
      intros opened Hopened; left; exact Hopened.
    }
    { destruct
        (bool_decide
           (validator_member
              validators (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true));
        simpl.
      { set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st)).
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state)) as [fallback_cert|];
          simpl.
        { destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert);
            simpl.
          { destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_retained_finalization_certificate_exact_opened_slots_source_nil
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st))
                 (st' := recovery_st) (outputs := outputs)
                 (sent := recovery_sent) Hprocess) as Hprocess_source.
            change
              (exact_opened_slots_source
                 (put_slot_state
                    (fallback_commit_vote_slot vote) slot_state st)
                 [] recovery_st) in Hprocess_source.
            eapply exact_opened_slots_source_trans_nil_left.
            { apply put_slot_state_exact_opened_slots_source. }
            apply exact_opened_slots_source_weaken_outputs.
            exact Hprocess_source. }
          apply put_slot_state_exact_opened_slots_source. }
        apply put_slot_state_exact_opened_slots_source. }
      intros opened Hopened; left; exact Hopened. }
    { destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries valid_commit_vote
              s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false));
          simpl.
      { destruct (active_participating s st) eqn:Hactive; simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_exact_opened_slots_source_nil
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st)
               (st' := recovery_st) (outputs := outputs)
               (sent := recovery_sent) Hprocess) as Hprocess_source.
          change (exact_opened_slots_source st [] recovery_st)
            in Hprocess_source.
          apply exact_opened_slots_source_weaken_outputs.
          exact Hprocess_source. }
        intros opened Hopened. left. exact Hopened. }
      intros opened Hopened; left; exact Hopened. }
    { destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate retained chunks = true /\
            slot_finalized (retained_finalization_slot retained) st = false /\
            slot_skipped (retained_finalization_slot retained) st = false));
        simpl.
      { destruct
          (active_participating (retained_finalization_slot retained) st);
          simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st)))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_exact_opened_slots_source_nil
               retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st))
               (st' := recovery_st) (outputs := outputs)
               (sent := recovery_sent) Hprocess) as Hprocess_source.
          change (exact_opened_slots_source st [] recovery_st)
            in Hprocess_source.
          apply exact_opened_slots_source_weaken_outputs.
          exact Hprocess_source. }
        intros opened Hopened; left; exact Hopened. }
      intros opened Hopened; left; exact Hopened. }
    intros opened Hopened; left; exact Hopened.
  Qed.

  Lemma emit_finalization_outputs_skipped_slots_source_nil
      (s : SlotT) (pv : ProposalVectorT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT) :
    @emit_finalization_outputs
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      s pv st = (outputs, st') ->
    skipped_slots_source st [] st'.
  Proof.
    unfold emit_finalization_outputs, skipped_slots_source.
    intros Hhandler slot_no Hskipped.
    inversion Hhandler; subst; clear Hhandler.
    left. exact Hskipped.
  Qed.

  Lemma finalize_retained_certificate_skipped_slots_source_nil
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @finalize_retained_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ validators recover_proposals fast_certificate_shares cert st = (outputs, st', sent) ->
    skipped_slots_source st [] st'.
  Proof.
    unfold finalize_retained_certificate.
    lazymatch goal with
    | |- context [recover_proposals ?s ?entries ?chunks ?shares] =>
        destruct (recover_proposals s entries chunks shares) as [vector|]
    end.
    2: { intros Hhandler; inversion Hhandler; subst;
         intros slot_no Hslot; left; exact Hslot. }
    destruct
      (emit_finalization_outputs
         (retained_finalization_slot cert)
         vector st)
      as [outputs0 st0] eqn:Hemit.
    simpl. intros Hhandler. inversion Hhandler; subst; clear Hhandler.
    eapply skipped_slots_source_nil_update_after.
    eapply emit_finalization_outputs_skipped_slots_source_nil; eauto.
  Qed.

  Lemma process_retained_finalization_certificate_skipped_slots_source_nil
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT) (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @process_retained_finalization_certificate
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      cert st = (outputs, st', sent) ->
    skipped_slots_source st [] st'.
  Proof.
    unfold process_retained_finalization_certificate.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate cert st).
    { eapply finalize_retained_certificate_skipped_slots_source_nil. }
    intros Hhandler. inversion Hhandler; subst.
    intros slot_no Hskipped. left. exact Hskipped.
  Qed.

  Lemma retry_retained_finalization_skipped_slots_source_nil
      (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    @retry_retained_finalization
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      _ _ _ validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      s st = (outputs, st', sent) ->
    skipped_slots_source st [] st'.
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st); simpl.
    { intros Hhandler. inversion Hhandler; subst.
      intros slot_no Hskipped. left. exact Hskipped. }
    destruct (slot_skipped s st); simpl.
    { intros Hhandler. inversion Hhandler; subst.
      intros slot_no Hskipped. left. exact Hskipped. }
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|]; simpl.
    { destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate cert st).
      { eapply finalize_retained_certificate_skipped_slots_source_nil. }
      intros Hhandler. inversion Hhandler; subst.
      intros slot_no Hskipped. left. exact Hskipped. }
    intros Hhandler. inversion Hhandler; subst.
    intros slot_no Hskipped. left. exact Hskipped.
  Qed.

  Lemma continue_after_chunk_progress_skipped_slots_source
      (initial : McpLocalStateT) (me : Validator) (s : SlotT)
      (outputs : list McpOutputT) (st : McpLocalStateT)
      (sent : list (Validator * McpMessageT)) :
    skipped_slots_source initial outputs st ->
    let '(outputs', st', _) :=
      @continue_after_chunk_progress
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
        sign_commit_entries valid_commit_vote valid_fast_commit_certificate
        me s (outputs, st, sent) in
    skipped_slots_source initial outputs' st'.
  Proof.
    intros Hbase.
    unfold continue_after_chunk_progress.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s st))
      as [slot_state fallback_sent].
    set (st1 := put_slot_state s slot_state st).
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s st1)
      as [[recovery_outputs recovery_st] recovery_sent] eqn:Hretry.
    simpl.
    pose proof
      (retry_retained_finalization_skipped_slots_source_nil
         s st1 (st' := recovery_st)
         (outputs := recovery_outputs) (sent := recovery_sent) Hretry)
      as Hrecovery.
    unfold skipped_slots_source in *.
    intros slot_no Hskipped.
    destruct (Hrecovery slot_no Hskipped)
      as [Hbefore_retry | [opened [_ [_ [_ Hnone]]]]].
    2: { simpl in Hnone. contradiction. }
    subst st1.
    pose proof
      (put_slot_state_skipped_slots_source
         s slot_state st slot_no Hbefore_retry)
      as [Hbefore_put | [opened [_ [_ [_ Hnone]]]]].
    2: { simpl in Hnone. contradiction. }
    destruct (Hbase slot_no Hbefore_put) as [Hinitial | Hbase_out].
    { left. exact Hinitial. }
    right.
    destruct Hbase_out as [opened [Hlt [Hnot_open [Hnot_completed Hin]]]].
    exists opened. repeat split; try assumption.
    apply in_or_app. left. exact Hin.
  Qed.

  Lemma honest_net_handler_skipped_slots_source
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st : McpLocalStateT) :
    let '(outs, st', _) :=
      @honest_net_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _ _ _ _ _ _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
        sign_entry sign_fallback_entry sign_fallback_slot
        sign_commit_entries valid_chunk_message valid_vote_message
        valid_fast_metablock valid_commit_vote
        valid_fast_commit_certificate valid_fallback_vote
        valid_mvba_input try_fast_metablock
        try_fast_commit_certificate try_fallback_metablock
        now me src msg st in
    skipped_slots_source st outs st'.
  Proof.
    unfold honest_net_handler.
    pose proof (effective_received_message_ordinary src msg)
      as Heffective_ordinary.
    destruct (effective_received_message src msg)
      as [effective_src effective_msg].
    destruct effective_msg as
      [chunk|vote|s mb|vote|s entries cert|vote|vote|s entries cert
      |retained chunks|s mb cert|replay_src replay_msg];
      simpl in Heffective_ordinary; try contradiction;
      simpl.
    {
      destruct (valid_chunk_message chunk) eqn:Hvalid; simpl.
      {
        destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk)) st)) =
              false)) eqn:Hguard;
          simpl.
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_skipped_slots_source
                 (initial := st) me
                 (chunk_header_slot (chunk_message_header chunk)) []
                 (outputs := [])
                 (st := put_slot_state
                    (chunk_header_slot (chunk_message_header chunk))
                    (record_chunk
                       (bool_decide
                          (now <=
                           slot_deadline
                             (chunk_header_slot (chunk_message_header chunk))))
                       chunk
                       (get_slot_state
                          (chunk_header_slot (chunk_message_header chunk)) st))
                    st)).
            apply put_slot_state_skipped_slots_source. }
          apply put_slot_state_skipped_slots_source.
        }
        {
          destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) st);
            simpl.
          { apply
              (continue_after_chunk_progress_skipped_slots_source
                 (initial := st) me
                 (chunk_header_slot (chunk_message_header chunk)) []
                 (outputs := []) (st := st)).
            intros slot_no Hskipped; left; exact Hskipped. }
          intros slot_no Hskipped; left; exact Hskipped.
        }
      }
      intros slot_no Hskipped; left; exact Hskipped.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        set (slot_state0 := get_slot_state (vote_message_slot vote) st).
        set (slot_state :=
          if vote_seen vote (mss_votes slot_state0)
          then
            (record_valid_vote_chunks valid_chunk_message
               (bool_decide (now <= slot_deadline (vote_message_slot vote)))
               (vote_message_chunks vote) slot_state0)
          else
            record_vote vote
              (record_valid_vote_chunks valid_chunk_message
                 (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                 (vote_message_chunks vote) slot_state0)).
        destruct (try_fast_metablock
                    (vote_message_slot vote) (mss_votes slot_state))
          as [mb|] eqn:Hfast;
          simpl.
        {
          destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) mb = true /\
                valid_fast_metablock mb = true)) eqn:Hfast_valid;
            simpl.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 validators phase_gap decrypt_share recover_proposals sign_commit_entries
                 valid_fast_metablock valid_commit_vote valid_mvba_input
                 try_fallback_metablock me now
                 (vote_message_slot vote) mb slot_state)
              as [[slot_state' outs] sent].
            simpl.
            apply
              (continue_after_chunk_progress_skipped_slots_source
                 (initial := st) me (vote_message_slot vote) sent
                 (outputs := outs)
                 (st := put_slot_state
                    (vote_message_slot vote) slot_state' st)).
            apply skipped_slots_source_weaken_outputs.
            apply put_slot_state_skipped_slots_source.
          }
          pose proof
            (@slot_phase_step_skipped_slots_source_nil
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as Hphase_source.
          destruct
            (slot_phase_step
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock me now
               (vote_message_slot vote)
               (put_slot_state (vote_message_slot vote) slot_state st))
            as [[outs_phase st_phase] sent_phase] eqn:Hphase.
          simpl in Hphase_source |- *.
          apply
            (continue_after_chunk_progress_skipped_slots_source
               (initial := st) me (vote_message_slot vote) sent_phase
               (outputs := outs_phase) (st := st_phase)).
          apply skipped_slots_source_weaken_outputs.
          eapply skipped_slots_source_nil_chain.
          { apply put_slot_state_skipped_slots_source. }
          exact Hphase_source.
        }
        pose proof
          (@slot_phase_step_skipped_slots_source_nil
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as Hphase_source.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (vote_message_slot vote)
             (put_slot_state (vote_message_slot vote) slot_state st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hphase_source |- *.
        apply
          (continue_after_chunk_progress_skipped_slots_source
             (initial := st) me (vote_message_slot vote) sent_phase
             (outputs := outs_phase) (st := st_phase)).
        apply skipped_slots_source_weaken_outputs.
        eapply skipped_slots_source_nil_chain.
        { apply put_slot_state_skipped_slots_source. }
        exact Hphase_source.
      }
      intros slot_no Hskipped; left; exact Hskipped.
    }
    {
      destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s st = true)) eqn:Hguard;
        simpl.
      {
        destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals sign_commit_entries
             valid_fast_metablock valid_commit_vote valid_mvba_input
             try_fallback_metablock me now s mb (get_slot_state s st))
          as [[slot_state' outs] sent].
        simpl.
        apply skipped_slots_source_weaken_outputs.
        apply put_slot_state_skipped_slots_source.
      }
      intros slot_no Hskipped; left; exact Hskipped.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) st = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) st)) = false))
        eqn:Hguard;
        simpl.
      {
        set (slot_state :=
          record_commit_vote vote
            (get_slot_state (commit_vote_slot vote) st)).
        destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes slot_state)) as [commit_cert|] eqn:Hcert;
          simpl.
        {
          destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote) (commit_vote_entries vote)
                  commit_cert = true)) eqn:Hcert_valid;
            simpl.
          {
            destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote)
                    (commit_vote_entries vote) commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote)
                       (commit_vote_entries vote) commit_cert)
                    (put_slot_state
                       (commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_retained_finalization_certificate_skipped_slots_source_nil
                 (RetainedFastCommitCertificate
                    (commit_vote_slot vote)
                    (commit_vote_entries vote) commit_cert)
                 (remember_finalization_certificate
                    (RetainedFastCommitCertificate
                       (commit_vote_slot vote)
                       (commit_vote_entries vote) commit_cert)
                    (put_slot_state
                       (commit_vote_slot vote) slot_state st))
                 (st' := recovery_st) (outputs := outputs)
                 (sent := recovery_sent) Hprocess) as Hprocess_source.
            change
              (skipped_slots_source
                 (put_slot_state (commit_vote_slot vote) slot_state st)
                 [] recovery_st) in Hprocess_source.
            apply skipped_slots_source_weaken_outputs.
            eapply skipped_slots_source_nil_chain
              with
                (mid :=
                  put_slot_state (commit_vote_slot vote) slot_state st).
            {
              exact
                (@put_slot_state_skipped_slots_source
                   Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert _
                   (commit_vote_slot vote) slot_state st).
            }
            exact Hprocess_source.
          }
          intros slot_no Hskipped; left; exact Hskipped.
        }
        intros slot_no Hskipped; left; exact Hskipped.
      }
      intros slot_no Hskipped; left; exact Hskipped.
    }
    {
      destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false)) eqn:Hguard;
          simpl.
      {
        destruct (active_participating s st) eqn:Hactive; simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate
               (RetainedFastCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFastCommitCertificate s entries cert) st))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_skipped_slots_source_nil
               (RetainedFastCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFastCommitCertificate s entries cert) st)
               (st' := recovery_st) (outputs := outputs)
               (sent := recovery_sent) Hprocess) as Hprocess_source.
          change (skipped_slots_source st [] recovery_st) in Hprocess_source.
          apply skipped_slots_source_weaken_outputs.
          exact Hprocess_source. }
        intros slot_no Hskipped; left; exact Hskipped.
      }
      intros slot_no Hskipped; left; exact Hskipped.
    }
    {
      destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) st = true))
        eqn:Hguard;
        simpl.
      {
        pose proof
          (@slot_phase_step_skipped_slots_source_nil
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (fallback_vote_slot vote)
             (put_slot_state
                (fallback_vote_slot vote)
                (record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st))
                st))
          as Hphase_source.
        destruct
          (slot_phase_step
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock me now
             (fallback_vote_slot vote)
             (put_slot_state
                (fallback_vote_slot vote)
                (record_fallback_vote vote (get_slot_state (fallback_vote_slot vote) st))
                st))
          as [[outs_phase st_phase] sent_phase] eqn:Hphase.
        simpl in Hphase_source |- *.
        apply skipped_slots_source_weaken_outputs.
        eapply skipped_slots_source_nil_chain.
        {
          apply put_slot_state_skipped_slots_source.
        }
        exact Hphase_source.
      }
      intros slot_no Hskipped; left; exact Hskipped.
    }
    { destruct
        (bool_decide
           (validator_member
              validators (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating (fallback_commit_vote_slot vote) st = true));
        simpl.
      { set (slot_state :=
          record_fallback_commit_vote vote
            (get_slot_state (fallback_commit_vote_slot vote) st)).
        destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes slot_state)) as [fallback_cert|];
          simpl.
        { destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert);
            simpl.
          { destruct
              (process_retained_finalization_certificate
                 validators recover_proposals fast_certificate_shares sign_fallback_entry
                 sign_commit_entries valid_commit_vote
                 valid_fast_commit_certificate
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st)))
              as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
            simpl.
            pose proof
              (process_retained_finalization_certificate_skipped_slots_source_nil
                 (RetainedFallbackCommitCertificate
                    (fallback_commit_vote_slot vote)
                    (fallback_commit_vote_entries vote) fallback_cert)
                 (remember_finalization_certificate
                    (RetainedFallbackCommitCertificate
                       (fallback_commit_vote_slot vote)
                       (fallback_commit_vote_entries vote) fallback_cert)
                    (put_slot_state
                       (fallback_commit_vote_slot vote) slot_state st))
                 (st' := recovery_st) (outputs := outputs)
                 (sent := recovery_sent) Hprocess) as Hprocess_source.
            change
              (skipped_slots_source
                 (put_slot_state
                    (fallback_commit_vote_slot vote) slot_state st)
                 [] recovery_st) in Hprocess_source.
            apply skipped_slots_source_weaken_outputs.
            eapply skipped_slots_source_nil_chain.
            { apply put_slot_state_skipped_slots_source. }
            exact Hprocess_source. }
          apply put_slot_state_skipped_slots_source. }
        apply put_slot_state_skipped_slots_source. }
      intros slot_no Hskipped; left; exact Hskipped. }
    { destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries valid_commit_vote
              s entries cert = true /\
            slot_finalized s st = false /\
            slot_skipped s st = false));
          simpl.
      { destruct (active_participating s st) eqn:Hactive; simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_skipped_slots_source_nil
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) st)
               (st' := recovery_st) (outputs := outputs)
               (sent := recovery_sent) Hprocess) as Hprocess_source.
          change (skipped_slots_source st [] recovery_st) in Hprocess_source.
          apply skipped_slots_source_weaken_outputs.
          exact Hprocess_source. }
        intros slot_no Hskipped; left; exact Hskipped. }
      intros slot_no Hskipped; left; exact Hskipped. }
    { destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate retained chunks = true /\
            slot_finalized (retained_finalization_slot retained) st = false /\
            slot_skipped (retained_finalization_slot retained) st = false));
        simpl.
      { destruct
          (active_participating (retained_finalization_slot retained) st);
          simpl.
        { destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st)))
            as [[outputs recovery_st] recovery_sent] eqn:Hprocess.
          simpl.
          pose proof
            (process_retained_finalization_certificate_skipped_slots_source_nil
               retained
               (remember_finalization_certificate retained
                  (put_slot_state
                     (retained_finalization_slot retained)
                     (record_valid_vote_chunks valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot retained) st))
                     st))
               (st' := recovery_st) (outputs := outputs)
               (sent := recovery_sent) Hprocess) as Hprocess_source.
          change (skipped_slots_source st [] recovery_st) in Hprocess_source.
          apply skipped_slots_source_weaken_outputs.
          exact Hprocess_source. }
        intros slot_no Hskipped; left; exact Hskipped. }
      intros slot_no Hskipped; left; exact Hskipped. }
    intros slot_no Hskipped; left; exact Hskipped.
  Qed.
End McpNetHandlerProofs.

Section McpStartupHandlerProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert : Type}.

  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.

  Lemma honest_startup_handler_preserves_log
      (me : Validator) (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @honest_startup_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert me st in
    mls_log st' = mls_log st.
  Proof.
    reflexivity.
  Qed.

  Lemma honest_startup_handler_local_state_wf
      (me : Validator) (st : McpLocalStateT) :
    mcp_local_state_wf st ->
    let '(_, st', _, _) :=
      @honest_startup_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert me st in
    mcp_local_state_wf st'.
  Proof.
    exact (fun Hwf => Hwf).
  Qed.

  Lemma honest_startup_handler_local_state_uses_slots
      (slot_ok : Slot Validator -> Prop)
      (me : Validator) (st : McpLocalStateT) :
    mcp_local_state_uses_slots slot_ok st ->
    let '(_, st', _, _) :=
      @honest_startup_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert me st in
    mcp_local_state_uses_slots slot_ok st'.
  Proof.
    exact (fun Huses => Huses).
  Qed.

  Lemma honest_startup_handler_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (me : Validator) (st : McpLocalStateT) :
    mcp_local_state_vectors_satisfy P st ->
    let '(_, st', _, _) :=
      @honest_startup_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert me st in
    mcp_local_state_vectors_satisfy P st'.
  Proof.
    exact (fun Hsatisfy => Hsatisfy).
  Qed.

  Lemma honest_startup_handler_log_resolution_wf
      (me : Validator) (st : McpLocalStateT) :
    mcp_local_state_log_resolution_wf st ->
    let '(_, st', _, _) :=
      @honest_startup_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert me st in
    mcp_local_state_log_resolution_wf st'.
  Proof.
    exact (fun Hresolution => Hresolution).
  Qed.

  Lemma honest_startup_handler_completed_slots_source
      (me : Validator) (st : McpLocalStateT) :
    let '(outs, st', _, _) :=
      @honest_startup_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert me st in
    completed_slots_source st outs st'.
  Proof.
    intros slot_no Hcompleted.
    left.
    exact Hcompleted.
  Qed.

  Lemma honest_startup_handler_opened_slots_source
      (me : Validator) (st : McpLocalStateT) :
    let '(outs, st', _, _) :=
      @honest_startup_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert me st in
    opened_slots_source st outs st'.
  Proof.
    intros slot_no Hopened.
    left.
    exact Hopened.
  Qed.

  Lemma honest_startup_handler_exact_opened_slots_source
      (me : Validator) (st : McpLocalStateT) :
    let '(outs, st', _, _) :=
      @honest_startup_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert me st in
    exact_opened_slots_source st outs st'.
  Proof.
    intros opened Hopened.
    left.
    exact Hopened.
  Qed.

  Lemma honest_startup_handler_completed_slots_preserved
      (me : Validator) (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @honest_startup_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert me st in
    completed_slots_preserved st st'.
  Proof.
    apply completed_slots_preserved_refl.
  Qed.

  Lemma honest_startup_handler_opened_slots_preserved
      (me : Validator) (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @honest_startup_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert me st in
    opened_slots_preserved st st'.
  Proof.
    apply opened_slots_preserved_refl.
  Qed.

  Lemma honest_startup_handler_skipped_slots_preserved
      (me : Validator) (st : McpLocalStateT) :
    let '(_, st', _, _) :=
      @honest_startup_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert me st in
    skipped_slots_preserved st st'.
  Proof.
    apply skipped_slots_preserved_refl.
  Qed.

  Lemma honest_startup_handler_skipped_slots_source
      (me : Validator) (st : McpLocalStateT) :
    let '(outs, st', _, _) :=
      @honest_startup_handler
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert me st in
    skipped_slots_source st outs st'.
  Proof.
    intros slot_no Hskipped.
    left.
    exact Hskipped.
  Qed.
End McpStartupHandlerProofs.

Section McpWrapperExactOpenedProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert ByzantineData : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Chunk}.
  Context `{!EqDecision MerkleProof}.
  Context `{!EqDecision Share}.
  Context `{!EqDecision Sig}.
  Context `{!EqDecision FastCommitCert}.
  Context `{!EqDecision MvbaCert}.

  Let SlotT : Type := Slot Validator.
  Let ProposalT : Type := Proposal Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let CommitVoteRecordT : Type :=
    @CommitVoteRecord Validator Root Share Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let McpInputT : Type :=
    @McpInput Validator Payload Root Sig MvbaCert.
  Let McpTimerT : Type := @McpTimer Validator.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.
  Let McpNodeStateT : Type :=
    @McpNodeState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      ByzantineData.

  Variable validators : list Validator.
  Variable network_delta phase_gap : nat.
  Variable proposal_root : ProposalT -> Root.
  Variable proposal_chunk : ProposalT -> Validator -> Chunk.
  Variable proposal_merkle_proof : ProposalT -> Validator -> MerkleProof.
  Variable fallback_reencoded_chunk :
    SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> Chunk.
  Variable fallback_reencoded_merkle_proof :
    SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> MerkleProof.
  Variable decrypt_share : Validator -> SlotT -> Share.
  Variable recover_proposals :
    SlotT -> list EntryT -> list ChunkMessageT -> list (Validator * Share) ->
    option (ProposalVector Validator Payload).
  Variable fast_certificate_shares : FastCommitCert -> list (Validator * Share).
  Variable fallback_decoded_root :
    Validator -> SlotT -> Validator ->
    list VoteMessageT -> list ChunkMessageT -> option (Root * Sig).
  Variable sign_proposal_root : Validator -> SlotT -> Root -> Sig.
  Variable sign_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_slot : Validator -> SlotT -> Sig.
  Variable sign_commit_entries :
    Validator -> SlotT -> list EntryT -> Sig.
  Variable valid_chunk_message : ChunkMessageT -> bool.
  Variable valid_vote_message : Validator -> VoteMessageT -> bool.
  Variable valid_fast_metablock : MetaBlockT -> bool.
  Variable valid_commit_vote : Validator -> CommitVoteRecordT -> bool.
  Variable valid_fast_commit_certificate :
    SlotT -> list EntryT -> FastCommitCert -> bool.
  Variable valid_fallback_vote : Validator -> FallbackVoteMessageT -> bool.
  Variable valid_mvba_input : MetaBlockT -> bool.
  Variable valid_mvba_certificate : MetaBlockT -> MvbaCert -> bool.
  Variable try_fast_metablock :
    SlotT -> list VoteMessageT -> option MetaBlockT.
  Variable try_fast_commit_certificate :
    SlotT -> list EntryT -> list CommitVoteRecordT ->
    option FastCommitCert.
  Variable try_fallback_metablock :
    SlotT -> list FallbackVoteMessageT -> option MetaBlockT.
  Variable byzantine_net_handler :
    Validator -> Validator -> McpMessageT -> ByzantineData ->
    list McpOutputT * ByzantineData * list (Validator * McpMessageT).
  Variable byzantine_input_handler :
    Validator -> McpInputT -> ByzantineData ->
    list McpOutputT * ByzantineData * list (Validator * McpMessageT).
  Variable byzantine_startup_handler :
    Validator -> ByzantineData ->
    list McpOutputT * ByzantineData * list (Validator * McpMessageT) *
      list (timer_command McpTimerT).
  Variable byzantine_timer_handler :
    Validator -> McpTimerT -> ByzantineData ->
    list McpOutputT * ByzantineData * list (Validator * McpMessageT) *
      list (timer_command McpTimerT).

  Lemma mcp_input_handler_honest_exact_opened_slots_source
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    mcp_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    exact_opened_slots_source st outs st'.
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    eapply honest_input_handler_exact_opened_slots_source.
    exact Hhonest.
  Qed.

  Lemma mcp_net_handler_honest_exact_opened_slots_source
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    mcp_net_handler
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
      fallback_decoded_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_chunk_message
      valid_vote_message valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote valid_mvba_input
      try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      byzantine_net_handler now me src msg (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    exact_opened_slots_source st outs st'.
  Proof.
    unfold mcp_net_handler.
    destruct
      (honest_net_handler
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input
      try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_net_handler_exact_opened_slots_source
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ _ _ _
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
         sign_entry sign_fallback_entry sign_fallback_slot
         sign_commit_entries valid_chunk_message valid_vote_message
         valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote
         valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st) as Hsource.
    rewrite Hhonest in Hsource.
    simpl in Hsource.
    exact Hsource.
  Qed.

  Lemma mcp_timer_handler_honest_exact_opened_slots_source
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_timer_handler
      validators network_delta phase_gap proposal_root proposal_chunk
      proposal_merkle_proof fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
       valid_fast_metablock valid_mvba_input
       try_fallback_metablock
      byzantine_timer_handler now me tm (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    exact_opened_slots_source st outs st'.
  Proof.
    unfold mcp_timer_handler.
    destruct
      (honest_timer_handler
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share
         fallback_decoded_root sign_proposal_root sign_entry
         sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input
         try_fallback_metablock now me tm st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_timer_handler_exact_opened_slots_source
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share
         fallback_decoded_root sign_proposal_root sign_entry
         sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input
         try_fallback_metablock
         me now tm st) as Hsource.
    rewrite Hhonest in Hsource.
    simpl in Hsource.
    exact Hsource.
  Qed.

  Lemma mcp_startup_handler_honest_exact_opened_slots_source
      (me : Validator) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_startup_handler
      byzantine_startup_handler me (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    exact_opened_slots_source st outs st'.
  Proof.
    unfold mcp_startup_handler.
    destruct
      (honest_startup_handler me st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_startup_handler_exact_opened_slots_source
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert me st) as Hsource.
    rewrite Hhonest in Hsource.
    simpl in Hsource.
    exact Hsource.
  Qed.
End McpWrapperExactOpenedProofs.

Section McpTimedExactOpenedProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert ByzantineData : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Chunk}.
  Context `{!EqDecision MerkleProof}.
  Context `{!EqDecision Share}.
  Context `{!EqDecision Sig}.
  Context `{!EqDecision FastCommitCert}.
  Context `{!EqDecision MvbaCert}.

  Let SlotT : Type := Slot Validator.
  Let ProposalT : Type := Proposal Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let CommitVoteRecordT : Type :=
    @CommitVoteRecord Validator Root Share Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let McpInputT : Type :=
    @McpInput Validator Payload Root Sig MvbaCert.
  Let McpTimerT : Type := @McpTimer Validator.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.
  Let McpNodeStateT : Type :=
    @McpNodeState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      ByzantineData.

  Variable validators : list Validator.
  Hypothesis validators_all : forall v : Validator, In v validators.
  Hypothesis validators_nodup : List.NoDup validators.
  Variable node_is_honest : Validator -> bool.
  Variable network_delta phase_gap clock_epsilon : nat.
  Variable proposal_root : ProposalT -> Root.
  Variable proposal_chunk : ProposalT -> Validator -> Chunk.
  Variable proposal_merkle_proof : ProposalT -> Validator -> MerkleProof.
  Variable fallback_reencoded_chunk :
    SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> Chunk.
  Variable fallback_reencoded_merkle_proof :
    SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> MerkleProof.
  Variable decrypt_share : Validator -> SlotT -> Share.
  Variable recover_proposals :
    SlotT -> list EntryT ->
    list (@ChunkMessage Validator Root Chunk MerkleProof Sig) ->
    list (Validator * Share) ->
    option ProposalVectorT.
  Variable fast_certificate_shares : FastCommitCert -> list (Validator * Share).
  Variable fallback_decoded_root :
    Validator -> SlotT -> Validator ->
    list VoteMessageT -> list ChunkMessageT -> option (Root * Sig).
  Variable sign_proposal_root : Validator -> SlotT -> Root -> Sig.
  Variable sign_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_slot : Validator -> SlotT -> Sig.
  Variable sign_commit_entries :
    Validator -> SlotT -> list EntryT -> Sig.
  Variable valid_chunk_message : ChunkMessageT -> bool.
  Variable valid_vote_message : Validator -> VoteMessageT -> bool.
  Variable valid_fast_metablock : MetaBlockT -> bool.
  Variable valid_commit_vote : Validator -> CommitVoteRecordT -> bool.
  Variable valid_fast_commit_certificate :
    SlotT -> list EntryT -> FastCommitCert -> bool.
  Variable valid_fallback_vote : Validator -> FallbackVoteMessageT -> bool.
  Variable valid_mvba_input : MetaBlockT -> bool.
  Variable valid_mvba_certificate : MetaBlockT -> MvbaCert -> bool.
  Variable try_fast_metablock :
    SlotT -> list VoteMessageT -> option MetaBlockT.
  Variable try_fast_commit_certificate :
    SlotT -> list EntryT -> list CommitVoteRecordT ->
    option FastCommitCert.
  Variable try_fallback_metablock :
    SlotT -> list FallbackVoteMessageT -> option MetaBlockT.
  Variable byzantine_init : Validator -> ByzantineData.
  Variable byzantine_net_handler :
    Validator -> Validator -> McpMessageT -> ByzantineData ->
    list McpOutputT * ByzantineData * list (Validator * McpMessageT).
  Variable byzantine_input_handler :
    Validator -> McpInputT -> ByzantineData ->
    list McpOutputT * ByzantineData * list (Validator * McpMessageT).
  Variable byzantine_startup_handler :
    Validator -> ByzantineData ->
    list McpOutputT * ByzantineData * list (Validator * McpMessageT) *
      list (timer_command McpTimerT).
  Variable byzantine_timer_handler :
    Validator -> McpTimerT -> ByzantineData ->
    list McpOutputT * ByzantineData * list (Validator * McpMessageT) *
      list (timer_command McpTimerT).
  Variable local_clock : Validator -> GlobalTime -> LocalTime.

  Let McpTimedParamsT : TimedParams :=
    McpTimedParams
      (validators:=validators)
      validators_all validators_nodup node_is_honest network_delta
      phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock.

  Let McpNetworkT : Type := @timed_network McpTimedParamsT.
  Let McpEventT : Type := @timed_event McpTimedParamsT.

  Ltac reduce_mcp_timed_handlers :=
    cbn
      [net_handlers input_handlers input_timer_commands startup_handler
       handle_timer local_time environment_local_time
       timed_protocol_params timed_environment_params
       McpTimedParamsT McpTimedProtocolParams McpTimedEnvironmentParams]
      in *.

  Lemma mcp_timed_step_exact_opened_slots_source_for_node
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (st st' : McpLocalStateT) :
    @timed_step McpTimedParamsT net net' ev ->
    tn_state net v = McpHonestState st ->
    tn_state net' v = McpHonestState st' ->
    forall opened,
      In opened (mls_open_slots st') ->
      In opened (mls_open_slots st) \/
      @event_outputs McpTimedParamsT v (MOutputOpened opened) ev.
  Proof.
    intros Hstep Hstate Hpost opened Hopened.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      reduce_mcp_timed_handlers;
      autorewrite with timed_network_state in *.
	    {
	      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
	      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst.
        pose proof
          (@mcp_net_handler_honest_exact_opened_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             _ _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote
             valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             byzantine_net_handler
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st st'
             outputs sent Hhandler) as Hsource.
        unfold exact_opened_slots_source in Hsource.
        destruct (Hsource opened Hopened) as [Hold | Hout].
        {
          left.
          exact Hold.
        }
        {
          right.
          simpl.
          split; [reflexivity|exact Hout].
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
	        exact Hopened.
	      }
	    }

    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst.
        pose proof
          (@mcp_input_handler_honest_exact_opened_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
             sign_commit_entries valid_commit_vote valid_fast_commit_certificate
             valid_mvba_input valid_mvba_certificate
             byzantine_input_handler
             h inp st st' outputs sent Hhandler) as Hsource.
        unfold exact_opened_slots_source in Hsource.
        destruct (Hsource opened Hopened) as [Hold | Hout].
        {
          left.
          exact Hold.
        }
        {
          right.
          simpl.
          split; [reflexivity|exact Hout].
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
        exact Hopened.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst.
        pose proof
          (@mcp_input_handler_honest_exact_opened_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
             sign_commit_entries valid_commit_vote valid_fast_commit_certificate
             valid_mvba_input valid_mvba_certificate
             byzantine_input_handler
             h inp st st' outputs sent Hhandler) as Hsource.
        unfold exact_opened_slots_source in Hsource.
        destruct (Hsource opened Hopened) as [Hold | Hout].
        {
          left.
          exact Hold.
        }
        {
          right.
          simpl.
          split; [reflexivity|exact Hout].
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
        exact Hopened.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst.
        pose proof
          (@mcp_startup_handler_honest_exact_opened_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             byzantine_startup_handler h st st' outputs sent
             timer_commands Hhandler) as Hsource.
        unfold exact_opened_slots_source in Hsource.
        destruct (Hsource opened Hopened) as [Hold | Hout].
        {
          left.
          exact Hold.
        }
        {
          right.
          simpl.
          split; [reflexivity|exact Hout].
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
        exact Hopened.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst.
        pose proof
          (@mcp_timer_handler_honest_exact_opened_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _
             validators network_delta phase_gap proposal_root proposal_chunk
             proposal_merkle_proof fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_proposal_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock valid_mvba_input try_fallback_metablock
             byzantine_timer_handler
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st st'
             outputs sent timer_commands Hhandler) as Hsource.
        unfold exact_opened_slots_source in Hsource.
        destruct (Hsource opened Hopened) as [Hold | Hout].
        {
          left.
          exact Hold.
        }
        {
          right.
          simpl.
          split; [reflexivity|exact Hout].
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
        exact Hopened.
      }
    }
    all:
      rewrite Hstate in Hpost;
      inversion Hpost; subst st';
      left;
      exact Hopened.
  Qed.

  Lemma mcp_timed_step_honest_state_shape_for_node
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (st : McpLocalStateT) :
    @timed_step McpTimedParamsT net net' ev ->
    tn_state net v = McpHonestState st ->
    exists st',
      tn_state net' v = McpHonestState st'.
  Proof.
    intros Hstep Hstate.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      reduce_mcp_timed_handlers;
      autorewrite with timed_network_state in *.
	    {
	      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
	      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (honest_net_handler
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote
             valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        reflexivity.
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
	        exact Hstate.
	      }
	    }

    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (honest_input_handler
             validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        reflexivity.
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        exact Hstate.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (honest_input_handler
             validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        reflexivity.
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        exact Hstate.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        inversion Hhandler; subst; clear Hhandler.
        exists st.
        reflexivity.
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        exact Hstate.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (honest_timer_handler
             validators network_delta phase_gap proposal_root proposal_chunk
             proposal_merkle_proof fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_proposal_root sign_entry
             sign_fallback_entry sign_fallback_slot
             valid_fast_metablock valid_mvba_input try_fallback_metablock
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        exists st_h.
        reflexivity.
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        exact Hstate.
      }
    }
    all:
      exists st;
      exact Hstate.
  Qed.

  Lemma mcp_timed_step_star_exact_opened_slots_source_for_node
      (net net' : McpNetworkT) (tr : list McpEventT)
      (v : Validator) (st st' : McpLocalStateT) :
    @timed_step_star McpTimedParamsT net net' tr ->
    tn_state net v = McpHonestState st ->
    tn_state net' v = McpHonestState st' ->
    forall opened,
      In opened (mls_open_slots st') ->
      In opened (mls_open_slots st) \/
      exists ev,
        In ev tr /\
        @event_outputs McpTimedParamsT v (MOutputOpened opened) ev.
  Proof.
    intros Hstar.
    revert st st'.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros st0 st3 Hstate0 Hstate3 opened Hopened.
    {
      rewrite Hstate0 in Hstate3.
      inversion Hstate3; subst st3.
      left.
      exact Hopened.
    }
    {
      destruct
        (mcp_timed_step_honest_state_shape_for_node
           (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
           v Hstep Hstate0)
        as [st2 Hstate2].
      destruct (IH st2 st3 Hstate2 Hstate3 opened Hopened)
        as [Hopened_mid | [ev_done [Hin_done Hout_done]]].
      {
        destruct
          (mcp_timed_step_exact_opened_slots_source_for_node
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) (st':=st2)
             v Hstep Hstate0 Hstate2 opened Hopened_mid)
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

  Lemma mcp_active_participating_opened_output_by_network_time
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (s : SlotT) (st : McpLocalStateT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    node_is_honest v = true ->
    tn_state net v = McpHonestState st ->
    active_participating s st = true ->
    exists ev,
      In ev tr /\
      te_time ev <= tn_time net /\
      @event_outputs McpTimedParamsT v (MOutputOpened s) ev.
  Proof.
    intros Hexec Hhonest Hstate Hactive.
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    pose proof (active_participating_opened s st Hactive) as Hopened.
    destruct
      (@mcp_timed_step_star_exact_opened_slots_source_for_node
         (@timed_init_network McpTimedParamsT) net tr v
         initial_mcp_local_state st
         Hexec Hinit_state Hstate s Hopened)
      as [Hinitial_opened | [ev [Hin Hout]]].
    {
      simpl in Hinitial_opened.
      contradiction.
    }
    exists ev.
    split.
    {
      exact Hin.
    }
    split.
    {
      pose proof
        (@event_time_in_timed_step_star_bounds
           McpTimedParamsT
           (@timed_init_network McpTimedParamsT) net tr ev
           Hexec Hin) as [_ Hupper].
      exact Hupper.
    }
    {
      exact Hout.
    }
  Qed.
End McpTimedExactOpenedProofs.

(** ** Concrete certificate facts *)

Section McpConcreteCertificateProofs.
  Context {Validator Root Share Sig : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Share}.
  Context `{!EqDecision Sig}.

  Let SlotT : Type := @Slot Validator.
  Let EntryT : Type := @Entry Validator Root.
  Let SignedEntryT : Type := @SignedEntry Validator Root Sig.
  Let CommitVoteRecordT : Type := @CommitVoteRecord Validator Root Share Sig.
  Let FallbackPathVoteRecordT : Type :=
    @FallbackPathVoteRecord Validator Sig.
  Let FallbackCommitVoteRecordT : Type :=
    @FallbackCommitVoteRecord Validator Root Share Sig.

  Variable validators : list Validator.
  Variable sign_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_slot : Validator -> SlotT -> Sig.
  Variable sign_commit_entries :
    Validator -> SlotT -> list EntryT -> Sig.
  Variable decrypt_share : Validator -> SlotT -> Share.
  Variable valid_commit_vote : Validator -> CommitVoteRecordT -> bool.

  Lemma validator_member_true_iff (v : Validator) :
    @validator_member Validator _ validators v = true <-> In v validators.
  Proof.
    unfold validator_member.
    rewrite List.existsb_exists.
    split.
    {
      intros [candidate [Hin Heq]].
      apply bool_decide_eq_true_1 in Heq.
      subst candidate.
      exact Hin.
    }
    {
      intros Hin.
      exists v.
      split.
      {
        exact Hin.
      }
      {
        apply bool_decide_eq_true_2.
        reflexivity.
      }
    }
  Qed.

  Lemma fast_commit_voters_unique_nodup
      (cert : list CommitVoteRecordT) :
    fast_commit_voters_unique cert = true ->
    List.NoDup (List.map commit_vote_voter cert).
  Proof.
    induction cert as [|vote rest IH]; simpl.
    {
      constructor.
    }
    {
      intros Hunique.
      apply andb_true_iff in Hunique as [Hhead Hrest].
      constructor.
      {
        intros Hin.
        apply List.in_map_iff in Hin.
        destruct Hin as [other [Hvoter Hin]].
        apply Bool.negb_true_iff in Hhead.
        assert
          (Hexists :
            existsb
              (fun other =>
                 bool_decide
                   (commit_vote_voter vote = commit_vote_voter other))
              rest = true).
        {
          apply List.existsb_exists.
          exists other.
          split.
          {
            exact Hin.
          }
          {
            apply bool_decide_eq_true_2.
            symmetry.
            exact Hvoter.
          }
        }
        rewrite Hexists in Hhead.
        discriminate.
      }
      {
        apply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma fallback_path_voters_unique_nodup
      (cert : list FallbackPathVoteRecordT) :
    fallback_path_voters_unique cert = true ->
    List.NoDup (List.map fallback_path_vote_voter cert).
  Proof.
    induction cert as [|vote rest IH]; simpl.
    {
      constructor.
    }
    {
      intros Hunique.
      apply andb_true_iff in Hunique as [Hhead Hrest].
      constructor.
      {
        intros Hin.
        apply List.in_map_iff in Hin.
        destruct Hin as [other [Hvoter Hin]].
        apply Bool.negb_true_iff in Hhead.
        assert
          (Hexists :
            existsb
              (fun other =>
                 bool_decide
                   (fallback_path_vote_voter vote =
                    fallback_path_vote_voter other))
              rest = true).
        {
          apply List.existsb_exists.
          exists other.
          split.
          {
            exact Hin.
          }
          {
            apply bool_decide_eq_true_2.
            symmetry.
            exact Hvoter.
          }
        }
        rewrite Hexists in Hhead.
        discriminate.
      }
      {
        apply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma fallback_commit_voters_unique_nodup
      (cert : list FallbackCommitVoteRecordT) :
    fallback_commit_voters_unique cert = true ->
    List.NoDup (List.map fallback_commit_vote_voter cert).
  Proof.
    induction cert as [|vote rest IH]; simpl.
    {
      constructor.
    }
    {
      intros Hunique.
      apply andb_true_iff in Hunique as [Hhead Hrest].
      constructor.
      {
        intros Hin.
        apply List.in_map_iff in Hin.
        destruct Hin as [other [Hvoter Hin]].
        apply Bool.negb_true_iff in Hhead.
        assert
          (Hexists :
            existsb
              (fun other =>
                 bool_decide
                   (fallback_commit_vote_voter vote =
                    fallback_commit_vote_voter other))
              rest = true).
        {
          apply List.existsb_exists.
          exists other.
          split.
          {
            exact Hin.
          }
          {
            apply bool_decide_eq_true_2.
            symmetry.
            exact Hvoter.
          }
        }
        rewrite Hexists in Hhead.
        discriminate.
      }
      {
        apply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma signed_entry_voters_unique_nodup
      (cert : list SignedEntryT) :
    signed_entry_voters_unique cert = true ->
    List.NoDup (List.map signed_entry_voter cert).
  Proof.
    induction cert as [|vote rest IH]; simpl.
    {
      constructor.
    }
    {
      intros Hunique.
      apply andb_true_iff in Hunique as [Hhead Hrest].
      constructor.
      {
        intros Hin.
        apply List.in_map_iff in Hin.
        destruct Hin as [other [Hvoter Hin]].
        apply Bool.negb_true_iff in Hhead.
        assert
          (Hexists :
            existsb
              (fun other =>
                 bool_decide
                   (signed_entry_voter vote = signed_entry_voter other))
              rest = true).
        {
          apply List.existsb_exists.
          exists other.
          split.
          {
            exact Hin.
          }
          {
            apply bool_decide_eq_true_2.
            symmetry.
            exact Hvoter.
          }
        }
        rewrite Hexists in Hhead.
        discriminate.
      }
      {
        apply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma fast_commit_certificate_valid_facts
      (s : SlotT) (entries : list EntryT)
      (cert : list CommitVoteRecordT) :
    fast_commit_certificate_valid
      validators sign_commit_entries s entries cert = true ->
    mcp_quorum_size validators <= length cert /\
    List.NoDup (List.map commit_vote_voter cert) /\
    Forall
      (fun vote =>
        In (commit_vote_voter vote) validators /\
        commit_vote_slot vote = s /\
        commit_vote_entries vote = entries /\
        commit_vote_signature vote =
          sign_commit_entries
            (commit_vote_voter vote) s entries)
      cert.
  Proof.
    unfold fast_commit_certificate_valid.
    intros Hvalid.
    apply andb_true_iff in Hvalid as [Hvalid Hall].
    apply andb_true_iff in Hvalid as [Hquorum Hunique].
    split.
    {
      exact (bool_decide_eq_true_1 _ Hquorum).
    }
    split.
    {
      apply fast_commit_voters_unique_nodup.
      exact Hunique.
    }
    apply Forall_forall.
    intros vote Hin.
    apply List.forallb_forall with (x:=vote) in Hall; [|exact Hin].
    apply andb_true_iff in Hall as [Hmember Hmatches].
    unfold fast_commit_vote_matches in Hmatches.
    apply andb_true_iff in Hmatches as [Hmatches Hvote].
    apply andb_true_iff in Hmatches as [Hslot Hentries].
    unfold concrete_valid_commit_vote in Hvote.
    apply bool_decide_eq_true_1 in Hvote.
    destruct Hvote as [_Hvoter Hsignature].
    pose proof (bool_decide_eq_true_1 _ Hslot) as Hslot_eq.
    pose proof (bool_decide_eq_true_1 _ Hentries) as Hentries_eq.
    repeat split.
    {
      apply validator_member_true_iff.
      exact Hmember.
    }
    {
      exact Hslot_eq.
    }
    {
      exact Hentries_eq.
    }
    {
      rewrite <- Hslot_eq, <- Hentries_eq.
      exact Hsignature.
    }
  Qed.

  (** Every accepted transferable fast certificate contains a quorum and the
      canonical share carried by every one of its vote records. *)
  Lemma transferable_fast_commit_certificate_valid_shares
      (s : SlotT) (entries : list EntryT)
      (cert : list CommitVoteRecordT) :
    transferable_fast_commit_certificate_valid
      validators decrypt_share sign_commit_entries s entries cert = true ->
    mcp_quorum_size validators <= length cert /\
    Forall
      (fun vote =>
        commit_vote_share vote =
          decrypt_share
            (commit_vote_voter vote) (commit_vote_slot vote))
      cert.
  Proof.
    unfold transferable_fast_commit_certificate_valid.
    intros Hvalid.
    apply andb_true_iff in Hvalid as [Hcertificate Hshares].
    split.
    {
      pose proof
        (fast_commit_certificate_valid_facts
           s entries cert Hcertificate) as [Hquorum _].
      exact Hquorum.
    }
    apply Forall_forall.
    intros vote Hin.
    apply List.forallb_forall with (x:=vote) in Hshares; [|exact Hin].
    unfold concrete_valid_share_commit_vote in Hshares.
    apply andb_true_iff in Hshares as [_ Hshare].
    exact (bool_decide_eq_true_1 _ Hshare).
  Qed.

  Lemma fallback_path_certificate_valid_facts
      (s : SlotT) (cert : list FallbackPathVoteRecordT) :
    fallback_path_certificate_valid
      validators sign_fallback_slot s cert = true ->
    mcp_quorum_size validators <= length cert /\
    List.NoDup (List.map fallback_path_vote_voter cert) /\
    Forall
      (fun vote =>
        In (fallback_path_vote_voter vote) validators /\
        fallback_path_vote_slot vote = s /\
        fallback_path_vote_signature vote =
          sign_fallback_slot (fallback_path_vote_voter vote) s)
      cert.
  Proof.
    unfold fallback_path_certificate_valid.
    intros Hvalid.
    apply andb_true_iff in Hvalid as [Hvalid Hall].
    apply andb_true_iff in Hvalid as [Hquorum Hunique].
    split.
    {
      exact (bool_decide_eq_true_1 _ Hquorum).
    }
    split.
    {
      apply fallback_path_voters_unique_nodup.
      exact Hunique.
    }
    apply Forall_forall.
    intros vote Hin.
    apply List.forallb_forall with (x:=vote) in Hall; [|exact Hin].
    unfold fallback_path_vote_matches in Hall.
    apply andb_true_iff in Hall as [Hall Hsignature].
    apply andb_true_iff in Hall as [Hmember Hslot].
    repeat split.
    {
      apply validator_member_true_iff.
      exact Hmember.
    }
    {
      exact (bool_decide_eq_true_1 _ Hslot).
    }
    {
      exact (bool_decide_eq_true_1 _ Hsignature).
    }
  Qed.

  Lemma fallback_commit_certificate_valid_facts
      (s : SlotT) (entries : list EntryT)
      (cert : list FallbackCommitVoteRecordT) :
    fallback_commit_certificate_valid
      validators sign_fallback_entry sign_commit_entries valid_commit_vote s entries cert = true ->
    mcp_quorum_size validators <= length cert /\
    List.NoDup (List.map fallback_commit_vote_voter cert) /\
    Forall
      (fun vote =>
        fallback_commit_vote_slot vote = s /\
        fallback_commit_vote_entries vote = entries /\
        fallback_commit_vote_domain_signature vote =
          sign_fallback_entry
            (fallback_commit_vote_voter vote)
            (fallback_commit_marker
               (fallback_commit_vote_voter vote) s) /\
        fallback_commit_vote_entries_signature vote =
          sign_commit_entries
            (fallback_commit_vote_voter vote) s entries)
      cert.
  Proof.
    unfold fallback_commit_certificate_valid.
    intros Hvalid.
    apply andb_true_iff in Hvalid as [Hvalid Hall].
    apply andb_true_iff in Hvalid as [Hquorum Hunique].
    split.
    {
      exact (bool_decide_eq_true_1 _ Hquorum).
    }
    split.
    {
      apply fallback_commit_voters_unique_nodup.
      exact Hunique.
    }
    apply Forall_forall.
    intros vote Hin.
    apply List.forallb_forall with (x:=vote) in Hall; [|exact Hin].
    unfold fallback_commit_vote_matches in Hall.
    apply andb_true_iff in Hall as [Hall Hvote].
    apply andb_true_iff in Hall as [Hslot Hentries].
    unfold valid_fallback_commit_vote in Hvote.
    apply andb_true_iff in Hvote as [Hvote _].
    apply bool_decide_eq_true_1 in Hvote.
    destruct Hvote as [Hvoter [Hfallback Hcommit]].
    pose proof (bool_decide_eq_true_1 _ Hslot) as Hslot_eq.
    pose proof (bool_decide_eq_true_1 _ Hentries) as Hentries_eq.
    repeat split.
    {
      exact Hslot_eq.
    }
    {
      exact Hentries_eq.
    }
    {
      rewrite <- Hslot_eq.
      exact Hfallback.
    }
    {
      rewrite <- Hslot_eq, <- Hentries_eq.
      exact Hcommit.
    }
  Qed.

  (** A valid fallback certificate carries a quorum of commit records accepted
      by the same share-checking verifier used on the fast path. *)
  Lemma fallback_commit_certificate_valid_verified_shares
      (s : SlotT) (entries : list EntryT)
      (cert : list FallbackCommitVoteRecordT) :
    fallback_commit_certificate_valid
      validators sign_fallback_entry sign_commit_entries
      valid_commit_vote s entries cert = true ->
    mcp_quorum_size validators <= length cert /\
    Forall
      (fun vote =>
        valid_commit_vote
          (fallback_commit_vote_voter vote)
          (mkCommitVoteRecord
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_voter vote)
             (fallback_commit_vote_entries vote)
             (fallback_commit_vote_entries_signature vote)
             (fallback_commit_vote_share vote)) = true)
      cert.
  Proof.
    unfold fallback_commit_certificate_valid.
    intros Hvalid.
    apply andb_true_iff in Hvalid as [Hvalid Hall].
    apply andb_true_iff in Hvalid as [Hquorum _].
    split.
    {
      exact (bool_decide_eq_true_1 _ Hquorum).
    }
    apply Forall_forall.
    intros vote Hin.
    apply List.forallb_forall with (x:=vote) in Hall; [|exact Hin].
    unfold fallback_commit_vote_matches in Hall.
    apply andb_true_iff in Hall as [Hall Hvote].
    unfold valid_fallback_commit_vote in Hvote.
    apply andb_true_iff in Hvote as [_ Hshare].
    exact Hshare.
  Qed.

  (** A valid concrete commitment proof itself transports a quorum of valid
      slot-key shares to every receiver of that proof. *)
  Lemma concrete_retained_certificate_valid_carries_share_quorum
      (cert :
        @RetainedFinalizationCertificate
          Validator Root Share Sig (list CommitVoteRecordT)) :
    retained_finalization_certificate_valid
      validators sign_fallback_entry sign_commit_entries
      (concrete_valid_share_commit_vote decrypt_share sign_commit_entries)
      (transferable_fast_commit_certificate_valid
         validators decrypt_share sign_commit_entries)
      cert = true ->
    retained_certificate_carries_share_quorum
      validators decrypt_share (fun votes => votes) cert.
  Proof.
    destruct cert as [s entries votes | s entries votes]; cbn.
    {
      intros Hvalid.
      pose proof
        (transferable_fast_commit_certificate_valid_shares
           s entries votes Hvalid) as [Hquorum Hshares].
      unfold transferable_fast_commit_certificate_valid in Hvalid.
      apply andb_true_iff in Hvalid as [Hcertificate _].
      pose proof
        (fast_commit_certificate_valid_facts
           s entries votes Hcertificate) as [_ [_ Hfacts]].
      split; [exact Hquorum |].
      apply Forall_forall.
      intros vote Hin.
      apply Forall_forall with (x:=vote) in Hshares; [|exact Hin].
      apply Forall_forall with (x:=vote) in Hfacts; [|exact Hin].
      destruct Hfacts as [_ [Hslot _]].
      rewrite Hslot in Hshares.
      exact Hshares.
    }
    {
      intros Hvalid.
      unfold fallback_commit_certificate_valid in Hvalid.
      apply andb_true_iff in Hvalid as [Hvalid Hall].
      apply andb_true_iff in Hvalid as [Hquorum _].
      split.
      {
        exact (bool_decide_eq_true_1 _ Hquorum).
      }
      apply Forall_forall.
      intros vote Hin.
      apply List.forallb_forall with (x:=vote) in Hall; [|exact Hin].
      unfold fallback_commit_vote_matches in Hall.
      apply andb_true_iff in Hall as [Hmatches Hvote].
      apply andb_true_iff in Hmatches as [Hslot _].
      unfold valid_fallback_commit_vote in Hvote.
      apply andb_true_iff in Hvote as [_ Hcommit].
      unfold concrete_valid_share_commit_vote in Hcommit.
      apply andb_true_iff in Hcommit as [_ Hshare].
      apply bool_decide_eq_true_1 in Hslot.
      apply bool_decide_eq_true_1 in Hshare.
      cbn in Hshare.
      rewrite Hslot in Hshare.
      exact Hshare.
    }
  Qed.
End McpConcreteCertificateProofs.
