(**
  Proofs for the active ACS/median Conductor local liveness surface.

  These proofs are intentionally local to [mcp_conductor_acs_protocol.v].
  They show that the functional handlers emit the scheduling and ACS-proposal
  outputs promised by [mcp_conductor_acs_theorem_statements.v], including the
  important reordered case where an ACS decision is buffered before readiness
  later becomes true.

  The full paper-level composition still requires a timed wrapper connecting
  [AcsCOutputScheduleOpen] to actual Chorus [MInputOpenSlot] events and a proof
  that ACS validity/range facts follow from the ACS module.
*)

From Stdlib Require Import Arith Bool List Lia.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_statements.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpConductorAcsTheoremProofs.
  Context {Validator : Type}.
  Context `{!EqDecision Validator}.

  Let EventT : Type := @AcsConductorEvent Validator.
  Let InputT : Type := @AcsConductorInput Validator.
  Let StateT : Type := @AcsConductorState Validator.

  Lemma acs_conductor_execution_from_event_consistent
      (cfg : @AcsConductorConfig Validator)
      (initial_state : StateT) (inputs : list InputT) ev :
    In ev
      (acs_conductor_execution_from cfg initial_state inputs) ->
    exists inp,
      acs_event_input ev = Some inp /\
      acs_conductor_handle_input cfg inp (acs_event_before ev) =
        (acs_event_outputs ev, acs_event_after ev).
  Proof.
    revert initial_state ev.
    induction inputs as [| inp rest IH]; intros initial_state ev Hin.
    {
      simpl in Hin.
      contradiction.
    }
    {
      simpl in Hin.
      destruct
        (acs_conductor_handle_input cfg inp initial_state)
        as [outputs next_state] eqn:Hhandle.
      destruct Hin as [Hev | Hin].
      {
        subst.
        exists inp.
        split.
        {
          reflexivity.
        }
        {
          exact Hhandle.
        }
      }
      {
        apply IH in Hin.
        exact Hin.
      }
    }
  Qed.

  Lemma acs_conductor_execution_event_consistent
      (cfg : @AcsConductorConfig Validator) startup_time inputs ev :
    In ev (acs_conductor_execution cfg startup_time inputs) ->
    acs_event_input ev = None /\
      ev = acs_conductor_startup_event cfg startup_time \/
    exists inp,
      acs_event_input ev = Some inp /\
      acs_conductor_handle_input cfg inp (acs_event_before ev) =
        (acs_event_outputs ev, acs_event_after ev).
  Proof.
    unfold acs_conductor_execution.
    destruct (acs_conductor_startup cfg startup_time) as [outputs st'].
    simpl.
    intros [Hev | Hin].
    {
      subst.
      left.
      split; reflexivity.
    }
    {
      right.
      eapply acs_conductor_execution_from_event_consistent.
      exact Hin.
    }
  Qed.

  Lemma acs_conductor_initial_window_scheduled_holds
      (cfg : @AcsConductorConfig Validator) startup_time inputs :
    acs_conductor_initial_window_scheduled
      cfg (acs_conductor_execution cfg startup_time inputs).
  Proof.
    intros slot_no Hin.
    exists (acs_conductor_schedule_time cfg startup_time slot_no).
    exists (acs_conductor_startup_event cfg startup_time).
    split.
    {
      unfold acs_conductor_execution.
      simpl.
      left.
      reflexivity.
    }
    {
      unfold acs_conductor_event_output.
      unfold acs_conductor_startup_event, acs_conductor_startup.
      simpl.
      change
        (In
          (acs_conductor_schedule_open_output
             cfg startup_time slot_no)
          (List.map
             (acs_conductor_schedule_open_output cfg startup_time)
             (acs_conductor_initial_window_slots cfg))).
      apply in_map.
      exact Hin.
    }
  Qed.

  Lemma acs_conductor_ready_transitions_propose_holds
      (cfg : @AcsConductorConfig Validator) startup_time inputs :
    acs_conductor_ready_transitions_propose
      cfg (acs_conductor_execution cfg startup_time inputs).
  Proof.
    intros ev now slot_no next_window Hin Hinput Hnext Hready Hnot_proposed.
    apply acs_conductor_execution_event_consistent in Hin.
    destruct Hin as [[Hnone _Hstartup] | [inp [Hinp Hhandle]]].
    {
      rewrite Hinput in Hnone.
      discriminate.
    }
    {
      rewrite Hinput in Hinp.
      injection Hinp as Hinp.
      subst inp.
      subst next_window.
      simpl in Hhandle.
      unfold acs_conductor_after_completion in Hhandle.
      set
        (marked :=
          {|
            acs_current_window :=
              acs_current_window (acs_event_before ev);
            acs_scheduled_slots :=
              acs_scheduled_slots (acs_event_before ev);
            acs_completed_slots :=
              acs_conductor_add_slot
                slot_no (acs_completed_slots (acs_event_before ev));
            acs_last_slots :=
              acs_last_slots (acs_event_before ev);
            acs_proposed_windows :=
              acs_proposed_windows (acs_event_before ev);
            acs_pending_decisions :=
              acs_pending_decisions (acs_event_before ev);
          |})
        in *.
      unfold acs_conductor_maybe_propose in Hhandle.
      change
        (acs_conductor_ready cfg marked = true)
        in Hready.
      rewrite Hready in Hhandle.
      change
        (acs_conductor_member
          (S (acs_current_window marked))
          (acs_proposed_windows marked) = false)
        in Hnot_proposed.
      rewrite Hnot_proposed in Hhandle.
      simpl in Hhandle.
      set
        (proposal :=
          @AcsCOutputAcsPropose Validator
            (S (acs_current_window marked))
            (acs_conductor_next_estimate cfg marked now)).
      destruct
        (acs_conductor_maybe_enter_pending
           cfg now
           {|
             acs_current_window :=
               acs_current_window (acs_event_before ev);
             acs_scheduled_slots :=
               acs_scheduled_slots (acs_event_before ev);
             acs_completed_slots :=
               acs_conductor_add_slot
                 slot_no (acs_completed_slots (acs_event_before ev));
             acs_last_slots :=
               acs_last_slots (acs_event_before ev);
             acs_proposed_windows :=
               acs_conductor_add_slot
                 (S (acs_current_window (acs_event_before ev)))
                 (acs_proposed_windows (acs_event_before ev));
             acs_pending_decisions :=
               acs_pending_decisions (acs_event_before ev);
           |})
        as [entry_outputs entered].
      assert
        (Houtputs :
          acs_event_outputs ev = proposal :: entry_outputs).
      {
        inversion Hhandle.
        reflexivity.
      }
      exists (acs_conductor_next_estimate cfg marked now).
      unfold acs_conductor_event_output.
      rewrite Houtputs.
      simpl.
      left.
      unfold proposal.
      reflexivity.
    }
  Qed.

  Lemma acs_conductor_ready_decisions_schedule_window_holds
      (cfg : @AcsConductorConfig Validator) startup_time inputs :
    acs_conductor_ready_decisions_schedule_window
      cfg (acs_conductor_execution cfg startup_time inputs).
  Proof.
    intros ev window pairs now slot_no
      Hin Hinput Hnext Hready HinSlot.
    apply acs_conductor_execution_event_consistent in Hin.
    destruct Hin as [[Hnone _Hstartup] | [inp [Hinp Hhandle]]].
    {
      rewrite Hinput in Hnone.
      discriminate.
    }
    {
      rewrite Hinput in Hinp.
      injection Hinp as Hinp.
      subst inp.
      simpl in Hhandle.
      unfold acs_conductor_after_decision in Hhandle.
      unfold acs_conductor_maybe_enter_decided_window in Hhandle.
      case_bool_decide as Hwindow_eq.
      {
        simpl in Hhandle.
        change
          (acs_conductor_ready
            cfg
            {|
              acs_current_window :=
                acs_current_window (acs_event_before ev);
              acs_scheduled_slots :=
                acs_scheduled_slots (acs_event_before ev);
              acs_completed_slots :=
                acs_completed_slots (acs_event_before ev);
              acs_last_slots :=
                acs_last_slots (acs_event_before ev);
              acs_proposed_windows :=
                acs_proposed_windows (acs_event_before ev);
              acs_pending_decisions :=
                (window, pairs) ::
                acs_pending_decisions (acs_event_before ev);
            |})
          with (acs_conductor_ready cfg (acs_event_before ev))
          in Hhandle.
        rewrite Hready in Hhandle.
        simpl in Hhandle.
        assert
          (Houtputs :
            acs_event_outputs ev =
            acs_conductor_schedule_window_outputs
              cfg now (acs_conductor_decision_first_slot cfg pairs)).
        {
          inversion Hhandle.
          reflexivity.
        }
        exists (acs_conductor_schedule_time cfg now slot_no).
        unfold acs_conductor_event_output.
        rewrite Houtputs.
        unfold acs_conductor_enter_window.
        simpl.
        unfold acs_conductor_schedule_window_outputs.
        change
          (In
            (acs_conductor_schedule_open_output cfg now slot_no)
            (List.map
               (acs_conductor_schedule_open_output cfg now)
               (acs_conductor_window_slots
                  cfg (acs_conductor_decision_first_slot cfg pairs)))).
        apply in_map.
        exact HinSlot.
      }
      {
        exfalso.
        apply Hwindow_eq.
        simpl.
        exact Hnext.
      }
    }
  Qed.

  Lemma acs_conductor_ready_completion_with_pending_decision_schedules_window_holds
      (cfg : @AcsConductorConfig Validator) startup_time inputs :
    acs_conductor_ready_completion_with_pending_decision_schedules_window
      cfg (acs_conductor_execution cfg startup_time inputs).
  Proof.
    intros ev now slot_no next_window pairs scheduled_slot_no
      Hin Hinput Hnext statement_marked Hready Hpending HinSlot.
    subst statement_marked.
    apply acs_conductor_execution_event_consistent in Hin.
    destruct Hin as [[Hnone _Hstartup] | [inp [Hinp Hhandle]]].
    {
      rewrite Hinput in Hnone.
      discriminate.
    }
    {
      rewrite Hinput in Hinp.
      injection Hinp as Hinp.
      subst inp.
      subst next_window.
      simpl in Hhandle.
      unfold acs_conductor_after_completion in Hhandle.
      set
        (marked :=
          {|
            acs_current_window :=
              acs_current_window (acs_event_before ev);
            acs_scheduled_slots :=
              acs_scheduled_slots (acs_event_before ev);
            acs_completed_slots :=
              acs_conductor_add_slot
                slot_no (acs_completed_slots (acs_event_before ev));
            acs_last_slots :=
              acs_last_slots (acs_event_before ev);
            acs_proposed_windows :=
              acs_proposed_windows (acs_event_before ev);
            acs_pending_decisions :=
              acs_pending_decisions (acs_event_before ev);
          |})
        in *.
      change
        (acs_conductor_ready cfg marked = true)
        in Hready.
      change
        (acs_conductor_lookup_decision
          (S (acs_current_window marked))
          (acs_pending_decisions marked) = Some pairs)
        in Hpending.
      assert
        (Hpending_after_proposal :
          acs_conductor_lookup_decision
            (S (acs_current_window (acs_event_before ev)))
            (acs_pending_decisions (acs_event_before ev)) = Some pairs).
      {
        exact Hpending.
      }
      assert
        (Hready_after_proposal :
          acs_conductor_ready
            cfg
            {|
              acs_current_window :=
                acs_current_window (acs_event_before ev);
              acs_scheduled_slots :=
                acs_scheduled_slots (acs_event_before ev);
              acs_completed_slots :=
                acs_conductor_add_slot
                  slot_no (acs_completed_slots (acs_event_before ev));
              acs_last_slots :=
                acs_last_slots (acs_event_before ev);
              acs_proposed_windows :=
                acs_conductor_add_slot
                  (S (acs_current_window (acs_event_before ev)))
                  (acs_proposed_windows (acs_event_before ev));
              acs_pending_decisions :=
                acs_pending_decisions (acs_event_before ev);
            |} = true).
      {
        exact Hready.
      }
      assert
        (Hready_without_proposal :
          acs_conductor_ready
            cfg
            {|
              acs_current_window :=
                acs_current_window (acs_event_before ev);
              acs_scheduled_slots :=
                acs_scheduled_slots (acs_event_before ev);
              acs_completed_slots :=
                acs_conductor_add_slot
                  slot_no (acs_completed_slots (acs_event_before ev));
              acs_last_slots :=
                acs_last_slots (acs_event_before ev);
              acs_proposed_windows :=
                acs_proposed_windows (acs_event_before ev);
              acs_pending_decisions :=
                acs_pending_decisions (acs_event_before ev);
            |} = true).
      {
        exact Hready.
      }
      unfold acs_conductor_maybe_propose in Hhandle.
      destruct
        (acs_conductor_ready cfg marked &&
          negb
            (acs_conductor_member
              (S (acs_current_window marked))
              (acs_proposed_windows marked)))
        eqn:Hpropose_guard.
      {
        simpl in Hhandle.
        set
          (proposal :=
            @AcsCOutputAcsPropose Validator
              (S (acs_current_window marked))
              (acs_conductor_next_estimate cfg marked now)).
        unfold acs_conductor_maybe_enter_pending in Hhandle.
        simpl in Hhandle.
        rewrite Hpending_after_proposal in Hhandle.
        unfold acs_conductor_maybe_enter_decided_window in Hhandle.
        case_bool_decide as Hwindow_eq.
        {
          simpl in Hhandle.
          rewrite Hready_after_proposal in Hhandle.
          simpl in Hhandle.
          assert
            (Houtputs :
              acs_event_outputs ev =
              proposal ::
              acs_conductor_schedule_window_outputs
                cfg now (acs_conductor_decision_first_slot cfg pairs)).
          {
            inversion Hhandle.
            reflexivity.
          }
          exists (acs_conductor_schedule_time cfg now scheduled_slot_no).
          unfold acs_conductor_event_output.
          rewrite Houtputs.
          simpl.
          right.
          unfold acs_conductor_enter_window.
          simpl.
          unfold acs_conductor_schedule_window_outputs.
          change
            (In
              (acs_conductor_schedule_open_output
                 cfg now scheduled_slot_no)
              (List.map
                 (acs_conductor_schedule_open_output cfg now)
                 (acs_conductor_window_slots
                    cfg (acs_conductor_decision_first_slot cfg pairs)))).
          apply in_map.
          exact HinSlot.
        }
        {
          exfalso.
          apply Hwindow_eq.
          simpl.
          reflexivity.
        }
      }
      {
        unfold acs_conductor_maybe_enter_pending in Hhandle.
        rewrite Hpending in Hhandle.
        unfold acs_conductor_maybe_enter_decided_window in Hhandle.
        case_bool_decide as Hwindow_eq.
        {
          simpl in Hhandle.
          rewrite Hready in Hhandle.
          simpl in Hhandle.
          assert
            (Houtputs :
              acs_event_outputs ev =
              acs_conductor_schedule_window_outputs
                cfg now (acs_conductor_decision_first_slot cfg pairs)).
          {
            inversion Hhandle.
            reflexivity.
          }
          exists (acs_conductor_schedule_time cfg now scheduled_slot_no).
          unfold acs_conductor_event_output.
          rewrite Houtputs.
          unfold acs_conductor_enter_window.
          simpl.
          unfold acs_conductor_schedule_window_outputs.
          change
            (In
              (acs_conductor_schedule_open_output
                 cfg now scheduled_slot_no)
              (List.map
                 (acs_conductor_schedule_open_output cfg now)
                 (acs_conductor_window_slots
                    cfg (acs_conductor_decision_first_slot cfg pairs)))).
          apply in_map.
          exact HinSlot.
        }
        {
          exfalso.
          apply Hwindow_eq.
          simpl.
          reflexivity.
        }
      }
    }
  Qed.

  Theorem acs_conductor_liveness_statement_holds :
    @acs_conductor_liveness_statement Validator.
  Proof.
    intros cfg startup_time inputs.
    unfold acs_conductor_liveness_property.
    repeat split.
    {
      apply acs_conductor_initial_window_scheduled_holds.
    }
    {
      apply acs_conductor_ready_transitions_propose_holds.
    }
    {
      apply acs_conductor_ready_decisions_schedule_window_holds.
    }
    {
      apply
        acs_conductor_ready_completion_with_pending_decision_schedules_window_holds.
    }
  Qed.
End McpConductorAcsTheoremProofs.
