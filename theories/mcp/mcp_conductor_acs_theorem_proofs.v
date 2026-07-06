(**
  Proofs for the active ACS/median Conductor local statement surface.

  These proofs are intentionally local to [mcp_conductor_acs_protocol.v].
  They show that schedule requests refer to canonical paper slots, and that
  the functional handlers emit the scheduling and ACS-proposal outputs promised
  by [mcp_conductor_acs_theorem_statements.v], including the important
  reordered case where an ACS decision is buffered before readiness later
  becomes true.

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

  Lemma acs_conductor_range_from_in_bounds first count slot_no :
    In slot_no (acs_conductor_range_from first count) ->
    first <= slot_no /\ slot_no < first + count.
  Proof.
    revert first slot_no.
    induction count as [| count IH]; intros first slot_no Hin.
    {
      simpl in Hin.
      contradiction.
    }
    {
      simpl in Hin.
      destruct Hin as [Heq | Hin].
      {
        subst slot_no.
        lia.
      }
      {
        specialize (IH (S first) slot_no Hin).
        lia.
      }
    }
  Qed.

  Lemma acs_conductor_window_slots_positive
      (cfg : @AcsConductorConfig Validator) first slot_no :
    0 < first ->
    In slot_no (acs_conductor_window_slots cfg first) ->
    0 < slot_no.
  Proof.
    intros Hfirst Hin.
    unfold acs_conductor_window_slots in Hin.
    apply acs_conductor_range_from_in_bounds in Hin.
    lia.
  Qed.

  Lemma acs_conductor_slot_at_in_schedule
      (cfg : @AcsConductorConfig Validator) slot_no :
    acs_conductor_config_wf cfg ->
    0 < slot_no ->
    slot_in_schedule (acs_slot_at cfg) (acs_slot_at cfg slot_no).
  Proof.
    intros Hcfg Hpositive.
    destruct Hcfg as [_ [_ [Hnumbers _Hschedule]]].
    split.
    {
      rewrite Hnumbers by exact Hpositive.
      exact Hpositive.
    }
    {
      rewrite Hnumbers by exact Hpositive.
      reflexivity.
    }
  Qed.

  Lemma acs_conductor_schedule_window_outputs_in
      (cfg : @AcsConductorConfig Validator) now first s not_before :
    In (AcsCOutputScheduleOpen s not_before)
      (acs_conductor_schedule_window_outputs cfg now first) ->
    exists slot_no,
      In slot_no (acs_conductor_window_slots cfg first) /\
      s = acs_slot_at cfg slot_no.
  Proof.
    unfold acs_conductor_schedule_window_outputs.
    intros Hin.
    apply in_map_iff in Hin.
    destruct Hin as [slot_no [Hout Hin]].
    exists slot_no.
    split.
    {
      exact Hin.
    }
    {
      unfold acs_conductor_schedule_open_output in Hout.
      inversion Hout.
      reflexivity.
    }
  Qed.

  Lemma acs_conductor_schedule_window_outputs_canonical
      (cfg : @AcsConductorConfig Validator) now first s not_before :
    acs_conductor_config_wf cfg ->
    0 < first ->
    In (AcsCOutputScheduleOpen s not_before)
      (acs_conductor_schedule_window_outputs cfg now first) ->
    slot_in_schedule (acs_slot_at cfg) s.
  Proof.
    intros Hcfg Hfirst Hin.
    apply acs_conductor_schedule_window_outputs_in in Hin.
    destruct Hin as [slot_no [HinSlot Hs]].
    subst s.
    apply acs_conductor_slot_at_in_schedule.
    {
      exact Hcfg.
    }
    {
      eapply acs_conductor_window_slots_positive.
      {
        exact Hfirst.
      }
      {
        exact HinSlot.
      }
    }
  Qed.

  Definition acs_conductor_pending_decisions_positive
      (cfg : @AcsConductorConfig Validator)
      (st : StateT) : Prop :=
    forall window pairs,
      acs_conductor_lookup_decision
        window (acs_pending_decisions st) = Some pairs ->
      0 < acs_conductor_decision_first_slot cfg pairs.

  Lemma acs_conductor_pending_decisions_empty_positive
      (cfg : @AcsConductorConfig Validator) st :
    acs_pending_decisions st = [] ->
    acs_conductor_pending_decisions_positive cfg st.
  Proof.
    intros Hempty window pairs Hlookup.
    unfold acs_conductor_pending_decisions_positive in *.
    rewrite Hempty in Hlookup.
    simpl in Hlookup.
    discriminate.
  Qed.

  Lemma acs_conductor_maybe_propose_pending
      (cfg : @AcsConductorConfig Validator) now st outputs st' :
    acs_conductor_maybe_propose cfg now st = (outputs, st') ->
    acs_pending_decisions st' = acs_pending_decisions st.
  Proof.
    unfold acs_conductor_maybe_propose.
    destruct
      (acs_conductor_ready cfg st &&
        negb
          (acs_conductor_member
            (S (acs_current_window st)) (acs_proposed_windows st))).
    {
      intro H.
      inversion H.
      reflexivity.
    }
    {
      intro H.
      inversion H.
      reflexivity.
    }
  Qed.

  Lemma acs_conductor_maybe_enter_decided_window_pending
      (cfg : @AcsConductorConfig Validator) now window pairs st outputs st' :
    acs_conductor_maybe_enter_decided_window
      cfg now window pairs st = (outputs, st') ->
    acs_pending_decisions st' = acs_pending_decisions st.
  Proof.
    unfold acs_conductor_maybe_enter_decided_window.
    destruct
      (bool_decide (window = S (acs_current_window st)) &&
        acs_conductor_ready cfg st).
    {
      unfold acs_conductor_enter_window.
      intro H.
      inversion H.
      reflexivity.
    }
    {
      intro H.
      inversion H.
      reflexivity.
    }
  Qed.

  Lemma acs_conductor_maybe_enter_pending_pending
      (cfg : @AcsConductorConfig Validator) now st outputs st' :
    acs_conductor_maybe_enter_pending cfg now st = (outputs, st') ->
    acs_pending_decisions st' = acs_pending_decisions st.
  Proof.
    unfold acs_conductor_maybe_enter_pending.
    destruct
      (acs_conductor_lookup_decision
        (S (acs_current_window st)) (acs_pending_decisions st))
      as [pairs |] eqn:Hlookup.
    {
      apply acs_conductor_maybe_enter_decided_window_pending.
    }
    {
      intro H.
      inversion H.
      reflexivity.
    }
  Qed.

  Lemma acs_conductor_after_completion_pending_positive
      (cfg : @AcsConductorConfig Validator) slot_no now st outputs st' :
    acs_conductor_pending_decisions_positive cfg st ->
    acs_conductor_after_completion cfg slot_no now st = (outputs, st') ->
    acs_conductor_pending_decisions_positive cfg st'.
  Proof.
    intros Hpositive Hhandle.
    unfold acs_conductor_after_completion in Hhandle.
    set
      (marked :=
        {|
          acs_current_window := acs_current_window st;
          acs_scheduled_slots := acs_scheduled_slots st;
          acs_completed_slots :=
            acs_conductor_add_slot slot_no (acs_completed_slots st);
          acs_last_slots := acs_last_slots st;
          acs_proposed_windows := acs_proposed_windows st;
          acs_pending_decisions := acs_pending_decisions st;
        |})
      in *.
    destruct
      (acs_conductor_maybe_propose cfg now marked)
      as [proposal_outputs proposed] eqn:Hpropose.
    destruct
      (acs_conductor_maybe_enter_pending cfg now proposed)
      as [entry_outputs entered] eqn:Henter.
    inversion Hhandle; subst outputs st'; clear Hhandle.
    pose proof
      (@acs_conductor_maybe_propose_pending
         cfg now marked proposal_outputs proposed Hpropose)
      as Hproposed_pending.
    pose proof
      (@acs_conductor_maybe_enter_pending_pending
         cfg now proposed entry_outputs entered Henter)
      as Hentered_pending.
    unfold acs_conductor_pending_decisions_positive in *.
    intros window pairs Hlookup.
    rewrite Hentered_pending in Hlookup.
    rewrite Hproposed_pending in Hlookup.
    exact (Hpositive window pairs Hlookup).
  Qed.

  Lemma acs_conductor_lookup_decision_cons_positive
      (cfg : @AcsConductorConfig Validator)
      window pairs recorded_window recorded_pairs rest :
    0 < acs_conductor_decision_first_slot cfg recorded_pairs ->
    (forall lookup_window lookup_pairs,
      acs_conductor_lookup_decision lookup_window rest =
        Some lookup_pairs ->
      0 < acs_conductor_decision_first_slot cfg lookup_pairs) ->
    acs_conductor_lookup_decision
      window ((recorded_window, recorded_pairs) :: rest) = Some pairs ->
    0 < acs_conductor_decision_first_slot cfg pairs.
  Proof.
    intros Hrecorded Hrest Hlookup.
    simpl in Hlookup.
    case_bool_decide.
    {
      inversion Hlookup.
      subst pairs.
      exact Hrecorded.
    }
    {
      exact (Hrest window pairs Hlookup).
    }
  Qed.

  Lemma acs_conductor_after_decision_pending_positive
      (cfg : @AcsConductorConfig Validator) window pairs now st outputs st' :
    acs_conductor_pending_decisions_positive cfg st ->
    0 < acs_conductor_decision_first_slot cfg pairs ->
    acs_conductor_after_decision cfg window pairs now st = (outputs, st') ->
    acs_conductor_pending_decisions_positive cfg st'.
  Proof.
    intros Hpositive Hnew Hhandle.
    unfold acs_conductor_after_decision in Hhandle.
    set
      (recorded :=
        {|
          acs_current_window := acs_current_window st;
          acs_scheduled_slots := acs_scheduled_slots st;
          acs_completed_slots := acs_completed_slots st;
          acs_last_slots := acs_last_slots st;
          acs_proposed_windows := acs_proposed_windows st;
          acs_pending_decisions := (window, pairs) :: acs_pending_decisions st;
        |})
      in *.
    pose proof
      (@acs_conductor_maybe_enter_decided_window_pending
         cfg now window pairs recorded outputs st' Hhandle)
      as Hpending.
    unfold acs_conductor_pending_decisions_positive in *.
    intros lookup_window lookup_pairs Hlookup.
    rewrite Hpending in Hlookup.
    simpl in Hlookup.
    case_bool_decide.
    {
      inversion Hlookup.
      subst lookup_pairs.
      exact Hnew.
    }
    {
      exact (Hpositive lookup_window lookup_pairs Hlookup).
    }
  Qed.

  Definition acs_conductor_inputs_decisions_positive
      (cfg : @AcsConductorConfig Validator)
      (inputs : list InputT) : Prop :=
    forall window pairs now,
      In (AcsCInputAcsDecided window pairs now) inputs ->
      0 < acs_conductor_decision_first_slot cfg pairs.

  Lemma acs_conductor_execution_from_input_event
      (cfg : @AcsConductorConfig Validator) st inputs inp :
    In inp inputs ->
    exists ev,
      In ev (acs_conductor_execution_from cfg st inputs) /\
      acs_event_input ev = Some inp.
  Proof.
    revert st inp.
    induction inputs as [| head rest IH]; intros st inp Hin.
    {
      simpl in Hin.
      contradiction.
    }
    {
      simpl in Hin.
      destruct
        (acs_conductor_handle_input cfg head st)
        as [outputs st'] eqn:Hhandle.
      destruct Hin as [Hin | Hin].
      {
        subst inp.
        exists
          {|
            acs_event_before := st;
            acs_event_input := Some head;
            acs_event_outputs := outputs;
            acs_event_after := st';
          |}.
        split.
        {
          cbn [acs_conductor_execution_from].
          rewrite Hhandle.
          apply in_eq.
        }
        {
          reflexivity.
        }
      }
      {
        specialize (IH st' inp Hin).
        destruct IH as [ev [Hev Hinput]].
        exists ev.
        split.
        {
          cbn [acs_conductor_execution_from].
          rewrite Hhandle.
          apply in_cons.
          exact Hev.
        }
        {
          exact Hinput.
        }
      }
    }
  Qed.

  Lemma acs_conductor_inputs_positive_from_trace
      (cfg : @AcsConductorConfig Validator) startup_time inputs :
    acs_conductor_all_decisions_positive
      cfg (acs_conductor_execution cfg startup_time inputs) ->
    acs_conductor_inputs_decisions_positive cfg inputs.
  Proof.
    intros Htrace window pairs now Hin.
    unfold acs_conductor_execution, acs_conductor_startup.
    pose proof
      (acs_conductor_execution_from_input_event
         cfg
         {|
           acs_current_window := 1;
           acs_scheduled_slots := acs_conductor_initial_window_slots cfg;
           acs_completed_slots := [];
           acs_last_slots := [(1, acs_conductor_window_size cfg)];
           acs_proposed_windows := [];
           acs_pending_decisions := [];
         |}
         inputs
         (AcsCInputAcsDecided window pairs now) Hin)
      as [ev [Hev Hinput]].
    eapply Htrace.
    {
      simpl.
      right.
      exact Hev.
    }
    {
      exact Hinput.
    }
  Qed.

  Lemma acs_conductor_execution_from_before_pending_positive
      (cfg : @AcsConductorConfig Validator) st inputs :
    acs_conductor_pending_decisions_positive cfg st ->
    acs_conductor_inputs_decisions_positive cfg inputs ->
    forall ev,
      In ev (acs_conductor_execution_from cfg st inputs) ->
      acs_conductor_pending_decisions_positive cfg (acs_event_before ev).
  Proof.
    revert st.
    induction inputs as [| inp rest IH]; intros st Hpending Hinputs ev Hin.
    {
      simpl in Hin.
      contradiction.
    }
    {
      simpl in Hin.
      destruct
        (acs_conductor_handle_input cfg inp st)
        as [outputs st'] eqn:Hhandle.
      destruct Hin as [Hev | Hin].
      {
        subst ev.
        exact Hpending.
      }
      {
        apply (IH st').
        {
          destruct inp as [slot_no now | window pairs now].
          {
            eapply acs_conductor_after_completion_pending_positive.
            {
              exact Hpending.
            }
            {
              exact Hhandle.
            }
          }
          {
            eapply acs_conductor_after_decision_pending_positive.
            {
              exact Hpending.
            }
            {
              exact
                (Hinputs window pairs now
                   (or_introl eq_refl)).
            }
            {
              exact Hhandle.
            }
          }
        }
        {
          intros window pairs now Htail.
          exact (Hinputs window pairs now (or_intror Htail)).
        }
        {
          exact Hin.
        }
      }
    }
  Qed.

  Lemma acs_conductor_execution_before_pending_positive
      (cfg : @AcsConductorConfig Validator) startup_time inputs ev :
    acs_conductor_all_decisions_positive
      cfg (acs_conductor_execution cfg startup_time inputs) ->
    In ev (acs_conductor_execution cfg startup_time inputs) ->
    acs_conductor_pending_decisions_positive cfg (acs_event_before ev).
  Proof.
    intros Hpositive Hin.
    unfold acs_conductor_execution, acs_conductor_startup in Hin.
    simpl in Hin.
    destruct Hin as [Hev | Hin].
    {
      subst ev.
      apply acs_conductor_pending_decisions_empty_positive.
      reflexivity.
    }
    {
      eapply
        (acs_conductor_execution_from_before_pending_positive
           (cfg := cfg)
           (st :=
             {|
               acs_current_window := 1;
               acs_scheduled_slots := acs_conductor_initial_window_slots cfg;
               acs_completed_slots := [];
               acs_last_slots := [(1, acs_conductor_window_size cfg)];
               acs_proposed_windows := [];
               acs_pending_decisions := [];
             |})
           (inputs := inputs)).
      {
        unfold acs_conductor_pending_decisions_positive.
        simpl.
        intros window pairs Hlookup.
        discriminate.
      }
      {
        apply
          (@acs_conductor_inputs_positive_from_trace
             cfg startup_time inputs).
        exact Hpositive.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma acs_conductor_startup_schedule_open_canonical
      (cfg : @AcsConductorConfig Validator) startup_time s not_before :
    acs_conductor_config_wf cfg ->
    acs_conductor_event_output
      (AcsCOutputScheduleOpen s not_before)
      (acs_conductor_startup_event cfg startup_time) ->
    slot_in_schedule (acs_slot_at cfg) s.
  Proof.
    intros Hcfg Hout.
    unfold acs_conductor_event_output in Hout.
    unfold acs_conductor_startup_event, acs_conductor_startup in Hout.
    simpl in Hout.
    change
      (In (AcsCOutputScheduleOpen s not_before)
        (acs_conductor_schedule_window_outputs cfg startup_time 1))
      in Hout.
    eapply
      (@acs_conductor_schedule_window_outputs_canonical
         cfg startup_time 1 s not_before).
    {
      exact Hcfg.
    }
    {
      lia.
    }
    {
      exact Hout.
    }
  Qed.

  Lemma acs_conductor_handle_input_schedule_open_canonical
      (cfg : @AcsConductorConfig Validator)
      inp st outputs st' s not_before :
    acs_conductor_config_wf cfg ->
    acs_conductor_pending_decisions_positive cfg st ->
    match inp with
    | AcsCInputCompleted _ _ => True
    | AcsCInputAcsDecided _ pairs _ =>
        0 < acs_conductor_decision_first_slot cfg pairs
    end ->
    acs_conductor_handle_input cfg inp st = (outputs, st') ->
    In (AcsCOutputScheduleOpen s not_before) outputs ->
    slot_in_schedule (acs_slot_at cfg) s.
  Proof.
    intros Hcfg Hpending HinpPositive Hhandle Hout.
    destruct inp as [completed_slot now | window pairs now].
    {
      simpl in Hhandle.
      unfold acs_conductor_after_completion in Hhandle.
      set
        (marked :=
          {|
            acs_current_window := acs_current_window st;
            acs_scheduled_slots := acs_scheduled_slots st;
            acs_completed_slots :=
              acs_conductor_add_slot completed_slot
                (acs_completed_slots st);
            acs_last_slots := acs_last_slots st;
            acs_proposed_windows := acs_proposed_windows st;
            acs_pending_decisions := acs_pending_decisions st;
          |})
        in *.
      destruct
        (acs_conductor_maybe_propose cfg now marked)
        as [proposal_outputs proposed] eqn:Hpropose.
      destruct
        (acs_conductor_maybe_enter_pending cfg now proposed)
        as [entry_outputs entered] eqn:Henter.
      inversion Hhandle; subst outputs st'; clear Hhandle.
      apply in_app_or in Hout.
      destruct Hout as [HproposalOut | HentryOut].
      {
        unfold acs_conductor_maybe_propose in Hpropose.
        destruct
          (acs_conductor_ready cfg marked &&
            negb
              (acs_conductor_member
                (S (acs_current_window marked))
                (acs_proposed_windows marked))).
        {
          inversion Hpropose.
          subst proposal_outputs.
          simpl in HproposalOut.
          destruct HproposalOut as [Hbad | Hbad].
          {
            discriminate Hbad.
          }
          {
            contradiction.
          }
        }
        {
          inversion Hpropose.
          subst proposal_outputs.
          contradiction.
        }
      }
      {
        unfold acs_conductor_maybe_enter_pending in Henter.
        destruct
          (acs_conductor_lookup_decision
            (S (acs_current_window proposed))
            (acs_pending_decisions proposed))
          as [pending_pairs |] eqn:Hlookup.
        {
          pose proof
            (@acs_conductor_maybe_propose_pending
               cfg now marked proposal_outputs proposed Hpropose)
            as Hproposed_pending.
          assert
            (HpendingPositive :
              0 <
              acs_conductor_decision_first_slot cfg pending_pairs).
          {
            unfold acs_conductor_pending_decisions_positive in Hpending.
            rewrite Hproposed_pending in Hlookup.
            exact
              (Hpending
                 (S (acs_current_window proposed))
                 pending_pairs Hlookup).
          }
          unfold acs_conductor_maybe_enter_decided_window in Henter.
          destruct
            (bool_decide
              (S (acs_current_window proposed) =
               S (acs_current_window proposed)) &&
             acs_conductor_ready cfg proposed).
          {
            unfold acs_conductor_enter_window in Henter.
            inversion Henter.
            subst entry_outputs entered.
            eapply acs_conductor_schedule_window_outputs_canonical.
            {
              exact Hcfg.
            }
            {
              exact HpendingPositive.
            }
            {
              exact HentryOut.
            }
          }
          {
            inversion Henter.
            subst entry_outputs entered.
            contradiction.
          }
        }
        {
          inversion Henter.
          subst entry_outputs entered.
          contradiction.
        }
      }
    }
    {
      simpl in Hhandle.
      unfold acs_conductor_after_decision in Hhandle.
      unfold acs_conductor_maybe_enter_decided_window in Hhandle.
      destruct
        (bool_decide
          (window =
           S
             (acs_current_window
               {|
                 acs_current_window := acs_current_window st;
                 acs_scheduled_slots := acs_scheduled_slots st;
                 acs_completed_slots := acs_completed_slots st;
                 acs_last_slots := acs_last_slots st;
                 acs_proposed_windows := acs_proposed_windows st;
                 acs_pending_decisions :=
                   (window, pairs) :: acs_pending_decisions st;
               |})) &&
         acs_conductor_ready cfg
           {|
             acs_current_window := acs_current_window st;
             acs_scheduled_slots := acs_scheduled_slots st;
             acs_completed_slots := acs_completed_slots st;
             acs_last_slots := acs_last_slots st;
             acs_proposed_windows := acs_proposed_windows st;
             acs_pending_decisions :=
               (window, pairs) :: acs_pending_decisions st;
           |}).
      {
        unfold acs_conductor_enter_window in Hhandle.
        inversion Hhandle.
        subst outputs st'.
        eapply acs_conductor_schedule_window_outputs_canonical.
        {
          exact Hcfg.
        }
        {
          exact HinpPositive.
        }
        {
          exact Hout.
        }
      }
      {
        inversion Hhandle.
        subst outputs st'.
        contradiction.
      }
    }
  Qed.

  Lemma acs_conductor_schedules_canonical_slots_holds
      (cfg : @AcsConductorConfig Validator)
      Honest startup_time inputs :
    let tr := acs_conductor_execution cfg startup_time inputs in
    AcsConductorSafetyEnvironment cfg Honest tr ->
    acs_conductor_schedules_canonical_slots cfg tr.
  Proof.
    intros tr Henv ev s not_before Hin Hout.
    destruct Henv as [Hcfg _Horacle _Hrange Hpositive _Hnonoverlap].
    pose proof Hin as HinOrig.
    apply acs_conductor_execution_event_consistent in Hin.
    destruct Hin as [[Hnone Hstartup] | [inp [Hinput Hhandle]]].
    {
      subst ev.
      eapply acs_conductor_startup_schedule_open_canonical.
      {
        exact Hcfg.
      }
      {
        exact Hout.
      }
    }
    {
      pose proof
        (acs_conductor_execution_before_pending_positive
           Hpositive HinOrig)
        as Hpending.
      eapply
        (@acs_conductor_handle_input_schedule_open_canonical
           cfg inp (acs_event_before ev) (acs_event_outputs ev)
           (acs_event_after ev) s not_before).
      {
        exact Hcfg.
      }
      {
        exact Hpending.
      }
      {
        destruct inp as [completed_slot now | window pairs now].
        {
          exact I.
        }
        {
          eapply Hpositive.
          {
            exact HinOrig.
          }
          {
            exact Hinput.
          }
        }
      }
      {
        exact Hhandle.
      }
      {
        exact Hout.
      }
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
