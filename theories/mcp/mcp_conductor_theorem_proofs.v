(**
  Proofs of the local MCP/Cadence Conductor statements.

  These proofs cover the pure Conductor model and statement surface.  They do
  not yet compose the Conductor events with the timed Chorus execution in
  [mcp_theorem_statements.v]; instead, they prove the Conductor-local facts
  that a later composition proof should use to discharge the current
  [McpConductorSafetyInterface] and [McpConductorLivenessInterface].
*)

From Stdlib Require Import Arith Bool List Lia.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_conductor_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_theorem_statements.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpConductorTheoremProofs.
  Context {Validator Payload : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.

  Let SlotT : Type := Slot Validator.
  Let ConductorEventT : Type := @ConductorEvent Validator.

  Lemma conductor_first_slot_one (cfg : @ConductorConfig Validator) :
    conductor_first_slot cfg 1 = 1.
  Proof.
    unfold conductor_first_slot.
    lia.
  Qed.

  Lemma conductor_window_of_first_slot
      (cfg : @ConductorConfig Validator) window :
    conductor_config_wf cfg ->
    0 < window ->
    conductor_window_of_slot cfg (conductor_first_slot cfg window) = window.
  Proof.
    intros Hcfg Hwindow.
    destruct Hcfg as [Hsize _].
    unfold conductor_window_of_slot, conductor_first_slot.
    replace
      ((window - 1) * conductor_window_size cfg + 1 - 1)
      with ((window - 1) * conductor_window_size cfg).
    {
      rewrite Nat.div_mul; lia.
    }
    {
      rewrite Nat.add_1_r.
      simpl.
      rewrite Nat.sub_0_r.
      reflexivity.
    }
  Qed.

  Lemma conductor_execution_from_event_consistent
      (cfg : @ConductorConfig Validator) initial_state inputs ev :
    In ev (conductor_execution_from cfg initial_state inputs) ->
    exists inp,
      conductor_event_input ev = Some inp /\
      conductor_handle_input cfg inp (conductor_event_before ev) =
        (conductor_event_outputs ev, conductor_event_after ev).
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
        (conductor_handle_input cfg inp initial_state)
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

  Lemma conductor_execution_event_consistent
      (cfg : @ConductorConfig Validator) inputs ev :
    In ev (conductor_execution cfg inputs) ->
    conductor_event_input ev = None /\
      ev = conductor_startup_event cfg \/
    exists inp,
      conductor_event_input ev = Some inp /\
      conductor_handle_input cfg inp (conductor_event_before ev) =
        (conductor_event_outputs ev, conductor_event_after ev).
  Proof.
    simpl.
    intros [Hev | Hin].
    {
      subst.
      left.
      split; reflexivity.
    }
    {
      right.
      eapply conductor_execution_from_event_consistent.
      exact Hin.
    }
  Qed.

  Lemma conductor_startup_outputs_open_initial_window
      (cfg : @ConductorConfig Validator) slot_no :
    In slot_no (conductor_window_slots cfg 1) ->
    exists s,
      conductor_opened_slot_in_trace
        (conductor_execution cfg []) s /\
      slot_number s = slot_no.
  Proof.
    intro Hin.
    exists
      (conductor_slot_from_anchor
         cfg
         (conductor_first_slot cfg 1)
         (conductor_genesis_deadline cfg)
         slot_no).
    split.
    {
      exists (conductor_startup_event cfg).
      split.
      {
        simpl.
        left.
        reflexivity.
      }
      {
        unfold conductor_event_output.
        unfold conductor_startup_event; simpl.
        unfold conductor_startup_outputs, conductor_open_window_outputs.
        exact
          (in_map
             (fun slot_no0 : nat =>
                COutputOpenSlot
                  (conductor_slot_from_anchor
                     cfg
                     (conductor_first_slot cfg 1)
                     (conductor_genesis_deadline cfg)
                     slot_no0))
             (conductor_window_slots cfg 1)
             slot_no
             Hin).
      }
    }
    {
      reflexivity.
    }
  Qed.

  Lemma conductor_initial_window_opened_holds
      (cfg : @ConductorConfig Validator) inputs :
    conductor_initial_window_opened cfg (conductor_execution cfg inputs).
  Proof.
    intros slot_no Hin.
    exists
      (conductor_slot_from_anchor
         cfg
         (conductor_first_slot cfg 1)
         (conductor_genesis_deadline cfg)
         slot_no).
    split.
    {
      exists (conductor_startup_event cfg).
      split.
      {
        simpl.
        left.
        reflexivity.
      }
      {
        unfold conductor_event_output.
        unfold conductor_startup_event; simpl.
        unfold conductor_startup_outputs, conductor_open_window_outputs.
        exact
          (in_map
             (fun slot_no0 : nat =>
                COutputOpenSlot
                  (conductor_slot_from_anchor
                     cfg
                     (conductor_first_slot cfg 1)
                     (conductor_genesis_deadline cfg)
                     slot_no0))
             (conductor_window_slots cfg 1)
             slot_no
             Hin).
      }
    }
    {
      reflexivity.
    }
  Qed.

  Lemma conductor_decided_windows_opened_holds
      (cfg : @ConductorConfig Validator) inputs :
    conductor_decided_windows_opened cfg (conductor_execution cfg inputs).
  Proof.
    intros ev before anchor_slot anchor_deadline window slot_no
      Hin Hbefore Hinput Hfuture Hwindow HinSlot.
    apply conductor_execution_event_consistent in Hin.
    destruct Hin as [[Hnone Hstartup] | [inp [Hinp Hhandle]]].
    {
      rewrite Hinput in Hnone.
      discriminate.
    }
    {
      rewrite Hbefore in Hhandle.
      rewrite Hinput in Hinp.
      injection Hinp as Hinp.
      subst inp.
      rewrite conductor_handle_deadline_decided_future in Hhandle by exact Hfuture.
      inversion Hhandle; subst; clear Hhandle.
      exists
        (conductor_slot_from_anchor
           cfg anchor_slot anchor_deadline slot_no).
      split.
      {
        unfold conductor_event_output.
        rewrite <- H0.
        unfold conductor_open_window_outputs.
        exact
          (in_map
             (fun slot_no0 : nat =>
                COutputOpenSlot
                  (conductor_slot_from_anchor
                     cfg anchor_slot anchor_deadline slot_no0))
             (conductor_window_slots
                cfg (conductor_window_of_slot cfg anchor_slot))
             slot_no
             HinSlot).
      }
      {
        reflexivity.
      }
    }
  Qed.

  Lemma conductor_next_window_proposal_boundary_some
      (cfg : @ConductorConfig Validator)
      (st : ConductorState) local_time current_anchor_deadline :
    conductor_prefix_end st =
      conductor_sync_boundary_slot cfg (conductor_window st) ->
    conductor_lookup_deadline
      (conductor_first_slot cfg (S (conductor_window st)))
      (conductor_deadlines st) = None ->
    conductor_lookup_deadline
      (conductor_first_slot cfg (conductor_window st))
      (conductor_deadlines st) = Some current_anchor_deadline ->
    exists proposed_deadline,
      conductor_next_window_proposal cfg local_time st =
        Some
          (COutputDeadlinePropose
             proposed_deadline
             (conductor_first_slot cfg (S (conductor_window st)))).
  Proof.
    intros Hboundary HnextUnknown HcurrentKnown.
    unfold conductor_next_window_proposal.
    rewrite Hboundary.
    rewrite bool_decide_true by reflexivity.
    rewrite HnextUnknown.
    rewrite HcurrentKnown.
    case_bool_decide.
    {
      eexists.
      reflexivity.
    }
    {
      eexists.
      reflexivity.
    }
  Qed.

  Lemma conductor_boundary_completion_proposes_next_holds
      (cfg : @ConductorConfig Validator) inputs :
    conductor_boundary_completion_proposes_next
      cfg (conductor_execution cfg inputs).
  Proof.
    intros ev before slot_no local_time current_anchor_deadline
      Hin Hbefore Hinput marked current_window next_anchor
      Hboundary HnextUnknown HcurrentKnown.
    apply conductor_execution_event_consistent in Hin.
    destruct Hin as [[Hnone Hstartup] | [inp [Hinp Hhandle]]].
    {
      rewrite Hinput in Hnone.
      discriminate.
    }
    {
      pose proof
        (@conductor_next_window_proposal_boundary_some
           cfg
           marked
           local_time
           current_anchor_deadline
           Hboundary HnextUnknown HcurrentKnown)
        as [proposed_deadline Hproposal].
      rewrite Hbefore in Hhandle.
      rewrite Hinput in Hinp.
      injection Hinp as Hinp.
      subst inp.
      unfold conductor_handle_input in Hhandle.
      fold marked in Hhandle.
      rewrite Hproposal in Hhandle.
      inversion Hhandle; subst; clear Hhandle.
      exists proposed_deadline.
      unfold conductor_event_output.
      match goal with
      | Houtputs : [_] = conductor_event_outputs ev |- _ =>
          rewrite <- Houtputs
      | Houtputs : conductor_event_outputs ev = [_] |- _ =>
          rewrite Houtputs
      end.
      simpl.
      left.
      reflexivity.
    }
  Qed.

  Lemma conductor_liveness_statement_holds :
    forall (cfg : @ConductorConfig Validator) inputs,
      conductor_config_wf cfg ->
      conductor_liveness_property cfg (conductor_execution cfg inputs).
  Proof.
    intros cfg inputs _Hcfg.
    unfold conductor_liveness_property.
    split.
    {
      apply conductor_initial_window_opened_holds.
    }
    {
      split.
      {
        apply conductor_decided_windows_opened_holds.
      }
      {
        apply conductor_boundary_completion_proposes_next_holds.
      }
    }
  Qed.

  Lemma conductor_startup_open_output_scheduled
      (cfg : @ConductorConfig Validator) slot_at s :
    conductor_config_wf cfg ->
    conductor_schedule_matches_config cfg slot_at ->
    conductor_event_output (COutputOpenSlot s)
      (conductor_startup_event cfg) ->
    slot_in_schedule slot_at s.
  Proof.
    intros Hcfg Hschedule Hout.
    destruct Hschedule as [_ [Hgenesis Hmatch]].
    unfold conductor_event_output in Hout.
    unfold conductor_startup_event in Hout; simpl in Hout.
    apply conductor_startup_outputs_in in Hout.
    destruct Hout as [slot_no [Hin Hs]].
    inversion Hs; subst; clear Hs.
    split.
    {
      simpl.
      apply conductor_window_slots_in_bounds in Hin.
      rewrite conductor_first_slot_one in Hin.
      lia.
    }
    {
      simpl.
      rewrite Hmatch with (window := 1).
      {
        rewrite Hgenesis.
        reflexivity.
      }
      {
        lia.
      }
      {
        exact Hin.
      }
    }
  Qed.

  Lemma conductor_deadline_decision_open_output_scheduled
      (cfg : @ConductorConfig Validator) slot_at inputs ev s :
    let tr := conductor_execution cfg inputs in
    ConductorSafetyEnvironment cfg slot_at tr ->
    In ev tr ->
    conductor_event_input ev <> None ->
    conductor_event_output (COutputOpenSlot s) ev ->
    slot_in_schedule slot_at s.
  Proof.
    intros tr Henv Hin HnotStartup Hout.
    pose proof Hin as HinOrig.
    destruct Henv as [Hcfg Hschedule Hdecisions].
    destruct Hschedule as [HscheduleWf [Hgenesis Hmatch]].
    apply conductor_execution_event_consistent in Hin.
    destruct Hin as [[Hnone _Hstartup] | [inp [Hinp Hhandle]]].
    {
      contradiction.
    }
    {
      destruct inp as [anchor_slot anchor_deadline | completed_slot local_time].
      {
        assert (Hdecision :
          exists window,
            0 < window /\
            anchor_slot = conductor_first_slot cfg window /\
            anchor_deadline = slot_deadline (slot_at anchor_slot)).
        {
          apply Hdecisions with (ev := ev).
          {
            exact HinOrig.
          }
          {
            exact Hinp.
          }
        }
        destruct Hdecision as [decision_window
          [Hpositive [Hanchor HanchorDeadline]]].
        unfold conductor_handle_input in Hhandle.
        case_bool_decide as Hfuture.
        {
          injection Hhandle as Houtputs Hstate.
          clear Hstate.
          unfold conductor_event_output in Hout.
          match goal with
          | Houtputs :
              conductor_open_window_outputs _ _ _ _ =
              conductor_event_outputs ev |- _ =>
              rewrite <- Houtputs in Hout
          | Houtputs :
              conductor_event_outputs ev =
              conductor_open_window_outputs _ _ _ _ |- _ =>
              rewrite Houtputs in Hout
          end.
          apply conductor_open_window_outputs_in in Hout.
          destruct Hout as [slot_no [HinSlot Hs]].
          inversion Hs; subst s; clear Hs.
          rewrite Hanchor in HinSlot.
          rewrite conductor_window_of_first_slot in HinSlot by
            (try exact Hcfg; exact Hpositive).
          split.
          {
            simpl.
            pose proof
              (conductor_window_slots_in_bounds
                 cfg decision_window slot_no HinSlot) as Hbounds.
            assert (HfirstPositive :
              0 < conductor_first_slot cfg decision_window).
            {
              unfold conductor_first_slot.
              destruct decision_window as [| decision_window'].
              {
                lia.
              }
              {
                simpl.
                rewrite Nat.add_1_r.
                apply Nat.lt_0_succ.
              }
            }
            lia.
          }
          {
            simpl.
            rewrite Hmatch with (window := decision_window).
            {
              rewrite <- Hanchor.
              rewrite HanchorDeadline.
              reflexivity.
            }
            {
              exact Hpositive.
            }
            {
              exact HinSlot.
            }
          }
        }
        {
          inversion Hhandle; subst; clear Hhandle.
          unfold conductor_event_output in Hout.
          match goal with
          | Houtputs : [] = conductor_event_outputs ev |- _ =>
              rewrite <- Houtputs in Hout
          | Houtputs : conductor_event_outputs ev = [] |- _ =>
              rewrite Houtputs in Hout
          end.
          contradiction.
        }
      }
      {
        unfold conductor_event_output in Hout.
        pose proof
          (conductor_handle_slot_completed_outputs_are_deadline_proposals
             (cfg := cfg)
             (slot_no := completed_slot)
             (local_time := local_time)
             (st := conductor_event_before ev)
             (st' := conductor_event_after ev)
             (outs := conductor_event_outputs ev)
             (COutputOpenSlot s)
             Hhandle Hout)
          as [proposed_deadline [proposed_anchor_slot Hproposal]].
        discriminate Hproposal.
      }
    }
  Qed.

  Lemma conductor_safety_statement_holds :
    forall (cfg : @ConductorConfig Validator) slot_at inputs,
      let tr := conductor_execution cfg inputs in
      ConductorSafetyEnvironment cfg slot_at tr ->
      conductor_safety_property slot_at tr.
  Proof.
    intros cfg slot_at inputs tr Henv.
    unfold conductor_safety_property, conductor_open_outputs_scheduled.
    intros ev s Hin Hout.
    pose proof Hin as HinConsistent.
    apply conductor_execution_event_consistent in HinConsistent.
    destruct HinConsistent as [[Hnone Hstartup] | [inp [Hinp _Hhandle]]].
    {
      subst ev.
      destruct Henv as [Hcfg Hschedule _Hdecisions].
      eapply conductor_startup_open_output_scheduled.
      {
        exact Hcfg.
      }
      {
        exact Hschedule.
      }
      {
        exact Hout.
      }
    }
    {
      eapply conductor_deadline_decision_open_output_scheduled.
      {
        exact Henv.
      }
      {
        exact Hin.
      }
      {
        intro Hnone.
        rewrite Hnone in Hinp.
        discriminate.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Lemma conductor_correctness_statement_holds :
    forall (cfg : @ConductorConfig Validator) slot_at inputs,
      let tr := conductor_execution cfg inputs in
      ConductorSafetyEnvironment cfg slot_at tr ->
      conductor_config_wf cfg ->
      conductor_safety_property slot_at tr /\
      conductor_liveness_property cfg tr.
  Proof.
    intros cfg slot_at inputs tr Henv Hcfg.
    split.
    {
      eapply conductor_safety_statement_holds.
      exact Henv.
    }
    {
      apply conductor_liveness_statement_holds.
      exact Hcfg.
    }
  Qed.
End McpConductorTheoremProofs.
