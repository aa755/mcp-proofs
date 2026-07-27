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
From stdpp Require Import base decidable numbers sorting.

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
  Let OutputT : Type := @AcsConductorOutput Validator.
  Let StateT : Type := @AcsConductorState Validator.

  #[local] Instance acs_pair_slot_le_decision
      (left right : Validator * nat) : Decision (snd left <= snd right) :=
    _.

  #[local] Instance acs_pair_slot_le_transitive :
      Transitive
        (fun left right : Validator * nat => snd left <= snd right).
  Proof.
    intros left middle right Hleft Hright.
    lia.
  Qed.

  #[local] Instance acs_pair_slot_le_total :
      Total (fun left right : Validator * nat => snd left <= snd right).
  Proof.
    intros left right.
    lia.
  Qed.

  Definition acs_conductor_sorted_pairs
      (pairs : list (Validator * nat)) : list (Validator * nat) :=
    merge_sort (fun left right => snd left <= snd right) pairs.

  Lemma acs_conductor_sorted_pair_slots pairs :
    List.map snd (acs_conductor_sorted_pairs pairs) =
      merge_sort Nat.le (List.map snd pairs).
  Proof.
    apply (Sorted_unique Nat.le).
    {
      eapply
        (Sorted_fmap
           snd
           (fun left right : Validator * nat => snd left <= snd right)
           Nat.le).
      {
        intros left right Hle.
        exact Hle.
      }
      {
        unfold acs_conductor_sorted_pairs.
        apply Sorted_merge_sort.
        exact acs_pair_slot_le_total.
      }
    }
    {
      apply Sorted_merge_sort.
      exact Nat.le_total.
    }
    {
      transitivity (List.map snd pairs).
      {
        apply Permutation_map.
        apply merge_sort_Permutation.
      }
      {
        symmetry.
        apply merge_sort_Permutation.
      }
    }
  Qed.

  Lemma acs_conductor_sorted_pairs_permutation pairs :
    Permutation (acs_conductor_sorted_pairs pairs) pairs.
  Proof.
    apply merge_sort_Permutation.
  Qed.

  Lemma acs_median_slot_number_permutation
      (slots slots' : list nat) :
    Permutation slots slots' ->
    acs_median_slot_number slots = acs_median_slot_number slots'.
  Proof.
    intros Hpermutation.
    unfold acs_median_slot_number.
    pose proof (Permutation_length Hpermutation) as Hlength.
    assert
      (Hsort :
        merge_sort Nat.le slots = merge_sort Nat.le slots').
    {
      apply (Sorted_unique Nat.le).
      {
        apply Sorted_merge_sort.
        exact Nat.le_total.
      }
      {
        apply Sorted_merge_sort.
        exact Nat.le_total.
      }
      {
        transitivity slots.
        {
          apply merge_sort_Permutation.
        }
        {
          transitivity slots'.
          {
            exact Hpermutation.
          }
          {
            symmetry.
            apply merge_sort_Permutation.
          }
        }
      }
    }
    rewrite Hlength, Hsort.
    reflexivity.
  Qed.

  Lemma strongly_sorted_nat_nth_le values i j :
    StronglySorted Nat.le values ->
    i <= j ->
    j < length values ->
    nth i values 0 <= nth j values 0.
  Proof.
    intros Hsorted.
    revert i j.
    induction Hsorted as [| value values Hsorted IH Hall];
      intros i j Hij Hj.
    {
      simpl in Hj.
      lia.
    }
    {
      destruct i as [| i], j as [| j].
      {
        reflexivity.
      }
      {
        simpl.
        rewrite Forall_forall in Hall.
        apply Hall.
        apply elem_of_list_In.
        apply nth_In.
        simpl in Hj.
        lia.
      }
      {
        lia.
      }
      {
        simpl.
        apply IH.
        {
          lia.
        }
        {
          simpl in Hj.
          lia.
        }
      }
    }
  Qed.

  Lemma acs_conductor_sorted_pair_before_median
      pairs pair :
    pairs <> [] ->
    In pair
      (firstn
         (S (length pairs / 2))
         (acs_conductor_sorted_pairs pairs)) ->
    snd pair <= acs_median_slot_number (List.map snd pairs).
  Proof.
    intros Hnonempty Hin.
    pose proof
      (StronglySorted_merge_sort
         (fun left right : Validator * nat => snd left <= snd right)
         pairs) as Hsorted_pairs.
    pose proof
      (StronglySorted_fmap
         snd
         (fun left right : Validator * nat => snd left <= snd right)
         Nat.le
         (acs_conductor_sorted_pairs pairs)
         (fun left right Hle => Hle)
         Hsorted_pairs) as Hsorted_slots.
    apply In_nth with (d := pair) in Hin.
    destruct Hin as [i [Hi Hnth]].
    pose proof
      (Permutation_length (acs_conductor_sorted_pairs_permutation pairs))
      as Hlength.
    assert (Hi_prefix : i < S (length pairs / 2)).
    {
      rewrite firstn_length in Hi.
      lia.
    }
    assert
      (Hnth_sorted :
        nth i (acs_conductor_sorted_pairs pairs) pair = pair).
    {
      rewrite nth_firstn in Hnth.
      destruct (i <? S (length pairs / 2)) eqn:Hlt.
      {
        exact Hnth.
      }
      {
        apply Nat.ltb_ge in Hlt.
        lia.
      }
    }
    assert
      (Hi_sorted : i < length (acs_conductor_sorted_pairs pairs)).
    {
      rewrite firstn_length in Hi.
      lia.
    }
    assert
      (Hmedian_index :
        length pairs / 2 < length (acs_conductor_sorted_pairs pairs)).
    {
      rewrite Hlength.
      apply Nat.div_lt.
      {
        destruct pairs as [| first rest].
        {
          exfalso.
          apply Hnonempty.
          reflexivity.
        }
        {
          simpl.
          lia.
        }
      }
      {
        lia.
      }
    }
    pose proof
      (strongly_sorted_nat_nth_le
         (values:=List.map snd (acs_conductor_sorted_pairs pairs))
         (i:=i) (j:=length pairs / 2)
         Hsorted_slots) as Hle.
    assert (Hi_median : i <= length pairs / 2) by lia.
    specialize (Hle Hi_median).
    assert
      (Hmedian_map_index :
        length pairs / 2 <
          length (List.map snd (acs_conductor_sorted_pairs pairs))).
    {
      rewrite length_map.
      exact Hmedian_index.
    }
    specialize (Hle Hmedian_map_index).
    rewrite
      (nth_indep
         (List.map snd (acs_conductor_sorted_pairs pairs))
         (n:=i) 0 (snd pair)) in Hle.
    2: {
      rewrite length_map.
      exact Hi_sorted.
    }
    rewrite
      (nth_indep
         (List.map snd (acs_conductor_sorted_pairs pairs))
         (n:=length pairs / 2) 0 (snd pair)) in Hle.
    2: {
      exact Hmedian_map_index.
    }
    rewrite !map_nth in Hle.
    rewrite Hnth_sorted in Hle.
    unfold acs_median_slot_number.
    rewrite <- acs_conductor_sorted_pair_slots.
    rewrite length_map.
    rewrite
      (nth_indep
         (List.map snd (acs_conductor_sorted_pairs pairs))
         (n:=length pairs / 2) 0 (snd pair)).
    2: {
      exact Hmedian_map_index.
    }
    rewrite map_nth.
    exact Hle.
  Qed.

  Lemma acs_conductor_sorted_pair_after_median
      pairs pair :
    pairs <> [] ->
    In pair
      (skipn
         (length pairs / 2)
         (acs_conductor_sorted_pairs pairs)) ->
    acs_median_slot_number (List.map snd pairs) <= snd pair.
  Proof.
    intros Hnonempty Hin.
    apply In_nth with (d := pair) in Hin.
    destruct Hin as [offset [Hoffset Hnth]].
    pose proof
      (StronglySorted_merge_sort
         (fun left right : Validator * nat => snd left <= snd right)
         pairs) as Hsorted_pairs.
    pose proof
      (StronglySorted_fmap
         snd
         (fun left right : Validator * nat => snd left <= snd right)
         Nat.le
         (acs_conductor_sorted_pairs pairs)
         (fun left right Hle => Hle)
         Hsorted_pairs) as Hsorted_slots.
    pose proof
      (Permutation_length (acs_conductor_sorted_pairs_permutation pairs))
      as Hlength.
    rewrite nth_skipn in Hnth.
    assert
      (Hmedian_index :
        length pairs / 2 < length (acs_conductor_sorted_pairs pairs)).
    {
      rewrite Hlength.
      apply Nat.div_lt.
      {
        destruct pairs as [| first rest].
        {
          exfalso.
          apply Hnonempty.
          reflexivity.
        }
        {
          simpl.
          lia.
        }
      }
      {
        lia.
      }
    }
    assert
      (Hpair_index :
        length pairs / 2 + offset <
          length (acs_conductor_sorted_pairs pairs)).
    {
      rewrite skipn_length in Hoffset.
      lia.
    }
    pose proof
      (strongly_sorted_nat_nth_le
         (values:=List.map snd (acs_conductor_sorted_pairs pairs))
         (i:=length pairs / 2)
         (j:=length pairs / 2 + offset)
         Hsorted_slots) as Hle.
    specialize (Hle (Nat.le_add_r _ _)).
    assert
      (Hpair_map_index :
        length pairs / 2 + offset <
          length (List.map snd (acs_conductor_sorted_pairs pairs))).
    {
      rewrite length_map.
      exact Hpair_index.
    }
    specialize (Hle Hpair_map_index).
    rewrite
      (nth_indep
         (List.map snd (acs_conductor_sorted_pairs pairs))
         (n:=length pairs / 2) 0 (snd pair)) in Hle.
    2: {
      rewrite length_map.
      exact Hmedian_index.
    }
    rewrite
      (nth_indep
         (List.map snd (acs_conductor_sorted_pairs pairs))
         (n:=length pairs / 2 + offset) 0 (snd pair)) in Hle.
    2: {
      exact Hpair_map_index.
    }
    rewrite !map_nth in Hle.
    rewrite Hnth in Hle.
    unfold acs_median_slot_number.
    rewrite <- acs_conductor_sorted_pair_slots.
    rewrite length_map.
    rewrite
      (nth_indep
         (List.map snd (acs_conductor_sorted_pairs pairs))
         (n:=length pairs / 2) 0 (snd pair)).
    2: {
      rewrite length_map.
      exact Hmedian_index.
    }
    rewrite map_nth.
    exact Hle.
  Qed.

  Lemma acs_median_slot_number_positive slots :
    slots <> [] ->
    (forall slot_no, In slot_no slots -> 0 < slot_no) ->
    0 < acs_median_slot_number slots.
  Proof.
    intros Hnonempty Hpositive.
    unfold acs_median_slot_number.
    apply Hpositive.
    eapply
      (Permutation_in
         (nth (length slots / 2) (merge_sort Nat.le slots) 0)
         (merge_sort_Permutation Nat.le slots)).
    {
      apply nth_In.
      pose proof
        (Permutation_length (merge_sort_Permutation Nat.le slots))
        as Hlength.
      rewrite Hlength.
      apply Nat.div_lt.
      {
        destruct slots as [| first rest].
        {
          exfalso.
          apply Hnonempty.
          reflexivity.
        }
        {
          simpl.
          lia.
        }
      }
      {
        lia.
      }
    }
  Qed.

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

  Lemma acs_conductor_range_from_prefix_closed
      first count low high :
    In high (acs_conductor_range_from first count) ->
    first <= low ->
    low <= high ->
    In low (acs_conductor_range_from first count).
  Proof.
    revert first low high.
    induction count as [| count IH]; intros first low high Hin Hfirst Hle.
    {
      simpl in Hin.
      contradiction.
    }
    {
      simpl in Hin.
      destruct Hin as [Heq | Hin].
      {
        subst high.
        assert (low = first) by lia.
        subst low.
        simpl.
        left.
        reflexivity.
      }
      {
        simpl.
        destruct (decide (low = first)) as [Heq | Hneq].
        {
          left.
          symmetry.
          exact Heq.
        }
        {
          right.
          eapply IH.
          {
            exact Hin.
          }
          {
            lia.
          }
          {
            exact Hle.
          }
        }
      }
    }
  Qed.

  Lemma acs_conductor_window_slots_prefix_closed
      (cfg : @AcsConductorConfig Validator)
      first low high :
    In high (acs_conductor_window_slots cfg first) ->
    first <= low ->
    low <= high ->
    In low (acs_conductor_window_slots cfg first).
  Proof.
    unfold acs_conductor_window_slots.
    apply acs_conductor_range_from_prefix_closed.
  Qed.

  Lemma acs_conductor_schedule_window_outputs_prefix_closed
      (cfg : @AcsConductorConfig Validator)
      now first low high :
    In high (acs_conductor_window_slots cfg first) ->
    first <= low ->
    low <= high ->
    exists low_not_before,
      In
        (AcsCOutputScheduleOpen (acs_slot_at cfg low) low_not_before)
        (acs_conductor_schedule_window_outputs cfg now first).
  Proof.
    intros Hin_high Hfirst Hle.
    exists (acs_conductor_schedule_time cfg now low).
    unfold acs_conductor_schedule_window_outputs.
    change
      (In
        (acs_conductor_schedule_open_output cfg now low)
        (List.map
           (acs_conductor_schedule_open_output cfg now)
           (acs_conductor_window_slots cfg first))).
    apply in_map.
    eapply acs_conductor_window_slots_prefix_closed.
    {
      exact Hin_high.
    }
    {
      exact Hfirst.
    }
    {
      exact Hle.
    }
  Qed.

  Lemma acs_conductor_schedule_window_outputs_slot_number_in
      (cfg : @AcsConductorConfig Validator)
      now first high not_before :
    acs_conductor_config_wf cfg ->
    0 < first ->
    0 < high ->
    In
      (AcsCOutputScheduleOpen (acs_slot_at cfg high) not_before)
      (acs_conductor_schedule_window_outputs cfg now first) ->
    In high (acs_conductor_window_slots cfg first).
  Proof.
    intros Hcfg Hfirst Hhigh Hin.
    unfold acs_conductor_schedule_window_outputs in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [scheduled_no [Hout Hin_scheduled]].
    unfold acs_conductor_schedule_open_output in Hout.
    inversion Hout as [[Hslot_eq Hdeadline_eq]].
    assert (Hscheduled_positive : 0 < scheduled_no).
    {
      eapply acs_conductor_window_slots_positive.
      {
        exact Hfirst.
      }
      {
        exact Hin_scheduled.
      }
    }
    destruct Hcfg as [_ [_ [Hslot_numbers _Hschedule]]].
    assert
      (Hnumbers :
        slot_number (acs_slot_at cfg scheduled_no) =
        slot_number (acs_slot_at cfg high)).
    {
      rewrite Hslot_eq.
      reflexivity.
    }
    rewrite Hslot_numbers in Hnumbers by exact Hscheduled_positive.
    rewrite Hslot_numbers in Hnumbers by exact Hhigh.
    subst scheduled_no.
    exact Hin_scheduled.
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

  Lemma acs_conductor_schedule_window_outputs_after_slot_start
      (cfg : @AcsConductorConfig Validator) now first s not_before :
    In (AcsCOutputScheduleOpen s not_before)
      (acs_conductor_schedule_window_outputs cfg now first) ->
    slot_start (acs_conductor_network_delta cfg) s +
    acs_conductor_clock_epsilon cfg <= not_before.
  Proof.
    unfold acs_conductor_schedule_window_outputs.
    intros Hin.
    apply in_map_iff in Hin.
    destruct Hin as [slot_no [Hout _Hin]].
    unfold acs_conductor_schedule_open_output in Hout.
    inversion Hout.
    subst s not_before.
    unfold acs_conductor_schedule_time, acs_conductor_slot_start.
    lia.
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

  Lemma acs_conductor_startup_schedule_open_after_slot_start
      (cfg : @AcsConductorConfig Validator) startup_time s not_before :
    acs_conductor_event_output
      (AcsCOutputScheduleOpen s not_before)
      (acs_conductor_startup_event cfg startup_time) ->
    slot_start (acs_conductor_network_delta cfg) s +
    acs_conductor_clock_epsilon cfg <= not_before.
  Proof.
    intros Hout.
    unfold acs_conductor_event_output in Hout.
    unfold acs_conductor_startup_event, acs_conductor_startup in Hout.
    simpl in Hout.
    change
      (In (AcsCOutputScheduleOpen s not_before)
        (acs_conductor_schedule_window_outputs cfg startup_time 1))
      in Hout.
    eapply acs_conductor_schedule_window_outputs_after_slot_start.
    exact Hout.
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

  Lemma acs_conductor_handle_input_schedule_open_after_slot_start
      (cfg : @AcsConductorConfig Validator)
      inp st outputs st' s not_before :
    acs_conductor_handle_input cfg inp st = (outputs, st') ->
    In (AcsCOutputScheduleOpen s not_before) outputs ->
    slot_start (acs_conductor_network_delta cfg) s +
    acs_conductor_clock_epsilon cfg <= not_before.
  Proof.
    intros Hhandle Hout.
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
          as [pending_pairs |] eqn:_Hlookup.
        {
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
            eapply acs_conductor_schedule_window_outputs_after_slot_start.
            exact HentryOut.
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
        eapply acs_conductor_schedule_window_outputs_after_slot_start.
        exact Hout.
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

  Lemma acs_conductor_schedules_after_slot_start_holds
      (cfg : @AcsConductorConfig Validator) startup_time inputs :
    acs_conductor_schedules_after_slot_start
      cfg (acs_conductor_execution cfg startup_time inputs).
  Proof.
    intros ev s not_before Hin Hout.
    apply acs_conductor_execution_event_consistent in Hin.
    destruct Hin as [[_Hnone Hstartup] | [inp [_Hinput Hhandle]]].
    {
      subst ev.
      eapply acs_conductor_startup_schedule_open_after_slot_start.
      exact Hout.
    }
    {
      eapply acs_conductor_handle_input_schedule_open_after_slot_start.
      {
        exact Hhandle.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Lemma acs_conductor_member_app_l slot xs ys :
    acs_conductor_member slot xs = true ->
    acs_conductor_member slot (xs ++ ys) = true.
  Proof.
    revert ys.
    induction xs as [| head rest IH]; intros ys Hmember.
    {
      simpl in Hmember.
      discriminate.
    }
    {
      simpl in Hmember.
      simpl.
      apply Bool.orb_true_iff in Hmember.
      apply Bool.orb_true_iff.
      destruct Hmember as [Hhead | Hrest].
      {
        left.
        exact Hhead.
      }
      {
        right.
        apply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma acs_conductor_member_app_singleton slot slots :
    acs_conductor_member slot (slots ++ [slot]) = true.
  Proof.
    induction slots as [| head rest IH].
    {
      simpl.
      case_bool_decide.
      {
        reflexivity.
      }
      {
        contradiction.
      }
    }
    {
      simpl.
      case_bool_decide.
      {
        reflexivity.
      }
      {
        simpl.
        exact IH.
      }
    }
  Qed.

  Lemma acs_conductor_member_add_slot_preserve slot added slots :
    acs_conductor_member slot slots = true ->
    acs_conductor_member
      slot (acs_conductor_add_slot added slots) = true.
  Proof.
    intros Hmember.
    unfold acs_conductor_add_slot.
    destruct (acs_conductor_member added slots).
    {
      exact Hmember.
    }
    {
      apply acs_conductor_member_app_l.
      exact Hmember.
    }
  Qed.

  Lemma acs_conductor_member_add_slot_same slot slots :
    acs_conductor_member
      slot (acs_conductor_add_slot slot slots) = true.
  Proof.
    unfold acs_conductor_add_slot.
    destruct (acs_conductor_member slot slots) eqn:Hmember.
    {
      exact Hmember.
    }
    {
      apply acs_conductor_member_app_singleton.
    }
  Qed.

  Lemma acs_conductor_member_true_in slot slots :
    acs_conductor_member slot slots = true ->
    In slot slots.
  Proof.
    induction slots as [| head rest IH]; simpl.
    {
      intros Hmember.
      discriminate.
    }
    {
      intros Hmember.
      apply Bool.orb_true_iff in Hmember.
      destruct Hmember as [Hhead | Hrest].
      {
        apply bool_decide_eq_true_1 in Hhead.
        left.
        symmetry.
        exact Hhead.
      }
      {
        right.
        apply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma acs_conductor_member_in_true slot slots :
    In slot slots ->
    acs_conductor_member slot slots = true.
  Proof.
    induction slots as [| head rest IH]; simpl.
    {
      intros [].
    }
    {
      intros [Hhead | Hrest].
      {
        subst head.
        apply Bool.orb_true_iff.
        left.
        apply bool_decide_eq_true_2.
        reflexivity.
      }
      {
        apply Bool.orb_true_iff.
        right.
        apply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma acs_conductor_member_add_slots_preserve slot new_slots slots :
    acs_conductor_member slot slots = true ->
    acs_conductor_member
      slot (acs_conductor_add_slots new_slots slots) = true.
  Proof.
    revert slots.
    induction new_slots as [| added rest IH]; intros slots Hmember.
    {
      exact Hmember.
    }
    {
      simpl.
      apply IH.
      apply acs_conductor_member_add_slot_preserve.
      exact Hmember.
    }
  Qed.

  Lemma acs_conductor_member_add_slots_new slot new_slots slots :
    In slot new_slots ->
    acs_conductor_member
      slot (acs_conductor_add_slots new_slots slots) = true.
  Proof.
    revert slots.
    induction new_slots as [| added rest IH]; intros slots Hin.
    {
      contradiction.
    }
    {
      simpl in Hin.
      destruct Hin as [Heq | Hin].
      {
        subst added.
        simpl.
        apply acs_conductor_member_add_slots_preserve.
        apply acs_conductor_member_add_slot_same.
      }
      {
        simpl.
        apply IH.
        exact Hin.
      }
    }
  Qed.

  Lemma acs_conductor_enter_window_schedule_output_member
      (cfg : @AcsConductorConfig Validator)
      now window pairs st outputs st' slot_no not_before :
    acs_conductor_config_wf cfg ->
    0 < acs_conductor_decision_first_slot cfg pairs ->
    0 < slot_no ->
    acs_conductor_enter_window cfg now window pairs st = (outputs, st') ->
    In
      (AcsCOutputScheduleOpen (acs_slot_at cfg slot_no) not_before)
      outputs ->
    acs_conductor_member slot_no (acs_scheduled_slots st') = true.
  Proof.
    intros Hcfg Hfirst_positive Hslot_positive Henter Hin.
    unfold acs_conductor_enter_window in Henter.
    inversion Henter; subst outputs st'; clear Henter.
    simpl.
    apply acs_conductor_member_add_slots_new.
    eapply acs_conductor_schedule_window_outputs_slot_number_in.
    {
      exact Hcfg.
    }
    {
      exact Hfirst_positive.
    }
    {
      exact Hslot_positive.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma acs_conductor_maybe_enter_decided_window_schedule_output_member
      (cfg : @AcsConductorConfig Validator)
      now window pairs st outputs st' slot_no not_before :
    acs_conductor_config_wf cfg ->
    0 < acs_conductor_decision_first_slot cfg pairs ->
    0 < slot_no ->
    acs_conductor_maybe_enter_decided_window
      cfg now window pairs st = (outputs, st') ->
    In
      (AcsCOutputScheduleOpen (acs_slot_at cfg slot_no) not_before)
      outputs ->
    acs_conductor_member slot_no (acs_scheduled_slots st') = true.
  Proof.
    intros Hcfg Hfirst_positive Hslot_positive Henter Hin.
    unfold acs_conductor_maybe_enter_decided_window in Henter.
    destruct
      (bool_decide (window = S (acs_current_window st)) &&
       acs_conductor_ready cfg st) eqn:Hready.
    {
      eapply acs_conductor_enter_window_schedule_output_member.
      {
        exact Hcfg.
      }
      {
        exact Hfirst_positive.
      }
      {
        exact Hslot_positive.
      }
      {
        exact Henter.
      }
      {
        exact Hin.
      }
    }
    {
      inversion Henter; subst outputs st'; clear Henter.
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma acs_conductor_after_decision_schedule_output_member
      (cfg : @AcsConductorConfig Validator)
      now window pairs st outputs st' slot_no not_before :
    acs_conductor_config_wf cfg ->
    0 < acs_conductor_decision_first_slot cfg pairs ->
    0 < slot_no ->
    acs_conductor_after_decision cfg window pairs now st =
      (outputs, st') ->
    In
      (AcsCOutputScheduleOpen (acs_slot_at cfg slot_no) not_before)
      outputs ->
    acs_conductor_member slot_no (acs_scheduled_slots st') = true.
  Proof.
    intros Hcfg Hfirst_positive Hslot_positive Hafter Hin.
    unfold acs_conductor_after_decision in Hafter.
    eapply acs_conductor_maybe_enter_decided_window_schedule_output_member.
    {
      exact Hcfg.
    }
    {
      exact Hfirst_positive.
    }
    {
      exact Hslot_positive.
    }
    {
      exact Hafter.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma acs_conductor_maybe_propose_no_schedule_output
      (cfg : @AcsConductorConfig Validator)
      now st outputs st' slot_no not_before :
    acs_conductor_maybe_propose cfg now st = (outputs, st') ->
    ~ In
      (AcsCOutputScheduleOpen (acs_slot_at cfg slot_no) not_before)
      outputs.
  Proof.
    intros Hpropose Hin.
    unfold acs_conductor_maybe_propose in Hpropose.
    destruct
      (acs_conductor_ready cfg st &&
       negb
         (acs_conductor_member
            (S (acs_current_window st)) (acs_proposed_windows st)));
      inversion Hpropose; subst outputs st'; clear Hpropose;
      simpl in Hin.
    {
      destruct Hin as [Hin | []].
      discriminate.
    }
    {
      contradiction.
    }
  Qed.

  Lemma acs_conductor_maybe_enter_pending_schedule_output_member
      (cfg : @AcsConductorConfig Validator)
      now st outputs st' slot_no not_before :
    acs_conductor_config_wf cfg ->
    acs_conductor_pending_decisions_positive cfg st ->
    0 < slot_no ->
    acs_conductor_maybe_enter_pending cfg now st = (outputs, st') ->
    In
      (AcsCOutputScheduleOpen (acs_slot_at cfg slot_no) not_before)
      outputs ->
    acs_conductor_member slot_no (acs_scheduled_slots st') = true.
  Proof.
    intros Hcfg Hpending Hslot_positive Henter Hin.
    unfold acs_conductor_maybe_enter_pending in Henter.
    destruct
      (acs_conductor_lookup_decision
         (S (acs_current_window st)) (acs_pending_decisions st))
      as [pairs |] eqn:Hlookup.
    {
      eapply acs_conductor_maybe_enter_decided_window_schedule_output_member.
      {
        exact Hcfg.
      }
      {
        exact (Hpending _ _ Hlookup).
      }
      {
        exact Hslot_positive.
      }
      {
        exact Henter.
      }
      {
        exact Hin.
      }
    }
    {
      inversion Henter; subst outputs st'; clear Henter.
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma acs_conductor_after_completion_schedule_output_member
      (cfg : @AcsConductorConfig Validator)
      completed_slot now st outputs st' slot_no not_before :
    acs_conductor_config_wf cfg ->
    acs_conductor_pending_decisions_positive cfg st ->
    0 < slot_no ->
    acs_conductor_after_completion cfg completed_slot now st =
      (outputs, st') ->
    In
      (AcsCOutputScheduleOpen (acs_slot_at cfg slot_no) not_before)
      outputs ->
    acs_conductor_member slot_no (acs_scheduled_slots st') = true.
  Proof.
    intros Hcfg Hpending Hslot_positive Hcompletion Hin.
    unfold acs_conductor_after_completion in Hcompletion.
    set
      (marked :=
        {|
          acs_current_window := acs_current_window st;
          acs_scheduled_slots := acs_scheduled_slots st;
          acs_completed_slots :=
            acs_conductor_add_slot
              completed_slot (acs_completed_slots st);
          acs_last_slots := acs_last_slots st;
          acs_proposed_windows := acs_proposed_windows st;
          acs_pending_decisions := acs_pending_decisions st;
        |})
      in Hcompletion.
    destruct
      (acs_conductor_maybe_propose cfg now marked)
      as [proposal_outputs proposed] eqn:Hpropose.
    destruct
      (acs_conductor_maybe_enter_pending cfg now proposed)
      as [entry_outputs entered] eqn:Henter.
    inversion Hcompletion; subst outputs st'; clear Hcompletion.
    apply in_app_iff in Hin.
    destruct Hin as [Hin_proposal | Hin_entry].
    {
      exfalso.
      eapply acs_conductor_maybe_propose_no_schedule_output.
      {
        exact Hpropose.
      }
      {
        exact Hin_proposal.
      }
    }
    {
      eapply
        (@acs_conductor_maybe_enter_pending_schedule_output_member
           cfg now proposed entry_outputs entered slot_no not_before).
      {
        exact Hcfg.
      }
      {
        pose proof
          (acs_conductor_maybe_propose_pending
             cfg now marked Hpropose)
          as Hproposed_pending.
        unfold acs_conductor_pending_decisions_positive in *.
        intros window pairs Hlookup.
        rewrite Hproposed_pending in Hlookup.
        subst marked.
        exact (Hpending window pairs Hlookup).
      }
      {
        exact Hslot_positive.
      }
      {
        exact Henter.
      }
      {
        exact Hin_entry.
      }
    }
  Qed.

  Lemma acs_conductor_schedule_window_outputs_no_propose
      (cfg : @AcsConductorConfig Validator) now first window slot :
    ~ In (AcsCOutputAcsPropose window slot)
      (acs_conductor_schedule_window_outputs cfg now first).
  Proof.
    intro Hin.
    unfold acs_conductor_schedule_window_outputs in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [slot_no [Hout _Hin]].
    unfold acs_conductor_schedule_open_output in Hout.
    discriminate.
  Qed.

  Lemma acs_conductor_maybe_enter_decided_window_no_propose
      (cfg : @AcsConductorConfig Validator)
      now decision_window pairs st outputs st' window slot :
    acs_conductor_maybe_enter_decided_window
      cfg now decision_window pairs st = (outputs, st') ->
    ~ In (AcsCOutputAcsPropose window slot) outputs.
  Proof.
    unfold acs_conductor_maybe_enter_decided_window.
    destruct
      (bool_decide (decision_window = S (acs_current_window st)) &&
        acs_conductor_ready cfg st).
    {
      unfold acs_conductor_enter_window.
      intros Hhandle Hout.
      inversion Hhandle.
      subst outputs st'.
      eapply acs_conductor_schedule_window_outputs_no_propose.
      exact Hout.
    }
    {
      intros Hhandle Hout.
      inversion Hhandle.
      subst outputs st'.
      contradiction.
    }
  Qed.

  Lemma acs_conductor_maybe_enter_pending_no_propose
      (cfg : @AcsConductorConfig Validator) now st outputs st' window slot :
    acs_conductor_maybe_enter_pending cfg now st = (outputs, st') ->
    ~ In (AcsCOutputAcsPropose window slot) outputs.
  Proof.
    unfold acs_conductor_maybe_enter_pending.
    destruct
      (acs_conductor_lookup_decision
        (S (acs_current_window st)) (acs_pending_decisions st))
      as [pairs |].
    {
      apply acs_conductor_maybe_enter_decided_window_no_propose.
    }
    {
      intros Hhandle Hout.
      inversion Hhandle.
      subst outputs st'.
      contradiction.
    }
  Qed.

  Lemma acs_conductor_after_decision_no_propose
      (cfg : @AcsConductorConfig Validator)
      decision_window pairs now st outputs st' window slot :
    acs_conductor_after_decision
      cfg decision_window pairs now st = (outputs, st') ->
    ~ In (AcsCOutputAcsPropose window slot) outputs.
  Proof.
    unfold acs_conductor_after_decision.
    apply acs_conductor_maybe_enter_decided_window_no_propose.
  Qed.

  Lemma acs_conductor_next_estimate_after_current_last
      (cfg : @AcsConductorConfig Validator) now st :
    acs_conductor_current_last st <
    acs_conductor_next_estimate cfg st now.
  Proof.
    unfold acs_conductor_next_estimate.
    case_bool_decide; lia.
  Qed.

  Lemma acs_conductor_next_estimate_contiguous
      (cfg : @AcsConductorConfig Validator) now st :
    acs_conductor_first_slot_oracle_correct cfg ->
    0 < acs_conductor_current_last st ->
    now <=
      acs_conductor_slot_start cfg (acs_conductor_current_last st) ->
    acs_conductor_next_estimate cfg st now =
      S (acs_conductor_current_last st).
  Proof.
    intros Horacle Hlast_positive Hbefore_last.
    pose proof (Horacle now)
      as [Hcandidate_positive
        [Hcandidate_start Hcandidate_minimal]].
    unfold acs_conductor_next_estimate.
    case_bool_decide as Hcandidate_before.
    {
      reflexivity.
    }
    {
      exfalso.
      apply Hcandidate_before.
      apply Nat.nlt_ge.
      intros Hlast_before_candidate.
      pose proof
        (Hcandidate_minimal
           (acs_conductor_current_last st)
           Hlast_positive Hlast_before_candidate)
        as Hlast_start.
      lia.
    }
  Qed.

  Lemma acs_conductor_maybe_propose_output_after_current_last
      (cfg : @AcsConductorConfig Validator)
      now st outputs st' window slot :
    acs_conductor_maybe_propose cfg now st = (outputs, st') ->
    In (AcsCOutputAcsPropose window slot) outputs ->
    acs_conductor_current_last st < slot.
  Proof.
    unfold acs_conductor_maybe_propose.
    destruct
      (acs_conductor_ready cfg st &&
        negb
          (acs_conductor_member
            (S (acs_current_window st)) (acs_proposed_windows st))).
    {
      intros Hhandle Hout.
      inversion Hhandle.
      subst outputs st'.
      simpl in Hout.
      destruct Hout as [Hout | Hout].
      {
        inversion Hout.
        subst window slot.
        apply acs_conductor_next_estimate_after_current_last.
      }
      {
        contradiction.
      }
    }
    {
      intros Hhandle Hout.
      inversion Hhandle.
      subst outputs st'.
      contradiction.
    }
  Qed.

  Lemma acs_conductor_maybe_propose_output_contiguous
      (cfg : @AcsConductorConfig Validator)
      now st outputs st' window slot :
    acs_conductor_first_slot_oracle_correct cfg ->
    0 < acs_conductor_current_last st ->
    now <=
      acs_conductor_slot_start cfg (acs_conductor_current_last st) ->
    acs_conductor_maybe_propose cfg now st = (outputs, st') ->
    In (AcsCOutputAcsPropose window slot) outputs ->
    slot = S (acs_conductor_current_last st).
  Proof.
    intros Horacle Hlast_positive Hbefore_last Hhandle Hout.
    unfold acs_conductor_maybe_propose in Hhandle.
    destruct
      (acs_conductor_ready cfg st &&
       negb
         (acs_conductor_member
            (S (acs_current_window st)) (acs_proposed_windows st))).
    {
      inversion Hhandle; subst outputs st'; clear Hhandle.
      simpl in Hout.
      destruct Hout as [Hout | []].
      inversion Hout; subst window slot.
      apply acs_conductor_next_estimate_contiguous;
        assumption.
    }
    {
      inversion Hhandle; subst outputs st'; clear Hhandle.
      contradiction.
    }
  Qed.

  Lemma acs_conductor_after_completion_proposal_after_current_last
      (cfg : @AcsConductorConfig Validator)
      completed_slot now st outputs st' window slot :
    acs_conductor_after_completion
      cfg completed_slot now st = (outputs, st') ->
    In (AcsCOutputAcsPropose window slot) outputs ->
    acs_conductor_current_last st < slot.
  Proof.
    intros Hhandle Hout.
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
    inversion Hhandle.
    subst outputs st'.
    apply in_app_or in Hout.
    destruct Hout as [Hproposal | Hentry].
    {
      change (acs_conductor_current_last st)
        with (acs_conductor_current_last marked).
      eapply acs_conductor_maybe_propose_output_after_current_last.
      {
        exact Hpropose.
      }
      {
        exact Hproposal.
      }
    }
    {
      exfalso.
      eapply acs_conductor_maybe_enter_pending_no_propose.
      {
        exact Henter.
      }
      {
        exact Hentry.
      }
    }
  Qed.

  Lemma acs_conductor_after_completion_proposal_contiguous
      (cfg : @AcsConductorConfig Validator)
      completed_slot now st outputs st' window slot :
    acs_conductor_first_slot_oracle_correct cfg ->
    0 < acs_conductor_current_last st ->
    now <=
      acs_conductor_slot_start cfg (acs_conductor_current_last st) ->
    acs_conductor_after_completion
      cfg completed_slot now st = (outputs, st') ->
    In (AcsCOutputAcsPropose window slot) outputs ->
    slot = S (acs_conductor_current_last st).
  Proof.
    intros Horacle Hlast_positive Hbefore_last Hhandle Hout.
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
    destruct Hout as [Hproposal | Hentry].
    {
      change (slot = S (acs_conductor_current_last marked)).
      eapply acs_conductor_maybe_propose_output_contiguous.
      {
        exact Horacle.
      }
      {
        exact Hlast_positive.
      }
      {
        exact Hbefore_last.
      }
      {
        exact Hpropose.
      }
      {
        exact Hproposal.
      }
    }
    {
      exfalso.
      eapply acs_conductor_maybe_enter_pending_no_propose.
      {
        exact Henter.
      }
      {
        exact Hentry.
      }
    }
  Qed.

  Lemma acs_conductor_handle_input_proposal_after_current_last
      (cfg : @AcsConductorConfig Validator)
      inp st outputs st' window slot :
    acs_conductor_handle_input cfg inp st = (outputs, st') ->
    In (AcsCOutputAcsPropose window slot) outputs ->
    acs_conductor_current_last st < slot.
  Proof.
    intros Hhandle Hout.
    destruct inp as [completed_slot now | decision_window pairs now].
    {
      eapply acs_conductor_after_completion_proposal_after_current_last.
      {
        exact Hhandle.
      }
      {
        exact Hout.
      }
    }
    {
      exfalso.
      eapply acs_conductor_after_decision_no_propose.
      {
        exact Hhandle.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Lemma acs_conductor_maybe_enter_decided_window_proposed_windows
      (cfg : @AcsConductorConfig Validator) now window pairs st outputs st' :
    acs_conductor_maybe_enter_decided_window
      cfg now window pairs st = (outputs, st') ->
    acs_proposed_windows st' = acs_proposed_windows st.
  Proof.
    unfold acs_conductor_maybe_enter_decided_window.
    destruct
      (bool_decide (window = S (acs_current_window st)) &&
        acs_conductor_ready cfg st).
    {
      unfold acs_conductor_enter_window.
      intro Hhandle.
      inversion Hhandle.
      reflexivity.
    }
    {
      intro Hhandle.
      inversion Hhandle.
      reflexivity.
    }
  Qed.

  Lemma acs_conductor_maybe_enter_pending_proposed_windows
      (cfg : @AcsConductorConfig Validator) now st outputs st' :
    acs_conductor_maybe_enter_pending cfg now st = (outputs, st') ->
    acs_proposed_windows st' = acs_proposed_windows st.
  Proof.
    unfold acs_conductor_maybe_enter_pending.
    destruct
      (acs_conductor_lookup_decision
        (S (acs_current_window st)) (acs_pending_decisions st))
      as [pairs |].
    {
      apply acs_conductor_maybe_enter_decided_window_proposed_windows.
    }
    {
      intro Hhandle.
      inversion Hhandle.
      reflexivity.
    }
  Qed.

  Lemma acs_conductor_maybe_propose_seen_preserved
      (cfg : @AcsConductorConfig Validator) now st outputs st' window :
    acs_conductor_member window (acs_proposed_windows st) = true ->
    acs_conductor_maybe_propose cfg now st = (outputs, st') ->
    acs_conductor_member window (acs_proposed_windows st') = true.
  Proof.
    intros Hseen.
    unfold acs_conductor_maybe_propose.
    destruct
      (acs_conductor_ready cfg st &&
        negb
          (acs_conductor_member
            (S (acs_current_window st)) (acs_proposed_windows st))).
    {
      intro Hhandle.
      inversion Hhandle.
      subst outputs st'.
      apply acs_conductor_member_add_slot_preserve.
      exact Hseen.
    }
    {
      intro Hhandle.
      inversion Hhandle.
      subst outputs st'.
      exact Hseen.
    }
  Qed.

  Lemma acs_conductor_after_completion_seen_preserved
      (cfg : @AcsConductorConfig Validator)
      completed_slot now st outputs st' window :
    acs_conductor_member window (acs_proposed_windows st) = true ->
    acs_conductor_after_completion
      cfg completed_slot now st = (outputs, st') ->
    acs_conductor_member window (acs_proposed_windows st') = true.
  Proof.
    intros Hseen Hhandle.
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
    pose proof
      (@acs_conductor_maybe_propose_seen_preserved
         cfg now marked proposal_outputs proposed window Hseen Hpropose)
      as Hproposed.
    pose proof
      (@acs_conductor_maybe_enter_pending_proposed_windows
         cfg now proposed entry_outputs entered Henter)
      as Hentered.
    rewrite Hentered.
    exact Hproposed.
  Qed.

  Lemma acs_conductor_after_decision_seen_preserved
      (cfg : @AcsConductorConfig Validator)
      decision_window pairs now st outputs st' window :
    acs_conductor_member window (acs_proposed_windows st) = true ->
    acs_conductor_after_decision
      cfg decision_window pairs now st = (outputs, st') ->
    acs_conductor_member window (acs_proposed_windows st') = true.
  Proof.
    intros Hseen Hhandle.
    unfold acs_conductor_after_decision in Hhandle.
    set
      (recorded :=
        {|
          acs_current_window := acs_current_window st;
          acs_scheduled_slots := acs_scheduled_slots st;
          acs_completed_slots := acs_completed_slots st;
          acs_last_slots := acs_last_slots st;
          acs_proposed_windows := acs_proposed_windows st;
          acs_pending_decisions :=
            (decision_window, pairs) :: acs_pending_decisions st;
        |})
      in *.
    pose proof
      (@acs_conductor_maybe_enter_decided_window_proposed_windows
         cfg now decision_window pairs recorded outputs st' Hhandle)
      as Hproposed.
    rewrite Hproposed.
    exact Hseen.
  Qed.

  Lemma acs_conductor_handle_input_seen_preserved
      (cfg : @AcsConductorConfig Validator)
      inp st outputs st' window :
    acs_conductor_member window (acs_proposed_windows st) = true ->
    acs_conductor_handle_input cfg inp st = (outputs, st') ->
    acs_conductor_member window (acs_proposed_windows st') = true.
  Proof.
    intros Hseen Hhandle.
    destruct inp as [completed_slot now | decision_window pairs now].
    {
      eapply acs_conductor_after_completion_seen_preserved.
      {
        exact Hseen.
      }
      {
        exact Hhandle.
      }
    }
    {
      eapply acs_conductor_after_decision_seen_preserved.
      {
        exact Hseen.
      }
      {
        exact Hhandle.
      }
    }
  Qed.

  Lemma acs_conductor_maybe_propose_no_proposal_for_seen
      (cfg : @AcsConductorConfig Validator) now st outputs st' window slot :
    acs_conductor_member window (acs_proposed_windows st) = true ->
    acs_conductor_maybe_propose cfg now st = (outputs, st') ->
    ~ In (AcsCOutputAcsPropose window slot) outputs.
  Proof.
    intros Hseen.
    unfold acs_conductor_maybe_propose.
    destruct
      (acs_conductor_ready cfg st &&
        negb
          (acs_conductor_member
            (S (acs_current_window st)) (acs_proposed_windows st)))
      eqn:Hguard.
    {
      intros Hhandle Hout.
      inversion Hhandle.
      subst outputs st'.
      simpl in Hout.
      destruct Hout as [Hout | Hout].
      {
        inversion Hout.
        subst window slot.
        apply Bool.andb_true_iff in Hguard.
        destruct Hguard as [_ Hnot_seen].
        rewrite Hseen in Hnot_seen.
        discriminate.
      }
      {
        contradiction.
      }
    }
    {
      intros Hhandle Hout.
      inversion Hhandle.
      subst outputs st'.
      contradiction.
    }
  Qed.

  Lemma acs_conductor_after_completion_no_proposal_for_seen
      (cfg : @AcsConductorConfig Validator)
      completed_slot now st outputs st' window slot :
    acs_conductor_member window (acs_proposed_windows st) = true ->
    acs_conductor_after_completion
      cfg completed_slot now st = (outputs, st') ->
    ~ In (AcsCOutputAcsPropose window slot) outputs.
  Proof.
    intros Hseen Hhandle Hout.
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
    destruct Hout as [Hproposal | Hentry].
    {
      eapply
        (@acs_conductor_maybe_propose_no_proposal_for_seen
           cfg now marked proposal_outputs proposed window slot).
      {
        exact Hseen.
      }
      {
        exact Hpropose.
      }
      {
        exact Hproposal.
      }
    }
    {
      eapply acs_conductor_maybe_enter_pending_no_propose.
      {
        exact Henter.
      }
      {
        exact Hentry.
      }
    }
  Qed.

  Lemma acs_conductor_handle_input_no_proposal_for_seen
      (cfg : @AcsConductorConfig Validator)
      inp st outputs st' window slot :
    acs_conductor_member window (acs_proposed_windows st) = true ->
    acs_conductor_handle_input cfg inp st = (outputs, st') ->
    ~ In (AcsCOutputAcsPropose window slot) outputs.
  Proof.
    intros Hseen Hhandle.
    destruct inp as [completed_slot now | decision_window pairs now].
    {
      eapply acs_conductor_after_completion_no_proposal_for_seen.
      {
        exact Hseen.
      }
      {
        exact Hhandle.
      }
    }
    {
      eapply acs_conductor_after_decision_no_propose.
      exact Hhandle.
    }
  Qed.

  Lemma acs_conductor_maybe_propose_proposal_seen_after
      (cfg : @AcsConductorConfig Validator) now st outputs st' window slot :
    acs_conductor_maybe_propose cfg now st = (outputs, st') ->
    In (AcsCOutputAcsPropose window slot) outputs ->
    acs_conductor_member window (acs_proposed_windows st') = true.
  Proof.
    unfold acs_conductor_maybe_propose.
    destruct
      (acs_conductor_ready cfg st &&
        negb
          (acs_conductor_member
            (S (acs_current_window st)) (acs_proposed_windows st))).
    {
      intros Hhandle Hout.
      inversion Hhandle.
      subst outputs st'.
      simpl in Hout.
      destruct Hout as [Hout | Hout].
      {
        inversion Hout.
        subst window slot.
        apply acs_conductor_member_add_slot_same.
      }
      {
        contradiction.
      }
    }
    {
      intros Hhandle Hout.
      inversion Hhandle.
      subst outputs st'.
      contradiction.
    }
  Qed.

  Lemma acs_conductor_after_completion_proposal_seen_after
      (cfg : @AcsConductorConfig Validator)
      completed_slot now st outputs st' window slot :
    acs_conductor_after_completion
      cfg completed_slot now st = (outputs, st') ->
    In (AcsCOutputAcsPropose window slot) outputs ->
    acs_conductor_member window (acs_proposed_windows st') = true.
  Proof.
    intros Hhandle Hout.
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
    destruct Hout as [Hproposal | Hentry].
    {
      pose proof
        (@acs_conductor_maybe_enter_pending_proposed_windows
           cfg now proposed entry_outputs entered Henter)
        as Hentered.
      rewrite Hentered.
      eapply acs_conductor_maybe_propose_proposal_seen_after.
      {
        exact Hpropose.
      }
      {
        exact Hproposal.
      }
    }
    {
      exfalso.
      eapply acs_conductor_maybe_enter_pending_no_propose.
      {
        exact Henter.
      }
      {
        exact Hentry.
      }
    }
  Qed.

  Lemma acs_conductor_handle_input_proposal_seen_after
      (cfg : @AcsConductorConfig Validator)
      inp st outputs st' window slot :
    acs_conductor_handle_input cfg inp st = (outputs, st') ->
    In (AcsCOutputAcsPropose window slot) outputs ->
    acs_conductor_member window (acs_proposed_windows st') = true.
  Proof.
    intros Hhandle Hout.
    destruct inp as [completed_slot now | decision_window pairs now].
    {
      eapply acs_conductor_after_completion_proposal_seen_after.
      {
        exact Hhandle.
      }
      {
        exact Hout.
      }
    }
    {
      exfalso.
      eapply acs_conductor_after_decision_no_propose.
      {
        exact Hhandle.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Lemma acs_conductor_maybe_propose_proposal_output_unique
      (cfg : @AcsConductorConfig Validator)
      now st outputs st' window slot1 slot2 :
    acs_conductor_maybe_propose cfg now st = (outputs, st') ->
    In (AcsCOutputAcsPropose window slot1) outputs ->
    In (AcsCOutputAcsPropose window slot2) outputs ->
    slot1 = slot2.
  Proof.
    unfold acs_conductor_maybe_propose.
    destruct
      (acs_conductor_ready cfg st &&
        negb
          (acs_conductor_member
            (S (acs_current_window st)) (acs_proposed_windows st))).
    {
      intros Hhandle Hout1 Hout2.
      inversion Hhandle.
      subst outputs st'.
      simpl in Hout1, Hout2.
      destruct Hout1 as [Hout1 | Hout1].
      {
        destruct Hout2 as [Hout2 | Hout2].
        {
          inversion Hout1.
          inversion Hout2.
          reflexivity.
        }
        {
          contradiction.
        }
      }
      {
        contradiction.
      }
    }
    {
      intros Hhandle Hout1 _Hout2.
      inversion Hhandle.
      subst outputs st'.
      contradiction.
    }
  Qed.

  Lemma acs_conductor_after_completion_proposal_output_unique
      (cfg : @AcsConductorConfig Validator)
      completed_slot now st outputs st' window slot1 slot2 :
    acs_conductor_after_completion
      cfg completed_slot now st = (outputs, st') ->
    In (AcsCOutputAcsPropose window slot1) outputs ->
    In (AcsCOutputAcsPropose window slot2) outputs ->
    slot1 = slot2.
  Proof.
    intros Hhandle Hout1 Hout2.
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
    apply in_app_or in Hout1.
    apply in_app_or in Hout2.
    destruct Hout1 as [Hproposal1 | Hentry1].
    {
      destruct Hout2 as [Hproposal2 | Hentry2].
      {
        eapply acs_conductor_maybe_propose_proposal_output_unique.
        {
          exact Hpropose.
        }
        {
          exact Hproposal1.
        }
        {
          exact Hproposal2.
        }
      }
      {
        exfalso.
        eapply acs_conductor_maybe_enter_pending_no_propose.
        {
          exact Henter.
        }
        {
          exact Hentry2.
        }
      }
    }
    {
      exfalso.
      eapply acs_conductor_maybe_enter_pending_no_propose.
      {
        exact Henter.
      }
      {
        exact Hentry1.
      }
    }
  Qed.

  Lemma acs_conductor_handle_input_proposal_output_unique
      (cfg : @AcsConductorConfig Validator)
      inp st outputs st' window slot1 slot2 :
    acs_conductor_handle_input cfg inp st = (outputs, st') ->
    In (AcsCOutputAcsPropose window slot1) outputs ->
    In (AcsCOutputAcsPropose window slot2) outputs ->
    slot1 = slot2.
  Proof.
    intros Hhandle Hout1 Hout2.
    destruct inp as [completed_slot now | decision_window pairs now].
    {
      eapply acs_conductor_after_completion_proposal_output_unique.
      {
        exact Hhandle.
      }
      {
        exact Hout1.
      }
      {
        exact Hout2.
      }
    }
    {
      exfalso.
      eapply acs_conductor_after_decision_no_propose.
      {
        exact Hhandle.
      }
      {
        exact Hout1.
      }
    }
  Qed.

  Lemma acs_conductor_execution_from_no_proposal_for_seen
      (cfg : @AcsConductorConfig Validator) st inputs window :
    acs_conductor_member window (acs_proposed_windows st) = true ->
    forall ev slot,
      In ev (acs_conductor_execution_from cfg st inputs) ->
      acs_conductor_event_output
        (AcsCOutputAcsPropose window slot) ev ->
      False.
  Proof.
    revert st.
    induction inputs as [| inp rest IH]; intros st Hseen ev slot Hin Hout.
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
        unfold acs_conductor_event_output in Hout.
        eapply acs_conductor_handle_input_no_proposal_for_seen.
        {
          exact Hseen.
        }
        {
          exact Hhandle.
        }
        {
          exact Hout.
        }
      }
      {
        eapply IH.
        {
          eapply acs_conductor_handle_input_seen_preserved.
          {
            exact Hseen.
          }
          {
            exact Hhandle.
          }
        }
        {
          exact Hin.
        }
        {
          exact Hout.
        }
      }
    }
  Qed.

  Lemma acs_conductor_execution_from_proposal_integrity
      (cfg : @AcsConductorConfig Validator) st inputs :
    forall ev1 ev2 window slot1 slot2,
      In ev1 (acs_conductor_execution_from cfg st inputs) ->
      In ev2 (acs_conductor_execution_from cfg st inputs) ->
      acs_conductor_event_output
        (AcsCOutputAcsPropose window slot1) ev1 ->
      acs_conductor_event_output
        (AcsCOutputAcsPropose window slot2) ev2 ->
      slot1 = slot2.
  Proof.
    revert st.
    induction inputs as [| inp rest IH];
      intros st ev1 ev2 window slot1 slot2 Hin1 Hin2 Hout1 Hout2.
    {
      simpl in Hin1.
      contradiction.
    }
    {
      simpl in Hin1, Hin2.
      destruct
        (acs_conductor_handle_input cfg inp st)
        as [outputs st'] eqn:Hhandle.
      destruct Hin1 as [Hev1 | Hin1];
        destruct Hin2 as [Hev2 | Hin2].
      {
        subst ev1 ev2.
        unfold acs_conductor_event_output in Hout1, Hout2.
        eapply acs_conductor_handle_input_proposal_output_unique.
        {
          exact Hhandle.
        }
        {
          exact Hout1.
        }
        {
          exact Hout2.
        }
      }
      {
        subst ev1.
        unfold acs_conductor_event_output in Hout1.
        pose proof
          (@acs_conductor_handle_input_proposal_seen_after
             cfg inp st outputs st' window slot1 Hhandle Hout1)
          as Hseen.
        exfalso.
        eapply acs_conductor_execution_from_no_proposal_for_seen.
        {
          exact Hseen.
        }
        {
          exact Hin2.
        }
        {
          exact Hout2.
        }
      }
      {
        subst ev2.
        unfold acs_conductor_event_output in Hout2.
        pose proof
          (@acs_conductor_handle_input_proposal_seen_after
             cfg inp st outputs st' window slot2 Hhandle Hout2)
          as Hseen.
        exfalso.
        eapply acs_conductor_execution_from_no_proposal_for_seen.
        {
          exact Hseen.
        }
        {
          exact Hin1.
        }
        {
          exact Hout1.
        }
      }
      {
        eapply IH.
        {
          exact Hin1.
        }
        {
          exact Hin2.
        }
        {
          exact Hout1.
        }
        {
          exact Hout2.
        }
      }
    }
  Qed.

  Lemma acs_conductor_startup_no_propose
      (cfg : @AcsConductorConfig Validator) startup_time window slot :
    ~ acs_conductor_event_output
        (AcsCOutputAcsPropose window slot)
        (acs_conductor_startup_event cfg startup_time).
  Proof.
    unfold acs_conductor_event_output.
    unfold acs_conductor_startup_event, acs_conductor_startup.
    simpl.
    apply acs_conductor_schedule_window_outputs_no_propose.
  Qed.

  Lemma acs_conductor_acs_proposal_integrity_holds
      (cfg : @AcsConductorConfig Validator) startup_time inputs :
    acs_conductor_acs_proposal_integrity
      (acs_conductor_execution cfg startup_time inputs).
  Proof.
    intros ev1 ev2 window slot1 slot2 Hin1 Hin2 Hout1 Hout2.
    unfold acs_conductor_execution in Hin1, Hin2.
    destruct (acs_conductor_startup cfg startup_time) as [outputs st'].
    simpl in Hin1, Hin2.
    destruct Hin1 as [Hev1 | Hin1];
      destruct Hin2 as [Hev2 | Hin2].
    {
      subst ev1 ev2.
      exfalso.
      eapply acs_conductor_startup_no_propose.
      exact Hout1.
    }
    {
      subst ev1.
      exfalso.
      eapply acs_conductor_startup_no_propose.
      exact Hout1.
    }
    {
      subst ev2.
      exfalso.
      eapply acs_conductor_startup_no_propose.
      exact Hout2.
    }
    {
      eapply acs_conductor_execution_from_proposal_integrity.
      {
        exact Hin1.
      }
      {
        exact Hin2.
      }
      {
        exact Hout1.
      }
      {
        exact Hout2.
      }
    }
  Qed.

  Theorem acs_conductor_safety_statement_holds :
    @acs_conductor_safety_statement Validator.
  Proof.
    intros cfg Honest startup_time inputs.
    unfold acs_conductor_safety_property.
    intros Henv.
    split.
    {
      eapply acs_conductor_schedules_canonical_slots_holds.
      exact Henv.
    }
    split.
    {
      apply acs_conductor_schedules_after_slot_start_holds.
    }
    {
      apply acs_conductor_acs_proposal_integrity_holds.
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

  Lemma acs_conductor_maybe_propose_current_window
      (cfg : @AcsConductorConfig Validator)
      (now : LocalTime)
      (st st' : StateT)
      (outputs : list OutputT) :
    acs_conductor_maybe_propose cfg now st = (outputs, st') ->
    acs_current_window st' = acs_current_window st.
  Proof.
    unfold acs_conductor_maybe_propose.
    destruct
      (acs_conductor_ready cfg st &&
       negb
         (acs_conductor_member
            (S (acs_current_window st)) (acs_proposed_windows st)));
      intros Hstep;
      inversion Hstep;
      reflexivity.
  Qed.

  Lemma acs_conductor_maybe_enter_decided_window_current_window_step
      (cfg : @AcsConductorConfig Validator)
      (now window : nat)
      (pairs : list (Validator * nat))
      (st st' : StateT)
      (outputs : list OutputT) :
    acs_conductor_maybe_enter_decided_window
      cfg now window pairs st = (outputs, st') ->
    acs_current_window st' = acs_current_window st \/
    acs_current_window st' = S (acs_current_window st).
  Proof.
    unfold acs_conductor_maybe_enter_decided_window.
    case_bool_decide as Hwindow.
    {
      simpl.
      destruct (acs_conductor_ready cfg st) eqn:_Hready.
      {
        unfold acs_conductor_enter_window.
        intros Hstep.
        inversion Hstep; subst; clear Hstep.
        right.
        reflexivity.
      }
      {
        intros Hstep.
        inversion Hstep; subst; clear Hstep.
        left.
        reflexivity.
      }
    }
    {
      simpl.
      intros Hstep.
      inversion Hstep; subst; clear Hstep.
      left.
      reflexivity.
    }
  Qed.

  Lemma acs_conductor_maybe_enter_pending_current_window_step
      (cfg : @AcsConductorConfig Validator)
      (now : LocalTime)
      (st st' : StateT)
      (outputs : list OutputT) :
    acs_conductor_maybe_enter_pending cfg now st = (outputs, st') ->
    acs_current_window st' = acs_current_window st \/
    acs_current_window st' = S (acs_current_window st).
  Proof.
    unfold acs_conductor_maybe_enter_pending.
    destruct
      (acs_conductor_lookup_decision
         (S (acs_current_window st)) (acs_pending_decisions st))
      as [pairs |] eqn:_Hlookup.
    {
      apply acs_conductor_maybe_enter_decided_window_current_window_step.
    }
    {
      intros Hstep.
      inversion Hstep; subst; clear Hstep.
      left.
      reflexivity.
    }
  Qed.

  Lemma acs_conductor_after_decision_current_window_step
      (cfg : @AcsConductorConfig Validator)
      (window : nat)
      (pairs : list (Validator * nat))
      (now : LocalTime)
      (st st' : StateT)
      (outputs : list OutputT) :
    acs_conductor_after_decision cfg window pairs now st =
      (outputs, st') ->
    acs_current_window st' = acs_current_window st \/
    acs_current_window st' = S (acs_current_window st).
  Proof.
    unfold acs_conductor_after_decision.
    intros Hstep.
    set
      (recorded :=
        {|
          acs_current_window := acs_current_window st;
          acs_scheduled_slots := acs_scheduled_slots st;
          acs_completed_slots := acs_completed_slots st;
          acs_last_slots := acs_last_slots st;
          acs_proposed_windows := acs_proposed_windows st;
          acs_pending_decisions :=
            (window, pairs) :: acs_pending_decisions st;
        |}) in Hstep.
    pose proof
      (@acs_conductor_maybe_enter_decided_window_current_window_step
         cfg now window pairs recorded st' outputs Hstep) as Hcurrent.
    subst recorded.
    simpl in Hcurrent.
    exact Hcurrent.
  Qed.

  Lemma acs_conductor_after_completion_current_window_step
      (cfg : @AcsConductorConfig Validator)
      (completed_slot : nat)
      (now : LocalTime)
      (st st' : StateT)
      (outputs : list OutputT) :
    acs_conductor_after_completion cfg completed_slot now st =
      (outputs, st') ->
    acs_current_window st' = acs_current_window st \/
    acs_current_window st' = S (acs_current_window st).
  Proof.
    unfold acs_conductor_after_completion.
    set
      (marked :=
        {|
          acs_current_window := acs_current_window st;
          acs_scheduled_slots := acs_scheduled_slots st;
          acs_completed_slots :=
            acs_conductor_add_slot
              completed_slot (acs_completed_slots st);
          acs_last_slots := acs_last_slots st;
          acs_proposed_windows := acs_proposed_windows st;
          acs_pending_decisions := acs_pending_decisions st;
        |}).
    destruct (acs_conductor_maybe_propose cfg now marked)
      as [proposal_outputs proposed] eqn:Hpropose.
    destruct (acs_conductor_maybe_enter_pending cfg now proposed)
      as [entry_outputs entered] eqn:Henter.
    intros Hstep.
    inversion Hstep; subst outputs st'; clear Hstep.
    pose proof
      (@acs_conductor_maybe_propose_current_window
         cfg now marked proposed proposal_outputs Hpropose)
      as Hproposed_current.
    pose proof
      (@acs_conductor_maybe_enter_pending_current_window_step
         cfg now proposed entered entry_outputs Henter)
      as Hentered_current.
    subst marked.
    simpl in Hproposed_current.
    destruct Hentered_current as [Hsame | Hsucc].
    {
      left.
      rewrite Hsame.
      exact Hproposed_current.
    }
    {
      right.
      rewrite Hsucc.
      rewrite Hproposed_current.
      reflexivity.
    }
  Qed.

  Lemma acs_conductor_handle_input_current_window_step
      (cfg : @AcsConductorConfig Validator)
      (inp : InputT)
      (st st' : StateT)
      (outputs : list OutputT) :
    acs_conductor_handle_input cfg inp st = (outputs, st') ->
    acs_current_window st' = acs_current_window st \/
    acs_current_window st' = S (acs_current_window st).
  Proof.
    destruct inp as [completed_slot now | window pairs now].
    {
      apply acs_conductor_after_completion_current_window_step.
    }
    {
      apply acs_conductor_after_decision_current_window_step.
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

  Theorem acs_conductor_correctness_statement_holds :
    @acs_conductor_correctness_statement Validator.
  Proof.
    unfold acs_conductor_correctness_statement.
    split.
    {
      apply acs_conductor_safety_statement_holds.
    }
    {
      apply acs_conductor_liveness_statement_holds.
    }
  Qed.
End McpConductorAcsTheoremProofs.
