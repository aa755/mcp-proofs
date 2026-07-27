(**
  Concrete periodic configuration for the executable ACS/median Conductor.

  The paper fixes one public slot every [slot_period] units of physical time
  and asks Conductor to choose the first slot whose starting time is not before
  the current local-clock reading.  [periodic_slot_schedule] and
  [periodic_first_slot_starting_at_or_after] implement those two operations.
  The main theorem, [periodic_conductor_config_first_slot_oracle_correct],
  proves the search contract consumed by the Conductor proofs; it is therefore
  an implementation theorem, not an assumption of the public composition.

  Most names in these HTML files are hyperlinks to their definitions.
*)

From Stdlib Require Import Arith List Lia.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_statements.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpConductorPeriodicConfig.
  Context {Validator : Type}.
  Context `{!EqDecision Validator}.

  Let SlotT : Type := @Slot Validator.

  (**
    Canonical fixed-period slot [slot_no].  Slot 1 starts at physical time 0;
    hence its deadline is exactly [network_delta].  Every following slot starts
    [slot_period] time units after its predecessor.
  *)
  Definition periodic_slot_schedule
      (network_delta slot_period : nat)
      (slot_proposers_at : nat -> list Validator)
      (slot_no : nat) : SlotT :=
    {|
      slot_number := slot_no;
      slot_deadline :=
        network_delta + (slot_no - 1) * slot_period;
      slot_proposers := slot_proposers_at slot_no;
    |}.

  (**
    First slot whose periodic starting time is at least [now].  For positive
    [now], division of [now - 1] identifies the period containing the instant;
    the following slot is the first one that has not started yet.  The special
    case [now = 0] returns slot 1.
  *)
  Definition periodic_first_slot_starting_at_or_after
      (slot_period now : nat) : nat :=
    match now with
    | 0 => 1
    | S before_now => S (S (before_now / slot_period))
    end.

  (**
    Closed executable Conductor configuration for a periodic public schedule.
    The only remaining function is the public proposer assignment; the slot
    search is the arithmetic operation defined above.
  *)
  Definition periodic_conductor_config
      (window_size readiness_threshold network_delta clock_epsilon
       slot_period : nat)
      (slot_proposers_at : nat -> list Validator)
      : @AcsConductorConfig Validator :=
    {|
      acs_conductor_window_size := window_size;
      acs_conductor_readiness_threshold := readiness_threshold;
      acs_conductor_network_delta := network_delta;
      acs_conductor_clock_epsilon := clock_epsilon;
      acs_slot_at :=
        periodic_slot_schedule
          network_delta slot_period slot_proposers_at;
      acs_first_slot_starting_at_or_after :=
        periodic_first_slot_starting_at_or_after slot_period;
    |}.

  Lemma periodic_slot_schedule_number
      network_delta slot_period slot_proposers_at slot_no :
    slot_number
      (periodic_slot_schedule
         network_delta slot_period slot_proposers_at slot_no) = slot_no.
  Proof.
    reflexivity.
  Qed.

  Lemma periodic_slot_schedule_start
      network_delta slot_period slot_proposers_at slot_no :
    slot_start network_delta
      (periodic_slot_schedule
         network_delta slot_period slot_proposers_at slot_no) =
    (slot_no - 1) * slot_period.
  Proof.
    unfold periodic_slot_schedule, slot_start.
    simpl.
    rewrite Nat.add_comm.
    apply Nat.add_sub.
  Qed.

  Lemma periodic_first_slot_start_upper
      network_delta slot_period slot_proposers_at now :
    0 < slot_period ->
    slot_start network_delta
      (periodic_slot_schedule
         network_delta slot_period slot_proposers_at
         (periodic_first_slot_starting_at_or_after slot_period now)) <
    now + slot_period.
  Proof.
    intros Hperiod.
    destruct now as [|before_now].
    {
      cbn [periodic_first_slot_starting_at_or_after].
      rewrite periodic_slot_schedule_start.
      cbn.
      lia.
    }
    {
      assert (Hperiod_nonzero : slot_period <> 0) by lia.
      pose proof
        (Nat.div_mod before_now slot_period Hperiod_nonzero)
        as Hdivide.
      pose proof
        (Nat.mod_upper_bound before_now slot_period Hperiod_nonzero)
        as Hremainder.
      cbn [periodic_first_slot_starting_at_or_after].
      rewrite periodic_slot_schedule_start.
      lia.
    }
  Qed.

  Lemma periodic_slot_schedule_wf
      (network_delta slot_period : nat)
      (slot_proposers_at : nat -> list Validator) :
    (forall slot_no,
      0 < slot_no ->
      List.NoDup (slot_proposers_at slot_no)) ->
    slot_schedule_wf
      (periodic_slot_schedule
         network_delta slot_period slot_proposers_at).
  Proof.
    intros Hproposers.
    split.
    {
      intros slot_no _Hpositive.
      apply periodic_slot_schedule_number.
    }
    split.
    {
      intros slot_no Hpositive.
      cbn [periodic_slot_schedule].
      apply Hproposers.
      exact Hpositive.
    }
    {
      intros first second Hfirst Hlt.
      cbn [periodic_slot_schedule].
      apply Nat.add_le_mono_l.
      apply Nat.mul_le_mono_r.
      lia.
    }
  Qed.

  Theorem periodic_conductor_config_first_slot_oracle_correct
      (window_size readiness_threshold network_delta clock_epsilon
       slot_period : nat)
      (slot_proposers_at : nat -> list Validator) :
    0 < slot_period ->
    acs_conductor_first_slot_oracle_correct
      (periodic_conductor_config
         window_size readiness_threshold network_delta clock_epsilon
         slot_period slot_proposers_at).
  Proof.
    intros Hperiod now.
    unfold periodic_conductor_config.
    cbn [acs_first_slot_starting_at_or_after
      periodic_first_slot_starting_at_or_after].
    destruct now as [|before_now].
    {
      cbn [acs_conductor_slot_start periodic_slot_schedule slot_start].
      split; [apply Nat.lt_0_succ |].
      split; [apply Nat.le_0_l |].
      intros earlier Hearlier_positive Hearlier.
      change (earlier < 1) in Hearlier.
      lia.
    }
    {
      set (period_index := before_now / slot_period).
      assert (Hperiod_nonzero : slot_period <> 0) by lia.
      pose proof
        (Nat.div_mod before_now slot_period Hperiod_nonzero)
        as Hdivide.
      pose proof
        (Nat.mod_upper_bound before_now slot_period Hperiod_nonzero)
        as Hremainder.
      cbn [acs_conductor_slot_start periodic_slot_schedule slot_start].
      split.
      {
        apply Nat.lt_0_succ.
      }
      split.
      {
        subst period_index.
        unfold acs_conductor_slot_start.
        simpl.
        unfold periodic_slot_schedule, slot_start.
        simpl.
        rewrite Nat.add_comm, Nat.add_sub.
        rewrite Nat.mul_comm in Hdivide.
        lia.
      }
      {
        intros earlier Hearlier_positive Hearlier.
        unfold acs_conductor_slot_start, periodic_slot_schedule, slot_start.
        simpl.
        rewrite Nat.add_comm, Nat.add_sub.
        subst period_index.
        change
          (earlier < S (S (before_now / slot_period)))
          in Hearlier.
        assert (Hindex : earlier - 1 <= before_now / slot_period) by lia.
        apply Nat.lt_succ_r.
        eapply Nat.le_trans.
        {
          apply Nat.mul_le_mono_r.
          exact Hindex.
        }
        rewrite Nat.mul_comm.
        lia.
      }
    }
  Qed.

  Theorem periodic_conductor_config_wf
      (window_size readiness_threshold network_delta clock_epsilon
       slot_period : nat)
      (slot_proposers_at : nat -> list Validator) :
    0 < window_size ->
    readiness_threshold < window_size ->
    (forall slot_no,
      0 < slot_no ->
      List.NoDup (slot_proposers_at slot_no)) ->
    acs_conductor_config_wf
      (periodic_conductor_config
         window_size readiness_threshold network_delta clock_epsilon
         slot_period slot_proposers_at).
  Proof.
    intros Hwindow Hthreshold Hproposers.
    repeat split; try assumption.
    apply periodic_slot_schedule_wf.
    exact Hproposers.
  Qed.
End McpConductorPeriodicConfig.
