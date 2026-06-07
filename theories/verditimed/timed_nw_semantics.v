From Stdlib Require Import Arith Lia List.
From stdpp Require Import base decidable.
From StructTact Require Import Update.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Definition GlobalTime := nat.
Definition LocalTime := nat.
Definition PhysTimeNano := GlobalTime.

Unset Implicit Arguments.
Inductive timer_command (TimerPayload : Type) : Type :=
| ScheduleTimerAt (deadline : LocalTime) (payload : TimerPayload).
Set Implicit Arguments.

Arguments timer_command _ : clear implicits.
Arguments ScheduleTimerAt {_} _ _.

Require Import Lens.Elpi.Elpi.
From elpi.apps Require Import derive.std.
Require Import Lens.Lens.

Import LensNotations.

#[local] Open Scope lens_scope.

(**
  A physical-time network semantics in the style of Verdi's functional
  handlers.

  This file keeps the Verdi style of pure protocol handlers, but the protocol
  interface is defined directly by [TimedParams].  The network state, packet
  queue, physical clock, startup events, and timers are all defined here.

  Event timestamps, packet send times, GST, Delta, and application epoch-start
  functions are interpreted in global physical time.  Timer deadlines are local
  clock readings: a timer becomes eligible when the owner's local clock reaches
  the scheduled deadline.  The exact-clock model is recovered by taking
  [local_time h t = t].
*)

Section TimedNetwork.
  Class TimedParams := {
    name : Type;
    msg : Type;
    NodeState : Type;
    input : Type;
    output : Type;
    name_eq_dec : EqDecision name;
    msg_eq_dec : EqDecision msg;
    nodes : list name;
    all_names_nodes : forall n : name, In n nodes;
    no_dup_nodes : List.NoDup nodes;
    local_time : name -> GlobalTime -> LocalTime;
    init_handlers : name -> NodeState;
    net_handlers :
      name -> name -> msg -> NodeState ->
      list output * NodeState * list (name * msg);
    input_handlers :
      name -> input -> NodeState ->
      list output * NodeState * list (name * msg);
    timer : Type;
    timer_eq_dec : EqDecision timer;
    startup_handler :
      name -> NodeState ->
      list output * NodeState * list (name * msg) * list (timer_command timer);
    handle_timer :
      name -> timer -> NodeState ->
      list output * NodeState * list (name * msg) * list (timer_command timer);
  }.

  Context {timed_params : TimedParams}.
  #[local] Existing Instance timer_eq_dec.
  #[local] Instance timed_name_eq_dec : EqDecision name := name_eq_dec.

  Record timed_packet : Type := mkTimedPacket {
    (* Unique identifier assigned by the semantics when the packet is sent. *)
    tp_id : nat;
    (* Handler owner that emitted this packet. *)
    tp_sender : name;
    (* Source address delivered to the receiver's network handler. *)
    tp_src : name;
    (* Destination node. *)
    tp_dst : name;
    (* Application-level network message. *)
    tp_body : msg;
    (* Physical time at which the packet was emitted. *)
    tp_sent_at : PhysTimeNano;
  }.

  Record scheduled_timer : Type := mkScheduledTimer {
    (* Node that owns and will receive the timer. *)
    st_owner : name;
    (* Owner-local clock reading at which the timer becomes eligible to fire. *)
    st_deadline : LocalTime;
    (* Application-level timer payload delivered to [handle_timer]. *)
    st_timer : timer;
  }.

  Record timed_network : Type := mkTimedNetwork {
    (* Current physical-time observation horizon for this finite prefix. *)
    tn_time : PhysTimeNano;
    (* Local state for each node. *)
    tn_state : name -> NodeState;
    (* In-flight packet queue. *)
    tn_packets : list timed_packet;
    (* One-shot timers that have been scheduled but not yet fired. *)
    tn_timers : list scheduled_timer;
    (* Nodes whose startup handler has already run. *)
    tn_started : list name;
    (* Next packet identifier to allocate. *)
    tn_next_id : nat;
  }.

  #[only(lens)] derive timed_network.

  Definition timed_init_network : timed_network :=
    {|
      tn_time := 0;
      tn_state := init_handlers;
      tn_packets := [];
      tn_timers := [];
      tn_started := [];
      tn_next_id := 0;
    |}.

  Fixpoint tag_packets_from
      (now : PhysTimeNano) (next : nat)
      (src : name) (ps : list (name * msg))
      : list timed_packet * nat :=
    match ps with
    | [] => ([], next)
    | (dst, body) :: rest =>
        let tp :=
          {|
            tp_id := next;
            tp_sender := src;
            tp_src := src;
            tp_dst := dst;
            tp_body := body;
            tp_sent_at := now;
          |} in
        let '(tagged, next') := tag_packets_from now (S next) src rest in
        (tp :: tagged, next')
    end.

  Definition update_node_state
      (state : name -> NodeState) (h : name) (d : NodeState)
      : name -> NodeState :=
    update (fun x y => decide (x = y)) state h d.

  Fixpoint apply_timer_commands
      (h : name)
      (commands : list (timer_command timer))
      (timers : list scheduled_timer) : list scheduled_timer :=
    match commands with
    | [] => timers
    | ScheduleTimerAt deadline tm :: rest =>
        apply_timer_commands h rest
          ({|
             st_owner := h;
             st_deadline := deadline;
             st_timer := tm;
           |} :: timers)
    end.

  Inductive timed_event_kind : Type :=
  | TimedEventDeliver
      (delivered_packet : timed_packet)
      (outputs : list output)
      (new_packets : list timed_packet)
  | TimedEventInput
      (dst : name)
      (inp : input)
      (outputs : list output)
      (new_packets : list timed_packet)
  | TimedEventStartup
      (node : name)
      (outputs : list output)
      (new_packets : list timed_packet)
      (timer_commands : list (timer_command timer))
  | TimedEventTimer
      (node : name)
      (timer_payload : timer)
      (outputs : list output)
      (new_packets : list timed_packet)
      (timer_commands : list (timer_command timer))
  | TimedEventDrop
      (dropped_packet : timed_packet)
  | TimedEventIdle.

  Record timed_event : Type := mkTimedEvent {
    (* Physical time at which the semantic event occurs. *)
    te_time : PhysTimeNano;
    (* Observable action taken at [te_time]. *)
    te_kind : timed_event_kind;
  }.

  Definition event_sent_packets (ev : timed_event) : list timed_packet :=
    match te_kind ev with
    | TimedEventDeliver _ _ packets => packets
    | TimedEventInput _ _ _ packets => packets
    | TimedEventStartup _ _ packets _ => packets
    | TimedEventTimer _ _ _ packets _ => packets
    | TimedEventDrop _ => []
    | TimedEventIdle => []
    end.

  Definition event_outputs
      (h : name) (out : output) (ev : timed_event) : Prop :=
    match te_kind ev with
    | TimedEventDeliver p outputs _ =>
        tp_dst p = h /\ In out outputs
    | TimedEventInput h' _ outputs _ =>
        h' = h /\ In out outputs
    | TimedEventStartup h' outputs _ _ =>
        h' = h /\ In out outputs
    | TimedEventTimer h' _ outputs _ _ =>
        h' = h /\ In out outputs
    | TimedEventDrop _ => False
    | TimedEventIdle => False
    end.

  Definition event_input
      (h : name) (inp : input) (ev : timed_event) : Prop :=
    match te_kind ev with
    | TimedEventInput h' inp' _ _ => h' = h /\ inp' = inp
    | _ => False
    end.

  Definition event_timer
      (h : name) (tm : timer) (ev : timed_event) : Prop :=
    match te_kind ev with
    | TimedEventTimer h' tm' _ _ _ => h' = h /\ tm' = tm
    | _ => False
    end.

  Definition event_timer_commands
      (h : name) (commands : list (timer_command timer))
      (ev : timed_event) : Prop :=
    match te_kind ev with
    | TimedEventStartup h' _ _ commands' =>
        h' = h /\ commands' = commands
    | TimedEventTimer h' _ _ _ commands' =>
        h' = h /\ commands' = commands
    | _ => False
    end.

  Definition event_schedules_timer
      (h : name) (deadline : LocalTime) (tm : timer)
      (ev : timed_event) : Prop :=
    exists commands,
      event_timer_commands h commands ev /\
      In (ScheduleTimerAt deadline tm) commands.

  Definition timers_ordered_by
      (Eligible : name -> Prop) (timer_rank : timer -> nat)
      (tr : list timed_event) : Prop :=
    forall h tm1 tm2 ev1 ev2,
      Eligible h ->
      In ev1 tr ->
      In ev2 tr ->
      event_timer h tm1 ev1 ->
      event_timer h tm2 ev2 ->
      te_time ev1 < te_time ev2 ->
      timer_rank tm1 < timer_rank tm2.

  Definition timer_fire_base
      (schedule_time deadline : PhysTimeNano) : PhysTimeNano :=
    Nat.max schedule_time deadline.

  Definition bounded_timer_fairness
      (timer_slack : PhysTimeNano)
      (tr : list timed_event) (end_time : PhysTimeNano) : Prop :=
    forall h deadline tm ev_sched,
      In ev_sched tr ->
      event_schedules_timer h deadline tm ev_sched ->
      timer_fire_base (te_time ev_sched) deadline + timer_slack <= end_time ->
      exists ev_fire,
        In ev_fire tr /\
        event_timer h tm ev_fire /\
        timer_fire_base (te_time ev_sched) deadline <= te_time ev_fire /\
        te_time ev_fire <=
          timer_fire_base (te_time ev_sched) deadline + timer_slack.

  Record timer_clock_environment
      (Eligible : name -> Prop)
      (timer_deadline : timer -> PhysTimeNano)
      (timer_slack : PhysTimeNano)
      (tr : list timed_event) (end_time : PhysTimeNano) : Prop := {
    clock_timer_not_early :
      forall h tm ev,
        Eligible h ->
        In ev tr ->
        event_timer h tm ev ->
        timer_deadline tm <= te_time ev;
    clock_timer_fires_once :
      forall h tm ev1 ev2,
        Eligible h ->
        In ev1 tr ->
        In ev2 tr ->
        event_timer h tm ev1 ->
        event_timer h tm ev2 ->
        ev1 = ev2;
    clock_timer_fairness :
      bounded_timer_fairness timer_slack tr end_time;
    clock_timers_ordered_by_deadline :
      timers_ordered_by Eligible timer_deadline tr;
  }.

  Definition bounded_clock_skew
      (Eligible : name -> Prop) (clock_epsilon : GlobalTime) : Prop :=
    forall h t,
      Eligible h ->
      local_time h t <= t + clock_epsilon /\
      t <= local_time h t + clock_epsilon.

  Definition bounded_local_timer_fairness
      (timer_lag : GlobalTime)
      (tr : list timed_event) (end_time : GlobalTime) : Prop :=
    forall h deadline tm ev_sched due_time,
      In ev_sched tr ->
      event_schedules_timer h deadline tm ev_sched ->
      te_time ev_sched <= due_time ->
      deadline <= local_time h due_time ->
      due_time + timer_lag <= end_time ->
      exists ev_fire,
        In ev_fire tr /\
        event_timer h tm ev_fire /\
        due_time <= te_time ev_fire /\
        te_time ev_fire <= due_time + timer_lag.

  Record local_timer_clock_environment
      (Eligible : name -> Prop)
      (timer_deadline : timer -> LocalTime)
      (clock_epsilon timer_lag : GlobalTime)
      (tr : list timed_event) (end_time : GlobalTime) : Prop := {
    local_clock_skew :
      bounded_clock_skew Eligible clock_epsilon;
    local_clock_timer_not_early :
      forall h tm ev,
        Eligible h ->
        In ev tr ->
        event_timer h tm ev ->
        timer_deadline tm <= local_time h (te_time ev);
    local_clock_timer_fires_once :
      forall h tm ev1 ev2,
        Eligible h ->
        In ev1 tr ->
        In ev2 tr ->
        event_timer h tm ev1 ->
        event_timer h tm ev2 ->
        ev1 = ev2;
    local_clock_timer_fairness :
      bounded_local_timer_fairness timer_lag tr end_time;
    local_clock_timers_ordered_by_deadline :
      timers_ordered_by Eligible timer_deadline tr;
  }.

  Definition event_startup (h : name) (ev : timed_event) : Prop :=
    match te_kind ev with
    | TimedEventStartup h' _ _ _ => h' = h
    | _ => False
    end.

  Definition startup_by
      (Eligible : name -> Prop) (deadline : name -> PhysTimeNano)
      (tr : list timed_event) : Prop :=
    forall h,
      Eligible h ->
      exists ev,
        In ev tr /\
        event_startup h ev /\
        te_time ev <= deadline h.

  Definition delivered_in_event (p : timed_packet) (ev : timed_event) : Prop :=
    match te_kind ev with
    | TimedEventDeliver p' _ _ => p' = p
    | _ => False
    end.

  Definition dropped_in_event (p : timed_packet) (ev : timed_event) : Prop :=
    match te_kind ev with
    | TimedEventDrop p' => p' = p
    | _ => False
    end.

  Inductive timed_step : timed_network -> timed_network -> timed_event -> Prop :=
  | TimedStepDeliver :
      forall net event_time pre post p outputs d sent new_packets next_id',
        tn_time net < event_time ->
        tn_packets net = pre ++ p :: post ->
        net_handlers
          (tp_dst p) (tp_src p) (tp_body p)
          (tn_state net (tp_dst p)) =
          (outputs, d, sent) ->
        tag_packets_from
          event_time (tn_next_id net) (tp_dst p) sent =
          (new_packets, next_id') ->
        timed_step net
          (net
             &: _tn_time .= event_time
             &: _tn_state .=
                  (update_node_state (tn_state net) (tp_dst p) d)
             &: _tn_packets .= (new_packets ++ pre ++ post)
             &: _tn_next_id .= next_id')
          {|
            te_time := event_time;
            te_kind := TimedEventDeliver p outputs new_packets;
          |}
  | TimedStepInput :
      forall net event_time h inp outputs d sent new_packets next_id',
        tn_time net < event_time ->
        input_handlers h inp (tn_state net h) =
          (outputs, d, sent) ->
        tag_packets_from event_time (tn_next_id net) h sent =
          (new_packets, next_id') ->
        timed_step net
          (net
             &: _tn_time .= event_time
             &: _tn_state .= (update_node_state (tn_state net) h d)
             &: _tn_packets .= (new_packets ++ tn_packets net)
             &: _tn_next_id .= next_id')
          {|
            te_time := event_time;
            te_kind := TimedEventInput h inp outputs new_packets;
          |}
  | TimedStepStartup :
      forall net event_time h outputs d sent timer_commands
        new_packets next_id',
        tn_time net < event_time ->
        ~ In h (tn_started net) ->
        startup_handler h (tn_state net h) =
          (outputs, d, sent, timer_commands) ->
        tag_packets_from event_time (tn_next_id net) h sent =
          (new_packets, next_id') ->
        timed_step net
          (net
             &: _tn_time .= event_time
             &: _tn_state .= (update_node_state (tn_state net) h d)
             &: _tn_packets .= (new_packets ++ tn_packets net)
             &: _tn_timers .=
                  (apply_timer_commands
                     h timer_commands (tn_timers net))
             &: _tn_started .= (h :: tn_started net)
             &: _tn_next_id .= next_id')
          {|
            te_time := event_time;
            te_kind :=
              TimedEventStartup h outputs new_packets timer_commands;
          |}
  | TimedStepTimer :
      forall net event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id',
        tn_time net < event_time ->
        tn_timers net = pre ++ scheduled :: post ->
        st_deadline scheduled <=
        local_time (st_owner scheduled) event_time ->
        handle_timer
          (st_owner scheduled) (st_timer scheduled)
          (tn_state net (st_owner scheduled)) =
          (outputs, d, sent, timer_commands) ->
        tag_packets_from
          event_time (tn_next_id net) (st_owner scheduled) sent =
          (new_packets, next_id') ->
        timed_step net
          (net
             &: _tn_time .= event_time
             &: _tn_state .=
                  (update_node_state
                     (tn_state net) (st_owner scheduled) d)
             &: _tn_packets .= (new_packets ++ tn_packets net)
             &: _tn_timers .=
                  (apply_timer_commands
                     (st_owner scheduled) timer_commands (pre ++ post))
             &: _tn_next_id .= next_id')
          {|
            te_time := event_time;
            te_kind :=
              TimedEventTimer
                (st_owner scheduled) (st_timer scheduled)
                outputs new_packets timer_commands;
          |}
  | TimedStepDrop :
      forall net event_time pre post p,
        tn_time net < event_time ->
        tn_packets net = pre ++ p :: post ->
        timed_step net
          (net
             &: _tn_time .= event_time
             &: _tn_packets .= (pre ++ post))
          {|
            te_time := event_time;
            te_kind := TimedEventDrop p;
          |}
  (*
    Physical time can pass even when no protocol, network, startup, or timer
    action is taken.  This stuttering step lets a finite execution prefix
    advance its observation horizon [tn_time] so generic fairness assumptions
    can say "by time T, due packets/timers have appeared" without forcing an
    unrelated real event exactly at T.  The event carries no outputs or sent
    packets and leaves all non-clock network state unchanged.
  *)
  | TimedStepTimeAdvance :
      forall net event_time,
        tn_time net < event_time ->
        timed_step net
          (net &: _tn_time .= event_time)
          {|
            te_time := event_time;
            te_kind := TimedEventIdle;
          |}.

  Inductive timed_step_star
      : timed_network -> timed_network -> list timed_event -> Prop :=
  | TimedStepStarRefl :
      forall net, timed_step_star net net []
  | TimedStepStarStep :
      forall net1 net2 net3 ev tr,
        timed_step net1 net2 ev ->
        timed_step_star net2 net3 tr ->
        timed_step_star net1 net3 (ev :: tr).

  Definition initialized_timed_execution
      (tr : list timed_event) (net : timed_network) : Prop :=
    timed_step_star timed_init_network net tr.

  Definition sent_in_trace (p : timed_packet) (tr : list timed_event) : Prop :=
    exists ev,
      In ev tr /\
      In p (event_sent_packets ev).

  Definition sent_packets_in_trace (tr : list timed_event)
      : list timed_packet :=
    flat_map event_sent_packets tr.

  Definition input_in_trace_by
      (h : name) (inp : input) (deadline : PhysTimeNano)
      (tr : list timed_event) : Prop :=
    exists ev,
      In ev tr /\
      event_input h inp ev /\
      te_time ev <= deadline.

  Definition input_occurs_by
      (h : name) (inp : input) (deadline : PhysTimeNano)
      (tr : list timed_event) : Prop :=
    input_in_trace_by h inp deadline tr.

  Definition timer_in_trace_by
      (h : name) (tm : timer) (deadline : PhysTimeNano)
      (tr : list timed_event) : Prop :=
    exists ev,
      In ev tr /\
      event_timer h tm ev /\
      te_time ev <= deadline.

  Definition startup_in_trace_by
      (h : name) (deadline : PhysTimeNano)
      (tr : list timed_event) : Prop :=
    exists ev,
      In ev tr /\
      event_startup h ev /\
      te_time ev <= deadline.

  Definition input_schedule_fair
      (scheduled_by : name -> input -> PhysTimeNano -> Prop)
      (tr : list timed_event) : Prop :=
    forall h inp deadline,
      scheduled_by h inp deadline ->
      input_occurs_by h inp deadline tr.

  Definition delivered_in_trace_by
      (p : timed_packet) (deadline : PhysTimeNano)
      (tr : list timed_event) : Prop :=
    exists ev,
      In ev tr /\
      delivered_in_event p ev /\
      te_time ev <= deadline.

  Definition dropped_in_trace_after
      (p : timed_packet) (from_time : PhysTimeNano)
      (tr : list timed_event) : Prop :=
    exists ev,
      In ev tr /\
      dropped_in_event p ev /\
      from_time <= te_time ev.

  Definition no_reliable_drops_after
      (GST : PhysTimeNano) (reliable : timed_packet -> Prop)
      (tr : list timed_event) : Prop :=
    forall p,
      reliable p ->
      ~ dropped_in_trace_after p GST tr.

  Definition gst_delivery_deadline
      (GST Delta sent_at : PhysTimeNano) : PhysTimeNano :=
    Nat.max GST (sent_at + Delta).

  Definition same_packet_queue (p q : timed_packet) : Prop :=
    tp_sender p = tp_sender q /\ tp_dst p = tp_dst q.

  Definition same_packet_queueb (p q : timed_packet) : bool :=
    bool_decide (tp_sender p = tp_sender q) &&
    bool_decide (tp_dst p = tp_dst q).

  Definition newer_same_queue_packet_before
      (p : timed_packet) (deadline : PhysTimeNano)
      (q : timed_packet) : bool :=
    same_packet_queueb p q &&
    Nat.ltb (tp_id p) (tp_id q) &&
    Nat.leb (tp_sent_at q) deadline.

  Definition newer_same_queue_packets_before
      (p : timed_packet) (deadline : PhysTimeNano)
      (tr : list timed_event) : list timed_packet :=
    List.filter
      (newer_same_queue_packet_before p deadline)
      (sent_packets_in_trace tr).

  (**
    A bounded per-sender/per-destination queue with capacity [K] retains [p]
    until [deadline] if fewer than [K] newer packets from the same sender to the
    same destination have been enqueued by then.  This captures the small
    "slot table / per-peer fair queue" abstraction needed by liveness proofs:
    stale packets from the same sender may be displaced, but Byzantine traffic
    from a different sender cannot evict honest packets in this queue.
  *)
  Definition packet_retained_by_bounded_queue
      (K : nat) (p : timed_packet) (deadline : PhysTimeNano)
      (tr : list timed_event) : Prop :=
    length (newer_same_queue_packets_before p deadline tr) < K.

  (**
    Bounded delivery is a finite-prefix synchrony assumption over physical
    model time.  If a reliable packet has been sent and this execution prefix
    reaches its physical delivery deadline, then the delivery event for that
    timed packet must already appear in the prefix.

    The deadline follows the usual partially synchronous model after GST:
    a reliable packet sent at physical time [r] at or after GST is delivered
    by [max(GST, r + Delta)].  Packets sent before GST are intentionally
    outside this assumption.
  *)
  Definition bounded_delivery_after
      (GST Delta : PhysTimeNano) (reliable : timed_packet -> Prop)
      (tr : list timed_event) (end_time : PhysTimeNano) : Prop :=
    forall p,
      sent_in_trace p tr ->
      reliable p ->
      GST <= tp_sent_at p ->
      gst_delivery_deadline GST Delta (tp_sent_at p) <= end_time ->
      delivered_in_trace_by
        p (gst_delivery_deadline GST Delta (tp_sent_at p)) tr.

  (**
    Bounded-queue delivery weakens raw reliable delivery: a reliable packet sent
    after GST is delivered only if the finite per-(sender,destination) queue
    would still retain it until its delivery deadline.  This is the generic hook
    for implementations that replace stale packets instead of buffering an
    unbounded pre-GST or backpressure backlog.
  *)
  Definition bounded_queue_delivery_after
      (GST Delta : PhysTimeNano) (queue_capacity : nat)
      (reliable : timed_packet -> Prop)
      (tr : list timed_event) (end_time : PhysTimeNano) : Prop :=
    forall p,
      sent_in_trace p tr ->
      reliable p ->
      GST <= tp_sent_at p ->
      gst_delivery_deadline GST Delta (tp_sent_at p) <= end_time ->
      packet_retained_by_bounded_queue
        queue_capacity p
        (gst_delivery_deadline GST Delta (tp_sent_at p)) tr ->
      delivered_in_trace_by
        p (gst_delivery_deadline GST Delta (tp_sent_at p)) tr.

  Definition reliable_packets_retained_after
      (GST Delta : PhysTimeNano) (queue_capacity : nat)
      (reliable : timed_packet -> Prop)
      (tr : list timed_event) (end_time : PhysTimeNano) : Prop :=
    forall p,
      sent_in_trace p tr ->
      reliable p ->
      GST <= tp_sent_at p ->
      gst_delivery_deadline GST Delta (tp_sent_at p) <= end_time ->
      packet_retained_by_bounded_queue
        queue_capacity p
        (gst_delivery_deadline GST Delta (tp_sent_at p)) tr.

  Definition post_gst_synchronous_prefix
      (GST Delta : PhysTimeNano) (reliable : timed_packet -> Prop)
      (tr : list timed_event) (end_time : PhysTimeNano) : Prop :=
    no_reliable_drops_after GST reliable tr /\
    bounded_delivery_after GST Delta reliable tr end_time.

  Record timed_packet_environment
      (GST Delta : PhysTimeNano)
      (reliable : timed_packet -> Prop)
      (tr : list timed_event)
      (end_time : PhysTimeNano) : Prop := {
    env_no_reliable_drops :
      no_reliable_drops_after GST reliable tr;
    env_bounded_reliable_delivery :
      bounded_delivery_after GST Delta reliable tr end_time;
  }.

  Record timed_bounded_queue_packet_environment
      (GST Delta : PhysTimeNano)
      (queue_capacity : nat)
      (reliable : timed_packet -> Prop)
      (tr : list timed_event)
      (end_time : PhysTimeNano) : Prop := {
    env_queue_no_reliable_drops :
      no_reliable_drops_after GST reliable tr;
    env_queue_bounded_reliable_delivery :
      bounded_queue_delivery_after
        GST Delta queue_capacity reliable tr end_time;
    env_queue_reliable_packets_retained :
      reliable_packets_retained_after
        GST Delta queue_capacity reliable tr end_time;
  }.

  (** ** Helper lemmas *)

  Lemma tn_time_set_tn_time t net :
    tn_time (net &: _tn_time .= t) = t.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_state_set_tn_time t net :
    tn_state (net &: _tn_time .= t) = tn_state net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_packets_set_tn_time t net :
    tn_packets (net &: _tn_time .= t) = tn_packets net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_timers_set_tn_time t net :
    tn_timers (net &: _tn_time .= t) = tn_timers net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_started_set_tn_time t net :
    tn_started (net &: _tn_time .= t) = tn_started net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_next_id_set_tn_time t net :
    tn_next_id (net &: _tn_time .= t) = tn_next_id net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_time_set_tn_state state net :
    tn_time (net &: _tn_state .= state) = tn_time net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_state_set_tn_state state net :
    tn_state (net &: _tn_state .= state) = state.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_packets_set_tn_state state net :
    tn_packets (net &: _tn_state .= state) = tn_packets net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_timers_set_tn_state state net :
    tn_timers (net &: _tn_state .= state) = tn_timers net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_started_set_tn_state state net :
    tn_started (net &: _tn_state .= state) = tn_started net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_next_id_set_tn_state state net :
    tn_next_id (net &: _tn_state .= state) = tn_next_id net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_time_set_tn_packets packets net :
    tn_time (net &: _tn_packets .= packets) = tn_time net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_state_set_tn_packets packets net :
    tn_state (net &: _tn_packets .= packets) = tn_state net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_packets_set_tn_packets packets net :
    tn_packets (net &: _tn_packets .= packets) = packets.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_timers_set_tn_packets packets net :
    tn_timers (net &: _tn_packets .= packets) = tn_timers net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_started_set_tn_packets packets net :
    tn_started (net &: _tn_packets .= packets) = tn_started net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_next_id_set_tn_packets packets net :
    tn_next_id (net &: _tn_packets .= packets) = tn_next_id net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_time_set_tn_timers timers net :
    tn_time (net &: _tn_timers .= timers) = tn_time net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_state_set_tn_timers timers net :
    tn_state (net &: _tn_timers .= timers) = tn_state net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_packets_set_tn_timers timers net :
    tn_packets (net &: _tn_timers .= timers) = tn_packets net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_timers_set_tn_timers timers net :
    tn_timers (net &: _tn_timers .= timers) = timers.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_started_set_tn_timers timers net :
    tn_started (net &: _tn_timers .= timers) = tn_started net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_next_id_set_tn_timers timers net :
    tn_next_id (net &: _tn_timers .= timers) = tn_next_id net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_time_set_tn_started started net :
    tn_time (net &: _tn_started .= started) = tn_time net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_state_set_tn_started started net :
    tn_state (net &: _tn_started .= started) = tn_state net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_packets_set_tn_started started net :
    tn_packets (net &: _tn_started .= started) = tn_packets net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_timers_set_tn_started started net :
    tn_timers (net &: _tn_started .= started) = tn_timers net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_started_set_tn_started started net :
    tn_started (net &: _tn_started .= started) = started.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_next_id_set_tn_started started net :
    tn_next_id (net &: _tn_started .= started) = tn_next_id net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_time_set_tn_next_id next net :
    tn_time (net &: _tn_next_id .= next) = tn_time net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_state_set_tn_next_id next net :
    tn_state (net &: _tn_next_id .= next) = tn_state net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_packets_set_tn_next_id next net :
    tn_packets (net &: _tn_next_id .= next) = tn_packets net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_timers_set_tn_next_id next net :
    tn_timers (net &: _tn_next_id .= next) = tn_timers net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_started_set_tn_next_id next net :
    tn_started (net &: _tn_next_id .= next) = tn_started net.
  Proof. destruct net; reflexivity. Qed.

  Lemma tn_next_id_set_tn_next_id next net :
    tn_next_id (net &: _tn_next_id .= next) = next.
  Proof. destruct net; reflexivity. Qed.

  Lemma tag_packets_from_sent_at :
    forall now next src ps tagged next' p,
      tag_packets_from now next src ps = (tagged, next') ->
      In p tagged ->
      tp_sent_at p = now.
  Proof.
    intros now next src ps.
    revert next.
    induction ps as [| [dst body] ps IH];
      intros next tagged next' p Htag Hin; simpl in Htag.
    {
      inversion Htag; subst; simpl in Hin; contradiction.
    }
    destruct (tag_packets_from now (S next) src ps)
      as [tagged_rest next_rest] eqn:Hrest.
    inversion Htag; subst; simpl in Hin.
    destruct Hin as [Hin | Hin].
    {
      subst. reflexivity.
    }
    eapply IH; eauto.
  Qed.

  Lemma tag_packets_from_sender :
    forall now next src ps tagged next' p,
      tag_packets_from now next src ps = (tagged, next') ->
      In p tagged ->
      tp_sender p = src.
  Proof.
    intros now next src ps.
    revert next.
    induction ps as [| [dst body] ps IH];
      intros next tagged next' p Htag Hin; simpl in Htag.
    {
      inversion Htag; subst; simpl in Hin; contradiction.
    }
    destruct (tag_packets_from now (S next) src ps)
      as [tagged_rest next_rest] eqn:Hrest.
    inversion Htag; subst; simpl in Hin.
    destruct Hin as [Hin | Hin].
    {
      subst. reflexivity.
    }
    eapply IH; eauto.
  Qed.

  Lemma tag_packets_from_in :
    forall now next src ps tagged next' p,
      tag_packets_from now next src ps = (tagged, next') ->
      In p tagged ->
      exists dst body,
        In (dst, body) ps /\
        tp_src p = src /\
        tp_dst p = dst /\
        tp_body p = body /\
        tp_sent_at p = now.
  Proof.
    intros now next src ps.
    revert next.
    induction ps as [| [dst body] ps IH];
      intros next tagged next' p Htag Hin; simpl in Htag.
    {
      inversion Htag; subst; simpl in Hin; contradiction.
    }
    destruct (tag_packets_from now (S next) src ps)
      as [tagged_rest next_rest] eqn:Hrest.
    inversion Htag; subst; simpl in Hin.
    destruct Hin as [Hin | Hin].
    {
      subst p.
      exists dst, body.
      repeat split; simpl; auto.
    }
    destruct (IH _ _ _ _ Hrest Hin)
      as [dst' [body' [Hin_sent [Hsrc [Hdst [Hbody Hsent_at]]]]]].
    exists dst', body'.
    repeat split; simpl; auto.
  Qed.

  Lemma tag_packets_from_out :
    forall now next src ps tagged next' dst body,
      tag_packets_from now next src ps = (tagged, next') ->
      In (dst, body) ps ->
      exists p,
        In p tagged /\
        tp_src p = src /\
        tp_dst p = dst /\
        tp_body p = body /\
        tp_sent_at p = now.
  Proof.
    intros now next src ps.
    revert next.
    induction ps as [| [dst0 body0] ps IH];
      intros next tagged next' dst body Htag Hin; simpl in Htag.
    {
      contradiction.
    }
    destruct (tag_packets_from now (S next) src ps)
      as [tagged_rest next_rest] eqn:Hrest.
    inversion Htag; subst; simpl in Hin.
    destruct Hin as [Hin | Hin].
    {
      inversion Hin; subst.
      exists
        {|
          tp_id := next;
          tp_sender := src;
          tp_src := src;
          tp_dst := dst;
          tp_body := body;
          tp_sent_at := now;
        |}.
      split.
      {
        left. reflexivity.
      }
      repeat split; reflexivity.
    }
    destruct (IH _ _ _ _ _ Hrest Hin)
      as [p [Hp_in [Hsrc [Hdst [Hbody Hsent_at]]]]].
    exists p.
    split.
    {
      right. exact Hp_in.
    }
    repeat split; assumption.
  Qed.

  Lemma update_node_state_eq state h d :
    update_node_state state h d h = d.
  Proof.
    unfold update_node_state, update.
    destruct (decide (h = h)) as [_ | Hneq].
    {
      reflexivity.
    }
    {
      contradiction.
    }
  Qed.

  Lemma update_node_state_neq state h d h' :
    h' <> h ->
    update_node_state state h d h' = state h'.
  Proof.
    intros Hneq.
    unfold update_node_state, update.
    destruct (decide (h' = h)) as [Heq | _].
    {
      contradiction.
    }
    {
      reflexivity.
    }
  Qed.

  Lemma timed_step_time :
    forall net net' ev,
      timed_step net net' ev ->
      tn_time net < te_time ev /\
      te_time ev = tn_time net'.
  Proof.
    intros net net' ev Hstep.
    destruct Hstep; destruct net;
      cbn [Lens.set Lens.over
        _tn_time _tn_state _tn_packets _tn_timers _tn_started _tn_next_id
        tn_time te_time] in *;
      simpl; lia.
  Qed.

  Lemma timed_step_event_sent_at :
    forall net net' ev p,
      timed_step net net' ev ->
      In p (event_sent_packets ev) ->
      tp_sent_at p = te_time ev.
  Proof.
    intros net net' ev p Hstep Hin.
    destruct Hstep as
      [ net event_time pre post delivered outputs d sent
        new_packets next_id' Htime Hpackets Hhandler Htag
      | net event_time h inp outputs d sent new_packets next_id'
        Htime Hhandler Htag
      | net event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
      | net event_time pre post dropped Htime Hpackets
      | net event_time Htime ]; simpl in *.
    {
      eapply tag_packets_from_sent_at; eauto.
    }
    {
      eapply tag_packets_from_sent_at; eauto.
    }
    {
      eapply tag_packets_from_sent_at; eauto.
    }
    {
      eapply tag_packets_from_sent_at; eauto.
    }
    {
      contradiction.
    }
    {
      contradiction.
    }
  Qed.

  Lemma timed_step_star_time_monotone :
    forall net net' tr,
      timed_step_star net net' tr ->
      tn_time net <= tn_time net'.
  Proof.
    intros net net' tr Hstar.
    induction Hstar as [net | net1 net2 net3 ev tr Hstep _ IH].
    {
      lia.
    }
    destruct (timed_step_time Hstep) as [Hlt Heq].
    lia.
  Qed.

  Lemma timed_step_star_event_step :
    forall net net' tr ev,
      timed_step_star net net' tr ->
      In ev tr ->
      exists pre post net_before net_after,
        tr = pre ++ ev :: post /\
        timed_step_star net net_before pre /\
        timed_step net_before net_after ev /\
        timed_step_star net_after net' post.
  Proof.
    intros net net' tr ev Hstar.
    induction Hstar as
      [ net0
      | net1 net2 net3 ev' tr' Hstep Hstar IHHstar ];
      intros Hin.
    {
      simpl in Hin.
      contradiction.
    }
    simpl in Hin.
    destruct Hin as [Heq | Hin].
    {
      subst ev'.
      exists [], tr', net1, net2.
      simpl.
      repeat split.
      {
        constructor.
      }
      {
        exact Hstep.
      }
      {
        exact Hstar.
      }
    }
    {
      destruct (IHHstar Hin)
        as [pre [post [net_before [net_after
          [Htr [Hprefix [Hev_step Hsuffix]]]]]]].
      exists (ev' :: pre), post, net_before, net_after.
      split.
      {
        simpl.
        rewrite Htr.
        reflexivity.
      }
      split.
      {
        econstructor; eauto.
      }
      split; assumption.
    }
  Qed.

  Lemma event_time_in_timed_step_star_bounds :
    forall net net' tr ev,
      timed_step_star net net' tr ->
      In ev tr ->
      tn_time net < te_time ev <= tn_time net'.
  Proof.
    intros net net' tr ev Hstar.
    induction Hstar as [net | net1 net2 net3 ev' tr Hstep Hstar IH];
      intros Hin.
    {
      simpl in Hin. contradiction.
    }
    simpl in Hin.
    destruct (timed_step_time Hstep) as [Hstep_time Hnet_time].
    pose proof (timed_step_star_time_monotone Hstar) as Hstar_time.
    destruct Hin as [Hin | Hin].
    {
      subst ev'.
      lia.
    }
    specialize (IH Hin).
    lia.
  Qed.

  Lemma event_time_in_initialized_execution_le :
    forall tr net ev,
      initialized_timed_execution tr net ->
      In ev tr ->
      te_time ev <= tn_time net.
  Proof.
    intros tr net ev Hexec Hin.
    pose proof
      (event_time_in_timed_step_star_bounds
        (net:=timed_init_network) (net':=net) (tr:=tr)
        ev Hexec Hin)
      as [_ Hle].
    exact Hle.
  Qed.

  Lemma sent_packet_sent_at_trace_event_time :
    forall net net' tr ev p,
      timed_step_star net net' tr ->
      In ev tr ->
      In p (event_sent_packets ev) ->
      tp_sent_at p = te_time ev.
  Proof.
    intros net net' tr ev p Hstar.
    induction Hstar as [net | net1 net2 net3 ev' tr Hstep Hstar IH];
      intros Hin Hev_sent.
    {
      simpl in Hin. contradiction.
    }
    simpl in Hin.
    destruct Hin as [Hin | Hin].
    {
      subst ev'.
      eapply timed_step_event_sent_at; eauto.
    }
    eapply IH; eauto.
  Qed.
End TimedNetwork.

#[global] Hint Rewrite
  @tn_time_set_tn_time
  @tn_state_set_tn_time
  @tn_packets_set_tn_time
  @tn_timers_set_tn_time
  @tn_started_set_tn_time
  @tn_next_id_set_tn_time
  @tn_time_set_tn_state
  @tn_state_set_tn_state
  @tn_packets_set_tn_state
  @tn_timers_set_tn_state
  @tn_started_set_tn_state
  @tn_next_id_set_tn_state
  @tn_time_set_tn_packets
  @tn_state_set_tn_packets
  @tn_packets_set_tn_packets
  @tn_timers_set_tn_packets
  @tn_started_set_tn_packets
  @tn_next_id_set_tn_packets
  @tn_time_set_tn_timers
  @tn_state_set_tn_timers
  @tn_packets_set_tn_timers
  @tn_timers_set_tn_timers
  @tn_started_set_tn_timers
  @tn_next_id_set_tn_timers
  @tn_time_set_tn_started
  @tn_state_set_tn_started
  @tn_packets_set_tn_started
  @tn_timers_set_tn_started
  @tn_started_set_tn_started
  @tn_next_id_set_tn_started
  @tn_time_set_tn_next_id
  @tn_state_set_tn_next_id
  @tn_packets_set_tn_next_id
  @tn_timers_set_tn_next_id
  @tn_started_set_tn_next_id
  @tn_next_id_set_tn_next_id
  @update_node_state_eq
  : timed_network_state.

Section TimedNetworkPacketTime.
  Context {timed_params : TimedParams}.

  Definition packets_sent_by_time (net : timed_network) : Prop :=
    forall p,
      In p (tn_packets net) ->
      tp_sent_at p <= tn_time net.

  Lemma timed_init_packets_sent_by_time :
    packets_sent_by_time timed_init_network.
  Proof.
    intros p Hin.
    simpl in Hin.
    contradiction.
  Qed.

  Lemma tag_packets_from_sent_by_time :
    forall now next src ps tagged next' p,
      tag_packets_from now next src ps = (tagged, next') ->
      In p tagged ->
      tp_sent_at p <= now.
  Proof.
    intros now next src ps tagged next' p Htag Hin.
    rewrite
      (@tag_packets_from_sent_at
        timed_params now next src ps tagged next' p Htag Hin).
    lia.
  Qed.

  Lemma timed_step_packets_sent_by_time :
    forall net net' ev,
      packets_sent_by_time net ->
      timed_step net net' ev ->
      packets_sent_by_time net'.
  Proof.
    intros net net' ev Hsent_by_time Hstep p Hin.
    unfold packets_sent_by_time in Hsent_by_time.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs d sent
        new_packets next_id' Htime Hpackets Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hhandler Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hpackets
      | net0 event_time Htime ];
      autorewrite with timed_network_state in Hin |- *.
    {
      apply in_app_iff in Hin.
      destruct Hin as [Hin_new | Hin_old].
      {
        eapply tag_packets_from_sent_by_time; eauto.
      }
      {
        rewrite Hpackets in Hsent_by_time.
        apply in_app_iff in Hin_old.
        destruct Hin_old as [Hin_pre | Hin_post].
        {
          specialize (Hsent_by_time p).
          assert (Hin_queue : In p (pre ++ delivered :: post)).
          {
            apply in_app_iff.
            left.
            exact Hin_pre.
          }
          specialize (Hsent_by_time Hin_queue).
          lia.
        }
        {
          specialize (Hsent_by_time p).
          assert (Hin_queue : In p (pre ++ delivered :: post)).
          {
            apply in_app_iff.
            right.
            simpl.
            right.
            exact Hin_post.
          }
          specialize (Hsent_by_time Hin_queue).
          lia.
        }
      }
    }
    {
      apply in_app_iff in Hin.
      destruct Hin as [Hin_new | Hin_old].
      {
        eapply tag_packets_from_sent_by_time; eauto.
      }
      {
        specialize (Hsent_by_time p Hin_old).
        lia.
      }
    }
    {
      apply in_app_iff in Hin.
      destruct Hin as [Hin_new | Hin_old].
      {
        eapply tag_packets_from_sent_by_time; eauto.
      }
      {
        specialize (Hsent_by_time p Hin_old).
        lia.
      }
    }
    {
      apply in_app_iff in Hin.
      destruct Hin as [Hin_new | Hin_old].
      {
        eapply tag_packets_from_sent_by_time; eauto.
      }
      {
        specialize (Hsent_by_time p Hin_old).
        lia.
      }
    }
    {
      rewrite Hpackets in Hsent_by_time.
      apply in_app_iff in Hin.
      destruct Hin as [Hin_pre | Hin_post].
      {
        specialize (Hsent_by_time p).
        assert (Hin_queue : In p (pre ++ dropped :: post)).
        {
          apply in_app_iff.
          left.
          exact Hin_pre.
        }
        specialize (Hsent_by_time Hin_queue).
        lia.
      }
      {
        specialize (Hsent_by_time p).
        assert (Hin_queue : In p (pre ++ dropped :: post)).
        {
          apply in_app_iff.
          right.
          simpl.
          right.
          exact Hin_post.
        }
        specialize (Hsent_by_time Hin_queue).
        lia.
      }
    }
    {
      specialize (Hsent_by_time p Hin).
      lia.
    }
  Qed.

  Lemma timed_step_delivered_after_sent :
    forall net net' ev p outputs packets,
      packets_sent_by_time net ->
      timed_step net net' ev ->
      te_kind ev = TimedEventDeliver p outputs packets ->
      tp_sent_at p < te_time ev.
  Proof.
    intros net net' ev p outputs packets Hsent_by_time Hstep Hkind.
    unfold packets_sent_by_time in Hsent_by_time.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs0 d sent
        new_packets next_id' Htime Hpackets Hhandler Htag
      | net0 event_time h inp outputs0 d sent new_packets next_id'
        Htime Hhandler Htag
      | net0 event_time h outputs0 d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time h tm outputs0 d sent timer_commands
        new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hpackets
      | net0 event_time Htime ];
      simpl in Hkind; inversion Hkind; subst; clear Hkind;
      try discriminate.
    rewrite Hpackets in Hsent_by_time.
    assert (Hin_queue : In p (pre ++ p :: post)).
    {
      apply in_app_iff.
      right.
      simpl.
      left.
      reflexivity.
    }
    specialize (Hsent_by_time p Hin_queue).
    simpl.
    lia.
  Qed.

  Lemma timed_step_star_packets_sent_by_time :
    forall net net' tr,
      packets_sent_by_time net ->
      timed_step_star net net' tr ->
      packets_sent_by_time net'.
  Proof.
    intros net net' tr Hsent_by_time Hstar.
    induction Hstar as [net0 | net1 net2 net3 ev tr Hstep Hstar IH].
    {
      exact Hsent_by_time.
    }
    {
      apply IH.
      eapply timed_step_packets_sent_by_time; eauto.
    }
  Qed.
End TimedNetworkPacketTime.
