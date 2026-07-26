(**
  Timed Verdi-style network semantics.

  This file gives a small generic execution model for distributed protocols
  written as pure handlers.  Protocol authors instantiate
  [TimedProtocolParams] with node names, messages, local state, inputs, outputs,
  startup handlers, packet handlers, input handlers, and timer handlers.
  Separately, [TimedEnvironmentParams] supplies the local-clock function used to
  reason about timer delivery and to compute the current local time passed to
  packet and timer handlers.

  The central state is [timed_network].  A [timed_step] either delivers a
  packet, injects an external input, starts a node, fires a scheduled timer,
  drops a packet, or advances physical time without a protocol event.
  [initialized_timed_execution] is the finite-execution predicate used by the
  Streamlet development.

  The main environment vocabulary is also here: [bounded_timer_fairness] and
  [local_timer_clock_environment] express timer assumptions, while
  [reliable_delivery_across_gst] expresses the usual reliable partially
  synchronous network and [bounded_queue_delivery_after] expresses a weaker
  bounded-per-sender-queue model.  The semantics itself is
  protocol-independent; GST and delivery bounds appear only in these reusable
  predicates.

  Background: this follows Verdi's functional-handler style.  The
  #<a href="https://homes.cs.washington.edu/~ztatlock/pubs/verdi-wilcox-pldi15.pdf">Verdi paper</a>#
  is the PLDI 2015 paper "Verdi: A Framework for Implementing and Formally
  Verifying Distributed Systems".

  The Verdi source links below are stable permalinks to the corresponding
  uwplse/verdi definitions.  Most names in these HTML files are hyperlinks to
  their definitions.
*)

From Stdlib Require Import Arith Lia List.
From stdpp Require Import base decidable numbers.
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

  This file keeps the Verdi style of pure protocol handlers.  The protocol
  interface is defined by [TimedProtocolParams], while [TimedEnvironmentParams]
  supplies the local-clock model used by the network/timer semantics.  The
  network state, packet queue, physical clock, startup events, and timers are
  all defined here.

  Event timestamps, packet send times, GST, Delta, and application epoch-start
  functions are interpreted in global physical time.  Timer deadlines are local
  clock readings: a timer becomes eligible when the owner's local clock reaches
  the scheduled deadline.  The exact-clock model is recovered by taking
  [local_time h t = t].
*)

Section TimedNetwork.
  (**
    Verdi analogue: #<a href="https://github.com/uwplse/verdi/blob/7e1641b758d8f0032aa7de63620bc115330e0a6b/theories/Core/Net.v&#35;L31-L43">MultiParams</a>#.

    The common shape is the Verdi API for distributed protocols: node names,
    messages, local state, initial state, network-message handlers, and external
    input handlers.  The changes here are:

    - [NodeState] is named explicitly rather than inherited through
      [BaseParams].
    - equality uses stdpp [EqDecision].
    - startup and timer handlers are part of the protocol interface, because
      Streamlet progress depends on a pacemaker.
    - packet handlers receive the receiver's current local-clock reading.
      This is needed for protocols such as MCP whose message-processing rules
      distinguish packets delivered before or after a local deadline.  The
      local-clock function itself still lives in [TimedEnvironmentParams], so
      protocol code only sees the current reading selected by the semantics,
      not the entire clock model.
  *)
  Class TimedProtocolParams := {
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
    init_handlers : name -> NodeState;
    timer_payload : Type;
    timer_payload_eq_dec : EqDecision timer_payload;
    net_handlers :
      LocalTime -> name -> name -> msg -> NodeState ->
      list output * NodeState * list (name * msg);
    net_timer_commands :
      LocalTime -> name -> name -> msg -> NodeState ->
      list (timer_command timer_payload);
    input_handlers :
      name -> input -> NodeState ->
      list output * NodeState * list (name * msg);
    input_timer_commands :
      name -> input -> NodeState ->
      list (timer_command timer_payload);
    startup_handler :
      name -> NodeState ->
      list output * NodeState * list (name * msg) *
        list (timer_command timer_payload);
    (* The first argument is the receiver's current local-clock reading when
       the timer fires.  It is not the scheduled deadline: timer handlers must
       be able to notice that a late timer has crossed later local-time guards. *)
    handle_timer :
      LocalTime -> name -> timer_payload -> NodeState ->
      list output * NodeState * list (name * msg) *
        list (timer_command timer_payload);
  }.

  Class TimedEnvironmentParams `{TimedProtocolParams} := {
    environment_local_time : name -> GlobalTime -> LocalTime;
  }.

  Class TimedParams := {
    timed_protocol_params :> TimedProtocolParams;
    timed_environment_params :> TimedEnvironmentParams;
  }.

  Context {timed_params : TimedParams}.
  #[local] Existing Instance timed_protocol_params.
  #[local] Existing Instance timed_environment_params.
  #[local] Existing Instance timer_payload_eq_dec.
  #[local] Instance timed_name_eq_dec : EqDecision name := name_eq_dec.

  Definition local_time : name -> GlobalTime -> LocalTime :=
    environment_local_time.

  (**
    Verdi analogue: #<a href="https://github.com/uwplse/verdi/blob/7e1641b758d8f0032aa7de63620bc115330e0a6b/theories/Core/Net.v&#35;L310-L312">packet</a>#.

    Verdi packets contain source, destination, and body.  Timed packets keep
    those fields and add semantic metadata: a fresh packet id, the handler owner
    that emitted the packet, and the physical send time.  The extra metadata is
    ghost state for the network/timing model; protocol handlers still receive
    only the source, destination, and message body.
  *)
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
    st_timer : timer_payload;
  }.

  (**
    Verdi analogue: #<a href="https://github.com/uwplse/verdi/blob/7e1641b758d8f0032aa7de63620bc115330e0a6b/theories/Core/Net.v&#35;L320-L324">network and step_async_init</a>#.

    Verdi's asynchronous network is just an in-flight packet list plus local
    node state.  This timed version keeps those fields and adds a physical-time
    horizon, scheduled one-shot timers, startup bookkeeping, and the next packet
    id.  These additions are the minimum extra state needed to state
    partial-synchrony and timer assumptions without making them Streamlet
    specific.
  *)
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
      (commands : list (timer_command timer_payload))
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
  | TimedEventDeliverTimers
      (delivered_packet : timed_packet)
      (outputs : list output)
      (new_packets : list timed_packet)
      (timer_commands : list (timer_command timer_payload))
  | TimedEventInput
      (dst : name)
      (inp : input)
      (outputs : list output)
      (new_packets : list timed_packet)
      (timer_commands : list (timer_command timer_payload))
  | TimedEventStartup
      (node : name)
      (outputs : list output)
      (new_packets : list timed_packet)
      (timer_commands : list (timer_command timer_payload))
  | TimedEventTimer
      (node : name)
      (fired_timer : timer_payload)
      (outputs : list output)
      (new_packets : list timed_packet)
      (timer_commands : list (timer_command timer_payload))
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
    | TimedEventDeliverTimers _ _ packets _ => packets
    | TimedEventInput _ _ _ packets _ => packets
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
    | TimedEventDeliverTimers p outputs _ _ =>
        tp_dst p = h /\ In out outputs
    | TimedEventInput h' _ outputs _ _ =>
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
    | TimedEventInput h' inp' _ _ _ => h' = h /\ inp' = inp
    | _ => False
    end.

  Definition event_timer
      (h : name) (tm : timer_payload) (ev : timed_event) : Prop :=
    match te_kind ev with
    | TimedEventTimer h' tm' _ _ _ => h' = h /\ tm' = tm
    | _ => False
    end.

  Definition event_timer_commands
      (h : name) (commands : list (timer_command timer_payload))
      (ev : timed_event) : Prop :=
    match te_kind ev with
    | TimedEventInput h' _ _ _ commands' =>
        h' = h /\ commands' = commands
    | TimedEventDeliverTimers p _ _ commands' =>
        tp_dst p = h /\ commands' = commands
    | TimedEventStartup h' _ _ commands' =>
        h' = h /\ commands' = commands
    | TimedEventTimer h' _ _ _ commands' =>
        h' = h /\ commands' = commands
    | _ => False
    end.

  Definition event_schedules_timer
      (h : name) (deadline : LocalTime) (tm : timer_payload)
      (ev : timed_event) : Prop :=
    exists commands,
      event_timer_commands h commands ev /\
      In (ScheduleTimerAt deadline tm) commands.

  (**
    Timer firings respect nondecreasing rank order for each eligible node.
    Equal-rank timers may fire in either physical order, because real
    schedulers serialize simultaneous due timers rather than firing them at the
    exact same instant.
  *)
  Definition timers_ordered_by
      (Eligible : name -> Prop) (timer_rank : timer_payload -> nat)
      (tr : list timed_event) : Prop :=
    forall h tm1 tm2 ev1 ev2,
      Eligible h ->
      In ev1 tr ->
      In ev2 tr ->
      event_timer h tm1 ev1 ->
      event_timer h tm2 ev2 ->
      te_time ev1 < te_time ev2 ->
      timer_rank tm1 <= timer_rank tm2.

  (**
    Tracked lower-rank timers do not remain pending while a higher-rank tracked
    timer for the same node fires.

    [timers_ordered_by] only relates timer events that actually occur.  This
    predicate is the corresponding local scheduler fairness property for
    one-shot timers: after a tracked timer has been scheduled, a later firing
    of a higher-rank tracked timer implies that the lower-rank timer has also
    fired no later than that event.  Protocols instantiate [Tracked] and
    [timer_rank]; the timed network semantics itself does not know what the
    ranks mean.
  *)
  Definition timers_no_overtake_by
      (Eligible : name -> Prop) (Tracked : timer_payload -> Prop)
      (timer_rank : timer_payload -> nat)
      (tr : list timed_event) : Prop :=
    forall h tm_lower tm_higher ev_scheduled_lower ev_higher,
      Eligible h ->
      Tracked tm_lower ->
      Tracked tm_higher ->
      In ev_scheduled_lower tr ->
      In ev_higher tr ->
      (exists deadline,
        event_schedules_timer h deadline tm_lower ev_scheduled_lower) ->
      event_timer h tm_higher ev_higher ->
      te_time ev_scheduled_lower < te_time ev_higher ->
      timer_rank tm_lower < timer_rank tm_higher ->
      exists ev_lower,
        In ev_lower tr /\
        event_timer h tm_lower ev_lower /\
        te_time ev_lower <= te_time ev_higher.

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
      (timer_deadline : timer_payload -> PhysTimeNano)
      (timer_slack : PhysTimeNano)
      (tr : list timed_event) (end_time : PhysTimeNano) : Prop := {
    clock_timer_not_early :
      forall h tm ev,
        Eligible h ->
        In ev tr ->
        event_timer h tm ev ->
        timer_deadline tm <= te_time ev;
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

  (**
    Honest local clocks do not run backward as global physical time advances.

    This is independent of bounded skew: a function can remain within
    [clock_epsilon] of global time while briefly decreasing.  One-shot
    protocols need both facts.  If a phase timer runs before a quorum-forming
    packet delivery, monotonicity ensures that the later packet handler still
    observes the phase deadline as due.
  *)
  Definition monotone_local_clock
      (Eligible : name -> Prop) : Prop :=
    forall h t t',
      Eligible h ->
      t <= t' ->
      local_time h t <= local_time h t'.

  Definition timer_fired_after_schedule_before
      (h : name) (tm : timer_payload) (due_time : GlobalTime)
      (ev_sched : timed_event) (tr : list timed_event) : Prop :=
    exists ev_fire,
      In ev_fire tr /\
      event_timer h tm ev_fire /\
      te_time ev_sched < te_time ev_fire /\
      te_time ev_fire < due_time.

  (**
    Local-clock timer fairness for one-shot timers.

    A scheduled timer becomes due once the owner's local clock reaches the
    scheduled local deadline, but the timer should only be forced while it is
    still pending.  The
    [~ timer_fired_after_schedule_before ... ev_sched ...] premise is what
    makes this compatible with one-shot timers and long traces: after this
    scheduled instance has fired, later due times no longer demand another
    firing.  "After" is strict in physical time.  In particular, when a timer
    callback schedules the same payload again, that callback is the new
    schedule event and must not count as the firing of its own successor.
    The premise is relative to [ev_sched], so an earlier firing of the same
    timer payload does not excuse a later re-scheduling.
  *)
  Definition bounded_local_timer_fairness
      (timer_lag : GlobalTime)
      (tr : list timed_event) (end_time : GlobalTime) : Prop :=
    forall h deadline tm ev_sched due_time,
      In ev_sched tr ->
      event_schedules_timer h deadline tm ev_sched ->
      te_time ev_sched <= due_time ->
      deadline <= local_time h due_time ->
      ~ timer_fired_after_schedule_before h tm due_time ev_sched tr ->
      due_time + timer_lag <= end_time ->
      exists ev_fire,
        In ev_fire tr /\
        event_timer h tm ev_fire /\
        due_time <= te_time ev_fire /\
        te_time ev_fire <= due_time + timer_lag.

  (**
    The restriction of [bounded_local_timer_fairness] to selected nodes and
    timer payloads.  This is useful for a protocol projection: liveness of one
    projected instance needs fairness only for that instance's honest timers,
    while unrelated timers may be omitted from the projected trace.
  *)
  Definition bounded_local_timer_fairness_for
      (Eligible : name -> Prop) (Tracked : timer_payload -> Prop)
      (timer_lag : GlobalTime)
      (tr : list timed_event) (end_time : GlobalTime) : Prop :=
    forall h deadline tm ev_sched due_time,
      Eligible h ->
      Tracked tm ->
      In ev_sched tr ->
      event_schedules_timer h deadline tm ev_sched ->
      te_time ev_sched <= due_time ->
      deadline <= local_time h due_time ->
      ~ timer_fired_after_schedule_before h tm due_time ev_sched tr ->
      due_time + timer_lag <= end_time ->
      exists ev_fire,
        In ev_fire tr /\
        event_timer h tm ev_fire /\
        due_time <= te_time ev_fire /\
        te_time ev_fire <= due_time + timer_lag.

  Record local_timer_clock_environment
      (Eligible : name -> Prop)
      (timer_deadline : timer_payload -> LocalTime)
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
    | TimedEventDeliverTimers p' _ _ _ => p' = p
    | _ => False
    end.

  Definition dropped_in_event (p : timed_packet) (ev : timed_event) : Prop :=
    match te_kind ev with
    | TimedEventDrop p' => p' = p
    | _ => False
    end.

  (**
    Verdi analogues: #<a href="https://github.com/uwplse/verdi/blob/7e1641b758d8f0032aa7de63620bc115330e0a6b/theories/Core/Net.v&#35;L326-L340">step_async</a>#
    and #<a href="https://github.com/uwplse/verdi/blob/7e1641b758d8f0032aa7de63620bc115330e0a6b/theories/Core/Net.v&#35;L396-L413">step_drop</a>#.

    [TimedStepDeliver] and [TimedStepInput] mirror Verdi's deliver/input cases:
    run the appropriate pure handler, update that node's local state, and put
    newly sent packets at the front of the packet queue.  Delivery handlers may
    also schedule timers through [net_timer_commands]; the step records a
    [TimedEventDeliverTimers] event exactly when those commands are nonempty.
    [TimedStepInput] is the no-timer case and is only available when the
    protocol's [input_timer_commands] are empty; otherwise
    [TimedStepInputTimers] must be used so scheduled timers cannot be silently
    lost.  [TimedStepDrop] mirrors Verdi's explicit packet-drop case.

    The timed semantics changes the event shape and available steps.  Each real
    step chooses a strictly later physical timestamp and records a [timed_event].
    The semantics also has startup events, timer-firing events, and an idle
    time-advance event.  Reliability and bounded-delay assumptions are not baked
    into [timed_step]; they are stated as separate trace predicates below.

    Startup is the lifecycle boundary for node-local protocol state.  A node can
    receive packets, external inputs, or timer callbacks only after its startup
    handler has run.  This matches the intended Verdi-style "node program is
    initialized before it handles events" model and prevents a late startup from
    resetting state that was already updated by earlier handlers.
  *)
  Inductive timed_step : timed_network -> timed_network -> timed_event -> Prop :=
  | TimedStepDeliver :
      forall net event_time pre post p outputs d sent new_packets next_id',
        tn_time net < event_time ->
        tn_packets net = pre ++ p :: post ->
        In (tp_dst p) (tn_started net) ->
        net_handlers
          (local_time (tp_dst p) event_time)
          (tp_dst p) (tp_src p) (tp_body p)
          (tn_state net (tp_dst p)) =
          (outputs, d, sent) ->
        tag_packets_from
          event_time (tn_next_id net) (tp_dst p) sent =
          (new_packets, next_id') ->
        let timer_commands :=
          net_timer_commands
            (local_time (tp_dst p) event_time)
            (tp_dst p) (tp_src p) (tp_body p)
            (tn_state net (tp_dst p)) in
        timed_step net
          (net
             &: _tn_time .= event_time
             &: _tn_state .=
                  (update_node_state (tn_state net) (tp_dst p) d)
             &: _tn_packets .= (new_packets ++ pre ++ post)
             &: _tn_timers .=
                  apply_timer_commands
                    (tp_dst p) timer_commands (tn_timers net)
             &: _tn_next_id .= next_id')
          {|
            te_time := event_time;
            te_kind :=
              match timer_commands with
              | [] => TimedEventDeliver p outputs new_packets
              | _ :: _ =>
                  TimedEventDeliverTimers
                    p outputs new_packets timer_commands
              end;
          |}
  | TimedStepInput :
      forall net event_time h inp outputs d sent new_packets next_id',
        tn_time net < event_time ->
        In h (tn_started net) ->
        input_handlers h inp (tn_state net h) =
          (outputs, d, sent) ->
        input_timer_commands h inp (tn_state net h) = [] ->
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
            te_kind := TimedEventInput h inp outputs new_packets [];
          |}
  | TimedStepInputTimers :
      forall net event_time h inp outputs d sent timer_commands
        new_packets next_id',
        tn_time net < event_time ->
        In h (tn_started net) ->
        input_handlers h inp (tn_state net h) =
          (outputs, d, sent) ->
        input_timer_commands h inp (tn_state net h) = timer_commands ->
        tag_packets_from event_time (tn_next_id net) h sent =
          (new_packets, next_id') ->
        timed_step net
          (net
             &: _tn_time .= event_time
             &: _tn_state .= (update_node_state (tn_state net) h d)
             &: _tn_packets .= (new_packets ++ tn_packets net)
             &: _tn_timers .=
                  apply_timer_commands h timer_commands (tn_timers net)
             &: _tn_next_id .= next_id')
          {|
            te_time := event_time;
            te_kind :=
              TimedEventInput h inp outputs new_packets timer_commands;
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
        In (st_owner scheduled) (tn_started net) ->
        st_deadline scheduled <=
        local_time (st_owner scheduled) event_time ->
        handle_timer
          (local_time (st_owner scheduled) event_time)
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

  (**
    Verdi analogue: #<a href="https://github.com/uwplse/verdi/blob/7e1641b758d8f0032aa7de63620bc115330e0a6b/theories/Core/Net.v&#35;L105-L110">refl_trans_1n_trace</a>#
    and #<a href="https://github.com/uwplse/verdi/blob/7e1641b758d8f0032aa7de63620bc115330e0a6b/theories/Core/Net.v&#35;L340">step_async_star</a>#.

    This is the same finite-prefix idea as Verdi's reflexive-transitive closure,
    specialized to [timed_step] and storing one [timed_event] per step.
  *)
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
      (h : name) (tm : timer_payload) (deadline : PhysTimeNano)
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

  (**
    Two timed packets have the same operational contents when they agree on
    their sender, network endpoints, message body, and physical send time.
    [tp_id] is deliberately omitted: it is ghost bookkeeping allocated by one
    execution and is not visible to protocol handlers.
  *)
  Definition same_packet_contents
      (p q : timed_packet) : Prop :=
    tp_sender p = tp_sender q /\
    tp_src p = tp_src q /\
    tp_dst p = tp_dst q /\
    tp_body p = tp_body q /\
    tp_sent_at p = tp_sent_at q.

  (**
    Delivery of [p] up to ghost packet renaming.  This is the appropriate
    observation for trace projections that filter unrelated traffic: the two
    executions allocate different [tp_id] values, but deliver the same message
    from the same sender to the same destination at the same send time.
  *)
  Definition delivered_same_contents_in_trace_by
      (p : timed_packet) (deadline : PhysTimeNano)
      (tr : list timed_event) : Prop :=
    exists delivered,
      same_packet_contents p delivered /\
      delivered_in_trace_by delivered deadline tr.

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

  (**
    Delivery deadline in the reliable partially synchronous model.

    A packet sent at global physical time [sent_at] before GST may be delayed
    throughout the asynchronous prefix, but must arrive within [Delta] after
    GST.  A packet sent at or after GST must arrive within [Delta] of its send
    time.  Both cases are exactly [max GST sent_at + Delta].
  *)
  Definition reliable_delivery_deadline
      (GST Delta sent_at : PhysTimeNano) : PhysTimeNano :=
    Nat.max GST sent_at + Delta.

  Definition same_packet_queue (p q : timed_packet) : Prop :=
    tp_sender p = tp_sender q.

  Definition same_packet_queueb (p q : timed_packet) : bool :=
    bool_decide (tp_sender p = tp_sender q).

  Definition newer_same_queue_packet_before
      (p : timed_packet) (deadline : PhysTimeNano)
      (q : timed_packet) : bool :=
    same_packet_queueb p q &&
    bool_decide (tp_id p < tp_id q) &&
    bool_decide (tp_sent_at p <= tp_sent_at q) &&
    bool_decide (tp_sent_at q <= deadline).

  Definition newer_same_queue_packets_before
      (p : timed_packet) (deadline : PhysTimeNano)
      (tr : list timed_event) : list timed_packet :=
    List.filter
      (newer_same_queue_packet_before p deadline)
      (sent_packets_in_trace tr).

  Definition packet_from_sender_between
      (sender : name) (lo hi : PhysTimeNano) (p : timed_packet) : bool :=
    bool_decide (tp_sender p = sender) &&
    bool_decide (lo <= tp_sent_at p) &&
    bool_decide (tp_sent_at p <= hi).

  Definition packets_from_sender_between
      (sender : name) (lo hi : PhysTimeNano)
      (tr : list timed_event) : list timed_packet :=
    List.filter
      (packet_from_sender_between sender lo hi)
      (sent_packets_in_trace tr).

  Definition event_sender_packet_bound_for
      (sender : name) (C : nat) (tr : list timed_event) : Prop :=
    forall ev,
      In ev tr ->
      length
        (List.filter
          (fun p => bool_decide (tp_sender p = sender))
          (event_sent_packets ev)) <= C.

  Definition event_sender_packet_bound
      (C : nat) (tr : list timed_event) : Prop :=
    forall sender, event_sender_packet_bound_for sender C tr.

  (**
    A bounded per-sender queue with capacity [K] retains [p] until [deadline]
    if fewer than [K] newer packets from the same sender have been enqueued by
    then.  This captures the sender-fair queue abstraction needed by liveness
    proofs: stale packets from one sender may be displaced by that same
    sender's later traffic, but Byzantine traffic from a different sender
    cannot evict honest packets in this queue.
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
    Reliable delivery across GST, stated as an assumption over a finite trace.

    Every reliable packet visible as sent in [tr], including a packet sent
    before GST, has a delivery event by [max GST sent_at + Delta] whenever the
    observed execution prefix reaches that deadline.  This predicate constrains
    traces generated by [timed_step]; it does not add a delivery rule or change
    the operational semantics.
  *)
  Definition reliable_delivery_across_gst
      (GST Delta : PhysTimeNano) (reliable : timed_packet -> Prop)
      (tr : list timed_event) (end_time : PhysTimeNano) : Prop :=
    forall p,
      sent_in_trace p tr ->
      reliable p ->
      reliable_delivery_deadline GST Delta (tp_sent_at p) <= end_time ->
      delivered_in_trace_by
        p (reliable_delivery_deadline GST Delta (tp_sent_at p)) tr.

  (**
    Reliable delivery across GST up to the ghost packet identifier.

    This is the projection-stable form of [reliable_delivery_across_gst].
    A projected execution may allocate a different [tp_id] after unrelated
    traffic is removed, while preserving every field visible to protocol
    handlers.  The delivered packet must therefore have
    [same_packet_contents] as the sent packet.
  *)
  Definition same_contents_reliable_delivery_across_gst
      (GST Delta : PhysTimeNano) (reliable : timed_packet -> Prop)
      (tr : list timed_event) (end_time : PhysTimeNano) : Prop :=
    forall p,
      sent_in_trace p tr ->
      reliable p ->
      reliable_delivery_deadline GST Delta (tp_sent_at p) <= end_time ->
      delivered_same_contents_in_trace_by
        p (reliable_delivery_deadline GST Delta (tp_sent_at p)) tr.

  (**
    Bounded-queue delivery weakens raw reliable delivery: a reliable packet sent
    after GST is delivered only if the finite per-sender queue would still
    retain it until its delivery deadline.  This is the generic hook for
    implementations that replace stale packets from the same sender instead of
    buffering an unbounded pre-GST or backpressure backlog.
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

  (**
    Bounded-queue delivery up to ghost packet renaming.  This weakens
    [bounded_queue_delivery_after] only in the unobservable [tp_id] field and is
    therefore stable under trace projections that remove unrelated packets.
  *)
  Definition bounded_queue_same_contents_delivery_after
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
      delivered_same_contents_in_trace_by
        p (gst_delivery_deadline GST Delta (tp_sent_at p)) tr.

  Definition post_gst_synchronous_prefix
      (GST Delta : PhysTimeNano) (reliable : timed_packet -> Prop)
      (tr : list timed_event) (end_time : PhysTimeNano) : Prop :=
    no_reliable_drops_after GST reliable tr /\
    bounded_delivery_after GST Delta reliable tr end_time.

  (**
    The paper-model reliability contract implies the older post-GST-only
    delivery contract.  This adapter lets proofs that only use packets sent
    after GST retain their existing local reasoning.
  *)
  Lemma reliable_delivery_across_gst_implies_bounded_delivery_after
      (GST Delta : PhysTimeNano) (reliable : timed_packet -> Prop)
      (tr : list timed_event) (end_time : PhysTimeNano) :
    reliable_delivery_across_gst GST Delta reliable tr end_time ->
    bounded_delivery_after GST Delta reliable tr end_time.
  Proof.
    intros Hreliable p Hsent Hpacket Hafter Hdeadline.
    assert
      (Hdeadlines :
        reliable_delivery_deadline GST Delta (tp_sent_at p) =
        gst_delivery_deadline GST Delta (tp_sent_at p)).
    {
      unfold reliable_delivery_deadline, gst_delivery_deadline.
      assert (Hafter_delta : GST <= tp_sent_at p + Delta).
      {
        lia.
      }
      rewrite (Nat.max_r _ _ Hafter).
      rewrite (Nat.max_r _ _ Hafter_delta).
      reflexivity.
    }
    rewrite <- Hdeadlines.
    apply Hreliable; try assumption.
    rewrite Hdeadlines.
    exact Hdeadline.
  Qed.

  Lemma
    same_contents_reliable_delivery_across_gst_implies_bounded_queue_delivery
      (GST Delta : PhysTimeNano) (queue_capacity : nat)
      (reliable : timed_packet -> Prop)
      (tr : list timed_event) (end_time : PhysTimeNano) :
    same_contents_reliable_delivery_across_gst
      GST Delta reliable tr end_time ->
    bounded_queue_same_contents_delivery_after
      GST Delta queue_capacity reliable tr end_time.
  Proof.
    intros Hreliable p Hsent Hpacket Hafter Hdeadline _Hretained.
    assert
      (Hdeadlines :
        reliable_delivery_deadline GST Delta (tp_sent_at p) =
        gst_delivery_deadline GST Delta (tp_sent_at p)).
    {
      unfold reliable_delivery_deadline, gst_delivery_deadline.
      assert (Hafter_delta : GST <= tp_sent_at p + Delta).
      {
        lia.
      }
      rewrite (Nat.max_r _ _ Hafter).
      rewrite (Nat.max_r _ _ Hafter_delta).
      reflexivity.
    }
    rewrite <- Hdeadlines.
    apply Hreliable; try assumption.
    rewrite Hdeadlines.
    exact Hdeadline.
  Qed.

  (** ** Helper lemmas *)

  (* begin hide *)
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
  (* end hide *)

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

  Lemma tag_packets_from_length :
    forall now next src ps tagged next',
      tag_packets_from now next src ps = (tagged, next') ->
      length tagged = length ps.
  Proof.
    intros now next src ps.
    revert next.
    induction ps as [| [dst body] ps IH];
      intros next tagged next' Htag; simpl in Htag.
    {
      inversion Htag; subst.
      reflexivity.
    }
    destruct (tag_packets_from now (S next) src ps)
      as [tagged_rest next_rest] eqn:Hrest.
    inversion Htag; subst.
    simpl.
    rewrite (IH _ _ _ Hrest).
    reflexivity.
  Qed.

  Lemma tag_packets_from_sender_filter_length_le :
    forall now next src ps tagged next' sender,
      tag_packets_from now next src ps = (tagged, next') ->
      length
        (List.filter
          (fun p => bool_decide (tp_sender p = sender))
          tagged) <= length ps.
  Proof.
    intros now next src ps.
    revert next.
    induction ps as [| [dst body] ps IH];
      intros next tagged next' sender Htag; simpl in Htag.
    {
      inversion Htag; subst.
      simpl.
      lia.
    }
    destruct (tag_packets_from now (S next) src ps)
      as [tagged_rest next_rest] eqn:Hrest.
    inversion Htag; subst.
    simpl.
    destruct (bool_decide (src = sender)).
    {
      simpl.
      pose proof (IH _ _ _ sender Hrest) as Htail.
      lia.
    }
    {
      pose proof (IH _ _ _ sender Hrest) as Htail.
      lia.
    }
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

  Lemma timed_step_started_source :
    forall net net' ev h,
      timed_step net net' ev ->
      In h (tn_started net') ->
      In h (tn_started net) \/ event_startup h ev.
  Proof.
    intros net net' ev h Hstep Hstarted.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent
        new_packets next_id' Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h0 inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h0 inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h0 outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline
        Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      destruct net0;
      cbn [Lens.set Lens.over
        _tn_time _tn_state _tn_packets _tn_timers _tn_started _tn_next_id
        tn_started event_startup te_kind] in *;
      simpl in *.
    all: try (left; exact Hstarted).
    destruct Hstarted as [Heq | Hstarted].
    {
      subst h.
      right.
      unfold event_startup.
      simpl.
      split; reflexivity.
    }
    {
      left.
      exact Hstarted.
    }
  Qed.

  Lemma timed_step_star_started_source :
    forall net net' tr h,
      timed_step_star net net' tr ->
      In h (tn_started net') ->
      In h (tn_started net) \/
      exists ev,
        In ev tr /\ event_startup h ev.
  Proof.
    intros net net' tr h Hstar.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros Hstarted.
    {
      left.
      exact Hstarted.
    }
    {
      destruct (IH Hstarted) as [Hstarted_mid | [ev_start [Hin Hstartup]]].
      {
        destruct
          (timed_step_started_source
             (net:=net1) (net':=net2) (ev:=ev)
             h Hstep Hstarted_mid)
          as [Hstarted_initial | Hstartup].
        {
          left.
          exact Hstarted_initial.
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
            exact Hstartup.
          }
        }
      }
      {
        right.
        exists ev_start.
        split.
        {
          simpl.
          right.
          exact Hin.
        }
        {
          exact Hstartup.
        }
      }
    }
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
        Htime Hhandler Htimer_commands_empty Htag
      | net event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
      | net event_time pre post dropped Htime Hpackets
      | net event_time Htime ]; simpl in *.
    {
      destruct
        (net_timer_commands
           (local_time (tp_dst delivered) event_time)
           (tp_dst delivered) (tp_src delivered) (tp_body delivered)
           (tn_state net (tp_dst delivered)));
        simpl in Hin.
      all: eapply tag_packets_from_sent_at; eauto.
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

  Lemma apply_timer_commands_in_inv :
    forall h commands timers scheduled,
      In scheduled (apply_timer_commands h commands timers) ->
      In scheduled timers \/
      exists deadline tm,
        scheduled =
        {|
          st_owner := h;
          st_deadline := deadline;
          st_timer := tm;
        |} /\
        In (ScheduleTimerAt deadline tm) commands.
  Proof.
    intros h commands.
    induction commands as [| command commands IH];
      intros timers scheduled Hin.
    {
      simpl in Hin.
      left.
      exact Hin.
    }
    destruct command as [deadline tm].
    simpl in Hin.
    specialize (IH _ _ Hin).
    destruct IH as [Hin_old | [deadline' [tm' [Hscheduled Hcmd]]]].
    {
      simpl in Hin_old.
      destruct Hin_old as [Hscheduled | Hin_old].
      {
        subst scheduled.
        right.
        exists deadline, tm.
        simpl.
        split.
        {
          reflexivity.
        }
        {
          left.
          reflexivity.
        }
      }
      {
        left.
        exact Hin_old.
      }
    }
    {
      right.
      exists deadline', tm'.
      split.
      {
        exact Hscheduled.
      }
      {
        right.
        exact Hcmd.
      }
    }
  Qed.

  Lemma in_remove_timer_keeps_in_original :
    forall (scheduled fired : scheduled_timer) pre post,
      In scheduled (pre ++ post) ->
      In scheduled (pre ++ fired :: post).
  Proof.
    intros scheduled fired pre post Hin.
    apply in_app_iff in Hin.
    apply in_app_iff.
    destruct Hin as [Hin | Hin].
    {
      left.
      exact Hin.
    }
    {
      right.
      simpl.
      right.
      exact Hin.
    }
  Qed.

  Lemma timed_step_timers_post_source :
    forall net net' ev scheduled,
      timed_step net net' ev ->
      In scheduled (tn_timers net') ->
      In scheduled (tn_timers net) \/
      event_schedules_timer
        (st_owner scheduled) (st_deadline scheduled)
        (st_timer scheduled) ev.
  Proof.
    intros net net' ev scheduled Hstep Hin.
    destruct Hstep as
      [ net event_time pre post delivered outputs d sent
        new_packets next_id' Htime Hpackets Hhandler Htag
      | net event_time h inp outputs d sent new_packets next_id'
        Htime Hhandler Htimer_commands_empty Htag
      | net event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net event_time pre post fired outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
      | net event_time pre post dropped Htime Hpackets
      | net event_time Htime ];
      destruct net as
        [net_time net_state net_packets net_timers net_started net_next_id];
      cbn [Lens.set Lens.over
        _tn_time _tn_state _tn_packets _tn_timers _tn_started _tn_next_id
        tn_timers event_schedules_timer event_timer_commands] in *.
    {
      simpl in Hin.
      pose proof
        (apply_timer_commands_in_inv
           (tp_dst delivered) timer_commands net_timers scheduled Hin)
        as [Hin_old | [deadline [tm [Hscheduled Hcmd]]]].
      {
        left.
        exact Hin_old.
      }
      {
        subst scheduled.
        destruct timer_commands as [| command rest].
        {
          simpl in Hcmd.
          contradiction.
        }
        right.
        exists (command :: rest).
        simpl.
        split.
        {
          split; reflexivity.
        }
        {
          exact Hcmd.
        }
      }
    }

    {
      simpl in Hin.
      left.
      exact Hin.
    }
    {
      simpl in Hin.
      pose proof
        (apply_timer_commands_in_inv h timer_commands net_timers scheduled Hin)
        as [Hin_old | [deadline [tm [Hscheduled Hcmd]]]].
      {
        left.
        exact Hin_old.
      }
      {
        subst scheduled.
        right.
        exists timer_commands.
        simpl.
        split.
        {
          split; reflexivity.
        }
        {
          exact Hcmd.
        }
      }
    }
    {
      simpl in Hin.
      pose proof
        (apply_timer_commands_in_inv h timer_commands net_timers scheduled Hin)
        as [Hin_old | [deadline [tm [Hscheduled Hcmd]]]].
      {
        left.
        exact Hin_old.
      }
      {
        subst scheduled.
        right.
        exists timer_commands.
        simpl.
        split.
        {
          split; reflexivity.
        }
        {
          exact Hcmd.
        }
      }
    }
    {
      simpl in Hin.
      pose proof
        (apply_timer_commands_in_inv
           (st_owner fired) timer_commands (pre ++ post) scheduled Hin)
        as [Hin_old | [deadline [tm [Hscheduled Hcmd]]]].
      {
        left.
        rewrite Htimers.
        eapply in_remove_timer_keeps_in_original.
        exact Hin_old.
      }
      {
        subst scheduled.
        right.
        exists timer_commands.
        simpl.
        split.
        {
          split; reflexivity.
        }
        {
          exact Hcmd.
        }
      }
    }
    {
      simpl in Hin.
      left.
      exact Hin.
    }
    {
      simpl in Hin.
      left.
      exact Hin.
    }
  Qed.

  Lemma timed_step_timer_event_from_pending :
    forall net net' ev h tm,
      timed_step net net' ev ->
      event_timer h tm ev ->
      exists scheduled,
        In scheduled (tn_timers net) /\
        st_owner scheduled = h /\
        st_timer scheduled = tm.
  Proof.
    intros net net' ev h tm Hstep Htimer.
    destruct Hstep as
      [ net event_time pre post delivered outputs d sent
        new_packets next_id' Htime Hpackets Hhandler Htag
      | net event_time h' inp outputs d sent new_packets next_id'
        Htime Hhandler Htimer_commands_empty Htag
      | net event_time h' inp outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net event_time h' outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
      | net event_time pre post dropped Htime Hpackets
      | net event_time Htime ].
    {
      simpl in Htimer.
      destruct timer_commands; contradiction.
    }
    all: simpl in Htimer; try contradiction.
    destruct Htimer as [Howner Htm].
    exists scheduled.
    split.
    {
      rewrite Htimers.
      apply in_app_iff.
      right.
      simpl.
      left.
      reflexivity.
    }
    split; assumption.
  Qed.

  Lemma timed_step_star_timers_post_source :
    forall net net' tr scheduled,
      timed_step_star net net' tr ->
      In scheduled (tn_timers net') ->
      In scheduled (tn_timers net) \/
      exists ev_sched,
        In ev_sched tr /\
        event_schedules_timer
          (st_owner scheduled) (st_deadline scheduled)
          (st_timer scheduled) ev_sched.
  Proof.
    intros net net' tr scheduled Hstar.
    induction Hstar as [net0 | net1 net2 net3 ev tr Hstep Hstar IH];
      intros Hin.
    {
      left.
      exact Hin.
    }
    specialize (IH Hin).
    destruct IH as [Hin_net2 | [ev_sched [Hin_ev Hscheduled]]].
    {
      pose proof
        (@timed_step_timers_post_source
           net1 net2 ev scheduled Hstep Hin_net2)
        as [Hin_net1 | Hscheduled].
      {
        left.
        exact Hin_net1.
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
          exact Hscheduled.
        }
      }
    }
    {
      right.
      exists ev_sched.
      split.
      {
        simpl.
        right.
        exact Hin_ev.
      }
      {
        exact Hscheduled.
      }
    }
  Qed.

  Lemma timed_step_star_timer_event_source :
    forall net net' tr ev_fire h tm,
      timed_step_star net net' tr ->
      In ev_fire tr ->
      event_timer h tm ev_fire ->
      (exists scheduled,
        In scheduled (tn_timers net) /\
        st_owner scheduled = h /\
        st_timer scheduled = tm) \/
      exists deadline ev_sched,
        In ev_sched tr /\
        event_schedules_timer h deadline tm ev_sched /\
        te_time ev_sched < te_time ev_fire.
  Proof.
    intros net net' tr ev_fire h tm Hstar Hin Htimer.
    destruct
      (@timed_step_star_event_step
         net net' tr ev_fire Hstar Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    pose proof
      (@timed_step_timer_event_from_pending
         net_before net_after ev_fire h tm Hstep Htimer)
      as [scheduled [Hin_pending [Howner Htm]]].
    pose proof
      (@timed_step_star_timers_post_source
         net net_before pre scheduled Hprefix Hin_pending)
      as [Hin_initial | [ev_sched [Hin_sched Hscheduled]]].
    {
      left.
      exists scheduled.
      repeat split; assumption.
    }
    {
      right.
      exists (st_deadline scheduled), ev_sched.
      repeat split.
      {
        rewrite Htr.
        apply in_app_iff.
        left.
        exact Hin_sched.
      }
      {
        rewrite Howner in Hscheduled.
        rewrite Htm in Hscheduled.
        exact Hscheduled.
      }
      {
        pose proof
          (@event_time_in_timed_step_star_bounds
             net net_before pre ev_sched Hprefix Hin_sched)
          as [_ Hsched_time].
        destruct (timed_step_time Hstep) as [Hstep_time _].
        lia.
      }
    }
  Qed.

  Lemma initialized_timer_event_scheduled_before :
    forall tr net ev_fire h tm,
      initialized_timed_execution tr net ->
      In ev_fire tr ->
      event_timer h tm ev_fire ->
      exists deadline ev_sched,
        In ev_sched tr /\
        event_schedules_timer h deadline tm ev_sched /\
        te_time ev_sched < te_time ev_fire.
  Proof.
    intros tr net ev_fire h tm Hexec Hin Htimer.
    pose proof
      (@timed_step_star_timer_event_source
         timed_init_network net tr ev_fire h tm Hexec Hin Htimer)
      as [[scheduled [Hin_initial _]] | Hsource].
    {
      unfold timed_init_network in Hin_initial.
      simpl in Hin_initial.
      contradiction.
    }
    {
      exact Hsource.
    }
  Qed.

  Lemma timed_step_star_last_event_time :
    forall net net' tr ev,
      timed_step_star net net' (tr ++ [ev]) ->
      te_time ev = tn_time net'.
  Proof.
    intros net net' tr.
    revert net net'.
    induction tr as [| ev0 tr IH]; intros net net' ev Hstar.
    {
      simpl in Hstar.
      inversion Hstar as
        [| ? net_after ? ev_step tr_tail Hstep Htail];
        subst; clear Hstar.
      inversion Htail; subst; clear Htail.
      destruct (timed_step_time Hstep) as [_ Htime].
      exact Htime.
    }
    {
      simpl in Hstar.
      inversion Hstar as
        [| ? net_after ? ev_step tr_tail Hstep Htail];
        subst; clear Hstar.
      eapply IH; eauto.
    }
  Qed.

  Lemma initialized_timed_execution_last_event_time :
    forall tr net ev,
      initialized_timed_execution (tr ++ [ev]) net ->
      te_time ev = tn_time net.
  Proof.
    intros tr net ev Hexec.
    eapply timed_step_star_last_event_time.
    exact Hexec.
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

  Lemma filter_length_le_by_imp :
    forall {A : Type} (f g : A -> bool) xs,
      (forall x, f x = true -> g x = true) ->
      length (List.filter f xs) <= length (List.filter g xs).
  Proof.
    intros A f g xs Himp.
    induction xs as [| x xs IH].
    {
      simpl.
      apply Nat.le_0_l.
    }
    simpl.
    destruct (f x) eqn:Hfx.
    {
      rewrite (Himp x Hfx).
      simpl.
      lia.
    }
    {
      destruct (g x); simpl; lia.
    }
  Qed.

  Lemma filter_length_le_by_in_imp :
    forall {A : Type} (f g : A -> bool) xs,
      (forall x, In x xs -> f x = true -> g x = true) ->
      length (List.filter f xs) <= length (List.filter g xs).
  Proof.
    intros A f g xs Himp.
    induction xs as [| x xs IH].
    {
      simpl.
      apply Nat.le_0_l.
    }
    simpl.
    destruct (f x) eqn:Hfx.
    {
      rewrite (Himp x (or_introl eq_refl) Hfx).
      simpl.
      assert
        (Htail :
          length (List.filter f xs) <= length (List.filter g xs)).
      {
        apply IH.
        intros y Hin Hfy.
        apply Himp.
        {
          right.
          exact Hin.
        }
        {
          exact Hfy.
        }
      }
      lia.
    }
    {
      destruct (g x); simpl.
      {
        {
          eapply Nat.le_trans.
          {
            apply IH.
            intros y Hin Hfy.
            apply Himp.
            {
              right.
              exact Hin.
            }
            {
              exact Hfy.
            }
          }
          {
            lia.
          }
        }
      }
      {
        apply IH.
        intros y Hin Hfy.
        apply Himp.
        {
          right.
          exact Hin.
        }
        {
          exact Hfy.
        }
      }
    }
  Qed.

  Lemma newer_same_queue_packets_before_sender_window :
    forall p deadline tr,
      length (newer_same_queue_packets_before p deadline tr) <=
      length
        (packets_from_sender_between
          (tp_sender p) (tp_sent_at p) deadline tr).
  Proof.
    intros p deadline tr.
    unfold newer_same_queue_packets_before,
      packets_from_sender_between.
    apply filter_length_le_by_imp.
    intros q Hnewer.
    unfold newer_same_queue_packet_before in Hnewer.
    repeat rewrite andb_true_iff in Hnewer.
    destruct Hnewer as [[[Hsame _Hid] Hlo] Hhi].
    unfold packet_from_sender_between.
    apply bool_decide_eq_true_1 in Hsame.
    symmetry in Hsame.
    apply andb_true_intro.
    split.
    {
      apply andb_true_intro.
      split.
      {
        apply bool_decide_true.
        exact Hsame.
      }
      {
        exact Hlo.
      }
    }
    {
      exact Hhi.
    }
  Qed.

  Lemma event_sender_packet_bound_for_cons :
    forall sender C ev tr,
      event_sender_packet_bound_for sender C (ev :: tr) ->
      event_sender_packet_bound_for sender C tr.
  Proof.
    intros sender C ev tr Hbound ev' Hin.
    apply Hbound.
    simpl.
    right.
    exact Hin.
  Qed.

  Lemma event_sender_packet_bound_for_head :
    forall sender C ev tr,
      event_sender_packet_bound_for sender C (ev :: tr) ->
      length
        (List.filter
          (fun p => bool_decide (tp_sender p = sender))
          (event_sent_packets ev)) <= C.
  Proof.
    intros sender C ev tr Hbound.
    apply Hbound.
    simpl.
    left.
    reflexivity.
  Qed.

  Lemma event_sender_packet_bound_for_from_all :
    forall sender C tr,
      event_sender_packet_bound C tr ->
      event_sender_packet_bound_for sender C tr.
  Proof.
    intros sender C tr Hbound.
    apply Hbound.
  Qed.

  Lemma event_packets_from_sender_between_zero :
    forall net net' ev sender lo hi,
      timed_step net net' ev ->
      (te_time ev < lo \/ hi < te_time ev) ->
      length
        (List.filter
          (packet_from_sender_between sender lo hi)
          (event_sent_packets ev)) = 0.
  Proof.
    intros net net' ev sender lo hi Hstep Houtside.
    remember (event_sent_packets ev) as packets eqn:Hpackets.
    assert
      (Hall :
        forall p,
          In p packets ->
          tp_sent_at p = te_time ev).
    {
      intros p Hin.
      subst packets.
      eapply timed_step_event_sent_at; eauto.
    }
    clear Hpackets Hstep.
    induction packets as [| p packets IH].
    {
      reflexivity.
    }
    simpl.
    assert (Hsent_at : tp_sent_at p = te_time ev).
    {
      apply Hall.
      simpl.
      left.
      reflexivity.
    }
    unfold packet_from_sender_between at 1.
    destruct Houtside as [Hlt | Hlt].
    {
      rewrite Hsent_at.
      repeat case_bool_decide; simpl; try lia.
      all: apply IH.
      all: intros q Hin.
      all: apply Hall.
      all: simpl.
      all: right.
      all: exact Hin.
    }
    {
      rewrite Hsent_at.
      repeat case_bool_decide; simpl; try lia.
      all: apply IH.
      all: intros q Hin.
      all: apply Hall.
      all: simpl.
      all: right.
      all: exact Hin.
    }
  Qed.

  Lemma event_packets_from_sender_between_le_sender :
    forall net net' ev sender lo hi,
      timed_step net net' ev ->
      length
        (List.filter
          (packet_from_sender_between sender lo hi)
          (event_sent_packets ev)) <=
      length
        (List.filter
          (fun p => bool_decide (tp_sender p = sender))
          (event_sent_packets ev)).
  Proof.
    intros net net' ev sender lo hi _Hstep.
    apply filter_length_le_by_imp.
    intros p Hbetween.
    unfold packet_from_sender_between in Hbetween.
    repeat rewrite andb_true_iff in Hbetween.
    destruct Hbetween as [[Hsender _Hlo] _Hhi].
    exact Hsender.
  Qed.

  Lemma sent_packets_in_trace_after_time :
    forall net net' tr t p,
      timed_step_star net net' tr ->
      t <= tn_time net ->
      In p (sent_packets_in_trace tr) ->
      t < tp_sent_at p.
  Proof.
    intros net net' tr t p Hstar Ht Hin.
    unfold sent_packets_in_trace in Hin.
    apply in_flat_map in Hin.
    destruct Hin as [ev [Hin_ev Hin_p]].
    pose proof
      (@sent_packet_sent_at_trace_event_time
        net net' tr ev p Hstar Hin_ev Hin_p)
      as Hsent_at.
    pose proof
      (@event_time_in_timed_step_star_bounds
        net net' tr ev Hstar Hin_ev)
      as [Htime _].
    lia.
  Qed.

  Lemma packets_from_sender_between_tail_shift :
    forall net net' tr sender lo hi lo',
      timed_step_star net net' tr ->
      lo <= lo' ->
      lo' = S (tn_time net) ->
      length (packets_from_sender_between sender lo hi tr) <=
      length (packets_from_sender_between sender lo' hi tr).
  Proof.
    intros net net' tr sender lo hi lo' Hstar Hlo Hlo'.
    unfold packets_from_sender_between.
    apply filter_length_le_by_in_imp.
    intros p Hin Hbetween.
    unfold packet_from_sender_between in *.
    repeat rewrite andb_true_iff in Hbetween.
    destruct Hbetween as [[Hsender Hlo_p] Hhi_p].
    apply andb_true_intro.
    split.
    {
      apply andb_true_intro.
      split.
      {
        exact Hsender.
      }
      {
        apply bool_decide_true.
        assert (lo' <= tp_sent_at p).
        {
          pose proof
            (@sent_packets_in_trace_after_time
              net net' tr (tn_time net) p Hstar) as Hafter.
          specialize (Hafter (Nat.le_refl _) Hin).
          subst lo'.
          lia.
        }
        exact H.
      }
    }
    {
      exact Hhi_p.
    }
  Qed.

  Lemma packets_from_sender_between_bound :
    forall net net' tr C sender lo hi,
      timed_step_star net net' tr ->
      event_sender_packet_bound_for sender C tr ->
      length (packets_from_sender_between sender lo hi tr) <=
      C * (S hi - Nat.max lo (S (tn_time net))).
  Proof.
    intros net net' tr C sender lo hi Hstar.
    revert sender lo hi.
    induction Hstar as [net0 | net1 net2 net3 ev tr' Hstep Htail IH];
      intros sender lo hi Hbound.
    {
      simpl.
      exact (Nat.le_0_l _).
    }
    simpl.
    unfold packets_from_sender_between.
    simpl.
    rewrite filter_app.
    rewrite app_length.
    fold (sent_packets_in_trace tr').
    fold (packets_from_sender_between sender lo hi tr').
    destruct (timed_step_time Hstep) as [Hstep_time Hnet2].
    destruct (le_gt_dec (Nat.max lo (S (tn_time net1))) (te_time ev))
      as [Hlower | Hbefore_window].
    {
      destruct (le_gt_dec (te_time ev) hi) as [Hupper | Hafter_window].
      {
        assert
          (Hhead :
            length
              (List.filter
                (packet_from_sender_between sender lo hi)
                (event_sent_packets ev)) <= C).
        {
          eapply Nat.le_trans.
          {
            eapply event_packets_from_sender_between_le_sender.
            exact Hstep.
          }
          {
            eapply event_sender_packet_bound_for_head.
            exact Hbound.
          }
        }
        assert
          (Htail_shift :
            length (packets_from_sender_between sender lo hi tr') <=
            length
              (packets_from_sender_between
                sender (S (te_time ev)) hi tr')).
        {
          eapply packets_from_sender_between_tail_shift.
          {
            exact Htail.
          }
          {
            lia.
          }
          {
            rewrite <- Hnet2.
            reflexivity.
          }
        }
        assert
          (Htail_bound :
            length
              (packets_from_sender_between
                sender (S (te_time ev)) hi tr') <=
            C * (S hi - Nat.max (S (te_time ev)) (S (tn_time net2)))).
        {
          apply IH.
          eapply event_sender_packet_bound_for_cons.
          exact Hbound.
        }
        eapply Nat.le_trans.
        {
          apply Nat.add_le_mono.
          {
            exact Hhead.
          }
          {
            eapply Nat.le_trans.
            {
              exact Htail_shift.
            }
            {
              exact Htail_bound.
            }
          }
        }
        replace (Nat.max (S (te_time ev)) (S (tn_time net2)))
          with (S (te_time ev)) by lia.
        set (window_start := Nat.max lo (S (tn_time net1))) in *.
        replace
          (C + C * (S hi - S (te_time ev)))
          with (C * (1 + (S hi - S (te_time ev)))) by nia.
        apply Nat.mul_le_mono_l.
        replace (S hi - S (te_time ev)) with (hi - te_time ev) by lia.
        destruct window_start; simpl in *; lia.
      }
      {
        assert
          (Hhead_zero :
            length
              (List.filter
                (packet_from_sender_between sender lo hi)
                (event_sent_packets ev)) = 0).
        {
          eapply event_packets_from_sender_between_zero.
          {
            exact Hstep.
          }
          {
            right.
            exact Hafter_window.
          }
        }
        rewrite Hhead_zero.
        simpl.
        assert
          (Htail_zero :
            length (packets_from_sender_between sender lo hi tr') = 0).
        {
          unfold packets_from_sender_between.
          remember (sent_packets_in_trace tr') as packets eqn:Hpackets.
          assert
            (Hall :
              forall p,
                In p packets ->
                hi < tp_sent_at p).
          {
            intros p Hin.
            subst packets.
            unfold sent_packets_in_trace in Hin.
            apply in_flat_map in Hin.
            destruct Hin as [ev' [Hin_ev' Hin_p]].
            pose proof
              (@sent_packet_sent_at_trace_event_time
                net2 net3 tr' ev' p Htail Hin_ev' Hin_p)
              as Hsent_at.
            pose proof
              (@event_time_in_timed_step_star_bounds
                net2 net3 tr' ev' Htail Hin_ev')
              as [Htail_time _].
            rewrite <- Hnet2 in Htail_time.
            lia.
          }
          clear Hpackets Htail.
          induction packets as [| p packets IHpackets].
          {
            reflexivity.
          }
          simpl.
          assert (Hsent_after : hi < tp_sent_at p).
          {
            apply Hall.
            simpl.
            left.
            reflexivity.
          }
          unfold packet_from_sender_between at 1.
          repeat case_bool_decide; simpl; try lia.
          all: apply IHpackets.
          all: intros q Hin.
          all: apply Hall.
          all: simpl.
          all: right.
          all: exact Hin.
        }
        rewrite Htail_zero.
        apply Nat.le_0_l.
      }
    }
    {
      assert
        (Hhead_zero :
          length
            (List.filter
              (packet_from_sender_between sender lo hi)
              (event_sent_packets ev)) = 0).
      {
        eapply event_packets_from_sender_between_zero.
        {
          exact Hstep.
        }
        {
          left.
          lia.
        }
      }
      rewrite Hhead_zero.
      simpl.
      assert
        (Htail_event_bound :
          event_sender_packet_bound_for sender C tr').
      {
        eapply event_sender_packet_bound_for_cons.
        exact Hbound.
      }
      specialize
        (IH sender lo hi Htail_event_bound).
      eapply Nat.le_trans.
      {
        exact IH.
      }
      rewrite <- Hnet2.
      assert (Hlo_future : te_time ev < lo).
      {
        destruct (Nat.max_spec lo (S (tn_time net1)))
          as [[_ Hmax] | [_ Hmax]];
          rewrite Hmax in Hbefore_window;
          lia.
      }
      assert
        (Hmax_ev : Nat.max lo (S (te_time ev)) = lo)
        by (apply Nat.max_l; lia).
      assert
        (Hmax_net1 : Nat.max lo (S (tn_time net1)) = lo)
        by (apply Nat.max_l; lia).
      rewrite Hmax_ev.
      rewrite Hmax_net1.
      reflexivity.
    }
  Qed.

  Lemma packet_retained_by_bounded_queue_from_sender_bound :
    forall net net' tr C Delta K p,
      timed_step_star net net' tr ->
      event_sender_packet_bound_for (tp_sender p) C tr ->
      C * (Delta + 1) < K ->
      packet_retained_by_bounded_queue
        K p (tp_sent_at p + Delta) tr.
  Proof.
    intros net net' tr C Delta K p Hstar Hbound Hcapacity.
    unfold packet_retained_by_bounded_queue.
    eapply Nat.le_lt_trans.
    {
      eapply newer_same_queue_packets_before_sender_window.
    }
    eapply Nat.le_lt_trans.
    {
      eapply packets_from_sender_between_bound.
      {
        exact Hstar.
      }
      {
        exact Hbound.
      }
    }
    assert
      (S (tp_sent_at p + Delta) -
       Nat.max (tp_sent_at p) (S (tn_time net)) <=
       Delta + 1) by lia.
    nia.
  Qed.
End TimedNetwork.

(* begin hide *)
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
(* end hide *)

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
        Htime Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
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
        Htime Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs0 d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs0 d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time h tm outputs0 d sent timer_commands
        new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hpackets
      | net0 event_time Htime ].
    {
      simpl in Hkind.
      destruct timer_commands as [| command rest];
        simpl in Hkind;
        inversion Hkind; subst; clear Hkind;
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
    }
    all:
      simpl in Hkind;
      inversion Hkind; subst; clear Hkind;
      try discriminate.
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
