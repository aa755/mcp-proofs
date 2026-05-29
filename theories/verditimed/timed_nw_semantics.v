From Stdlib Require Import Arith Lia List.
From StructTact Require Import Update.
From Verdi Require Import Net.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Inductive timer_command (timer : Type) : Type :=
| ScheduleTimer : nat -> timer -> timer_command timer
| CancelTimer : timer -> timer_command timer.

Arguments ScheduleTimer {_} _ _.
Arguments CancelTimer {_} _.

(**
  A timing layer for Verdi's asynchronous network semantics.

  Verdi packets do not carry time or identity.  This file leaves Verdi's
  [packet] and [network] definitions unchanged and tracks timing in a wrapper
  around packets.  Application-specific notions such as honest nodes,
  epochs, votes, or quorum are parameters of predicates over timed packets;
  they do not appear in this generic network semantics.
*)

Section TimedNetwork.
  Context {P : BaseParams}.
  Context {params : MultiParams P}.

  Class TimedParams := {
    timer : Type;
    timer_eq_dec : forall x y : timer, {x = y} + {x <> y};
    startup_handler :
      name -> data ->
      list output * data * list (name * msg) * list (timer_command timer);
    handle_timer :
      name -> timer -> data ->
      list output * data * list (name * msg) * list (timer_command timer);
  }.

  Context {timed_params : TimedParams}.

  Record timed_packet : Type := mkTimedPacket {
    tp_id : nat;
    tp_packet : packet;
    tp_sent_at : nat;
  }.

  Record scheduled_timer : Type := mkScheduledTimer {
    st_owner : name;
    st_deadline : nat;
    st_timer : timer;
  }.

  Record timed_network : Type := mkTimedNetwork {
    tn_time : nat;
    tn_net : network;
    tn_packets : list timed_packet;
    tn_timers : list scheduled_timer;
    tn_started : list name;
    tn_next_id : nat;
  }.

  Definition packet_projection (net : timed_network) : Prop :=
    nwPackets (tn_net net) = map tp_packet (tn_packets net).

  Definition timed_init_network : timed_network :=
    {|
      tn_time := 0;
      tn_net := step_async_init;
      tn_packets := [];
      tn_timers := [];
      tn_started := [];
      tn_next_id := 0;
    |}.

  Lemma timed_init_packet_projection :
    packet_projection timed_init_network.
  Proof.
    reflexivity.
  Qed.

  Fixpoint tag_packets_from
      (now next : nat) (ps : list packet)
      : list timed_packet * nat :=
    match ps with
    | [] => ([], next)
    | p :: rest =>
        let tp :=
          {|
            tp_id := next;
            tp_packet := p;
            tp_sent_at := now;
          |} in
        let '(tagged, next') := tag_packets_from now (S next) rest in
        (tp :: tagged, next')
    end.

  Lemma tag_packets_from_packets :
    forall now next ps tagged next',
      tag_packets_from now next ps = (tagged, next') ->
      map tp_packet tagged = ps.
  Proof.
    intros now next ps.
    revert next.
    induction ps as [| p ps IH]; intros next tagged next' Htag; simpl in Htag.
    {
      inversion Htag; reflexivity.
    }
    destruct (tag_packets_from now (S next) ps)
      as [tagged_rest next_rest] eqn:Hrest.
    inversion Htag; subst; simpl.
    f_equal.
    eapply IH; eauto.
  Qed.

  Lemma tag_packets_from_sent_at :
    forall now next ps tagged next' p,
      tag_packets_from now next ps = (tagged, next') ->
      In p tagged ->
      tp_sent_at p = now.
  Proof.
    intros now next ps.
    revert next.
    induction ps as [| q ps IH]; intros next tagged next' p Htag Hin;
      simpl in Htag.
    {
      inversion Htag; subst; simpl in Hin; contradiction.
    }
    destruct (tag_packets_from now (S next) ps)
      as [tagged_rest next_rest] eqn:Hrest.
    inversion Htag; subst; simpl in Hin.
    destruct Hin as [Hin | Hin].
    {
      subst. reflexivity.
    }
    eapply IH; eauto.
  Qed.

  Definition timer_matches
      (h : name) (tm : timer) (scheduled : scheduled_timer) : bool :=
    if name_eq_dec (st_owner scheduled) h then
      if timer_eq_dec (st_timer scheduled) tm then true else false
    else
      false.

  Definition cancel_timer
      (h : name) (tm : timer)
      (timers : list scheduled_timer) : list scheduled_timer :=
    filter
      (fun scheduled => negb (timer_matches h tm scheduled))
      timers.

  Fixpoint apply_timer_commands
      (now : nat) (h : name)
      (commands : list (timer_command timer))
      (timers : list scheduled_timer) : list scheduled_timer :=
    match commands with
    | [] => timers
    | ScheduleTimer delay tm :: rest =>
        apply_timer_commands now h rest
          ({|
             st_owner := h;
             st_deadline := now + delay;
             st_timer := tm;
           |} :: timers)
    | CancelTimer tm :: rest =>
        apply_timer_commands now h rest (cancel_timer h tm timers)
    end.

  Inductive timed_event_kind : Type :=
  | TimedEventDeliver :
      timed_packet -> list output -> list timed_packet -> timed_event_kind
  | TimedEventInput :
      name -> input -> list output -> list timed_packet -> timed_event_kind
  | TimedEventStartup :
      name -> list output -> list timed_packet ->
      list (timer_command timer) -> timed_event_kind
  | TimedEventTimer :
      name -> timer -> list output -> list timed_packet ->
      list (timer_command timer) -> timed_event_kind
  | TimedEventDrop :
      timed_packet -> timed_event_kind
  | TimedEventIdle :
      timed_event_kind.

  Record timed_event : Type := mkTimedEvent {
    te_time : nat;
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
        pDst (tp_packet p) = h /\ In out outputs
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

  Definition event_startup (h : name) (ev : timed_event) : Prop :=
    match te_kind ev with
    | TimedEventStartup h' _ _ _ => h' = h
    | _ => False
    end.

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

  Definition untimed_event_trace
      (ev : timed_event) : list (name * (input + list output)) :=
    match te_kind ev with
    | TimedEventDeliver p outputs _ =>
        [(pDst (tp_packet p), inr outputs)]
    | TimedEventInput h inp outputs _ =>
        [(h, inl inp); (h, inr outputs)]
    | TimedEventStartup h outputs _ _ =>
        [(h, inr outputs)]
    | TimedEventTimer h _ outputs _ _ =>
        [(h, inr outputs)]
    | TimedEventDrop _ => []
    | TimedEventIdle => []
    end.

  Definition untimed_trace (tr : list timed_event)
      : list (name * (input + list output)) :=
    flat_map untimed_event_trace tr.

  Inductive timed_step : timed_network -> timed_network -> timed_event -> Prop :=
  | TimedStepDeliver :
      forall net verdi_net' pre post p outputs d sent
        new_packets next_id',
        packet_projection net ->
        tn_packets net = pre ++ p :: post ->
        net_handlers
          (pDst (tp_packet p)) (pSrc (tp_packet p)) (pBody (tp_packet p))
          (nwState (tn_net net) (pDst (tp_packet p))) =
          (outputs, d, sent) ->
        verdi_net' =
          mkNetwork
            (send_packets (pDst (tp_packet p)) sent ++
             map tp_packet (pre ++ post))
            (update name_eq_dec (nwState (tn_net net))
              (pDst (tp_packet p)) d) ->
        step_drop
          (tn_net net) verdi_net'
          [(pDst (tp_packet p), inr outputs)] ->
        tag_packets_from
          (tn_time net) (tn_next_id net)
          (send_packets (pDst (tp_packet p)) sent) =
          (new_packets, next_id') ->
        timed_step net
          {|
            tn_time := S (tn_time net);
            tn_net := verdi_net';
            tn_packets := new_packets ++ pre ++ post;
            tn_timers := tn_timers net;
            tn_started := tn_started net;
            tn_next_id := next_id';
          |}
          {|
            te_time := tn_time net;
            te_kind := TimedEventDeliver p outputs new_packets;
          |}
  | TimedStepInput :
      forall net verdi_net' h inp outputs d sent new_packets next_id',
        packet_projection net ->
        input_handlers h inp (nwState (tn_net net) h) =
          (outputs, d, sent) ->
        verdi_net' =
          mkNetwork
            (send_packets h sent ++ nwPackets (tn_net net))
            (update name_eq_dec (nwState (tn_net net)) h d) ->
        step_drop
          (tn_net net) verdi_net'
          [(h, inl inp); (h, inr outputs)] ->
        tag_packets_from
          (tn_time net) (tn_next_id net)
          (send_packets h sent) =
          (new_packets, next_id') ->
        timed_step net
          {|
            tn_time := S (tn_time net);
            tn_net := verdi_net';
            tn_packets := new_packets ++ tn_packets net;
            tn_timers := tn_timers net;
            tn_started := tn_started net;
            tn_next_id := next_id';
          |}
          {|
            te_time := tn_time net;
            te_kind := TimedEventInput h inp outputs new_packets;
          |}
  | TimedStepStartup :
      forall net verdi_net' h outputs d sent timer_commands
        new_packets next_id',
        packet_projection net ->
        ~ In h (tn_started net) ->
        startup_handler h (nwState (tn_net net) h) =
          (outputs, d, sent, timer_commands) ->
        verdi_net' =
          mkNetwork
            (send_packets h sent ++ nwPackets (tn_net net))
            (update name_eq_dec (nwState (tn_net net)) h d) ->
        tag_packets_from
          (tn_time net) (tn_next_id net)
          (send_packets h sent) =
          (new_packets, next_id') ->
        timed_step net
          {|
            tn_time := S (tn_time net);
            tn_net := verdi_net';
            tn_packets := new_packets ++ tn_packets net;
            tn_timers :=
              apply_timer_commands
                (tn_time net) h timer_commands (tn_timers net);
            tn_started := h :: tn_started net;
            tn_next_id := next_id';
          |}
          {|
            te_time := tn_time net;
            te_kind :=
              TimedEventStartup h outputs new_packets timer_commands;
          |}
  | TimedStepTimer :
      forall net verdi_net' pre post scheduled outputs d sent timer_commands
        new_packets next_id',
        packet_projection net ->
        tn_timers net = pre ++ scheduled :: post ->
        st_deadline scheduled <= tn_time net ->
        handle_timer
          (st_owner scheduled) (st_timer scheduled)
          (nwState (tn_net net) (st_owner scheduled)) =
          (outputs, d, sent, timer_commands) ->
        verdi_net' =
          mkNetwork
            (send_packets (st_owner scheduled) sent ++
             nwPackets (tn_net net))
            (update name_eq_dec (nwState (tn_net net))
              (st_owner scheduled) d) ->
        tag_packets_from
          (tn_time net) (tn_next_id net)
          (send_packets (st_owner scheduled) sent) =
          (new_packets, next_id') ->
        timed_step net
          {|
            tn_time := S (tn_time net);
            tn_net := verdi_net';
            tn_packets := new_packets ++ tn_packets net;
            tn_timers :=
              apply_timer_commands
                (tn_time net) (st_owner scheduled)
                timer_commands (pre ++ post);
            tn_started := tn_started net;
            tn_next_id := next_id';
          |}
          {|
            te_time := tn_time net;
            te_kind :=
              TimedEventTimer
                (st_owner scheduled) (st_timer scheduled)
                outputs new_packets timer_commands;
          |}
  | TimedStepDrop :
      forall net verdi_net' pre post p,
        packet_projection net ->
        tn_packets net = pre ++ p :: post ->
        step_drop (tn_net net) verdi_net' [] ->
        nwPackets verdi_net' = map tp_packet (pre ++ post) ->
        timed_step net
          {|
            tn_time := S (tn_time net);
            tn_net := verdi_net';
            tn_packets := pre ++ post;
            tn_timers := tn_timers net;
            tn_started := tn_started net;
            tn_next_id := tn_next_id net;
          |}
          {|
            te_time := tn_time net;
            te_kind := TimedEventDrop p;
          |}
  | TimedStepIdle :
      forall net,
        packet_projection net ->
        timed_step net
          {|
            tn_time := S (tn_time net);
            tn_net := tn_net net;
            tn_packets := tn_packets net;
            tn_timers := tn_timers net;
            tn_started := tn_started net;
            tn_next_id := tn_next_id net;
          |}
          {|
            te_time := tn_time net;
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

  Lemma timed_step_preserves_packet_projection :
    forall net net' ev,
      timed_step net net' ev ->
      packet_projection net'.
  Proof.
    intros net net' ev Hstep.
    destruct Hstep as
      [ net verdi_net' pre post p outputs d sent new_packets next_id'
        Hproj Hpackets Hhandler Hnet' Hverdi Htag
      | net verdi_net' h inp outputs d sent new_packets next_id'
        Hproj Hhandler Hnet' Hverdi Htag
      | net verdi_net' h outputs d sent timer_commands
        new_packets next_id'
        Hproj Hnot_started Hhandler Hnet' Htag
      | net verdi_net' pre post scheduled outputs d sent timer_commands
        new_packets next_id'
        Hproj Htimers Hdeadline Hhandler Hnet' Htag
      | net verdi_net' pre post p Hproj Hpackets Hverdi Hnet_packets
      | net Hproj ];
      unfold packet_projection in *; simpl in *.
    {
      subst.
      simpl.
      repeat rewrite map_app.
      rewrite (@tag_packets_from_packets
        (tn_time net) (tn_next_id net)
        (send_packets (pDst (tp_packet p)) sent)
        new_packets next_id' Htag).
      reflexivity.
    }
    {
      subst.
      simpl.
      rewrite Hproj.
      repeat rewrite map_app.
      rewrite (@tag_packets_from_packets
        (tn_time net) (tn_next_id net)
        (send_packets h sent) new_packets next_id' Htag).
      reflexivity.
    }
    {
      subst.
      simpl.
      rewrite Hproj.
      repeat rewrite map_app.
      rewrite (@tag_packets_from_packets
        (tn_time net) (tn_next_id net)
        (send_packets h sent) new_packets next_id' Htag).
      reflexivity.
    }
    {
      subst.
      simpl.
      rewrite Hproj.
      repeat rewrite map_app.
      rewrite (@tag_packets_from_packets
        (tn_time net) (tn_next_id net)
        (send_packets (st_owner scheduled) sent)
        new_packets next_id' Htag).
      reflexivity.
    }
    {
      exact Hnet_packets.
    }
    {
      exact Hproj.
    }
  Qed.

  Lemma timed_step_star_preserves_packet_projection_from :
    forall net net' tr,
      packet_projection net ->
      timed_step_star net net' tr ->
      packet_projection net'.
  Proof.
    intros net net' tr Hproj Hstar.
    induction Hstar.
    {
      exact Hproj.
    }
    apply IHHstar.
    eapply timed_step_preserves_packet_projection; eauto.
  Qed.

  Lemma timed_step_star_preserves_packet_projection :
    forall net tr,
      initialized_timed_execution tr net ->
      packet_projection net.
  Proof.
    intros net tr Hexec.
    eapply timed_step_star_preserves_packet_projection_from.
    {
      apply timed_init_packet_projection.
    }
    exact Hexec.
  Qed.

  Definition sent_in_trace (p : timed_packet) (tr : list timed_event) : Prop :=
    exists ev,
      In ev tr /\
      In p (event_sent_packets ev).

  Definition input_in_trace_by
      (h : name) (inp : input) (deadline : nat)
      (tr : list timed_event) : Prop :=
    exists ev,
      In ev tr /\
      event_input h inp ev /\
      te_time ev <= deadline.

  Definition input_occurs_by
      (h : name) (inp : input) (deadline : nat)
      (tr : list timed_event) : Prop :=
    input_in_trace_by h inp deadline tr.

  Definition timer_in_trace_by
      (h : name) (tm : timer) (deadline : nat)
      (tr : list timed_event) : Prop :=
    exists ev,
      In ev tr /\
      event_timer h tm ev /\
      te_time ev <= deadline.

  Definition startup_in_trace_by
      (h : name) (deadline : nat) (tr : list timed_event) : Prop :=
    exists ev,
      In ev tr /\
      event_startup h ev /\
      te_time ev <= deadline.

  Definition input_schedule_fair
      (scheduled_by : name -> input -> nat -> Prop)
      (tr : list timed_event) : Prop :=
    forall h inp deadline,
      scheduled_by h inp deadline ->
      input_occurs_by h inp deadline tr.

  Definition delivered_in_trace_by
      (p : timed_packet) (deadline : nat)
      (tr : list timed_event) : Prop :=
    exists ev,
      In ev tr /\
      delivered_in_event p ev /\
      te_time ev <= deadline.

  Definition dropped_in_trace_after
      (p : timed_packet) (from_time : nat)
      (tr : list timed_event) : Prop :=
    exists ev,
      In ev tr /\
      dropped_in_event p ev /\
      from_time <= te_time ev.

  Definition no_reliable_drops_after
      (GST : nat) (reliable : timed_packet -> Prop)
      (tr : list timed_event) : Prop :=
    forall p,
      reliable p ->
      ~ dropped_in_trace_after p GST tr.

  (**
    Bounded delivery is a finite-prefix synchrony assumption.  If a reliable
    packet was sent after GST and this execution prefix reaches its delivery
    deadline, then the delivery event for that timed packet must already appear
    in the prefix.
  *)
  Definition bounded_delivery_after
      (GST Delta : nat) (reliable : timed_packet -> Prop)
      (tr : list timed_event) (end_time : nat) : Prop :=
    forall p,
      sent_in_trace p tr ->
      GST <= tp_sent_at p ->
      reliable p ->
      tp_sent_at p + Delta <= end_time ->
      delivered_in_trace_by p (tp_sent_at p + Delta) tr.

  Definition post_gst_synchronous_prefix
      (GST Delta : nat) (reliable : timed_packet -> Prop)
      (tr : list timed_event) (end_time : nat) : Prop :=
    no_reliable_drops_after GST reliable tr /\
    bounded_delivery_after GST Delta reliable tr end_time.

  Record timed_packet_environment
      (GST Delta : nat)
      (reliable : timed_packet -> Prop)
      (tr : list timed_event)
      (end_time : nat) : Prop := {
    env_no_reliable_drops :
      no_reliable_drops_after GST reliable tr;
    env_bounded_reliable_delivery :
      bounded_delivery_after GST Delta reliable tr end_time;
  }.

  Lemma timed_step_time :
    forall net net' ev,
      timed_step net net' ev ->
      te_time ev = tn_time net /\
      tn_time net' = S (tn_time net).
  Proof.
    intros net net' ev Hstep.
    destruct Hstep; simpl; auto.
  Qed.

  Lemma timed_step_event_sent_at :
    forall net net' ev p,
      timed_step net net' ev ->
      In p (event_sent_packets ev) ->
      tp_sent_at p = te_time ev.
  Proof.
    intros net net' ev p Hstep Hin.
    destruct Hstep as
      [ net verdi_net' pre post delivered outputs d sent new_packets next_id'
        Hproj Hpackets Hhandler Hnet' Hverdi Htag
      | net verdi_net' h inp outputs d sent new_packets next_id'
        Hproj Hhandler Hnet' Hverdi Htag
      | net verdi_net' h outputs d sent timer_commands
        new_packets next_id'
        Hproj Hnot_started Hhandler Hnet' Htag
      | net verdi_net' pre post scheduled outputs d sent timer_commands
        new_packets next_id'
        Hproj Htimers Hdeadline Hhandler Hnet' Htag
      | net verdi_net' pre post dropped Hproj Hpackets Hverdi Hnet_packets
      | net Hproj ]; simpl in *.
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

  Lemma timed_step_star_time :
    forall net net' tr,
      timed_step_star net net' tr ->
      tn_time net' = tn_time net + length tr.
  Proof.
    intros net net' tr Hstar.
    induction Hstar as [net | net1 net2 net3 ev tr Hstep _ IH].
    {
      simpl. lia.
    }
    destruct (timed_step_time Hstep) as [_ Htime].
    simpl.
    rewrite IH.
    lia.
  Qed.

  Lemma event_time_in_timed_step_star_bounds :
    forall net net' tr ev,
      timed_step_star net net' tr ->
      In ev tr ->
      tn_time net <= te_time ev < tn_time net'.
  Proof.
    intros net net' tr ev Hstar.
    induction Hstar as [net | net1 net2 net3 ev' tr Hstep Hstar IH];
      intros Hin.
    {
      simpl in Hin. contradiction.
    }
    simpl in Hin.
    destruct (timed_step_time Hstep) as [Hev_time Hnet_time].
    destruct Hin as [Hin | Hin].
    {
      subst ev'.
      rewrite Hev_time.
      pose proof (timed_step_star_time Hstar) as Hstar_time.
      rewrite Hstar_time, Hnet_time.
      lia.
    }
    specialize (IH Hin).
    lia.
  Qed.

  Lemma event_time_in_initialized_execution_lt :
    forall tr net ev,
      initialized_timed_execution tr net ->
      In ev tr ->
      te_time ev < tn_time net.
  Proof.
    intros tr net ev Hexec Hin.
    pose proof
      (event_time_in_timed_step_star_bounds
        (net:=timed_init_network) (net':=net) (tr:=tr)
        ev Hexec Hin)
      as [_ Hlt].
    exact Hlt.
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
