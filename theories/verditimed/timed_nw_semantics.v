From Stdlib Require Import Arith List.
From StructTact Require Import Update.
From Verdi Require Import Net.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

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

  Record timed_packet : Type := mkTimedPacket {
    tp_id : nat;
    tp_packet : packet;
    tp_sent_at : nat;
  }.

  Record timed_network : Type := mkTimedNetwork {
    tn_time : nat;
    tn_net : network;
    tn_packets : list timed_packet;
    tn_next_id : nat;
  }.

  Definition packet_projection (net : timed_network) : Prop :=
    nwPackets (tn_net net) = map tp_packet (tn_packets net).

  Definition timed_init_network : timed_network :=
    {|
      tn_time := 0;
      tn_net := step_async_init;
      tn_packets := [];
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

  Definition tag_verdi_prefix
      (now next : nat) (suffix : list timed_packet)
      (verdi_packets : list packet)
      (new_packets : list timed_packet) (next' : nat) : Prop :=
    exists sent_packets,
      verdi_packets = sent_packets ++ map tp_packet suffix /\
      tag_packets_from now next sent_packets = (new_packets, next').

  Lemma tag_verdi_prefix_projection :
    forall now next suffix verdi_packets new_packets next',
      tag_verdi_prefix now next suffix verdi_packets new_packets next' ->
      verdi_packets = map tp_packet (new_packets ++ suffix).
  Proof.
    intros now next suffix verdi_packets new_packets next' Hprefix.
    destruct Hprefix as [sent_packets [Hpackets Htag]].
    rewrite Hpackets.
    rewrite map_app.
    rewrite (@tag_packets_from_packets
      now next sent_packets new_packets next' Htag).
    reflexivity.
  Qed.

  Inductive timed_event_kind : Type :=
  | TimedEventDeliver :
      timed_packet -> list output -> list timed_packet -> timed_event_kind
  | TimedEventInput :
      name -> input -> list output -> list timed_packet -> timed_event_kind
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
    | TimedEventDrop _ => False
    | TimedEventIdle => False
    end.

  Definition event_input
      (h : name) (inp : input) (ev : timed_event) : Prop :=
    match te_kind ev with
    | TimedEventInput h' inp' _ _ => h' = h /\ inp' = inp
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
    | TimedEventDrop _ => []
    | TimedEventIdle => []
    end.

  Definition untimed_trace (tr : list timed_event)
      : list (name * (input + list output)) :=
    flat_map untimed_event_trace tr.

  Inductive timed_step : timed_network -> timed_network -> timed_event -> Prop :=
  | TimedStepDeliver :
      forall net verdi_net' pre post p outputs new_packets next_id',
        packet_projection net ->
        tn_packets net = pre ++ p :: post ->
        step_drop
          (tn_net net) verdi_net'
          [(pDst (tp_packet p), inr outputs)] ->
        tag_verdi_prefix
          (tn_time net) (tn_next_id net) (pre ++ post)
          (nwPackets verdi_net') new_packets next_id' ->
        timed_step net
          {|
            tn_time := S (tn_time net);
            tn_net := verdi_net';
            tn_packets := new_packets ++ pre ++ post;
            tn_next_id := next_id';
          |}
          {|
            te_time := tn_time net;
            te_kind := TimedEventDeliver p outputs new_packets;
          |}
  | TimedStepInput :
      forall net verdi_net' h inp outputs new_packets next_id',
        packet_projection net ->
        step_drop
          (tn_net net) verdi_net'
          [(h, inl inp); (h, inr outputs)] ->
        tag_verdi_prefix
          (tn_time net) (tn_next_id net) (tn_packets net)
          (nwPackets verdi_net') new_packets next_id' ->
        timed_step net
          {|
            tn_time := S (tn_time net);
            tn_net := verdi_net';
            tn_packets := new_packets ++ tn_packets net;
            tn_next_id := next_id';
          |}
          {|
            te_time := tn_time net;
            te_kind := TimedEventInput h inp outputs new_packets;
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
    destruct Hstep; unfold packet_projection; simpl; auto.
    {
      eapply tag_verdi_prefix_projection; eauto.
    }
    {
      eapply tag_verdi_prefix_projection; eauto.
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

  Lemma timed_step_projects_to_verdi :
    forall net net' ev,
      timed_step net net' ev ->
      (tn_net net' = tn_net net /\ untimed_event_trace ev = []) \/
      step_drop (tn_net net) (tn_net net') (untimed_event_trace ev).
  Proof.
    intros net net' ev Hstep.
    destruct Hstep as
      [ net verdi_net' pre post p outputs new_packets next_id'
        Hproj Hpackets Hverdi Htag
      | net verdi_net' h inp outputs new_packets next_id'
        Hproj Hverdi Htag
      | net verdi_net' pre post p Hproj Hpackets Hverdi Hnet_packets
      | net Hproj ]; simpl.
    {
      right.
      exact Hverdi.
    }
    {
      right.
      exact Hverdi.
    }
    {
      right.
      exact Hverdi.
    }
    {
      left.
      split; reflexivity.
    }
  Qed.

  Lemma timed_step_star_projects_to_verdi :
    forall net net' tr,
      timed_step_star net net' tr ->
      refl_trans_1n_trace
        step_drop (tn_net net) (tn_net net') (untimed_trace tr).
  Proof.
    intros net net' tr Hstar.
    induction Hstar as [net | net1 net2 net3 ev tr Hstep _ IH].
    {
      constructor.
    }
    simpl.
    destruct (timed_step_projects_to_verdi Hstep)
      as [[Hnet Htrace] | Hdrop].
    {
      rewrite Htrace.
      simpl.
      rewrite Hnet in IH.
      exact IH.
    }
    econstructor; eauto.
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
End TimedNetwork.
