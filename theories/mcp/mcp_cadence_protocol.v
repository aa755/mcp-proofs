(**
  Executable Cadence composition layer.

  This file starts replacing the old "Conductor replay" boundary with one
  executable timed node.  A Cadence honest node contains:

  - the existing Chorus/MCP slot-protocol state;
  - the active ACS/median Conductor state; and
  - a small executable ACS component used by Conductor window selection.

  The important definitions are [CadenceLocalState], [CadenceMessage],
  [CadenceInput], [CadenceTimer], [cadence_net_handler],
  [cadence_input_handler], [cadence_startup_handler], and
  [cadence_timer_handler].  These handlers route internal callbacks directly:
  Chorus [MOutputCompleted] outputs feed Conductor completion inputs,
  Conductor [AcsCOutputAcsPropose] outputs feed ACS proposals, ACS decisions
  feed Conductor decision inputs, and Conductor [AcsCOutputScheduleOpen]
  outputs schedule local timers that open Chorus slots.

  The ACS component here is executable rather than an abstract decision
  callback.  It uses a Bracha-style init/echo/ready exchange per validator
  estimate, then a local decision timer emits the subset delivered by that
  exchange.  Later proof files should prove the required ACS
  agreement/range/liveness properties for this component and use them to
  discharge the Conductor obligations consumed by the existing Chorus proofs.
*)

From Stdlib Require Import Arith Bool List Lia.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpCadenceProtocol.
  Context {Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert CadenceByzantineData : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Chunk}.
  Context `{!EqDecision MerkleProof}.
  Context `{!EqDecision Share}.
  Context `{!EqDecision Sig}.
  Context `{!EqDecision FastCommitCert}.
  Context `{!EqDecision MvbaCert}.
  Context `{!EqDecision CadenceByzantineData}.

  Let SlotT : Type := Slot Validator.
  Let ProposalT : Type := Proposal Validator Payload.
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let McpLogT : Type := McpLog Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let CommitVoteRecordT : Type := @CommitVoteRecord Validator Root Share Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let McpInputT : Type := @McpInput Validator Payload Root Sig MvbaCert.
  Let McpTimerT : Type := @McpTimer Validator.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.
  Let AcsConductorConfigT : Type := @AcsConductorConfig Validator.
  Let AcsConductorStateT : Type := @AcsConductorState Validator.
  Let AcsConductorInputT : Type := @AcsConductorInput Validator.
  Let AcsConductorOutputT : Type := @AcsConductorOutput Validator.

  Ltac cadence_decide_equality :=
    intros x y;
    unfold Decision;
    decide equality;
    try apply list_eq_dec_of_decision;
    try apply eq_dec_of_decision.

  Variable validators : list Validator.
  Hypothesis validators_all : forall v : Validator, In v validators.
  Hypothesis validators_nodup : List.NoDup validators.

  Variable node_is_honest : Validator -> bool.

  Variable network_delta phase_gap clock_epsilon : nat.

  Variable proposal_root : ProposalT -> Root.
  Variable proposal_chunk : ProposalT -> Validator -> Chunk.
  Variable proposal_merkle_proof : ProposalT -> Validator -> MerkleProof.
  Variable fallback_reencoded_chunk :
    SlotT -> Validator -> Root -> Validator -> Chunk.
  Variable fallback_reencoded_merkle_proof :
    SlotT -> Validator -> Root -> Validator -> MerkleProof.
  Variable decrypt_share : Validator -> SlotT -> Share.
  Variable recover_proposals :
    SlotT -> list EntryT -> ProposalVectorT.
  Variable fallback_decoded_root :
    Validator -> SlotT -> Validator ->
    list VoteMessageT -> list ChunkMessageT -> option (Root * Sig).

  Variable sign_proposal_root : Validator -> SlotT -> Root -> Sig.
  Variable sign_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_slot : Validator -> SlotT -> Sig.
  Variable sign_commit_entries : Validator -> SlotT -> list EntryT -> Sig.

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

  Variable conductor_config : AcsConductorConfigT.
  (**
    Local delay between proposing to ACS and reading out the locally delivered
    ACS values.  The proof layer should relate this to the post-GST network
    bound for the ACS init/echo/ready exchange.
  *)
  Variable acs_decision_delay : LocalTime.

  Definition cadence_quorum_size : nat :=
    (2 * length validators) / 3 + 1.

  Definition cadence_f_plus_one : nat :=
    length validators / 3 + 1.

  Definition cadence_broadcast {Message : Type}
      (msg : Message) : list (Validator * Message) :=
    List.map (fun dst => (dst, msg)) validators.

  (**
    Messages for the executable ACS component.

    The component follows the shape of Bracha reliable broadcast for each
    validator's Conductor-window estimate: the estimate owner sends [Init],
    receivers echo one value for that owner, and ready messages amplify an
    echo quorum.  A local timer later decides from the values that have been
    delivered by this per-sender broadcast layer.
  *)
  Inductive CadenceAcsMessage : Type :=
  | CAcsMsgInit
      (acs_msg_window : nat)
      (acs_msg_sender : Validator)
      (acs_msg_first_slot : nat)
  | CAcsMsgEcho
      (acs_msg_window : nat)
      (acs_msg_origin : Validator)
      (acs_msg_first_slot : nat)
      (acs_msg_echo_sender : Validator)
  | CAcsMsgReady
      (acs_msg_window : nat)
      (acs_msg_origin : Validator)
      (acs_msg_first_slot : nat)
      (acs_msg_ready_sender : Validator).

  #[global] Instance cadence_acs_message_eq_decision :
      EqDecision CadenceAcsMessage.
  Proof. cadence_decide_equality. Defined.

  Inductive CadenceAcsInput : Type :=
  | CAcsInputPropose
      (acs_input_window : nat)
      (acs_input_first_slot : nat).

  #[global] Instance cadence_acs_input_eq_decision :
      EqDecision CadenceAcsInput.
  Proof. cadence_decide_equality. Defined.

  Inductive CadenceAcsOutput : Type :=
  | CAcsOutputDecided
      (acs_output_window : nat)
      (acs_output_pairs : list (Validator * nat)).

  #[global] Instance cadence_acs_output_eq_decision :
      EqDecision CadenceAcsOutput.
  Proof. cadence_decide_equality. Defined.

  Record CadenceAcsObservation : Type := mkCadenceAcsObservation {
    (* Validator whose estimate is being broadcast. *)
    cao_origin : Validator;
    (* Slot estimate carried by this broadcast instance. *)
    cao_first_slot : nat;
    (* Validator that sent the echo/ready observation. *)
    cao_sender : Validator;
  }.

  Record CadenceAcsInstanceState : Type := mkCadenceAcsInstanceState {
    (* Estimate this validator has broadcast for the window, if any. *)
    cais_own_estimate : option nat;
    (* Origins for which this node has already echoed one estimate. *)
    cais_sent_echoes : list Validator;
    (* Origins for which this node has already sent ready. *)
    cais_sent_readies : list Validator;
    (* Echo observations accepted locally. *)
    cais_echoes : list CadenceAcsObservation;
    (* Ready observations accepted locally. *)
    cais_readies : list CadenceAcsObservation;
    (* Per-origin values delivered by the reliable-broadcast layer. *)
    cais_delivered : list (Validator * nat);
    (* Whether this local ACS instance has already emitted its subset. *)
    cais_decided : bool;
  }.

  Record CadenceAcsState : Type := mkCadenceAcsState {
    (* Per-window ACS instance states. *)
    cas_instances : list (nat * CadenceAcsInstanceState);
  }.

  Definition cadence_acs_empty_instance : CadenceAcsInstanceState :=
    {|
      cais_own_estimate := None;
      cais_sent_echoes := [];
      cais_sent_readies := [];
      cais_echoes := [];
      cais_readies := [];
      cais_delivered := [];
      cais_decided := false;
    |}.

  Definition cadence_acs_init : CadenceAcsState :=
    {| cas_instances := [] |}.

  Fixpoint cadence_acs_lookup_instance
      (window : nat) (instances : list (nat * CadenceAcsInstanceState))
      : CadenceAcsInstanceState :=
    match instances with
    | [] => cadence_acs_empty_instance
    | (window', st) :: rest =>
        if bool_decide (window = window')
        then st
        else cadence_acs_lookup_instance window rest
    end.

  Definition cadence_acs_put_instance
      (window : nat) (instance : CadenceAcsInstanceState)
      (st : CadenceAcsState) : CadenceAcsState :=
    {| cas_instances := (window, instance) :: cas_instances st |}.

  Fixpoint cadence_acs_member_validator
      (v : Validator) (validators0 : list Validator) : bool :=
    match validators0 with
    | [] => false
    | v' :: rest =>
        bool_decide (v = v') || cadence_acs_member_validator v rest
    end.

  Fixpoint cadence_acs_observation_seen
      (origin : Validator) (first_slot : nat) (sender : Validator)
      (observations : list CadenceAcsObservation) : bool :=
    match observations with
    | [] => false
    | obs :: rest =>
        bool_decide
          (cao_origin obs = origin /\
           cao_first_slot obs = first_slot /\
           cao_sender obs = sender) ||
        cadence_acs_observation_seen
          origin first_slot sender rest
    end.

  Definition cadence_acs_record_observation
      (origin : Validator) (first_slot : nat) (sender : Validator)
      (observations : list CadenceAcsObservation)
      : list CadenceAcsObservation :=
    if cadence_acs_observation_seen origin first_slot sender observations
    then observations
    else
      mkCadenceAcsObservation origin first_slot sender :: observations.

  Fixpoint cadence_acs_observation_count
      (origin : Validator) (first_slot : nat)
      (observations : list CadenceAcsObservation) : nat :=
    match observations with
    | [] => 0
    | obs :: rest =>
        let count_rest :=
          cadence_acs_observation_count origin first_slot rest in
        if bool_decide
             (cao_origin obs = origin /\
              cao_first_slot obs = first_slot)
        then S count_rest
        else count_rest
    end.

  Fixpoint cadence_acs_delivered_origin
      (origin : Validator) (delivered : list (Validator * nat)) : bool :=
    match delivered with
    | [] => false
    | (origin', _) :: rest =>
        bool_decide (origin = origin') ||
        cadence_acs_delivered_origin origin rest
    end.

  Definition cadence_acs_valid_first_slot (first_slot : nat) : bool :=
    bool_decide (0 < first_slot).

  Definition cadence_acs_mark_proposed
      (first_slot : nat) (instance : CadenceAcsInstanceState)
      : CadenceAcsInstanceState :=
    {|
      cais_own_estimate := Some first_slot;
      cais_sent_echoes := cais_sent_echoes instance;
      cais_sent_readies := cais_sent_readies instance;
      cais_echoes := cais_echoes instance;
      cais_readies := cais_readies instance;
      cais_delivered := cais_delivered instance;
      cais_decided := cais_decided instance;
    |}.

  Definition cadence_acs_mark_echo_sent
      (origin : Validator) (instance : CadenceAcsInstanceState)
      : CadenceAcsInstanceState :=
    if cadence_acs_member_validator origin (cais_sent_echoes instance)
    then instance
    else
      {|
        cais_own_estimate := cais_own_estimate instance;
        cais_sent_echoes := origin :: cais_sent_echoes instance;
        cais_sent_readies := cais_sent_readies instance;
        cais_echoes := cais_echoes instance;
        cais_readies := cais_readies instance;
        cais_delivered := cais_delivered instance;
        cais_decided := cais_decided instance;
      |}.

  Definition cadence_acs_record_echo
      (origin : Validator) (first_slot : nat) (sender : Validator)
      (instance : CadenceAcsInstanceState)
      : CadenceAcsInstanceState :=
    {|
      cais_own_estimate := cais_own_estimate instance;
      cais_sent_echoes := cais_sent_echoes instance;
      cais_sent_readies := cais_sent_readies instance;
      cais_echoes :=
        cadence_acs_record_observation
          origin first_slot sender (cais_echoes instance);
      cais_readies := cais_readies instance;
      cais_delivered := cais_delivered instance;
      cais_decided := cais_decided instance;
    |}.

  Definition cadence_acs_mark_ready_sent
      (origin : Validator)
      (instance : CadenceAcsInstanceState)
      : CadenceAcsInstanceState :=
    {|
      cais_own_estimate := cais_own_estimate instance;
      cais_sent_echoes := cais_sent_echoes instance;
      cais_sent_readies := origin :: cais_sent_readies instance;
      cais_echoes := cais_echoes instance;
      cais_readies := cais_readies instance;
      cais_delivered := cais_delivered instance;
      cais_decided := cais_decided instance;
    |}.

  Definition cadence_acs_record_ready
      (origin : Validator) (first_slot : nat) (sender : Validator)
      (instance : CadenceAcsInstanceState)
      : CadenceAcsInstanceState :=
    {|
      cais_own_estimate := cais_own_estimate instance;
      cais_sent_echoes := cais_sent_echoes instance;
      cais_sent_readies := cais_sent_readies instance;
      cais_echoes := cais_echoes instance;
      cais_readies :=
        cadence_acs_record_observation
          origin first_slot sender (cais_readies instance);
      cais_delivered := cais_delivered instance;
      cais_decided := cais_decided instance;
    |}.

  Definition cadence_acs_mark_delivered
      (origin : Validator) (first_slot : nat)
      (instance : CadenceAcsInstanceState)
      : CadenceAcsInstanceState :=
    if cadence_acs_delivered_origin origin (cais_delivered instance)
    then instance
    else
      {|
        cais_own_estimate := cais_own_estimate instance;
        cais_sent_echoes := cais_sent_echoes instance;
        cais_sent_readies := cais_sent_readies instance;
        cais_echoes := cais_echoes instance;
        cais_readies := cais_readies instance;
        cais_delivered :=
          (origin, first_slot) :: cais_delivered instance;
        cais_decided := cais_decided instance;
      |}.

  Definition cadence_acs_mark_decided
      (instance : CadenceAcsInstanceState)
      : CadenceAcsInstanceState :=
    {|
      cais_own_estimate := cais_own_estimate instance;
      cais_sent_echoes := cais_sent_echoes instance;
      cais_sent_readies := cais_sent_readies instance;
      cais_echoes := cais_echoes instance;
      cais_readies := cais_readies instance;
      cais_delivered := cais_delivered instance;
      cais_decided := true;
    |}.

  Definition cadence_acs_send_ready
      (me : Validator) (window : nat) (origin : Validator)
      (first_slot : nat) (instance : CadenceAcsInstanceState)
      : CadenceAcsInstanceState * list (Validator * CadenceAcsMessage) :=
    if cadence_acs_member_validator origin (cais_sent_readies instance)
    then (instance, [])
    else
      let instance :=
        cadence_acs_mark_ready_sent origin instance in
      let instance :=
        cadence_acs_record_ready origin first_slot me instance in
      (instance,
       cadence_broadcast (CAcsMsgReady window origin first_slot me)).

  Definition cadence_acs_apply_thresholds
      (me : Validator) (window : nat) (origin : Validator)
      (first_slot : nat) (instance : CadenceAcsInstanceState)
      : CadenceAcsInstanceState * list (Validator * CadenceAcsMessage) :=
    let '(instance, sent_from_echo) :=
      if bool_decide
           (cadence_quorum_size <=
            cadence_acs_observation_count
              origin first_slot (cais_echoes instance))
      then cadence_acs_send_ready me window origin first_slot instance
      else (instance, []) in
    let '(instance, sent_from_ready) :=
      if bool_decide
           (cadence_f_plus_one <=
            cadence_acs_observation_count
              origin first_slot (cais_readies instance))
      then cadence_acs_send_ready me window origin first_slot instance
      else (instance, []) in
    let instance :=
      if bool_decide
           (cadence_quorum_size <=
            cadence_acs_observation_count
              origin first_slot (cais_readies instance))
      then cadence_acs_mark_delivered origin first_slot instance
      else instance in
    (instance, sent_from_echo ++ sent_from_ready).

  Definition cadence_acs_maybe_decide
      (window : nat) (instance : CadenceAcsInstanceState)
      : list CadenceAcsOutput * CadenceAcsInstanceState :=
    if bool_decide
         (cais_decided instance = false /\
          cadence_quorum_size <= length (cais_delivered instance))
    then
      ([CAcsOutputDecided window (cais_delivered instance)],
       cadence_acs_mark_decided instance)
    else ([], instance).

  Definition cadence_acs_handle_input
      (me : Validator) (inp : CadenceAcsInput) (st : CadenceAcsState)
      : list CadenceAcsOutput * CadenceAcsState *
        list (Validator * CadenceAcsMessage) :=
    match inp with
    | CAcsInputPropose window first_slot =>
        if cadence_acs_valid_first_slot first_slot
        then
          let instance :=
            cadence_acs_lookup_instance window (cas_instances st) in
          let already_proposed :=
            match cais_own_estimate instance with
            | Some _ => true
            | None => false
            end in
          if already_proposed
          then ([], st, [])
          else
            let instance := cadence_acs_mark_proposed first_slot instance in
            let instance := cadence_acs_mark_echo_sent me instance in
            let instance :=
              cadence_acs_record_echo me first_slot me instance in
            let '(instance, threshold_sent) :=
              cadence_acs_apply_thresholds me window me first_slot instance in
          ([],
           cadence_acs_put_instance window instance st,
             cadence_broadcast (CAcsMsgInit window me first_slot) ++
             cadence_broadcast (CAcsMsgEcho window me first_slot me) ++
             threshold_sent)
        else
          ([], st, [])
    end.

  Definition cadence_acs_handle_message
      (me src : Validator)
      (msg : CadenceAcsMessage)
      (st : CadenceAcsState)
      : list CadenceAcsOutput * CadenceAcsState *
        list (Validator * CadenceAcsMessage) :=
    match msg with
    | CAcsMsgInit window sender first_slot =>
        if cadence_acs_valid_first_slot first_slot &&
           bool_decide (src = sender)
        then
          let instance :=
            cadence_acs_lookup_instance window (cas_instances st) in
          if cadence_acs_member_validator
               sender (cais_sent_echoes instance)
          then ([], st, [])
          else
            let instance := cadence_acs_mark_echo_sent sender instance in
            let instance :=
              cadence_acs_record_echo sender first_slot me instance in
            let '(instance, threshold_sent) :=
              cadence_acs_apply_thresholds
                me window sender first_slot instance in
            ([],
             cadence_acs_put_instance window instance st,
             cadence_broadcast
               (CAcsMsgEcho window sender first_slot me) ++
             threshold_sent)
        else ([], st, [])
    | CAcsMsgEcho window origin first_slot echo_sender =>
        if cadence_acs_valid_first_slot first_slot &&
           bool_decide (src = echo_sender)
        then
          let instance :=
            cadence_acs_lookup_instance window (cas_instances st) in
          let instance :=
            cadence_acs_record_echo
              origin first_slot echo_sender instance in
          let '(instance, threshold_sent) :=
            cadence_acs_apply_thresholds
              me window origin first_slot instance in
          ([], cadence_acs_put_instance window instance st, threshold_sent)
        else ([], st, [])
    | CAcsMsgReady window origin first_slot ready_sender =>
        if cadence_acs_valid_first_slot first_slot &&
           bool_decide (src = ready_sender)
        then
          let instance :=
            cadence_acs_lookup_instance window (cas_instances st) in
          let instance :=
            cadence_acs_record_ready
              origin first_slot ready_sender instance in
          let '(instance, threshold_sent) :=
            cadence_acs_apply_thresholds
              me window origin first_slot instance in
          ([], cadence_acs_put_instance window instance st, threshold_sent)
        else ([], st, [])
    end.

  Definition cadence_acs_handle_decide_timer
      (window : nat) (st : CadenceAcsState)
      : list CadenceAcsOutput * CadenceAcsState :=
    let instance := cadence_acs_lookup_instance window (cas_instances st) in
    let '(outputs, instance) :=
      cadence_acs_maybe_decide window instance in
    (outputs, cadence_acs_put_instance window instance st).

  Inductive CadenceMessage : Type :=
  | CMsgChorus
      (cadence_chorus_msg : McpMessageT)
  | CMsgAcs
      (cadence_acs_msg : CadenceAcsMessage).

  #[global] Instance cadence_message_eq_decision :
      EqDecision CadenceMessage.
  Proof. cadence_decide_equality. Defined.

  (**
    External inputs to the composed node.  Slot opening is intentionally absent:
    opens are Conductor outputs routed to [CTimerOpenSlot].  The MVBA callback
    still carries a local timestamp because the generic timed input handler does
    not receive one; removing that timestamp is a small future improvement to
    the timed-network interface.
  *)
  Inductive CadenceInput : Type :=
  | CInputProposal
      (cadence_input_proposal : ProposalT)
  | CInputMvbaDecision
      (cadence_input_now : LocalTime)
      (cadence_input_slot : SlotT)
      (cadence_input_block : MetaBlockT)
      (cadence_input_certificate : MvbaCert).

  #[global] Instance cadence_input_eq_decision :
      EqDecision CadenceInput.
  Proof. cadence_decide_equality. Defined.

  Inductive CadenceTimer : Type :=
  | CTimerChorus
      (cadence_chorus_timer : McpTimerT)
  | CTimerOpenSlot
      (cadence_open_slot : SlotT)
  | CTimerAcsDecide
      (cadence_acs_decision_window : nat).

  #[global] Instance cadence_timer_eq_decision :
      EqDecision CadenceTimer.
  Proof. cadence_decide_equality. Defined.

  Inductive CadenceOutput : Type :=
  | COutputChorus
      (cadence_chorus_output : McpOutputT)
  | COutputConductor
      (cadence_conductor_output : AcsConductorOutputT)
  | COutputAcs
      (cadence_acs_output : CadenceAcsOutput).

  #[global] Instance cadence_output_eq_decision :
      EqDecision CadenceOutput.
  Proof.
    intros x y.
    unfold Decision.
    destruct x as [chorus_out | conductor_out | acs_out];
      destruct y as [chorus_out' | conductor_out' | acs_out'];
      try (right; congruence).
    {
      destruct (decide (chorus_out = chorus_out')) as [Heq | Hneq].
      {
        left.
        subst.
        reflexivity.
      }
      {
        right.
        intros Hcontra.
        inversion Hcontra.
        contradiction.
      }
    }
    {
      destruct conductor_out as [slot not_before | window first_slot];
        destruct conductor_out' as [slot' not_before' | window' first_slot'];
        try (right; congruence).
      {
        destruct (decide (slot = slot')) as [Hslot | Hslot];
          destruct (decide (not_before = not_before')) as [Hnot_before | Hnot_before].
        {
          left.
          subst.
          reflexivity.
        }
        {
          right.
          intros Hcontra.
          inversion Hcontra.
          contradiction.
        }
        {
          right.
          intros Hcontra.
          inversion Hcontra.
          contradiction.
        }
        {
          right.
          intros Hcontra.
          inversion Hcontra.
          contradiction.
        }
      }
      {
        destruct (decide (window = window')) as [Hwindow | Hwindow];
          destruct (decide (first_slot = first_slot')) as [Hfirst_slot | Hfirst_slot].
        {
          left.
          subst.
          reflexivity.
        }
        {
          right.
          intros Hcontra.
          inversion Hcontra.
          contradiction.
        }
        {
          right.
          intros Hcontra.
          inversion Hcontra.
          contradiction.
        }
        {
          right.
          intros Hcontra.
          inversion Hcontra.
          contradiction.
        }
      }
    }
    {
      destruct (decide (acs_out = acs_out')) as [Heq | Hneq].
      {
        left.
        subst.
        reflexivity.
      }
      {
        right.
        intros Hcontra.
        inversion Hcontra.
        contradiction.
      }
    }
  Defined.

  Record CadenceLocalState : Type := mkCadenceLocalState {
    (* Executable Chorus/MCP local state. *)
    cls_chorus : McpLocalStateT;
    (* Active ACS/median Conductor local state. *)
    cls_conductor : AcsConductorStateT;
    (* Executable ACS state used by the Conductor. *)
    cls_acs : CadenceAcsState;
  }.

  Inductive CadenceNodeState : Type :=
  | CadenceHonestNodeState
      (cadence_honest_state : CadenceLocalState)
  | CadenceByzantineNodeState
      (cadence_byzantine_state : CadenceByzantineData).

  Definition wrap_mcp_sent
      (sent : list (Validator * McpMessageT))
      : list (Validator * CadenceMessage) :=
    List.map
      (fun item => (fst item, CMsgChorus (snd item)))
      sent.

  Definition wrap_acs_sent
      (sent : list (Validator * CadenceAcsMessage))
      : list (Validator * CadenceMessage) :=
    List.map
      (fun item => (fst item, CMsgAcs (snd item)))
      sent.

  Definition wrap_mcp_timer_command
      (command : timer_command McpTimerT)
      : timer_command CadenceTimer :=
    match command with
    | ScheduleTimerAt deadline payload =>
        ScheduleTimerAt deadline (CTimerChorus payload)
    end.

  Definition wrap_mcp_timer_commands
      (commands : list (timer_command McpTimerT))
      : list (timer_command CadenceTimer) :=
    List.map wrap_mcp_timer_command commands.

  Record CadenceRoutingState : Type := mkCadenceRoutingState {
    (* Outputs exposed by the composed Cadence handler. *)
    cr_outputs : list CadenceOutput;
    (* Updated Conductor state after internal callbacks. *)
    cr_conductor : AcsConductorStateT;
    (* Updated ACS state after internal callbacks. *)
    cr_acs : CadenceAcsState;
    (* Messages emitted by routed ACS activity. *)
    cr_sent : list (Validator * CadenceMessage);
    (* Timers scheduled by routed Conductor open requests. *)
    cr_timer_commands : list (timer_command CadenceTimer);
  }.

  Definition cadence_route_schedule_open
      (out : AcsConductorOutputT)
      : list CadenceOutput * list (timer_command CadenceTimer) :=
    match out with
    | AcsCOutputScheduleOpen s not_before =>
        ([COutputConductor out],
         [ScheduleTimerAt not_before (CTimerOpenSlot s)])
    | AcsCOutputAcsPropose _ _ =>
        ([COutputConductor out], [])
    end.

  Fixpoint cadence_route_conductor_schedule_outputs
      (outputs : list AcsConductorOutputT)
      : list CadenceOutput * list (timer_command CadenceTimer) :=
    match outputs with
    | [] => ([], [])
    | out :: rest =>
        let '(outs1, timers1) := cadence_route_schedule_open out in
        let '(outs2, timers2) :=
          cadence_route_conductor_schedule_outputs rest in
        (outs1 ++ outs2, timers1 ++ timers2)
    end.

  Fixpoint cadence_feed_acs_decisions
      (now : LocalTime)
      (outputs : list CadenceAcsOutput)
      (conductor : AcsConductorStateT)
      : list CadenceOutput * AcsConductorStateT *
        list (timer_command CadenceTimer) :=
    match outputs with
    | [] => ([], conductor, [])
    | CAcsOutputDecided window pairs :: rest =>
        let '(conductor_outputs, conductor') :=
          acs_conductor_handle_input
            conductor_config
            (AcsCInputAcsDecided window pairs now)
            conductor in
        let '(scheduled_outputs, timer_commands) :=
          cadence_route_conductor_schedule_outputs conductor_outputs in
        let '(rest_outputs, conductor'', rest_timer_commands) :=
          cadence_feed_acs_decisions now rest conductor' in
        (COutputAcs (CAcsOutputDecided window pairs) ::
         scheduled_outputs ++ rest_outputs,
         conductor'',
         timer_commands ++ rest_timer_commands)
    end.

  Fixpoint cadence_route_conductor_outputs
      (me : Validator)
      (now : LocalTime)
      (outputs : list AcsConductorOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsState)
      : CadenceRoutingState :=
    match outputs with
    | [] =>
        {|
          cr_outputs := [];
          cr_conductor := conductor;
          cr_acs := acs;
          cr_sent := [];
          cr_timer_commands := [];
        |}
    | AcsCOutputScheduleOpen s not_before :: rest =>
        let routed_rest :=
          cadence_route_conductor_outputs me now rest conductor acs in
        {|
          cr_outputs :=
            COutputConductor (AcsCOutputScheduleOpen s not_before) ::
            cr_outputs routed_rest;
          cr_conductor := cr_conductor routed_rest;
          cr_acs := cr_acs routed_rest;
          cr_sent := cr_sent routed_rest;
          cr_timer_commands :=
            ScheduleTimerAt not_before (CTimerOpenSlot s) ::
            cr_timer_commands routed_rest;
        |}
    | AcsCOutputAcsPropose window first_slot :: rest =>
        let '(acs_outputs, acs', acs_sent) :=
          cadence_acs_handle_input
            me (CAcsInputPropose window first_slot) acs in
        let '(decision_outputs, conductor', decision_timers) :=
          cadence_feed_acs_decisions now acs_outputs conductor in
        let routed_rest :=
          cadence_route_conductor_outputs me now rest conductor' acs' in
        {|
          cr_outputs :=
            COutputConductor (AcsCOutputAcsPropose window first_slot) ::
            decision_outputs ++ cr_outputs routed_rest;
          cr_conductor := cr_conductor routed_rest;
          cr_acs := cr_acs routed_rest;
          cr_sent := wrap_acs_sent acs_sent ++ cr_sent routed_rest;
          cr_timer_commands :=
            ScheduleTimerAt (now + acs_decision_delay)
              (CTimerAcsDecide window) ::
            decision_timers ++ cr_timer_commands routed_rest;
        |}
    end.

  Definition cadence_open_chorus_slot
      (me : Validator)
      (s : SlotT)
      (chorus : McpLocalStateT)
      : list McpOutputT * McpLocalStateT *
        list (Validator * McpMessageT) *
        list (timer_command McpTimerT) :=
    if slot_opened s chorus || slot_resolved s chorus
    then ([], chorus, [], [])
    else
      let chorus_open := open_slot_and_skip_lower s chorus in
      let slot_state := get_slot_state s chorus_open in
      let replay_sent := buffered_messages_for_replay me s slot_state in
      let chorus' := chorus_open in
      match
        finalization_certificate_for
          s (mls_finalization_certificates chorus')
      with
      | Some cert =>
          if retained_finalization_certificate_valid
               validators sign_fallback_entry sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate cert
          then
            let '(outputs, chorus'', sent) :=
              finalize_retained_certificate
                validators recover_proposals cert chorus' in
            (MOutputOpened s :: outputs,
             chorus'',
             sent,
             slot_phase_timer_commands network_delta phase_gap clock_epsilon s)
          else
            ([MOutputOpened s; MOutputLog (mls_log chorus')],
             chorus',
             replay_sent,
             slot_phase_timer_commands network_delta phase_gap clock_epsilon s)
      | None =>
          ([MOutputOpened s; MOutputLog (mls_log chorus')],
           chorus',
           replay_sent,
           slot_phase_timer_commands network_delta phase_gap clock_epsilon s)
      end.

  Fixpoint mcp_outputs_have_log
      (outputs : list McpOutputT) : bool :=
    match outputs with
    | [] => false
    | MOutputLog _ :: _ => true
    | _ :: rest => mcp_outputs_have_log rest
    end.

  Fixpoint mcp_outputs_without_logs
      (outputs : list McpOutputT) : list McpOutputT :=
    match outputs with
    | [] => []
    | MOutputLog _ :: rest => mcp_outputs_without_logs rest
    | output :: rest => output :: mcp_outputs_without_logs rest
    end.

  Definition coalesce_prefix_open_outputs
      (outputs rest_outputs : list McpOutputT) : list McpOutputT :=
    (if mcp_outputs_have_log rest_outputs
     then mcp_outputs_without_logs outputs
     else outputs) ++ rest_outputs.

  Fixpoint cadence_open_scheduled_prefix
      (me : Validator)
      (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus : McpLocalStateT)
      : list McpOutputT * McpLocalStateT *
        list (Validator * McpMessageT) *
        list (timer_command McpTimerT) :=
    match scheduled_slots with
    | [] => ([], chorus, [], [])
    | slot_no :: rest =>
        let '(mcp_outputs, chorus', mcp_sent, mcp_timer_commands) :=
          if bool_decide (slot_no <= target_slot_no)
          then
            cadence_open_chorus_slot
              me (acs_slot_at conductor_config slot_no) chorus
          else ([], chorus, [], []) in
        let '(rest_outputs, chorus'', rest_sent, rest_timer_commands) :=
          cadence_open_scheduled_prefix
            me target_slot_no rest chorus' in
        (coalesce_prefix_open_outputs mcp_outputs rest_outputs,
         chorus'',
         mcp_sent ++ rest_sent,
         mcp_timer_commands ++ rest_timer_commands)
    end.

  Fixpoint cadence_feed_chorus_completions
      (me : Validator)
      (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsState)
      : CadenceRoutingState :=
    match mcp_outputs with
    | [] =>
        {|
          cr_outputs := [];
          cr_conductor := conductor;
          cr_acs := acs;
          cr_sent := [];
          cr_timer_commands := [];
        |}
    | out :: rest =>
        match out with
        | MOutputCompleted slot_no =>
            let '(conductor_outputs, conductor') :=
              acs_conductor_handle_input
                conductor_config
                (AcsCInputCompleted slot_no now)
                conductor in
            let routed_conductor :=
              cadence_route_conductor_outputs
                me now conductor_outputs conductor' acs in
            let routed_rest :=
              cadence_feed_chorus_completions
                me now rest
                (cr_conductor routed_conductor)
                (cr_acs routed_conductor) in
            {|
              cr_outputs :=
                cr_outputs routed_conductor ++
                cr_outputs routed_rest;
              cr_conductor := cr_conductor routed_rest;
              cr_acs := cr_acs routed_rest;
              cr_sent :=
                cr_sent routed_conductor ++ cr_sent routed_rest;
              cr_timer_commands :=
                cr_timer_commands routed_conductor ++
                cr_timer_commands routed_rest;
            |}
        | _ =>
            cadence_feed_chorus_completions me now rest conductor acs
        end
    end.

  Definition cadence_finish_chorus_step
      (me : Validator)
      (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsState)
      : list CadenceOutput * CadenceLocalState *
        list (Validator * CadenceMessage) *
        list (timer_command CadenceTimer) :=
    let routed :=
      cadence_feed_chorus_completions me now mcp_outputs conductor acs in
    (List.map COutputChorus mcp_outputs ++ cr_outputs routed,
     {|
       cls_chorus := chorus;
       cls_conductor := cr_conductor routed;
       cls_acs := cr_acs routed;
     |},
     cr_sent routed,
     cr_timer_commands routed).

  Definition cadence_finish_acs_step
      (now : LocalTime)
      (acs_outputs : list CadenceAcsOutput)
      (chorus : McpLocalStateT)
      (conductor : AcsConductorStateT)
      (acs : CadenceAcsState)
      : list CadenceOutput * CadenceLocalState *
        list (timer_command CadenceTimer) :=
    let '(decision_outputs, conductor', timer_commands) :=
      cadence_feed_acs_decisions now acs_outputs conductor in
    (decision_outputs,
     {|
       cls_chorus := chorus;
       cls_conductor := conductor';
       cls_acs := acs;
     |},
     timer_commands).

  Definition cadence_honest_net_handler_full
      (now : LocalTime)
      (me src : Validator)
      (msg : CadenceMessage)
      (st : CadenceLocalState)
      : list CadenceOutput * CadenceLocalState *
        list (Validator * CadenceMessage) *
        list (timer_command CadenceTimer) :=
    match msg with
    | CMsgChorus chorus_msg =>
        let '(mcp_outputs, chorus', mcp_sent) :=
          honest_net_handler
            validators phase_gap
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share recover_proposals fallback_decoded_root
            sign_entry sign_fallback_entry sign_fallback_slot
            sign_commit_entries
            valid_chunk_message valid_vote_message valid_fast_metablock
            valid_commit_vote valid_fast_commit_certificate
            valid_fallback_vote valid_mvba_input
            try_fast_metablock try_fast_commit_certificate
            try_fallback_metablock
            now me src chorus_msg (cls_chorus st) in
        let '(outputs, st', routed_sent, timer_commands) :=
          cadence_finish_chorus_step
            me now mcp_outputs chorus'
            (cls_conductor st) (cls_acs st) in
        (outputs, st', wrap_mcp_sent mcp_sent ++ routed_sent, timer_commands)
    | CMsgAcs acs_msg =>
        let '(acs_outputs, acs', acs_sent) :=
          cadence_acs_handle_message me src acs_msg (cls_acs st) in
        let '(outputs, st', timer_commands) :=
          cadence_finish_acs_step
            now acs_outputs (cls_chorus st) (cls_conductor st) acs' in
        (outputs, st', wrap_acs_sent acs_sent, timer_commands)
    end.

  Definition cadence_honest_net_handler
      (now : LocalTime)
      (me src : Validator)
      (msg : CadenceMessage)
      (st : CadenceLocalState)
      : list CadenceOutput * CadenceLocalState *
        list (Validator * CadenceMessage) :=
    let '(outputs, st', sent, _) :=
      cadence_honest_net_handler_full now me src msg st in
    (outputs, st', sent).

  Definition cadence_honest_net_timer_commands
      (now : LocalTime)
      (me src : Validator)
      (msg : CadenceMessage)
      (st : CadenceLocalState)
      : list (timer_command CadenceTimer) :=
    let '(_, _, _, timer_commands) :=
      cadence_honest_net_handler_full now me src msg st in
    timer_commands.

  Definition cadence_honest_input_handler_full
      (me : Validator)
      (inp : CadenceInput)
      (st : CadenceLocalState)
      : list CadenceOutput * CadenceLocalState *
        list (Validator * CadenceMessage) *
        list (timer_command CadenceTimer) :=
    match inp with
    | CInputProposal proposal =>
        let '(mcp_outputs, chorus', mcp_sent) :=
          honest_input_handler
            validators decrypt_share recover_proposals
            sign_fallback_entry sign_commit_entries
            valid_commit_vote
            valid_fast_commit_certificate
            valid_mvba_input valid_mvba_certificate
            me (MInputProposal proposal) (cls_chorus st) in
        (List.map COutputChorus mcp_outputs,
         {|
           cls_chorus := chorus';
           cls_conductor := cls_conductor st;
           cls_acs := cls_acs st;
         |},
         wrap_mcp_sent mcp_sent,
         [])
    | CInputMvbaDecision now s mb cert =>
        let '(mcp_outputs, chorus', mcp_sent) :=
          honest_input_handler
            validators decrypt_share recover_proposals
            sign_fallback_entry sign_commit_entries
            valid_commit_vote
            valid_fast_commit_certificate
            valid_mvba_input valid_mvba_certificate
            me (MInputMvbaDecision s mb cert) (cls_chorus st) in
        let '(outputs, st', routed_sent, routed_timers) :=
          cadence_finish_chorus_step
            me now mcp_outputs chorus'
            (cls_conductor st) (cls_acs st) in
        (outputs, st', wrap_mcp_sent mcp_sent ++ routed_sent, routed_timers)
    end.

  Definition cadence_honest_input_handler
      (me : Validator)
      (inp : CadenceInput)
      (st : CadenceLocalState)
      : list CadenceOutput * CadenceLocalState *
        list (Validator * CadenceMessage) :=
    match inp with
    | CInputProposal proposal =>
        let '(mcp_outputs, chorus', mcp_sent) :=
          honest_input_handler
            validators decrypt_share recover_proposals
            sign_fallback_entry sign_commit_entries
            valid_commit_vote
            valid_fast_commit_certificate
            valid_mvba_input valid_mvba_certificate
            me (MInputProposal proposal) (cls_chorus st) in
        (List.map COutputChorus mcp_outputs,
         {|
           cls_chorus := chorus';
           cls_conductor := cls_conductor st;
           cls_acs := cls_acs st;
         |},
         wrap_mcp_sent mcp_sent)
    | CInputMvbaDecision now s mb cert =>
        let '(mcp_outputs, chorus', mcp_sent) :=
          honest_input_handler
            validators decrypt_share recover_proposals
            sign_fallback_entry sign_commit_entries
            valid_commit_vote
            valid_fast_commit_certificate
            valid_mvba_input valid_mvba_certificate
            me (MInputMvbaDecision s mb cert) (cls_chorus st) in
        let '(outputs, st', routed_sent, _) :=
          cadence_finish_chorus_step
            me now mcp_outputs chorus'
            (cls_conductor st) (cls_acs st) in
        (outputs, st', wrap_mcp_sent mcp_sent ++ routed_sent)
    end.

  Definition cadence_honest_input_timer_commands
      (me : Validator)
      (inp : CadenceInput)
      (st : CadenceLocalState)
      : list (timer_command CadenceTimer) :=
    let '(_, _, _, timer_commands) :=
      cadence_honest_input_handler_full me inp st in
    timer_commands.

  Definition cadence_honest_startup_handler
      (_me : Validator)
      (st : CadenceLocalState)
      : list CadenceOutput * CadenceLocalState *
        list (Validator * CadenceMessage) *
        list (timer_command CadenceTimer) :=
    let '(conductor_outputs, conductor') :=
      acs_conductor_startup conductor_config 0 in
    let routed :=
      cadence_route_conductor_outputs
        _me 0 conductor_outputs conductor' (cls_acs st) in
    (cr_outputs routed,
     {|
       cls_chorus := cls_chorus st;
       cls_conductor := cr_conductor routed;
       cls_acs := cr_acs routed;
     |},
     cr_sent routed,
     cr_timer_commands routed).

  Definition cadence_honest_timer_handler
      (now : LocalTime)
      (me : Validator)
      (tm : CadenceTimer)
      (st : CadenceLocalState)
      : list CadenceOutput * CadenceLocalState *
        list (Validator * CadenceMessage) *
        list (timer_command CadenceTimer) :=
    match tm with
    | CTimerAcsDecide window =>
        let '(acs_outputs, acs') :=
          cadence_acs_handle_decide_timer window (cls_acs st) in
        let '(outputs, st', timer_commands) :=
          cadence_finish_acs_step
            now acs_outputs (cls_chorus st) (cls_conductor st) acs' in
        (outputs, st', [], timer_commands)
    | CTimerOpenSlot s =>
        let '(mcp_outputs, chorus', mcp_sent, mcp_timer_commands) :=
          cadence_open_scheduled_prefix
            me (slot_number s) (acs_scheduled_slots (cls_conductor st))
            (cls_chorus st) in
        let '(outputs, st', routed_sent, routed_timers) :=
          cadence_finish_chorus_step
            me now mcp_outputs chorus'
            (cls_conductor st) (cls_acs st) in
        (outputs,
         st',
         wrap_mcp_sent mcp_sent ++ routed_sent,
         wrap_mcp_timer_commands mcp_timer_commands ++ routed_timers)
    | CTimerChorus chorus_timer =>
        let '(mcp_outputs, chorus', mcp_sent, mcp_timer_commands) :=
          honest_timer_handler
            validators network_delta phase_gap
            proposal_root proposal_chunk proposal_merkle_proof
            fallback_reencoded_chunk fallback_reencoded_merkle_proof
            decrypt_share fallback_decoded_root
            sign_proposal_root sign_entry sign_fallback_entry
            sign_fallback_slot
            valid_fast_metablock valid_mvba_input
            try_fallback_metablock
            now me chorus_timer (cls_chorus st) in
        let '(outputs, st', routed_sent, routed_timers) :=
          cadence_finish_chorus_step
            me now mcp_outputs chorus'
            (cls_conductor st) (cls_acs st) in
        (outputs,
         st',
         wrap_mcp_sent mcp_sent ++ routed_sent,
         wrap_mcp_timer_commands mcp_timer_commands ++ routed_timers)
    end.

  Variable cadence_byzantine_init : Validator -> CadenceByzantineData.
  Variable cadence_byzantine_net_handler :
    LocalTime -> Validator -> Validator -> CadenceMessage ->
    CadenceByzantineData ->
    list CadenceOutput * CadenceByzantineData *
      list (Validator * CadenceMessage).
  Variable cadence_byzantine_input_handler :
    Validator -> CadenceInput -> CadenceByzantineData ->
    list CadenceOutput * CadenceByzantineData *
      list (Validator * CadenceMessage).
  Variable cadence_byzantine_startup_handler :
    Validator -> CadenceByzantineData ->
    list CadenceOutput * CadenceByzantineData *
      list (Validator * CadenceMessage) *
      list (timer_command CadenceTimer).
  Variable cadence_byzantine_timer_handler :
    LocalTime -> Validator -> CadenceTimer -> CadenceByzantineData ->
    list CadenceOutput * CadenceByzantineData *
      list (Validator * CadenceMessage) *
      list (timer_command CadenceTimer).

  Definition cadence_initial_local_state : CadenceLocalState :=
    {|
      cls_chorus :=
        @initial_mcp_local_state
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert;
      cls_conductor := acs_conductor_init;
      cls_acs := cadence_acs_init;
    |}.

  Definition cadence_initial_node_state
      (v : Validator) : CadenceNodeState :=
    if node_is_honest v
    then CadenceHonestNodeState cadence_initial_local_state
    else CadenceByzantineNodeState (cadence_byzantine_init v).

  Definition cadence_net_handler
      (now : LocalTime)
      (me src : Validator)
      (msg : CadenceMessage)
      (st : CadenceNodeState)
      : list CadenceOutput * CadenceNodeState *
        list (Validator * CadenceMessage) :=
    match st with
    | CadenceHonestNodeState honest_state =>
        let '(outputs, st', sent) :=
          cadence_honest_net_handler now me src msg honest_state in
        (outputs, CadenceHonestNodeState st', sent)
    | CadenceByzantineNodeState byz_state =>
        let '(outputs, st', sent) :=
          cadence_byzantine_net_handler now me src msg byz_state in
        (outputs, CadenceByzantineNodeState st', sent)
    end.

  Definition cadence_net_timer_commands
      (now : LocalTime)
      (me src : Validator)
      (msg : CadenceMessage)
      (st : CadenceNodeState)
      : list (timer_command CadenceTimer) :=
    match st with
    | CadenceHonestNodeState honest_state =>
        cadence_honest_net_timer_commands now me src msg honest_state
    | CadenceByzantineNodeState _ => []
    end.

  Definition cadence_input_handler
      (me : Validator)
      (inp : CadenceInput)
      (st : CadenceNodeState)
      : list CadenceOutput * CadenceNodeState *
        list (Validator * CadenceMessage) :=
    match st with
    | CadenceHonestNodeState honest_state =>
        let '(outputs, st', sent) :=
          cadence_honest_input_handler me inp honest_state in
        (outputs, CadenceHonestNodeState st', sent)
    | CadenceByzantineNodeState byz_state =>
        let '(outputs, st', sent) :=
          cadence_byzantine_input_handler me inp byz_state in
        (outputs, CadenceByzantineNodeState st', sent)
    end.

  Definition cadence_input_timer_commands
      (me : Validator)
      (inp : CadenceInput)
      (st : CadenceNodeState)
      : list (timer_command CadenceTimer) :=
    match st with
    | CadenceHonestNodeState honest_state =>
        cadence_honest_input_timer_commands me inp honest_state
    | CadenceByzantineNodeState _ => []
    end.

  Definition cadence_startup_handler
      (me : Validator)
      (st : CadenceNodeState)
      : list CadenceOutput * CadenceNodeState *
        list (Validator * CadenceMessage) *
        list (timer_command CadenceTimer) :=
    match st with
    | CadenceHonestNodeState honest_state =>
        let '(outputs, st', sent, timers) :=
          cadence_honest_startup_handler me honest_state in
        (outputs, CadenceHonestNodeState st', sent, timers)
    | CadenceByzantineNodeState byz_state =>
        let '(outputs, st', sent, timers) :=
          cadence_byzantine_startup_handler me byz_state in
        (outputs, CadenceByzantineNodeState st', sent, timers)
    end.

  Definition cadence_timer_handler
      (now : LocalTime)
      (me : Validator)
      (tm : CadenceTimer)
      (st : CadenceNodeState)
      : list CadenceOutput * CadenceNodeState *
        list (Validator * CadenceMessage) *
        list (timer_command CadenceTimer) :=
    match st with
    | CadenceHonestNodeState honest_state =>
        let '(outputs, st', sent, timers) :=
          cadence_honest_timer_handler now me tm honest_state in
        (outputs, CadenceHonestNodeState st', sent, timers)
    | CadenceByzantineNodeState byz_state =>
        let '(outputs, st', sent, timers) :=
          cadence_byzantine_timer_handler now me tm byz_state in
        (outputs, CadenceByzantineNodeState st', sent, timers)
    end.

  Variable local_clock : Validator -> GlobalTime -> LocalTime.

  #[global] Instance CadenceTimedProtocolParams :
      TimedProtocolParams := {
    name := Validator;
    msg := CadenceMessage;
    NodeState := CadenceNodeState;
    input := CadenceInput;
    output := CadenceOutput;
    name_eq_dec := _;
    msg_eq_dec := _;
    nodes := validators;
    all_names_nodes := validators_all;
    no_dup_nodes := validators_nodup;
    init_handlers := cadence_initial_node_state;
    net_handlers := cadence_net_handler;
    net_timer_commands := cadence_net_timer_commands;
    input_handlers := cadence_input_handler;
    timer_payload := CadenceTimer;
    timer_payload_eq_dec := _;
    input_timer_commands := cadence_input_timer_commands;
    startup_handler := cadence_startup_handler;
    handle_timer := cadence_timer_handler;
  }.

  #[global] Instance CadenceTimedEnvironmentParams :
      TimedEnvironmentParams := {
    environment_local_time := local_clock;
  }.

  #[global] Instance CadenceTimedParams : TimedParams := {
    timed_protocol_params := CadenceTimedProtocolParams;
    timed_environment_params := CadenceTimedEnvironmentParams;
  }.

  Definition CadencePacket : Type := @timed_packet CadenceTimedParams.
  Definition CadenceEvent : Type := @timed_event CadenceTimedParams.
  Definition CadenceNetwork : Type := @timed_network CadenceTimedParams.
  Definition cadence_execution :
      list CadenceEvent -> CadenceNetwork -> Prop :=
    @initialized_timed_execution CadenceTimedParams.
End McpCadenceProtocol.
