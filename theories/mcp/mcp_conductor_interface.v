(**
  Conductor/log-layer interface obligations for MCP liveness and safety.

  The current MCP proof models Chorus, the slot-consensus layer, as executable
  timed handlers.  The Conductor layer is still represented by external inputs
  such as [MInputOpenSlot] and by observable outputs such as [MOutputOpened] and
  [MOutputCompleted].  This file factors out the Conductor assumptions that
  appear in [McpSafetyEnvironment] and [McpLivenessEnvironment].

  This is the next target for composing the full Cadence proof: a concrete
  formalization of the Conductor window/ACS algorithm from the paper should
  prove these records, and then the existing Chorus safety/liveness theorems can
  consume them.  The records below do not assert that Chorus votes,
  certificates, MVBA decisions, or log entries already occur.
*)

From Stdlib Require Import Arith Lia List.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpConductorInterface.
  Context {Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Chunk}.
  Context `{!EqDecision MerkleProof}.
  Context `{!EqDecision Share}.
  Context `{!EqDecision Sig}.
  Context `{!EqDecision FastCommitCert}.
  Context `{!EqDecision MvbaCert}.

  Variable validators : list Validator.
  Hypothesis validators_all : forall v : Validator, In v validators.
  Hypothesis validators_nodup : List.NoDup validators.

  Variable node_is_honest : Validator -> bool.

  Variable network_delta phase_gap clock_epsilon : nat.
  Variable slot_at : nat -> Slot Validator.

  Variable proposal_root : Proposal Validator Payload -> Root.
  Variable proposal_chunk : Proposal Validator Payload -> Validator -> Chunk.
  Variable proposal_merkle_proof :
    Proposal Validator Payload -> Validator -> MerkleProof.
  Variable fallback_reencoded_chunk :
    Slot Validator -> Validator -> Root -> Validator -> Chunk.
  Variable fallback_reencoded_merkle_proof :
    Slot Validator -> Validator -> Root -> Validator -> MerkleProof.
  Variable decrypt_share : Validator -> Slot Validator -> Share.
  Variable recover_proposals :
    Slot Validator -> list (@Entry Validator Root) ->
    ProposalVector Validator Payload.
  Variable fallback_decoded_root :
    Validator -> Slot Validator -> Validator ->
    list (@VoteMessage Validator Root Chunk MerkleProof Share Sig) ->
    list (@ChunkMessage Validator Root Chunk MerkleProof Sig) ->
    option (Root * Sig).

  Variable sign_proposal_root : Validator -> Slot Validator -> Root -> Sig.
  Variable sign_entry : Validator -> @Entry Validator Root -> Sig.
  Variable sign_fallback_entry : Validator -> @Entry Validator Root -> Sig.
  Variable sign_fallback_slot : Validator -> Slot Validator -> Sig.
  Variable sign_commit_entries :
    Validator -> Slot Validator -> list (@Entry Validator Root) -> Sig.

  Variable valid_chunk_message :
    @ChunkMessage Validator Root Chunk MerkleProof Sig -> bool.
  Variable valid_vote_message :
    Validator -> @VoteMessage Validator Root Chunk MerkleProof Share Sig ->
    bool.
  Variable valid_fast_metablock :
    @MetaBlock Validator Root Sig -> bool.
  Variable valid_commit_vote :
    Validator -> @CommitVoteRecord Validator Root Sig -> bool.
  Variable valid_fast_commit_certificate :
    Slot Validator -> list (@Entry Validator Root) ->
    FastCommitCert -> bool.
  Variable valid_fallback_vote :
    Validator -> @FallbackVoteMessage Validator Root Sig -> bool.
  Variable valid_mvba_input : @MetaBlock Validator Root Sig -> bool.
  Variable valid_mvba_certificate :
    @MetaBlock Validator Root Sig -> MvbaCert -> bool.

  Variable try_fast_metablock :
    Slot Validator ->
    list (@VoteMessage Validator Root Chunk MerkleProof Share Sig) ->
    option (@MetaBlock Validator Root Sig).
  Variable try_fast_commit_certificate :
    Slot Validator ->
    list (@Entry Validator Root) ->
    list (@CommitVoteRecord Validator Root Sig) ->
    option FastCommitCert.
  Variable try_fallback_metablock :
    Slot Validator ->
    list (@FallbackVoteMessage Validator Root Sig) ->
    option (@MetaBlock Validator Root Sig).

  Variable byzantine_init : Validator -> ByzantineData.
  Variable byzantine_net_handler :
    Validator -> Validator ->
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ->
    ByzantineData ->
    list (@McpOutput Validator Payload Root Sig) * ByzantineData *
    list (Validator *
      @McpMessage Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert).
  Variable byzantine_input_handler :
    Validator ->
    @McpInput Validator Payload Root Sig MvbaCert ->
    ByzantineData ->
    list (@McpOutput Validator Payload Root Sig) * ByzantineData *
    list (Validator *
      @McpMessage Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert).
  Variable byzantine_startup_handler :
    Validator -> ByzantineData ->
    list (@McpOutput Validator Payload Root Sig) * ByzantineData *
    list (Validator *
      @McpMessage Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert) *
    list (timer_command (@McpTimer Validator)).
  Variable byzantine_timer_handler :
    Validator -> @McpTimer Validator -> ByzantineData ->
    list (@McpOutput Validator Payload Root Sig) * ByzantineData *
    list (Validator *
      @McpMessage Validator Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert) *
    list (timer_command (@McpTimer Validator)).

  Variable local_clock : Validator -> GlobalTime -> LocalTime.

  Let McpTimedParamsT : TimedParams :=
    McpTimedParams
      (validators:=validators)
      validators_all validators_nodup node_is_honest network_delta
      phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock.

  Let SlotT : Type := Slot Validator.
  Let McpEventT : Type := @timed_event McpTimedParamsT.
  Let McpNetworkT : Type := @timed_network McpTimedParamsT.
  Let mcp_reliable_packet_inst : @timed_packet McpTimedParamsT -> Prop :=
    @mcp_reliable_packet
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ByzantineData
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock.

  (**
    Paper-style schedule integrity for orchestrator openings.

    The paper's orchestrator integrity includes more than this definition:
    each correct validator acts on a slot at most once and opens no slot before
    its starting time.  The global part consumed by both Chorus safety and
    liveness is that honest openings use the public slot schedule.  The
    no-early part is stated separately below for the finite watched liveness
    set, because that is the only place the current executable theorem needs
    it.
  *)
  Definition mcp_paper_orchestrator_openings_scheduled
      (tr : list McpEventT) : Prop :=
    forall v t s,
      honest_node node_is_honest v ->
      mcp_slot_opened_by_time tr t v s ->
      mcp_slot_in_schedule slot_at s.

  (**
    No-early-open integrity for the finite liveness observation set.  The paper
    states this for every correct opening.  The current finite Chorus theorem
    only uses it for eligible watched slots, so the public liveness environment
    exposes exactly that finite slice.
  *)
  Definition mcp_paper_orchestrator_watched_no_early_open
      (GST ell : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) : Prop :=
    forall s v ev,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      In ev tr ->
      mcp_event_outputs v (MOutputOpened s) ev ->
      slot_start network_delta s <= te_time ev.

  (**
    Prefix-agreement consequence of orchestrator totality and monotonicity.

    In the paper, totality says an honest opening propagates to every honest
    validator, and monotonicity says validators process slot numbers in order.
    Together they imply that honest validators cannot disagree about a lower
    slot's fate before opening a higher one.  The executable Chorus trace uses
    implicit skip observations rather than an explicit skip output, so this
    predicate states the exact no-conflict consequence consumed by log safety.
  *)
  Definition mcp_paper_orchestrator_prefix_agreement
      (tr : list McpEventT) : Prop :=
    forall v_resolved v_skip t_resolved t_skip slot_no,
      honest_node node_is_honest v_resolved ->
      honest_node node_is_honest v_skip ->
      (mcp_slot_number_opened_by_time
         tr t_resolved v_resolved slot_no \/
       mcp_slot_completed_by_time
         tr t_resolved v_resolved slot_no) ->
      mcp_slot_skipped_by_time tr t_skip v_skip slot_no ->
      False.

  (**
    Open/skip half of prefix agreement.  This is the part used by the current
    finite liveness proof: a higher-slot opening must not let one honest
    validator skip a slot number that another honest validator opened.
  *)
  Definition mcp_paper_orchestrator_open_skip_agreement
      (tr : list McpEventT) : Prop :=
    forall v_open v_skip t_open t_skip slot_no,
      honest_node node_is_honest v_open ->
      honest_node node_is_honest v_skip ->
      mcp_slot_number_opened_by_time tr t_open v_open slot_no ->
      mcp_slot_skipped_by_time tr t_skip v_skip slot_no ->
      False.

  Lemma mcp_paper_orchestrator_open_skip_from_prefix_agreement
      (tr : list McpEventT) :
    mcp_paper_orchestrator_prefix_agreement tr ->
    mcp_paper_orchestrator_open_skip_agreement tr.
  Proof.
    intros Hprefix v_open v_skip t_open t_skip slot_no
      HopenHonest HskipHonest Hopened Hskipped.
    exact
      (Hprefix
         v_open v_skip t_open t_skip slot_no
         HopenHonest HskipHonest (or_introl Hopened) Hskipped).
  Qed.

  (**
    Paper-style recovery for a finite observation set.

    The paper states recovery for all sufficiently post-GST slots.  The
    executable theorem is finite-observation: [watched_slots] is the finite
    set whose deadlines the current trace is long enough to inspect.  This
    predicate says every eligible watched slot is opened for every honest
    validator by the configured Conductor-open lag, and identifies the concrete
    timed input event that performs the opening in the Chorus wrapper.
  *)
  Definition mcp_paper_orchestrator_recovery
      (GST ell conductor_open_lag : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) : Prop :=
    forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      exists ev,
        In ev tr /\
        mcp_open_slot_input_event v s ev /\
        mcp_event_outputs v (MOutputOpened s) ev /\
        te_time ev <= slot_start network_delta s + conductor_open_lag.

  (**
    Finite-prefix form of the paper's "no permanent skipping after recovery"
    reasoning.  For a watched slot [s], every smaller positive slot number must
    already be resolved by the same observation deadline used for [s].  This
    combines the orchestrator's prefix discipline with the slot-consensus
    completion facts needed by the Cadence composition proof.
  *)
  Definition mcp_paper_orchestrator_prefix_resolution
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) : Prop :=
    forall s v slot_no,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      0 < slot_no ->
      slot_no < slot_number s ->
      mcp_slot_resolved_by_time
        tr
        (mcp_liveness_observation_deadline
           network_delta phase_gap conductor_open_lag mvba_latency s)
        v slot_no.

  (**
    Invariant-style sufficient condition for prefix resolution.

    This is the form a full timed Conductor/Chorus wrapper is expected to prove:
    whenever an honest validator opens an eligible watched slot through the
    actual [MInputOpenSlot] boundary by the liveness deadline, every lower
    positive slot number is already completed or is skipped by that open event.
    It is stronger than the existential bridge below, but it is operationally
    natural because it talks about every relevant wrapper-generated open input.
  *)
  Definition mcp_paper_orchestrator_open_input_lower_resolved
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) : Prop :=
    forall s v slot_no ev,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      0 < slot_no ->
      slot_no < slot_number s ->
      In ev tr ->
      mcp_open_slot_input_event v s ev ->
      mcp_event_outputs v (MOutputOpened s) ev ->
      te_time ev <=
        mcp_liveness_observation_deadline
          network_delta phase_gap conductor_open_lag mvba_latency s ->
      mcp_slot_completed_by_time
        tr
        (mcp_liveness_observation_deadline
           network_delta phase_gap conductor_open_lag mvba_latency s)
        v slot_no \/
      ((~ exists lower ev_lower,
          slot_number lower = slot_no /\
          In ev_lower tr /\
          te_time ev_lower < te_time ev /\
          mcp_event_outputs v (MOutputOpened lower) ev_lower) /\
       ~ exists ev_completed,
          In ev_completed tr /\
          te_time ev_completed < te_time ev /\
          mcp_event_outputs v (MOutputCompleted slot_no) ev_completed).

  (**
    Operational completion obligation for lower slots that were really opened
    before a watched opening.

    This is weaker and more useful than asking the wrapper to provide the full
    completion-or-skip disjunction in
    [mcp_paper_orchestrator_open_input_lower_resolved].  If a lower slot was
    never opened before the watched open, the executable handler's open-skip
    rule can account for it.  The only lower slots that must be completed by
    the wrapper/slot-consensus composition are the ones that already had a
    prior open event.
  *)
  Definition mcp_paper_orchestrator_prior_lower_open_completed
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) : Prop :=
    forall s v slot_no ev lower ev_lower,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      0 < slot_no ->
      slot_no < slot_number s ->
      In ev tr ->
      mcp_open_slot_input_event v s ev ->
      mcp_event_outputs v (MOutputOpened s) ev ->
      te_time ev <=
        mcp_liveness_observation_deadline
          network_delta phase_gap conductor_open_lag mvba_latency s ->
      slot_number lower = slot_no ->
      In ev_lower tr ->
      te_time ev_lower < te_time ev ->
      mcp_event_outputs v (MOutputOpened lower) ev_lower ->
      mcp_slot_completed_by_time
        tr
        (mcp_liveness_observation_deadline
           network_delta phase_gap conductor_open_lag mvba_latency s)
        v slot_no.

  (**
    Same prior-open obligation, but phrased at the lower slot's own liveness
    deadline.  This is the form expected from an induction over slot numbers:
    once a lower slot has genuinely been opened, slot consensus should complete
    that lower slot within its own bound.  A separate monotonicity adapter can
    transport the completion to the later watched-slot deadline when the public
    slot schedule is ordered.
  *)
  Definition mcp_paper_orchestrator_prior_lower_open_completed_at_own_deadline
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) : Prop :=
    forall s v slot_no ev lower ev_lower,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      0 < slot_no ->
      slot_no < slot_number s ->
      In ev tr ->
      mcp_open_slot_input_event v s ev ->
      mcp_event_outputs v (MOutputOpened s) ev ->
      te_time ev <=
        mcp_liveness_observation_deadline
          network_delta phase_gap conductor_open_lag mvba_latency s ->
      slot_number lower = slot_no ->
      In ev_lower tr ->
      te_time ev_lower < te_time ev ->
      mcp_event_outputs v (MOutputOpened lower) ev_lower ->
      mcp_slot_completed_by_time
        tr
        (mcp_liveness_observation_deadline
           network_delta phase_gap conductor_open_lag mvba_latency lower)
        v slot_no.

  (**
    Operational sufficient condition for the prefix-resolution obligation.

    For each watched slot [s] and lower positive slot number, the wrapper
    exhibits a concrete [MInputOpenSlot] event for [s].  At that event, the
    lower slot number must already be accounted for in one of the two ways the
    executable trace understands: either it has a completion output by the
    watched-slot observation deadline, or the watched opening can itself serve
    as a skip witness because no lower opening or completion happened strictly
    before that opening.

    This is deliberately stronger than [mcp_paper_orchestrator_prefix_resolution]
    but more directly tied to a future timed Conductor wrapper: the wrapper can
    prove the first disjunct from slot-completion events and the second from
    its open-frontier state.  This is an existential per lower-slot obligation,
    not a universal obligation over every [MOutputOpened] observation: liveness
    only needs one timely Conductor-to-Chorus opening that resolves the relevant
    prefix.
  *)
  Definition mcp_paper_orchestrator_lower_resolved_at_open
      (GST ell conductor_open_lag mvba_latency : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) : Prop :=
    forall s v slot_no,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      0 < slot_no ->
      slot_no < slot_number s ->
      exists ev,
        In ev tr /\
        mcp_open_slot_input_event v s ev /\
        mcp_event_outputs v (MOutputOpened s) ev /\
        te_time ev <=
          mcp_liveness_observation_deadline
            network_delta phase_gap conductor_open_lag mvba_latency s /\
        (mcp_slot_completed_by_time
          tr
          (mcp_liveness_observation_deadline
             network_delta phase_gap conductor_open_lag mvba_latency s)
          v slot_no \/
         ((~ exists lower ev_lower,
            slot_number lower = slot_no /\
            In ev_lower tr /\
            te_time ev_lower < te_time ev /\
            mcp_event_outputs v (MOutputOpened lower) ev_lower) /\
          ~ exists ev_completed,
            In ev_completed tr /\
            te_time ev_completed < te_time ev /\
            mcp_event_outputs v (MOutputCompleted slot_no) ev_completed)).

  Lemma mcp_paper_orchestrator_lower_resolved_at_open_from_open_input_lower_resolved
      GST ell conductor_open_lag mvba_latency watched_slots tr :
    mcp_paper_orchestrator_recovery
      GST ell conductor_open_lag watched_slots tr ->
    mcp_paper_orchestrator_open_input_lower_resolved
      GST ell conductor_open_lag mvba_latency watched_slots tr ->
    mcp_paper_orchestrator_lower_resolved_at_open
      GST ell conductor_open_lag mvba_latency watched_slots tr.
  Proof.
    intros Hrecovery Hresolved s v slot_no
      Hwatched Heligible Hhonest Hpositive Hlower.
    destruct (Hrecovery s v Hwatched Heligible Hhonest)
      as [ev [Hin [Hinput [Hopened Hopen_time]]]].
    exists ev.
    split.
    {
      exact Hin.
    }
    split.
    {
      exact Hinput.
    }
    split.
    {
      exact Hopened.
    }
    assert
      (Hdeadline :
        te_time ev <=
        mcp_liveness_observation_deadline
          network_delta phase_gap conductor_open_lag mvba_latency s).
    {
      unfold mcp_liveness_observation_deadline.
      lia.
    }
    split.
    {
      exact Hdeadline.
    }
    {
      eapply Hresolved; eauto.
    }
  Qed.

  Lemma mcp_paper_orchestrator_prefix_resolution_from_lower_resolved_at_open
      GST ell conductor_open_lag mvba_latency watched_slots tr :
    mcp_paper_orchestrator_recovery
      GST ell conductor_open_lag watched_slots tr ->
    mcp_paper_orchestrator_lower_resolved_at_open
      GST ell conductor_open_lag mvba_latency watched_slots tr ->
    mcp_paper_orchestrator_prefix_resolution
      GST ell conductor_open_lag mvba_latency watched_slots tr.
  Proof.
    intros _Hrecovery Hlower_resolved s v slot_no
      Hwatched Heligible Hhonest Hpositive Hlower.
    destruct
      (Hlower_resolved
         s v slot_no Hwatched Heligible Hhonest Hpositive Hlower)
      as [ev [Hin [_Hinput [Hopened [Hdeadline Hresolved]]]]].
    destruct Hresolved as [Hcompleted | [Hnot_opened Hnot_completed]].
    {
      left.
      exact Hcompleted.
    }
    {
      right.
      exists s, ev.
      split.
      {
        exact Hlower.
      }
      split.
      {
        exact Hin.
      }
      split.
      {
        exact Hdeadline.
      }
      split.
      {
        exact Hopened.
      }
      split.
      {
        exact Hnot_opened.
      }
      {
        exact Hnot_completed.
      }
    }
  Qed.

  (**
    Paper-named safety slice of the orchestrator properties needed by Chorus.
    It packages the integrity and prefix-agreement facts above.  The standalone
    ACS/median Conductor proof currently proves local schedule properties; the
    future distributed/timed wrapper should establish this record over actual
    MCP traces.
  *)
  Record McpPaperOrchestratorSafety
      (tr : list McpEventT) : Prop := {
    mcp_paper_orchestrator_safety_openings_scheduled :
      mcp_paper_orchestrator_openings_scheduled tr;
    mcp_paper_orchestrator_safety_prefix_agreement :
      mcp_paper_orchestrator_prefix_agreement tr
  }.

  (**
    Paper-named liveness slice of the orchestrator properties needed by
    Chorus.  It consists of bounded concurrency, finite-set recovery, non-early
    openings from integrity, prefix agreement, and finite-prefix resolution.
  *)
  Record McpPaperOrchestratorLiveness
      (GST ell conductor_open_lag mvba_latency
       active_slot_bound : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) : Prop := {
    mcp_paper_orchestrator_liveness_openings_scheduled :
      mcp_paper_orchestrator_openings_scheduled tr;
    mcp_paper_orchestrator_liveness_no_early_open :
      mcp_paper_orchestrator_watched_no_early_open
        GST ell watched_slots tr;
    mcp_paper_orchestrator_liveness_open_skip_agreement :
      mcp_paper_orchestrator_open_skip_agreement tr;
    mcp_paper_orchestrator_liveness_bounded_active_slots :
      mcp_honest_active_slot_bound
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        tr active_slot_bound;
    mcp_paper_orchestrator_liveness_recovery :
      mcp_paper_orchestrator_recovery
        GST ell conductor_open_lag watched_slots tr;
    mcp_paper_orchestrator_liveness_prefix_resolution :
      mcp_paper_orchestrator_prefix_resolution
        GST ell conductor_open_lag mvba_latency watched_slots tr
  }.

  (**
    Compatibility between the active ACS/median Conductor configuration and
    the MCP trace model consumed by Chorus.

    The two models share the same canonical slot schedule, the same network
    delay used to compute [slot_start], and the same clock-skew cushion used
    to delay local open timers past the official global slot start.
  *)
  Definition acs_mcp_config_matches
      (cfg : @AcsConductorConfig Validator) : Prop :=
    acs_slot_at cfg = slot_at /\
    acs_conductor_network_delta cfg = network_delta /\
    acs_conductor_clock_epsilon cfg = clock_epsilon.

  Lemma acs_mcp_config_matches_slot_at
      (cfg : @AcsConductorConfig Validator) s :
    acs_mcp_config_matches cfg ->
    mcp_slot_in_schedule slot_at s ->
    acs_slot_at cfg (slot_number s) = s.
  Proof.
    intros Hcfg Hscheduled.
    destruct Hcfg as [Hslot_at _Hrest].
    destruct Hscheduled as [_Hpositive Hslot].
    rewrite Hslot_at.
    exact Hslot.
  Qed.

  (**
    Local event evidence that ACS Conductor liveness can use to schedule a
    watched slot.  The first case is the startup window.  The second is the
    normal path where an ACS decision arrives after the readiness guard is
    true.  The third is the reordered path where the ACS decision was buffered
    and a later completion transition first makes the guard true.

    This predicate is deliberately about triggers, not progress itself: it
    says the relevant local ACS/completion event is present in the local trace.
    The lemma below uses the already-proved local ACS liveness property to turn
    these triggers into [acs_watched_slots_scheduled].
  *)
  Definition acs_watched_slot_schedule_trigger
      (cfg : @AcsConductorConfig Validator)
      (tr : list (@AcsConductorEvent Validator))
      (s : SlotT) : Prop :=
    In (slot_number s) (acs_conductor_initial_window_slots cfg) \/
    (exists ev window pairs now,
      In ev tr /\
      acs_event_input ev =
        Some (AcsCInputAcsDecided window pairs now) /\
      window = S (acs_current_window (acs_event_before ev)) /\
      acs_conductor_ready cfg (acs_event_before ev) = true /\
      In (slot_number s)
        (acs_conductor_window_slots
           cfg (acs_conductor_decision_first_slot cfg pairs))) \/
    (exists ev now completed_slot_no next_window pairs,
      In ev tr /\
      acs_event_input ev =
        Some (AcsCInputCompleted completed_slot_no now) /\
      next_window = S (acs_current_window (acs_event_before ev)) /\
      (let marked :=
         {|
           acs_current_window :=
             acs_current_window (acs_event_before ev);
           acs_scheduled_slots :=
             acs_scheduled_slots (acs_event_before ev);
           acs_completed_slots :=
             acs_conductor_add_slot
               completed_slot_no
               (acs_completed_slots (acs_event_before ev));
           acs_last_slots :=
             acs_last_slots (acs_event_before ev);
           acs_proposed_windows :=
             acs_proposed_windows (acs_event_before ev);
           acs_pending_decisions :=
             acs_pending_decisions (acs_event_before ev);
         |} in
       acs_conductor_ready cfg marked = true) /\
      acs_conductor_lookup_decision
        next_window (acs_pending_decisions (acs_event_before ev)) =
        Some pairs /\
      In (slot_number s)
        (acs_conductor_window_slots
           cfg (acs_conductor_decision_first_slot cfg pairs))).

  (**
    The local ACS/median Conductor traces have scheduled every watched slot
    whose post-GST liveness deadline is being observed.

    This is the local Conductor side of recovery.  It says only that
    [schedule_opening] was requested; the next record connects those requests
    to actual timed [MInputOpenSlot] events in the MCP execution.
  *)
  Definition acs_watched_slots_scheduled
      (GST ell : nat)
      (watched_slots : list SlotT)
      (local_tr : Validator -> list (@AcsConductorEvent Validator)) : Prop :=
    forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      exists not_before,
        acs_conductor_scheduled_in_trace (local_tr v) s not_before.

  Lemma acs_watched_slots_scheduled_from_local_liveness
      (cfg : @AcsConductorConfig Validator)
      (GST ell : nat)
      (watched_slots : list SlotT)
      (local_tr : Validator -> list (@AcsConductorEvent Validator)) :
    acs_mcp_config_matches cfg ->
    (forall v,
      honest_node node_is_honest v ->
      acs_conductor_liveness_property cfg (local_tr v)) ->
    (forall s,
      In s watched_slots ->
      mcp_slot_in_schedule slot_at s) ->
    (forall s v,
      In s watched_slots ->
      mcp_liveness_slot_eligible network_delta GST ell s ->
      honest_node node_is_honest v ->
      acs_watched_slot_schedule_trigger cfg (local_tr v) s) ->
    acs_watched_slots_scheduled GST ell watched_slots local_tr.
  Proof.
    intros Hcfg Hlocal Hscheduled Htriggers s v
      Hwatched Heligible Hhonest.
    destruct (Hlocal v Hhonest) as
      [Hinitial [Hpropose [HreadyDecision HpendingDecision]]].
    pose proof
      (acs_mcp_config_matches_slot_at
        (cfg:=cfg) (s:=s) Hcfg (Hscheduled s Hwatched))
      as Hslot_eq.
    destruct
      (Htriggers s v Hwatched Heligible Hhonest)
      as [HinitialSlot | [HreadyTrigger | HpendingTrigger]].
    {
      destruct (Hinitial (slot_number s) HinitialSlot)
        as [not_before HscheduledOpen].
      exists not_before.
      rewrite <- Hslot_eq.
      exact HscheduledOpen.
    }
    {
      destruct HreadyTrigger as
        [ev [window [pairs [now HreadyTrigger]]]].
      destruct HreadyTrigger as
        [Hin [Hinput [Hnext [Hready HinSlot]]]].
      destruct
        (HreadyDecision ev window pairs now (slot_number s)
           Hin Hinput Hnext Hready HinSlot)
        as [not_before Hout].
      exists not_before.
      exists ev.
      split.
      {
        exact Hin.
      }
      {
        rewrite <- Hslot_eq.
        exact Hout.
      }
    }
    {
      destruct HpendingTrigger as
        [ev [now [completed_slot_no [next_window [pairs HpendingTrigger]]]]].
      destruct HpendingTrigger as
        [Hin [Hinput [Hnext [Hready [Hlookup HinSlot]]]]].
      destruct
        (HpendingDecision
           ev now completed_slot_no next_window pairs (slot_number s)
           Hin Hinput Hnext Hready Hlookup HinSlot)
        as [not_before Hout].
      exists not_before.
      exists ev.
      split.
      {
        exact Hin.
      }
      {
        rewrite <- Hslot_eq.
        exact Hout.
      }
    }
  Qed.

  (**
    Every honest validator's local ACS/median Conductor trace satisfies the
    local safety theorem surface.  The two components consumed below are
    canonical schedule outputs and the no-early local schedule cushion; the
    ACS proposal-uniqueness component remains useful for the standalone
    Conductor proof but is not needed by Chorus directly.
  *)
  Definition acs_honest_local_safety
      (cfg : @AcsConductorConfig Validator)
      (local_tr : Validator -> list (@AcsConductorEvent Validator))
      : Prop :=
    forall v,
      honest_node node_is_honest v ->
      acs_conductor_safety_property cfg (local_tr v).

  (**
    Timed wrapper obligation connecting ACS Conductor scheduling outputs to
    MCP input events.

    [acs_adapter_open_output_source] is the safety-facing direction: every
    honest observable [MOutputOpened] must come from a local Conductor
    [AcsCOutputScheduleOpen], and it must occur only after the owner's local
    clock reaches the requested [not_before] time.  Together with bounded
    clock skew and the local no-early schedule-cushion theorem, this derives
    the paper's no-early opening integrity.

    [acs_adapter_scheduled_open_fires_by] is the liveness-facing direction:
    for the finite watched set, a local schedule request is implemented by the
    actual MCP open-slot input/output event by the configured recovery lag.
    It is still an adapter obligation, but it is about the timed wrapper and
    scheduler, not about Chorus votes, certificates, MVBA decisions, or log
    finalization.
  *)
  Record AcsConductorTimedOpenAdapter
      (GST ell conductor_open_lag : nat)
      (watched_slots : list SlotT)
      (local_tr : Validator -> list (@AcsConductorEvent Validator))
      (tr : list McpEventT) : Prop := {
    acs_adapter_open_output_source :
      forall v s ev,
        honest_node node_is_honest v ->
        In ev tr ->
        mcp_event_outputs v (MOutputOpened s) ev ->
        exists acs_ev not_before,
          In acs_ev (local_tr v) /\
          acs_conductor_event_output
            (AcsCOutputScheduleOpen s not_before) acs_ev /\
          not_before <= local_clock v (te_time ev);
    acs_adapter_scheduled_open_fires_by :
      forall s v not_before,
        In s watched_slots ->
        mcp_liveness_slot_eligible network_delta GST ell s ->
        honest_node node_is_honest v ->
        acs_conductor_scheduled_in_trace (local_tr v) s not_before ->
        exists ev,
          In ev tr /\
          mcp_open_slot_input_event v s ev /\
          mcp_event_outputs v (MOutputOpened s) ev /\
          te_time ev <= slot_start network_delta s + conductor_open_lag
  }.

  Lemma mcp_paper_orchestrator_openings_scheduled_from_acs_adapter
      (cfg : @AcsConductorConfig Validator)
      (local_tr : Validator -> list (@AcsConductorEvent Validator))
      (tr : list McpEventT)
      (GST ell conductor_open_lag : nat)
      (watched_slots : list SlotT) :
    acs_mcp_config_matches cfg ->
    (forall v,
      honest_node node_is_honest v ->
      acs_conductor_schedules_canonical_slots cfg (local_tr v)) ->
    AcsConductorTimedOpenAdapter
      GST ell conductor_open_lag watched_slots local_tr tr ->
    mcp_paper_orchestrator_openings_scheduled tr.
  Proof.
    intros Hcfg Hcanonical Hadapter v t s Hhonest Hopened.
    destruct Hopened as [ev [Hin [Htime Hout]]].
    destruct
      (acs_adapter_open_output_source
         Hadapter (v:=v) s ev Hhonest Hin Hout)
      as [acs_ev [not_before [HacsIn [HacsOut _Hdue]]]].
    unfold acs_mcp_config_matches in Hcfg.
    destruct Hcfg as [Hslot_at [_Hdelta _Hepsilon]].
    pose proof
      (Hcanonical v Hhonest acs_ev s not_before HacsIn HacsOut)
      as Hscheduled.
    unfold mcp_slot_in_schedule.
    unfold slot_in_schedule in *.
    rewrite Hslot_at in Hscheduled.
    exact Hscheduled.
  Qed.

  Lemma mcp_paper_orchestrator_watched_no_early_from_acs_adapter
      (cfg : @AcsConductorConfig Validator)
      (local_tr : Validator -> list (@AcsConductorEvent Validator))
      (tr : list McpEventT)
      (GST ell conductor_open_lag : nat)
      (watched_slots : list SlotT) :
    acs_mcp_config_matches cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    (forall v,
      honest_node node_is_honest v ->
      acs_conductor_schedules_after_slot_start cfg (local_tr v)) ->
    AcsConductorTimedOpenAdapter
      GST ell conductor_open_lag watched_slots local_tr tr ->
    mcp_paper_orchestrator_watched_no_early_open
      GST ell watched_slots tr.
  Proof.
    intros Hcfg Hskew Hafter Hadapter s v ev
      Hwatched Heligible Hhonest Hin Hout.
    destruct
      (acs_adapter_open_output_source
         Hadapter (v:=v) s ev Hhonest Hin Hout)
      as [acs_ev [not_before [HacsIn [HacsOut Hdue]]]].
    pose proof
      (Hafter v Hhonest acs_ev s not_before HacsIn HacsOut)
      as Hnot_before.
    pose proof (Hskew v (te_time ev) Hhonest) as [Hfast _Hslow].
    change (local_clock v (te_time ev) <= te_time ev + clock_epsilon)
      in Hfast.
    unfold acs_mcp_config_matches in Hcfg.
    destruct Hcfg as [_Hslot_at [Hdelta Hepsilon]].
    rewrite Hdelta in Hnot_before.
    rewrite Hepsilon in Hnot_before.
    lia.
  Qed.

  Lemma mcp_paper_orchestrator_recovery_from_acs_adapter
      (local_tr : Validator -> list (@AcsConductorEvent Validator))
      (tr : list McpEventT)
      (GST ell conductor_open_lag : nat)
      (watched_slots : list SlotT) :
    acs_watched_slots_scheduled GST ell watched_slots local_tr ->
    AcsConductorTimedOpenAdapter
      GST ell conductor_open_lag watched_slots local_tr tr ->
    mcp_paper_orchestrator_recovery
      GST ell conductor_open_lag watched_slots tr.
  Proof.
    intros Hscheduled Hadapter s v Hwatched Heligible Hhonest.
    destruct
      (Hscheduled s v Hwatched Heligible Hhonest)
      as [not_before HscheduledOpen].
    exact
      (acs_adapter_scheduled_open_fires_by
         Hadapter (s:=s) (v:=v) (not_before:=not_before)
         Hwatched Heligible Hhonest
         HscheduledOpen).
  Qed.

  Lemma mcp_paper_orchestrator_safety_from_acs_adapter
      (cfg : @AcsConductorConfig Validator)
      (local_tr : Validator -> list (@AcsConductorEvent Validator))
      (tr : list McpEventT)
      (GST ell conductor_open_lag : nat)
      (watched_slots : list SlotT) :
    acs_mcp_config_matches cfg ->
    acs_honest_local_safety cfg local_tr ->
    AcsConductorTimedOpenAdapter
      GST ell conductor_open_lag watched_slots local_tr tr ->
    mcp_paper_orchestrator_prefix_agreement tr ->
    McpPaperOrchestratorSafety tr.
  Proof.
    intros Hcfg Hlocal Hadapter Hprefix.
    constructor.
    {
      eapply mcp_paper_orchestrator_openings_scheduled_from_acs_adapter.
      {
        exact Hcfg.
      }
      {
        intros v Hhonest.
        destruct (Hlocal v Hhonest) as [Hcanonical _Hrest].
        exact Hcanonical.
      }
      {
        exact Hadapter.
      }
    }
    {
      exact Hprefix.
    }
  Qed.

  Lemma mcp_paper_orchestrator_liveness_from_acs_adapter
      (cfg : @AcsConductorConfig Validator)
      (local_tr : Validator -> list (@AcsConductorEvent Validator))
      (tr : list McpEventT)
      (GST ell conductor_open_lag mvba_latency
       active_slot_bound : nat)
      (watched_slots : list SlotT) :
    acs_mcp_config_matches cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    acs_honest_local_safety cfg local_tr ->
    acs_watched_slots_scheduled GST ell watched_slots local_tr ->
    AcsConductorTimedOpenAdapter
      GST ell conductor_open_lag watched_slots local_tr tr ->
    mcp_honest_active_slot_bound
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      tr active_slot_bound ->
    mcp_paper_orchestrator_open_skip_agreement tr ->
    mcp_paper_orchestrator_prefix_resolution
      GST ell conductor_open_lag mvba_latency watched_slots tr ->
    McpPaperOrchestratorLiveness
      GST ell conductor_open_lag mvba_latency active_slot_bound
      watched_slots tr.
  Proof.
    intros Hcfg Hskew Hlocal Hscheduled Hadapter Hbounded
      Hopen_skip Hprefix_resolution.
    constructor.
    {
      eapply mcp_paper_orchestrator_openings_scheduled_from_acs_adapter.
      {
        exact Hcfg.
      }
      {
        intros v Hhonest.
        destruct (Hlocal v Hhonest) as [Hcanonical _Hrest].
        exact Hcanonical.
      }
      {
        exact Hadapter.
      }
    }
    {
      eapply mcp_paper_orchestrator_watched_no_early_from_acs_adapter.
      {
        exact Hcfg.
      }
      {
        exact Hskew.
      }
      {
        intros v Hhonest.
        destruct (Hlocal v Hhonest) as [_Hcanonical [Hafter _Hproposal]].
        exact Hafter.
      }
      {
        exact Hadapter.
      }
    }
    {
      exact Hopen_skip.
    }
    {
      exact Hbounded.
    }
    {
      eapply mcp_paper_orchestrator_recovery_from_acs_adapter.
      {
        exact Hscheduled.
      }
      {
        exact Hadapter.
      }
    }
    {
      exact Hprefix_resolution.
    }
  Qed.

  (**
    Operational variant of
    [mcp_paper_orchestrator_liveness_from_acs_adapter].  A future full timed
    Conductor wrapper can target [mcp_paper_orchestrator_lower_resolved_at_open]
    instead of the more abstract paper prefix-resolution predicate: lower slots
    are either completed by the watched-slot observation deadline or skipped by
    the watched open event itself.
  *)
  Lemma mcp_paper_orchestrator_liveness_from_acs_adapter_lower_resolved_at_open
      (cfg : @AcsConductorConfig Validator)
      (local_tr : Validator -> list (@AcsConductorEvent Validator))
      (tr : list McpEventT)
      (GST ell conductor_open_lag mvba_latency
       active_slot_bound : nat)
      (watched_slots : list SlotT) :
    acs_mcp_config_matches cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    acs_honest_local_safety cfg local_tr ->
    acs_watched_slots_scheduled GST ell watched_slots local_tr ->
    AcsConductorTimedOpenAdapter
      GST ell conductor_open_lag watched_slots local_tr tr ->
    mcp_honest_active_slot_bound
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      tr active_slot_bound ->
    mcp_paper_orchestrator_open_skip_agreement tr ->
    mcp_paper_orchestrator_lower_resolved_at_open
      GST ell conductor_open_lag mvba_latency watched_slots tr ->
    McpPaperOrchestratorLiveness
      GST ell conductor_open_lag mvba_latency active_slot_bound
      watched_slots tr.
  Proof.
    intros Hcfg Hskew Hlocal Hscheduled Hadapter Hbounded
      Hopen_skip Hlower_resolved.
    eapply mcp_paper_orchestrator_liveness_from_acs_adapter;
      try eassumption.
    eapply mcp_paper_orchestrator_prefix_resolution_from_lower_resolved_at_open.
    {
      eapply mcp_paper_orchestrator_recovery_from_acs_adapter.
      {
        exact Hscheduled.
      }
      {
        exact Hadapter.
      }
    }
    {
      exact Hlower_resolved.
    }
  Qed.

  (**
    Liveness adapter for the invariant-style prefix condition.  This is the
    form most convenient for a concrete timed wrapper proof: prove that every
    relevant open-input event resolves its lower prefix, and use the ACS
    adapter's recovery fact to pick the event needed by finite liveness.
  *)
  Lemma mcp_paper_orchestrator_liveness_from_acs_adapter_open_input_lower_resolved
      (cfg : @AcsConductorConfig Validator)
      (local_tr : Validator -> list (@AcsConductorEvent Validator))
      (tr : list McpEventT)
      (GST ell conductor_open_lag mvba_latency
       active_slot_bound : nat)
      (watched_slots : list SlotT) :
    acs_mcp_config_matches cfg ->
    @bounded_clock_skew McpTimedParamsT
      (honest_node node_is_honest) clock_epsilon ->
    acs_honest_local_safety cfg local_tr ->
    acs_watched_slots_scheduled GST ell watched_slots local_tr ->
    AcsConductorTimedOpenAdapter
      GST ell conductor_open_lag watched_slots local_tr tr ->
    mcp_honest_active_slot_bound
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      tr active_slot_bound ->
    mcp_paper_orchestrator_open_skip_agreement tr ->
    mcp_paper_orchestrator_open_input_lower_resolved
      GST ell conductor_open_lag mvba_latency watched_slots tr ->
    McpPaperOrchestratorLiveness
      GST ell conductor_open_lag mvba_latency active_slot_bound
      watched_slots tr.
  Proof.
    intros Hcfg Hskew Hlocal Hscheduled Hadapter Hbounded
      Hopen_skip Hopen_input_resolved.
    eapply mcp_paper_orchestrator_liveness_from_acs_adapter_lower_resolved_at_open;
      try eassumption.
    eapply
      mcp_paper_orchestrator_lower_resolved_at_open_from_open_input_lower_resolved.
    {
      eapply mcp_paper_orchestrator_recovery_from_acs_adapter.
      {
        exact Hscheduled.
      }
      {
        exact Hadapter.
      }
    }
    {
      exact Hopen_input_resolved.
    }
  Qed.

  (**
    Safety-side Conductor obligations.  They say honest Conductor openings are
    schedule-canonical, and that the log layer never lets one honest validator
    treat a slot number as skipped while another honest validator opens or
    completes that same slot number.
  *)
  Record McpConductorSafetyInterface
      (tr : list McpEventT) : Prop := {
    mcp_conductor_safety_openings_scheduled :
      forall v t s,
        honest_node node_is_honest v ->
        mcp_slot_opened_by_time tr t v s ->
        mcp_slot_in_schedule slot_at s;
    mcp_conductor_safety_no_open_skip_conflict :
      forall v_open v_skip t_open t_skip slot_no,
        honest_node node_is_honest v_open ->
        honest_node node_is_honest v_skip ->
        mcp_slot_number_opened_by_time tr t_open v_open slot_no ->
        mcp_slot_skipped_by_time tr t_skip v_skip slot_no ->
        False;
    mcp_conductor_safety_no_complete_skip_conflict :
      forall v_complete v_skip t_complete t_skip slot_no,
        honest_node node_is_honest v_complete ->
        honest_node node_is_honest v_skip ->
        mcp_slot_completed_by_time tr t_complete v_complete slot_no ->
        mcp_slot_skipped_by_time tr t_skip v_skip slot_no ->
        False
  }.

  (**
    Liveness-side Conductor obligations for a finite observation window.  They
    are the trace-level consequences expected from the paper's Conductor:
    bounded active slots, timely non-early opening of watched slots, consistency
    between opening and skipping, and resolution of lower slot numbers before a
    watched slot needs to be emitted in log order.
  *)
  Record McpConductorLivenessInterface
      (GST ell conductor_open_lag mvba_latency
       active_slot_bound : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) : Prop := {
    mcp_conductor_liveness_openings_scheduled :
      forall v t s,
        honest_node node_is_honest v ->
        mcp_slot_opened_by_time tr t v s ->
        mcp_slot_in_schedule slot_at s;
    mcp_conductor_liveness_bounded_active_slots :
      mcp_honest_active_slot_bound
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        tr active_slot_bound;
    mcp_conductor_liveness_opens_watched_slots :
      forall s v,
        In s watched_slots ->
        mcp_liveness_slot_eligible network_delta GST ell s ->
        honest_node node_is_honest v ->
        exists ev,
          In ev tr /\
          mcp_open_slot_input_event v s ev /\
          mcp_event_outputs v (MOutputOpened s) ev /\
          te_time ev <= slot_start network_delta s + conductor_open_lag;
    mcp_conductor_liveness_no_early_open :
      forall s v ev,
        In s watched_slots ->
        mcp_liveness_slot_eligible network_delta GST ell s ->
        honest_node node_is_honest v ->
        In ev tr ->
        mcp_event_outputs v (MOutputOpened s) ev ->
        slot_start network_delta s <= te_time ev;
    mcp_conductor_liveness_no_open_skip_conflict :
      forall v_open v_skip t_open t_skip slot_no,
        honest_node node_is_honest v_open ->
        honest_node node_is_honest v_skip ->
        mcp_slot_number_opened_by_time tr t_open v_open slot_no ->
        mcp_slot_skipped_by_time tr t_skip v_skip slot_no ->
        False;
    mcp_conductor_liveness_resolves_prefix :
      forall s v slot_no,
        In s watched_slots ->
        mcp_liveness_slot_eligible network_delta GST ell s ->
        honest_node node_is_honest v ->
        0 < slot_no ->
        slot_no < slot_number s ->
        mcp_slot_resolved_by_time
          tr
            (mcp_liveness_observation_deadline
               network_delta phase_gap conductor_open_lag mvba_latency s)
            v slot_no
  }.

  (**
    A safety-preserving embedding of one trace into another, restricted to the
    Conductor/log observations used by [McpConductorSafetyInterface].

    The intended use is composition: a small trace may be produced by a
    concrete Conductor wrapper, while the full Chorus execution contains many
    additional slot-consensus events.  To transfer the safety interface from
    the Conductor trace [source] to the larger trace [target], every target
    opening, completion, and skip observation relevant to safety must already
    be justified by the source trace.  This record deliberately does not talk
    about votes, certificates, or network packets.
  *)
  Record McpConductorSafetyTraceEmbedding
      (source target : list McpEventT) : Prop := {
    mcp_conductor_safety_embedding_opened_by_time :
      forall t v s,
        mcp_slot_opened_by_time target t v s ->
        mcp_slot_opened_by_time source t v s;
    mcp_conductor_safety_embedding_completed_by_time :
      forall t v slot_no,
        mcp_slot_completed_by_time target t v slot_no ->
        mcp_slot_completed_by_time source t v slot_no;
    mcp_conductor_safety_embedding_skipped_by_time :
      forall t v slot_no,
        mcp_slot_skipped_by_time target t v slot_no ->
        mcp_slot_skipped_by_time source t v slot_no
  }.

  Lemma mcp_conductor_safety_trace_embedding_refl
      (tr : list McpEventT) :
    McpConductorSafetyTraceEmbedding tr tr.
  Proof.
    constructor; auto.
  Qed.

  Lemma mcp_conductor_safety_interface_transfer
      (source target : list McpEventT) :
    McpConductorSafetyTraceEmbedding source target ->
    McpConductorSafetyInterface source ->
    McpConductorSafetyInterface target.
  Proof.
    intros Hembed Hsource.
    constructor.
    {
      intros v t s Hhonest Hopened.
      eapply (mcp_conductor_safety_openings_scheduled Hsource).
      {
        exact Hhonest.
      }
      {
        eapply (mcp_conductor_safety_embedding_opened_by_time Hembed);
          exact Hopened.
      }
    }
    {
      intros v_open v_skip t_open t_skip slot_no
        HopenHonest HskipHonest Hopened Hskipped.
      eapply (mcp_conductor_safety_no_open_skip_conflict Hsource).
      {
        exact HopenHonest.
      }
      {
        exact HskipHonest.
      }
      {
        destruct Hopened as [opened_s [Hslot Hopened]].
        exists opened_s.
        split.
        {
          exact Hslot.
        }
        {
          eapply (mcp_conductor_safety_embedding_opened_by_time Hembed);
            exact Hopened.
        }
      }
      {
        eapply (mcp_conductor_safety_embedding_skipped_by_time Hembed);
          exact Hskipped.
      }
    }
    {
      intros v_complete v_skip t_complete t_skip slot_no
        HcompleteHonest HskipHonest Hcompleted Hskipped.
      eapply (mcp_conductor_safety_no_complete_skip_conflict Hsource).
      {
        exact HcompleteHonest.
      }
      {
        exact HskipHonest.
      }
      {
        eapply (mcp_conductor_safety_embedding_completed_by_time Hembed);
          exact Hcompleted.
      }
      {
        eapply (mcp_conductor_safety_embedding_skipped_by_time Hembed);
          exact Hskipped.
      }
    }
  Qed.

  (**
    Liveness-preserving embedding for the Conductor observations used by
    [McpConductorLivenessInterface].

    This record is intentionally asymmetric.  Target-to-source opening and
    skip preservation let a smaller Conductor proof rule out bad observations
    in the larger trace.  Source-to-target watched-opening preservation lets a
    concrete Conductor replay supply the actual [MInputOpenSlot]/[MOutputOpened]
    events demanded by the liveness conclusion.  Prefix resolution and the
    active-slot bound are stated directly as transfer obligations because a
    larger Chorus trace may resolve lower slots by completions that do not
    occur in the small open-replay trace.
  *)
  Record McpConductorLivenessTraceEmbedding
      (GST ell conductor_open_lag mvba_latency
       active_slot_bound : nat)
      (watched_slots : list SlotT)
      (source target : list McpEventT) : Prop := {
    mcp_conductor_liveness_embedding_opened_event_to_source :
      forall v s ev,
        In ev target ->
        mcp_event_outputs v (MOutputOpened s) ev ->
        exists ev_source,
          In ev_source source /\
          mcp_event_outputs v (MOutputOpened s) ev_source /\
          te_time ev_source = te_time ev;
    mcp_conductor_liveness_embedding_opened_by_time :
      forall t v s,
        mcp_slot_opened_by_time target t v s ->
        mcp_slot_opened_by_time source t v s;
    mcp_conductor_liveness_embedding_skipped_by_time :
      forall t v slot_no,
        mcp_slot_skipped_by_time target t v slot_no ->
        mcp_slot_skipped_by_time source t v slot_no;
    mcp_conductor_liveness_embedding_watched_open_to_target :
      forall s v ev,
        In s watched_slots ->
        mcp_liveness_slot_eligible network_delta GST ell s ->
        honest_node node_is_honest v ->
        In ev source ->
        mcp_open_slot_input_event v s ev ->
        mcp_event_outputs v (MOutputOpened s) ev ->
        te_time ev <= slot_start network_delta s + conductor_open_lag ->
        exists ev_target,
          In ev_target target /\
          mcp_open_slot_input_event v s ev_target /\
          mcp_event_outputs v (MOutputOpened s) ev_target /\
          te_time ev_target <=
            slot_start network_delta s + conductor_open_lag;
    mcp_conductor_liveness_embedding_active_bound :
      mcp_honest_active_slot_bound
        (validators:=validators)
        (validators_all:=validators_all)
        (validators_nodup:=validators_nodup)
        (network_delta:=network_delta)
        (phase_gap:=phase_gap)
        (clock_epsilon:=clock_epsilon)
        target active_slot_bound;
    mcp_conductor_liveness_embedding_resolved_prefix :
      forall s v slot_no,
        In s watched_slots ->
        mcp_liveness_slot_eligible network_delta GST ell s ->
        honest_node node_is_honest v ->
        0 < slot_no ->
        slot_no < slot_number s ->
        mcp_slot_resolved_by_time
          source
            (mcp_liveness_observation_deadline
               network_delta phase_gap conductor_open_lag mvba_latency s)
            v slot_no ->
        mcp_slot_resolved_by_time
          target
            (mcp_liveness_observation_deadline
               network_delta phase_gap conductor_open_lag mvba_latency s)
            v slot_no
  }.

  Lemma mcp_conductor_liveness_trace_embedding_refl
      (GST ell conductor_open_lag mvba_latency
       active_slot_bound : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) :
    mcp_honest_active_slot_bound
      (validators:=validators)
      (validators_all:=validators_all)
      (validators_nodup:=validators_nodup)
      (network_delta:=network_delta)
      (phase_gap:=phase_gap)
      (clock_epsilon:=clock_epsilon)
      tr active_slot_bound ->
    McpConductorLivenessTraceEmbedding
      GST ell conductor_open_lag mvba_latency active_slot_bound
      watched_slots tr tr.
  Proof.
    intros Hactive.
    constructor.
    {
      intros v s ev Hin Hout.
      exists ev.
      repeat split; assumption.
    }
    {
      auto.
    }
    {
      auto.
    }
    {
      intros s v ev _Hwatched _Heligible _Hhonest
        Hin Hinput Hout Htime.
      exists ev.
      repeat split; assumption.
    }
    {
      exact Hactive.
    }
    {
      auto.
    }
  Qed.

  Lemma acs_conductor_timed_open_adapter_transfer
      (GST ell conductor_open_lag mvba_latency
       active_slot_bound : nat)
      (watched_slots : list SlotT)
      (local_tr : Validator -> list (@AcsConductorEvent Validator))
      (source target : list McpEventT) :
    McpConductorLivenessTraceEmbedding
      GST ell conductor_open_lag mvba_latency active_slot_bound
      watched_slots source target ->
    AcsConductorTimedOpenAdapter
      GST ell conductor_open_lag watched_slots local_tr source ->
    AcsConductorTimedOpenAdapter
      GST ell conductor_open_lag watched_slots local_tr target.
  Proof.
    intros Hembed Hadapter.
    constructor.
    {
      intros v s ev Hhonest HinTarget HopenedTarget.
      destruct
        (mcp_conductor_liveness_embedding_opened_event_to_source
           Hembed v s ev HinTarget HopenedTarget)
        as [ev_source [HinSource [HopenedSource Htime]]].
      destruct
        (acs_adapter_open_output_source
           Hadapter (v:=v) s ev_source
           Hhonest HinSource HopenedSource)
        as [acs_ev [not_before [HacsIn [HacsOut Hdue]]]].
      exists acs_ev, not_before.
      split.
      {
        exact HacsIn.
      }
      split.
      {
        exact HacsOut.
      }
      {
        rewrite <- Htime.
        exact Hdue.
      }
    }
    {
      intros s v not_before Hwatched Heligible Hhonest Hscheduled.
      destruct
        (acs_adapter_scheduled_open_fires_by
           Hadapter (s:=s) (v:=v) (not_before:=not_before)
           Hwatched Heligible Hhonest Hscheduled)
        as [ev_source [HinSource [Hinput [Hopened Htime]]]].
      eapply (mcp_conductor_liveness_embedding_watched_open_to_target Hembed);
        eauto.
    }
  Qed.

  Lemma mcp_conductor_liveness_interface_transfer
      (GST ell conductor_open_lag mvba_latency
       active_slot_bound : nat)
      (watched_slots : list SlotT)
      (source target : list McpEventT) :
    McpConductorLivenessTraceEmbedding
      GST ell conductor_open_lag mvba_latency active_slot_bound
      watched_slots source target ->
    McpConductorLivenessInterface
      GST ell conductor_open_lag mvba_latency active_slot_bound
      watched_slots source ->
    McpConductorLivenessInterface
      GST ell conductor_open_lag mvba_latency active_slot_bound
      watched_slots target.
  Proof.
    intros Hembed Hsource.
    constructor.
    {
      intros v t s Hhonest Hopened.
      eapply (mcp_conductor_liveness_openings_scheduled Hsource).
      {
        exact Hhonest.
      }
      {
        eapply (mcp_conductor_liveness_embedding_opened_by_time Hembed);
          exact Hopened.
      }
    }
    {
      exact
        (mcp_conductor_liveness_embedding_active_bound Hembed).
    }
    {
      intros s v Hwatched Heligible Hhonest.
      destruct
        (mcp_conductor_liveness_opens_watched_slots
           Hsource Hwatched Heligible Hhonest)
        as [ev [Hin [Hinput [Hopened Htime]]]].
      eapply (mcp_conductor_liveness_embedding_watched_open_to_target Hembed);
        eauto.
    }
    {
      intros s v ev Hwatched Heligible Hhonest Hin Hopened.
      destruct
        (mcp_conductor_liveness_embedding_opened_event_to_source
           Hembed v s ev Hin Hopened)
        as [ev_source [Hin_source [Hopened_source Htime]]].
      rewrite <- Htime.
      eapply (mcp_conductor_liveness_no_early_open Hsource);
        eauto.
    }
    {
      intros v_open v_skip t_open t_skip slot_no
        HopenHonest HskipHonest Hopened Hskipped.
      eapply (mcp_conductor_liveness_no_open_skip_conflict Hsource).
      {
        exact HopenHonest.
      }
      {
        exact HskipHonest.
      }
      {
        destruct Hopened as [opened_s [Hslot Hopened]].
        exists opened_s.
        split.
        {
          exact Hslot.
        }
        {
          eapply (mcp_conductor_liveness_embedding_opened_by_time Hembed);
            exact Hopened.
        }
      }
      {
        eapply (mcp_conductor_liveness_embedding_skipped_by_time Hembed);
          exact Hskipped.
      }
    }
    {
      intros s v slot_no Hwatched Heligible Hhonest Hpositive Hlower.
      eapply (mcp_conductor_liveness_embedding_resolved_prefix Hembed); eauto.
      eapply (mcp_conductor_liveness_resolves_prefix Hsource); eauto.
    }
  Qed.

  (**
    Combined transfer for the remaining Conductor-to-Chorus composition
    boundary.  A concrete Conductor wrapper can prove the two trace-embedding
    records from its small replay trace into a larger Chorus trace; this lemma
    then transfers both Conductor interfaces consumed by the public MCP
    safety/liveness environments.  It deliberately says nothing about Chorus
    votes, certificates, MVBA callbacks, or network delivery: those remain in
    the module/network environments below.
  *)
  Lemma mcp_conductor_interfaces_transfer
      (GST ell conductor_open_lag mvba_latency
       active_slot_bound : nat)
      (watched_slots : list SlotT)
      (source target : list McpEventT) :
    McpConductorSafetyTraceEmbedding source target ->
    McpConductorLivenessTraceEmbedding
      GST ell conductor_open_lag mvba_latency active_slot_bound
      watched_slots source target ->
    McpConductorSafetyInterface source ->
    McpConductorLivenessInterface
      GST ell conductor_open_lag mvba_latency active_slot_bound
      watched_slots source ->
    McpConductorSafetyInterface target /\
    McpConductorLivenessInterface
      GST ell conductor_open_lag mvba_latency active_slot_bound
      watched_slots target.
  Proof.
    intros HsafetyEmbed HlivenessEmbed Hsafety Hliveness.
    split.
    {
      eapply mcp_conductor_safety_interface_transfer; eauto.
    }
    {
      eapply mcp_conductor_liveness_interface_transfer; eauto.
    }
  Qed.

  (**
    Safety assumptions owned by the Chorus modules rather than by the
    Conductor/log layer.  Combining this record with a proved
    [McpConductorSafetyInterface] reconstructs the existing
    [McpSafetyEnvironment] consumed by the public safety theorem.
  *)
  Record McpSafetyModuleEnvironment : Prop := {
    mcp_safety_module_slot_schedule :
      McpSlotScheduleEnvironment validators network_delta slot_at;
    mcp_safety_module_fast_commit_certificate_scheduled :
      forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        mcp_slot_in_schedule slot_at s;
    mcp_safety_module_fallback_commit_certificate_scheduled :
      forall s entries cert,
        fallback_commit_certificate_valid
          validators sign_fallback_entry sign_commit_entries
          s entries cert = true ->
        mcp_slot_in_schedule slot_at s;
    mcp_safety_module_mvba_certificate_scheduled :
      forall mb cert,
        valid_mvba_certificate mb cert = true ->
        mcp_slot_in_schedule slot_at (metablock_slot mb);
    mcp_safety_module_fast_commit_certificate_agreement :
      forall s entries entries' cert cert',
        valid_fast_commit_certificate s entries cert = true ->
        valid_fast_commit_certificate s entries' cert' = true ->
        entries = entries';
    mcp_safety_module_fallback_commit_certificate_agreement :
      forall s entries entries' cert cert',
        fallback_commit_certificate_valid
          validators sign_fallback_entry sign_commit_entries
          s entries cert = true ->
        fallback_commit_certificate_valid
          validators sign_fallback_entry sign_commit_entries
          s entries' cert' = true ->
        entries = entries';
    mcp_safety_module_mvba_certificate_agreement :
      forall mb mb' cert cert',
        valid_mvba_certificate mb cert = true ->
        valid_mvba_certificate mb' cert' = true ->
        metablock_slot mb = metablock_slot mb' ->
        metablock_entries mb = metablock_entries mb';
    mcp_safety_module_fast_mvba_certificate_agreement :
      forall s entries cert mb mvba_cert,
        valid_fast_commit_certificate s entries cert = true ->
        valid_mvba_certificate mb mvba_cert = true ->
        metablock_slot mb = s ->
        entries = metablock_entries mb;
    mcp_safety_module_fast_fallback_commit_certificate_agreement :
      forall s entries fast_cert fallback_entries fallback_cert,
        valid_fast_commit_certificate s entries fast_cert = true ->
        fallback_commit_certificate_valid
          validators sign_fallback_entry sign_commit_entries
          s fallback_entries fallback_cert = true ->
        entries = fallback_entries;
    mcp_safety_module_fallback_mvba_certificate_agreement :
      forall s entries cert mb mvba_cert,
        fallback_commit_certificate_valid
          validators sign_fallback_entry sign_commit_entries
          s entries cert = true ->
        valid_mvba_certificate mb mvba_cert = true ->
        metablock_slot mb = s ->
        entries = metablock_entries mb;
    mcp_safety_module_recover_proposals_slot :
      forall s entries,
        pv_slot (recover_proposals s entries) = s;
    mcp_safety_module_recover_proposals_wf :
      forall s entries,
        proposal_vector_wf (recover_proposals s entries)
  }.

  Lemma mcp_safety_environment_from_module_and_conductor
      (tr : list McpEventT) :
    McpSafetyModuleEnvironment ->
    McpConductorSafetyInterface tr ->
    @McpSafetyEnvironment
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ByzantineData
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon slot_at
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock tr.
  Proof.
    intros Hmodule Hconductor.
    refine {|
      mcp_safety_slot_schedule :=
        mcp_safety_module_slot_schedule Hmodule;
      mcp_fast_commit_certificate_scheduled :=
        mcp_safety_module_fast_commit_certificate_scheduled Hmodule;
      mcp_fallback_commit_certificate_scheduled :=
        mcp_safety_module_fallback_commit_certificate_scheduled Hmodule;
      mcp_mvba_certificate_scheduled :=
        mcp_safety_module_mvba_certificate_scheduled Hmodule;
      mcp_conductor_honest_openings_scheduled :=
        mcp_conductor_safety_openings_scheduled Hconductor;
      mcp_conductor_no_honest_open_skip_conflict :=
        mcp_conductor_safety_no_open_skip_conflict Hconductor;
      mcp_conductor_no_honest_complete_skip_conflict :=
        mcp_conductor_safety_no_complete_skip_conflict Hconductor;
      mcp_fast_commit_certificate_agreement :=
        mcp_safety_module_fast_commit_certificate_agreement Hmodule;
      mcp_fallback_commit_certificate_agreement :=
        mcp_safety_module_fallback_commit_certificate_agreement Hmodule;
      mcp_mvba_certificate_agreement :=
        mcp_safety_module_mvba_certificate_agreement Hmodule;
      mcp_fast_mvba_certificate_agreement :=
        mcp_safety_module_fast_mvba_certificate_agreement Hmodule;
      mcp_fast_fallback_commit_certificate_agreement :=
        mcp_safety_module_fast_fallback_commit_certificate_agreement Hmodule;
      mcp_fallback_mvba_certificate_agreement :=
        mcp_safety_module_fallback_mvba_certificate_agreement Hmodule;
      mcp_recover_proposals_slot :=
        mcp_safety_module_recover_proposals_slot Hmodule;
      mcp_recover_proposals_wf :=
        mcp_safety_module_recover_proposals_wf Hmodule
    |}.
  Qed.

  (**
    Liveness assumptions owned by Chorus modules, the generic network/timer
    environment, DA, crypto, aggregation, and MVBA.  The Conductor-specific
    opening, no-early, active-slot, open/skip, and prefix-resolution facts are
    intentionally absent; [mcp_liveness_environment_from_module_and_conductor]
    fills those fields from [McpConductorLivenessInterface].
  *)
  Record McpLivenessModuleEnvironment
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT) : Prop := {
    mcp_liveness_module_slot_schedule :
      McpSlotScheduleEnvironment validators network_delta slot_at;
    mcp_liveness_module_watched_slots_scheduled :
      forall s,
        In s watched_slots ->
        mcp_slot_in_schedule slot_at s;
    mcp_liveness_module_watched_slots_have_proposers :
      forall s,
        In s watched_slots ->
        exists proposer,
          In proposer (slot_proposers s);
    mcp_liveness_module_fast_commit_certificate_scheduled :
      forall s entries cert,
        valid_fast_commit_certificate s entries cert = true ->
        mcp_slot_in_schedule slot_at s;
    mcp_liveness_module_fallback_commit_certificate_scheduled :
      forall s entries cert,
        fallback_commit_certificate_valid
          validators sign_fallback_entry sign_commit_entries
          s entries cert = true ->
        mcp_slot_in_schedule slot_at s;
    mcp_liveness_module_mvba_certificate_scheduled :
      forall mb cert,
        valid_mvba_certificate mb cert = true ->
        mcp_slot_in_schedule slot_at (metablock_slot mb);
    mcp_liveness_module_mvba_latency_lower :
      2 * network_delta <= mvba_latency;
    mcp_liveness_module_phase_gap_sufficient :
      network_delta +
      mcp_timer_reaction_lag clock_epsilon timer_lag <= phase_gap;
    mcp_liveness_module_open_lag_within_phase :
      conductor_open_lag +
      mcp_timer_reaction_lag clock_epsilon timer_lag <= phase_gap;
    mcp_liveness_module_open_lag_within_network_delta :
      conductor_open_lag <= network_delta;
    mcp_liveness_module_clock_skew_within_gst_grace :
      clock_epsilon <= ell + network_delta;
    mcp_liveness_module_fast_clock_votes_after_open :
      conductor_open_lag + clock_epsilon <= network_delta;
    mcp_liveness_module_honest_quorum :
      mcp_honest_quorum validators node_is_honest;
    mcp_liveness_module_honest_votes_verify :
      forall v s slot_state,
        honest_node node_is_honest v ->
        valid_vote_message v
          (vote_message_for decrypt_share sign_entry v s slot_state) = true;
    mcp_liveness_module_honest_commit_votes_verify :
      forall v s entries,
        honest_node node_is_honest v ->
        valid_commit_vote v
          (mkCommitVoteRecord
             s v entries (sign_commit_entries v s entries)) = true;
    mcp_liveness_module_honest_fallback_votes_verify :
      forall v s slot_state,
        honest_node node_is_honest v ->
        valid_fallback_vote v
          (@fallback_vote_for
             Validator Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ validators
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             fallback_decoded_root sign_fallback_entry sign_fallback_slot
             v s slot_state) = true;
    mcp_liveness_module_fast_commit_aggregation_complete :
      forall s entries votes,
        mcp_contains_commit_quorum_for_entries
          validators valid_commit_vote s entries votes ->
        exists cert,
          try_fast_commit_certificate s entries votes = Some cert /\
          valid_fast_commit_certificate s entries cert = true;
    mcp_liveness_module_fast_metablock_agreement :
      forall mb mb',
        valid_fast_metablock mb = true ->
        valid_fast_metablock mb' = true ->
        metablock_slot mb = metablock_slot mb' ->
        metablock_entries mb = metablock_entries mb';
    mcp_liveness_module_fast_metablock_mvba_valid :
      forall mb,
        valid_fast_metablock mb = true ->
        valid_mvba_input mb = true;
    mcp_liveness_module_valid_fast_metablock_fast_qc_shape :
      forall s mb,
        valid_fast_metablock mb = true ->
        metablock_slot mb = s ->
        mcp_fast_metablock_fast_qc_shape
          validators s mb;
    mcp_liveness_module_valid_fast_metablock_merge_usable :
      forall s mb evidence,
        valid_fast_metablock mb = true ->
        metablock_slot mb = s ->
        exists reconstructed,
          fast_metablock_from_evidence s
            (merge_evidence s (metablock_evidence mb) evidence) =
              Some reconstructed /\
          valid_fast_metablock reconstructed = true;
    mcp_liveness_module_fallback_aggregation_harvests :
      forall s votes,
        mcp_contains_fallback_quorum_for_slot
          validators valid_fallback_vote s votes ->
        try_fallback_metablock s votes =
          Some
            (fallback_metablock_from_votes
               validators sign_proposal_root sign_entry
               sign_fallback_entry sign_fallback_slot s votes);
    mcp_liveness_module_fallback_harvested_mvba_valid :
      forall s votes,
        mcp_contains_fallback_quorum_for_slot
          validators valid_fallback_vote s votes ->
        valid_mvba_input
          (fallback_metablock_from_votes
             validators sign_proposal_root sign_entry
             sign_fallback_entry sign_fallback_slot s votes) = true;
    mcp_liveness_module_trace_reaches_deadline :
      forall s,
        In s watched_slots ->
        mcp_liveness_slot_eligible network_delta GST ell s ->
        mcp_liveness_observation_deadline
          network_delta phase_gap conductor_open_lag mvba_latency s <=
        tn_time net;
    mcp_liveness_module_startup_deadline_positive :
      0 < GST + ell;
    mcp_liveness_module_honest_startup :
      @startup_by McpTimedParamsT
        (honest_node node_is_honest) (fun _ => GST + ell) tr;
    mcp_liveness_module_timer_clock :
      McpLocalTimerClockEnvironment
        timer_lag watched_slots tr (tn_time net);
    mcp_liveness_module_queue_capacity_bound :
      mcp_liveness_sender_packet_budget
        validators active_slot_bound * (network_delta + 1) <
      queue_capacity;
    mcp_liveness_module_reliable_delivery :
      @same_contents_reliable_delivery_across_gst McpTimedParamsT
        GST network_delta
        (fun p =>
          mcp_reliable_packet_inst p /\
          In (mcp_message_slot (tp_body p)) watched_slots)
        tr (tn_time net);
    mcp_liveness_module_external_input_sigs_safe :
      mcp_trace_external_input_sigs_safe
        (node_is_honest:=node_is_honest) tr;
    mcp_liveness_module_fallback_decoded_sigs_safe :
      mcp_trace_fallback_decoded_sigs_safe tr;
    mcp_liveness_module_da_recovery_available :
      forall s entries,
        pv_slot (recover_proposals s entries) = s;
    mcp_liveness_module_da_recovery_wf :
      forall s entries,
        proposal_vector_wf (recover_proposals s entries);
    mcp_liveness_module_mvba_decisions :
      forall s t deadline,
        In s watched_slots ->
        mcp_liveness_slot_eligible network_delta GST ell s ->
        mcp_mvba_honest_participant_by_time tr t s ->
        mcp_mvba_all_participating_honest_proposed_by_time tr t s ->
        Nat.max t GST + mvba_latency <= deadline ->
        exists mb,
          mcp_mvba_common_decision_between
            tr t (Nat.max t GST) deadline s mb
  }.

  Lemma mcp_liveness_environment_from_module_and_conductor
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT) :
    McpLivenessModuleEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    McpConductorLivenessInterface
      GST ell conductor_open_lag mvba_latency active_slot_bound
      watched_slots tr ->
    @McpLivenessEnvironment
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ByzantineData
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon slot_at
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock
      GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net.
  Proof.
    intros Hmodule Hconductor.
    refine {|
      mcp_liveness_slot_schedule :=
        mcp_liveness_module_slot_schedule Hmodule;
      mcp_liveness_watched_slots_scheduled :=
        mcp_liveness_module_watched_slots_scheduled Hmodule;
      mcp_liveness_watched_slots_have_proposers :=
        mcp_liveness_module_watched_slots_have_proposers Hmodule;
      mcp_liveness_conductor_honest_openings_scheduled :=
        mcp_conductor_liveness_openings_scheduled Hconductor;
      mcp_liveness_fast_commit_certificate_scheduled :=
        mcp_liveness_module_fast_commit_certificate_scheduled Hmodule;
      mcp_liveness_fallback_commit_certificate_scheduled :=
        mcp_liveness_module_fallback_commit_certificate_scheduled Hmodule;
      mcp_liveness_mvba_certificate_scheduled :=
        mcp_liveness_module_mvba_certificate_scheduled Hmodule;
      mcp_liveness_mvba_latency_lower :=
        mcp_liveness_module_mvba_latency_lower Hmodule;
      mcp_liveness_phase_gap_sufficient :=
        mcp_liveness_module_phase_gap_sufficient Hmodule;
      mcp_liveness_open_lag_within_phase :=
        mcp_liveness_module_open_lag_within_phase Hmodule;
      mcp_liveness_open_lag_within_network_delta :=
        mcp_liveness_module_open_lag_within_network_delta Hmodule;
      mcp_liveness_clock_skew_within_gst_grace :=
        mcp_liveness_module_clock_skew_within_gst_grace Hmodule;
      mcp_liveness_fast_clock_votes_after_open :=
        mcp_liveness_module_fast_clock_votes_after_open Hmodule;
      mcp_liveness_honest_quorum :=
        mcp_liveness_module_honest_quorum Hmodule;
      mcp_liveness_honest_votes_verify :=
        mcp_liveness_module_honest_votes_verify Hmodule;
      mcp_liveness_honest_commit_votes_verify :=
        mcp_liveness_module_honest_commit_votes_verify Hmodule;
      mcp_liveness_honest_fallback_votes_verify :=
        mcp_liveness_module_honest_fallback_votes_verify Hmodule;
      mcp_liveness_fast_commit_aggregation_complete :=
        mcp_liveness_module_fast_commit_aggregation_complete Hmodule;
      mcp_liveness_fast_metablock_agreement :=
        mcp_liveness_module_fast_metablock_agreement Hmodule;
      mcp_liveness_fast_metablock_mvba_valid :=
        mcp_liveness_module_fast_metablock_mvba_valid Hmodule;
      mcp_liveness_valid_fast_metablock_fast_qc_shape :=
        mcp_liveness_module_valid_fast_metablock_fast_qc_shape Hmodule;
      mcp_liveness_valid_fast_metablock_merge_usable :=
        mcp_liveness_module_valid_fast_metablock_merge_usable Hmodule;
      mcp_liveness_fallback_aggregation_harvests :=
        mcp_liveness_module_fallback_aggregation_harvests Hmodule;
      mcp_liveness_fallback_harvested_mvba_valid :=
        mcp_liveness_module_fallback_harvested_mvba_valid Hmodule;
      mcp_liveness_trace_reaches_deadline :=
        mcp_liveness_module_trace_reaches_deadline Hmodule;
      mcp_liveness_startup_deadline_positive :=
        mcp_liveness_module_startup_deadline_positive Hmodule;
      mcp_liveness_honest_startup :=
        mcp_liveness_module_honest_startup Hmodule;
      mcp_liveness_timer_clock :=
        mcp_liveness_module_timer_clock Hmodule;
      mcp_liveness_conductor_bounded_active_slots :=
        mcp_conductor_liveness_bounded_active_slots Hconductor;
      mcp_liveness_queue_capacity_bound :=
        mcp_liveness_module_queue_capacity_bound Hmodule;
      mcp_liveness_reliable_delivery :=
        mcp_liveness_module_reliable_delivery Hmodule;
      mcp_liveness_external_input_sigs_safe :=
        mcp_liveness_module_external_input_sigs_safe Hmodule;
      mcp_liveness_fallback_decoded_sigs_safe :=
        mcp_liveness_module_fallback_decoded_sigs_safe Hmodule;
      mcp_liveness_conductor_opens_watched_slots :=
        mcp_conductor_liveness_opens_watched_slots Hconductor;
      mcp_liveness_conductor_no_early_open :=
        mcp_conductor_liveness_no_early_open Hconductor;
      mcp_liveness_conductor_no_honest_open_skip_conflict :=
        mcp_conductor_liveness_no_open_skip_conflict Hconductor;
      mcp_liveness_conductor_resolves_prefix :=
        mcp_conductor_liveness_resolves_prefix Hconductor;
      mcp_liveness_da_recovery_available :=
        mcp_liveness_module_da_recovery_available Hmodule;
      mcp_liveness_da_recovery_wf :=
        mcp_liveness_module_da_recovery_wf Hmodule;
      mcp_liveness_mvba_decisions :=
        mcp_liveness_module_mvba_decisions Hmodule
    |}.
  Qed.

  Lemma mcp_conductor_safety_interface_from_paper_orchestrator_safety
      (tr : list McpEventT) :
    McpPaperOrchestratorSafety tr ->
    McpConductorSafetyInterface tr.
  Proof.
    intros Horch.
    destruct Horch as [Hscheduled Hprefix].
    constructor.
    {
      intros v t s Hhonest Hopened.
      exact (Hscheduled v t s Hhonest Hopened).
    }
    {
      intros v_open v_skip t_open t_skip slot_no
        HopenHonest HskipHonest Hopened Hskipped.
      exact
        (Hprefix
           v_open v_skip t_open t_skip slot_no
           HopenHonest HskipHonest (or_introl Hopened) Hskipped).
    }
    {
      intros v_complete v_skip t_complete t_skip slot_no
        HcompleteHonest HskipHonest Hcompleted Hskipped.
      exact
        (Hprefix
           v_complete v_skip t_complete t_skip slot_no
           HcompleteHonest HskipHonest (or_intror Hcompleted) Hskipped).
    }
  Qed.

  Lemma mcp_conductor_liveness_interface_from_paper_orchestrator_liveness
      (GST ell conductor_open_lag mvba_latency active_slot_bound : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) :
    McpPaperOrchestratorLiveness
      GST ell conductor_open_lag mvba_latency active_slot_bound
      watched_slots tr ->
    McpConductorLivenessInterface
      GST ell conductor_open_lag mvba_latency active_slot_bound
      watched_slots tr.
  Proof.
    intros Horch.
    destruct Horch as
      [Hscheduled Hno_early Hopen_skip Hbounded Hrecovery
       Hprefix_resolution].
    constructor.
    {
      intros v t s Hhonest Hopened.
      exact (Hscheduled v t s Hhonest Hopened).
    }
    {
      exact Hbounded.
    }
    {
      intros s v Hwatched Heligible Hhonest.
      exact (Hrecovery s v Hwatched Heligible Hhonest).
    }
    {
      intros s v ev Hwatched Heligible Hhonest Hin Hopened.
      exact
        (Hno_early s v ev Hwatched Heligible Hhonest Hin Hopened).
    }
    {
      intros v_open v_skip t_open t_skip slot_no
        HopenHonest HskipHonest Hopened Hskipped.
      exact
        (Hopen_skip
           v_open v_skip t_open t_skip slot_no
           HopenHonest HskipHonest Hopened Hskipped).
    }
    {
      intros s v slot_no Hwatched Heligible Hhonest Hpositive Hlower.
      exact
        (Hprefix_resolution
           s v slot_no Hwatched Heligible Hhonest Hpositive Hlower).
    }
  Qed.

  Lemma mcp_paper_orchestrator_safety_from_safety_environment
      (tr : list McpEventT) :
    @McpSafetyEnvironment
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ByzantineData
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon slot_at
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock tr ->
    McpPaperOrchestratorSafety tr.
  Proof.
    intros Henv.
    constructor.
    {
      intros v t s Hhonest Hopened.
      exact
        (mcp_conductor_honest_openings_scheduled
           (tr:=tr) Henv Hhonest Hopened).
    }
    {
      intros v_resolved v_skip t_resolved t_skip slot_no
        HresolvedHonest HskipHonest Hresolved Hskipped.
      destruct Hresolved as [Hopened | Hcompleted].
      {
        exact
          (mcp_conductor_no_honest_open_skip_conflict
             (tr:=tr) Henv
             HresolvedHonest HskipHonest Hopened Hskipped).
      }
      {
        exact
          (mcp_conductor_no_honest_complete_skip_conflict
             (tr:=tr) Henv
             HresolvedHonest HskipHonest Hcompleted Hskipped).
      }
    }
  Qed.

  Lemma mcp_paper_orchestrator_liveness_from_liveness_environment
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT) :
    @McpLivenessEnvironment
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ByzantineData
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon slot_at
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock
      GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    McpPaperOrchestratorLiveness
      GST ell conductor_open_lag mvba_latency active_slot_bound
      watched_slots tr.
  Proof.
    intros Henv.
    constructor.
    {
      intros v t s Hhonest Hopened.
      exact
        (mcp_liveness_conductor_honest_openings_scheduled
           (tr:=tr) (net:=net) Henv Hhonest Hopened).
    }
    {
      intros s v ev Hwatched Heligible Hhonest Hin Hopened.
      exact
        (mcp_liveness_conductor_no_early_open
           (tr:=tr) (net:=net) Henv
           ev Hwatched Heligible Hhonest Hin Hopened).
    }
    {
      intros v_open v_skip t_open t_skip slot_no
        HopenHonest HskipHonest Hopened Hskipped.
      exact
        (mcp_liveness_conductor_no_honest_open_skip_conflict
           (tr:=tr) (net:=net) Henv
           HopenHonest HskipHonest Hopened Hskipped).
    }
    {
      exact
        (mcp_liveness_conductor_bounded_active_slots
           (tr:=tr) (net:=net) Henv).
    }
    {
      intros s v Hwatched Heligible Hhonest.
      exact
        (mcp_liveness_conductor_opens_watched_slots
           (tr:=tr) (net:=net) Henv Hwatched Heligible Hhonest).
    }
    {
      intros s v slot_no Hwatched Heligible Hhonest Hpositive Hlower.
      exact
        (mcp_liveness_conductor_resolves_prefix
           (tr:=tr) (net:=net) Henv
           Hwatched Heligible Hhonest Hpositive Hlower).
    }
  Qed.

  Lemma mcp_conductor_safety_interface_from_safety_environment
      (tr : list McpEventT) :
    @McpSafetyEnvironment
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ByzantineData
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon slot_at
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock tr ->
    McpConductorSafetyInterface tr.
  Proof.
    intros Henv.
    apply mcp_conductor_safety_interface_from_paper_orchestrator_safety.
    exact (mcp_paper_orchestrator_safety_from_safety_environment Henv).
  Qed.

  Lemma mcp_conductor_liveness_interface_from_liveness_environment
      (GST ell conductor_open_lag timer_lag mvba_latency
       active_slot_bound queue_capacity : nat)
      (watched_slots : list SlotT)
      (tr : list McpEventT) (net : McpNetworkT) :
    @McpLivenessEnvironment
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ByzantineData
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon slot_at
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock
      GST ell conductor_open_lag timer_lag mvba_latency
      active_slot_bound queue_capacity watched_slots tr net ->
    McpConductorLivenessInterface
      GST ell conductor_open_lag mvba_latency active_slot_bound
      watched_slots tr.
  Proof.
    intros Henv.
    apply mcp_conductor_liveness_interface_from_paper_orchestrator_liveness.
    exact
      (mcp_paper_orchestrator_liveness_from_liveness_environment Henv).
  Qed.
End McpConductorInterface.
