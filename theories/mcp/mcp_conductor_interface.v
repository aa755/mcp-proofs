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

From Stdlib Require Import List.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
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

  (**
    Paper-style integrity slice for orchestrator openings.

    The paper's orchestrator integrity includes more than this definition:
    each correct validator acts on a slot at most once.  The Chorus proof only
    needs the two parts below: honest openings use the public slot schedule,
    and they do not happen before the slot's starting time.  Keeping this
    slice named after the paper property makes the remaining Conductor
    composition boundary explicit without forcing the current Chorus proofs to
    consume unused clauses.
  *)
  Definition mcp_paper_orchestrator_open_integrity
      (tr : list McpEventT) : Prop :=
    forall v t s,
      honest_node node_is_honest v ->
      mcp_slot_opened_by_time tr t v s ->
      mcp_slot_in_schedule slot_at s /\
      slot_start network_delta s <= t.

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
    Paper-named safety slice of the orchestrator properties needed by Chorus.
    It packages the integrity and prefix-agreement facts above.  The standalone
    ACS/median Conductor proof currently proves local schedule properties; the
    future distributed/timed wrapper should establish this record over actual
    MCP traces.
  *)
  Record McpPaperOrchestratorSafety
      (tr : list McpEventT) : Prop := {
    mcp_paper_orchestrator_safety_open_integrity :
      mcp_paper_orchestrator_open_integrity tr;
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
    mcp_paper_orchestrator_liveness_open_integrity :
      mcp_paper_orchestrator_open_integrity tr;
    mcp_paper_orchestrator_liveness_prefix_agreement :
      mcp_paper_orchestrator_prefix_agreement tr;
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

  Lemma mcp_conductor_safety_interface_from_paper_orchestrator_safety
      (tr : list McpEventT) :
    McpPaperOrchestratorSafety tr ->
    McpConductorSafetyInterface tr.
  Proof.
    intros Horch.
    destruct Horch as [Hintegrity Hprefix].
    constructor.
    {
      intros v t s Hhonest Hopened.
      destruct (Hintegrity v t s Hhonest Hopened) as [Hscheduled _].
      exact Hscheduled.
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
      [Hintegrity Hprefix Hbounded Hrecovery Hprefix_resolution].
    constructor.
    {
      intros v t s Hhonest Hopened.
      destruct (Hintegrity v t s Hhonest Hopened) as [Hscheduled _].
      exact Hscheduled.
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
      destruct (Hintegrity v (te_time ev) s Hhonest) as [_ Hnot_early].
      {
        exists ev.
        repeat split; auto.
      }
      exact Hnot_early.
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
      intros s v slot_no Hwatched Heligible Hhonest Hpositive Hlower.
      exact
        (Hprefix_resolution
           s v slot_no Hwatched Heligible Hhonest Hpositive Hlower).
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
    constructor.
    {
      intros v t s Hhonest Hopened.
      exact
        (mcp_conductor_honest_openings_scheduled
           (tr:=tr) Henv Hhonest Hopened).
    }
    {
      intros v_open v_skip t_open t_skip slot_no
        HopenHonest HskipHonest Hopened Hskipped.
      exact
        (mcp_conductor_no_honest_open_skip_conflict
           (tr:=tr) Henv HopenHonest HskipHonest Hopened Hskipped).
    }
    {
      intros v_complete v_skip t_complete t_skip slot_no
        HcompleteHonest HskipHonest Hcompleted Hskipped.
      exact
        (mcp_conductor_no_honest_complete_skip_conflict
           (tr:=tr) Henv HcompleteHonest HskipHonest Hcompleted Hskipped).
    }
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
    constructor.
    {
      intros v t s Hhonest Hopened.
      exact
        (mcp_liveness_conductor_honest_openings_scheduled
           (tr:=tr) (net:=net) Henv Hhonest Hopened).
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
      intros s v slot_no Hwatched Heligible Hhonest Hpositive Hlower.
      exact
        (mcp_liveness_conductor_resolves_prefix
           (tr:=tr) (net:=net) Henv
           Hwatched Heligible Hhonest Hpositive Hlower).
    }
  Qed.
End McpConductorInterface.
