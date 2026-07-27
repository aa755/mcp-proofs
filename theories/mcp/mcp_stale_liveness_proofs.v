(**
  Completion of stale one-shot Chorus slots.

  The ordinary Chorus liveness theorem schedules every phase before its public
  deadline.  Conductor recovery must also complete slots opened before GST
  whose timers may have fired while packets were delayed.  The executable
  receive handlers re-run [slot_phase_step], so the last delivered fast block
  or quorum-forming fallback vote can invoke MVBA after synchrony begins.

  This file derives that stale-slot progress from the reactive one-shot
  transport lemmas.  It adds no protocol behavior and assumes no vote,
  certificate, MVBA-proposal, or completion event.
*)

From Stdlib Require Import Arith Classical Lia List.
From stdpp Require Import base.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_liveness_proofs.
Require Import monad.proofs.consensus.mcp.mcp_reactive_liveness_proofs.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpStaleLivenessProofs.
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

  Let SlotT : Type := Slot Validator.
  Let ProposalT : Type := Proposal Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Share Sig.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let CommitVoteRecordT : Type :=
    @CommitVoteRecord Validator Root Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let McpInputT : Type :=
    @McpInput Validator Payload Root Sig MvbaCert.
  Let McpTimerT : Type := @McpTimer Validator.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert.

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
    SlotT -> list EntryT -> @ProposalVector Validator Payload.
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
  Variable byzantine_init : Validator -> ByzantineData.
  Variable byzantine_net_handler :
    Validator -> Validator -> McpMessageT -> ByzantineData ->
    list McpOutputT * ByzantineData * list (Validator * McpMessageT).
  Variable byzantine_input_handler :
    Validator -> McpInputT -> ByzantineData ->
    list McpOutputT * ByzantineData * list (Validator * McpMessageT).
  Variable byzantine_startup_handler :
    Validator -> ByzantineData ->
    list McpOutputT * ByzantineData * list (Validator * McpMessageT) *
      list (timer_command McpTimerT).
  Variable byzantine_timer_handler :
    Validator -> McpTimerT -> ByzantineData ->
    list McpOutputT * ByzantineData * list (Validator * McpMessageT) *
      list (timer_command McpTimerT).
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

  Let McpEventT : Type := @timed_event McpTimedParamsT.
  Let McpNetworkT : Type := @timed_network McpTimedParamsT.

  (**
    One delivery event processes at most one fallback-vote payload.

    This is the equality case needed when selecting the latest event from a
    finite quorum: strict trace time makes equal timestamps identify the same
    event, and the direct/replay envelope then identifies its payload.
  *)
  Lemma mcp_stale_fallback_processing_vote_unique
      (tr : list McpEventT) (net : McpNetworkT)
      (receiver : Validator) (vote vote' : FallbackVoteMessageT)
      (ev : McpEventT) :
    mcp_reactive_buffered_processing_event
      tr net receiver (BufferedFallbackVote vote) ev ->
    mcp_reactive_buffered_processing_event
      tr net receiver (BufferedFallbackVote vote') ev ->
    vote = vote'.
  Proof.
    intros Hprocess Hprocess'.
    destruct Hprocess as
      (p & outputs & packets & src & sent
       & pre & post & net0 & net1 & st0 & st1
       & Htr & Hprefix & Hstep & Hsuffix
       & Hstate0 & Hstate1 & Hkind & Hdst & Hbody
       & Hactive & Hhandler).
    destruct Hprocess' as
      (p' & outputs' & packets' & src' & sent'
       & pre' & post' & net0' & net1' & st0' & st1'
       & Htr' & Hprefix' & Hstep' & Hsuffix'
       & Hstate0' & Hstate1' & Hkind' & Hdst' & Hbody'
       & Hactive' & Hhandler').
    rewrite Hkind in Hkind'.
    inversion Hkind'; subst p' outputs' packets'.
    destruct Hbody as [Hdirect | Hreplay];
      destruct Hbody' as [Hdirect' | Hreplay'].
    all: cbn [buffered_mcp_message_payload] in *.
    all: congruence.
  Qed.

  (**
    Effective buffered-message processing is causally preceded by the slot
    opening that made its handler active.
  *)
  Lemma mcp_stale_processing_has_prior_open
      (tr : list McpEventT) (net : McpNetworkT)
      (receiver : Validator)
      (buffered :
        @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig)
      (ev_process : McpEventT) :
    @honest_node Validator node_is_honest receiver ->
    mcp_reactive_buffered_processing_event
      tr net receiver buffered ev_process ->
    exists ev_open,
      In ev_open tr /\
      mcp_event_outputs
        receiver
        (MOutputOpened (buffered_mcp_message_slot buffered)) ev_open /\
      te_time ev_open < te_time ev_process.
  Proof.
    intros Hhonest Hprocess.
    destruct Hprocess as
      (p & outputs & packets & src & sent
       & pre & post & net0 & net1 & st0 & st1
       & Htr & Hprefix & Hstep & Hsuffix
       & Hstate0 & Hstate1 & Hkind & Hdst & Hbody
       & Hactive & Hhandler).
    destruct
      (mcp_active_participating_opened_output_by_network_time
         (tr:=pre) (net:=net0) receiver
         (buffered_mcp_message_slot buffered) (st:=st0)
         Hprefix Hhonest Hstate0 Hactive)
      as [ev_open [Hin_open [Hopen_time Hopened]]].
    exists ev_open.
    split.
    {
      rewrite Htr.
      apply in_app_iff.
      left.
      exact Hin_open.
    }
    split.
    {
      exact Hopened.
    }
    {
      pose proof (timed_step_time Hstep) as [Hafter_prefix _].
      exact (Nat.le_lt_trans _ _ _ Hopen_time Hafter_prefix).
    }
  Qed.

End McpStaleLivenessProofs.
