(**
  First trace-safety bridge lemmas for MCP.

  [mcp_protocol_proofs.v] proves facts about the honest handlers directly.
  This file starts lifting those facts through the executable wrapper handlers
  that are plugged into the timed network semantics.  The lemmas here do not
  prove the public safety theorem yet; they are the one-step facts needed for
  the later timed-trace invariant.
*)

From Stdlib Require Import List.
From stdpp Require Import base.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.core_proofs.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_protocol_proofs.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpWrapperSafetyProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert ByzantineData : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.
  Context `{!EqDecision Root}.
  Context `{!EqDecision Chunk}.
  Context `{!EqDecision MerkleProof}.
  Context `{!EqDecision Sig}.

  Let SlotT : Type := Slot Validator.
  Let ProposalT : Type := Proposal Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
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
  Let McpLogT : Type := McpLog Validator Payload.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig.
  Let McpNodeStateT : Type :=
    @McpNodeState Validator Payload Root Chunk MerkleProof Share Sig
      ByzantineData.

  Variable validators : list Validator.
  Variable network_delta phase_gap : nat.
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
  Variable sign_commit_entries :
    Validator -> SlotT -> list EntryT -> Sig.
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

  Lemma mcp_input_handler_honest_state_shape
      (me : Validator) (inp : McpInputT)
      (st : McpLocalStateT)
      (outs : list McpOutputT) (d : McpNodeStateT)
      (sent : list (Validator * McpMessageT)) :
    mcp_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, d, sent) ->
    exists st', d = McpHonestState st'.
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators recover_proposals valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    eexists.
    reflexivity.
  Qed.

  Lemma mcp_input_handler_honest_log_extends
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    mcp_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    log_extends (mls_log st) (mls_log st').
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators recover_proposals valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_input_handler_log_extends
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators recover_proposals valid_mvba_input
         valid_mvba_certificate me inp st) as Hextends.
    rewrite Hhonest in Hextends.
    simpl in Hextends.
    exact Hextends.
  Qed.

  Lemma mcp_input_handler_honest_log_output_matches_state
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (log : McpLogT) :
    mcp_input_handler
      validators recover_proposals valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    In (MOutputLog log) outs ->
    log = mls_log st'.
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators recover_proposals valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    eapply honest_input_handler_log_output_matches_state; eauto.
  Qed.

  Lemma mcp_net_handler_honest_state_shape
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st : McpLocalStateT)
      (outs : list McpOutputT) (d : McpNodeStateT)
      (sent : list (Validator * McpMessageT)) :
    mcp_net_handler
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share recover_proposals
      fallback_decoded_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_chunk_message
      valid_vote_message valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote valid_mvba_input
      valid_mvba_certificate try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      byzantine_net_handler now me src msg (McpHonestState st) =
      (outs, d, sent) ->
    exists st', d = McpHonestState st'.
  Proof.
    unfold mcp_net_handler.
    destruct
      (honest_net_handler
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input
         valid_mvba_certificate try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    eexists.
    reflexivity.
  Qed.

  Lemma mcp_net_handler_honest_log_extends
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    mcp_net_handler
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share recover_proposals
      fallback_decoded_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_chunk_message
      valid_vote_message valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote valid_mvba_input
      valid_mvba_certificate try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      byzantine_net_handler now me src msg (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    log_extends (mls_log st) (mls_log st').
  Proof.
    unfold mcp_net_handler.
    destruct
      (honest_net_handler
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input
         valid_mvba_certificate try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_net_handler_log_extends
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ _ _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input
         valid_mvba_certificate try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st) as Hextends.
    rewrite Hhonest in Hextends.
    simpl in Hextends.
    exact Hextends.
  Qed.

  Lemma mcp_net_handler_honest_log_output_matches_state
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (log : McpLogT) :
    mcp_net_handler
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share recover_proposals
      fallback_decoded_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_chunk_message
      valid_vote_message valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote valid_mvba_input
      valid_mvba_certificate try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      byzantine_net_handler now me src msg (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    In (MOutputLog log) outs ->
    log = mls_log st'.
  Proof.
    unfold mcp_net_handler.
    destruct
      (honest_net_handler
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input
         valid_mvba_certificate try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    eapply honest_net_handler_log_output_matches_state; eauto.
  Qed.

  Lemma mcp_timer_handler_honest_log_extends
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_timer_handler
      validators network_delta phase_gap proposal_root proposal_chunk
      proposal_merkle_proof fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      byzantine_timer_handler now me tm (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    log_extends (mls_log st) (mls_log st').
  Proof.
    unfold mcp_timer_handler.
    destruct
      (honest_timer_handler
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input try_fallback_metablock
         now me tm st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_timer_handler_preserves_log
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input try_fallback_metablock
         me now tm st) as Hpreserves.
    rewrite Hhonest in Hpreserves.
    simpl in Hpreserves.
    rewrite Hpreserves.
    apply log_extends_refl.
  Qed.

  Lemma mcp_timer_handler_honest_state_shape
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st : McpLocalStateT)
      (outs : list McpOutputT) (d : McpNodeStateT)
      (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_timer_handler
      validators network_delta phase_gap proposal_root proposal_chunk
      proposal_merkle_proof fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      byzantine_timer_handler now me tm (McpHonestState st) =
      (outs, d, sent, timer_commands) ->
    exists st', d = McpHonestState st'.
  Proof.
    unfold mcp_timer_handler.
    destruct
      (honest_timer_handler
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input try_fallback_metablock
         now me tm st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    eexists.
    reflexivity.
  Qed.

  Lemma mcp_timer_handler_honest_no_log_output
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT))
      (log : McpLogT) :
    mcp_timer_handler
      validators network_delta phase_gap proposal_root proposal_chunk
      proposal_merkle_proof fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      byzantine_timer_handler now me tm (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    ~ In (MOutputLog log) outs.
  Proof.
    unfold mcp_timer_handler, honest_timer_handler, slot_phase_timer_step.
    destruct tm as [s|s|s|s]; simpl.
    { unfold slot_start_timer_step.
      destruct
        (partition_due_proposals
           validators network_delta proposal_root proposal_chunk
           proposal_merkle_proof sign_proposal_root me now st
           (mls_pending_proposals st))
        as [remaining sent_proposals].
      intros Hhandler Hin.
      inversion Hhandler; subst; clear Hhandler.
      simpl in Hin.
      exact Hin. }
    all:
      destruct
        (slot_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot valid_fast_metablock valid_mvba_input
           try_fallback_metablock me now s st)
        as [[outs_phase st_phase] sent_phase] eqn:Hphase;
      intros Hhandler Hin;
      inversion Hhandler; subst; clear Hhandler;
      pose proof
        (@slot_phase_step_no_log_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot valid_fast_metablock valid_mvba_input
           try_fallback_metablock me now s st log)
        as Hno_log;
      rewrite Hphase in Hno_log;
      simpl in Hno_log;
      exact (Hno_log Hin).
  Qed.

  Lemma mcp_startup_handler_honest_log_extends
      (me : Validator) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_startup_handler
      byzantine_startup_handler me (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    log_extends (mls_log st) (mls_log st').
  Proof.
    unfold mcp_startup_handler.
    destruct
      (honest_startup_handler me st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_startup_handler_preserves_log
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert me st) as Hpreserves.
    rewrite Hhonest in Hpreserves.
    simpl in Hpreserves.
    rewrite Hpreserves.
    apply log_extends_refl.
  Qed.

  Lemma mcp_startup_handler_honest_state_shape
      (me : Validator) (st : McpLocalStateT)
      (outs : list McpOutputT) (d : McpNodeStateT)
      (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_startup_handler
      byzantine_startup_handler me (McpHonestState st) =
      (outs, d, sent, timer_commands) ->
    exists st', d = McpHonestState st'.
  Proof.
    unfold mcp_startup_handler.
    destruct
      (honest_startup_handler me st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    eexists.
    reflexivity.
  Qed.

  Lemma mcp_startup_handler_honest_no_log_output
      (me : Validator) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT))
      (log : McpLogT) :
    mcp_startup_handler
      byzantine_startup_handler me (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    ~ In (MOutputLog log) outs.
  Proof.
    unfold mcp_startup_handler.
    destruct
      (honest_startup_handler me st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    simpl in Hhonest.
    inversion Hhonest; subst; clear Hhonest.
    simpl in Hin.
    exact Hin.
  Qed.
End McpWrapperSafetyProofs.

Section McpTimedStepSafetyProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           MvbaCert ByzantineData : Type}.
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
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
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
  Let McpLogT : Type := McpLog Validator Payload.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig.
  Let McpNodeStateT : Type :=
    @McpNodeState Validator Payload Root Chunk MerkleProof Share Sig
      ByzantineData.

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
  Variable sign_commit_entries :
    Validator -> SlotT -> list EntryT -> Sig.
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

  Let McpNetworkT : Type := @timed_network McpTimedParamsT.
  Let McpEventT : Type := @timed_event McpTimedParamsT.

  Ltac reduce_mcp_timed_handlers :=
    cbn
      [net_handlers input_handlers input_timer_commands startup_handler
       handle_timer local_time environment_local_time
       timed_protocol_params timed_environment_params
       McpTimedParamsT McpTimedProtocolParams McpTimedEnvironmentParams]
      in *.

  Lemma mcp_timed_step_preserves_honest_state_shape_for_node
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (st : McpLocalStateT) :
    @timed_step McpTimedParamsT net net' ev ->
    tn_state net v = McpHonestState st ->
    exists st',
      tn_state net' v = McpHonestState st'.
  Proof.
    intros Hstep Hstate.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      reduce_mcp_timed_handlers;
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_net_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote
             valid_mvba_input valid_mvba_certificate try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             byzantine_net_handler
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st outputs d sent
             Hhandler) as [st' Hd].
        exists st'.
        exact Hd.
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        exact Hstate.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_input_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             _ validators recover_proposals valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st' Hd].
        exists st'.
        exact Hd.
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        exact Hstate.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_input_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             _ validators recover_proposals valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st' Hd].
        exists st'.
        exact Hd.
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        exact Hstate.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_startup_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             byzantine_startup_handler h st outputs d sent
             timer_commands Hhandler) as [st' Hd].
        exists st'.
        exact Hd.
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        exact Hstate.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_timer_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             _ validators network_delta phase_gap proposal_root
             proposal_chunk proposal_merkle_proof fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_proposal_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             byzantine_timer_handler
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st outputs d sent
             timer_commands Hhandler) as [st' Hd].
        exists st'.
        exact Hd.
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        exact Hstate.
      }
    }
    all:
      exists st;
      exact Hstate.
  Qed.

  Lemma mcp_timed_step_honest_log_extends_for_node
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (st st' : McpLocalStateT) :
    @timed_step McpTimedParamsT net net' ev ->
    tn_state net v = McpHonestState st ->
    tn_state net' v = McpHonestState st' ->
    log_extends (mls_log st) (mls_log st').
  Proof.
    intros Hstep Hstate Hpost.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      reduce_mcp_timed_handlers;
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hpost.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (honest_net_handler
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote
             valid_mvba_input valid_mvba_certificate try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        pose proof
          (@honest_net_handler_log_extends
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote
             valid_mvba_input valid_mvba_certificate try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st) as Hextends.
        rewrite Hhonest in Hextends.
        simpl in Hextends.
        inversion H1; subst; clear H1.
        exact Hextends.
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst.
        apply log_extends_refl.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hpost.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (honest_input_handler
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        pose proof
          (@honest_input_handler_log_extends
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate h inp st) as Hextends.
        rewrite Hhonest in Hextends.
        simpl in Hextends.
        inversion H1; subst; clear H1.
        exact Hextends.
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst.
        apply log_extends_refl.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hpost.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (honest_input_handler
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        pose proof
          (@honest_input_handler_log_extends
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators recover_proposals valid_mvba_input
             valid_mvba_certificate h inp st) as Hextends.
        rewrite Hhonest in Hextends.
        simpl in Hextends.
        inversion H1; subst; clear H1.
        exact Hextends.
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst.
        apply log_extends_refl.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hpost.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@honest_startup_handler
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert h st)
          as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        inversion H1; subst; clear H1.
        apply log_extends_refl.
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst.
        apply log_extends_refl.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite update_node_state_eq in Hpost.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (honest_timer_handler
             validators network_delta phase_gap proposal_root proposal_chunk
             proposal_merkle_proof fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_proposal_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st)
          as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        pose proof
          (@honest_timer_handler_preserves_log
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators network_delta phase_gap proposal_root proposal_chunk
             proposal_merkle_proof fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_proposal_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             (st_owner scheduled)
             (local_clock (st_owner scheduled) event_time)
             (st_timer scheduled) st) as Hpreserves.
        rewrite Hhonest in Hpreserves.
        simpl in Hpreserves.
        inversion H1; subst; clear H1.
        rewrite Hpreserves.
        apply log_extends_refl.
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst.
        apply log_extends_refl.
      }
    }
    all:
      rewrite Hstate in Hpost;
      inversion Hpost; subst;
      apply log_extends_refl.
  Qed.

  Lemma mcp_timed_step_log_output_matches_post_state
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (st : McpLocalStateT) (log : McpLogT) :
    @timed_step McpTimedParamsT net net' ev ->
    tn_state net v = McpHonestState st ->
    @event_outputs McpTimedParamsT v (MOutputLog log) ev ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      log = mls_log st' /\
      log_extends (mls_log st) (mls_log st').
  Proof.
    intros Hstep Hstate Hout.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      reduce_mcp_timed_handlers;
      autorewrite with timed_network_state in *;
      simpl in Hout.
    {
      destruct Hout as [Hdst Hin].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (honest_net_handler
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share recover_proposals
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries valid_chunk_message
           valid_vote_message valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p) st)
        as [[outs_h st_h] sent_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      exists st_h.
      split.
      {
        rewrite update_node_state_eq.
        reflexivity.
      }
      split.
      {
        eapply honest_net_handler_log_output_matches_state; eauto.
      }
      pose proof
        (@honest_net_handler_log_extends
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share recover_proposals
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries valid_chunk_message
           valid_vote_message valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p) st) as Hextends.
      rewrite Hhonest in Hextends.
      simpl in Hextends.
      exact Hextends.
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (honest_input_handler
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate h inp st)
        as [[outs_h st_h] sent_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      exists st_h.
      split.
      {
        rewrite update_node_state_eq.
        reflexivity.
      }
      split.
      {
        eapply honest_input_handler_log_output_matches_state; eauto.
      }
      pose proof
        (@honest_input_handler_log_extends
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate h inp st) as Hextends.
      rewrite Hhonest in Hextends.
      simpl in Hextends.
      exact Hextends.
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (honest_input_handler
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate h inp st)
        as [[outs_h st_h] sent_h] eqn:Hhonest.
      inversion Hhandler; subst; clear Hhandler.
      exists st_h.
      split.
      {
        rewrite update_node_state_eq.
        reflexivity.
      }
      split.
      {
        eapply honest_input_handler_log_output_matches_state; eauto.
      }
      pose proof
        (@honest_input_handler_log_extends
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators recover_proposals valid_mvba_input
           valid_mvba_certificate h inp st) as Hextends.
      rewrite Hhonest in Hextends.
      simpl in Hextends.
      exact Hextends.
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      inversion Hhandler; subst; clear Hhandler.
      simpl in Hin.
      contradiction.
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (honest_timer_handler
           validators network_delta phase_gap proposal_root proposal_chunk
           proposal_merkle_proof fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st)
        as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
      inversion Hhandler;
        subst outputs d sent timer_commands;
        clear Hhandler.
      assert
        (Hmcp :
          mcp_timer_handler
            validators network_delta phase_gap proposal_root proposal_chunk
            proposal_merkle_proof fallback_reencoded_chunk
            fallback_reencoded_merkle_proof decrypt_share
            fallback_decoded_root sign_proposal_root sign_entry
            sign_fallback_entry sign_fallback_slot valid_fast_metablock
            valid_mvba_input try_fallback_metablock
            byzantine_timer_handler
            (local_clock (st_owner scheduled) event_time)
            (st_owner scheduled) (st_timer scheduled)
            (McpHonestState st) =
          (outs_h, McpHonestState st_h, sent_h, timer_commands_h)).
      {
        unfold mcp_timer_handler.
        rewrite Hhonest.
        reflexivity.
      }
      pose proof
        (@mcp_timer_handler_honest_no_log_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _
           validators network_delta phase_gap proposal_root proposal_chunk
           proposal_merkle_proof fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           byzantine_timer_handler
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st st_h
           outs_h sent_h timer_commands_h log Hmcp) as Hno_log.
      exfalso.
      exact (Hno_log Hin).
    }
    all:
      contradiction.
  Qed.
End McpTimedStepSafetyProofs.
