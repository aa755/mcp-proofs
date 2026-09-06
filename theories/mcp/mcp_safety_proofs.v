(**
  First trace-safety bridge lemmas for MCP.

  [mcp_protocol_proofs.v] proves facts about the honest handlers directly.
  This file starts lifting those facts through the executable wrapper handlers
  that are plugged into the timed network semantics.  The lemmas here do not
  prove the full public safety theorem yet; they prove the one-step facts and
  the timed-trace append-only property needed for the later full safety
  invariant.
*)

From Stdlib Require Import Lia List.
From stdpp Require Import base decidable.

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
  Context `{!EqDecision Share}.
  Context `{!EqDecision Sig}.

  Let SlotT : Type := Slot Validator.
  Let ProposalT : Type := Proposal Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let CommitVoteRecordT : Type :=
    @CommitVoteRecord Validator Root Share Sig.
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
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.
  Let McpNodeStateT : Type :=
    @McpNodeState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
      ByzantineData.

  Variable validators : list Validator.
  Variable network_delta phase_gap : nat.
  Variable proposal_root : ProposalT -> Root.
  Variable proposal_chunk : ProposalT -> Validator -> Chunk.
  Variable proposal_merkle_proof : ProposalT -> Validator -> MerkleProof.
  Variable fallback_reencoded_chunk :
    SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> Chunk.
  Variable fallback_reencoded_merkle_proof :
    SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> MerkleProof.
  Variable decrypt_share : Validator -> SlotT -> Share.
  Variable recover_proposals :
    SlotT -> list EntryT -> list ChunkMessageT -> list (Validator * Share) ->
    option ProposalVectorT.
  Variable fast_certificate_shares : FastCommitCert -> list (Validator * Share).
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
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, d, sent) ->
    exists st', d = McpHonestState st'.
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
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
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    log_extends (mls_log st) (mls_log st').
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_input_handler_log_extends
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _
         validators sign_fallback_entry sign_commit_entries valid_commit_vote decrypt_share recover_proposals fast_certificate_shares valid_fast_commit_certificate valid_mvba_input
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
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    In (MOutputLog log) outs ->
    log = mls_log st'.
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    eapply honest_input_handler_log_output_matches_state; eauto.
  Qed.

  Lemma mcp_input_handler_honest_opened_output_matches_state
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (opened : SlotT) :
    mcp_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    In (MOutputOpened opened) outs ->
    slot_number_opened
      (slot_number opened) (mls_open_slots st') = true.
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    eapply honest_input_handler_opened_output_matches_state; eauto.
  Qed.

  Lemma mcp_input_handler_honest_opened_output_skips_lower_unresolved
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (opened : SlotT) (slot_no : nat) :
    mcp_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    In (MOutputOpened opened) outs ->
    1 <= slot_no ->
    slot_no < slot_number opened ->
    slot_number_opened slot_no (mls_open_slots st) = false ->
    slot_number_completed slot_no (mls_completed_slots st) = false ->
    slot_number_skipped slot_no (mls_skipped_slots st') = true.
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler Hin Hlower Hupper Hnot_opened Hnot_completed.
    inversion Hhandler; subst; clear Hhandler.
    eapply honest_input_handler_opened_output_skips_lower_unresolved;
      eauto.
  Qed.

  Lemma mcp_input_handler_honest_opened_slots_source
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    mcp_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    opened_slots_source st outs st'.
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_input_handler_opened_slots_source
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _
         validators sign_fallback_entry sign_commit_entries valid_commit_vote decrypt_share recover_proposals fast_certificate_shares valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st) as Hsource.
    rewrite Hhonest in Hsource.
    simpl in Hsource.
    exact (Hsource st' outs sent eq_refl).
  Qed.

  Lemma mcp_input_handler_honest_opened_slots_preserved
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    mcp_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    opened_slots_preserved st st'.
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_input_handler_opened_slots_preserved
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _
         validators sign_fallback_entry sign_commit_entries valid_commit_vote decrypt_share recover_proposals fast_certificate_shares valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st) as Hpreserved.
    rewrite Hhonest in Hpreserved.
    simpl in Hpreserved.
    exact Hpreserved.
  Qed.

  Lemma mcp_input_handler_honest_completed_output_matches_state
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (slot_no : nat) :
    mcp_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    In (MOutputCompleted slot_no) outs ->
    slot_number_completed slot_no (mls_completed_slots st') = true.
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    eapply honest_input_handler_completed_output_matches_state; eauto.
  Qed.

  Lemma mcp_input_handler_honest_completed_slots_source
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    mcp_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    completed_slots_source st outs st'.
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_input_handler_completed_slots_source
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _
         validators sign_fallback_entry sign_commit_entries valid_commit_vote decrypt_share recover_proposals fast_certificate_shares valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st) as Hsource.
    rewrite Hhonest in Hsource.
    simpl in Hsource.
    exact (Hsource st' outs sent eq_refl).
  Qed.

  Lemma mcp_input_handler_honest_completed_slots_preserved
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    mcp_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    completed_slots_preserved st st'.
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_input_handler_completed_slots_preserved
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _
         validators sign_fallback_entry sign_commit_entries valid_commit_vote decrypt_share recover_proposals fast_certificate_shares valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st) as Hpreserved.
    rewrite Hhonest in Hpreserved.
    simpl in Hpreserved.
    exact Hpreserved.
  Qed.

  Lemma mcp_input_handler_honest_skipped_slots_source
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    mcp_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    skipped_slots_source st outs st'.
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_input_handler_skipped_slots_source
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _
         validators sign_fallback_entry sign_commit_entries valid_commit_vote decrypt_share recover_proposals fast_certificate_shares valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st) as Hsource.
    rewrite Hhonest in Hsource.
    simpl in Hsource.
    exact (Hsource st' outs sent eq_refl).
  Qed.

  Lemma mcp_input_handler_honest_skipped_slots_preserved
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    mcp_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    skipped_slots_preserved st st'.
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_input_handler_skipped_slots_preserved
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _
         validators sign_fallback_entry sign_commit_entries valid_commit_vote decrypt_share recover_proposals fast_certificate_shares valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st) as Hpreserved.
    rewrite Hhonest in Hpreserved.
    simpl in Hpreserved.
    exact Hpreserved.
  Qed.

  Lemma mcp_net_handler_honest_state_shape
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st : McpLocalStateT)
      (outs : list McpOutputT) (d : McpNodeStateT)
      (sent : list (Validator * McpMessageT)) :
    mcp_net_handler
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
      fallback_decoded_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_chunk_message
      valid_vote_message valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      byzantine_net_handler now me src msg (McpHonestState st) =
      (outs, d, sent) ->
    exists st', d = McpHonestState st'.
  Proof.
    unfold mcp_net_handler.
    destruct
      (honest_net_handler
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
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
      fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
      fallback_decoded_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_chunk_message
      valid_vote_message valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      byzantine_net_handler now me src msg (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    log_extends (mls_log st) (mls_log st').
  Proof.
    unfold mcp_net_handler.
    destruct
      (honest_net_handler
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_net_handler_log_extends
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ _ _ _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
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
      fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
      fallback_decoded_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_chunk_message
      valid_vote_message valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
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
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    eapply honest_net_handler_log_output_matches_state; eauto.
  Qed.

  Lemma mcp_net_handler_honest_completed_output_matches_state
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (slot_no : nat) :
    mcp_net_handler
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
      fallback_decoded_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_chunk_message
      valid_vote_message valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      byzantine_net_handler now me src msg (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    In (MOutputCompleted slot_no) outs ->
    slot_number_completed slot_no (mls_completed_slots st') = true.
  Proof.
    unfold mcp_net_handler.
    destruct
      (honest_net_handler
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    eapply honest_net_handler_completed_output_matches_state; eauto.
  Qed.

  Lemma mcp_net_handler_honest_no_opened_output
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (opened : SlotT) :
    mcp_net_handler
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
      fallback_decoded_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_chunk_message
      valid_vote_message valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      byzantine_net_handler now me src msg (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    ~ In (MOutputOpened opened) outs.
  Proof.
    unfold mcp_net_handler.
    destruct
      (honest_net_handler
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler Hin.
    inversion Hhandler; subst; clear Hhandler.
    eapply honest_net_handler_no_opened_output; eauto.
  Qed.

  Lemma mcp_net_handler_honest_completed_slots_source
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    mcp_net_handler
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
      fallback_decoded_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_chunk_message
      valid_vote_message valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      byzantine_net_handler now me src msg (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    completed_slots_source st outs st'.
  Proof.
    unfold mcp_net_handler.
    destruct
      (honest_net_handler
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_net_handler_completed_slots_source
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ _ _ _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st) as Hsource.
    rewrite Hhonest in Hsource.
    simpl in Hsource.
    exact Hsource.
  Qed.

  Lemma mcp_net_handler_honest_completed_slots_preserved
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    mcp_net_handler
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
      fallback_decoded_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_chunk_message
      valid_vote_message valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      byzantine_net_handler now me src msg (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    completed_slots_preserved st st'.
  Proof.
    unfold mcp_net_handler.
    destruct
      (honest_net_handler
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_net_handler_completed_slots_preserved
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ _ _ _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st) as Hpreserved.
    rewrite Hhonest in Hpreserved.
    simpl in Hpreserved.
    exact Hpreserved.
  Qed.

  Lemma mcp_net_handler_honest_opened_slots_source
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    mcp_net_handler
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
      fallback_decoded_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_chunk_message
      valid_vote_message valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      byzantine_net_handler now me src msg (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    opened_slots_source st outs st'.
  Proof.
    unfold mcp_net_handler.
    destruct
      (honest_net_handler
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_net_handler_opened_slots_source
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ _ _ _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st) as Hsource.
    rewrite Hhonest in Hsource.
    simpl in Hsource.
    exact Hsource.
  Qed.

  Lemma mcp_net_handler_honest_opened_slots_preserved
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    mcp_net_handler
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
      fallback_decoded_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_chunk_message
      valid_vote_message valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      byzantine_net_handler now me src msg (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    opened_slots_preserved st st'.
  Proof.
    unfold mcp_net_handler.
    destruct
      (honest_net_handler
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_net_handler_opened_slots_preserved
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ _ _ _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st) as Hpreserved.
    rewrite Hhonest in Hpreserved.
    simpl in Hpreserved.
    exact Hpreserved.
  Qed.

  Lemma mcp_net_handler_honest_skipped_slots_source
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    mcp_net_handler
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
      fallback_decoded_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_chunk_message
      valid_vote_message valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      byzantine_net_handler now me src msg (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    skipped_slots_source st outs st'.
  Proof.
    unfold mcp_net_handler.
    destruct
      (honest_net_handler
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_net_handler_skipped_slots_source
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ _ _ _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st) as Hsource.
    rewrite Hhonest in Hsource.
    simpl in Hsource.
    exact Hsource.
  Qed.

  Lemma mcp_net_handler_honest_skipped_slots_preserved
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    mcp_net_handler
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
      fallback_decoded_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_chunk_message
      valid_vote_message valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      byzantine_net_handler now me src msg (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    skipped_slots_preserved st st'.
  Proof.
    unfold mcp_net_handler.
    destruct
      (honest_net_handler
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_net_handler_skipped_slots_preserved
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ _ _ _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st) as Hpreserved.
    rewrite Hhonest in Hpreserved.
    simpl in Hpreserved.
    exact Hpreserved.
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
      valid_fast_metablock valid_mvba_input  try_fallback_metablock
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
         valid_fast_metablock valid_mvba_input  try_fallback_metablock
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
         valid_fast_metablock valid_mvba_input  try_fallback_metablock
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
      valid_fast_metablock valid_mvba_input  try_fallback_metablock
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
         valid_fast_metablock valid_mvba_input  try_fallback_metablock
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
      valid_fast_metablock valid_mvba_input  try_fallback_metablock
      byzantine_timer_handler now me tm (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    ~ In (MOutputLog log) outs.
  Proof.
    unfold mcp_timer_handler, honest_timer_handler, slot_phase_timer_step.
    destruct tm as [s|s|s|s]; simpl.
    { unfold slot_start_timer_step.
      destruct
        (partition_slot_start_proposals
           validators network_delta proposal_root proposal_chunk
           proposal_merkle_proof sign_proposal_root me now s st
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

  Lemma mcp_timer_handler_honest_no_completed_output
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT))
      (slot_no : nat) :
    mcp_timer_handler
      validators network_delta phase_gap proposal_root proposal_chunk
      proposal_merkle_proof fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input  try_fallback_metablock
      byzantine_timer_handler now me tm (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    ~ In (MOutputCompleted slot_no) outs.
  Proof.
    unfold mcp_timer_handler, honest_timer_handler, slot_phase_timer_step.
    destruct tm as [s|s|s|s]; simpl.
    {
      unfold slot_start_timer_step.
      destruct
        (partition_slot_start_proposals
           validators network_delta proposal_root proposal_chunk
           proposal_merkle_proof sign_proposal_root me now s st
           (mls_pending_proposals st))
        as [remaining sent_proposals].
      intros Hhandler Hin.
      inversion Hhandler; subst; clear Hhandler.
      simpl in Hin.
      exact Hin.
    }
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
        (@slot_phase_step_no_completed_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot valid_fast_metablock valid_mvba_input
           try_fallback_metablock me now s st slot_no)
        as Hno_completed;
      rewrite Hphase in Hno_completed;
      simpl in Hno_completed;
      exact (Hno_completed Hin).
  Qed.

  Lemma mcp_slot_mvba_phase_step_no_finalized_output
      (now : LocalTime) (s : SlotT)
      (slot_state : @McpSlotState Validator Root Chunk MerkleProof Share Sig)
      (pv : ProposalVectorT) :
    let '(_, outs) :=
      @slot_mvba_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        _
        phase_gap valid_fast_metablock
        valid_mvba_input try_fallback_metablock now s slot_state in
    In (MOutputFinalized pv) outs ->
    False.
  Proof.
    unfold slot_mvba_phase_step.
    destruct
      (bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false)); simpl.
    {
      destruct
        (fast_metablock_from_evidence s (mss_evidence slot_state))
        as [mb|].
      {
        destruct
          (bool_decide
             (valid_fast_metablock mb = true /\
              valid_mvba_input mb = true)); simpl.
        {
          intros [Hin | []].
          discriminate.
        }
        destruct
          (try_fallback_metablock s (mss_fallback_votes slot_state))
          as [fallback_mb|].
        {
          destruct
            (bool_decide
               (metablock_for_slot s fallback_mb = true /\
                valid_mvba_input fallback_mb = true)); simpl.
          {
            intros [Hin | []].
            discriminate.
          }
          contradiction.
        }
        contradiction.
      }
      destruct
        (try_fallback_metablock s (mss_fallback_votes slot_state))
        as [mb|].
      {
        destruct
          (bool_decide
             (metablock_for_slot s mb = true /\
              valid_mvba_input mb = true)); simpl.
        {
          intros [Hin | []].
          discriminate.
        }
        contradiction.
      }
      contradiction.
    }
    contradiction.
  Qed.

  Lemma mcp_slot_phase_step_no_finalized_output
      (me : Validator) (now : LocalTime) (s : SlotT)
      (st : McpLocalStateT) (pv : ProposalVectorT) :
    let '(outs, _, _) :=
      @slot_phase_step
        Validator Payload Root Chunk MerkleProof Share Sig
        FastCommitCert MvbaCert _
        validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        decrypt_share fallback_decoded_root sign_entry
        sign_fallback_entry sign_fallback_slot valid_fast_metablock
        valid_mvba_input try_fallback_metablock me now s st in
    In (MOutputFinalized pv) outs ->
    False.
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st) eqn:Hactive; simpl.
    {
      destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now s
           (get_slot_state s st)) as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot me now s slot_state1)
        as [slot_state2 sent_fallback].
      pose proof
        (mcp_slot_mvba_phase_step_no_finalized_output
           now s slot_state2 pv)
        as Hno_finalized.
      destruct
        (@slot_mvba_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           _
           phase_gap valid_fast_metablock
           valid_mvba_input try_fallback_metablock now s slot_state2)
        as [slot_state3 outs_mvba].
      simpl in Hno_finalized.
      exact Hno_finalized.
    }
    contradiction.
  Qed.

  Lemma mcp_timer_handler_honest_no_finalized_output
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT))
      (pv : ProposalVectorT) :
    mcp_timer_handler
      validators network_delta phase_gap proposal_root proposal_chunk
      proposal_merkle_proof fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input  try_fallback_metablock
      byzantine_timer_handler now me tm (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    ~ In (MOutputFinalized pv) outs.
  Proof.
    unfold mcp_timer_handler, honest_timer_handler, slot_phase_timer_step.
    destruct tm as [s|s|s|s]; simpl.
    {
      unfold slot_start_timer_step.
      destruct
        (partition_slot_start_proposals
           validators network_delta proposal_root proposal_chunk
           proposal_merkle_proof sign_proposal_root me now s st
           (mls_pending_proposals st))
        as [remaining sent_proposals].
      intros Hhandler Hin.
      inversion Hhandler; subst; clear Hhandler.
      simpl in Hin.
      exact Hin.
    }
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
        (mcp_slot_phase_step_no_finalized_output me now s st pv)
        as Hno_finalized;
      rewrite Hphase in Hno_finalized;
      simpl in Hno_finalized;
      exact (Hno_finalized Hin).
  Qed.

  Lemma mcp_timer_handler_honest_no_opened_output
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT))
      (opened : SlotT) :
    mcp_timer_handler
      validators network_delta phase_gap proposal_root proposal_chunk
      proposal_merkle_proof fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input  try_fallback_metablock
      byzantine_timer_handler now me tm (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    ~ In (MOutputOpened opened) outs.
  Proof.
    unfold mcp_timer_handler, honest_timer_handler, slot_phase_timer_step.
    destruct tm as [s|s|s|s]; simpl.
    {
      unfold slot_start_timer_step.
      destruct
        (partition_slot_start_proposals
           validators network_delta proposal_root proposal_chunk
           proposal_merkle_proof sign_proposal_root me now s st
           (mls_pending_proposals st))
        as [remaining sent_proposals].
      intros Hhandler Hin.
      inversion Hhandler; subst; clear Hhandler.
      simpl in Hin.
      exact Hin.
    }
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
        (@slot_phase_step_no_opened_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot valid_fast_metablock valid_mvba_input
           try_fallback_metablock me now s st opened)
        as Hno_opened;
      rewrite Hphase in Hno_opened;
      simpl in Hno_opened;
      exact (Hno_opened Hin).
  Qed.

  Lemma mcp_timer_handler_honest_completed_slots_source
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_timer_handler
      validators network_delta phase_gap proposal_root proposal_chunk
      proposal_merkle_proof fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input  try_fallback_metablock
      byzantine_timer_handler now me tm (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    completed_slots_source st outs st'.
  Proof.
    unfold mcp_timer_handler.
    destruct
      (honest_timer_handler
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input  try_fallback_metablock
         now me tm st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_timer_handler_completed_slots_source
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot  valid_fast_metablock valid_mvba_input
          try_fallback_metablock me now tm st) as Hsource.
    rewrite Hhonest in Hsource.
    simpl in Hsource.
    exact Hsource.
  Qed.

  Lemma mcp_timer_handler_honest_completed_slots_preserved
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_timer_handler
      validators network_delta phase_gap proposal_root proposal_chunk
      proposal_merkle_proof fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input  try_fallback_metablock
      byzantine_timer_handler now me tm (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    completed_slots_preserved st st'.
  Proof.
    unfold mcp_timer_handler.
    destruct
      (honest_timer_handler
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input  try_fallback_metablock
         now me tm st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_timer_handler_completed_slots_preserved
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input  try_fallback_metablock
         me now tm st) as Hpreserved.
    rewrite Hhonest in Hpreserved.
    simpl in Hpreserved.
    exact Hpreserved.
  Qed.

  Lemma mcp_timer_handler_honest_opened_slots_source
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_timer_handler
      validators network_delta phase_gap proposal_root proposal_chunk
      proposal_merkle_proof fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input  try_fallback_metablock
      byzantine_timer_handler now me tm (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    opened_slots_source st outs st'.
  Proof.
    unfold mcp_timer_handler.
    destruct
      (honest_timer_handler
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input  try_fallback_metablock
         now me tm st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_timer_handler_opened_slots_source
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input  try_fallback_metablock
         me now tm st) as Hsource.
    rewrite Hhonest in Hsource.
    simpl in Hsource.
    exact Hsource.
  Qed.

  Lemma mcp_timer_handler_honest_opened_slots_preserved
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_timer_handler
      validators network_delta phase_gap proposal_root proposal_chunk
      proposal_merkle_proof fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input  try_fallback_metablock
      byzantine_timer_handler now me tm (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    opened_slots_preserved st st'.
  Proof.
    unfold mcp_timer_handler.
    destruct
      (honest_timer_handler
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input  try_fallback_metablock
         now me tm st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_timer_handler_opened_slots_preserved
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input  try_fallback_metablock
         me now tm st) as Hpreserved.
    rewrite Hhonest in Hpreserved.
    simpl in Hpreserved.
    exact Hpreserved.
  Qed.

  Lemma mcp_timer_handler_honest_skipped_slots_source
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_timer_handler
      validators network_delta phase_gap proposal_root proposal_chunk
      proposal_merkle_proof fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input  try_fallback_metablock
      byzantine_timer_handler now me tm (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    skipped_slots_source st outs st'.
  Proof.
    unfold mcp_timer_handler.
    destruct
      (honest_timer_handler
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input  try_fallback_metablock
         now me tm st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_timer_handler_skipped_slots_source
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot  valid_fast_metablock valid_mvba_input
          try_fallback_metablock me now tm st) as Hsource.
    rewrite Hhonest in Hsource.
    simpl in Hsource.
    exact Hsource.
  Qed.

  Lemma mcp_timer_handler_honest_skipped_slots_preserved
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_timer_handler
      validators network_delta phase_gap proposal_root proposal_chunk
      proposal_merkle_proof fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input  try_fallback_metablock
      byzantine_timer_handler now me tm (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    skipped_slots_preserved st st'.
  Proof.
    unfold mcp_timer_handler.
    destruct
      (honest_timer_handler
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input  try_fallback_metablock
         now me tm st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_timer_handler_skipped_slots_preserved
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry
         sign_fallback_slot  valid_fast_metablock valid_mvba_input
          try_fallback_metablock me now tm st) as Hpreserved.
    rewrite Hhonest in Hpreserved.
    simpl in Hpreserved.
    exact Hpreserved.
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

  Lemma mcp_startup_handler_honest_no_completed_output
      (me : Validator) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT))
      (slot_no : nat) :
    mcp_startup_handler
      byzantine_startup_handler me (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    ~ In (MOutputCompleted slot_no) outs.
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

  Lemma mcp_startup_handler_honest_no_opened_output
      (me : Validator) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT))
      (opened : SlotT) :
    mcp_startup_handler
      byzantine_startup_handler me (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    ~ In (MOutputOpened opened) outs.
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

  Lemma mcp_startup_handler_honest_completed_slots_source
      (me : Validator) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_startup_handler
      byzantine_startup_handler me (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    completed_slots_source st outs st'.
  Proof.
    unfold mcp_startup_handler.
    destruct
      (honest_startup_handler me st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_startup_handler_completed_slots_source
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert me st) as Hsource.
    rewrite Hhonest in Hsource.
    simpl in Hsource.
    exact Hsource.
  Qed.

  Lemma mcp_startup_handler_honest_completed_slots_preserved
      (me : Validator) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_startup_handler
      byzantine_startup_handler me (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    completed_slots_preserved st st'.
  Proof.
    unfold mcp_startup_handler.
    destruct
      (honest_startup_handler me st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_startup_handler_completed_slots_preserved
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert me st) as Hpreserved.
    rewrite Hhonest in Hpreserved.
    simpl in Hpreserved.
    exact Hpreserved.
  Qed.

  Lemma mcp_startup_handler_honest_opened_slots_source
      (me : Validator) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_startup_handler
      byzantine_startup_handler me (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    opened_slots_source st outs st'.
  Proof.
    unfold mcp_startup_handler.
    destruct
      (honest_startup_handler me st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_startup_handler_opened_slots_source
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert me st) as Hsource.
    rewrite Hhonest in Hsource.
    simpl in Hsource.
    exact Hsource.
  Qed.

  Lemma mcp_startup_handler_honest_opened_slots_preserved
      (me : Validator) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_startup_handler
      byzantine_startup_handler me (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    opened_slots_preserved st st'.
  Proof.
    unfold mcp_startup_handler.
    destruct
      (honest_startup_handler me st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_startup_handler_opened_slots_preserved
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert me st) as Hpreserved.
    rewrite Hhonest in Hpreserved.
    simpl in Hpreserved.
    exact Hpreserved.
  Qed.

  Lemma mcp_startup_handler_honest_skipped_slots_source
      (me : Validator) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_startup_handler
      byzantine_startup_handler me (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    skipped_slots_source st outs st'.
  Proof.
    unfold mcp_startup_handler.
    destruct
      (honest_startup_handler me st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_startup_handler_skipped_slots_source
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert me st) as Hsource.
    rewrite Hhonest in Hsource.
    simpl in Hsource.
    exact Hsource.
  Qed.

  Lemma mcp_startup_handler_honest_skipped_slots_preserved
      (me : Validator) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_startup_handler
      byzantine_startup_handler me (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    skipped_slots_preserved st st'.
  Proof.
    unfold mcp_startup_handler.
    destruct
      (honest_startup_handler me st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_startup_handler_skipped_slots_preserved
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert me st) as Hpreserved.
    rewrite Hhonest in Hpreserved.
    simpl in Hpreserved.
    exact Hpreserved.
  Qed.

  Lemma mcp_input_handler_honest_local_state_wf
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      proposal_vector_wf vector) ->
    mcp_local_state_wf st ->
    mcp_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    mcp_local_state_wf st'.
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hrecover Hwf Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_input_handler_local_state_wf
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _
         validators sign_fallback_entry sign_commit_entries valid_commit_vote decrypt_share recover_proposals fast_certificate_shares
         valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st Hrecover Hwf) as Hwf'.
    rewrite Hhonest in Hwf'.
    simpl in Hwf'.
    exact Hwf'.
  Qed.

  Lemma mcp_net_handler_honest_local_state_wf
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      proposal_vector_wf vector) ->
    mcp_local_state_wf st ->
    mcp_net_handler
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
      fallback_decoded_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_chunk_message
      valid_vote_message valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      byzantine_net_handler now me src msg (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    mcp_local_state_wf st'.
  Proof.
    unfold mcp_net_handler.
    destruct
      (honest_net_handler
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hrecover Hwf Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_net_handler_local_state_wf
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ _ _ _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st Hrecover Hwf) as Hwf'.
    rewrite Hhonest in Hwf'.
    simpl in Hwf'.
    exact Hwf'.
  Qed.

  Lemma mcp_timer_handler_honest_local_state_wf
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_local_state_wf st ->
    mcp_timer_handler
      validators network_delta phase_gap proposal_root proposal_chunk
      proposal_merkle_proof fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input  try_fallback_metablock
      byzantine_timer_handler now me tm (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    mcp_local_state_wf st'.
  Proof.
    unfold mcp_timer_handler.
    destruct
      (honest_timer_handler
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input  try_fallback_metablock
         now me tm st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hwf Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_timer_handler_local_state_wf
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input  try_fallback_metablock
         me now tm st Hwf) as Hwf'.
    rewrite Hhonest in Hwf'.
    simpl in Hwf'.
    exact Hwf'.
  Qed.

  Lemma mcp_startup_handler_honest_local_state_wf
      (me : Validator) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_local_state_wf st ->
    mcp_startup_handler
      byzantine_startup_handler me (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    mcp_local_state_wf st'.
  Proof.
    unfold mcp_startup_handler.
    destruct
      (honest_startup_handler me st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hwf Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_startup_handler_local_state_wf
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert me st Hwf) as Hwf'.
    rewrite Hhonest in Hwf'.
    simpl in Hwf'.
    exact Hwf'.
  Qed.

  Lemma mcp_input_handler_honest_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      pv_slot vector = s) ->
    (forall mb cert,
      valid_mvba_certificate mb cert = true ->
      slot_ok (metablock_slot mb)) ->
    (forall s,
      inp = MInputOpenSlot s ->
      slot_opened s st || slot_resolved s st = false ->
      slot_ok s) ->
    mcp_local_state_uses_slots slot_ok st ->
    mcp_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    mcp_local_state_uses_slots slot_ok st'.
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hrecover_slot Hmvba_slot Hopen_slot Huses Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_input_handler_local_state_uses_slots
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _
         validators sign_fallback_entry sign_commit_entries valid_commit_vote decrypt_share recover_proposals fast_certificate_shares
         valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate slot_ok me inp st
         Hrecover_slot Hmvba_slot Hopen_slot Huses) as Huses'.
    rewrite Hhonest in Huses'.
    simpl in Huses'.
    exact Huses'.
  Qed.

  Lemma mcp_input_handler_honest_open_guard_outputs_opened
      (me : Validator) (s : SlotT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    slot_opened s st || slot_resolved s st = false ->
    mcp_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me (MInputOpenSlot s) (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    In (MOutputOpened s) outs.
  Proof.
    intros Hopen_guard Hhandler.
    unfold mcp_input_handler in Hhandler.
    destruct
      (honest_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
         sign_commit_entries valid_commit_vote valid_fast_commit_certificate
         valid_mvba_input valid_mvba_certificate
         me (MInputOpenSlot s) st)
      as [[honest_outputs honest_state] honest_sent] eqn:Hhonest.
    inversion Hhandler; subst outs st' sent; clear Hhandler.
    eapply
      (@honest_input_handler_open_guard_outputs_opened
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _
         validators sign_fallback_entry sign_commit_entries valid_commit_vote
         decrypt_share recover_proposals fast_certificate_shares valid_fast_commit_certificate
         valid_mvba_input valid_mvba_certificate
         me s st honest_state honest_outputs honest_sent);
      eauto.
  Qed.

  Lemma mcp_net_handler_honest_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      pv_slot vector = s) ->
    (forall s entries cert,
      valid_fast_commit_certificate s entries cert = true ->
      slot_ok s) ->
    (forall s entries
        (cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)),
      fallback_commit_certificate_valid
        validators sign_fallback_entry sign_commit_entries
        valid_commit_vote
        s entries cert = true ->
      slot_ok s) ->
    mcp_local_state_uses_slots slot_ok st ->
    mcp_net_handler
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
      fallback_decoded_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_chunk_message
      valid_vote_message valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      byzantine_net_handler now me src msg (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    mcp_local_state_uses_slots slot_ok st'.
  Proof.
    unfold mcp_net_handler.
    destruct
      (honest_net_handler
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hrecover_slot Hfast_slot Hfallback_slot Huses Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_net_handler_local_state_uses_slots
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ _ _ _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         slot_ok now me src msg st
         Hrecover_slot Hfast_slot Hfallback_slot Huses) as Huses'.
    rewrite Hhonest in Huses'.
    simpl in Huses'.
    exact Huses'.
  Qed.

  Lemma mcp_timer_handler_honest_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_local_state_uses_slots slot_ok st ->
    mcp_timer_handler
      validators network_delta phase_gap proposal_root proposal_chunk
      proposal_merkle_proof fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input  try_fallback_metablock
      byzantine_timer_handler now me tm (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    mcp_local_state_uses_slots slot_ok st'.
  Proof.
    unfold mcp_timer_handler.
    destruct
      (honest_timer_handler
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input  try_fallback_metablock
         now me tm st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Huses Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_timer_handler_local_state_uses_slots
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input  try_fallback_metablock
         slot_ok me now tm st Huses) as Huses'.
    rewrite Hhonest in Huses'.
    simpl in Huses'.
    exact Huses'.
  Qed.

  Lemma mcp_startup_handler_honest_local_state_uses_slots
      (slot_ok : SlotT -> Prop)
      (me : Validator) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_local_state_uses_slots slot_ok st ->
    mcp_startup_handler
      byzantine_startup_handler me (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    mcp_local_state_uses_slots slot_ok st'.
  Proof.
    unfold mcp_startup_handler.
    destruct
      (honest_startup_handler me st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Huses Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_startup_handler_local_state_uses_slots
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert slot_ok me st Huses) as Huses'.
    rewrite Hhonest in Huses'.
    simpl in Huses'.
    exact Huses'.
  Qed.

  Lemma mcp_input_handler_honest_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    (forall s entries cert chunks shares vector,
      valid_fast_commit_certificate s entries cert = true ->
      recover_proposals s entries chunks shares = Some vector ->
      P vector) ->
    (forall s entries
       (cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)) chunks shares vector,
      fallback_commit_certificate_valid
        validators sign_fallback_entry sign_commit_entries
        valid_commit_vote
        s entries cert = true ->
      recover_proposals s entries chunks shares = Some vector ->
      P vector) ->
    (forall mb cert chunks shares vector,
      valid_mvba_certificate mb cert = true ->
      recover_proposals (metablock_slot mb) (metablock_entries mb) chunks shares = Some vector ->
      P vector) ->
    mcp_local_state_vectors_satisfy P st ->
    mcp_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    mcp_local_state_vectors_satisfy P st'.
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hfast_vector Hfallback_vector Hmvba_vector Hsatisfy Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_input_handler_vectors_satisfy
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _
         validators sign_fallback_entry sign_commit_entries valid_commit_vote decrypt_share recover_proposals fast_certificate_shares
         valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate P me inp st
         Hfast_vector Hfallback_vector Hmvba_vector Hsatisfy) as Hsatisfy'.
    rewrite Hhonest in Hsatisfy'.
    simpl in Hsatisfy'.
    exact Hsatisfy'.
  Qed.

  Lemma mcp_net_handler_honest_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    (forall s entries cert chunks shares vector,
      valid_fast_commit_certificate s entries cert = true ->
      recover_proposals s entries chunks shares = Some vector ->
      P vector) ->
    (forall s entries
        (cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)) chunks shares vector,
      fallback_commit_certificate_valid
        validators sign_fallback_entry sign_commit_entries
        valid_commit_vote
        s entries cert = true ->
      recover_proposals s entries chunks shares = Some vector ->
      P vector) ->
    mcp_local_state_vectors_satisfy P st ->
    mcp_net_handler
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
      fallback_decoded_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_chunk_message
      valid_vote_message valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      byzantine_net_handler now me src msg (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    mcp_local_state_vectors_satisfy P st'.
  Proof.
    unfold mcp_net_handler.
    destruct
      (honest_net_handler
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hfast_vector Hfallback_vector Hsatisfy Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_net_handler_vectors_satisfy
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ _ _ _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         P now me src msg st
         Hfast_vector Hfallback_vector Hsatisfy) as Hsatisfy'.
    rewrite Hhonest in Hsatisfy'.
    simpl in Hsatisfy'.
    exact Hsatisfy'.
  Qed.

  Lemma mcp_timer_handler_honest_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_local_state_vectors_satisfy P st ->
    mcp_timer_handler
      validators network_delta phase_gap proposal_root proposal_chunk
      proposal_merkle_proof fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input  try_fallback_metablock
      byzantine_timer_handler now me tm (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    mcp_local_state_vectors_satisfy P st'.
  Proof.
    unfold mcp_timer_handler.
    destruct
      (honest_timer_handler
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input  try_fallback_metablock
         now me tm st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hsatisfy Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_timer_handler_vectors_satisfy
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share
         fallback_decoded_root sign_proposal_root sign_entry
         sign_fallback_entry sign_fallback_slot  valid_fast_metablock
         valid_mvba_input  try_fallback_metablock P me now tm st
         Hsatisfy) as Hsatisfy'.
    rewrite Hhonest in Hsatisfy'.
    simpl in Hsatisfy'.
    exact Hsatisfy'.
  Qed.

  Lemma mcp_startup_handler_honest_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (me : Validator) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_local_state_vectors_satisfy P st ->
    mcp_startup_handler
      byzantine_startup_handler me (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    mcp_local_state_vectors_satisfy P st'.
  Proof.
    unfold mcp_startup_handler.
    destruct
      (honest_startup_handler me st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hsatisfy Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_startup_handler_vectors_satisfy
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert P me st Hsatisfy) as Hsatisfy'.
    rewrite Hhonest in Hsatisfy'.
    simpl in Hsatisfy'.
    exact Hsatisfy'.
  Qed.

  Lemma mcp_input_handler_honest_log_resolution_wf
      (me : Validator) (inp : McpInputT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      pv_slot vector = s) ->
    mcp_local_state_log_resolution_wf st ->
    mcp_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      byzantine_input_handler me inp (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    mcp_local_state_log_resolution_wf st'.
  Proof.
    unfold mcp_input_handler.
    destruct
      (honest_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hrecover_slot Hresolution Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_input_handler_log_resolution_wf
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _
         validators sign_fallback_entry sign_commit_entries valid_commit_vote decrypt_share recover_proposals fast_certificate_shares
         valid_fast_commit_certificate valid_mvba_input
         valid_mvba_certificate me inp st
         Hrecover_slot Hresolution) as Hresolution'.
    rewrite Hhonest in Hresolution'.
    simpl in Hresolution'.
    exact Hresolution'.
  Qed.

  Lemma mcp_net_handler_honest_log_resolution_wf
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT)) :
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      pv_slot vector = s) ->
    mcp_local_state_log_resolution_wf st ->
    mcp_net_handler
      validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
      fallback_decoded_root sign_entry sign_fallback_entry
      sign_fallback_slot sign_commit_entries valid_chunk_message
      valid_vote_message valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
      byzantine_net_handler now me src msg (McpHonestState st) =
      (outs, McpHonestState st', sent) ->
    mcp_local_state_log_resolution_wf st'.
  Proof.
    unfold mcp_net_handler.
    destruct
      (honest_net_handler
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st)
      as [[outs_h st_h] sent_h] eqn:Hhonest.
    intros Hrecover_slot Hresolution Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_net_handler_log_resolution_wf
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _ _ _ _
         validators phase_gap fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
         fallback_decoded_root sign_entry sign_fallback_entry
         sign_fallback_slot sign_commit_entries valid_chunk_message
         valid_vote_message valid_fast_metablock valid_commit_vote
         valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
         try_fast_commit_certificate try_fallback_metablock
         now me src msg st
         Hrecover_slot Hresolution) as Hresolution'.
    rewrite Hhonest in Hresolution'.
    simpl in Hresolution'.
    exact Hresolution'.
  Qed.

  Lemma mcp_timer_handler_honest_log_resolution_wf
      (now : LocalTime) (me : Validator) (tm : McpTimerT)
      (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_local_state_log_resolution_wf st ->
    mcp_timer_handler
      validators network_delta phase_gap proposal_root proposal_chunk
      proposal_merkle_proof fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input  try_fallback_metablock
      byzantine_timer_handler now me tm (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    mcp_local_state_log_resolution_wf st'.
  Proof.
    unfold mcp_timer_handler.
    destruct
      (honest_timer_handler
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         valid_fast_metablock valid_mvba_input  try_fallback_metablock
         now me tm st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hresolution Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_timer_handler_log_resolution_wf
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators network_delta phase_gap proposal_root proposal_chunk
         proposal_merkle_proof fallback_reencoded_chunk
         fallback_reencoded_merkle_proof decrypt_share
         fallback_decoded_root sign_proposal_root sign_entry
         sign_fallback_entry sign_fallback_slot  valid_fast_metablock
         valid_mvba_input  try_fallback_metablock me now tm st
         Hresolution) as Hresolution'.
    rewrite Hhonest in Hresolution'.
    simpl in Hresolution'.
    exact Hresolution'.
  Qed.

  Lemma mcp_startup_handler_honest_log_resolution_wf
      (me : Validator) (st st' : McpLocalStateT)
      (outs : list McpOutputT) (sent : list (Validator * McpMessageT))
      (timer_commands : list (timer_command McpTimerT)) :
    mcp_local_state_log_resolution_wf st ->
    mcp_startup_handler
      byzantine_startup_handler me (McpHonestState st) =
      (outs, McpHonestState st', sent, timer_commands) ->
    mcp_local_state_log_resolution_wf st'.
  Proof.
    unfold mcp_startup_handler.
    destruct
      (honest_startup_handler me st)
      as [[[outs_h st_h] sent_h] timer_commands_h] eqn:Hhonest.
    intros Hresolution Hhandler.
    inversion Hhandler; subst; clear Hhandler.
    pose proof
      (@honest_startup_handler_log_resolution_wf
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert me st Hresolution) as Hresolution'.
    rewrite Hhonest in Hresolution'.
    simpl in Hresolution'.
    exact Hresolution'.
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
    @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let CommitVoteRecordT : Type :=
    @CommitVoteRecord Validator Root Share Sig.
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
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.
  Let McpNodeStateT : Type :=
    @McpNodeState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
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
    SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> Chunk.
  Variable fallback_reencoded_merkle_proof :
    SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> MerkleProof.
  Variable decrypt_share : Validator -> SlotT -> Share.
  Variable recover_proposals :
    SlotT -> list EntryT -> list ChunkMessageT -> list (Validator * Share) ->
    option ProposalVectorT.
  Variable fast_certificate_shares : FastCommitCert -> list (Validator * Share).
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
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate try_fast_metablock
      try_fast_commit_certificate try_fallback_metablock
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
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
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
             FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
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
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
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
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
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
             FastCommitCert MvbaCert ByzantineData _ validators network_delta phase_gap proposal_root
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
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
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
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        pose proof
          (@honest_net_handler_log_extends
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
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
             validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        pose proof
          (@honest_input_handler_log_extends
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ _ _
             validators sign_fallback_entry sign_commit_entries valid_commit_vote decrypt_share recover_proposals fast_certificate_shares valid_fast_commit_certificate valid_mvba_input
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
             validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate h inp st)
          as [[outs_h st_h] sent_h] eqn:Hhonest.
        inversion Hhandler; subst; clear Hhandler.
        pose proof
          (@honest_input_handler_log_extends
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ _ _
             validators sign_fallback_entry sign_commit_entries valid_commit_vote decrypt_share recover_proposals fast_certificate_shares valid_fast_commit_certificate valid_mvba_input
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
             sign_fallback_entry sign_fallback_slot  valid_fast_metablock
             valid_mvba_input  try_fallback_metablock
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
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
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
           fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries valid_chunk_message
           valid_vote_message valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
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
           FastCommitCert MvbaCert _ _ _ _ _ _
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries valid_chunk_message
           valid_vote_message valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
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
           validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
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
           FastCommitCert MvbaCert _ _ _
           validators sign_fallback_entry sign_commit_entries valid_commit_vote decrypt_share recover_proposals fast_certificate_shares valid_fast_commit_certificate valid_mvba_input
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
           validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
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
           FastCommitCert MvbaCert _ _ _
           validators sign_fallback_entry sign_commit_entries valid_commit_vote decrypt_share recover_proposals fast_certificate_shares valid_fast_commit_certificate valid_mvba_input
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
            sign_fallback_entry sign_fallback_slot  valid_fast_metablock
            valid_mvba_input  try_fallback_metablock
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
           sign_fallback_entry sign_fallback_slot  valid_fast_metablock
           valid_mvba_input  try_fallback_metablock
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

  Lemma mcp_timed_step_opened_output_matches_post_state
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (st : McpLocalStateT) (opened : SlotT) :
    @timed_step McpTimedParamsT net net' ev ->
    tn_state net v = McpHonestState st ->
    @event_outputs McpTimedParamsT v (MOutputOpened opened) ev ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      slot_number_opened
        (slot_number opened) (mls_open_slots st') = true.
  Proof.
    intros Hstep Hstate Hout.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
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
        (@mcp_net_handler_honest_state_shape
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries valid_chunk_message
           valid_vote_message valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           byzantine_net_handler
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p) st outputs d sent
           Hhandler) as [st' Hd].
      subst d.
      pose proof
        (@mcp_net_handler_honest_no_opened_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries valid_chunk_message
           valid_vote_message valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           byzantine_net_handler
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p) st st'
           outputs sent opened Hhandler) as Hno_opened.
      exfalso.
      exact (Hno_opened Hin).
    }

    {
      destruct Hout as [Heq Hin].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (@mcp_input_handler_honest_state_shape
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate byzantine_input_handler
           h inp st outputs d sent Hhandler) as [st' Hd].
      subst d.
      exists st'.
      split.
      {
        rewrite update_node_state_eq.
        reflexivity.
      }
      exact
        (@mcp_input_handler_honest_opened_output_matches_state
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate byzantine_input_handler
           h inp st st' outputs sent opened Hhandler Hin).
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (@mcp_input_handler_honest_state_shape
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate byzantine_input_handler
           h inp st outputs d sent Hhandler) as [st' Hd].
      subst d.
      exists st'.
      split.
      {
        rewrite update_node_state_eq.
        reflexivity.
      }
      exact
        (@mcp_input_handler_honest_opened_output_matches_state
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate byzantine_input_handler
           h inp st st' outputs sent opened Hhandler Hin).
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (@mcp_startup_handler_honest_state_shape
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData
           byzantine_startup_handler h st outputs d sent
           timer_commands Hhandler) as [st' Hd].
      subst d.
      pose proof
        (@mcp_startup_handler_honest_no_opened_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData
           byzantine_startup_handler h st st' outputs sent
           timer_commands opened Hhandler) as Hno_opened.
      exfalso.
      exact (Hno_opened Hin).
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (@mcp_timer_handler_honest_state_shape
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ validators network_delta phase_gap proposal_root
           proposal_chunk proposal_merkle_proof fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           byzantine_timer_handler
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st outputs d sent
           timer_commands Hhandler) as [st' Hd].
      subst d.
      pose proof
        (@mcp_timer_handler_honest_no_opened_output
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
           (st_owner scheduled) (st_timer scheduled) st st'
           outputs sent timer_commands opened Hhandler) as Hno_opened.
      exfalso.
      exact (Hno_opened Hin).
    }
    all:
      contradiction.
  Qed.

  Lemma mcp_timed_step_opened_output_skips_lower_unresolved
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (st : McpLocalStateT)
      (opened : SlotT) (slot_no : nat) :
    @timed_step McpTimedParamsT net net' ev ->
    tn_state net v = McpHonestState st ->
    @event_outputs McpTimedParamsT v (MOutputOpened opened) ev ->
    1 <= slot_no ->
    slot_no < slot_number opened ->
    slot_number_opened slot_no (mls_open_slots st) = false ->
    slot_number_completed slot_no (mls_completed_slots st) = false ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      slot_number_skipped
        slot_no (mls_skipped_slots st') = true.
  Proof.
    intros Hstep Hstate Hout Hlower Hupper Hnot_opened Hnot_completed.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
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
        (@mcp_net_handler_honest_state_shape
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries valid_chunk_message
           valid_vote_message valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           byzantine_net_handler
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p) st outputs d sent
           Hhandler) as [st' Hd].
      subst d.
      pose proof
        (@mcp_net_handler_honest_no_opened_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries valid_chunk_message
           valid_vote_message valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           byzantine_net_handler
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p) st st'
           outputs sent opened Hhandler) as Hno_opened.
      exfalso.
      exact (Hno_opened Hin).
    }

    {
      destruct Hout as [Heq Hin].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (@mcp_input_handler_honest_state_shape
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate byzantine_input_handler
           h inp st outputs d sent Hhandler) as [st' Hd].
      subst d.
      exists st'.
      split.
      {
        rewrite update_node_state_eq.
        reflexivity.
      }
      exact
        (@mcp_input_handler_honest_opened_output_skips_lower_unresolved
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate byzantine_input_handler
           h inp st st' outputs sent opened slot_no Hhandler Hin
           Hlower Hupper Hnot_opened Hnot_completed).
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (@mcp_input_handler_honest_state_shape
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate byzantine_input_handler
           h inp st outputs d sent Hhandler) as [st' Hd].
      subst d.
      exists st'.
      split.
      {
        rewrite update_node_state_eq.
        reflexivity.
      }
      exact
        (@mcp_input_handler_honest_opened_output_skips_lower_unresolved
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate byzantine_input_handler
           h inp st st' outputs sent opened slot_no Hhandler Hin
           Hlower Hupper Hnot_opened Hnot_completed).
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (@mcp_startup_handler_honest_state_shape
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData
           byzantine_startup_handler h st outputs d sent
           timer_commands Hhandler) as [st' Hd].
      subst d.
      pose proof
        (@mcp_startup_handler_honest_no_opened_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData
           byzantine_startup_handler h st st' outputs sent
           timer_commands opened Hhandler) as Hno_opened.
      exfalso.
      exact (Hno_opened Hin).
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (@mcp_timer_handler_honest_state_shape
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ validators network_delta phase_gap proposal_root
           proposal_chunk proposal_merkle_proof fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           byzantine_timer_handler
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st outputs d sent
           timer_commands Hhandler) as [st' Hd].
      subst d.
      pose proof
        (@mcp_timer_handler_honest_no_opened_output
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
           (st_owner scheduled) (st_timer scheduled) st st'
           outputs sent timer_commands opened Hhandler) as Hno_opened.
      exfalso.
      exact (Hno_opened Hin).
    }
    all:
      contradiction.
  Qed.

  Lemma mcp_timed_step_completed_output_matches_post_state
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (st : McpLocalStateT) (slot_no : nat) :
    @timed_step McpTimedParamsT net net' ev ->
    tn_state net v = McpHonestState st ->
    @event_outputs McpTimedParamsT v (MOutputCompleted slot_no) ev ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      slot_number_completed slot_no (mls_completed_slots st') = true.
  Proof.
    intros Hstep Hstate Hout.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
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
        (@mcp_net_handler_honest_state_shape
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries valid_chunk_message
           valid_vote_message valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           byzantine_net_handler
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p) st outputs d sent
           Hhandler) as [st' Hd].
      subst d.
      exists st'.
      split.
      {
        rewrite update_node_state_eq.
        reflexivity.
      }
      exact
        (@mcp_net_handler_honest_completed_output_matches_state
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
           fallback_decoded_root sign_entry sign_fallback_entry
           sign_fallback_slot sign_commit_entries valid_chunk_message
           valid_vote_message valid_fast_metablock valid_commit_vote
           valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
           try_fast_commit_certificate try_fallback_metablock
           byzantine_net_handler
           (local_clock (tp_dst p) event_time)
           (tp_dst p) (tp_src p) (tp_body p) st st'
           outputs sent slot_no Hhandler Hin).
    }

    {
      destruct Hout as [Heq Hin].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (@mcp_input_handler_honest_state_shape
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate byzantine_input_handler
           h inp st outputs d sent Hhandler) as [st' Hd].
      subst d.
      exists st'.
      split.
      {
        rewrite update_node_state_eq.
        reflexivity.
      }
      exact
        (@mcp_input_handler_honest_completed_output_matches_state
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate byzantine_input_handler
           h inp st st' outputs sent slot_no Hhandler Hin).
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (@mcp_input_handler_honest_state_shape
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate byzantine_input_handler
           h inp st outputs d sent Hhandler) as [st' Hd].
      subst d.
      exists st'.
      split.
      {
        rewrite update_node_state_eq.
        reflexivity.
      }
      exact
        (@mcp_input_handler_honest_completed_output_matches_state
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ _ _
           validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
           valid_mvba_certificate byzantine_input_handler
           h inp st st' outputs sent slot_no Hhandler Hin).
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (@mcp_startup_handler_honest_state_shape
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData
           byzantine_startup_handler h st outputs d sent
           timer_commands Hhandler) as [st' Hd].
      subst d.
      pose proof
        (@mcp_startup_handler_honest_no_completed_output
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData
           byzantine_startup_handler h st st' outputs sent
           timer_commands slot_no Hhandler) as Hno_completed.
      exfalso.
      exact (Hno_completed Hin).
    }
    {
      destruct Hout as [Heq Hin].
      subst v.
      rewrite Hstate in Hhandler.
      cbn in Hhandler.
      destruct
        (@mcp_timer_handler_honest_state_shape
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData _ validators network_delta phase_gap proposal_root
           proposal_chunk proposal_merkle_proof fallback_reencoded_chunk
           fallback_reencoded_merkle_proof decrypt_share
           fallback_decoded_root sign_proposal_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           byzantine_timer_handler
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) (st_timer scheduled) st outputs d sent
           timer_commands Hhandler) as [st' Hd].
      subst d.
      pose proof
        (@mcp_timer_handler_honest_no_completed_output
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
           (st_owner scheduled) (st_timer scheduled) st st'
           outputs sent timer_commands slot_no Hhandler) as Hno_completed.
      exfalso.
      exact (Hno_completed Hin).
    }
    all:
      contradiction.
  Qed.

  Lemma mcp_timed_step_completed_slots_source_for_node
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (st st' : McpLocalStateT) :
    @timed_step McpTimedParamsT net net' ev ->
    tn_state net v = McpHonestState st ->
    tn_state net' v = McpHonestState st' ->
    forall slot_no,
      slot_number_completed slot_no (mls_completed_slots st') = true ->
      slot_number_completed slot_no (mls_completed_slots st) = true \/
      @event_outputs McpTimedParamsT v (MOutputCompleted slot_no) ev.
  Proof.
    intros Hstep Hstate Hpost slot_no Hcompleted.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      reduce_mcp_timed_handlers;
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_net_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             byzantine_net_handler
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st outputs d sent
             Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_net_handler_honest_completed_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             byzantine_net_handler
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st st'
             outputs sent Hhandler) as Hsource.
        unfold completed_slots_source in Hsource.
        destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
        {
          left.
          exact Hold.
        }
        {
          right.
          simpl.
          split; [reflexivity|exact Hout].
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
        exact Hcompleted.
      }
    }

    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_input_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_input_handler_honest_completed_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st st' outputs sent Hhandler) as Hsource.
        unfold completed_slots_source in Hsource.
        destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
        {
          left.
          exact Hold.
        }
        {
          right.
          simpl.
          split; [reflexivity|exact Hout].
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
        exact Hcompleted.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_input_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_input_handler_honest_completed_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st st' outputs sent Hhandler) as Hsource.
        unfold completed_slots_source in Hsource.
        destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
        {
          left.
          exact Hold.
        }
        {
          right.
          simpl.
          split; [reflexivity|exact Hout].
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
        exact Hcompleted.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_startup_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             byzantine_startup_handler h st outputs d sent
             timer_commands Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_startup_handler_honest_completed_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             byzantine_startup_handler h st st' outputs sent
             timer_commands Hhandler) as Hsource.
        unfold completed_slots_source in Hsource.
        destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
        {
          left.
          exact Hold.
        }
        {
          right.
          simpl.
          split; [reflexivity|exact Hout].
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
        exact Hcompleted.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_timer_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ validators network_delta phase_gap proposal_root
             proposal_chunk proposal_merkle_proof fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_proposal_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             byzantine_timer_handler
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st outputs d sent
             timer_commands Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_timer_handler_honest_completed_slots_source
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
             (st_owner scheduled) (st_timer scheduled) st st'
             outputs sent timer_commands Hhandler) as Hsource.
        unfold completed_slots_source in Hsource.
        destruct (Hsource slot_no Hcompleted) as [Hold | Hout].
        {
          left.
          exact Hold.
        }
        {
          right.
          simpl.
          split; [reflexivity|exact Hout].
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
        exact Hcompleted.
      }
    }
    all:
      rewrite Hstate in Hpost;
      inversion Hpost; subst st';
      left;
      exact Hcompleted.
  Qed.

  Lemma mcp_timed_step_opened_slots_source_for_node
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (st st' : McpLocalStateT) :
    @timed_step McpTimedParamsT net net' ev ->
    tn_state net v = McpHonestState st ->
    tn_state net' v = McpHonestState st' ->
    forall slot_no,
      slot_number_opened slot_no (mls_open_slots st') = true ->
      slot_number_opened slot_no (mls_open_slots st) = true \/
      exists opened,
        slot_number opened = slot_no /\
        @event_outputs McpTimedParamsT v (MOutputOpened opened) ev.
  Proof.
    intros Hstep Hstate Hpost slot_no Hopened.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      reduce_mcp_timed_handlers;
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_net_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             byzantine_net_handler
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st outputs d sent
             Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_net_handler_honest_opened_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             byzantine_net_handler
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st st'
             outputs sent Hhandler) as Hsource.
        unfold opened_slots_source in Hsource.
        destruct (Hsource slot_no Hopened)
          as [Hold | [opened [Hslot Hout]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists opened.
          split.
          {
            exact Hslot.
          }
          {
            simpl.
            split; [reflexivity|exact Hout].
          }
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
        exact Hopened.
      }
    }

    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_input_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_input_handler_honest_opened_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st st' outputs sent Hhandler) as Hsource.
        unfold opened_slots_source in Hsource.
        destruct (Hsource slot_no Hopened)
          as [Hold | [opened [Hslot Hout]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists opened.
          split.
          {
            exact Hslot.
          }
          {
            simpl.
            split; [reflexivity|exact Hout].
          }
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
        exact Hopened.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_input_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_input_handler_honest_opened_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st st' outputs sent Hhandler) as Hsource.
        unfold opened_slots_source in Hsource.
        destruct (Hsource slot_no Hopened)
          as [Hold | [opened [Hslot Hout]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists opened.
          split.
          {
            exact Hslot.
          }
          {
            simpl.
            split; [reflexivity|exact Hout].
          }
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
        exact Hopened.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_startup_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             byzantine_startup_handler h st outputs d sent
             timer_commands Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_startup_handler_honest_opened_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             byzantine_startup_handler h st st' outputs sent
             timer_commands Hhandler) as Hsource.
        unfold opened_slots_source in Hsource.
        destruct (Hsource slot_no Hopened)
          as [Hold | [opened [Hslot Hout]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists opened.
          split.
          {
            exact Hslot.
          }
          {
            simpl.
            split; [reflexivity|exact Hout].
          }
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
        exact Hopened.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_timer_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ validators network_delta phase_gap proposal_root
             proposal_chunk proposal_merkle_proof fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_proposal_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             byzantine_timer_handler
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st outputs d sent
             timer_commands Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_timer_handler_honest_opened_slots_source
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
             (st_owner scheduled) (st_timer scheduled) st st'
             outputs sent timer_commands Hhandler) as Hsource.
        unfold opened_slots_source in Hsource.
        destruct (Hsource slot_no Hopened)
          as [Hold | [opened [Hslot Hout]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists opened.
          split.
          {
            exact Hslot.
          }
          {
            simpl.
            split; [reflexivity|exact Hout].
          }
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
        exact Hopened.
      }
    }
    all:
      rewrite Hstate in Hpost;
      inversion Hpost; subst st';
      left;
      exact Hopened.
  Qed.

  Lemma mcp_timed_step_skipped_slots_source_for_node
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (st st' : McpLocalStateT) :
    @timed_step McpTimedParamsT net net' ev ->
    tn_state net v = McpHonestState st ->
    tn_state net' v = McpHonestState st' ->
    forall slot_no,
      slot_number_skipped slot_no (mls_skipped_slots st') = true ->
      slot_number_skipped slot_no (mls_skipped_slots st) = true \/
      exists opened,
        slot_no < slot_number opened /\
        slot_number_opened slot_no (mls_open_slots st) = false /\
        slot_number_completed slot_no (mls_completed_slots st) = false /\
        @event_outputs McpTimedParamsT v (MOutputOpened opened) ev.
  Proof.
    intros Hstep Hstate Hpost slot_no Hskipped.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      reduce_mcp_timed_handlers;
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_net_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             byzantine_net_handler
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st outputs d sent
             Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_net_handler_honest_skipped_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             byzantine_net_handler
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st st'
             outputs sent Hhandler) as Hsource.
        unfold skipped_slots_source in Hsource.
        destruct (Hsource slot_no Hskipped)
          as [Hold | [opened [Hlt [Hnot_opened [Hnot_completed Hout]]]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists opened.
          split; [exact Hlt|].
          split; [exact Hnot_opened|].
          split; [exact Hnot_completed|].
          simpl.
          split; [reflexivity|exact Hout].
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
        exact Hskipped.
      }
    }

    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_input_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_input_handler_honest_skipped_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st st' outputs sent Hhandler) as Hsource.
        unfold skipped_slots_source in Hsource.
        destruct (Hsource slot_no Hskipped)
          as [Hold | [opened [Hlt [Hnot_opened [Hnot_completed Hout]]]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists opened.
          split; [exact Hlt|].
          split; [exact Hnot_opened|].
          split; [exact Hnot_completed|].
          simpl.
          split; [reflexivity|exact Hout].
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
        exact Hskipped.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_input_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_input_handler_honest_skipped_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st st' outputs sent Hhandler) as Hsource.
        unfold skipped_slots_source in Hsource.
        destruct (Hsource slot_no Hskipped)
          as [Hold | [opened [Hlt [Hnot_opened [Hnot_completed Hout]]]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists opened.
          split; [exact Hlt|].
          split; [exact Hnot_opened|].
          split; [exact Hnot_completed|].
          simpl.
          split; [reflexivity|exact Hout].
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
        exact Hskipped.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_startup_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             byzantine_startup_handler h st outputs d sent
             timer_commands Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_startup_handler_honest_skipped_slots_source
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             byzantine_startup_handler h st st' outputs sent
             timer_commands Hhandler) as Hsource.
        unfold skipped_slots_source in Hsource.
        destruct (Hsource slot_no Hskipped)
          as [Hold | [opened [Hlt [Hnot_opened [Hnot_completed Hout]]]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists opened.
          split; [exact Hlt|].
          split; [exact Hnot_opened|].
          split; [exact Hnot_completed|].
          simpl.
          split; [reflexivity|exact Hout].
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
        exact Hskipped.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_timer_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ validators network_delta phase_gap proposal_root
             proposal_chunk proposal_merkle_proof fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_proposal_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             byzantine_timer_handler
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st outputs d sent
             timer_commands Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_timer_handler_honest_skipped_slots_source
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
             (st_owner scheduled) (st_timer scheduled) st st'
             outputs sent timer_commands Hhandler) as Hsource.
        unfold skipped_slots_source in Hsource.
        destruct (Hsource slot_no Hskipped)
          as [Hold | [opened [Hlt [Hnot_opened [Hnot_completed Hout]]]]].
        {
          left.
          exact Hold.
        }
        {
          right.
          exists opened.
          split; [exact Hlt|].
          split; [exact Hnot_opened|].
          split; [exact Hnot_completed|].
          simpl.
          split; [reflexivity|exact Hout].
        }
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        left.
        exact Hskipped.
      }
    }
    all:
      rewrite Hstate in Hpost;
      inversion Hpost; subst st';
      left;
      exact Hskipped.
  Qed.

  Lemma mcp_timed_step_completed_slots_preserved_for_node
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (st st' : McpLocalStateT) :
    @timed_step McpTimedParamsT net net' ev ->
    tn_state net v = McpHonestState st ->
    tn_state net' v = McpHonestState st' ->
    completed_slots_preserved st st'.
  Proof.
    intros Hstep Hstate Hpost slot_no Hcompleted.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      reduce_mcp_timed_handlers;
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_net_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             byzantine_net_handler
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st outputs d sent
             Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_net_handler_honest_completed_slots_preserved
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             byzantine_net_handler
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st st'
             outputs sent Hhandler) as Hpreserved.
        exact (Hpreserved slot_no Hcompleted).
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        exact Hcompleted.
      }
    }

    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_input_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_input_handler_honest_completed_slots_preserved
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st st' outputs sent Hhandler) as Hpreserved.
        exact (Hpreserved slot_no Hcompleted).
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        exact Hcompleted.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_input_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_input_handler_honest_completed_slots_preserved
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st st' outputs sent Hhandler) as Hpreserved.
        exact (Hpreserved slot_no Hcompleted).
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        exact Hcompleted.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_startup_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             byzantine_startup_handler h st outputs d sent
             timer_commands Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_startup_handler_honest_completed_slots_preserved
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             byzantine_startup_handler h st st' outputs sent
             timer_commands Hhandler) as Hpreserved.
        exact (Hpreserved slot_no Hcompleted).
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        exact Hcompleted.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_timer_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ validators network_delta phase_gap proposal_root
             proposal_chunk proposal_merkle_proof fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_proposal_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             byzantine_timer_handler
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st outputs d sent
             timer_commands Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_timer_handler_honest_completed_slots_preserved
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
             (st_owner scheduled) (st_timer scheduled) st st'
             outputs sent timer_commands Hhandler) as Hpreserved.
        exact (Hpreserved slot_no Hcompleted).
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        exact Hcompleted.
      }
    }
    all:
      rewrite Hstate in Hpost;
      inversion Hpost; subst st';
      exact Hcompleted.
  Qed.

  Lemma mcp_timed_step_opened_slots_preserved_for_node
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (st st' : McpLocalStateT) :
    @timed_step McpTimedParamsT net net' ev ->
    tn_state net v = McpHonestState st ->
    tn_state net' v = McpHonestState st' ->
    opened_slots_preserved st st'.
  Proof.
    intros Hstep Hstate Hpost slot_no Hopened.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      reduce_mcp_timed_handlers;
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_net_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             byzantine_net_handler
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st outputs d sent
             Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_net_handler_honest_opened_slots_preserved
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             byzantine_net_handler
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st st'
             outputs sent Hhandler) as Hpreserved.
        exact (Hpreserved slot_no Hopened).
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        exact Hopened.
      }
    }

    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_input_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_input_handler_honest_opened_slots_preserved
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st st' outputs sent Hhandler) as Hpreserved.
        exact (Hpreserved slot_no Hopened).
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        exact Hopened.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_input_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_input_handler_honest_opened_slots_preserved
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st st' outputs sent Hhandler) as Hpreserved.
        exact (Hpreserved slot_no Hopened).
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        exact Hopened.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_startup_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             byzantine_startup_handler h st outputs d sent
             timer_commands Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_startup_handler_honest_opened_slots_preserved
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             byzantine_startup_handler h st st' outputs sent
             timer_commands Hhandler) as Hpreserved.
        exact (Hpreserved slot_no Hopened).
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        exact Hopened.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_timer_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ validators network_delta phase_gap proposal_root
             proposal_chunk proposal_merkle_proof fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_proposal_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             byzantine_timer_handler
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st outputs d sent
             timer_commands Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_timer_handler_honest_opened_slots_preserved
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
             (st_owner scheduled) (st_timer scheduled) st st'
             outputs sent timer_commands Hhandler) as Hpreserved.
        exact (Hpreserved slot_no Hopened).
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        exact Hopened.
      }
    }
    all:
      rewrite Hstate in Hpost;
      inversion Hpost; subst st';
      exact Hopened.
  Qed.

  Lemma mcp_timed_step_skipped_slots_preserved_for_node
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (st st' : McpLocalStateT) :
    @timed_step McpTimedParamsT net net' ev ->
    tn_state net v = McpHonestState st ->
    tn_state net' v = McpHonestState st' ->
    skipped_slots_preserved st st'.
  Proof.
    intros Hstep Hstate Hpost slot_no Hskipped.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
      | net0 event_time pre post p Htime Hpackets
      | net0 event_time Htime ];
      reduce_mcp_timed_handlers;
      autorewrite with timed_network_state in *.
    {
      destruct (decide (v = tp_dst p)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_net_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             byzantine_net_handler
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st outputs d sent
             Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_net_handler_honest_skipped_slots_preserved
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             byzantine_net_handler
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st st'
             outputs sent Hhandler) as Hpreserved.
        exact (Hpreserved slot_no Hskipped).
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        exact Hskipped.
      }
    }

    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_input_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_input_handler_honest_skipped_slots_preserved
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st st' outputs sent Hhandler) as Hpreserved.
        exact (Hpreserved slot_no Hskipped).
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        exact Hskipped.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_input_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_input_handler_honest_skipped_slots_preserved
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st st' outputs sent Hhandler) as Hpreserved.
        exact (Hpreserved slot_no Hskipped).
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        exact Hskipped.
      }
    }
    {
      destruct (decide (v = h)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_startup_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             byzantine_startup_handler h st outputs d sent
             timer_commands Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_startup_handler_honest_skipped_slots_preserved
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData
             byzantine_startup_handler h st st' outputs sent
             timer_commands Hhandler) as Hpreserved.
        exact (Hpreserved slot_no Hskipped).
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        exact Hskipped.
      }
    }
    {
      destruct (decide (v = st_owner scheduled)) as [Heq | Hneq].
      {
        subst v.
        rewrite Hstate in Hhandler.
        cbn in Hhandler.
        destruct
          (@mcp_timer_handler_honest_state_shape
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert ByzantineData _ validators network_delta phase_gap proposal_root
             proposal_chunk proposal_merkle_proof fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share
             fallback_decoded_root sign_proposal_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             byzantine_timer_handler
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) (st_timer scheduled) st outputs d sent
             timer_commands Hhandler) as [st_d Hd].
        subst d.
        rewrite update_node_state_eq in Hpost.
        inversion Hpost; subst st_d; clear Hpost.
        pose proof
          (@mcp_timer_handler_honest_skipped_slots_preserved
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
             (st_owner scheduled) (st_timer scheduled) st st'
             outputs sent timer_commands Hhandler) as Hpreserved.
        exact (Hpreserved slot_no Hskipped).
      }
      {
        rewrite update_node_state_neq in Hpost by exact Hneq.
        rewrite Hstate in Hpost.
        inversion Hpost; subst st'.
        exact Hskipped.
      }
    }
    all:
      rewrite Hstate in Hpost;
      inversion Hpost; subst st';
      exact Hskipped.
  Qed.

  Lemma mcp_timed_step_star_completed_slots_source_for_node
      (net net' : McpNetworkT) (tr : list McpEventT)
      (v : Validator) (st st' : McpLocalStateT) :
    @timed_step_star McpTimedParamsT net net' tr ->
    tn_state net v = McpHonestState st ->
    tn_state net' v = McpHonestState st' ->
    forall slot_no,
      slot_number_completed slot_no (mls_completed_slots st') = true ->
      slot_number_completed slot_no (mls_completed_slots st) = true \/
      exists ev,
        In ev tr /\
        @event_outputs McpTimedParamsT
          v (MOutputCompleted slot_no) ev.
  Proof.
    intros Hstar.
    revert st st'.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros st0 st3 Hstate0 Hstate3 slot_no Hcompleted.
    {
      rewrite Hstate0 in Hstate3.
      inversion Hstate3; subst st3.
      left.
      exact Hcompleted.
    }
    {
      destruct
        (mcp_timed_step_preserves_honest_state_shape_for_node
           (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
           v Hstep Hstate0)
        as [st2 Hstate2].
      destruct (IH st2 st3 Hstate2 Hstate3 slot_no Hcompleted)
        as [Hcompleted_mid | [ev_done [Hin_done Hout_done]]].
      {
        destruct
          (mcp_timed_step_completed_slots_source_for_node
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) (st':=st2)
             v Hstep Hstate0 Hstate2 slot_no Hcompleted_mid)
          as [Hcompleted_initial | Hout_step].
        {
          left.
          exact Hcompleted_initial.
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
            exact Hout_step.
          }
        }
      }
      {
        right.
        exists ev_done.
        split.
        {
          simpl.
          right.
          exact Hin_done.
        }
        {
          exact Hout_done.
        }
      }
    }
  Qed.

  Lemma mcp_timed_step_star_opened_slots_source_for_node
      (net net' : McpNetworkT) (tr : list McpEventT)
      (v : Validator) (st st' : McpLocalStateT) :
    @timed_step_star McpTimedParamsT net net' tr ->
    tn_state net v = McpHonestState st ->
    tn_state net' v = McpHonestState st' ->
    forall slot_no,
      slot_number_opened slot_no (mls_open_slots st') = true ->
      slot_number_opened slot_no (mls_open_slots st) = true \/
      exists ev opened,
        In ev tr /\
        slot_number opened = slot_no /\
        @event_outputs McpTimedParamsT v (MOutputOpened opened) ev.
  Proof.
    intros Hstar.
    revert st st'.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros st0 st3 Hstate0 Hstate3 slot_no Hopened.
    {
      rewrite Hstate0 in Hstate3.
      inversion Hstate3; subst st3.
      left.
      exact Hopened.
    }
    {
      destruct
        (mcp_timed_step_preserves_honest_state_shape_for_node
           (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
           v Hstep Hstate0)
        as [st2 Hstate2].
      destruct (IH st2 st3 Hstate2 Hstate3 slot_no Hopened)
        as [Hopened_mid | [ev_done [opened_done
             [Hin_done [Hslot_done Hout_done]]]]].
      {
        destruct
          (mcp_timed_step_opened_slots_source_for_node
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) (st':=st2)
             v Hstep Hstate0 Hstate2 slot_no Hopened_mid)
          as [Hopened_initial | [opened_step [Hslot_step Hout_step]]].
        {
          left.
          exact Hopened_initial.
        }
        {
          right.
          exists ev.
          exists opened_step.
          split.
          {
            simpl.
            left.
            reflexivity.
          }
          split.
          {
            exact Hslot_step.
          }
          {
            exact Hout_step.
          }
        }
      }
      {
        right.
        exists ev_done.
        exists opened_done.
        split.
        {
          simpl.
          right.
          exact Hin_done.
        }
        split.
        {
          exact Hslot_done.
        }
        {
          exact Hout_done.
        }
      }
    }
  Qed.

  Lemma mcp_timed_step_star_completed_slots_preserved_for_node
      (net net' : McpNetworkT) (tr : list McpEventT)
      (v : Validator) (st st' : McpLocalStateT) :
    @timed_step_star McpTimedParamsT net net' tr ->
    tn_state net v = McpHonestState st ->
    tn_state net' v = McpHonestState st' ->
    completed_slots_preserved st st'.
  Proof.
    intros Hstar.
    revert st st'.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros st0 st3 Hstate0 Hstate3.
    {
      rewrite Hstate0 in Hstate3.
      inversion Hstate3; subst st3.
      apply completed_slots_preserved_refl.
    }
    {
      destruct
        (mcp_timed_step_preserves_honest_state_shape_for_node
           (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
           v Hstep Hstate0)
        as [st2 Hstate2].
      eapply completed_slots_preserved_trans.
      {
        eapply mcp_timed_step_completed_slots_preserved_for_node;
          eauto.
      }
      {
        apply IH; assumption.
      }
    }
  Qed.

  Lemma mcp_timed_step_star_opened_slots_preserved_for_node
      (net net' : McpNetworkT) (tr : list McpEventT)
      (v : Validator) (st st' : McpLocalStateT) :
    @timed_step_star McpTimedParamsT net net' tr ->
    tn_state net v = McpHonestState st ->
    tn_state net' v = McpHonestState st' ->
    opened_slots_preserved st st'.
  Proof.
    intros Hstar.
    revert st st'.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros st0 st3 Hstate0 Hstate3.
    {
      rewrite Hstate0 in Hstate3.
      inversion Hstate3; subst st3.
      apply opened_slots_preserved_refl.
    }
    {
      destruct
        (mcp_timed_step_preserves_honest_state_shape_for_node
           (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
           v Hstep Hstate0)
        as [st2 Hstate2].
      eapply opened_slots_preserved_trans.
      {
        eapply mcp_timed_step_opened_slots_preserved_for_node;
          eauto.
      }
      {
        apply IH; assumption.
      }
    }
  Qed.

  Lemma mcp_timed_step_star_skipped_slots_preserved_for_node
      (net net' : McpNetworkT) (tr : list McpEventT)
      (v : Validator) (st st' : McpLocalStateT) :
    @timed_step_star McpTimedParamsT net net' tr ->
    tn_state net v = McpHonestState st ->
    tn_state net' v = McpHonestState st' ->
    skipped_slots_preserved st st'.
  Proof.
    intros Hstar.
    revert st st'.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros st0 st3 Hstate0 Hstate3.
    {
      rewrite Hstate0 in Hstate3.
      inversion Hstate3; subst st3.
      apply skipped_slots_preserved_refl.
    }
    {
      destruct
        (mcp_timed_step_preserves_honest_state_shape_for_node
           (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
           v Hstep Hstate0)
        as [st2 Hstate2].
      eapply skipped_slots_preserved_trans.
      {
        eapply mcp_timed_step_skipped_slots_preserved_for_node;
          eauto.
      }
      {
        apply IH; assumption.
      }
    }
  Qed.

  Lemma mcp_timed_step_star_skipped_slots_source_for_node
      (net net' : McpNetworkT) (tr : list McpEventT)
      (v : Validator) (st st' : McpLocalStateT) :
    @timed_step_star McpTimedParamsT net net' tr ->
    tn_state net v = McpHonestState st ->
    tn_state net' v = McpHonestState st' ->
    forall slot_no,
      slot_number_skipped slot_no (mls_skipped_slots st') = true ->
      slot_number_skipped slot_no (mls_skipped_slots st) = true \/
      exists pre post ev_open net_before net_after st_before opened,
        tr = pre ++ ev_open :: post /\
        @timed_step_star McpTimedParamsT net net_before pre /\
        @timed_step McpTimedParamsT net_before net_after ev_open /\
        @timed_step_star McpTimedParamsT net_after net' post /\
        tn_state net_before v = McpHonestState st_before /\
        slot_no < slot_number opened /\
        slot_number_opened slot_no (mls_open_slots st_before) = false /\
        slot_number_completed slot_no
          (mls_completed_slots st_before) = false /\
        @event_outputs McpTimedParamsT v (MOutputOpened opened) ev_open.
  Proof.
    intros Hstar.
    revert st st'.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros st0 st3 Hstate0 Hstate3 slot_no Hskipped.
    {
      rewrite Hstate0 in Hstate3.
      inversion Hstate3; subst st3.
      left.
      exact Hskipped.
    }
    {
      destruct
        (mcp_timed_step_preserves_honest_state_shape_for_node
           (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
           v Hstep Hstate0)
        as [st2 Hstate2].
      destruct (IH st2 st3 Hstate2 Hstate3 slot_no Hskipped)
        as [Hskipped_mid | Hskipped_event].
      {
        destruct
          (mcp_timed_step_skipped_slots_source_for_node
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) (st':=st2)
             v Hstep Hstate0 Hstate2 slot_no Hskipped_mid)
          as [Hskipped_initial
             | [opened_step [Hlt_step [Hnot_opened_step
                [Hnot_completed_step Hout_step]]]]].
        {
          left.
          exact Hskipped_initial.
        }
        {
          right.
          exists [], tr', ev, net1, net2, st0, opened_step.
          split.
          {
            reflexivity.
          }
          split.
          {
            constructor.
          }
          split.
          {
            exact Hstep.
          }
          split.
          {
            exact Hstar.
          }
          split.
          {
            exact Hstate0.
          }
          repeat split; assumption.
        }
      }
      {
        destruct Hskipped_event as [pre Hskipped_event].
        destruct Hskipped_event as [post Hskipped_event].
        destruct Hskipped_event as [ev_open Hskipped_event].
        destruct Hskipped_event as [net_before Hskipped_event].
        destruct Hskipped_event as [net_after Hskipped_event].
        destruct Hskipped_event as [st_before Hskipped_event].
        destruct Hskipped_event as [opened Hskipped_event].
        destruct Hskipped_event as [Htr [Hprefix [Hopen_step Hrest]]].
        destruct Hrest as [Hsuffix [Hstate_before [Hlt Hrest]]].
        destruct Hrest as [Hnot_opened [Hnot_completed Hout_open]].
        right.
        exists (ev :: pre), post, ev_open.
        exists net_before, net_after, st_before, opened.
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
        split.
        {
          exact Hopen_step.
        }
        split.
        {
          exact Hsuffix.
        }
        split.
        {
          exact Hstate_before.
        }
        repeat split; assumption.
      }
    }
  Qed.

  Lemma mcp_timed_step_star_snoc
      (net1 net2 net3 : McpNetworkT)
      (tr : list McpEventT) (ev : McpEventT) :
    @timed_step_star McpTimedParamsT net1 net2 tr ->
    @timed_step McpTimedParamsT net2 net3 ev ->
    @timed_step_star McpTimedParamsT net1 net3 (tr ++ [ev]).
  Proof.
    intros Hstar Hstep.
    induction Hstar as
      [net
      | net_a net_b net_c ev_head tr_tail Hstep_head Hstar_tail IH ].
    {
      simpl.
      econstructor.
      {
        exact Hstep.
      }
      {
        constructor.
      }
    }
    {
      simpl.
      econstructor.
      {
        exact Hstep_head.
      }
      {
        exact (IH Hstep).
      }
    }
  Qed.

  Lemma mcp_timed_step_star_app
      (net1 net2 net3 : McpNetworkT)
      (tr1 tr2 : list McpEventT) :
    @timed_step_star McpTimedParamsT net1 net2 tr1 ->
    @timed_step_star McpTimedParamsT net2 net3 tr2 ->
    @timed_step_star McpTimedParamsT net1 net3 (tr1 ++ tr2).
  Proof.
    intros Hleft Hright.
    induction Hleft as
      [net
      | net_a net_b net_c ev_head tr_tail Hstep_head Htail IH ].
    {
      simpl.
      exact Hright.
    }
    {
      simpl.
      econstructor.
      {
        exact Hstep_head.
      }
      {
        exact (IH Hright).
      }
    }
  Qed.

  Lemma initial_mcp_local_state_wf :
    mcp_local_state_wf (@initial_mcp_local_state
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert).
  Proof.
    split.
    {
      simpl.
      exact I.
    }
    {
      intros pv Hin.
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma initial_mcp_local_state_uses_slots
      (slot_ok : SlotT -> Prop) :
    mcp_local_state_uses_slots slot_ok (@initial_mcp_local_state
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert).
  Proof.
    split.
    {
      intros pv Hin.
      simpl in Hin.
      contradiction.
    }
    {
      intros pv Hin.
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma initial_mcp_local_state_vectors_satisfy
      (P : ProposalVectorT -> Prop) :
    mcp_local_state_vectors_satisfy P (@initial_mcp_local_state
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert).
  Proof.
    split.
    {
      intros pv Hin.
      simpl in Hin.
      contradiction.
    }
    {
      intros pv Hin.
      simpl in Hin.
      contradiction.
    }
  Qed.

  Lemma initial_mcp_local_state_log_resolution_wf :
    mcp_local_state_log_resolution_wf (@initial_mcp_local_state
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert).
  Proof.
    split.
    {
      simpl.
      exact I.
    }
    {
      unfold finalized_vectors_cover_completed,
        completed_slots_have_finalized_vectors.
      simpl.
      intros slot_no Hcompleted _.
      discriminate.
    }
  Qed.

  Lemma mcp_timed_step_honest_local_state_wf_for_node
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (st : McpLocalStateT) :
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      proposal_vector_wf vector) ->
    @timed_step McpTimedParamsT net net' ev ->
    tn_state net v = McpHonestState st ->
    mcp_local_state_wf st ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      mcp_local_state_wf st'.
  Proof.
    intros Hrecover Hstep Hstate Hwf.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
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
             FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             byzantine_net_handler
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st outputs d sent
             Hhandler) as [st' Hd].
        exists st'.
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          eapply
            (@mcp_net_handler_honest_local_state_wf
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
               validators phase_gap fallback_reencoded_chunk
               fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
               fallback_decoded_root sign_entry sign_fallback_entry
               sign_fallback_slot sign_commit_entries valid_chunk_message
               valid_vote_message valid_fast_metablock valid_commit_vote
               valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
               try_fast_commit_certificate try_fallback_metablock
               byzantine_net_handler
               (local_clock (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p)
               st st' outputs sent); eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st' Hd].
        exists st'.
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          eapply
            (@mcp_input_handler_honest_local_state_wf
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
               valid_mvba_certificate byzantine_input_handler
               h inp st st' outputs sent); eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st' Hd].
        exists st'.
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          eapply
            (@mcp_input_handler_honest_local_state_wf
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
               valid_mvba_certificate byzantine_input_handler
               h inp st st' outputs sent); eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          inversion Hhandler; subst; clear Hhandler.
          exact Hwf.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
             FastCommitCert MvbaCert ByzantineData _ validators network_delta phase_gap proposal_root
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
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          eapply
            (@mcp_timer_handler_honest_local_state_wf
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ByzantineData _ validators network_delta phase_gap proposal_root
               proposal_chunk proposal_merkle_proof fallback_reencoded_chunk
               fallback_reencoded_merkle_proof decrypt_share
               fallback_decoded_root sign_proposal_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               byzantine_timer_handler
               (local_clock (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled)
               st st' outputs sent timer_commands); eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
      }
    }
    all:
      exists st;
      split; assumption.
  Qed.

  Lemma mcp_timed_step_star_honest_local_state_wf_for_node
      (net net' : McpNetworkT) (tr : list McpEventT)
      (v : Validator) (st : McpLocalStateT) :
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      proposal_vector_wf vector) ->
    @timed_step_star McpTimedParamsT net net' tr ->
    tn_state net v = McpHonestState st ->
    mcp_local_state_wf st ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      mcp_local_state_wf st'.
  Proof.
    intros Hrecover Hstar.
    revert st.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros st Hstate Hwf.
    {
      exists st.
      split; assumption.
    }
    {
      destruct
        (mcp_timed_step_honest_local_state_wf_for_node
           (net:=net1) (net':=net2) (ev:=ev) (st:=st)
           v Hrecover Hstep Hstate Hwf)
        as [st2 [Hstate2 Hwf2]].
      eapply IH; eauto.
    }
  Qed.

  Lemma mcp_timed_step_honest_local_state_uses_slots_for_node
      (slot_ok : SlotT -> Prop)
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (st : McpLocalStateT) :
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      pv_slot vector = s) ->
    (forall s entries cert,
      valid_fast_commit_certificate s entries cert = true ->
      slot_ok s) ->
    (forall s entries
        (cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)),
      fallback_commit_certificate_valid
        validators sign_fallback_entry sign_commit_entries
        valid_commit_vote
        s entries cert = true ->
      slot_ok s) ->
    (forall mb cert,
      valid_mvba_certificate mb cert = true ->
      slot_ok (metablock_slot mb)) ->
    (forall s,
      @event_input McpTimedParamsT v (MInputOpenSlot s) ev ->
      @event_outputs McpTimedParamsT v (MOutputOpened s) ev ->
      slot_ok s) ->
    @timed_step McpTimedParamsT net net' ev ->
    tn_state net v = McpHonestState st ->
    mcp_local_state_uses_slots slot_ok st ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      mcp_local_state_uses_slots slot_ok st'.
  Proof.
    intros Hrecover_slot Hfast_slot Hfallback_slot Hmvba_slot
      Hopen_inputs Hstep Hstate Huses.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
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
             FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             byzantine_net_handler
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st outputs d sent
             Hhandler) as [st' Hd].
        exists st'.
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          eapply
            (@mcp_net_handler_honest_local_state_uses_slots
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
               validators phase_gap fallback_reencoded_chunk
               fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
               fallback_decoded_root sign_entry sign_fallback_entry
               sign_fallback_slot sign_commit_entries valid_chunk_message
               valid_vote_message valid_fast_metablock valid_commit_vote
               valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
               try_fast_commit_certificate try_fallback_metablock
               byzantine_net_handler
               slot_ok
               (local_clock (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p)
               st st' outputs sent); eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st' Hd].
        exists st'.
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          eapply
            (@mcp_input_handler_honest_local_state_uses_slots
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
               valid_mvba_certificate byzantine_input_handler
               slot_ok h inp st st' outputs sent); eauto.
          intros opened Hinput Hopen_guard.
          eapply Hopen_inputs.
          {
            simpl.
            split.
            {
              reflexivity.
            }
            {
              exact Hinput.
            }
          }
          {
            simpl.
            split.
            {
              reflexivity.
            }
            {
              eapply
                (@mcp_input_handler_honest_open_guard_outputs_opened
                   Validator Payload Root Chunk MerkleProof Share Sig
                   FastCommitCert MvbaCert ByzantineData _ _ _
                   validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
                   sign_commit_entries valid_commit_vote valid_fast_commit_certificate
                   valid_mvba_input valid_mvba_certificate
                   byzantine_input_handler h opened st st' outputs sent).
              {
                exact Hopen_guard.
              }
              {
                rewrite Hinput in Hhandler.
                exact Hhandler.
              }
            }
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st' Hd].
        exists st'.
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          eapply
            (@mcp_input_handler_honest_local_state_uses_slots
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
               valid_mvba_certificate byzantine_input_handler
               slot_ok h inp st st' outputs sent); eauto.
          intros opened Hinput Hopen_guard.
          eapply Hopen_inputs.
          {
            simpl.
            split.
            {
              reflexivity.
            }
            {
              exact Hinput.
            }
          }
          {
            simpl.
            split.
            {
              reflexivity.
            }
            {
              eapply
                (@mcp_input_handler_honest_open_guard_outputs_opened
                   Validator Payload Root Chunk MerkleProof Share Sig
                   FastCommitCert MvbaCert ByzantineData _ _ _
                   validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
                   sign_commit_entries valid_commit_vote valid_fast_commit_certificate
                   valid_mvba_input valid_mvba_certificate
                   byzantine_input_handler h opened st st' outputs sent).
              {
                exact Hopen_guard.
              }
              {
                rewrite Hinput in Hhandler.
                exact Hhandler.
              }
            }
          }
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          eapply
            (@mcp_startup_handler_honest_local_state_uses_slots
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ByzantineData
               byzantine_startup_handler slot_ok h st st'
               outputs sent timer_commands); eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
             FastCommitCert MvbaCert ByzantineData _ validators network_delta phase_gap proposal_root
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
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          eapply
            (@mcp_timer_handler_honest_local_state_uses_slots
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ByzantineData _ validators network_delta phase_gap proposal_root
               proposal_chunk proposal_merkle_proof fallback_reencoded_chunk
               fallback_reencoded_merkle_proof decrypt_share
               fallback_decoded_root sign_proposal_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               byzantine_timer_handler
               slot_ok
               (local_clock (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled)
               st st' outputs sent timer_commands); eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
      }
    }
    all:
      exists st;
      split; assumption.
  Qed.

  Lemma mcp_timed_step_star_honest_local_state_uses_slots_for_node
      (slot_ok : SlotT -> Prop)
      (net net' : McpNetworkT) (tr : list McpEventT)
      (v : Validator) (st : McpLocalStateT) :
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      pv_slot vector = s) ->
    (forall s entries cert,
      valid_fast_commit_certificate s entries cert = true ->
      slot_ok s) ->
    (forall s entries
        (cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)),
      fallback_commit_certificate_valid
        validators sign_fallback_entry sign_commit_entries
        valid_commit_vote
        s entries cert = true ->
      slot_ok s) ->
    (forall mb cert,
      valid_mvba_certificate mb cert = true ->
      slot_ok (metablock_slot mb)) ->
    (forall ev s,
      In ev tr ->
      @event_input McpTimedParamsT v (MInputOpenSlot s) ev ->
      @event_outputs McpTimedParamsT v (MOutputOpened s) ev ->
      slot_ok s) ->
    @timed_step_star McpTimedParamsT net net' tr ->
    tn_state net v = McpHonestState st ->
    mcp_local_state_uses_slots slot_ok st ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      mcp_local_state_uses_slots slot_ok st'.
  Proof.
    intros Hrecover_slot Hfast_slot Hfallback_slot Hmvba_slot
      Hopen_inputs Hstar.
    revert st Hopen_inputs.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros st Hopen_inputs Hstate Huses.
    {
      exists st.
      split; assumption.
    }
    {
      destruct
        (mcp_timed_step_honest_local_state_uses_slots_for_node
           (slot_ok:=slot_ok)
           (net:=net1) (net':=net2) (ev:=ev) (st:=st)
           v Hrecover_slot Hfast_slot Hfallback_slot Hmvba_slot
           (fun s Hinput Houtput =>
              Hopen_inputs ev s (or_introl eq_refl) Hinput Houtput)
           Hstep Hstate Huses)
        as [st2 [Hstate2 Huses2]].
      eapply IH.
      {
        intros ev' s Hin Hinput Houtput.
        eapply Hopen_inputs.
        {
          right.
          exact Hin.
        }
        {
          exact Hinput.
        }
        {
          exact Houtput.
        }
      }
      {
        exact Hstate2.
      }
      exact Huses2.
    }
  Qed.

  Lemma mcp_timed_step_honest_local_state_vectors_satisfy_for_node
      (P : ProposalVectorT -> Prop)
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (st : McpLocalStateT) :
    (forall s entries cert chunks shares vector,
      valid_fast_commit_certificate s entries cert = true ->
      recover_proposals s entries chunks shares = Some vector ->
      P vector) ->
    (forall s entries
        (cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)) chunks shares vector,
      fallback_commit_certificate_valid
        validators sign_fallback_entry sign_commit_entries
        valid_commit_vote
        s entries cert = true ->
      recover_proposals s entries chunks shares = Some vector ->
      P vector) ->
    (forall mb cert chunks shares vector,
      valid_mvba_certificate mb cert = true ->
      recover_proposals (metablock_slot mb) (metablock_entries mb) chunks shares = Some vector ->
      P vector) ->
    @timed_step McpTimedParamsT net net' ev ->
    tn_state net v = McpHonestState st ->
    mcp_local_state_vectors_satisfy P st ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      mcp_local_state_vectors_satisfy P st'.
  Proof.
    intros Hfast_vector Hfallback_vector Hmvba_vector Hstep Hstate Hsatisfy.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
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
             FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             byzantine_net_handler
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st outputs d sent
             Hhandler) as [st' Hd].
        exists st'.
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          eapply
            (@mcp_net_handler_honest_vectors_satisfy
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
               validators phase_gap fallback_reencoded_chunk
               fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
               fallback_decoded_root sign_entry sign_fallback_entry
               sign_fallback_slot sign_commit_entries valid_chunk_message
               valid_vote_message valid_fast_metablock valid_commit_vote
               valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
               try_fast_commit_certificate try_fallback_metablock
               byzantine_net_handler
               P
               (local_clock (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p)
               st st' outputs sent); eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st' Hd].
        exists st'.
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          eapply
            (@mcp_input_handler_honest_vectors_satisfy
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
               valid_mvba_certificate byzantine_input_handler
               P h inp st st' outputs sent); eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st' Hd].
        exists st'.
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          eapply
            (@mcp_input_handler_honest_vectors_satisfy
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
               valid_mvba_certificate byzantine_input_handler
               P h inp st st' outputs sent); eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          eapply
            (@mcp_startup_handler_honest_vectors_satisfy
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ByzantineData
               byzantine_startup_handler P h st st'
               outputs sent timer_commands); eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
             FastCommitCert MvbaCert ByzantineData _ validators network_delta phase_gap proposal_root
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
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          eapply
            (@mcp_timer_handler_honest_vectors_satisfy
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ByzantineData _ validators network_delta phase_gap proposal_root
               proposal_chunk proposal_merkle_proof fallback_reencoded_chunk
               fallback_reencoded_merkle_proof decrypt_share
               fallback_decoded_root sign_proposal_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               byzantine_timer_handler
               P
               (local_clock (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled)
               st st' outputs sent timer_commands); eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
      }
    }
    all:
      exists st;
      split; assumption.
  Qed.

  Lemma mcp_timed_step_star_honest_local_state_vectors_satisfy_for_node
      (P : ProposalVectorT -> Prop)
      (net net' : McpNetworkT) (tr : list McpEventT)
      (v : Validator) (st : McpLocalStateT) :
    (forall s entries cert chunks shares vector,
      valid_fast_commit_certificate s entries cert = true ->
      recover_proposals s entries chunks shares = Some vector ->
      P vector) ->
    (forall s entries
        (cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)) chunks shares vector,
      fallback_commit_certificate_valid
        validators sign_fallback_entry sign_commit_entries
        valid_commit_vote
        s entries cert = true ->
      recover_proposals s entries chunks shares = Some vector ->
      P vector) ->
    (forall mb cert chunks shares vector,
      valid_mvba_certificate mb cert = true ->
      recover_proposals (metablock_slot mb) (metablock_entries mb) chunks shares = Some vector ->
      P vector) ->
    @timed_step_star McpTimedParamsT net net' tr ->
    tn_state net v = McpHonestState st ->
    mcp_local_state_vectors_satisfy P st ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      mcp_local_state_vectors_satisfy P st'.
  Proof.
    intros Hfast_vector Hfallback_vector Hmvba_vector Hstar.
    revert st.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros st Hstate Hsatisfy.
    {
      exists st.
      split; assumption.
    }
    {
      destruct
        (mcp_timed_step_honest_local_state_vectors_satisfy_for_node
           (P:=P)
           (net:=net1) (net':=net2) (ev:=ev) (st:=st)
           v Hfast_vector Hfallback_vector Hmvba_vector
           Hstep Hstate Hsatisfy)
        as [st2 [Hstate2 Hsatisfy2]].
      eapply IH; eauto.
    }
  Qed.

  Lemma mcp_timed_step_honest_local_state_log_resolution_wf_for_node
      (net net' : McpNetworkT) (ev : McpEventT)
      (v : Validator) (st : McpLocalStateT) :
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      pv_slot vector = s) ->
    @timed_step McpTimedParamsT net net' ev ->
    tn_state net v = McpHonestState st ->
    mcp_local_state_log_resolution_wf st ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      mcp_local_state_log_resolution_wf st'.
  Proof.
    intros Hrecover_slot Hstep Hstate Hresolution.
    destruct Hstep as
      [ net0 event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted_dst Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted_h Hhandler Htimer_commands_empty Htag
      | net0 event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted_h Hhandler Htimer_commands Htag
      | net0 event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted_owner Hdeadline Hhandler Htag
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
             FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
             validators phase_gap fallback_reencoded_chunk
             fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
             fallback_decoded_root sign_entry sign_fallback_entry
             sign_fallback_slot sign_commit_entries valid_chunk_message
             valid_vote_message valid_fast_metablock valid_commit_vote
             valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
             try_fast_commit_certificate try_fallback_metablock
             byzantine_net_handler
             (local_clock (tp_dst p) event_time)
             (tp_dst p) (tp_src p) (tp_body p) st outputs d sent
             Hhandler) as [st' Hd].
        exists st'.
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          eapply
            (@mcp_net_handler_honest_log_resolution_wf
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ByzantineData _ _ _ _ _ _
               validators phase_gap fallback_reencoded_chunk
               fallback_reencoded_merkle_proof decrypt_share recover_proposals fast_certificate_shares
               fallback_decoded_root sign_entry sign_fallback_entry
               sign_fallback_slot sign_commit_entries valid_chunk_message
               valid_vote_message valid_fast_metablock valid_commit_vote
               valid_fast_commit_certificate valid_fallback_vote valid_mvba_input try_fast_metablock
               try_fast_commit_certificate try_fallback_metablock
               byzantine_net_handler
               (local_clock (tp_dst p) event_time)
               (tp_dst p) (tp_src p) (tp_body p)
               st st' outputs sent); eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st' Hd].
        exists st'.
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          eapply
            (@mcp_input_handler_honest_log_resolution_wf
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
               valid_mvba_certificate byzantine_input_handler
               h inp st st' outputs sent); eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
             FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
             valid_mvba_certificate byzantine_input_handler
             h inp st outputs d sent Hhandler) as [st' Hd].
        exists st'.
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          eapply
            (@mcp_input_handler_honest_log_resolution_wf
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ByzantineData _ _ _ validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote valid_fast_commit_certificate valid_mvba_input
               valid_mvba_certificate byzantine_input_handler
               h inp st st' outputs sent); eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          eapply
            (@mcp_startup_handler_honest_log_resolution_wf
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ByzantineData
               byzantine_startup_handler h st st'
               outputs sent timer_commands); eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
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
             FastCommitCert MvbaCert ByzantineData _ validators network_delta phase_gap proposal_root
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
        split.
        {
          exact Hd.
        }
        {
          rewrite Hd in Hhandler.
          eapply
            (@mcp_timer_handler_honest_log_resolution_wf
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ByzantineData _ validators network_delta phase_gap proposal_root
               proposal_chunk proposal_merkle_proof fallback_reencoded_chunk
               fallback_reencoded_merkle_proof decrypt_share
               fallback_decoded_root sign_proposal_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               byzantine_timer_handler
               (local_clock (st_owner scheduled) event_time)
               (st_owner scheduled) (st_timer scheduled)
               st st' outputs sent timer_commands); eauto.
        }
      }
      {
        rewrite update_node_state_neq by exact Hneq.
        exists st.
        split; assumption.
      }
    }
    all:
      exists st;
      split; assumption.
  Qed.

  Lemma mcp_timed_step_star_honest_local_state_log_resolution_wf_for_node
      (net net' : McpNetworkT) (tr : list McpEventT)
      (v : Validator) (st : McpLocalStateT) :
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      pv_slot vector = s) ->
    @timed_step_star McpTimedParamsT net net' tr ->
    tn_state net v = McpHonestState st ->
    mcp_local_state_log_resolution_wf st ->
    exists st',
      tn_state net' v = McpHonestState st' /\
      mcp_local_state_log_resolution_wf st'.
  Proof.
    intros Hrecover_slot Hstar.
    revert st.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros st Hstate Hresolution.
    {
      exists st.
      split; assumption.
    }
    {
      destruct
        (mcp_timed_step_honest_local_state_log_resolution_wf_for_node
           (net:=net1) (net':=net2) (ev:=ev) (st:=st)
           v Hrecover_slot Hstep Hstate Hresolution)
        as [st2 [Hstate2 Hresolution2]].
      eapply IH; eauto.
    }
  Qed.

  Lemma mcp_timed_step_star_preserves_honest_state_shape_for_node
      (net net' : McpNetworkT) (tr : list McpEventT)
      (v : Validator) (st : McpLocalStateT) :
    @timed_step_star McpTimedParamsT net net' tr ->
    tn_state net v = McpHonestState st ->
    exists st',
      tn_state net' v = McpHonestState st'.
  Proof.
    intros Hstar.
    revert st.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros st Hstate.
    {
      eexists.
      exact Hstate.
    }
    {
      destruct
        (mcp_timed_step_preserves_honest_state_shape_for_node
           (net:=net1) (net':=net2) (ev:=ev) (st:=st)
           v Hstep Hstate)
        as [st2 Hstate2].
      eapply IH.
      exact Hstate2.
    }
  Qed.

  Lemma mcp_timed_step_star_honest_log_extends_for_node
      (net net' : McpNetworkT) (tr : list McpEventT)
      (v : Validator) (st st' : McpLocalStateT) :
    @timed_step_star McpTimedParamsT net net' tr ->
    tn_state net v = McpHonestState st ->
    tn_state net' v = McpHonestState st' ->
    log_extends (mls_log st) (mls_log st').
  Proof.
    intros Hstar.
    revert st st'.
    induction Hstar as
      [net0
      | net1 net2 net3 ev tr' Hstep Hstar IH ];
      intros st0 st3 Hstate0 Hstate3.
    {
      rewrite Hstate0 in Hstate3.
      inversion Hstate3; subst; clear Hstate3.
      apply log_extends_refl.
    }
    {
      destruct
        (mcp_timed_step_preserves_honest_state_shape_for_node
           (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
           v Hstep Hstate0)
        as [st2 Hstate2].
      pose proof
        (mcp_timed_step_honest_log_extends_for_node
           (net:=net1) (net':=net2) (ev:=ev)
           (st:=st0) (st':=st2) v Hstep Hstate0 Hstate2)
        as Hstep_extends.
      pose proof (IH st2 st3 Hstate2 Hstate3) as Hsuffix_extends.
      eapply log_extends_trans; eauto.
    }
  Qed.

  Theorem mcp_timed_trace_log_outputs_append_only
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator)
      (ev_earlier ev_later : McpEventT)
      (log_earlier log_later : McpLogT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    node_is_honest v = true ->
    In ev_earlier tr ->
    In ev_later tr ->
    te_time ev_earlier <= te_time ev_later ->
    @event_outputs McpTimedParamsT
      v (MOutputLog log_earlier) ev_earlier ->
    @event_outputs McpTimedParamsT
      v (MOutputLog log_later) ev_later ->
    log_extends log_earlier log_later.
  Proof.
    intros Hexec Hhonest Hin_earlier Hin_later Htime
      Hout_earlier Hout_later.
    unfold initialized_timed_execution in Hexec.
    pose proof
      (@timed_step_star_event_step
         McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev_earlier
         Hexec Hin_earlier)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep_earlier Hsuffix]]]]]]].
    subst tr.
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_preserves_honest_state_shape_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before) (tr:=pre)
         (st:=initial_mcp_local_state) v Hprefix Hinit_state)
      as [st_before_earlier Hstate_before_earlier].
    change
      (@event_outputs McpTimedParamsT
         v (MOutputLog log_earlier) ev_earlier)
      in Hout_earlier.
    destruct
      (mcp_timed_step_log_output_matches_post_state
         (net:=net_before) (net':=net_after) (ev:=ev_earlier)
         (st:=st_before_earlier)
         v log_earlier Hstep_earlier Hstate_before_earlier
         Hout_earlier)
      as [st_after_earlier
        [Hstate_after_earlier [Hlog_earlier Hstep_log_extends]]].
    apply List.in_app_or in Hin_later.
    destruct Hin_later as [Hin_later_pre | Hin_later_here_or_post].
    {
      pose proof
        (@event_time_in_timed_step_star_bounds
           McpTimedParamsT
           (@timed_init_network McpTimedParamsT) net_before
           pre ev_later Hprefix Hin_later_pre)
        as [_ Hlater_before].
      destruct (timed_step_time Hstep_earlier)
        as [Hearlier_after _].
      lia.
    }
    simpl in Hin_later_here_or_post.
    destruct Hin_later_here_or_post as [Heq_later | Hin_later_post].
    {
      subst ev_later.
      change
        (@event_outputs McpTimedParamsT
           v (MOutputLog log_later) ev_earlier)
        in Hout_later.
      destruct
        (mcp_timed_step_log_output_matches_post_state
           (net:=net_before) (net':=net_after) (ev:=ev_earlier)
           (st:=st_before_earlier)
           v log_later Hstep_earlier Hstate_before_earlier Hout_later)
        as [st_after_later
          [Hstate_after_later [Hlog_later _]]].
      rewrite Hlog_earlier, Hlog_later.
      rewrite Hstate_after_earlier in Hstate_after_later.
      inversion Hstate_after_later; subst; clear Hstate_after_later.
      apply log_extends_refl.
    }
    {
      pose proof
        (@timed_step_star_event_step
           McpTimedParamsT net_after net post ev_later
           Hsuffix Hin_later_post)
        as [mid [post' [net_before_later [net_after_later
          [Hpost [Hmiddle [Hstep_later Hsuffix_later]]]]]]].
      destruct
        (mcp_timed_step_star_preserves_honest_state_shape_for_node
           (net:=net_after) (net':=net_before_later) (tr:=mid)
           (st:=st_after_earlier)
           v Hmiddle Hstate_after_earlier)
        as [st_before_later Hstate_before_later].
      pose proof
        (mcp_timed_step_star_honest_log_extends_for_node
           (net:=net_after) (net':=net_before_later) (tr:=mid)
           (st:=st_after_earlier) (st':=st_before_later)
           v
           Hmiddle Hstate_after_earlier Hstate_before_later)
        as Hmiddle_extends.
      change
        (@event_outputs McpTimedParamsT
           v (MOutputLog log_later) ev_later)
        in Hout_later.
      destruct
        (mcp_timed_step_log_output_matches_post_state
           (net:=net_before_later) (net':=net_after_later) (ev:=ev_later)
           (st:=st_before_later)
           v log_later
           Hstep_later Hstate_before_later Hout_later)
        as [st_after_later
          [Hstate_after_later [Hlog_later Hlater_extends]]].
      rewrite Hlog_earlier, Hlog_later.
      eapply log_extends_trans.
      {
        exact Hmiddle_extends.
      }
      {
        exact Hlater_extends.
      }
    }
  Qed.

  Theorem mcp_timed_trace_log_outputs_wf
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (ev : McpEventT) (log : McpLogT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    node_is_honest v = true ->
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      proposal_vector_wf vector) ->
    In ev tr ->
    @event_outputs McpTimedParamsT v (MOutputLog log) ev ->
    log_wf log.
  Proof.
    intros Hexec Hhonest Hrecover Hin Hout.
    unfold initialized_timed_execution in Hexec.
    pose proof
      (@timed_step_star_event_step
         McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev
         Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    subst tr.
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_honest_local_state_wf_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before) (tr:=pre)
         (st:=initial_mcp_local_state) v Hrecover Hprefix
         Hinit_state initial_mcp_local_state_wf)
      as [st_before [Hstate_before Hwf_before]].
    change
      (@event_outputs McpTimedParamsT
         v (MOutputLog log) ev)
      in Hout.
    destruct
      (mcp_timed_step_honest_local_state_wf_for_node
         (net:=net_before) (net':=net_after) (ev:=ev)
         (st:=st_before) v Hrecover Hstep Hstate_before Hwf_before)
      as [st_after [Hstate_after Hwf_after]].
    destruct
      (mcp_timed_step_log_output_matches_post_state
         (net:=net_before) (net':=net_after) (ev:=ev)
         (st:=st_before) v log Hstep Hstate_before Hout)
      as [st_after_log [Hstate_after_log [Hlog _]]].
    rewrite Hstate_after in Hstate_after_log.
    injection Hstate_after_log as Hstate_after_log_eq.
    subst st_after_log.
    rewrite Hlog.
    exact (proj1 Hwf_after).
  Qed.

  Theorem mcp_timed_trace_log_outputs_use_slots
      (slot_ok : SlotT -> Prop)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (ev : McpEventT) (log : McpLogT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    node_is_honest v = true ->
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      pv_slot vector = s) ->
    (forall s entries cert,
      valid_fast_commit_certificate s entries cert = true ->
      slot_ok s) ->
    (forall s entries
        (cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)),
      fallback_commit_certificate_valid
        validators sign_fallback_entry sign_commit_entries
        valid_commit_vote
        s entries cert = true ->
      slot_ok s) ->
    (forall mb cert,
      valid_mvba_certificate mb cert = true ->
      slot_ok (metablock_slot mb)) ->
    (forall ev s,
      In ev tr ->
      @event_input McpTimedParamsT v (MInputOpenSlot s) ev ->
      @event_outputs McpTimedParamsT v (MOutputOpened s) ev ->
      slot_ok s) ->
    In ev tr ->
    @event_outputs McpTimedParamsT v (MOutputLog log) ev ->
    log_uses_slots slot_ok log.
  Proof.
    intros Hexec Hhonest Hrecover_slot Hfast_slot Hfallback_slot
      Hmvba_slot Hopen_inputs Hin Hout.
    unfold initialized_timed_execution in Hexec.
    pose proof
      (@timed_step_star_event_step
         McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev
         Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    subst tr.
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_honest_local_state_uses_slots_for_node
         (slot_ok:=slot_ok)
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before) (tr:=pre)
         (st:=initial_mcp_local_state) v Hrecover_slot Hfast_slot
         Hfallback_slot Hmvba_slot
         (fun ev' s Hin' Hinput Houtput =>
            Hopen_inputs ev' s
              (in_or_app pre (ev :: post) ev'
                 (or_introl Hin'))
              Hinput Houtput)
         Hprefix Hinit_state
         (initial_mcp_local_state_uses_slots slot_ok))
      as [st_before [Hstate_before Huses_before]].
    change
      (@event_outputs McpTimedParamsT
         v (MOutputLog log) ev)
      in Hout.
    destruct
      (mcp_timed_step_honest_local_state_uses_slots_for_node
         (slot_ok:=slot_ok)
         (net:=net_before) (net':=net_after) (ev:=ev)
         (st:=st_before) v Hrecover_slot Hfast_slot Hfallback_slot
         Hmvba_slot
         (fun s Hinput Houtput =>
            Hopen_inputs ev s Hin Hinput Houtput)
         Hstep Hstate_before Huses_before)
      as [st_after [Hstate_after Huses_after]].
    destruct
      (mcp_timed_step_log_output_matches_post_state
         (net:=net_before) (net':=net_after) (ev:=ev)
         (st:=st_before) v log Hstep Hstate_before Hout)
      as [st_after_log [Hstate_after_log [Hlog _]]].
    rewrite Hstate_after in Hstate_after_log.
    injection Hstate_after_log as Hstate_after_log_eq.
    subst st_after_log.
    rewrite Hlog.
    exact (proj1 Huses_after).
  Qed.

  Theorem mcp_timed_trace_log_outputs_vectors_satisfy
      (P : ProposalVectorT -> Prop)
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (ev : McpEventT) (log : McpLogT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    node_is_honest v = true ->
    (forall s entries cert chunks shares vector,
      valid_fast_commit_certificate s entries cert = true ->
      recover_proposals s entries chunks shares = Some vector ->
      P vector) ->
    (forall s entries
        (cert : list (@FallbackCommitVoteRecord Validator Root Share Sig)) chunks shares vector,
      fallback_commit_certificate_valid
        validators sign_fallback_entry sign_commit_entries
        valid_commit_vote
        s entries cert = true ->
      recover_proposals s entries chunks shares = Some vector ->
      P vector) ->
    (forall mb cert chunks shares vector,
      valid_mvba_certificate mb cert = true ->
      recover_proposals (metablock_slot mb) (metablock_entries mb) chunks shares = Some vector ->
      P vector) ->
    In ev tr ->
    @event_outputs McpTimedParamsT v (MOutputLog log) ev ->
    log_vectors_satisfy P log.
  Proof.
    intros Hexec Hhonest Hfast_vector Hfallback_vector Hmvba_vector Hin Hout.
    unfold initialized_timed_execution in Hexec.
    pose proof
      (@timed_step_star_event_step
         McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev
         Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    subst tr.
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_honest_local_state_vectors_satisfy_for_node
         (P:=P)
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before) (tr:=pre)
         (st:=initial_mcp_local_state) v
         Hfast_vector Hfallback_vector Hmvba_vector Hprefix Hinit_state
         (initial_mcp_local_state_vectors_satisfy P))
      as [st_before [Hstate_before Hsatisfy_before]].
    change
      (@event_outputs McpTimedParamsT
         v (MOutputLog log) ev)
      in Hout.
    destruct
      (mcp_timed_step_honest_local_state_vectors_satisfy_for_node
         (P:=P)
         (net:=net_before) (net':=net_after) (ev:=ev)
         (st:=st_before) v Hfast_vector Hfallback_vector Hmvba_vector
         Hstep Hstate_before Hsatisfy_before)
      as [st_after [Hstate_after Hsatisfy_after]].
    destruct
      (mcp_timed_step_log_output_matches_post_state
         (net:=net_before) (net':=net_after) (ev:=ev)
         (st:=st_before) v log Hstep Hstate_before Hout)
      as [st_after_log [Hstate_after_log [Hlog _]]].
    rewrite Hstate_after in Hstate_after_log.
    injection Hstate_after_log as Hstate_after_log_eq.
    subst st_after_log.
    rewrite Hlog.
    exact (proj1 Hsatisfy_after).
  Qed.

  Theorem mcp_timed_trace_log_outputs_resolution_wf
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (ev : McpEventT) (log : McpLogT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    node_is_honest v = true ->
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      pv_slot vector = s) ->
    In ev tr ->
    @event_outputs McpTimedParamsT v (MOutputLog log) ev ->
    exists (completed skipped : list nat) (finalized : list ProposalVectorT),
      log_slots_resolved log completed skipped /\
      completed_slots_have_finalized_vectors completed skipped finalized.
  Proof.
    intros Hexec Hhonest Hrecover_slot Hin Hout.
    unfold initialized_timed_execution in Hexec.
    pose proof
      (@timed_step_star_event_step
         McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev
         Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    subst tr.
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_honest_local_state_log_resolution_wf_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before) (tr:=pre)
         (st:=initial_mcp_local_state) v
         Hrecover_slot Hprefix Hinit_state
         initial_mcp_local_state_log_resolution_wf)
      as [st_before [Hstate_before Hresolution_before]].
    change
      (@event_outputs McpTimedParamsT
         v (MOutputLog log) ev)
      in Hout.
    destruct
      (mcp_timed_step_honest_local_state_log_resolution_wf_for_node
         (net:=net_before) (net':=net_after) (ev:=ev)
         (st:=st_before) v Hrecover_slot Hstep Hstate_before
         Hresolution_before)
      as [st_after [Hstate_after Hresolution_after]].
    destruct
      (mcp_timed_step_log_output_matches_post_state
         (net:=net_before) (net':=net_after) (ev:=ev)
         (st:=st_before) v log Hstep Hstate_before Hout)
      as [st_after_log [Hstate_after_log [Hlog _]]].
    rewrite Hstate_after in Hstate_after_log.
    injection Hstate_after_log as Hstate_after_log_eq.
    subst st_after_log.
    rewrite Hlog.
    exists (mls_completed_slots st_after).
    exists (mls_skipped_slots st_after).
    exists (mls_finalized_vectors st_after).
    exact Hresolution_after.
  Qed.

  Theorem mcp_timed_trace_log_outputs_resolution_observed
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (ev : McpEventT) (log : McpLogT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    node_is_honest v = true ->
    (forall s entries chunks shares vector,
      recover_proposals s entries chunks shares = Some vector ->
      pv_slot vector = s) ->
    In ev tr ->
    @event_outputs McpTimedParamsT v (MOutputLog log) ev ->
    exists (completed skipped : list nat) (finalized : list ProposalVectorT),
      log_slots_resolved log completed skipped /\
      completed_slots_have_finalized_vectors completed skipped finalized /\
      (forall slot_no,
        slot_number_completed slot_no completed = true ->
        exists ev_completed,
          In ev_completed tr /\
          te_time ev_completed <= te_time ev /\
          @event_outputs McpTimedParamsT
            v (MOutputCompleted slot_no) ev_completed) /\
      forall slot_no,
        slot_number_skipped slot_no skipped = true ->
        exists (pre_open post_open : list McpEventT)
          (ev_opened : McpEventT) (opened : SlotT)
          (net_before_open net_after_open : McpNetworkT)
          (st_before_open : McpLocalStateT),
          tr = pre_open ++ ev_opened :: post_open /\
          @timed_step_star McpTimedParamsT
            (@timed_init_network McpTimedParamsT)
            net_before_open pre_open /\
          @timed_step McpTimedParamsT
            net_before_open net_after_open ev_opened /\
          @timed_step_star McpTimedParamsT
            net_after_open net post_open /\
          te_time ev_opened <= te_time ev /\
          @tn_state McpTimedParamsT net_before_open v =
          McpHonestState st_before_open /\
          slot_no < slot_number opened /\
          slot_number_opened slot_no
            (mls_open_slots st_before_open) = false /\
          slot_number_completed slot_no
            (mls_completed_slots st_before_open) = false /\
          @event_outputs McpTimedParamsT
            v (MOutputOpened opened) ev_opened.
  Proof.
    intros Hexec Hhonest Hrecover_slot Hin Hout.
    unfold initialized_timed_execution in Hexec.
    pose proof
      (@timed_step_star_event_step
         McpTimedParamsT
         (@timed_init_network McpTimedParamsT) net tr ev
         Hexec Hin)
      as [pre [post [net_before [net_after
        [Htr [Hprefix [Hstep Hsuffix]]]]]]].
    subst tr.
    assert
      (Hinit_state :
        tn_state (@timed_init_network McpTimedParamsT) v =
        McpHonestState initial_mcp_local_state).
    {
      replace (tn_state (@timed_init_network McpTimedParamsT) v)
        with (@initial_node_state
          Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert ByzantineData
          node_is_honest byzantine_init v)
        by reflexivity.
      unfold initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    destruct
      (mcp_timed_step_star_honest_local_state_log_resolution_wf_for_node
         (net:=@timed_init_network McpTimedParamsT)
         (net':=net_before) (tr:=pre)
         (st:=initial_mcp_local_state) v
         Hrecover_slot Hprefix Hinit_state
         initial_mcp_local_state_log_resolution_wf)
      as [st_before [Hstate_before Hresolution_before]].
    change
      (@event_outputs McpTimedParamsT
         v (MOutputLog log) ev)
      in Hout.
    destruct
      (mcp_timed_step_honest_local_state_log_resolution_wf_for_node
         (net:=net_before) (net':=net_after) (ev:=ev)
         (st:=st_before) v Hrecover_slot Hstep Hstate_before
         Hresolution_before)
      as [st_after [Hstate_after Hresolution_after]].
    destruct
      (mcp_timed_step_log_output_matches_post_state
         (net:=net_before) (net':=net_after) (ev:=ev)
         (st:=st_before) v log Hstep Hstate_before Hout)
      as [st_after_log [Hstate_after_log [Hlog _]]].
    rewrite Hstate_after in Hstate_after_log.
    injection Hstate_after_log as Hstate_after_log_eq.
    subst st_after_log.
    rewrite Hlog.
    exists (mls_completed_slots st_after).
    exists (mls_skipped_slots st_after).
    exists (mls_finalized_vectors st_after).
    split.
    {
      exact (proj1 Hresolution_after).
    }
    split.
    {
      exact (proj2 Hresolution_after).
    }
    pose proof
      (mcp_timed_step_star_snoc Hprefix Hstep)
      as Hprefix_step.
    split.
    {
      intros slot_no Hcompleted.
      destruct
        (mcp_timed_step_star_completed_slots_source_for_node
           (net:=@timed_init_network McpTimedParamsT)
           (net':=net_after) (tr:=pre ++ [ev])
           (st:=initial_mcp_local_state) (st':=st_after)
           v Hprefix_step Hinit_state Hstate_after slot_no Hcompleted)
        as [Hinitial_completed | [ev_completed [Hin_completed Hout_completed]]].
      {
        cbn in Hinitial_completed.
        discriminate.
      }
      {
        exists ev_completed.
        split.
        {
          apply in_app_iff in Hin_completed.
          destruct Hin_completed as [Hin_pre | Hin_last].
          {
            apply in_app_iff.
            left.
            exact Hin_pre.
          }
          {
            apply in_app_iff.
            right.
            simpl in Hin_last.
            destruct Hin_last as [Heq | []].
            left.
            exact Heq.
          }
        }
        split.
        {
          pose proof
            (@event_time_in_timed_step_star_bounds
               McpTimedParamsT
               (@timed_init_network McpTimedParamsT) net_after
               (pre ++ [ev]) ev_completed Hprefix_step
               Hin_completed)
            as [_ Hcompleted_time].
          destruct (timed_step_time Hstep) as [_ Hev_time].
          rewrite Hev_time.
          exact Hcompleted_time.
        }
        {
          exact Hout_completed.
        }
      }
    }
    {
      intros slot_no Hskipped.
      destruct
        (mcp_timed_step_star_skipped_slots_source_for_node
           (net:=@timed_init_network McpTimedParamsT)
           (net':=net_after) (tr:=pre ++ [ev])
           (st:=initial_mcp_local_state) (st':=st_after)
           v Hprefix_step Hinit_state Hstate_after slot_no Hskipped)
        as [Hinitial_skipped | Hskipped_source].
      {
        cbn in Hinitial_skipped.
        discriminate.
      }
      {
        destruct Hskipped_source as [pre_open Hskipped_source].
        destruct Hskipped_source as [post_open Hskipped_source].
        destruct Hskipped_source as [ev_opened Hskipped_source].
        destruct Hskipped_source as [net_before_open Hskipped_source].
        destruct Hskipped_source as [net_after_open Hskipped_source].
        destruct Hskipped_source as [st_before_open Hskipped_source].
        destruct Hskipped_source as [opened Hskipped_source].
        destruct Hskipped_source as [Hprefix_decomp Hskipped_source].
        destruct Hskipped_source as [Hprefix_open Hskipped_source].
        destruct Hskipped_source as [Hopen_step Hskipped_source].
        destruct Hskipped_source as [Hsuffix_open Hskipped_source].
        destruct Hskipped_source as [Hstate_before_open Hskipped_source].
        destruct Hskipped_source as [Hlt Hskipped_source].
        destruct Hskipped_source as [Hnot_opened Hskipped_source].
        destruct Hskipped_source as [Hnot_completed Hout_opened].
        exists pre_open.
        exists (post_open ++ post).
        exists ev_opened.
        exists opened.
        exists net_before_open.
        exists net_after_open.
        exists st_before_open.
        assert
          (Hfull_decomp :
            pre ++ ev :: post =
            pre_open ++ ev_opened :: (post_open ++ post)).
        {
          replace (pre ++ ev :: post) with ((pre ++ [ev]) ++ post).
          {
            rewrite Hprefix_decomp.
            rewrite <- app_assoc.
            reflexivity.
          }
          {
            rewrite <- app_assoc.
            reflexivity.
          }
        }
        assert
          (Hsuffix_full :
            @timed_step_star McpTimedParamsT
              net_after_open net (post_open ++ post)).
        {
          eapply mcp_timed_step_star_app.
          {
            exact Hsuffix_open.
          }
          {
            exact Hsuffix.
          }
        }
        assert (Hin_opened_prefix : In ev_opened (pre ++ [ev])).
        {
          rewrite Hprefix_decomp.
          apply in_app_iff.
          right.
          simpl.
          left.
          reflexivity.
        }
        split.
        {
          exact Hfull_decomp.
        }
        split.
        {
          exact Hprefix_open.
        }
        split.
        {
          exact Hopen_step.
        }
        split.
        {
          exact Hsuffix_full.
        }
        split.
        {
          pose proof
            (@event_time_in_timed_step_star_bounds
               McpTimedParamsT
               (@timed_init_network McpTimedParamsT) net_after
               (pre ++ [ev]) ev_opened Hprefix_step
               Hin_opened_prefix)
            as [_ Hopened_time].
          destruct (timed_step_time Hstep) as [_ Hev_time].
          rewrite Hev_time.
          exact Hopened_time.
        }
        split.
        {
          exact Hstate_before_open.
        }
        split.
        {
          exact Hlt.
        }
        split.
        {
          exact Hnot_opened.
        }
        split.
        {
          exact Hnot_completed.
        }
        {
          exact Hout_opened.
        }
      }
    }
  Qed.
End McpTimedStepSafetyProofs.
