(**
  Correctness of the per-slot Cadence-to-Chorus execution projection.

  The model in [mcp_cadence_chorus_projection] defines a standalone Chorus
  instance whose Byzantine nodes replay only messages observed in a concrete
  Cadence trace.  This file proves that the projection preserves the watched
  honest slot and the timed execution facts consumed by the existing Chorus
  liveness theorem.

  Most names in these HTML files are hyperlinks to their definitions.
*)

From Stdlib Require Import Arith Bool List Lia.
From stdpp Require Import base decidable numbers.
Require Import Lens.Lens.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_acs_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_cadence_trace_observations.
Require Import monad.proofs.consensus.mcp.mcp_cadence_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_cadence_chorus_projection.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.
Import LensNotations.
#[local] Open Scope lens_scope.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpCadenceChorusProjectionProofs.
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

  Let SlotT : Type := @Slot Validator.
  Let ProposalT : Type := @Proposal Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let FallbackVoteMessageT : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let CommitVoteRecordT : Type := @CommitVoteRecord Validator Root Share Sig.
  Let FallbackCommitVoteRecordT : Type :=
    @FallbackCommitVoteRecord Validator Root Share Sig.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpSlotStateT : Type :=
    @McpSlotState Validator Root Chunk MerkleProof Share Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.
  Let McpMessageT : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let CadenceMessageT : Type :=
    @CadenceMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let McpOutputT : Type := @McpOutput Validator Payload Root Sig.
  Let CadenceOutputT : Type := @CadenceOutput Validator Payload Root Sig.
  Let CadenceTimerT : Type := @CadenceTimer Validator.
  Let CadenceLocalStateT : Type :=
    @CadenceLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.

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
    option (@ProposalVector Validator Payload).
  Variable fast_certificate_shares : FastCommitCert -> list (Validator * Share).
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

  Variable conductor_config : @AcsConductorConfig Validator.
  Variable acs_decision_delay : LocalTime.
  Variable cadence_byzantine_init : Validator -> CadenceByzantineData.
  Variable cadence_byzantine_net_handler :
    LocalTime -> Validator -> Validator -> CadenceMessageT ->
    CadenceByzantineData ->
    list CadenceOutputT * CadenceByzantineData *
      list (Validator * CadenceMessageT).
  Variable cadence_byzantine_input_handler :
    Validator -> @CadenceInput Validator Payload Root Sig MvbaCert ->
    CadenceByzantineData ->
    list CadenceOutputT * CadenceByzantineData *
      list (Validator * CadenceMessageT).
  Variable cadence_byzantine_startup_handler :
    Validator -> CadenceByzantineData ->
    list CadenceOutputT * CadenceByzantineData *
      list (Validator * CadenceMessageT) *
      list (timer_command CadenceTimerT).
  Variable cadence_byzantine_timer_handler :
    LocalTime -> Validator -> CadenceTimerT -> CadenceByzantineData ->
    list CadenceOutputT * CadenceByzantineData *
      list (Validator * CadenceMessageT) *
      list (timer_command CadenceTimerT).
  Variable local_clock : Validator -> GlobalTime -> LocalTime.

  Let SourceTimedParams : TimedParams :=
    CadenceProjectionSourceTimedParams
      (validators:=validators)
      validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      conductor_config acs_decision_delay
      cadence_byzantine_init cadence_byzantine_net_handler
      cadence_byzantine_input_handler cadence_byzantine_startup_handler
      cadence_byzantine_timer_handler local_clock.

  Let SourceEventT : Type := @timed_event SourceTimedParams.
  Variable source_trace : list SourceEventT.
  Variable watched_slot : SlotT.

  Let TargetTimedParams : TimedParams :=
    CadenceProjectedMcpTimedParams source_trace watched_slot.

  Let ReplayState : Type := list (list (Validator * McpMessageT)).
  Let replay_init : Validator -> ReplayState :=
    cadence_replay_byzantine_init source_trace watched_slot.

  Let run_slot_phase
      (me : Validator) (now : LocalTime) (st : McpLocalStateT) :=
    @slot_phase_step
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root sign_entry
      sign_fallback_entry sign_fallback_slot valid_fast_metablock
      valid_mvba_input try_fallback_metablock
      me now watched_slot st.

  Let run_honest_net
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st : McpLocalStateT) :=
    honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock try_fast_commit_certificate
      try_fallback_metablock
      now me src msg st.

  Let run_honest_protocol_net
      (now : LocalTime) (me src : Validator)
      (msg : McpMessageT) (st : McpLocalStateT) :=
    honest_protocol_message_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock try_fast_commit_certificate
      try_fallback_metablock
      now me src msg st.

  Lemma run_honest_net_buffered_replay
      (now : LocalTime) (me loopback_src original_src : Validator)
      (buffered : @BufferedMcpMessage
                    Validator Root Chunk MerkleProof Share Sig)
      (st : McpLocalStateT) :
    run_honest_net now me loopback_src
      (MMsgBufferedReplay original_src buffered) st =
    run_honest_net now me original_src
      (buffered_mcp_message_payload buffered) st.
  Proof.
    destruct buffered; reflexivity.
  Qed.

  Let run_honest_input
      (me : Validator) (inp : @McpInput Validator Payload Root Sig MvbaCert)
      (st : McpLocalStateT) :=
    honest_input_handler
      (FastCommitCert:=FastCommitCert)
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate valid_mvba_input
      valid_mvba_certificate me inp st.

  Let run_honest_input_timer_commands
      (me : Validator) (inp : @McpInput Validator Payload Root Sig MvbaCert)
      (st : McpLocalStateT) :=
    honest_input_timer_commands
      network_delta phase_gap clock_epsilon me inp st.

  Let run_open_chorus_slot
      (me : Validator) (opened : SlotT) (st : McpLocalStateT) :=
    cadence_open_chorus_slot
      (Payload:=Payload) (Chunk:=Chunk) (MerkleProof:=MerkleProof)
      (Share:=Share) (Sig:=Sig)
      (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
      validators network_delta phase_gap clock_epsilon
      recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate me opened st.

  Let run_open_scheduled_prefix
      (me : Validator) (prefix_limit : nat)
      (scheduled_slots : list nat) (st : McpLocalStateT) :=
    cadence_open_scheduled_prefix
      (Payload:=Payload) (Chunk:=Chunk) (MerkleProof:=MerkleProof)
      (Share:=Share) (Sig:=Sig)
      (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
      validators network_delta phase_gap clock_epsilon
      recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate conductor_config
      me prefix_limit scheduled_slots st.

  Let run_honest_timer
      (now : LocalTime) (me : Validator)
      (tm : @McpTimer Validator) (st : McpLocalStateT) :=
    honest_timer_handler
      (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
      validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input
      try_fallback_metablock
      now me tm st.

  Let run_dissemination (proposal : ProposalT) :=
    dissemination_messages
      (Share:=Share) (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
      validators proposal_root proposal_chunk proposal_merkle_proof
      sign_proposal_root proposal.

  Let run_slot_start_partition
      (me : Validator) (now : LocalTime) (timer_slot : SlotT)
      (st : McpLocalStateT)
      (pending : list ProposalT) :=
    partition_slot_start_proposals
      (Share:=Share) (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof sign_proposal_root
      me now timer_slot st pending.

  Lemma projection_honest_open_input_no_mvba_propose
      (me : Validator) (opened : SlotT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (proposal_slot : SlotT) (proposal_mb : MetaBlockT) :
    run_honest_input me (MInputOpenSlot opened) st =
      (outputs, st', sent) ->
    ~ In (MOutputMvbaPropose proposal_slot proposal_mb) outputs.
  Proof.
    intros Hhandler Hin.
    unfold run_honest_input in Hhandler.
    cbn [honest_input_handler] in Hhandler.
    unfold honest_open_slot_handler in Hhandler.
    destruct (slot_opened opened st || slot_resolved opened st).
    {
      inversion Hhandler; subst; clear Hhandler.
      simpl in Hin.
      contradiction.
    }
    {
      set (opened_state := open_slot_and_skip_lower opened st).
      fold opened_state in Hhandler.
      destruct
        (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate
           opened opened_state
           (mls_finalization_certificates opened_state))
        as [retained |] eqn:Hretained.
      {
        destruct
          (retained_finalization_certificate_valid
             validators sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate retained)
          eqn:Hvalid.
        {
          destruct
            (retained_finalization_recovery_ready
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate
               retained opened_state) eqn:Hready.
          {
            destruct
              (@finalize_retained_certificate
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert _
                 validators recover_proposals fast_certificate_shares retained opened_state)
              as [[cert_outputs cert_state] cert_sent]
              eqn:Hfinalize.
            inversion Hhandler; subst; clear Hhandler.
            unfold finalize_retained_certificate in Hfinalize.
            lazymatch type of Hfinalize with
            | context [recover_proposals ?s0 ?entries ?chunks ?shares] =>
              destruct (recover_proposals s0 entries chunks shares)
                as [recovered|] eqn:Hrecovered
            end.
            2: {
              inversion Hfinalize; subst; simpl in Hin.
              destruct Hin as [Heq | [Heq | []]]; discriminate.
            }
            destruct
              (@emit_finalization_outputs
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert
                 (retained_finalization_slot retained)
                 recovered
                 opened_state)
              as [finalization_outputs finalization_state]
              eqn:Hfinalization.
            inversion Hfinalize; subst; clear Hfinalize.
            unfold emit_finalization_outputs in Hfinalization.
            inversion Hfinalization; subst; clear Hfinalization.
            simpl in Hin.
            destruct Hin as [Heq | [Heq | [Heq | [Heq | []]]]];
              inversion Heq.
          }
          {
            inversion Hhandler; subst; clear Hhandler.
            simpl in Hin.
            destruct Hin as [Heq | [Heq | []]];
              inversion Heq.
          }
        }
        {
          inversion Hhandler; subst; clear Hhandler.
          simpl in Hin.
          destruct Hin as [Heq | [Heq | []]];
            inversion Heq.
        }
      }
      {
        inversion Hhandler; subst; clear Hhandler.
        simpl in Hin.
        destruct Hin as [Heq | [Heq | []]];
          inversion Heq.
      }
    }
  Qed.

  Let strip_mcp_logs : list McpOutput -> list McpOutput :=
    @mcp_outputs_without_logs Validator Payload Root Sig.

  Definition cadence_mcp_outputs_project
      (source target : list McpOutput) : Prop :=
    strip_mcp_logs source = strip_mcp_logs target.

  Lemma strip_mcp_logs_app (left right : list McpOutput) :
    strip_mcp_logs (left ++ right) =
    strip_mcp_logs left ++ strip_mcp_logs right.
  Proof.
    induction left as [|output rest IH]; simpl; [reflexivity |].
    destruct output; simpl; rewrite IH; reflexivity.
  Qed.

  Lemma cadence_mcp_outputs_project_same_prefix
      (prefix source target : list McpOutput) :
    cadence_mcp_outputs_project source target ->
    cadence_mcp_outputs_project
      (prefix ++ source) (prefix ++ target).
  Proof.
    unfold cadence_mcp_outputs_project.
    rewrite !strip_mcp_logs_app.
    intros ->.
    reflexivity.
  Qed.

  Lemma cadence_mcp_outputs_project_app
      (source_prefix target_prefix source_suffix target_suffix :
        list McpOutput) :
    cadence_mcp_outputs_project source_prefix target_prefix ->
    cadence_mcp_outputs_project source_suffix target_suffix ->
    cadence_mcp_outputs_project
      (source_prefix ++ source_suffix) (target_prefix ++ target_suffix).
  Proof.
    unfold cadence_mcp_outputs_project.
    rewrite !strip_mcp_logs_app.
    intros -> ->.
    reflexivity.
  Qed.

  Lemma projection_outputs_without_logs_preserves_finalized
      (outputs : list McpOutput) (pv : @ProposalVector Validator Payload) :
    In (MOutputFinalized pv) outputs ->
    In (MOutputFinalized pv) (strip_mcp_logs outputs).
  Proof.
    induction outputs as [|output rest IH]; simpl; intros Hin.
    - contradiction.
    - destruct Hin as [Hin | Hin].
      + subst output.
        simpl.
        auto.
      + destruct output; simpl; auto.
  Qed.

  Lemma projection_outputs_without_logs_finalized_inv
      (outputs : list McpOutput) (pv : @ProposalVector Validator Payload) :
    In (MOutputFinalized pv) (strip_mcp_logs outputs) ->
    In (MOutputFinalized pv) outputs.
  Proof.
    induction outputs as [|output rest IH]; simpl.
    - intros Hin.
      exact Hin.
    - destruct output; simpl; intros Hin.
      all: try (destruct Hin as [Hin | Hin];
        [left; exact Hin | right; apply IH; exact Hin]).
      right.
      apply IH.
      exact Hin.
  Qed.

  Lemma projection_outputs_without_logs_preserves_mvba_propose
      (outputs : list McpOutput) (s : SlotT) (mb : MetaBlockT) :
    In (MOutputMvbaPropose s mb) outputs ->
    In (MOutputMvbaPropose s mb) (strip_mcp_logs outputs).
  Proof.
    induction outputs as [|output rest IH]; simpl; intros Hin.
    {
      contradiction.
    }
    {
      destruct Hin as [Hin | Hin].
      {
        subst output.
        simpl.
        auto.
      }
      {
        destruct output; simpl; auto.
      }
    }
  Qed.

  Lemma projection_outputs_without_logs_mvba_propose_inv
      (outputs : list McpOutput) (s : SlotT) (mb : MetaBlockT) :
    In (MOutputMvbaPropose s mb) (strip_mcp_logs outputs) ->
    In (MOutputMvbaPropose s mb) outputs.
  Proof.
    induction outputs as [|output rest IH]; simpl.
    {
      intros Hin.
      exact Hin.
    }
    {
      destruct output; simpl; intros Hin.
      all: try (destruct Hin as [Hin | Hin];
        [left; exact Hin | right; apply IH; exact Hin]).
      right.
      apply IH.
      exact Hin.
    }
  Qed.

  Lemma projection_outputs_without_logs_preserves_opened
      (outputs : list McpOutput) (s : SlotT) :
    In (MOutputOpened s) outputs ->
    In (MOutputOpened s) (strip_mcp_logs outputs).
  Proof.
    induction outputs as [|output rest IH]; simpl; intros Hin.
    {
      contradiction.
    }
    {
      destruct Hin as [Hin | Hin].
      {
        subst output.
        simpl.
        auto.
      }
      {
        destruct output; simpl; auto.
      }
    }
  Qed.

  Lemma projection_outputs_without_logs_opened_inv
      (outputs : list McpOutput) (s : SlotT) :
    In (MOutputOpened s) (strip_mcp_logs outputs) ->
    In (MOutputOpened s) outputs.
  Proof.
    induction outputs as [|output rest IH]; simpl.
    {
      intros Hin.
      exact Hin.
    }
    {
      destruct output; simpl; intros Hin.
      all: try (destruct Hin as [Hin | Hin];
        [left; exact Hin | right; apply IH; exact Hin]).
      right.
      apply IH.
      exact Hin.
    }
  Qed.

  Lemma mcp_message_for_own_slot (msg : McpMessageT) :
    mcp_message_for_slot watched_slot msg = true ->
    mcp_message_slot msg = watched_slot.
  Proof.
    unfold mcp_message_for_slot.
    rewrite bool_decide_eq_true.
    tauto.
  Qed.

  Lemma project_cadence_sent_app
      (left right : list (Validator * CadenceMessageT)) :
    project_cadence_sent watched_slot (left ++ right) =
      project_cadence_sent watched_slot left ++
      project_cadence_sent watched_slot right.
  Proof.
    induction left as [| item rest IH].
    - reflexivity.
    - simpl.
      destruct (project_cadence_sent_item watched_slot item);
        simpl; rewrite IH; reflexivity.
  Qed.

  Lemma project_wrap_mcp_sent
      (sent : list (Validator * McpMessageT)) :
    project_cadence_sent watched_slot (wrap_mcp_sent sent) =
      mcp_sent_for_slot watched_slot sent.
  Proof.
    induction sent as [| [dst msg] rest IH].
    - reflexivity.
    - simpl.
      unfold project_cadence_sent_item, mcp_sent_item_for_slot.
      simpl.
      destruct (mcp_message_for_slot watched_slot msg); simpl;
        rewrite IH; reflexivity.
  Qed.

  Lemma mcp_sent_for_slot_idempotent
      (sent : list (Validator * McpMessageT)) :
    mcp_sent_for_slot watched_slot
      (mcp_sent_for_slot watched_slot sent) =
    mcp_sent_for_slot watched_slot sent.
  Proof.
    unfold mcp_sent_for_slot.
    set (keep := mcp_sent_item_for_slot watched_slot).
    change (List.filter keep (List.filter keep sent) = List.filter keep sent).
    induction sent as [| [dst msg] rest IH].
    - reflexivity.
    - cbn [List.filter].
      destruct (keep (dst, msg)) eqn:Hkeep.
      + cbn [List.filter].
        rewrite Hkeep, IH.
        reflexivity.
      + exact IH.
  Qed.

  Lemma mcp_sent_for_slot_buffered_messages_for_replay
      (me : Validator) (slot_state : McpSlotStateT) :
    mcp_sent_for_slot
      (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
      watched_slot
      (buffered_messages_for_replay
        (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
        me watched_slot slot_state) =
    buffered_messages_for_replay
      (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
      me watched_slot slot_state.
  Proof.
    unfold mcp_sent_for_slot, buffered_messages_for_replay.
    remember
      (List.filter
        (fun buffered =>
          bool_decide
            (buffered_mcp_message_slot (snd buffered) = watched_slot))
        (List.rev (mss_buffered_messages slot_state)))
      as retained.
    assert (Hretained :
      Forall
        (fun buffered =>
          bool_decide
            (buffered_mcp_message_slot (snd buffered) = watched_slot) = true)
        retained).
    {
      subst retained.
      apply Forall_forall.
      intros [original_src buffered] Hin.
      apply List.filter_In in Hin as [_ Hin].
      exact Hin.
    }
    clear Heqretained slot_state.
    induction retained as [| [original_src buffered] rest IH].
    {
      reflexivity.
    }
    {
      inversion Hretained as [| ? ? Hslot Hrest]; subst.
      simpl in Hslot.
      apply decidable.bool_decide_eq_true_1 in Hslot.
      cbn [List.map].
      cbn [List.filter].
      unfold mcp_sent_item_for_slot, mcp_message_for_slot.
      cbn.
      rewrite Hslot.
      rewrite decidable.bool_decide_eq_true_2 by reflexivity.
      cbn.
      f_equal.
      apply IH.
      exact Hrest.
    }
  Qed.

  Lemma mcp_sent_for_slot_buffered_messages_for_replay_other
      (me : Validator) (opened : SlotT) (slot_state : McpSlotStateT) :
    slot_number opened <> slot_number watched_slot ->
    mcp_sent_for_slot
      (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
      watched_slot
      (buffered_messages_for_replay
        (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
        me opened slot_state) = [].
  Proof.
    intros Hnumber.
    assert (Hdifferent : opened <> watched_slot).
    {
      intros ->.
      apply Hnumber.
      reflexivity.
    }
    unfold mcp_sent_for_slot, buffered_messages_for_replay.
    remember
      (List.filter
        (fun buffered =>
          bool_decide
            (buffered_mcp_message_slot (snd buffered) = opened))
        (List.rev (mss_buffered_messages slot_state)))
      as retained.
    assert (Hretained :
      Forall
        (fun buffered =>
          bool_decide
            (buffered_mcp_message_slot (snd buffered) = opened) = true)
        retained).
    {
      subst retained.
      apply Forall_forall.
      intros [original_src buffered] Hin.
      apply List.filter_In in Hin as [_ Hin].
      exact Hin.
    }
    clear Heqretained slot_state.
    induction retained as [| [original_src buffered] rest IH].
    {
      reflexivity.
    }
    {
      inversion Hretained as [| ? ? Hslot Hrest]; subst.
      simpl in Hslot.
      apply decidable.bool_decide_eq_true_1 in Hslot.
      cbn [List.map].
      cbn [List.filter].
      unfold mcp_sent_item_for_slot, mcp_message_for_slot.
      cbn.
      rewrite Hslot.
      rewrite decidable.bool_decide_eq_false_2 by exact Hdifferent.
      cbn.
      apply IH.
      exact Hrest.
    }
  Qed.

  Lemma mcp_sent_for_slot_app
      (left right : list (Validator * McpMessageT)) :
    mcp_sent_for_slot watched_slot (left ++ right) =
    mcp_sent_for_slot watched_slot left ++
    mcp_sent_for_slot watched_slot right.
  Proof.
    unfold mcp_sent_for_slot.
    apply List.filter_app.
  Qed.

  Lemma mcp_sent_for_slot_broadcast_same
      (msg : McpMessageT) :
    mcp_message_slot msg = watched_slot ->
    mcp_sent_for_slot watched_slot (broadcast validators msg) =
      broadcast validators msg.
  Proof.
    intros Hslot.
    unfold broadcast, mcp_sent_for_slot.
    rewrite
      (filter_ext_in
         (mcp_sent_item_for_slot watched_slot)
         (fun _ => true)).
    {
      apply filter_true.
    }
    {
      intros [dst sent_msg] Hin.
      apply in_map_iff in Hin.
      destruct Hin as [destination [Hitem _]].
      inversion Hitem; subst sent_msg.
      unfold mcp_sent_item_for_slot, mcp_message_for_slot.
      simpl.
      rewrite Hslot.
      rewrite bool_decide_eq_true_2 by reflexivity.
      reflexivity.
    }
  Qed.

  Lemma mcp_sent_for_slot_broadcast_other
      (msg : McpMessageT) :
    mcp_message_slot msg <> watched_slot ->
    mcp_sent_for_slot watched_slot (broadcast validators msg) = [].
  Proof.
    intros Hslot.
    unfold broadcast, mcp_sent_for_slot.
    rewrite
      (filter_ext_in
         (mcp_sent_item_for_slot watched_slot)
         (fun _ => false)).
    {
      apply filter_false.
    }
    {
      intros [dst sent_msg] Hin.
      apply in_map_iff in Hin.
      destruct Hin as [destination [Hitem _]].
      inversion Hitem; subst sent_msg.
      unfold mcp_sent_item_for_slot, mcp_message_for_slot.
      simpl.
      rewrite bool_decide_eq_false_2 by exact Hslot.
      reflexivity.
    }
  Qed.

  Lemma project_wrap_acs_sent
      (sent : list (Validator * CadenceAcsMessage)) :
    project_cadence_sent
      (Root:=Root) (Chunk:=Chunk) (MerkleProof:=MerkleProof)
      (Share:=Share) (Sig:=Sig)
      (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
      watched_slot (wrap_acs_sent sent) = [].
  Proof.
    induction sent as [| [dst msg] rest IH].
    - reflexivity.
    - simpl.
      exact IH.
  Qed.

  Lemma project_cadence_timer_commands_app
      (left right : list (timer_command CadenceTimerT)) :
    project_cadence_timer_commands watched_slot (left ++ right) =
      project_cadence_timer_commands watched_slot left ++
      project_cadence_timer_commands watched_slot right.
  Proof.
    induction left as [|command rest IH].
    - reflexivity.
    - simpl.
      destruct (project_cadence_timer_command watched_slot command);
        simpl; rewrite IH; reflexivity.
  Qed.

  Lemma project_cadence_timer_commands_in_source
      (commands : list (timer_command CadenceTimerT))
      (deadline : LocalTime) (tm : @McpTimer Validator) :
    mcp_timer_for_slot watched_slot tm = true ->
    In (ScheduleTimerAt deadline tm)
      (project_cadence_timer_commands watched_slot commands) ->
    In (ScheduleTimerAt deadline (CTimerChorus tm)) commands.
  Proof.
    intros Hwatched Hin.
    induction commands as [|[source_deadline source_timer] rest IH].
    {
      inversion Hin.
    }
    {
      cbn [project_cadence_timer_commands] in Hin.
      unfold project_cadence_timer_command in Hin.
      destruct source_timer as [source_tm | source_slot | source_window].
      {
        cbn in Hin.
        destruct (mcp_timer_for_slot watched_slot source_tm)
          eqn:Hsource_watched.
        {
          cbn in Hin |- *.
          destruct Hin as [Hsame | Hin].
          {
            inversion Hsame; subst source_deadline source_tm.
            left.
            reflexivity.
          }
          {
            right.
            exact (IH Hin).
          }
        }
        {
          right.
          exact (IH Hin).
        }
      }
      {
        right.
        exact (IH Hin).
      }
      {
        right.
        exact (IH Hin).
      }
    }
  Qed.

  Lemma project_wrap_mcp_timer_commands
      (commands : list (timer_command (@McpTimer Validator))) :
    project_cadence_timer_commands watched_slot
      (wrap_mcp_timer_commands commands) =
    List.filter
      (fun command =>
         match command with
         | ScheduleTimerAt _ tm => mcp_timer_for_slot watched_slot tm
         end)
      commands.
  Proof.
    induction commands as [|[deadline tm] rest IH].
    - reflexivity.
    - simpl.
      unfold project_cadence_timer_command.
      simpl.
      destruct (mcp_timer_for_slot watched_slot tm); simpl;
        rewrite IH; reflexivity.
  Qed.

  Lemma project_route_schedule_timers_empty
      (outputs : list (@AcsConductorOutput Validator)) :
    project_cadence_timer_commands watched_slot
      (snd
         (cadence_route_conductor_schedule_outputs
            (Payload:=Payload) (Root:=Root) (Sig:=Sig)
            outputs)) = [].
  Proof.
    induction outputs as [|out rest IH].
    - reflexivity.
    - destruct out;
        cbn [cadence_route_conductor_schedule_outputs].
      all:
        destruct
          (cadence_route_conductor_schedule_outputs
             (Payload:=Payload) (Root:=Root) (Sig:=Sig) rest)
          as [rest_outputs rest_timers] eqn:Hrest;
        cbn in IH |- *;
        exact IH.
  Qed.

  Lemma project_feed_acs_decision_timers_empty
      (now : LocalTime) (outputs : list (@CadenceAcsOutput Validator))
      (conductor : @AcsConductorState Validator) :
    let '(_, _, commands) :=
      cadence_feed_acs_decisions
        (Payload:=Payload) (Root:=Root) (Sig:=Sig)
        conductor_config now outputs conductor in
    project_cadence_timer_commands watched_slot commands = [].
  Proof.
    revert conductor.
    induction outputs as [|output rest IH]; intros conductor.
    - reflexivity.
    - destruct output as [window pairs].
      destruct
        (acs_conductor_handle_input
           conductor_config (AcsCInputAcsDecided window pairs now) conductor)
        as [conductor_outputs conductor'] eqn:Hconductor.
      destruct
        (cadence_route_conductor_schedule_outputs
           (Payload:=Payload) (Root:=Root) (Sig:=Sig)
           conductor_outputs)
        as [scheduled_outputs scheduled_commands] eqn:Hrouted.
      destruct
        (cadence_feed_acs_decisions
           (Payload:=Payload) (Root:=Root) (Sig:=Sig)
           conductor_config now rest conductor')
        as [[rest_outputs conductor''] rest_commands] eqn:Hrest.
      cbn [cadence_feed_acs_decisions].
      rewrite Hconductor, Hrouted, Hrest.
      simpl.
      rewrite project_cadence_timer_commands_app.
      assert
        (Hscheduled :
          project_cadence_timer_commands watched_slot scheduled_commands = []).
      {
        pose proof
          (project_route_schedule_timers_empty conductor_outputs) as Hproject.
        rewrite Hrouted in Hproject.
        exact Hproject.
      }
      rewrite Hscheduled.
      pose proof (IH conductor') as Hproject_rest.
      rewrite Hrest in Hproject_rest.
      exact Hproject_rest.
  Qed.

  Lemma project_route_conductor_sent_empty
      (me : Validator) (now : LocalTime)
      (outputs : list (@AcsConductorOutput Validator))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    project_cadence_sent
      (Root:=Root) (Chunk:=Chunk) (MerkleProof:=MerkleProof)
      (Share:=Share) (Sig:=Sig)
      (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
      watched_slot
      (@cr_sent Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_route_conductor_outputs
            validators conductor_config acs_decision_delay
            me now outputs conductor acs)) = [].
  Proof.
    revert conductor acs.
    induction outputs as [|output rest IH]; intros conductor acs.
    - reflexivity.
    - destruct output as [slot not_before | window first_slot].
      + simpl.
        apply IH.
      +
        destruct
          (cadence_acs_handle_input
             validators me (CAcsInputPropose window first_slot) acs)
          as [[acs_outputs acs'] acs_sent] eqn:Hacs.
        destruct
          (cadence_feed_acs_decisions
             (Payload:=Payload) (Root:=Root) (Sig:=Sig)
             conductor_config now acs_outputs conductor)
          as [[decision_outputs conductor'] decision_commands] eqn:Hfeed.
        destruct
          (cadence_route_conductor_outputs
             (Payload:=Payload) (Root:=Root) (Chunk:=Chunk)
             (MerkleProof:=MerkleProof) (Share:=Share) (Sig:=Sig)
             (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
             validators conductor_config acs_decision_delay
             me now rest conductor' acs')
          as [rest_outputs rest_conductor rest_acs rest_sent rest_commands]
          eqn:Hrest.
        cbn [cadence_route_conductor_outputs].
        rewrite Hacs, Hfeed, Hrest.
        change
          (project_cadence_sent watched_slot
             (wrap_acs_sent acs_sent ++ rest_sent) = []).
        rewrite project_cadence_sent_app, project_wrap_acs_sent.
        simpl.
        pose proof (IH conductor' acs') as Hproject_rest.
        rewrite Hrest in Hproject_rest.
        exact Hproject_rest.
  Qed.

  Lemma project_route_conductor_timers_empty
      (me : Validator) (now : LocalTime)
      (outputs : list (@AcsConductorOutput Validator))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    project_cadence_timer_commands watched_slot
      (@cr_timer_commands Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert
         (cadence_route_conductor_outputs
            validators conductor_config acs_decision_delay
            me now outputs conductor acs)) = [].
  Proof.
    revert conductor acs.
    induction outputs as [|output rest IH]; intros conductor acs.
    - reflexivity.
    - destruct output as [slot not_before | window first_slot].
      + simpl.
        apply IH.
      +
        destruct
          (cadence_acs_handle_input
             validators me (CAcsInputPropose window first_slot) acs)
          as [[acs_outputs acs'] acs_sent] eqn:Hacs.
        destruct
          (cadence_feed_acs_decisions
             (Payload:=Payload) (Root:=Root) (Sig:=Sig)
             conductor_config now acs_outputs conductor)
          as [[decision_outputs conductor'] decision_commands] eqn:Hfeed.
        destruct
          (cadence_route_conductor_outputs
             (Payload:=Payload) (Root:=Root) (Chunk:=Chunk)
             (MerkleProof:=MerkleProof) (Share:=Share) (Sig:=Sig)
             (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
             validators conductor_config acs_decision_delay
             me now rest conductor' acs')
          as [rest_outputs rest_conductor rest_acs rest_sent rest_commands]
          eqn:Hrest.
        cbn [cadence_route_conductor_outputs].
        rewrite Hacs, Hfeed, Hrest.
        change
          (project_cadence_timer_commands watched_slot
             (decision_commands ++ rest_commands) = []).
        repeat rewrite project_cadence_timer_commands_app.
        simpl.
        assert
          (Hdecision :
            project_cadence_timer_commands watched_slot decision_commands = []).
        {
          pose proof
            (project_feed_acs_decision_timers_empty
               now acs_outputs conductor) as Hproject.
          rewrite Hfeed in Hproject.
          exact Hproject.
        }
        rewrite Hdecision.
        simpl.
        pose proof (IH conductor' acs') as Hproject_rest.
        rewrite Hrest in Hproject_rest.
        exact Hproject_rest.
  Qed.

  Lemma watched_pending_proposals_initial :
    watched_pending_proposals watched_slot
      (@initial_mcp_local_state
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert) = [].
  Proof.
    reflexivity.
  Qed.

  Lemma cadence_honest_chorus_state_projects_initial :
    cadence_honest_chorus_state_projects watched_slot
      (@initial_mcp_local_state
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (@initial_mcp_local_state
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert).
  Proof.
    constructor; try reflexivity.
    constructor.
  Qed.

  Lemma cadence_honest_chorus_state_projects_active
      source target :
    cadence_honest_chorus_state_projects watched_slot
      source target ->
    @active_participating
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert _
      watched_slot source =
    @active_participating
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert _
      watched_slot target.
  Proof.
    intros Hprojects.
    destruct Hprojects as
      [Hslot Hpending Hopened Hcompleted Hskipped
       Htarget_pending Hcertificate].
    unfold active_participating, slot_finalized, slot_skipped.
    rewrite Hslot, Hopened, Hskipped.
    reflexivity.
  Qed.

  Lemma cadence_honest_chorus_state_projects_finalized
      (source target : McpLocalStateT) :
    cadence_honest_chorus_state_projects watched_slot source target ->
    slot_finalized watched_slot source = slot_finalized watched_slot target.
  Proof.
    intros Hprojects.
    unfold slot_finalized.
    rewrite (cadence_projected_slot_state Hprojects).
    reflexivity.
  Qed.

  Lemma cadence_honest_chorus_state_projects_skipped
      (source target : McpLocalStateT) :
    cadence_honest_chorus_state_projects watched_slot source target ->
    slot_skipped watched_slot source = slot_skipped watched_slot target.
  Proof.
    intros Hprojects.
    exact (cadence_projected_skipped Hprojects).
  Qed.

  Lemma cadence_honest_chorus_state_projects_resolved
      (source target : McpLocalStateT) :
    cadence_honest_chorus_state_projects watched_slot source target ->
    slot_resolved watched_slot source = slot_resolved watched_slot target.
  Proof.
    intros Hprojects.
    unfold slot_resolved, slot_number_resolved.
    rewrite (cadence_projected_completed Hprojects).
    rewrite (cadence_projected_skipped Hprojects).
    reflexivity.
  Qed.

  Lemma pending_proposal_seen_watched_filter
      (proposal : ProposalT) (pending : list ProposalT) :
    proposal_slot proposal = watched_slot ->
    pending_proposal_seen proposal pending =
    pending_proposal_seen proposal
      (List.filter (proposal_is_for_watched_slot watched_slot) pending).
  Proof.
    intros Hproposal.
    induction pending as [|candidate rest IH].
    - reflexivity.
    - simpl.
      unfold proposal_is_for_watched_slot.
      destruct (decide (proposal_slot candidate = watched_slot))
        as [Hcandidate | Hcandidate].
      + rewrite bool_decide_eq_true_2 by exact Hcandidate.
        simpl.
        rewrite IH.
        reflexivity.
      + rewrite bool_decide_eq_false_2 by exact Hcandidate.
        assert
          (Hdifferent : same_pending_proposal_key proposal candidate = false).
        {
          unfold same_pending_proposal_key.
          apply bool_decide_eq_false_2.
          intros [Hslots _].
          rewrite Hproposal in Hslots.
          symmetry in Hslots.
          contradiction.
        }
        rewrite Hdifferent.
        simpl.
        exact IH.
  Qed.

  Lemma watched_pending_proposals_add_watched
      (proposal : ProposalT) (source target : McpLocalStateT) :
    proposal_slot proposal = watched_slot ->
    watched_pending_proposals watched_slot source =
      watched_pending_proposals watched_slot target ->
    watched_pending_proposals watched_slot
        (add_pending_proposal proposal source) =
      watched_pending_proposals watched_slot
        (add_pending_proposal proposal target).
  Proof.
    intros Hproposal Hpending.
    assert
      (Hseen :
        pending_proposal_seen proposal (mls_pending_proposals source) =
        pending_proposal_seen proposal (mls_pending_proposals target)).
    {
      rewrite
        (pending_proposal_seen_watched_filter proposal
           (mls_pending_proposals source) Hproposal).
      rewrite
        (pending_proposal_seen_watched_filter proposal
           (mls_pending_proposals target) Hproposal).
      unfold watched_pending_proposals in Hpending.
      rewrite Hpending.
      reflexivity.
    }
    unfold add_pending_proposal.
    rewrite <- Hseen.
    destruct
      (pending_proposal_seen proposal (mls_pending_proposals source)).
    - exact Hpending.
    - unfold watched_pending_proposals, set_pending_proposals.
      simpl.
      unfold proposal_is_for_watched_slot.
      rewrite bool_decide_eq_true_2 by exact Hproposal.
      simpl.
      f_equal.
      exact Hpending.
  Qed.

  Lemma watched_pending_proposals_add_other
      (proposal : ProposalT) (source : McpLocalStateT) :
    proposal_slot proposal <> watched_slot ->
    watched_pending_proposals watched_slot
        (add_pending_proposal proposal source) =
      watched_pending_proposals watched_slot source.
  Proof.
    intros Hproposal.
    unfold add_pending_proposal.
    destruct
      (pending_proposal_seen proposal (mls_pending_proposals source)).
    - reflexivity.
    - unfold watched_pending_proposals, set_pending_proposals.
      simpl.
      unfold proposal_is_for_watched_slot.
      rewrite bool_decide_eq_false_2 by exact Hproposal.
      reflexivity.
  Qed.

  Lemma cadence_honest_chorus_state_projects_add_pending_watched
      (proposal : ProposalT) (source target : McpLocalStateT) :
    proposal_slot proposal = watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    cadence_honest_chorus_state_projects watched_slot
      (add_pending_proposal proposal source)
      (add_pending_proposal proposal target).
  Proof.
    intros Hproposal Hprojects.
    destruct Hprojects as
      [Hslot Hpending Hopened Hcompleted Hskipped Htarget_pending].
    assert
      (Hseen :
        pending_proposal_seen proposal (mls_pending_proposals source) =
        pending_proposal_seen proposal (mls_pending_proposals target)).
    {
      rewrite
        (pending_proposal_seen_watched_filter proposal
           (mls_pending_proposals source) Hproposal).
      rewrite
        (pending_proposal_seen_watched_filter proposal
           (mls_pending_proposals target) Hproposal).
      unfold watched_pending_proposals in Hpending.
      rewrite Hpending.
      reflexivity.
    }
    unfold add_pending_proposal.
    rewrite <- Hseen.
    destruct
      (pending_proposal_seen proposal (mls_pending_proposals source)).
    - constructor; assumption.
    - constructor; simpl; try assumption.
      + unfold watched_pending_proposals, set_pending_proposals.
        simpl.
        unfold proposal_is_for_watched_slot.
        rewrite bool_decide_eq_true_2 by exact Hproposal.
        simpl.
        f_equal.
        unfold watched_pending_proposals in Hpending.
        exact Hpending.
      + constructor; assumption.
  Qed.

  Lemma cadence_honest_chorus_state_projects_add_pending_other
      (proposal : ProposalT) (source target : McpLocalStateT) :
    proposal_slot proposal <> watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    cadence_honest_chorus_state_projects watched_slot
      (add_pending_proposal proposal source) target.
  Proof.
    intros Hproposal Hprojects.
    destruct Hprojects as
      [Hslot Hpending Hopened Hcompleted Hskipped Htarget_pending].
    unfold add_pending_proposal.
    destruct
      (pending_proposal_seen proposal (mls_pending_proposals source)).
    - constructor; assumption.
    - constructor; simpl; try assumption.
      unfold watched_pending_proposals, set_pending_proposals.
      simpl.
      unfold proposal_is_for_watched_slot.
      rewrite bool_decide_eq_false_2 by exact Hproposal.
      simpl.
      unfold watched_pending_proposals in Hpending.
      exact Hpending.
  Qed.

  Lemma cadence_packet_queue_projects_app
      (source_left source_right : list (@timed_packet SourceTimedParams))
      (target_left target_right : list (@timed_packet TargetTimedParams)) :
    cadence_packet_queue_projects
      (watched_slot:=watched_slot) source_left target_left ->
    cadence_packet_queue_projects
      (watched_slot:=watched_slot) source_right target_right ->
    cadence_packet_queue_projects (watched_slot:=watched_slot)
      (source_left ++ source_right) (target_left ++ target_right).
  Proof.
    intros Hleft Hright.
    induction Hleft.
    - simpl.
      exact Hright.
    - simpl.
      eapply CadencePacketQueueProjectsSkip.
      + exact H.
      + apply IHHleft.
    - simpl.
      eapply CadencePacketQueueProjectsSkipTarget.
      + exact H.
      + apply IHHleft.
    - simpl.
      eapply CadencePacketQueueProjectsKeep.
      + exact H.
      + apply IHHleft.
  Qed.

  Lemma cadence_tag_packets_from_projects
      (now : PhysTimeNano) (source_next target_next : nat)
      (sender : Validator)
      (source_sent : list (Validator * CadenceMessageT))
      (target_sent : list (Validator * McpMessageT)) :
    project_cadence_sent watched_slot source_sent =
      mcp_sent_for_slot watched_slot target_sent ->
    cadence_packet_queue_projects (watched_slot:=watched_slot)
      (fst
         (@tag_packets_from SourceTimedParams
            now source_next sender source_sent))
      (fst
         (@tag_packets_from TargetTimedParams
            now target_next sender target_sent)).
  Proof.
    remember (length source_sent + length target_sent) as fuel eqn:Hfuel.
    revert source_next target_next source_sent target_sent Hfuel.
    induction fuel as [fuel IH] using lt_wf_ind.
    intros source_next target_next source_sent target_sent Hfuel Hproject.
    destruct source_sent as [|[source_dst source_msg] source_rest];
      destruct target_sent as [|[target_dst target_msg] target_rest].
    - constructor.
    - change
        ([] =
          if mcp_sent_item_for_slot watched_slot (target_dst, target_msg)
          then (target_dst, target_msg) ::
            mcp_sent_for_slot watched_slot target_rest
          else mcp_sent_for_slot watched_slot target_rest) in Hproject.
      destruct
        (@tag_packets_from TargetTimedParams
           now (S target_next) sender target_rest)
        as [target_packets target_next'] eqn:Htag_target.
      cbn [tag_packets_from].
      rewrite Htag_target.
      cbn.
      destruct (mcp_sent_item_for_slot watched_slot (target_dst, target_msg))
        eqn:Htarget_watch.
      + discriminate Hproject.
      + eapply CadencePacketQueueProjectsSkipTarget.
        * unfold mcp_sent_item_for_slot in Htarget_watch.
          exact Htarget_watch.
        * pose proof
            (IH (length target_rest) ltac:(simpl in Hfuel; lia)
               source_next (S target_next)
               [] target_rest ltac:(simpl; lia) Hproject) as Hrest.
          rewrite Htag_target in Hrest.
          exact Hrest.
    - change
        ((match project_cadence_sent_item
                  watched_slot (source_dst, source_msg) with
          | Some projected =>
              projected :: project_cadence_sent watched_slot source_rest
          | None => project_cadence_sent watched_slot source_rest
          end) = []) in Hproject.
      destruct
        (@tag_packets_from SourceTimedParams
           now (S source_next) sender source_rest)
        as [source_packets source_next'] eqn:Htag_source.
      cbn [tag_packets_from].
      rewrite Htag_source.
      cbn.
      destruct
        (project_cadence_sent_item
           watched_slot (source_dst, source_msg)) as [[dst msg]|]
        eqn:Hsource_watch.
      + discriminate Hproject.
      + eapply CadencePacketQueueProjectsSkip.
        * unfold project_cadence_packet_body.
          unfold project_cadence_sent_item in Hsource_watch.
          destruct source_msg as [chorus_msg | acs_msg].
          { simpl in Hsource_watch |- *.
            destruct (mcp_message_for_slot watched_slot chorus_msg);
              congruence. }
          { reflexivity. }
        * pose proof
            (IH (length source_rest) ltac:(simpl in Hfuel; lia)
               (S source_next) target_next
               source_rest [] ltac:(simpl; lia) Hproject) as Hrest.
          rewrite Htag_source in Hrest.
          exact Hrest.
    - change
        ((match project_cadence_sent_item
                  watched_slot (source_dst, source_msg) with
          | Some projected =>
              projected :: project_cadence_sent watched_slot source_rest
          | None => project_cadence_sent watched_slot source_rest
          end) =
         if mcp_sent_item_for_slot watched_slot (target_dst, target_msg)
         then (target_dst, target_msg) ::
           mcp_sent_for_slot watched_slot target_rest
         else mcp_sent_for_slot watched_slot target_rest) in Hproject.
      destruct
        (@tag_packets_from SourceTimedParams
           now (S source_next) sender source_rest)
        as [source_packets source_next'] eqn:Htag_source.
      destruct
        (@tag_packets_from TargetTimedParams
           now (S target_next) sender target_rest)
        as [target_packets target_next'] eqn:Htag_target.
      cbn [tag_packets_from].
      rewrite Htag_source, Htag_target.
      cbn.
      destruct
        (project_cadence_sent_item
           watched_slot (source_dst, source_msg)) as [[dst msg]|]
        eqn:Hsource_watch.
      + destruct
          (mcp_sent_item_for_slot watched_slot (target_dst, target_msg))
          eqn:Htarget_watch.
        * inversion Hproject; subst dst msg; clear Hproject.
          eapply CadencePacketQueueProjectsKeep.
          { unfold cadence_packet_projects.
            assert
              (Hsource_msg :
                source_dst = target_dst /\
                source_msg = CMsgChorus target_msg /\
                mcp_message_for_slot watched_slot target_msg = true).
            {
              unfold project_cadence_sent_item in Hsource_watch.
              destruct source_msg as [chorus_msg | acs_msg].
              - simpl in Hsource_watch.
                destruct (mcp_message_for_slot watched_slot chorus_msg)
                  eqn:Hwatch; inversion Hsource_watch; subst chorus_msg;
                  clear Hsource_watch.
                repeat (split; [reflexivity |]).
                exact Hwatch.
              - discriminate Hsource_watch.
            }
            destruct Hsource_msg as [Hdst [Hsource_msg Hwatch]].
            subst source_dst source_msg.
            cbn.
            repeat (split; [reflexivity |]).
            exact Hwatch.
          }
          { pose proof
              (IH (length source_rest + length target_rest)
                 ltac:(simpl in Hfuel; lia)
                 (S source_next) (S target_next)
                 source_rest target_rest ltac:(lia)
                 ltac:(assumption)) as Hrest.
            rewrite Htag_source, Htag_target in Hrest.
            exact Hrest. }
        * eapply CadencePacketQueueProjectsSkipTarget.
          { unfold mcp_sent_item_for_slot in Htarget_watch.
            exact Htarget_watch. }
          { assert
              (Hproject' :
                project_cadence_sent watched_slot
                  ((source_dst, source_msg) :: source_rest) =
                mcp_sent_for_slot watched_slot target_rest).
            { simpl.
              rewrite Hsource_watch.
              exact Hproject. }
            pose proof
              (IH (S (length source_rest) + length target_rest)
                 ltac:(simpl in Hfuel; lia)
                 source_next (S target_next)
                 ((source_dst, source_msg) :: source_rest) target_rest
                 ltac:(simpl; lia) Hproject') as Hrest.
            cbn [tag_packets_from] in Hrest.
            rewrite Htag_source, Htag_target in Hrest.
            exact Hrest. }
      + eapply CadencePacketQueueProjectsSkip.
        * unfold project_cadence_packet_body.
          unfold project_cadence_sent_item in Hsource_watch.
          destruct source_msg as [chorus_msg | acs_msg].
          { simpl in Hsource_watch |- *.
            destruct (mcp_message_for_slot watched_slot chorus_msg);
              congruence. }
          { reflexivity. }
        * pose proof
            (IH (length source_rest + S (length target_rest))
               ltac:(simpl in Hfuel; lia)
               (S source_next) target_next
               source_rest ((target_dst, target_msg) :: target_rest)
               ltac:(simpl; lia) Hproject) as Hrest.
          cbn [tag_packets_from] in Hrest.
          rewrite Htag_source, Htag_target in Hrest.
          exact Hrest.
  Qed.

  Lemma cadence_apply_timer_commands_projects
      (owner : Validator)
      (source_commands : list (timer_command CadenceTimerT))
      (target_commands : list (timer_command (@McpTimer Validator)))
      (source_timers : list (@scheduled_timer SourceTimedParams))
      (target_timers : list (@scheduled_timer TargetTimedParams)) :
    project_cadence_timer_commands watched_slot source_commands =
      List.filter
        (fun command =>
           match command with
           | ScheduleTimerAt _ tm => mcp_timer_for_slot watched_slot tm
           end)
        target_commands ->
    cadence_timer_queue_projects (watched_slot:=watched_slot)
      source_timers target_timers ->
    cadence_timer_queue_projects (watched_slot:=watched_slot)
      (@apply_timer_commands SourceTimedParams
         owner source_commands source_timers)
      (@apply_timer_commands TargetTimedParams
         owner target_commands target_timers).
  Proof.
    remember (length source_commands + length target_commands) as fuel
      eqn:Hfuel.
    revert source_commands target_commands source_timers target_timers Hfuel.
    induction fuel as [fuel IH] using lt_wf_ind.
    intros source_commands target_commands source_timers target_timers
      Hfuel Hcommands Htimers.
    destruct source_commands as [|[source_deadline source_timer] source_rest];
      destruct target_commands as [|[target_deadline target_timer] target_rest].
    - exact Htimers.
    - change
        ([] =
          if mcp_timer_for_slot watched_slot target_timer
          then ScheduleTimerAt target_deadline target_timer ::
            List.filter
              (fun command =>
                 match command with
                 | ScheduleTimerAt _ tm =>
                     mcp_timer_for_slot watched_slot tm
                 end)
              target_rest
          else
            List.filter
              (fun command =>
                 match command with
                 | ScheduleTimerAt _ tm =>
                     mcp_timer_for_slot watched_slot tm
                 end)
              target_rest) in Hcommands.
      destruct (mcp_timer_for_slot watched_slot target_timer)
        eqn:Htarget_watch.
      + discriminate Hcommands.
      + cbn [apply_timer_commands].
        apply
          (IH (length target_rest) ltac:(simpl in Hfuel; lia)
             [] target_rest source_timers
             (@mkScheduledTimer TargetTimedParams
                owner target_deadline target_timer :: target_timers)).
        * simpl. lia.
        * exact Hcommands.
        * eapply CadenceTimerQueueProjectsSkipTarget.
          { exact Htarget_watch. }
          { exact Htimers. }
    - change
        ((match project_cadence_timer_command watched_slot
                  (ScheduleTimerAt source_deadline source_timer) with
          | Some projected =>
              projected ::
                project_cadence_timer_commands watched_slot source_rest
          | None => project_cadence_timer_commands watched_slot source_rest
          end) = []) in Hcommands.
      destruct
        (project_cadence_timer_command watched_slot
           (ScheduleTimerAt source_deadline source_timer)) as [projected|]
        eqn:Hsource_watch.
      + discriminate Hcommands.
      + cbn [apply_timer_commands].
        apply
          (IH (length source_rest) ltac:(simpl in Hfuel; lia)
             source_rest []
             (@mkScheduledTimer SourceTimedParams
                owner source_deadline source_timer :: source_timers)
             target_timers).
        * simpl. lia.
        * exact Hcommands.
        * eapply CadenceTimerQueueProjectsSkip.
          { intros target Hprojects.
            unfold cadence_timer_projects in Hprojects.
            destruct Hprojects as [_ [_ [tm [Hsource [_ Hwatch]]]]].
            unfold project_cadence_timer_command in Hsource_watch.
            destruct source_timer as [chorus_timer | open_slot | acs_window].
            - simpl in Hsource_watch, Hsource.
              destruct (mcp_timer_for_slot watched_slot chorus_timer)
                eqn:Hfor_slot; inversion Hsource; subst tm;
                congruence.
            - discriminate Hsource.
            - discriminate Hsource. }
          { exact Htimers. }
    - change
        ((match project_cadence_timer_command watched_slot
                  (ScheduleTimerAt source_deadline source_timer) with
          | Some projected =>
              projected ::
                project_cadence_timer_commands watched_slot source_rest
          | None => project_cadence_timer_commands watched_slot source_rest
          end) =
         if mcp_timer_for_slot watched_slot target_timer
         then ScheduleTimerAt target_deadline target_timer ::
           List.filter
             (fun command =>
                match command with
                | ScheduleTimerAt _ tm =>
                    mcp_timer_for_slot watched_slot tm
                end)
             target_rest
         else
           List.filter
             (fun command =>
                match command with
                | ScheduleTimerAt _ tm =>
                    mcp_timer_for_slot watched_slot tm
                end)
             target_rest) in Hcommands.
      destruct
        (project_cadence_timer_command watched_slot
           (ScheduleTimerAt source_deadline source_timer)) as [projected|]
        eqn:Hsource_watch.
      + destruct (mcp_timer_for_slot watched_slot target_timer)
          eqn:Htarget_watch.
        * inversion Hcommands; subst projected; clear Hcommands.
          cbn [apply_timer_commands].
          apply
            (IH (length source_rest + length target_rest)
               ltac:(simpl in Hfuel; lia)
               source_rest target_rest
               (@mkScheduledTimer SourceTimedParams
                  owner source_deadline source_timer :: source_timers)
               (@mkScheduledTimer TargetTimedParams
                  owner target_deadline target_timer :: target_timers)).
          { simpl. lia. }
          { assumption. }
          { eapply CadenceTimerQueueProjectsKeep.
            - unfold cadence_timer_projects.
              unfold project_cadence_timer_command in Hsource_watch.
              destruct source_timer as
                [chorus_timer | open_slot | acs_window].
              + simpl in Hsource_watch.
                destruct (mcp_timer_for_slot watched_slot chorus_timer)
                  eqn:Hfor_slot; inversion Hsource_watch;
                  subst source_deadline chorus_timer;
                  clear Hsource_watch.
                repeat (split; [reflexivity |]).
                exists target_timer.
                repeat (split; [reflexivity |]).
                exact Htarget_watch.
              + discriminate Hsource_watch.
              + discriminate Hsource_watch.
            - exact Htimers. }
        * cbn [apply_timer_commands].
          apply
            (IH (S (length source_rest) + length target_rest)
               ltac:(simpl in Hfuel; lia)
               (ScheduleTimerAt source_deadline source_timer :: source_rest)
               target_rest source_timers
               (@mkScheduledTimer TargetTimedParams
                  owner target_deadline target_timer :: target_timers)).
          { simpl. lia. }
          { change
              ((match project_cadence_timer_command watched_slot
                        (ScheduleTimerAt source_deadline source_timer) with
                | Some projected' =>
                    projected' ::
                      project_cadence_timer_commands watched_slot source_rest
                | None =>
                    project_cadence_timer_commands watched_slot source_rest
                end) =
               List.filter
                 (fun command =>
                    match command with
                    | ScheduleTimerAt _ tm =>
                        mcp_timer_for_slot watched_slot tm
                    end)
                 target_rest).
            rewrite Hsource_watch.
            exact Hcommands. }
          { eapply CadenceTimerQueueProjectsSkipTarget.
            - exact Htarget_watch.
            - exact Htimers. }
      + cbn [apply_timer_commands].
        apply
          (IH (length source_rest + S (length target_rest))
             ltac:(simpl in Hfuel; lia)
             source_rest
             (ScheduleTimerAt target_deadline target_timer :: target_rest)
             (@mkScheduledTimer SourceTimedParams
                owner source_deadline source_timer :: source_timers)
             target_timers).
        * simpl. lia.
        * exact Hcommands.
        * eapply CadenceTimerQueueProjectsSkip.
          { intros target Hprojects.
            unfold cadence_timer_projects in Hprojects.
            destruct Hprojects as [_ [_ [tm [Hsource [_ Hwatch]]]]].
            unfold project_cadence_timer_command in Hsource_watch.
            destruct source_timer as [chorus_timer | open_slot | acs_window].
            - simpl in Hsource_watch, Hsource.
              destruct (mcp_timer_for_slot watched_slot chorus_timer)
                eqn:Hfor_slot; inversion Hsource; subst tm;
                congruence.
            - discriminate Hsource.
            - discriminate Hsource. }
          { exact Htimers. }
  Qed.

  Lemma cadence_initial_network_projects :
    cadence_network_projects source_trace
      (@timed_init_network SourceTimedParams)
      (@timed_init_network TargetTimedParams).
  Proof.
    constructor.
    - reflexivity.
    - reflexivity.
    - intros v.
      change
        (cadence_node_state_projects
          (source_trace:=source_trace) (watched_slot:=watched_slot)
          source_trace v
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
             CadenceByzantineData
             node_is_honest cadence_byzantine_init v)
          (@initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
             ReplayState node_is_honest replay_init v)).
      unfold cadence_initial_node_state, initial_node_state.
      destruct (node_is_honest v) eqn:Hhonest.
      + eapply CadenceHonestNodeStateProjects.
        * exact Hhonest.
        * apply cadence_honest_chorus_state_projects_initial.
      + eapply CadenceByzantineNodeStateProjects.
        exact Hhonest.
    - constructor.
    - constructor.
  Qed.

  Lemma projection_lookup_slot_state_upsert_eq
      (target : SlotT)
      (slot_state : @McpSlotState
          Validator Root Chunk MerkleProof Share Sig)
      (states : list
        (SlotT * @McpSlotState
          Validator Root Chunk MerkleProof Share Sig)) :
    lookup_slot_state target
      (upsert_slot_state target slot_state states) =
    Some slot_state.
  Proof.
    induction states as [|[existing old] rest IH].
    - simpl.
      rewrite bool_decide_eq_true_2 by reflexivity.
      reflexivity.
    - simpl.
      destruct (decide (existing = target)) as [Heq | Hneq].
      + subst existing.
        rewrite bool_decide_eq_true_2 by reflexivity.
        simpl.
        rewrite bool_decide_eq_true_2 by reflexivity.
        reflexivity.
      + rewrite bool_decide_eq_false_2 by exact Hneq.
        simpl.
        rewrite bool_decide_eq_false_2 by exact Hneq.
        exact IH.
  Qed.

  Lemma projection_get_put_slot_state_eq
      (target : SlotT)
      (slot_state : @McpSlotState
          Validator Root Chunk MerkleProof Share Sig)
      (st : @McpLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert) :
    get_slot_state target
      (put_slot_state target slot_state st) = slot_state.
  Proof.
    unfold get_slot_state, put_slot_state.
    cbn.
    rewrite projection_lookup_slot_state_upsert_eq.
    reflexivity.
  Qed.

  Lemma projection_lookup_slot_state_upsert_neq
      (target updated : SlotT) (slot_state : McpSlotStateT)
      (states : list (SlotT * McpSlotStateT)) :
    target <> updated ->
    lookup_slot_state target
      (upsert_slot_state updated slot_state states) =
    lookup_slot_state target states.
  Proof.
    intros Hneq.
    induction states as [|[key old_state] rest IH].
    - simpl.
      rewrite bool_decide_eq_false_2 by congruence.
      reflexivity.
    - simpl.
      destruct (decide (key = updated)) as [Hkey | Hkey].
      + subst key.
        rewrite bool_decide_eq_true_2 by reflexivity.
        simpl.
        rewrite bool_decide_eq_false_2 by congruence.
        reflexivity.
      + rewrite bool_decide_eq_false_2 by exact Hkey.
        simpl.
        destruct (decide (key = target)) as [Htarget | Htarget].
        * subst key.
          rewrite bool_decide_eq_true_2 by reflexivity.
          reflexivity.
        * rewrite bool_decide_eq_false_2 by exact Htarget.
          exact IH.
  Qed.

  Lemma projection_get_put_slot_state_neq
      (target updated : SlotT) (slot_state : McpSlotStateT)
      (st : McpLocalStateT) :
    target <> updated ->
    get_slot_state target (put_slot_state updated slot_state st) =
    get_slot_state target st.
  Proof.
    intros Hneq.
    unfold get_slot_state, put_slot_state.
    simpl.
    rewrite projection_lookup_slot_state_upsert_neq by exact Hneq.
    reflexivity.
  Qed.

  Lemma projection_get_add_open_slot
      (target opened : SlotT) (st : McpLocalStateT) :
    get_slot_state target (add_open_slot opened st) =
    get_slot_state target st.
  Proof.
    unfold add_open_slot.
    destruct (slot_opened opened st).
    {
      reflexivity.
    }
    {
      change
        (get_slot_state target
           (put_slot_state opened (get_slot_state opened st) st) =
         get_slot_state target st).
      destruct (decide (target = opened)) as [Heq | Hneq].
      {
        subst target.
        rewrite projection_get_put_slot_state_eq.
        reflexivity.
      }
      {
        apply projection_get_put_slot_state_neq.
        exact Hneq.
      }
    }
  Qed.

  Lemma projection_get_open_slot_and_skip_lower
      (target opened : SlotT) (st : McpLocalStateT) :
    get_slot_state target (open_slot_and_skip_lower opened st) =
    get_slot_state target st.
  Proof.
    unfold open_slot_and_skip_lower, mark_skipped_many.
    cbn.
    apply projection_get_add_open_slot.
  Qed.

  Lemma projection_open_slot_pending
      (opened : SlotT) (st : McpLocalStateT) :
    mls_pending_proposals (open_slot_and_skip_lower opened st) =
    mls_pending_proposals st.
  Proof.
    unfold open_slot_and_skip_lower, mark_skipped_many, add_open_slot.
    destruct (slot_opened opened st); reflexivity.
  Qed.

  Lemma projection_open_slot_completed
      (opened : SlotT) (st : McpLocalStateT) :
    mls_completed_slots (open_slot_and_skip_lower opened st) =
    mls_completed_slots st.
  Proof.
    unfold open_slot_and_skip_lower, mark_skipped_many, add_open_slot.
    destruct (slot_opened opened st); reflexivity.
  Qed.

  Lemma projection_slot_opened_open_self
      (opened : SlotT) (st : McpLocalStateT) :
    slot_opened opened (open_slot_and_skip_lower opened st) = true.
  Proof.
    unfold open_slot_and_skip_lower, mark_skipped_many.
    cbn.
    unfold add_open_slot.
    destruct (slot_opened opened st) eqn:Hopened.
    {
      exact Hopened.
    }
    {
      unfold slot_opened.
      simpl.
      rewrite bool_decide_eq_true_2 by reflexivity.
      reflexivity.
    }
  Qed.

  Lemma projection_slot_opened_open_lower
      (target opened : SlotT) (st : McpLocalStateT) :
    target <> opened ->
    slot_opened target (open_slot_and_skip_lower opened st) =
    slot_opened target st.
  Proof.
    intros Hneq.
    unfold open_slot_and_skip_lower, mark_skipped_many.
    cbn.
    unfold add_open_slot.
    destruct (slot_opened opened st).
    {
      reflexivity.
    }
    {
      unfold slot_opened.
      simpl.
      rewrite bool_decide_eq_false_2 by congruence.
      reflexivity.
    }
  Qed.

  Lemma projection_slot_number_skipped_open_not_above
      (target_slot_no : nat) (opened : SlotT) (st : McpLocalStateT) :
    slot_number opened <= target_slot_no ->
    slot_number_skipped target_slot_no
      (mls_skipped_slots (open_slot_and_skip_lower opened st)) =
    slot_number_skipped target_slot_no (mls_skipped_slots st).
  Proof.
    intros Hnot_above.
    unfold open_slot_and_skip_lower, mark_skipped_many.
    cbn.
    set (st_open := add_open_slot opened st).
    assert
      (Hnew :
        slot_number_skipped target_slot_no
          (implicit_skipped_numbers
             opened (mls_open_slots st_open)
             (mls_completed_slots st_open)) = false).
    {
      destruct
        (slot_number_skipped target_slot_no
           (implicit_skipped_numbers
              opened (mls_open_slots st_open)
              (mls_completed_slots st_open))) eqn:Hskipped.
      {
        exfalso.
        apply slot_number_skipped_true_in in Hskipped.
        pose proof
          (implicit_skipped_numbers_lt
             opened (mls_open_slots st_open)
             (mls_completed_slots st_open) target_slot_no Hskipped).
        lia.
      }
      {
        reflexivity.
      }
    }
    assert
      (Hold : mls_skipped_slots st_open = mls_skipped_slots st).
    {
      unfold st_open, add_open_slot.
      destruct (slot_opened opened st); reflexivity.
    }
    unfold slot_number_skipped in Hnew |- *.
    rewrite List.existsb_app, Hnew, Hold.
    reflexivity.
  Qed.

  Lemma projection_open_slot_finalization_certificates
      (opened : SlotT) (st : McpLocalStateT) :
    mls_finalization_certificates (open_slot_and_skip_lower opened st) =
    mls_finalization_certificates st.
  Proof.
    unfold open_slot_and_skip_lower, mark_skipped_many.
    cbn.
    unfold add_open_slot.
    destruct (slot_opened opened st); reflexivity.
  Qed.

  Lemma cadence_honest_chorus_state_projects_open_watched
      (source target : McpLocalStateT) :
    cadence_honest_chorus_state_projects watched_slot source target ->
    cadence_honest_chorus_state_projects watched_slot
      (open_slot_and_skip_lower watched_slot source)
      (open_slot_and_skip_lower watched_slot target).
  Proof.
    intros Hprojects.
    destruct Hprojects as
      [Hslot Hpending Hopened Hcompleted Hskipped
       Htarget_pending Hcertificate].
    constructor.
    {
      repeat rewrite projection_get_open_slot_and_skip_lower.
      exact Hslot.
    }
    {
      unfold watched_pending_proposals.
      repeat rewrite projection_open_slot_pending.
      exact Hpending.
    }
    {
      repeat rewrite projection_slot_opened_open_self.
      reflexivity.
    }
    {
      repeat rewrite projection_open_slot_completed.
      exact Hcompleted.
    }
    {
      repeat rewrite projection_slot_number_skipped_open_not_above by lia.
      exact Hskipped.
    }
    {
      rewrite projection_open_slot_pending.
      exact Htarget_pending.
    }
    {
      unfold watched_finalization_certificates in *.
      repeat rewrite projection_open_slot_finalization_certificates.
      exact Hcertificate.
    }
  Qed.

  Lemma cadence_honest_chorus_state_projects_open_lower_source
      (opened : SlotT) (source target : McpLocalStateT) :
    slot_number opened < slot_number watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    cadence_honest_chorus_state_projects watched_slot
      (open_slot_and_skip_lower opened source) target.
  Proof.
    intros Hlower Hprojects.
    destruct Hprojects as
      [Hslot Hpending Hopened Hcompleted Hskipped
       Htarget_pending Hcertificate].
    constructor.
    {
      rewrite projection_get_open_slot_and_skip_lower.
      exact Hslot.
    }
    {
      unfold watched_pending_proposals.
      rewrite projection_open_slot_pending.
      exact Hpending.
    }
    {
      rewrite projection_slot_opened_open_lower by
        (intros Heq; subst opened; lia).
      exact Hopened.
    }
    {
      rewrite projection_open_slot_completed.
      exact Hcompleted.
    }
    {
      rewrite projection_slot_number_skipped_open_not_above by lia.
      exact Hskipped.
    }
    {
      exact Htarget_pending.
    }
    {
      unfold watched_finalization_certificates in *.
      rewrite projection_open_slot_finalization_certificates.
      exact Hcertificate.
    }
  Qed.

  Lemma projection_filter_other_slot_phase_timer_commands
      (other : SlotT) :
    other <> watched_slot ->
    List.filter
      (fun command =>
         match command with
         | ScheduleTimerAt _ tm => mcp_timer_for_slot watched_slot tm
         end)
      (slot_phase_timer_commands
         network_delta phase_gap clock_epsilon other) = [].
  Proof.
    intros Hother.
    unfold slot_phase_timer_commands, mcp_timer_for_slot, mcp_timer_slot.
    simpl.
    repeat rewrite bool_decide_eq_false_2 by congruence.
    reflexivity.
  Qed.

  Lemma projection_filter_watched_slot_phase_timer_commands :
    List.filter
      (fun command =>
         match command with
         | ScheduleTimerAt _ tm => mcp_timer_for_slot watched_slot tm
         end)
      (slot_phase_timer_commands
         network_delta phase_gap clock_epsilon watched_slot) =
    slot_phase_timer_commands
      network_delta phase_gap clock_epsilon watched_slot.
  Proof.
    unfold slot_phase_timer_commands, mcp_timer_for_slot, mcp_timer_slot.
    simpl.
    repeat rewrite bool_decide_eq_true_2 by reflexivity.
    reflexivity.
  Qed.

  Lemma projection_filter_watched_open_input_timer_commands
      (me : Validator) (st : McpLocalStateT) :
    List.filter
      (fun command =>
         match command with
         | ScheduleTimerAt _ tm => mcp_timer_for_slot watched_slot tm
         end)
      (run_honest_input_timer_commands
         me (MInputOpenSlot watched_slot) st) =
    run_honest_input_timer_commands me (MInputOpenSlot watched_slot) st.
  Proof.
    unfold run_honest_input_timer_commands, honest_input_timer_commands.
    destruct (slot_opened watched_slot st || slot_resolved watched_slot st).
    {
      reflexivity.
    }
    {
      apply projection_filter_watched_slot_phase_timer_commands.
    }
  Qed.

  Lemma finalization_certificate_for_has_slot
      (s : SlotT)
      (certificates : list (@RetainedFinalizationCertificate
                              Validator Root Share Sig FastCommitCert))
      (cert : @RetainedFinalizationCertificate
                Validator Root Share Sig FastCommitCert) :
    finalization_certificate_for s certificates = Some cert ->
    retained_finalization_slot cert = s.
  Proof.
    induction certificates as [|candidate rest IH].
    {
      discriminate.
    }
    {
      simpl.
      destruct
        (bool_decide (retained_finalization_slot candidate = s))
        eqn:Hcandidate.
      {
        intros Hfound.
        inversion Hfound; subst cert.
        apply bool_decide_eq_true_1 in Hcandidate.
        exact Hcandidate.
      }
      {
        apply IH.
      }
    }
  Qed.

  Lemma retained_finalization_message_has_certificate_slot
      (cert : @RetainedFinalizationCertificate
                Validator Root Share Sig FastCommitCert) :
    @mcp_message_slot
      Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      (@retained_finalization_message
         Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
         cert) =
      retained_finalization_slot cert.
  Proof.
    destruct cert; reflexivity.
  Qed.

  Lemma retained_finalization_recovery_message_has_certificate_slot
      (cert : @RetainedFinalizationCertificate
                Validator Root Share Sig FastCommitCert)
      (st : McpLocalStateT) :
    @mcp_message_slot
      Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
      (@retained_finalization_recovery_message
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ cert st) =
      retained_finalization_slot cert.
  Proof.
    reflexivity.
  Qed.

  Lemma ready_finalization_certificate_for_filtered
      (s : SlotT) (st : McpLocalStateT)
      (certificates :
        list (@RetainedFinalizationCertificate
                Validator Root Share Sig FastCommitCert)) :
    ready_finalization_certificate_for
      validators sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      s st certificates =
    ready_finalization_certificate_for
      validators sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      s st
      (List.filter
         (fun cert =>
            bool_decide (retained_finalization_slot cert = s))
         certificates).
  Proof.
    induction certificates as [|cert rest IH]; simpl; [reflexivity |].
    destruct
      (bool_decide (retained_finalization_slot cert = s))
      eqn:Hslot.
    - simpl.
      rewrite Hslot.
      simpl.
      destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate cert st);
        simpl; [reflexivity | exact IH].
    - simpl.
      exact IH.
  Qed.

  Lemma watched_finalization_certificates_forall
      (st : McpLocalStateT) :
    List.Forall
      (fun cert => retained_finalization_slot cert = watched_slot)
      (watched_finalization_certificates watched_slot st).
  Proof.
    apply List.Forall_forall.
    intros cert Hin.
    unfold watched_finalization_certificates in Hin.
    apply List.filter_In in Hin.
    destruct Hin as [_ Hslot].
    apply bool_decide_eq_true_1 in Hslot.
    exact Hslot.
  Qed.

  Lemma retained_finalization_recovery_ready_projects
      (cert : @RetainedFinalizationCertificate
                Validator Root Share Sig FastCommitCert)
      (source target : McpLocalStateT) :
    retained_finalization_slot cert = watched_slot ->
    get_slot_state watched_slot source = get_slot_state watched_slot target ->
    retained_finalization_recovery_ready
      validators sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate cert source =
    retained_finalization_recovery_ready
      validators sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate cert target.
  Proof.
    intros Hcert_slot Hslot.
    unfold retained_finalization_recovery_ready.
    rewrite Hcert_slot, Hslot.
    reflexivity.
  Qed.

  Lemma ready_finalization_certificate_for_projects
      (source target : McpLocalStateT) :
    cadence_honest_chorus_state_projects watched_slot source target ->
    ready_finalization_certificate_for
      validators sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      watched_slot source (mls_finalization_certificates source) =
    ready_finalization_certificate_for
      validators sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      watched_slot target (mls_finalization_certificates target).
  Proof.
    intros
      [Hslot Hpending Hopened Hcompleted Hskipped
       Htarget_pending Hcertificates].
    rewrite
      (ready_finalization_certificate_for_filtered
         watched_slot source (mls_finalization_certificates source)).
    rewrite
      (ready_finalization_certificate_for_filtered
         watched_slot target (mls_finalization_certificates target)).
    change
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate
         watched_slot source
         (watched_finalization_certificates watched_slot source) =
       ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate
         watched_slot target
         (watched_finalization_certificates watched_slot target)).
    rewrite Hcertificates.
    clear Hcertificates.
    pose proof (watched_finalization_certificates_forall target) as Hforall.
    induction Hforall as [|cert rest Hcert_slot Hrest IH]; simpl.
    - reflexivity.
    - rewrite bool_decide_eq_true_2 by exact Hcert_slot.
      simpl.
      rewrite
        (retained_finalization_recovery_ready_projects
           cert source target Hcert_slot Hslot).
      destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate cert target);
        simpl; [reflexivity | exact IH].
  Qed.

  Lemma finalize_retained_certificate_sent
      (cert : @RetainedFinalizationCertificate
                Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    finalize_retained_certificate
      validators recover_proposals fast_certificate_shares cert st = (outputs, st', sent) ->
    sent =
      @broadcast
        Validator Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert
        validators
        (match recover_proposals (retained_finalization_slot cert)
          (retained_finalization_entries cert)
          (mss_chunks (get_slot_state (retained_finalization_slot cert) st))
          (retained_finalization_shares fast_certificate_shares cert) with
         | Some _ => @retained_finalization_recovery_message
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _ cert st
         | None => retained_finalization_message cert
         end).
  Proof.
    unfold finalize_retained_certificate, emit_finalization_outputs.
    destruct (recover_proposals (retained_finalization_slot cert)
      (retained_finalization_entries cert)
      (mss_chunks (get_slot_state (retained_finalization_slot cert) st))
      (retained_finalization_shares fast_certificate_shares cert));
    intros Hfinal.
    all: inversion Hfinal; reflexivity.
  Qed.
  Arguments finalize_retained_certificate_sent {cert st st' outputs sent} _.

  Lemma cadence_finalize_retained_certificate_watched_projects
      (cert : @RetainedFinalizationCertificate
                Validator Root Share Sig FastCommitCert)
      (source target source' target' : McpLocalStateT)
      (source_outputs target_outputs : list McpOutputT)
      (source_sent target_sent : list (Validator * McpMessageT)) :
    retained_finalization_slot cert = watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    finalize_retained_certificate
      validators recover_proposals fast_certificate_shares cert source =
      (source_outputs, source', source_sent) ->
    finalize_retained_certificate
      validators recover_proposals fast_certificate_shares cert target =
      (target_outputs, target', target_sent) ->
    cadence_mcp_outputs_project source_outputs target_outputs /\
    source_sent = target_sent /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Hcert_slot Hprojects Hsource Htarget.
    destruct Hprojects as
      [Hslot Hpending Hopened Hcompleted Hskipped
       Htarget_pending Hcertificate].
    unfold finalize_retained_certificate in Hsource, Htarget.
    rewrite Hcert_slot in Hsource, Htarget.
    rewrite Hslot in Hsource.
    destruct (recover_proposals watched_slot (retained_finalization_entries cert)
      (mss_chunks (get_slot_state watched_slot target))
      (retained_finalization_shares fast_certificate_shares cert)).
    2: {
      inversion Hsource; inversion Htarget; subst.
      split; [reflexivity|]. split; [reflexivity|].
      constructor; assumption.
    }
    unfold emit_finalization_outputs in Hsource, Htarget.
    inversion Hsource; inversion Htarget; subst; clear Hsource Htarget.
    split.
    {
      reflexivity.
    }
    split.
    {
      unfold retained_finalization_recovery_message.
      rewrite Hslot.
      reflexivity.
    }
    constructor.
    {
      unfold update_slot_state.
      repeat rewrite projection_get_put_slot_state_eq.
      change
        (mark_slot_finalized
           (get_slot_state (retained_finalization_slot cert) source) =
         mark_slot_finalized
           (get_slot_state (retained_finalization_slot cert) target)).
      exact (f_equal mark_slot_finalized Hslot).
    }
    {
      exact Hpending.
    }
    {
      exact Hopened.
    }
    {
      unfold slot_number_completed.
      simpl.
      repeat rewrite bool_decide_eq_true_2 by reflexivity.
      reflexivity.
    }
    {
      exact Hskipped.
    }
    {
      exact Htarget_pending.
    }
    {
      exact Hcertificate.
    }
  Qed.

  Arguments cadence_finalize_retained_certificate_watched_projects
    {cert source target source' target' source_outputs target_outputs
      source_sent target_sent} _ _ _ _.

  Lemma cadence_finalize_retained_certificate_other_projects
      (cert : @RetainedFinalizationCertificate
                Validator Root Share Sig FastCommitCert)
      (source target source' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    slot_number (retained_finalization_slot cert) <>
      slot_number watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    finalize_retained_certificate
      validators recover_proposals fast_certificate_shares cert source = (outputs, source', sent) ->
    cadence_honest_chorus_state_projects watched_slot source' target.
  Proof.
    intros Hnumber Hprojects Hfinal.
    pose proof Hprojects as Hprojects_original.
    destruct Hprojects as
      [Hstate Hpending Hopened Hcompleted Hskipped
       Htarget_pending Hcertificate].
    unfold finalize_retained_certificate, emit_finalization_outputs in Hfinal.
    lazymatch type of Hfinal with
    | context [recover_proposals ?s0 ?entries ?chunks ?shares] =>
      destruct (recover_proposals s0 entries chunks shares)
    end.
    2: { inversion Hfinal; subst. exact Hprojects_original. }
    inversion Hfinal; subst; clear Hfinal.
    constructor.
    {
      unfold update_slot_state.
      rewrite projection_get_put_slot_state_neq by congruence.
      exact Hstate.
    }
    {
      exact Hpending.
    }
    {
      exact Hopened.
    }
    {
      unfold slot_number_completed.
      simpl.
      rewrite bool_decide_eq_false_2 by exact Hnumber.
      exact Hcompleted.
    }
    {
      exact Hskipped.
    }
    {
      exact Htarget_pending.
    }
    {
      exact Hcertificate.
    }
  Qed.

  Lemma cadence_process_retained_finalization_certificate_watched_projects
      (cert : @RetainedFinalizationCertificate
                Validator Root Share Sig FastCommitCert)
      (source target source' target' : McpLocalStateT)
      (source_outputs target_outputs : list McpOutputT)
      (source_sent target_sent : list (Validator * McpMessageT)) :
    retained_finalization_slot cert = watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    process_retained_finalization_certificate
      validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate cert source =
      (source_outputs, source', source_sent) ->
    process_retained_finalization_certificate
      validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate cert target =
      (target_outputs, target', target_sent) ->
    cadence_mcp_outputs_project source_outputs target_outputs /\
    source_sent = target_sent /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Hcert_slot Hprojects Hsource Htarget.
    unfold process_retained_finalization_certificate in Hsource, Htarget.
    rewrite <-
      (retained_finalization_recovery_ready_projects
         cert source target Hcert_slot
         (cadence_projected_slot_state Hprojects))
      in Htarget.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate cert source).
    {
      eapply cadence_finalize_retained_certificate_watched_projects;
        eassumption.
    }
    {
      inversion Hsource; inversion Htarget; subst; clear Hsource Htarget.
      split.
      {
        unfold cadence_mcp_outputs_project.
        reflexivity.
      }
      split; [reflexivity | exact Hprojects].
    }
  Qed.

  Lemma cadence_open_chorus_slot_watched_projects
      (me : Validator) (source target source' target' : McpLocalStateT)
      source_outputs target_outputs
      source_sent target_sent source_commands :
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_open_chorus_slot me watched_slot source =
      (source_outputs, source', source_sent, source_commands) ->
    run_honest_input me (MInputOpenSlot watched_slot) target =
      (target_outputs, target', target_sent) ->
    cadence_mcp_outputs_project source_outputs target_outputs /\
    mcp_sent_for_slot watched_slot source_sent = target_sent /\
    source_commands =
      run_honest_input_timer_commands
        me (MInputOpenSlot watched_slot) target /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Hprojects Hsource Htarget.
    pose proof (cadence_honest_chorus_state_projects_resolved Hprojects)
      as Hresolved.
    pose proof (cadence_projected_opened Hprojects) as Hopened.
    assert
      (Hguard :
        slot_opened watched_slot source || slot_resolved watched_slot source =
        slot_opened watched_slot target || slot_resolved watched_slot target).
    {
      rewrite Hopened, Hresolved.
      reflexivity.
    }
    unfold run_open_chorus_slot, cadence_open_chorus_slot in Hsource.
    unfold run_honest_input, honest_input_handler in Htarget.
    unfold honest_open_slot_handler in Htarget.
    unfold run_honest_input_timer_commands, honest_input_timer_commands.
    rewrite <- Hguard in Htarget |- *.
    destruct
      (slot_opened watched_slot source || slot_resolved watched_slot source)
      eqn:Hsource_guard.
    {
      inversion Hsource; inversion Htarget; subst; clear Hsource Htarget.
      split; [reflexivity |].
      split; [reflexivity |].
      split; [reflexivity | exact Hprojects].
    }
    {
      unfold honest_open_slot_handler in Hsource.
      rewrite Hsource_guard in Hsource.
      simpl in Hsource.
      assert
        (Hsource_certificate_list :
          mls_finalization_certificates
            (add_open_slot watched_slot source) =
          mls_finalization_certificates
            (open_slot_and_skip_lower watched_slot source)).
      {
        rewrite projection_open_slot_finalization_certificates.
        unfold add_open_slot.
        destruct (slot_opened watched_slot source); reflexivity.
      }
      rewrite Hsource_certificate_list in Hsource.
      pose proof
        (cadence_honest_chorus_state_projects_open_watched Hprojects)
        as Hopen_projects.
      pose proof
        (ready_finalization_certificate_for_projects Hopen_projects)
        as Hcertificate.
      rewrite <- Hcertificate in Htarget.
      destruct
        (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate
           watched_slot
           (open_slot_and_skip_lower watched_slot source)
           (mls_finalization_certificates
              (open_slot_and_skip_lower watched_slot source)))
        as [cert |] eqn:Hcert.
      {
        destruct
          (ready_finalization_certificate_for_spec
             validators sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate
             watched_slot
             (open_slot_and_skip_lower watched_slot source)
             (mls_finalization_certificates
                (open_slot_and_skip_lower watched_slot source))
             Hcert)
          as [Hcert_slot Hready_source].
        assert
          (Hready_target :
            retained_finalization_recovery_ready
              validators sign_fallback_entry sign_commit_entries
              valid_commit_vote valid_fast_commit_certificate cert
              (open_slot_and_skip_lower watched_slot target) = true).
        {
          rewrite <-
            (retained_finalization_recovery_ready_projects
               cert
               (open_slot_and_skip_lower watched_slot source)
               (open_slot_and_skip_lower watched_slot target)
               Hcert_slot
               (cadence_projected_slot_state Hopen_projects)).
          exact Hready_source.
        }
        assert
          (Hvalid :
            retained_finalization_certificate_valid
              validators sign_fallback_entry sign_commit_entries
              valid_commit_vote valid_fast_commit_certificate cert = true).
        {
          unfold retained_finalization_recovery_ready in Hready_source.
          apply Bool.andb_true_iff in Hready_source.
          exact (proj1 Hready_source).
        }
        rewrite Hvalid, Hready_source in Hsource.
        rewrite Hvalid, Hready_target in Htarget.
        destruct
          (finalize_retained_certificate
             (MvbaCert:=MvbaCert)
             validators recover_proposals fast_certificate_shares cert
             (open_slot_and_skip_lower watched_slot source))
          as [[final_source_outputs final_source] final_source_sent]
          eqn:Hfinal_source.
        destruct
          (finalize_retained_certificate
             (MvbaCert:=MvbaCert)
             validators recover_proposals fast_certificate_shares cert
             (open_slot_and_skip_lower watched_slot target))
          as [[final_target_outputs final_target] final_target_sent]
          eqn:Hfinal_target.
        pose proof
          (cadence_finalize_retained_certificate_watched_projects
             Hcert_slot Hopen_projects Hfinal_source Hfinal_target)
          as Hfinal_projects.
        destruct Hfinal_projects as
          [Hfinal_outputs [Hfinal_sent Hfinal_state]].
        assert
          (Hsent_filtered :
            mcp_sent_for_slot watched_slot final_source_sent =
            final_target_sent).
        {
          rewrite Hfinal_sent.
          rewrite (finalize_retained_certificate_sent Hfinal_target).
          lazymatch goal with
          | |- context [recover_proposals ?s0 ?entries ?chunks ?shares] =>
            destruct (recover_proposals s0 entries chunks shares)
          end.
          all: apply mcp_sent_for_slot_broadcast_same.
          2: { destruct cert; exact Hcert_slot. }
          rewrite
            retained_finalization_recovery_message_has_certificate_slot.
          exact Hcert_slot.
        }
        inversion Hsource; inversion Htarget; subst; clear Hsource Htarget.
        split.
        {
          unfold cadence_mcp_outputs_project in *.
          simpl.
          rewrite <- Hfinal_outputs.
          reflexivity.
        }
        split.
        {
          exact Hsent_filtered.
        }
        split; [reflexivity |].
        exact Hfinal_state.
      }
      {
        inversion Hsource; inversion Htarget; subst; clear Hsource Htarget.
        split.
        {
          reflexivity.
        }
        split.
        {
          rewrite mcp_sent_for_slot_buffered_messages_for_replay.
          rewrite
            (cadence_projected_slot_state Hopen_projects).
          reflexivity.
        }
        split.
        {
          reflexivity.
        }
        {
          exact Hopen_projects.
        }
      }
    }
  Qed.

  Lemma cadence_open_chorus_slot_other_projects
      (me : Validator) (opened : SlotT)
      (source target source' : McpLocalStateT)
      (source_outputs : list McpOutputT)
      (source_sent : list (Validator * McpMessageT))
      (source_commands : list (timer_command (@McpTimer Validator))) :
    slot_number opened <> slot_number watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    cadence_honest_chorus_state_projects watched_slot
      (open_slot_and_skip_lower opened source) target ->
    run_open_chorus_slot me opened source =
      (source_outputs, source', source_sent, source_commands) ->
    mcp_sent_for_slot watched_slot source_sent = [] /\
    List.filter
      (fun command =>
         match command with
         | ScheduleTimerAt _ tm => mcp_timer_for_slot watched_slot tm
         end)
      source_commands = [] /\
    cadence_honest_chorus_state_projects watched_slot source' target.
  Proof.
    intros Hnumber Hprojects Hopen_projects Hsource.
    unfold run_open_chorus_slot, cadence_open_chorus_slot in Hsource.
    destruct
      (slot_opened opened source || slot_resolved opened source)
      eqn:Hguard.
    {
      inversion Hsource; subst; clear Hsource.
      split.
      {
        reflexivity.
      }
      split.
      {
        reflexivity.
      }
      {
        exact Hprojects.
      }
    }
    {
      unfold honest_open_slot_handler in Hsource.
      rewrite Hguard in Hsource.
      simpl in Hsource.
      assert
        (Hsource_certificate_list :
          mls_finalization_certificates (add_open_slot opened source) =
          mls_finalization_certificates
            (open_slot_and_skip_lower opened source)).
      {
        rewrite projection_open_slot_finalization_certificates.
        unfold add_open_slot.
        destruct (slot_opened opened source); reflexivity.
      }
      rewrite Hsource_certificate_list in Hsource.
      destruct
        (ready_finalization_certificate_for
           validators sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate
           opened
           (open_slot_and_skip_lower opened source)
           (mls_finalization_certificates
              (open_slot_and_skip_lower opened source)))
        as [cert |] eqn:Hcert.
      {
        destruct
          (ready_finalization_certificate_for_spec
             validators sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate
             opened
             (open_slot_and_skip_lower opened source)
             (mls_finalization_certificates
                (open_slot_and_skip_lower opened source))
             Hcert)
          as [Hcert_slot Hready].
        assert
          (Hvalid :
            retained_finalization_certificate_valid
              validators sign_fallback_entry sign_commit_entries
              valid_commit_vote valid_fast_commit_certificate cert = true).
        {
          pose proof Hready as Hready_components.
          unfold retained_finalization_recovery_ready in Hready_components.
          apply Bool.andb_true_iff in Hready_components.
          exact (proj1 Hready_components).
        }
        rewrite Hvalid, Hready in Hsource.
        destruct
          (finalize_retained_certificate
             (MvbaCert:=MvbaCert)
             validators recover_proposals fast_certificate_shares cert
             (open_slot_and_skip_lower opened source))
          as [[final_outputs final_state] final_sent]
          eqn:Hfinal.
        inversion Hsource; subst; clear Hsource.
        assert
          (Hcert_number :
            slot_number (retained_finalization_slot cert) <>
            slot_number watched_slot).
        {
          exact Hnumber.
        }
        split.
        {
          rewrite (finalize_retained_certificate_sent Hfinal).
          lazymatch goal with
          | |- context [recover_proposals ?s0 ?entries ?chunks ?shares] =>
            destruct (recover_proposals s0 entries chunks shares)
          end.
          all: apply mcp_sent_for_slot_broadcast_other.
          2: { rewrite retained_finalization_message_has_certificate_slot.
            congruence. }
          rewrite
            retained_finalization_recovery_message_has_certificate_slot.
          congruence.
        }
        split.
        {
          apply projection_filter_other_slot_phase_timer_commands.
          intros Heq.
          apply Hnumber.
          f_equal.
          exact Heq.
        }
        {
          eapply cadence_finalize_retained_certificate_other_projects.
          {
            exact Hcert_number.
          }
          {
            exact Hopen_projects.
          }
          {
            exact Hfinal.
          }
        }
      }
      {
        inversion Hsource; subst; clear Hsource.
        split.
        {
          apply mcp_sent_for_slot_buffered_messages_for_replay_other.
          exact Hnumber.
        }
        split.
        {
          apply projection_filter_other_slot_phase_timer_commands.
          intros Heq.
          apply Hnumber.
          f_equal.
          exact Heq.
        }
        {
          exact Hopen_projects.
        }
      }
    }
  Qed.

  Lemma cadence_open_chorus_slot_lower_stutters
      (me : Validator) (opened : SlotT)
      (source target source' : McpLocalStateT)
      (source_outputs : list (@McpOutput Validator Payload Root Sig))
      (source_sent : list (Validator * McpMessageT))
      (source_commands : list (timer_command (@McpTimer Validator))) :
    slot_number opened < slot_number watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_open_chorus_slot me opened source =
      (source_outputs, source', source_sent, source_commands) ->
    mcp_sent_for_slot watched_slot source_sent = [] /\
    List.filter
      (fun command =>
         match command with
         | ScheduleTimerAt _ tm => mcp_timer_for_slot watched_slot tm
         end)
      source_commands = [] /\
    cadence_honest_chorus_state_projects watched_slot source' target.
  Proof.
    intros Hlower Hprojects Hsource.
    eapply
      (@cadence_open_chorus_slot_other_projects
         me opened source target source' source_outputs
         source_sent source_commands).
    {
      lia.
    }
    {
      exact Hprojects.
    }
    {
      apply cadence_honest_chorus_state_projects_open_lower_source;
        assumption.
    }
    {
      exact Hsource.
    }
  Qed.

  Lemma projection_slot_opened_implies_number_opened
      (s : SlotT) (st : McpLocalStateT) :
    slot_opened s st = true ->
    slot_number_opened (slot_number s) (mls_open_slots st) = true.
  Proof.
    unfold slot_opened, slot_number_opened.
    intros Hopened.
    apply List.existsb_exists in Hopened.
    destruct Hopened as [opened [Hin Heq]].
    apply bool_decide_eq_true_1 in Heq.
    subst opened.
    apply List.existsb_exists.
    exists s.
    split; [exact Hin |].
    apply bool_decide_eq_true_2.
    reflexivity.
  Qed.

  Lemma projection_slot_number_skipped_open_inactive
      (opened : SlotT) (st : McpLocalStateT) :
    (slot_opened watched_slot st || slot_resolved watched_slot st) = true ->
    slot_number_skipped (slot_number watched_slot)
      (mls_skipped_slots (open_slot_and_skip_lower opened st)) =
    slot_number_skipped (slot_number watched_slot) (mls_skipped_slots st).
  Proof.
    intros Hinactive.
    unfold open_slot_and_skip_lower, mark_skipped_many.
    cbn.
    set (st_open := add_open_slot opened st).
    assert
      (Hold_skipped : mls_skipped_slots st_open = mls_skipped_slots st).
    {
      unfold st_open, add_open_slot.
      destruct (slot_opened opened st); reflexivity.
    }
    destruct
      (slot_number_skipped
         (slot_number watched_slot) (mls_skipped_slots st))
      eqn:Hskipped.
    {
      apply slot_number_skipped_app_true_r.
      rewrite Hold_skipped.
      exact Hskipped.
    }
    {
      assert
        (Hopened_or_completed :
          slot_opened watched_slot st = true \/
          slot_number_completed
            (slot_number watched_slot) (mls_completed_slots st) = true).
      {
        unfold slot_resolved, slot_number_resolved in Hinactive.
        rewrite Hskipped, Bool.orb_false_r in Hinactive.
        apply Bool.orb_true_iff in Hinactive.
        exact Hinactive.
      }
      assert
        (Hnew :
          slot_number_skipped (slot_number watched_slot)
            (implicit_skipped_numbers
               opened (mls_open_slots st_open)
               (mls_completed_slots st_open)) = false).
      {
        destruct
          (slot_number_skipped (slot_number watched_slot)
             (implicit_skipped_numbers
                opened (mls_open_slots st_open)
                (mls_completed_slots st_open))) eqn:Hnew_skipped.
        {
          exfalso.
          apply slot_number_skipped_true_in in Hnew_skipped.
          destruct Hopened_or_completed as [Hopened | Hcompleted].
          {
            pose proof
              (implicit_skipped_numbers_not_opened
                 opened (mls_open_slots st_open)
                 (mls_completed_slots st_open)
                 (slot_number watched_slot) Hnew_skipped)
              as Hnot_opened.
            assert
              (Hopened_number :
                slot_number_opened (slot_number watched_slot)
                  (mls_open_slots st_open) = true).
            {
              unfold st_open.
              apply add_open_slot_opened_slots_preserved.
              apply projection_slot_opened_implies_number_opened.
              exact Hopened.
            }
            congruence.
          }
          {
            pose proof
              (implicit_skipped_numbers_not_completed
                 opened (mls_open_slots st_open)
                 (mls_completed_slots st_open)
                 (slot_number watched_slot) Hnew_skipped)
              as Hnot_completed.
            assert
              (Hcompleted_open :
                slot_number_completed (slot_number watched_slot)
                  (mls_completed_slots st_open) = true).
            {
              unfold st_open, add_open_slot.
              destruct (slot_opened opened st); exact Hcompleted.
            }
            congruence.
          }
        }
        {
          reflexivity.
        }
      }
      apply slot_number_skipped_app_false.
      {
        exact Hnew.
      }
      {
        rewrite Hold_skipped.
        exact Hskipped.
      }
    }
  Qed.

  Lemma cadence_honest_chorus_state_projects_open_other_inactive
      (opened : SlotT) (source target : McpLocalStateT) :
    opened <> watched_slot ->
    (slot_opened watched_slot source || slot_resolved watched_slot source) =
      true ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    cadence_honest_chorus_state_projects watched_slot
      (open_slot_and_skip_lower opened source) target.
  Proof.
    intros Hother Hinactive Hprojects.
    destruct Hprojects as
      [Hslot Hpending Hopened Hcompleted Hskipped
       Htarget_pending Hcertificate].
    constructor.
    {
      rewrite projection_get_open_slot_and_skip_lower.
      exact Hslot.
    }
    {
      unfold watched_pending_proposals.
      rewrite projection_open_slot_pending.
      exact Hpending.
    }
    {
      rewrite projection_slot_opened_open_lower by congruence.
      exact Hopened.
    }
    {
      rewrite projection_open_slot_completed.
      exact Hcompleted.
    }
    {
      rewrite projection_slot_number_skipped_open_inactive by
        exact Hinactive.
      exact Hskipped.
    }
    {
      exact Htarget_pending.
    }
    {
      unfold watched_finalization_certificates in *.
      rewrite projection_open_slot_finalization_certificates.
      exact Hcertificate.
    }
  Qed.

  Lemma cadence_open_chorus_slot_other_inactive_stutters
      (me : Validator) (opened : SlotT)
      (source target source' : McpLocalStateT)
      (source_outputs : list (@McpOutput Validator Payload Root Sig))
      (source_sent : list (Validator * McpMessageT))
      (source_commands : list (timer_command (@McpTimer Validator))) :
    slot_number opened <> slot_number watched_slot ->
    (slot_opened watched_slot source || slot_resolved watched_slot source) =
      true ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_open_chorus_slot me opened source =
      (source_outputs, source', source_sent, source_commands) ->
    mcp_sent_for_slot watched_slot source_sent = [] /\
    List.filter
      (fun command =>
         match command with
         | ScheduleTimerAt _ tm => mcp_timer_for_slot watched_slot tm
         end)
      source_commands = [] /\
    cadence_honest_chorus_state_projects watched_slot source' target.
  Proof.
    intros Hnumber Hinactive Hprojects Hsource.
    eapply
      (@cadence_open_chorus_slot_other_projects
         me opened source target source' source_outputs
         source_sent source_commands).
    {
      exact Hnumber.
    }
    {
      exact Hprojects.
    }
    {
      apply cadence_honest_chorus_state_projects_open_other_inactive.
      {
        congruence.
      }
      {
        exact Hinactive.
      }
      {
        exact Hprojects.
      }
    }
    {
      exact Hsource.
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_inactive_stutters
      (me : Validator) (prefix_limit watched_slot_no : nat)
      (scheduled_slots : list nat)
      (source target source' : McpLocalStateT)
      (source_outputs : list (@McpOutput Validator Payload Root Sig))
      (source_sent : list (Validator * McpMessageT))
      (source_commands : list (timer_command (@McpTimer Validator))) :
    watched_slot = acs_slot_at conductor_config watched_slot_no ->
    slot_number watched_slot = watched_slot_no ->
    (forall scheduled_slot_no,
      In scheduled_slot_no scheduled_slots ->
      slot_number (acs_slot_at conductor_config scheduled_slot_no) =
      scheduled_slot_no) ->
    (slot_opened watched_slot source || slot_resolved watched_slot source) =
      true ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_open_scheduled_prefix
      me prefix_limit scheduled_slots source =
      (source_outputs, source', source_sent, source_commands) ->
    mcp_sent_for_slot watched_slot source_sent = [] /\
    List.filter
      (fun command =>
         match command with
         | ScheduleTimerAt _ tm => mcp_timer_for_slot watched_slot tm
         end)
      source_commands = [] /\
    cadence_honest_chorus_state_projects watched_slot source' target.
  Proof.
    intros Hwatched Hwatched_number Hnumbers.
    revert source source_outputs source' source_sent source_commands.
    induction scheduled_slots as [|slot_no rest IH];
      intros source source_outputs source' source_sent source_commands
        Hinactive Hprojects Hprefix.
    {
      inversion Hprefix; subst; clear Hprefix.
      split; [reflexivity |].
      split; [reflexivity | exact Hprojects].
    }
    {
      change
        ((let '(mcp_outputs, chorus', mcp_sent, mcp_timer_commands) :=
            if bool_decide (slot_no <= prefix_limit)
            then
              run_open_chorus_slot me
                (acs_slot_at conductor_config slot_no) source
            else ([], source, [], []) in
          let '(rest_outputs, chorus'', rest_sent, rest_timer_commands) :=
            run_open_scheduled_prefix
              me prefix_limit rest chorus' in
          (coalesce_prefix_open_outputs mcp_outputs rest_outputs,
           chorus'',
           mcp_sent ++ rest_sent,
           mcp_timer_commands ++ rest_timer_commands)) =
         (source_outputs, source', source_sent, source_commands))
        in Hprefix.
      destruct (bool_decide (slot_no <= prefix_limit)) eqn:Hle.
      {
        apply bool_decide_eq_true_1 in Hle.
        destruct
          (run_open_chorus_slot me
             (acs_slot_at conductor_config slot_no) source)
          as [[[outputs1 source1] sent1] commands1] eqn:Hopen.
        destruct
          (run_open_scheduled_prefix
             me prefix_limit rest source1)
          as [[[outputs2 source2] sent2] commands2] eqn:Hrest.
        inversion Hprefix;
          subst source_outputs source' source_sent source_commands;
          clear Hprefix.
        destruct (decide (slot_no = watched_slot_no))
          as [Heq | Hneq].
        {
          subst slot_no.
          rewrite <- Hwatched in Hopen.
          unfold run_open_chorus_slot, cadence_open_chorus_slot in Hopen.
          rewrite Hinactive in Hopen.
          inversion Hopen; subst; clear Hopen.
          eapply IH.
          {
            intros scheduled_slot_no Hin.
            apply Hnumbers.
            right.
            exact Hin.
          }
          {
            exact Hinactive.
          }
          {
            exact Hprojects.
          }
          {
            exact Hrest.
          }
        }
        {
          assert
            (Hopened_number :
              slot_number (acs_slot_at conductor_config slot_no) = slot_no).
          {
            apply Hnumbers.
            left.
            reflexivity.
          }
          assert
            (Hother_number :
              slot_number (acs_slot_at conductor_config slot_no) <>
              slot_number watched_slot).
          {
            rewrite Hopened_number, Hwatched_number.
            exact Hneq.
          }
          destruct
            (@cadence_open_chorus_slot_other_inactive_stutters
               me (acs_slot_at conductor_config slot_no)
               source target source1 outputs1 sent1 commands1
               Hother_number Hinactive Hprojects Hopen)
            as [Hsent1 [Hcommands1 Hprojects1]].
          assert
            (Htarget_inactive :
              (slot_opened watched_slot target ||
               slot_resolved watched_slot target) = true).
          {
            rewrite <- (cadence_projected_opened Hprojects).
            rewrite <-
              (cadence_honest_chorus_state_projects_resolved Hprojects).
            exact Hinactive.
          }
          assert
            (Hsource1_inactive :
              (slot_opened watched_slot source1 ||
               slot_resolved watched_slot source1) = true).
          {
            rewrite (cadence_projected_opened Hprojects1).
            rewrite
              (cadence_honest_chorus_state_projects_resolved Hprojects1).
            exact Htarget_inactive.
          }
          destruct
            (IH
               (fun scheduled_slot_no Hin =>
                  Hnumbers scheduled_slot_no (or_intror Hin))
               source1 outputs2 source2 sent2 commands2
               Hsource1_inactive Hprojects1 Hrest)
            as [Hsent2 [Hcommands2 Hprojects2]].
          split.
          {
            rewrite mcp_sent_for_slot_app, Hsent1, Hsent2.
            reflexivity.
          }
          split.
          {
            rewrite List.filter_app, Hcommands1, Hcommands2.
            reflexivity.
          }
          {
            exact Hprojects2.
          }
        }
      }
      {
        destruct
          (run_open_scheduled_prefix
             me prefix_limit rest source)
          as [[[outputs2 source2] sent2] commands2] eqn:Hrest.
        inversion Hprefix;
          subst source_outputs source' source_sent source_commands;
          clear Hprefix.
        eapply IH.
        {
          intros scheduled_slot_no Hin.
          apply Hnumbers.
          right.
          exact Hin.
        }
        {
          exact Hinactive.
        }
        {
          exact Hprojects.
        }
        {
          exact Hrest.
        }
      }
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_projects_watched_open
      (me : Validator) (prefix_limit watched_slot_no : nat)
      (scheduled_slots : list nat)
      (source target source' target' : McpLocalStateT)
      (source_outputs target_outputs :
        list (@McpOutput Validator Payload Root Sig))
      (source_sent target_sent : list (Validator * McpMessageT))
      (source_commands : list (timer_command (@McpTimer Validator))) :
    watched_slot = acs_slot_at conductor_config watched_slot_no ->
    (forall scheduled_slot_no,
      In scheduled_slot_no scheduled_slots ->
      slot_number (acs_slot_at conductor_config scheduled_slot_no) =
      scheduled_slot_no) ->
    scheduled_prefix_reaches_slot watched_slot_no scheduled_slots ->
    watched_slot_no <= prefix_limit ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_open_scheduled_prefix
      me prefix_limit scheduled_slots source =
      (source_outputs, source', source_sent, source_commands) ->
    run_honest_input me (MInputOpenSlot watched_slot) target =
      (target_outputs, target', target_sent) ->
    mcp_sent_for_slot watched_slot source_sent = target_sent /\
    List.filter
      (fun command =>
         match command with
         | ScheduleTimerAt _ tm => mcp_timer_for_slot watched_slot tm
         end)
      source_commands =
      run_honest_input_timer_commands
        me (MInputOpenSlot watched_slot) target /\
    cadence_honest_chorus_state_projects watched_slot source' target' /\
    (forall pv,
      In (MOutputFinalized pv) target_outputs ->
      In (MOutputFinalized pv) source_outputs) /\
    (forall opened,
      In (MOutputOpened opened) target_outputs ->
      opened = watched_slot /\
      In (MOutputOpened watched_slot) source_outputs).
  Proof.
    intros Hwatched Hnumbers Hreaches Hwithin.
    assert
      (Hwatched_number : slot_number watched_slot = watched_slot_no).
    {
      rewrite Hwatched.
      apply Hnumbers.
      apply scheduled_prefix_reaches_slot_in.
      exact Hreaches.
    }
    revert source target source_outputs target_outputs source' target'
      source_sent target_sent source_commands Hreaches.
    induction scheduled_slots as [|slot_no rest IH];
      intros source target source_outputs target_outputs source' target'
        source_sent target_sent source_commands Hreaches Hprojects Hprefix
        Htarget.
    {
      contradiction.
    }
    {
      simpl in Hreaches.
      change
        ((let '(mcp_outputs, chorus', mcp_sent, mcp_timer_commands) :=
            if bool_decide (slot_no <= prefix_limit)
            then
              run_open_chorus_slot me
                (acs_slot_at conductor_config slot_no) source
            else ([], source, [], []) in
          let '(rest_outputs, chorus'', rest_sent, rest_timer_commands) :=
            run_open_scheduled_prefix
              me prefix_limit rest chorus' in
          (coalesce_prefix_open_outputs mcp_outputs rest_outputs,
           chorus'',
           mcp_sent ++ rest_sent,
           mcp_timer_commands ++ rest_timer_commands)) =
         (source_outputs, source', source_sent, source_commands))
        in Hprefix.
      destruct Hreaches as [Hhead | [Hhead_lower Hrest_reaches]].
      {
        subst slot_no.
        rewrite bool_decide_eq_true_2 in Hprefix by exact Hwithin.
        destruct
          (run_open_chorus_slot me
             (acs_slot_at conductor_config watched_slot_no) source)
          as [[[outputs1 source1] sent1] commands1] eqn:Hopen.
        destruct
          (run_open_scheduled_prefix
             me prefix_limit rest source1)
          as [[[outputs2 source2] sent2] commands2] eqn:Hrest.
        inversion Hprefix;
          subst source_outputs source' source_sent source_commands;
          clear Hprefix.
        rewrite <- Hwatched in Hopen.
        destruct
          (cadence_open_chorus_slot_watched_projects
             me Hprojects Hopen Htarget)
          as [Houtputs1 [Hsent1 [Hcommands1 Hprojects1]]].
        assert
          (Hsource1_inactive :
            (slot_opened watched_slot source1 ||
             slot_resolved watched_slot source1) = true).
        {
          unfold run_open_chorus_slot, cadence_open_chorus_slot in Hopen.
          destruct
            (slot_opened watched_slot source ||
             slot_resolved watched_slot source) eqn:Hguard.
          {
            inversion Hopen; subst; clear Hopen.
            exact Hguard.
          }
          {
            unfold honest_open_slot_handler in Hopen.
            rewrite Hguard in Hopen.
            simpl in Hopen.
            assert
              (Hsource_certificate_list :
                mls_finalization_certificates
                  (add_open_slot watched_slot source) =
                mls_finalization_certificates
                  (open_slot_and_skip_lower watched_slot source)).
            {
              rewrite projection_open_slot_finalization_certificates.
              unfold add_open_slot.
              destruct (slot_opened watched_slot source); reflexivity.
            }
            rewrite Hsource_certificate_list in Hopen.
            destruct
              (ready_finalization_certificate_for
                 validators sign_fallback_entry sign_commit_entries
                 valid_commit_vote valid_fast_commit_certificate
                 watched_slot
                 (open_slot_and_skip_lower watched_slot source)
                 (mls_finalization_certificates
                    (open_slot_and_skip_lower watched_slot source)))
              as [cert |] eqn:Hcert.
            {
              destruct
                (ready_finalization_certificate_for_spec
                   validators sign_fallback_entry sign_commit_entries
                   valid_commit_vote valid_fast_commit_certificate
                   watched_slot
                   (open_slot_and_skip_lower watched_slot source)
                   (mls_finalization_certificates
                      (open_slot_and_skip_lower watched_slot source))
                   Hcert)
                as [Hcert_slot Hready].
              assert
                (Hvalid :
                  retained_finalization_certificate_valid
                    validators sign_fallback_entry sign_commit_entries
                    valid_commit_vote valid_fast_commit_certificate cert =
                  true).
              {
                pose proof Hready as Hready_components.
                unfold retained_finalization_recovery_ready
                  in Hready_components.
                apply Bool.andb_true_iff in Hready_components.
                exact (proj1 Hready_components).
              }
              rewrite Hvalid, Hready in Hopen.
              expose_finalization_recovery Hopen ltac:(
                inversion Hopen; subst; clear Hopen;
                rewrite projection_slot_opened_open_self; reflexivity).
              unfold
                finalize_retained_certificate, emit_finalization_outputs
                in Hopen.
              inversion Hopen; subst; clear Hopen.
              apply Bool.orb_true_iff.
              right.
              unfold slot_resolved, slot_number_resolved.
              apply Bool.orb_true_iff.
              left.
              simpl.
              rewrite Hcert_slot.
              apply slot_number_completed_cons_true.
            }
            {
              inversion Hopen; subst; clear Hopen.
              rewrite projection_slot_opened_open_self.
              reflexivity.
            }
          }
        }
        destruct
          (cadence_open_scheduled_prefix_inactive_stutters
             me prefix_limit rest (watched_slot_no:=watched_slot_no)
             (source:=source1) (target:=target')
             (source_outputs:=outputs2) (source':=source2)
             (source_sent:=sent2) (source_commands:=commands2)
             Hwatched Hwatched_number
             (fun scheduled_slot_no Hin =>
                Hnumbers scheduled_slot_no (or_intror Hin))
             Hsource1_inactive Hprojects1 Hrest)
          as [Hsent2 [Hcommands2 Hprojects2]].
        split.
        {
          rewrite mcp_sent_for_slot_app, Hsent1, Hsent2, app_nil_r.
          reflexivity.
        }
        split.
        {
          rewrite List.filter_app, Hcommands2, app_nil_r.
          rewrite Hcommands1.
          apply projection_filter_watched_open_input_timer_commands.
        }
        {
          split.
          {
            exact Hprojects2.
          }
          {
            split.
            {
              intros pv Hin.
              assert (Hin1 : In (MOutputFinalized pv) outputs1).
              {
                apply projection_outputs_without_logs_finalized_inv.
                unfold cadence_mcp_outputs_project in Houtputs1.
                rewrite Houtputs1.
                apply projection_outputs_without_logs_preserves_finalized.
                exact Hin.
              }
              unfold coalesce_prefix_open_outputs.
              apply in_or_app.
              left.
              destruct (mcp_outputs_have_log outputs2).
              {
                apply projection_outputs_without_logs_preserves_finalized.
                exact Hin1.
              }
              {
                exact Hin1.
              }
            }
            {
              intros opened Hin.
              assert (Hin1 : In (MOutputOpened opened) outputs1).
              {
                apply projection_outputs_without_logs_opened_inv.
                unfold cadence_mcp_outputs_project in Houtputs1.
                rewrite Houtputs1.
                apply projection_outputs_without_logs_preserves_opened.
                exact Hin.
              }
              assert (Hopened : opened = watched_slot).
              {
                eapply cadence_open_chorus_slot_opened_output_eq;
                  try exact Hopen; try exact Hin1; eassumption.
              }
              subst opened.
              split.
              {
                reflexivity.
              }
              {
                unfold coalesce_prefix_open_outputs.
                apply in_or_app.
                left.
                destruct (mcp_outputs_have_log outputs2).
                {
                  apply projection_outputs_without_logs_preserves_opened.
                  exact Hin1.
                }
                {
                  exact Hin1.
                }
              }
            }
          }
        }
      }
      {
        assert (Hhead_within : slot_no <= prefix_limit) by lia.
        rewrite bool_decide_eq_true_2 in Hprefix by exact Hhead_within.
        destruct
          (run_open_chorus_slot me
             (acs_slot_at conductor_config slot_no) source)
          as [[[outputs1 source1] sent1] commands1] eqn:Hopen.
        destruct
          (run_open_scheduled_prefix
             me prefix_limit rest source1)
          as [[[outputs2 source2] sent2] commands2] eqn:Hrest.
        inversion Hprefix;
          subst source_outputs source' source_sent source_commands;
          clear Hprefix.
        assert
          (Hopened_number :
            slot_number (acs_slot_at conductor_config slot_no) = slot_no).
        {
          apply Hnumbers.
          left.
          reflexivity.
        }
        assert
          (Hlower :
            slot_number (acs_slot_at conductor_config slot_no) <
            slot_number watched_slot).
        {
          rewrite Hopened_number, Hwatched_number.
          exact Hhead_lower.
        }
        destruct
          (cadence_open_chorus_slot_lower_stutters
             me (acs_slot_at conductor_config slot_no)
             Hlower Hprojects Hopen)
          as [Hsent1 [Hcommands1 Hprojects1]].
        destruct
          (IH
             (fun scheduled_slot_no Hin =>
                Hnumbers scheduled_slot_no (or_intror Hin))
             source1 target outputs2 target_outputs source2 target'
             sent2 target_sent commands2 Hrest_reaches Hprojects1 Hrest
             Htarget)
          as [Hsent2
                [Hcommands2
                  [Hprojects2 [Houtputs2 Hopened_outputs2]]]].
        split.
        {
          rewrite mcp_sent_for_slot_app, Hsent1.
          simpl.
          exact Hsent2.
        }
        split.
        {
          rewrite List.filter_app, Hcommands1.
          simpl.
          exact Hcommands2.
        }
        {
          split.
          {
            exact Hprojects2.
          }
          {
            split.
            {
              intros pv Hin.
              unfold coalesce_prefix_open_outputs.
              apply in_or_app.
              right.
              apply Houtputs2.
              exact Hin.
            }
            {
              intros opened Hin.
              destruct (Hopened_outputs2 opened Hin)
                as [Hopened Hsource_opened].
              split.
              {
                exact Hopened.
              }
              {
                unfold coalesce_prefix_open_outputs.
                apply in_or_app.
                right.
                exact Hsource_opened.
              }
            }
          }
        }
      }
    }
  Qed.

  Lemma cadence_honest_chorus_state_projects_put
      (source target : McpLocalStateT) (slot_state : McpSlotStateT) :
    cadence_honest_chorus_state_projects watched_slot source target ->
    cadence_honest_chorus_state_projects watched_slot
      (put_slot_state watched_slot slot_state source)
      (put_slot_state watched_slot slot_state target).
  Proof.
    intros Hprojects.
    destruct Hprojects as
      [Hslot Hpending Hopened Hcompleted Hskipped
       Htarget_pending Hcertificate].
    constructor.
    - repeat rewrite projection_get_put_slot_state_eq.
      reflexivity.
    - exact Hpending.
    - exact Hopened.
    - exact Hcompleted.
    - exact Hskipped.
    - exact Htarget_pending.
    - exact Hcertificate.
  Qed.

  Lemma cadence_honest_chorus_state_projects_update
      (source target : McpLocalStateT) (f : McpSlotStateT -> McpSlotStateT) :
    cadence_honest_chorus_state_projects watched_slot source target ->
    cadence_honest_chorus_state_projects watched_slot
      (update_slot_state watched_slot f source)
      (update_slot_state watched_slot f target).
  Proof.
    intros Hprojects.
    unfold update_slot_state.
    rewrite (cadence_projected_slot_state Hprojects).
    apply cadence_honest_chorus_state_projects_put.
    exact Hprojects.
  Qed.

  Lemma cadence_honest_chorus_state_projects_put_other
      (other_slot : SlotT) (slot_state : McpSlotStateT)
      (source target : McpLocalStateT) :
    other_slot <> watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    cadence_honest_chorus_state_projects watched_slot
      (put_slot_state other_slot slot_state source) target.
  Proof.
    intros Hslot Hprojects.
    destruct Hprojects as
      [Hstate Hpending Hopened Hcompleted Hskipped Htarget_pending].
    constructor; simpl; try assumption.
    rewrite projection_get_put_slot_state_neq by congruence.
    exact Hstate.
  Qed.

  Lemma cadence_honest_chorus_state_projects_update_other
      (other_slot : SlotT) (f : McpSlotStateT -> McpSlotStateT)
      (source target : McpLocalStateT) :
    other_slot <> watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    cadence_honest_chorus_state_projects watched_slot
      (update_slot_state other_slot f source) target.
  Proof.
    intros Hslot Hprojects.
    unfold update_slot_state.
    apply cadence_honest_chorus_state_projects_put_other;
      assumption.
  Qed.

  Lemma cadence_honest_chorus_state_projects_buffer_message
      (should_buffer : bool) (src : Validator)
      (msg : @BufferedMcpMessage
               Validator Root Chunk MerkleProof Share Sig)
      (source target : McpLocalStateT) :
    cadence_honest_chorus_state_projects watched_slot source target ->
    cadence_honest_chorus_state_projects watched_slot
      (buffer_message_for_slot
         should_buffer watched_slot src msg source)
      (buffer_message_for_slot
         should_buffer watched_slot src msg target).
  Proof.
    intros Hprojects.
    unfold buffer_message_for_slot.
    rewrite (cadence_projected_slot_state Hprojects).
    apply cadence_honest_chorus_state_projects_put.
    exact Hprojects.
  Qed.

  Lemma cadence_honest_chorus_state_projects_buffer_message_other
      (should_buffer : bool) (other_slot : SlotT) (src : Validator)
      (msg : @BufferedMcpMessage
               Validator Root Chunk MerkleProof Share Sig)
      (source target : McpLocalStateT) :
    other_slot <> watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    cadence_honest_chorus_state_projects watched_slot
      (buffer_message_for_slot
         should_buffer other_slot src msg source)
      target.
  Proof.
    intros Hslot Hprojects.
    unfold buffer_message_for_slot.
    destruct Hprojects as
      [Hstate Hpending Hopened Hcompleted Hskipped
       Htarget_pending Hcertificate].
    constructor; simpl; try assumption.
    rewrite projection_get_put_slot_state_neq by congruence.
    exact Hstate.
  Qed.

  Lemma cadence_honest_chorus_state_projects_remember_finalization
      (source target : McpLocalStateT)
      (cert : @RetainedFinalizationCertificate
                Validator Root Share Sig FastCommitCert) :
    cadence_honest_chorus_state_projects watched_slot source target ->
    cadence_honest_chorus_state_projects watched_slot
      (remember_finalization_certificate cert source)
      (remember_finalization_certificate cert target).
  Proof.
    intros Hprojects.
    destruct Hprojects as
      [Hslot Hpending Hopened Hcompleted Hskipped
       Htarget_pending Hcertificate].
    constructor.
    - exact Hslot.
    - exact Hpending.
    - exact Hopened.
    - exact Hcompleted.
    - exact Hskipped.
    - exact Htarget_pending.
    - unfold watched_finalization_certificates in Hcertificate.
      cbn.
      destruct
        (bool_decide (retained_finalization_slot cert = watched_slot));
        rewrite Hcertificate; reflexivity.
  Qed.

  Lemma cadence_honest_chorus_state_projects_remember_other_finalization
      (source target : McpLocalStateT)
      (cert : @RetainedFinalizationCertificate
                Validator Root Share Sig FastCommitCert) :
    retained_finalization_slot cert <> watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    cadence_honest_chorus_state_projects watched_slot
      (remember_finalization_certificate cert source)
      target.
  Proof.
    intros Hother Hprojects.
    destruct Hprojects as
      [Hslot Hpending Hopened Hcompleted Hskipped
       Htarget_pending Hcertificate].
    constructor.
    - exact Hslot.
    - exact Hpending.
    - exact Hopened.
    - exact Hcompleted.
    - exact Hskipped.
    - exact Htarget_pending.
    - cbn.
      destruct
        (bool_decide (retained_finalization_slot cert = watched_slot))
        eqn:Hcert.
      + apply bool_decide_eq_true_1 in Hcert.
        contradiction.
      + exact Hcertificate.
  Qed.

  Lemma cadence_honest_chorus_state_projects_slot_phase
      (me : Validator) (now : LocalTime)
      (source target source' target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent :
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_slot_phase me now source =
      (source_outputs, source', source_sent) ->
    run_slot_phase me now target =
      (target_outputs, target', target_sent) ->
    source_outputs = target_outputs /\
    source_sent = target_sent /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Hprojects Hsource Htarget.
    unfold run_slot_phase, slot_phase_step in Hsource, Htarget.
    pose proof
      (cadence_honest_chorus_state_projects_active Hprojects)
      as Hactive.
    rewrite <- Hactive in Htarget.
    destruct (active_participating watched_slot source) eqn:Hparticipating.
    - rewrite <- (cadence_projected_slot_state Hprojects) in Htarget.
      destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry me now watched_slot
           (get_slot_state watched_slot source))
        as [slot_state1 sent_vote] eqn:Hvote.
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot
           me now watched_slot slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now watched_slot slot_state2)
        as [slot_state3 outputs_mvba] eqn:Hmvba.
      inversion Hsource; inversion Htarget; subst; clear Hsource Htarget.
      split; [reflexivity |].
      split; [reflexivity |].
      apply cadence_honest_chorus_state_projects_put.
      exact Hprojects.
    - inversion Hsource; inversion Htarget; subst; clear Hsource Htarget.
      split; [reflexivity |].
      split; [reflexivity | exact Hprojects].
  Qed.

  Lemma cadence_honest_chorus_state_projects_other_slot_phase
      (me : Validator) (now : LocalTime) (other_slot : SlotT)
      (source target source' : McpLocalStateT)
      source_outputs source_sent :
    watched_slot <> other_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    @slot_phase_step
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root sign_entry
      sign_fallback_entry sign_fallback_slot valid_fast_metablock
      valid_mvba_input try_fallback_metablock
      me now other_slot source =
      (source_outputs, source', source_sent) ->
    cadence_honest_chorus_state_projects watched_slot source' target.
  Proof.
    intros Hslot Hprojects Hsource.
    unfold slot_phase_step in Hsource.
    destruct (active_participating other_slot source).
    - destruct
        (slot_vote_phase_step validators decrypt_share sign_entry
           me now other_slot (get_slot_state other_slot source))
        as [slot_state1 sent_vote].
      destruct
        (slot_fallback_phase_step
           validators phase_gap fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot
           me now other_slot slot_state1)
        as [slot_state2 sent_fallback].
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now other_slot slot_state2)
        as [slot_state3 outputs_mvba].
      inversion Hsource; subst source_outputs source' source_sent;
        clear Hsource.
      destruct Hprojects as
        [Hstate Hpending Hopened Hcompleted Hskipped Htarget_pending].
      constructor; simpl; try assumption.
      rewrite projection_get_put_slot_state_neq by exact Hslot.
      exact Hstate.
    - inversion Hsource; subst source_outputs source' source_sent;
        clear Hsource.
      exact Hprojects.
  Qed.

  Lemma cadence_retry_retained_finalization_watched_projects
      (source target source' target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent :
    cadence_honest_chorus_state_projects watched_slot source target ->
    retry_retained_finalization
      (MvbaCert:=MvbaCert)
      validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      watched_slot source = (source_outputs, source', source_sent) ->
    retry_retained_finalization
      (MvbaCert:=MvbaCert)
      validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      watched_slot target = (target_outputs, target', target_sent) ->
    cadence_mcp_outputs_project source_outputs target_outputs /\
    source_sent = target_sent /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Hprojects Hsource Htarget.
    unfold retry_retained_finalization in Hsource, Htarget.
    rewrite <- (cadence_honest_chorus_state_projects_finalized Hprojects)
      in Htarget.
    destruct (slot_finalized watched_slot source) eqn:Hfinalized.
    {
      inversion Hsource; inversion Htarget; subst; clear Hsource Htarget.
      split; [reflexivity |].
      split; [reflexivity | exact Hprojects].
    }
    {
      rewrite <- (cadence_honest_chorus_state_projects_skipped Hprojects)
        in Htarget.
      destruct (slot_skipped watched_slot source) eqn:Hskipped.
      {
        inversion Hsource; inversion Htarget; subst; clear Hsource Htarget.
        split; [reflexivity |].
        split; [reflexivity | exact Hprojects].
      }
      {
        pose proof
          (ready_finalization_certificate_for_projects Hprojects)
          as Hcertificate.
        rewrite <- Hcertificate in Htarget.
        destruct
          (ready_finalization_certificate_for
             validators sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate
             watched_slot source (mls_finalization_certificates source))
          as [cert |] eqn:Hcert.
        {
          destruct
            (ready_finalization_certificate_for_spec
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate
               watched_slot source (mls_finalization_certificates source)
               Hcert)
            as [Hcert_slot Hready_source].
          assert
            (Hready_target :
              retained_finalization_recovery_ready
                validators sign_fallback_entry sign_commit_entries
                valid_commit_vote valid_fast_commit_certificate
                cert target = true).
          {
            rewrite <-
              (retained_finalization_recovery_ready_projects
                 cert source target Hcert_slot
                 (cadence_projected_slot_state Hprojects)).
            exact Hready_source.
          }
          rewrite Hready_source in Hsource.
          rewrite Hready_target in Htarget.
          destruct
            (finalize_retained_certificate
               (MvbaCert:=MvbaCert)
               validators recover_proposals fast_certificate_shares cert source)
            as [[source_final_outputs source_final] source_final_sent]
            eqn:Hfinal_source.
          destruct
            (finalize_retained_certificate
               (MvbaCert:=MvbaCert)
               validators recover_proposals fast_certificate_shares cert target)
            as [[target_final_outputs target_final] target_final_sent]
            eqn:Hfinal_target.
          pose proof
            (cadence_finalize_retained_certificate_watched_projects
               Hcert_slot Hprojects Hfinal_source Hfinal_target)
            as Hfinal_projects.
          inversion Hsource; inversion Htarget; subst; clear Hsource Htarget.
          exact Hfinal_projects.
        }
        {
          inversion Hsource; inversion Htarget; subst; clear Hsource Htarget.
          split; [reflexivity |].
          split; [reflexivity | exact Hprojects].
        }
      }
    }
  Qed.

  Lemma cadence_continue_after_chunk_progress_watched_projects
      (me : Validator)
      (source_prefix_outputs target_prefix_outputs : list McpOutputT)
      (source_prefix_sent target_prefix_sent :
        list (Validator * McpMessageT))
      (source target source' target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent :
    cadence_honest_chorus_state_projects watched_slot source target ->
    cadence_mcp_outputs_project
      source_prefix_outputs target_prefix_outputs ->
    source_prefix_sent = target_prefix_sent ->
    continue_after_chunk_progress
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      me watched_slot (source_prefix_outputs, source, source_prefix_sent) =
      (source_outputs, source', source_sent) ->
    continue_after_chunk_progress
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      me watched_slot (target_prefix_outputs, target, target_prefix_sent) =
      (target_outputs, target', target_sent) ->
    cadence_mcp_outputs_project source_outputs target_outputs /\
    source_sent = target_sent /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Hprojects Hprefix_outputs Hprefix_sent Hsource Htarget.
    unfold continue_after_chunk_progress in Hsource, Htarget.
    rewrite <- (cadence_projected_slot_state Hprojects) in Htarget.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me watched_slot (get_slot_state watched_slot source))
      as [slot_state fallback_sent] eqn:Hfallback.
    pose proof
      (cadence_honest_chorus_state_projects_put slot_state Hprojects)
      as Hput_projects.
    destruct
      (retry_retained_finalization
         (MvbaCert:=MvbaCert)
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate
         watched_slot (put_slot_state watched_slot slot_state source))
      as [[source_recovery_outputs source_recovery] source_recovery_sent]
      eqn:Hretry_source.
    destruct
      (retry_retained_finalization
         (MvbaCert:=MvbaCert)
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate
         watched_slot (put_slot_state watched_slot slot_state target))
      as [[target_recovery_outputs target_recovery] target_recovery_sent]
      eqn:Hretry_target.
    inversion Hsource; inversion Htarget; subst; clear Hsource Htarget.
    destruct
      (cadence_retry_retained_finalization_watched_projects
         Hput_projects Hretry_source Hretry_target)
      as [Houtputs [Hsent Hstate]].
    split.
    {
      apply cadence_mcp_outputs_project_app; assumption.
    }
    split.
    {
      rewrite Hsent.
      reflexivity.
    }
    {
      exact Hstate.
    }
  Qed.

  Lemma cadence_slot_phase_then_continue_watched_projects
      (me : Validator) (now : LocalTime)
      (source target source' target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent :
    cadence_honest_chorus_state_projects watched_slot source target ->
    continue_after_chunk_progress
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      me watched_slot (run_slot_phase me now source) =
      (source_outputs, source', source_sent) ->
    continue_after_chunk_progress
      validators decrypt_share recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      me watched_slot (run_slot_phase me now target) =
      (target_outputs, target', target_sent) ->
    cadence_mcp_outputs_project source_outputs target_outputs /\
    source_sent = target_sent /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Hprojects Hsource Htarget.
    destruct (run_slot_phase me now source)
      as [[source_phase_outputs source_phase] source_phase_sent]
      eqn:Hphase_source.
    destruct (run_slot_phase me now target)
      as [[target_phase_outputs target_phase] target_phase_sent]
      eqn:Hphase_target.
    destruct
      (cadence_honest_chorus_state_projects_slot_phase
         me now Hprojects Hphase_source Hphase_target)
      as [Hphase_outputs [Hphase_sent Hphase_projects]].
    eapply
      (cadence_continue_after_chunk_progress_watched_projects
         me
         (source_prefix_outputs:=source_phase_outputs)
         (target_prefix_outputs:=target_phase_outputs)
         (source_prefix_sent:=source_phase_sent)
         (target_prefix_sent:=target_phase_sent)
         (source:=source_phase) (target:=target_phase)).
    {
      exact Hphase_projects.
    }
    {
      unfold cadence_mcp_outputs_project.
      rewrite Hphase_outputs.
      reflexivity.
    }
    {
      exact Hphase_sent.
    }
    {
      exact Hsource.
    }
    {
      exact Htarget.
    }
  Qed.

  Lemma cadence_honest_net_chunk_projects
      (now : LocalTime) (me src : Validator) (chunk : ChunkMessageT)
      (source target source' target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent :
    chunk_header_slot (chunk_message_header chunk) = watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_net now me src (MMsgChunk chunk) source =
      (source_outputs, source', source_sent) ->
    run_honest_net now me src (MMsgChunk chunk) target =
      (target_outputs, target', target_sent) ->
    cadence_mcp_outputs_project source_outputs target_outputs /\
    source_sent = target_sent /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Hslot Hprojects Hsource Htarget.
    unfold run_honest_net in Hsource, Htarget.
    unfold honest_net_handler in Hsource, Htarget.
    cbn [effective_received_message erm_src erm_message] in Hsource, Htarget.
    unfold honest_protocol_message_handler in Hsource, Htarget.
    destruct (valid_chunk_message chunk) eqn:Hvalid.
    - rewrite Hslot in Hsource, Htarget.
      rewrite <- (cadence_projected_slot_state Hprojects) in Htarget.
      destruct
        (bool_decide
           (chunk_seen chunk
              (mss_chunks (get_slot_state watched_slot source)) = false))
        eqn:Hseen.
      + rewrite <- (cadence_honest_chorus_state_projects_active Hprojects)
          in Htarget.
        destruct (active_participating watched_slot source) eqn:Hactive.
        {
          eapply
            (cadence_continue_after_chunk_progress_watched_projects
               me
               (source_prefix_outputs:=[])
               (target_prefix_outputs:=[])
               (source_prefix_sent:=[])
               (target_prefix_sent:=[])
               (source:=
                  put_slot_state watched_slot
                    (record_chunk
                       (bool_decide (now <= slot_deadline watched_slot))
                       chunk (get_slot_state watched_slot source))
                    source)
               (target:=
                  put_slot_state watched_slot
                    (record_chunk
                       (bool_decide (now <= slot_deadline watched_slot))
                       chunk (get_slot_state watched_slot source))
                    target)).
          {
            apply cadence_honest_chorus_state_projects_put.
            exact Hprojects.
          }
          {
            unfold cadence_mcp_outputs_project.
            reflexivity.
          }
          {
            reflexivity.
          }
          {
            exact Hsource.
          }
          {
            exact Htarget.
          }
        }
        {
          inversion Hsource; inversion Htarget;
            subst source_outputs source' source_sent
              target_outputs target' target_sent;
            clear Hsource Htarget.
          split; [reflexivity |].
          split; [reflexivity |].
          apply cadence_honest_chorus_state_projects_put.
          exact Hprojects.
        }
      + rewrite <- (cadence_honest_chorus_state_projects_active Hprojects)
          in Htarget.
        destruct (active_participating watched_slot source) eqn:Hactive.
        {
          eapply
            (cadence_continue_after_chunk_progress_watched_projects
               me
               (source_prefix_outputs:=[])
               (target_prefix_outputs:=[])
               (source_prefix_sent:=[])
               (target_prefix_sent:=[])
               (source:=source) (target:=target)).
          {
            exact Hprojects.
          }
          {
            unfold cadence_mcp_outputs_project.
            reflexivity.
          }
          {
            reflexivity.
          }
          {
            exact Hsource.
          }
          {
            exact Htarget.
          }
        }
        {
          inversion Hsource; inversion Htarget;
            subst source_outputs source' source_sent
              target_outputs target' target_sent;
            clear Hsource Htarget.
          split; [reflexivity |].
          split; [reflexivity | exact Hprojects].
        }
    - inversion Hsource; inversion Htarget;
        subst source_outputs source' source_sent
          target_outputs target' target_sent;
        clear Hsource Htarget.
      split; [reflexivity |].
      split; [reflexivity | exact Hprojects].
  Qed.

  Lemma cadence_honest_net_vote_projects
      (now : LocalTime) (me src : Validator) (vote : VoteMessageT)
      (source target source' target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent :
    vote_message_slot vote = watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_net now me src (MMsgVote vote) source =
      (source_outputs, source', source_sent) ->
    run_honest_net now me src (MMsgVote vote) target =
      (target_outputs, target', target_sent) ->
    cadence_mcp_outputs_project source_outputs target_outputs /\
    source_sent = target_sent /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Hslot Hprojects Hsource Htarget.
    unfold run_honest_net in Hsource, Htarget.
    unfold honest_net_handler in Hsource, Htarget.
    cbn [effective_received_message erm_src erm_message] in Hsource, Htarget.
    unfold honest_protocol_message_handler in Hsource, Htarget.
    rewrite Hslot in Hsource, Htarget.
    rewrite <- (cadence_projected_slot_state Hprojects) in Htarget.
    rewrite <- (cadence_honest_chorus_state_projects_active Hprojects)
      in Htarget.
    destruct
      (bool_decide
         (validator_member validators (vote_message_voter vote) = true /\
          valid_vote_message (vote_message_voter vote) vote = true /\
          active_participating watched_slot source = true))
      eqn:Hvalid.
    - destruct
        (vote_seen vote
           (mss_votes (get_slot_state watched_slot source)))
        eqn:Hseen.
      {
        set (slot_state :=
          record_valid_vote_chunks valid_chunk_message
            (bool_decide (now <= slot_deadline watched_slot))
            (vote_message_chunks vote) (get_slot_state watched_slot source)).
        fold slot_state in Hsource, Htarget.
        destruct
          (try_fast_metablock watched_slot (mss_votes slot_state))
          as [mb |] eqn:Hfast.
        {
          destruct
            (bool_decide
               (metablock_for_slot watched_slot mb = true /\
                valid_fast_metablock mb = true))
            eqn:Hfast_valid.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
                 validators phase_gap decrypt_share recover_proposals
                 sign_commit_entries valid_fast_metablock valid_commit_vote
                 valid_mvba_input
                 try_fallback_metablock
                 me now watched_slot mb slot_state)
              as [[slot_state' outputs] sent] eqn:Hprocess.
            eapply
              (cadence_continue_after_chunk_progress_watched_projects
                 me
                 (source_prefix_outputs:=outputs)
                 (target_prefix_outputs:=outputs)
                 (source_prefix_sent:=sent)
                 (target_prefix_sent:=sent)
                 (source:=put_slot_state watched_slot slot_state' source)
                 (target:=put_slot_state watched_slot slot_state' target)).
            {
              apply cadence_honest_chorus_state_projects_put.
              exact Hprojects.
            }
            {
              unfold cadence_mcp_outputs_project.
              reflexivity.
            }
            {
              reflexivity.
            }
            {
              exact Hsource.
            }
            {
              exact Htarget.
            }
          }
          {
            eapply
              (cadence_slot_phase_then_continue_watched_projects
                 me now
                 (source:=put_slot_state watched_slot slot_state source)
                 (target:=put_slot_state watched_slot slot_state target)).
            {
              apply cadence_honest_chorus_state_projects_put.
              exact Hprojects.
            }
            {
              exact Hsource.
            }
            {
              exact Htarget.
            }
          }
        }
        {
          eapply
            (cadence_slot_phase_then_continue_watched_projects
               me now
               (source:=put_slot_state watched_slot slot_state source)
               (target:=put_slot_state watched_slot slot_state target)).
          {
            apply cadence_honest_chorus_state_projects_put.
            exact Hprojects.
          }
          {
            exact Hsource.
          }
          {
            exact Htarget.
          }
        }
      }
      {
        set
          (slot_state :=
             record_vote vote
               (record_valid_vote_chunks
                  valid_chunk_message
                  (bool_decide (now <= slot_deadline watched_slot))
                  (vote_message_chunks vote)
                  (get_slot_state watched_slot source))).
        fold slot_state in Hsource, Htarget.
        destruct
          (try_fast_metablock watched_slot (mss_votes slot_state))
          as [mb |] eqn:Hfast.
        {
          destruct
            (bool_decide
               (metablock_for_slot watched_slot mb = true /\
                valid_fast_metablock mb = true))
            eqn:Hfast_valid.
          {
            destruct
              (process_fast_metablock_and_due_mvba
                 (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
                 validators phase_gap decrypt_share recover_proposals
                 sign_commit_entries valid_fast_metablock valid_commit_vote
                 valid_mvba_input
                 try_fallback_metablock
                 me now watched_slot mb slot_state)
              as [[slot_state' outputs] sent] eqn:Hprocess.
            eapply
              (cadence_continue_after_chunk_progress_watched_projects
                 me
                 (source_prefix_outputs:=outputs)
                 (target_prefix_outputs:=outputs)
                 (source_prefix_sent:=sent)
                 (target_prefix_sent:=sent)
                 (source:=put_slot_state watched_slot slot_state' source)
                 (target:=put_slot_state watched_slot slot_state' target)).
            {
              apply cadence_honest_chorus_state_projects_put.
              exact Hprojects.
            }
            {
              unfold cadence_mcp_outputs_project.
              reflexivity.
            }
            {
              reflexivity.
            }
            {
              exact Hsource.
            }
            {
              exact Htarget.
            }
          }
          {
            eapply
              (cadence_slot_phase_then_continue_watched_projects
                 me now
                 (source:=put_slot_state watched_slot slot_state source)
                 (target:=put_slot_state watched_slot slot_state target)).
            {
              apply cadence_honest_chorus_state_projects_put.
              exact Hprojects.
            }
            {
              exact Hsource.
            }
            {
              exact Htarget.
            }
          }
        }
        {
          eapply
            (cadence_slot_phase_then_continue_watched_projects
               me now
               (source:=put_slot_state watched_slot slot_state source)
               (target:=put_slot_state watched_slot slot_state target)).
          {
            apply cadence_honest_chorus_state_projects_put.
            exact Hprojects.
          }
          {
            exact Hsource.
          }
          {
            exact Htarget.
          }
        }
      }
    - inversion Hsource; inversion Htarget;
        subst source_outputs source' source_sent
          target_outputs target' target_sent;
        clear Hsource Htarget.
      split; [reflexivity |].
      split; [reflexivity |].
      apply cadence_honest_chorus_state_projects_buffer_message.
      exact Hprojects.
  Qed.



  Lemma cadence_honest_net_fast_block_projects
      (now : LocalTime) (me src : Validator) (mb : MetaBlockT)
      (source target source' target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent :
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_net now me src (MMsgFastBlock watched_slot mb) source =
      (source_outputs, source', source_sent) ->
    run_honest_net now me src (MMsgFastBlock watched_slot mb) target =
      (target_outputs, target', target_sent) ->
    cadence_mcp_outputs_project source_outputs target_outputs /\
    source_sent = target_sent /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Hprojects Hsource Htarget.
    unfold run_honest_net in Hsource, Htarget.
    unfold honest_net_handler in Hsource, Htarget.
    cbn [effective_received_message erm_src erm_message] in Hsource, Htarget.
    unfold honest_protocol_message_handler in Hsource, Htarget.
    rewrite <- (cadence_projected_slot_state Hprojects) in Htarget.
    rewrite <- (cadence_honest_chorus_state_projects_active Hprojects)
      in Htarget.
    destruct
      (bool_decide
         (valid_fast_metablock mb = true /\
          metablock_slot mb = watched_slot /\
          active_participating watched_slot source = true)).
    - set (slot_state := get_slot_state watched_slot source).
      fold slot_state in Hsource, Htarget.
      destruct
        (process_fast_metablock_and_due_mvba
           (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
           validators phase_gap decrypt_share recover_proposals
           sign_commit_entries valid_fast_metablock valid_commit_vote
           valid_mvba_input try_fallback_metablock
           me now watched_slot mb slot_state)
        as [[slot_state' outputs] sent].
      inversion Hsource; inversion Htarget;
        subst source_outputs source' source_sent
          target_outputs target' target_sent;
        clear Hsource Htarget.
      split; [reflexivity |].
      split; [reflexivity |].
      apply cadence_honest_chorus_state_projects_put.
      exact Hprojects.
    - inversion Hsource; inversion Htarget;
        subst source_outputs source' source_sent
          target_outputs target' target_sent;
        clear Hsource Htarget.
      split; [reflexivity |].
      split; [reflexivity |].
      apply cadence_honest_chorus_state_projects_buffer_message.
      exact Hprojects.
  Qed.

  Lemma cadence_honest_net_commit_vote_projects
      (now : LocalTime) (me src : Validator) (vote : CommitVoteRecordT)
      (source target source' target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent :
    commit_vote_slot vote = watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_net now me src (MMsgCommitVote vote) source =
      (source_outputs, source', source_sent) ->
    run_honest_net now me src (MMsgCommitVote vote) target =
      (target_outputs, target', target_sent) ->
    cadence_mcp_outputs_project source_outputs target_outputs /\
    source_sent = target_sent /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Hslot Hprojects Hsource Htarget.
    unfold run_honest_net in Hsource, Htarget.
    unfold honest_net_handler in Hsource, Htarget.
    cbn [effective_received_message erm_src erm_message] in Hsource, Htarget.
    unfold honest_protocol_message_handler in Hsource, Htarget.
    rewrite Hslot in Hsource, Htarget.
    rewrite <- (cadence_projected_slot_state Hprojects) in Htarget.
    rewrite <- (cadence_honest_chorus_state_projects_active Hprojects)
      in Htarget.
    destruct
      (bool_decide
         (validator_member validators (commit_vote_voter vote) = true /\
          valid_commit_vote (commit_vote_voter vote) vote = true /\
          active_participating watched_slot source = true /\
          commit_vote_seen vote
            (mss_commit_votes (get_slot_state watched_slot source)) = false)).
    - set
        (slot_state :=
           record_commit_vote vote (get_slot_state watched_slot source)).
      fold slot_state in Hsource, Htarget.
      destruct
        (try_fast_commit_certificate watched_slot (commit_vote_entries vote)
           (mss_commit_votes slot_state)) as [cert |].
      + destruct
          (bool_decide
             (valid_fast_commit_certificate
                watched_slot (commit_vote_entries vote) cert = true)).
        * set
            (retained :=
               (RetainedFastCommitCertificate
                  watched_slot (commit_vote_entries vote) cert :
                @RetainedFinalizationCertificate
                  Validator Root Share Sig FastCommitCert)).
          set
            (source_before :=
               remember_finalization_certificate retained
                 (put_slot_state watched_slot slot_state source)).
          set
            (target_before :=
               remember_finalization_certificate retained
                 (put_slot_state watched_slot slot_state target)).
          fold retained source_before in Hsource.
          fold retained target_before in Htarget.
          destruct
            (process_retained_finalization_certificate
               (MvbaCert:=MvbaCert)
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained source_before)
            as [[source_processed_outputs source_processed]
                source_processed_sent]
            eqn:Hprocess_source.
          destruct
            (process_retained_finalization_certificate
               (MvbaCert:=MvbaCert)
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate retained target_before)
            as [[target_processed_outputs target_processed]
                target_processed_sent]
            eqn:Hprocess_target.
          assert
            (Hbefore_projects :
              cadence_honest_chorus_state_projects
                watched_slot source_before target_before).
          {
            unfold source_before, target_before.
            apply cadence_honest_chorus_state_projects_remember_finalization.
            apply cadence_honest_chorus_state_projects_put.
            exact Hprojects.
          }
          assert
            (Hretained_slot : retained_finalization_slot retained = watched_slot).
          {
            unfold retained.
            reflexivity.
          }
          destruct
            (cadence_process_retained_finalization_certificate_watched_projects
               retained Hretained_slot Hbefore_projects
               Hprocess_source Hprocess_target)
            as [Houtputs [Hsent Hstate]].
          inversion Hsource; inversion Htarget;
            subst source_outputs source' source_sent
              target_outputs target' target_sent;
            clear Hsource Htarget.
          split.
          {
            apply cadence_mcp_outputs_project_same_prefix.
            exact Houtputs.
          }
          split; assumption.
        * inversion Hsource; inversion Htarget;
            subst source_outputs source' source_sent
              target_outputs target' target_sent;
            clear Hsource Htarget.
          split; [reflexivity |].
          split; [reflexivity |].
          apply cadence_honest_chorus_state_projects_put.
          exact Hprojects.
      + inversion Hsource; inversion Htarget;
          subst source_outputs source' source_sent
            target_outputs target' target_sent;
          clear Hsource Htarget.
        split; [reflexivity |].
        split; [reflexivity |].
        apply cadence_honest_chorus_state_projects_put.
        exact Hprojects.
    - inversion Hsource; inversion Htarget;
        subst source_outputs source' source_sent
          target_outputs target' target_sent;
        clear Hsource Htarget.
      split; [reflexivity |].
      split; [reflexivity |].
      apply cadence_honest_chorus_state_projects_buffer_message.
      exact Hprojects.
  Qed.

  Lemma cadence_honest_net_fast_commit_qc_projects
      (now : LocalTime) (me src : Validator)
      (entries : list EntryT) (cert : FastCommitCert)
      (source target source' target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent :
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_net now me src
      (MMsgFastCommitQC watched_slot entries cert) source =
      (source_outputs, source', source_sent) ->
    run_honest_net now me src
      (MMsgFastCommitQC watched_slot entries cert) target =
      (target_outputs, target', target_sent) ->
    cadence_mcp_outputs_project source_outputs target_outputs /\
    source_sent = target_sent /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Hprojects Hsource Htarget.
    unfold run_honest_net in Hsource, Htarget.
    unfold honest_net_handler in Hsource, Htarget.
    cbn [effective_received_message erm_src erm_message] in Hsource, Htarget.
    unfold honest_protocol_message_handler in Hsource, Htarget.
    rewrite <- (cadence_honest_chorus_state_projects_finalized Hprojects)
      in Htarget.
    rewrite <- (cadence_honest_chorus_state_projects_skipped Hprojects)
      in Htarget.
    rewrite <- (cadence_honest_chorus_state_projects_active Hprojects)
      in Htarget.
    destruct
      (bool_decide
         (valid_fast_commit_certificate watched_slot entries cert = true /\
          slot_finalized watched_slot source = false /\
          slot_skipped watched_slot source = false)).
    {
      destruct (active_participating watched_slot source) eqn:Hactive.
      {
        set
          (retained :=
             (RetainedFastCommitCertificate watched_slot entries cert :
              @RetainedFinalizationCertificate
                Validator Root Share Sig FastCommitCert)).
        set
          (source_before :=
             remember_finalization_certificate retained source).
        set
          (target_before :=
             remember_finalization_certificate retained target).
        fold retained source_before in Hsource.
        fold retained target_before in Htarget.
        eapply
          (cadence_process_retained_finalization_certificate_watched_projects
             retained).
        {
          reflexivity.
        }
        {
          unfold source_before, target_before.
          apply cadence_honest_chorus_state_projects_remember_finalization.
          exact Hprojects.
        }
        {
          exact Hsource.
        }
        {
          exact Htarget.
        }
      }
      {
        inversion Hsource; inversion Htarget;
          subst source_outputs source' source_sent
            target_outputs target' target_sent;
          clear Hsource Htarget.
        split; [reflexivity |].
        split; [reflexivity |].
        apply cadence_honest_chorus_state_projects_remember_finalization.
        exact Hprojects.
      }
    }
    {
      inversion Hsource; inversion Htarget;
        subst source_outputs source' source_sent
          target_outputs target' target_sent;
        clear Hsource Htarget.
      split; [reflexivity |].
      split; [reflexivity | exact Hprojects].
    }
  Qed.

  Lemma cadence_honest_net_fallback_vote_projects
      (now : LocalTime) (me src : Validator) (vote : FallbackVoteMessageT)
      (source target source' target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent :
    fallback_vote_slot vote = watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_net now me src (MMsgFallbackVote vote) source =
      (source_outputs, source', source_sent) ->
    run_honest_net now me src (MMsgFallbackVote vote) target =
      (target_outputs, target', target_sent) ->
    cadence_mcp_outputs_project source_outputs target_outputs /\
    source_sent = target_sent /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Hslot Hprojects Hsource Htarget.
    unfold run_honest_net in Hsource, Htarget.
    unfold honest_net_handler in Hsource, Htarget.
    cbn [effective_received_message erm_src erm_message] in Hsource, Htarget.
    unfold honest_protocol_message_handler in Hsource, Htarget.
    rewrite Hslot in Hsource, Htarget.
    rewrite <- (cadence_projected_slot_state Hprojects) in Htarget.
    rewrite <- (cadence_honest_chorus_state_projects_active Hprojects)
      in Htarget.
    destruct
      (bool_decide
         (validator_member validators (fallback_vote_voter vote) = true /\
          valid_fallback_vote (fallback_vote_voter vote) vote = true /\
          active_participating watched_slot source = true)).
    - set
        (slot_state :=
           record_fallback_vote vote
             (get_slot_state watched_slot source)).
      fold slot_state in Hsource, Htarget.
      destruct
        (cadence_honest_chorus_state_projects_slot_phase
           me now
           (cadence_honest_chorus_state_projects_put slot_state Hprojects)
           Hsource Htarget) as [Houtputs [Hsent Hstate]].
      split.
      + unfold cadence_mcp_outputs_project.
        rewrite Houtputs.
        reflexivity.
      + split; assumption.
    - inversion Hsource; inversion Htarget;
        subst source_outputs source' source_sent
          target_outputs target' target_sent;
        clear Hsource Htarget.
      split; [reflexivity |].
      split; [reflexivity |].
      apply cadence_honest_chorus_state_projects_buffer_message.
      exact Hprojects.
  Qed.

  Lemma cadence_honest_net_fallback_commit_vote_projects
      (now : LocalTime) (me src : Validator)
      (vote : FallbackCommitVoteRecordT)
      (source target source' target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent :
    fallback_commit_vote_slot vote = watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_net now me src (MMsgFallbackCommitVote vote) source =
      (source_outputs, source', source_sent) ->
    run_honest_net now me src (MMsgFallbackCommitVote vote) target =
      (target_outputs, target', target_sent) ->
    cadence_mcp_outputs_project source_outputs target_outputs /\
    source_sent = target_sent /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Hslot Hprojects Hsource Htarget.
    unfold run_honest_net in Hsource, Htarget.
    unfold honest_net_handler in Hsource, Htarget.
    cbn [effective_received_message erm_src erm_message] in Hsource, Htarget.
    unfold honest_protocol_message_handler in Hsource, Htarget.
    rewrite Hslot in Hsource, Htarget.
    rewrite <- (cadence_projected_slot_state Hprojects) in Htarget.
    rewrite <- (cadence_honest_chorus_state_projects_active Hprojects)
      in Htarget.
    destruct
      (bool_decide
         (validator_member validators
              (fallback_commit_vote_voter vote) = true /\
          valid_fallback_commit_vote sign_fallback_entry sign_commit_entries valid_commit_vote
            (fallback_commit_vote_voter vote) vote = true /\
          active_participating watched_slot source = true)).
    - set
        (slot_state :=
           record_fallback_commit_vote vote
             (get_slot_state watched_slot source)).
      fold slot_state in Hsource, Htarget.
      destruct
        (try_fallback_commit_certificate validators sign_fallback_entry
           sign_commit_entries valid_commit_vote watched_slot
           (fallback_commit_vote_entries vote)
           (mss_fallback_commit_votes slot_state)) as [cert |].
      + destruct
        (fallback_commit_certificate_valid validators sign_fallback_entry
             sign_commit_entries valid_commit_vote watched_slot
             (fallback_commit_vote_entries vote) cert).
        * set
            (retained :=
               (RetainedFallbackCommitCertificate
                  watched_slot (fallback_commit_vote_entries vote) cert :
                @RetainedFinalizationCertificate
                  Validator Root Share Sig FastCommitCert)).
          set
            (source_before :=
               remember_finalization_certificate retained
                 (put_slot_state watched_slot slot_state source)).
          set
            (target_before :=
               remember_finalization_certificate retained
                 (put_slot_state watched_slot slot_state target)).
          fold retained source_before in Hsource.
          fold retained target_before in Htarget.
          eapply
            (cadence_process_retained_finalization_certificate_watched_projects
               retained).
          {
            reflexivity.
          }
          {
            unfold source_before, target_before.
            apply cadence_honest_chorus_state_projects_remember_finalization.
            apply cadence_honest_chorus_state_projects_put.
            exact Hprojects.
          }
          {
            exact Hsource.
          }
          {
            exact Htarget.
          }
        * inversion Hsource; inversion Htarget;
            subst source_outputs source' source_sent
              target_outputs target' target_sent;
            clear Hsource Htarget.
          split; [reflexivity |].
          split; [reflexivity |].
          apply cadence_honest_chorus_state_projects_put.
          exact Hprojects.
      + inversion Hsource; inversion Htarget;
          subst source_outputs source' source_sent
            target_outputs target' target_sent;
          clear Hsource Htarget.
        split; [reflexivity |].
        split; [reflexivity |].
        apply cadence_honest_chorus_state_projects_put.
        exact Hprojects.
    - inversion Hsource; inversion Htarget;
        subst source_outputs source' source_sent
          target_outputs target' target_sent;
        clear Hsource Htarget.
      split; [reflexivity |].
      split; [reflexivity |].
      apply cadence_honest_chorus_state_projects_buffer_message.
      exact Hprojects.
  Qed.

  Lemma cadence_honest_net_fallback_commit_qc_projects
      (now : LocalTime) (me src : Validator)
      (entries : list EntryT) (cert : list FallbackCommitVoteRecordT)
      (source target source' target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent :
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_net now me src
      (MMsgFallbackCommitQC watched_slot entries cert) source =
      (source_outputs, source', source_sent) ->
    run_honest_net now me src
      (MMsgFallbackCommitQC watched_slot entries cert) target =
      (target_outputs, target', target_sent) ->
    cadence_mcp_outputs_project source_outputs target_outputs /\
    source_sent = target_sent /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Hprojects Hsource Htarget.
    unfold run_honest_net in Hsource, Htarget.
    unfold honest_net_handler in Hsource, Htarget.
    cbn [effective_received_message erm_src erm_message] in Hsource, Htarget.
    unfold honest_protocol_message_handler in Hsource, Htarget.
    rewrite <- (cadence_honest_chorus_state_projects_finalized Hprojects)
      in Htarget.
    rewrite <- (cadence_honest_chorus_state_projects_skipped Hprojects)
      in Htarget.
    rewrite <- (cadence_honest_chorus_state_projects_active Hprojects)
      in Htarget.
    destruct
      (bool_decide
         (fallback_commit_certificate_valid validators sign_fallback_entry
              sign_commit_entries valid_commit_vote watched_slot entries cert = true /\
          slot_finalized watched_slot source = false /\
          slot_skipped watched_slot source = false)).
    {
      destruct (active_participating watched_slot source) eqn:Hactive.
      {
        set
          (retained :=
             (RetainedFallbackCommitCertificate watched_slot entries cert :
              @RetainedFinalizationCertificate
                Validator Root Share Sig FastCommitCert)).
        set
          (source_before :=
             remember_finalization_certificate retained source).
        set
          (target_before :=
             remember_finalization_certificate retained target).
        fold retained source_before in Hsource.
        fold retained target_before in Htarget.
        eapply
          (cadence_process_retained_finalization_certificate_watched_projects
             retained).
        {
          reflexivity.
        }
        {
          unfold source_before, target_before.
          apply cadence_honest_chorus_state_projects_remember_finalization.
          exact Hprojects.
        }
        {
          exact Hsource.
        }
        {
          exact Htarget.
        }
      }
      {
        inversion Hsource; inversion Htarget;
          subst source_outputs source' source_sent
            target_outputs target' target_sent;
          clear Hsource Htarget.
        split; [reflexivity |].
        split; [reflexivity |].
        apply cadence_honest_chorus_state_projects_remember_finalization.
        exact Hprojects.
      }
    }
    {
      inversion Hsource; inversion Htarget;
        subst source_outputs source' source_sent
          target_outputs target' target_sent;
        clear Hsource Htarget.
      split; [reflexivity |].
      split; [reflexivity | exact Hprojects].
    }
  Qed.

  Lemma cadence_honest_net_recovery_bundle_projects
      (now : LocalTime) (me src : Validator)
      (cert : @RetainedFinalizationCertificate
                Validator Root Share Sig FastCommitCert)
      (chunks : list ChunkMessageT)
      (source target source' target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent :
    retained_finalization_slot cert = watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_net now me src (MMsgRecoveryBundle cert chunks) source =
      (source_outputs, source', source_sent) ->
    run_honest_net now me src (MMsgRecoveryBundle cert chunks) target =
      (target_outputs, target', target_sent) ->
    cadence_mcp_outputs_project source_outputs target_outputs /\
    source_sent = target_sent /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Hslot Hprojects Hsource Htarget.
    unfold run_honest_net in Hsource, Htarget.
    unfold honest_net_handler in Hsource, Htarget.
    cbn [effective_received_message erm_src erm_message] in Hsource, Htarget.
    unfold honest_protocol_message_handler in Hsource, Htarget.
    rewrite Hslot in Hsource, Htarget.
    rewrite <- (cadence_projected_slot_state Hprojects) in Htarget.
    rewrite <- (cadence_honest_chorus_state_projects_finalized Hprojects)
      in Htarget.
    rewrite <- (cadence_honest_chorus_state_projects_skipped Hprojects)
      in Htarget.
    rewrite <- (cadence_honest_chorus_state_projects_active Hprojects)
      in Htarget.
    destruct
      (bool_decide
         (recovery_bundle_valid
            validators sign_fallback_entry sign_commit_entries
            valid_chunk_message valid_commit_vote
            valid_fast_commit_certificate cert chunks = true /\
          slot_finalized watched_slot source = false /\
          slot_skipped watched_slot source = false)).
    {
      set
        (slot_state :=
           record_valid_vote_chunks
             valid_chunk_message false chunks
             (get_slot_state watched_slot source)).
      set
        (source_before :=
           remember_finalization_certificate cert
             (put_slot_state watched_slot slot_state source)).
      set
        (target_before :=
           remember_finalization_certificate cert
             (put_slot_state watched_slot slot_state target)).
      fold slot_state source_before in Hsource.
      fold slot_state target_before in Htarget.
      assert
        (Hbefore_projects :
          cadence_honest_chorus_state_projects
            watched_slot source_before target_before).
      {
        unfold source_before, target_before.
        apply cadence_honest_chorus_state_projects_remember_finalization.
        apply cadence_honest_chorus_state_projects_put.
        exact Hprojects.
      }
      destruct (active_participating watched_slot source).
      {
        eapply
          (cadence_process_retained_finalization_certificate_watched_projects
             cert); eassumption.
      }
      {
        inversion Hsource; inversion Htarget;
          subst source_outputs source' source_sent
            target_outputs target' target_sent;
          clear Hsource Htarget.
        split.
        {
          unfold cadence_mcp_outputs_project.
          reflexivity.
        }
        split; [reflexivity | exact Hbefore_projects].
      }
    }
    {
      inversion Hsource; inversion Htarget;
        subst source_outputs source' source_sent
          target_outputs target' target_sent;
        clear Hsource Htarget.
      split.
      {
        unfold cadence_mcp_outputs_project.
        reflexivity.
      }
      split; [reflexivity | exact Hprojects].
    }
  Qed.

  Lemma cadence_honest_net_message_projects
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (source target source' target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent :
    mcp_message_slot msg = watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_net now me src msg source =
      (source_outputs, source', source_sent) ->
    run_honest_net now me src msg target =
      (target_outputs, target', target_sent) ->
    cadence_mcp_outputs_project source_outputs target_outputs /\
    source_sent = target_sent /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof using Type SourceTimedParams source_trace.
    destruct msg as
      [chunk | vote | s mb | vote | s entries cert | vote | vote
      | s entries cert | cert chunks | s entries cert
      | original_src buffered];
      simpl; intros Hslot Hprojects Hsource Htarget.
    - exact
        (cadence_honest_net_chunk_projects
           now me src chunk
           (source:=source) (target:=target)
           Hslot Hprojects Hsource Htarget).
    - exact
        (cadence_honest_net_vote_projects
           now me src vote
           (source:=source) (target:=target)
           Hslot Hprojects Hsource Htarget).
    - subst s.
      exact
        (cadence_honest_net_fast_block_projects
           now me src mb
           (source:=source) (target:=target)
           Hprojects Hsource Htarget).
    - exact
        (cadence_honest_net_commit_vote_projects
           now me src vote
           (source:=source) (target:=target)
           Hslot Hprojects Hsource Htarget).
    - subst s.
      exact
        (cadence_honest_net_fast_commit_qc_projects
           now me src entries cert
           (source:=source) (target:=target)
           Hprojects Hsource Htarget).
    - exact
        (cadence_honest_net_fallback_vote_projects
           now me src vote
           (source:=source) (target:=target)
           Hslot Hprojects Hsource Htarget).
    - exact
        (cadence_honest_net_fallback_commit_vote_projects
           now me src vote
           (source:=source) (target:=target)
           Hslot Hprojects Hsource Htarget).
    - subst s.
      exact
        (cadence_honest_net_fallback_commit_qc_projects
           now me src entries cert
           (source:=source) (target:=target)
           Hprojects Hsource Htarget).
    - exact
        (cadence_honest_net_recovery_bundle_projects
           now me src cert chunks
           (source:=source) (target:=target)
           Hslot Hprojects Hsource Htarget).
    - unfold run_honest_net in Hsource, Htarget.
      unfold honest_net_handler in Hsource, Htarget.
      cbn [effective_received_message erm_src erm_message] in Hsource, Htarget.
      unfold honest_protocol_message_handler in Hsource, Htarget.
      inversion Hsource; inversion Htarget;
        subst source_outputs source' source_sent
          target_outputs target' target_sent;
        clear Hsource Htarget.
      split; [reflexivity |].
      split; [reflexivity | exact Hprojects].
    - rewrite run_honest_net_buffered_replay in Hsource, Htarget.
      destruct buffered as [vote | s mb | vote | vote | vote];
        cbn [buffered_mcp_message_slot buffered_mcp_message_payload]
          in Hslot, Hsource, Htarget.
      + exact
          (cadence_honest_net_vote_projects
             now me original_src vote
             (source:=source) (target:=target)
             Hslot Hprojects Hsource Htarget).
      + subst s.
        exact
          (cadence_honest_net_fast_block_projects
             now me original_src mb
             (source:=source) (target:=target)
             Hprojects Hsource Htarget).
      + exact
          (cadence_honest_net_commit_vote_projects
             now me original_src vote
             (source:=source) (target:=target)
             Hslot Hprojects Hsource Htarget).
      + exact
          (cadence_honest_net_fallback_vote_projects
             now me original_src vote
             (source:=source) (target:=target)
             Hslot Hprojects Hsource Htarget).
      + exact
          (cadence_honest_net_fallback_commit_vote_projects
             now me original_src vote
             (source:=source) (target:=target)
             Hslot Hprojects Hsource Htarget).
  Qed.

  Lemma cadence_honest_input_proposal_watched_projects
      (me : Validator) (proposal : ProposalT)
      (source target source' target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent :
    proposal_slot proposal = watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_input me (MInputProposal proposal) source =
      (source_outputs, source', source_sent) ->
    run_honest_input me (MInputProposal proposal) target =
      (target_outputs, target', target_sent) ->
    source_outputs = target_outputs /\
    source_sent = target_sent /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Hproposal Hprojects Hsource Htarget.
    unfold run_honest_input, honest_input_handler in Hsource, Htarget.
    rewrite Hproposal in Hsource, Htarget.
    rewrite <- (cadence_honest_chorus_state_projects_resolved Hprojects)
      in Htarget.
    destruct
      (own_slot_proposal me proposal &&
       negb (slot_resolved watched_slot source)).
    - inversion Hsource; inversion Htarget;
        subst source_outputs source' source_sent
          target_outputs target' target_sent;
        clear Hsource Htarget.
      split; [reflexivity |].
      split; [reflexivity |].
      apply cadence_honest_chorus_state_projects_add_pending_watched;
        assumption.
    - inversion Hsource; inversion Htarget;
        subst source_outputs source' source_sent
          target_outputs target' target_sent;
        clear Hsource Htarget.
      split; [reflexivity |].
      split; [reflexivity | exact Hprojects].
  Qed.

  Lemma cadence_honest_input_proposal_other_stutters
      (me : Validator) (proposal : ProposalT)
      (source target source' : McpLocalStateT)
      source_outputs source_sent :
    proposal_slot proposal <> watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_input me (MInputProposal proposal) source =
      (source_outputs, source', source_sent) ->
    source_outputs = [] /\
    source_sent = [] /\
    cadence_honest_chorus_state_projects watched_slot source' target.
  Proof.
    intros Hproposal Hprojects Hsource.
    unfold run_honest_input, honest_input_handler in Hsource.
    destruct
      (own_slot_proposal me proposal &&
       negb (slot_resolved (proposal_slot proposal) source)).
    - inversion Hsource; subst source_outputs source' source_sent;
        clear Hsource.
      split; [reflexivity |].
      split; [reflexivity |].
      apply cadence_honest_chorus_state_projects_add_pending_other;
        assumption.
    - inversion Hsource; subst source_outputs source' source_sent;
        clear Hsource.
      split; [reflexivity |].
      split; [reflexivity | exact Hprojects].
  Qed.

  Lemma cadence_honest_input_mvba_watched_projects
      (me : Validator) (mb : MetaBlockT) (cert : MvbaCert)
      (source target source' target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent :
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_input me
        (MInputMvbaDecision watched_slot mb cert) source =
      (source_outputs, source', source_sent) ->
    run_honest_input me
        (MInputMvbaDecision watched_slot mb cert) target =
      (target_outputs, target', target_sent) ->
    source_outputs = target_outputs /\
    source_sent = target_sent /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Hprojects Hsource Htarget.
    unfold run_honest_input, honest_input_handler in Hsource, Htarget.
    rewrite <- (cadence_projected_slot_state Hprojects) in Htarget.
    rewrite <- (cadence_honest_chorus_state_projects_active Hprojects)
      in Htarget.
    rewrite <- (cadence_honest_chorus_state_projects_finalized Hprojects)
      in Htarget.
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = watched_slot /\
          active_participating watched_slot source = true /\
          mss_mvba_invoked (get_slot_state watched_slot source) = true /\
          slot_finalized watched_slot source = false)).
    - inversion Hsource; inversion Htarget;
        subst source_outputs source' source_sent
          target_outputs target' target_sent;
        clear Hsource Htarget.
      split; [reflexivity |].
      split; [reflexivity |].
      apply cadence_honest_chorus_state_projects_put.
      exact Hprojects.
    - inversion Hsource; inversion Htarget;
        subst source_outputs source' source_sent
          target_outputs target' target_sent;
        clear Hsource Htarget.
      split; [reflexivity |].
      split; [reflexivity | exact Hprojects].
  Qed.

  Lemma mcp_sent_for_slot_map_other
      (destinations : list Validator) (msg : McpMessageT) :
    mcp_message_slot msg <> watched_slot ->
    mcp_sent_for_slot watched_slot
      (List.map (fun dst => (dst, msg)) destinations) = [].
  Proof.
    intros Hslot.
    induction destinations as [|dst rest IH].
    - reflexivity.
    - simpl.
      unfold mcp_sent_item_for_slot, mcp_message_for_slot.
      simpl.
      rewrite bool_decide_eq_false_2 by exact Hslot.
      exact IH.
  Qed.

  Lemma chunks_for_slot_all_match
      (s : SlotT) (chunks : list ChunkMessageT) :
    List.Forall
      (fun chunk =>
         chunk_header_slot (chunk_message_header chunk) = s)
      (chunks_for_slot s chunks).
  Proof.
    unfold chunks_for_slot.
    induction chunks as [|chunk rest IH]; simpl.
    - constructor.
    - case_bool_decide.
      + constructor; assumption.
      + exact IH.
  Qed.

  Lemma mcp_sent_for_slot_chunk_broadcasts_other
      (s : SlotT) (chunks : list ChunkMessageT) :
    s <> watched_slot ->
    mcp_sent_for_slot
      (Share:=Share) (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
      watched_slot
      (chunk_broadcasts
         (Share:=Share) (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
         validators (chunks_for_slot s chunks)) = [].
  Proof.
    intros Hslot.
    pose proof (chunks_for_slot_all_match s chunks) as Hall.
    induction Hall as [|chunk rest Hchunk Hrest IH].
    - reflexivity.
    - simpl [chunk_broadcasts].
      rewrite mcp_sent_for_slot_app.
      unfold broadcast at 1.
      rewrite mcp_sent_for_slot_map_other.
      { exact IH. }
      simpl.
      congruence.
  Qed.

  Lemma cadence_honest_input_mvba_other_stutters
      (me : Validator) (s : SlotT) (mb : MetaBlockT) (cert : MvbaCert)
      (source target source' : McpLocalStateT)
      source_outputs source_sent :
    s <> watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_input me (MInputMvbaDecision s mb cert) source =
      (source_outputs, source', source_sent) ->
    source_outputs = [] /\
    mcp_sent_for_slot watched_slot source_sent = [] /\
    cadence_honest_chorus_state_projects watched_slot source' target.
  Proof.
    intros Hslot Hprojects Hsource.
    unfold run_honest_input, honest_input_handler in Hsource.
    destruct
      (bool_decide
         (valid_mvba_input mb = true /\
          valid_mvba_certificate mb cert = true /\
          metablock_slot mb = s /\
          active_participating s source = true /\
          mss_mvba_invoked (get_slot_state s source) = true /\
          slot_finalized s source = false)) eqn:Haccepted.
    - destruct
        (try_emit_pending_fallback_commit
           validators decrypt_share sign_fallback_entry sign_commit_entries
           me s
           (set_pending_mvba_decision mb (get_slot_state s source)))
        as [slot_state pending_sent] eqn:Hpending.
      inversion Hsource; subst source_outputs source' source_sent;
        clear Hsource.
      split; [reflexivity |].
      split.
      + unfold try_emit_pending_fallback_commit in Hpending.
        simpl [set_pending_mvba_decision] in Hpending.
        destruct
          (bool_decide
             (metablock_slot mb = s /\
              mss_finalized (get_slot_state s source) = false /\
              length (metablock_evidence mb) <= length validators)).
        {
          destruct
            (fallback_commit_assigned_chunks
               me (metablock_evidence mb)
               (mss_chunks (get_slot_state s source)))
            as [selected|] eqn:Hselected.
          {
            inversion Hpending; subst pending_sent slot_state; clear Hpending.
            rewrite mcp_sent_for_slot_app.
            rewrite
              (mcp_sent_for_slot_chunk_broadcasts_other
                 (s:=s) selected Hslot).
            unfold broadcast.
            apply mcp_sent_for_slot_map_other.
            simpl.
            exact Hslot.
          }
          {
            inversion Hpending.
            reflexivity.
          }
        }
        {
          inversion Hpending.
          reflexivity.
        }
      + apply cadence_honest_chorus_state_projects_put_other;
          assumption.
    - inversion Hsource; subst source_outputs source' source_sent;
        clear Hsource.
      split; [reflexivity |].
      split; [reflexivity | exact Hprojects].
  Qed.

  Lemma mcp_sent_for_slot_map_uniform_slot
      (destinations : list Validator) (make_message : Validator -> McpMessageT)
      (s : SlotT) :
    (forall dst, mcp_message_slot (make_message dst) = s) ->
    mcp_sent_for_slot watched_slot
      (List.map (fun dst => (dst, make_message dst)) destinations) =
    if bool_decide (s = watched_slot)
    then List.map (fun dst => (dst, make_message dst)) destinations
    else [].
  Proof.
    intros Hslot.
    induction destinations as [|dst rest IH].
    - destruct (decide (s = watched_slot)) as [Heq | Hneq].
      + rewrite bool_decide_eq_true_2 by exact Heq.
        reflexivity.
      + rewrite bool_decide_eq_false_2 by exact Hneq.
        reflexivity.
    - simpl.
      unfold mcp_sent_item_for_slot, mcp_message_for_slot.
      simpl.
      rewrite Hslot.
      destruct (decide (s = watched_slot)) as [Heq | Hneq].
      + repeat rewrite bool_decide_eq_true_2 by exact Heq.
        rewrite bool_decide_eq_true_2 in IH by exact Heq.
        simpl in IH |- *.
        rewrite IH.
        reflexivity.
      + repeat rewrite bool_decide_eq_false_2 by exact Hneq.
        rewrite bool_decide_eq_false_2 in IH by exact Hneq.
        simpl in IH |- *.
        exact IH.
  Qed.

  Lemma mcp_sent_for_slot_dissemination
      (proposal : ProposalT) :
    mcp_sent_for_slot watched_slot (run_dissemination proposal) =
    if bool_decide (proposal_slot proposal = watched_slot)
    then run_dissemination proposal
    else [].
  Proof.
    unfold run_dissemination, dissemination_messages.
    apply mcp_sent_for_slot_map_uniform_slot.
    intros dst.
    reflexivity.
  Qed.

  Lemma partition_slot_start_proposals_projects
      (me : Validator) (now : LocalTime)
      (source target : McpLocalStateT) (pending : list ProposalT) :
    cadence_honest_chorus_state_projects watched_slot source target ->
    let '(source_remaining, source_sent) :=
      run_slot_start_partition me now watched_slot source pending in
    let '(target_remaining, target_sent) :=
      run_slot_start_partition me now watched_slot target
        (List.filter (proposal_is_for_watched_slot watched_slot) pending) in
    List.filter (proposal_is_for_watched_slot watched_slot)
        source_remaining = target_remaining /\
    mcp_sent_for_slot watched_slot source_sent = target_sent.
  Proof.
    intros Hprojects.
    induction pending as [|proposal rest IH].
    - unfold run_slot_start_partition.
      cbn [partition_slot_start_proposals].
      split; reflexivity.
    - simpl.
      destruct
        (run_slot_start_partition me now watched_slot source rest)
        as [source_remaining source_sent] eqn:Hsource_rest.
      destruct
        (run_slot_start_partition me now watched_slot target
           (List.filter
              (proposal_is_for_watched_slot watched_slot) rest))
        as [target_remaining target_sent] eqn:Htarget_rest.
      fold
        (run_slot_start_partition me now watched_slot source rest)
        in IH.
      fold
        (run_slot_start_partition me now watched_slot target
           (List.filter
              (proposal_is_for_watched_slot watched_slot) rest)) in IH.
      simpl in IH.
      destruct IH as [Hremaining Hsent].
      destruct (decide (proposal_slot proposal = watched_slot))
        as [Hproposal | Hproposal].
      + assert
          (Hfilter :
            proposal_is_for_watched_slot watched_slot proposal = true).
        {
          unfold proposal_is_for_watched_slot.
          apply bool_decide_eq_true_2.
          exact Hproposal.
        }
        rewrite Hfilter.
        simpl.
        rewrite bool_decide_eq_true_2 by exact Hproposal.
        pose proof
          (cadence_honest_chorus_state_projects_resolved Hprojects)
          as Hresolved.
        pose proof
          (cadence_honest_chorus_state_projects_active Hprojects)
          as Hactive.
        rewrite Hproposal.
        rewrite <- Hresolved.
        rewrite <- Hactive.
        destruct
          (bool_decide (slot_resolved watched_slot source = true)).
        * rewrite Htarget_rest.
          exact (conj Hremaining Hsent).
        * destruct
            (bool_decide
               (own_slot_proposal me proposal = true /\
                active_participating watched_slot source = true /\
                slot_start network_delta watched_slot <= now)).
          -- rewrite Htarget_rest.
             split.
             ++ exact Hremaining.
             ++ rewrite mcp_sent_for_slot_app.
                rewrite mcp_sent_for_slot_dissemination.
                rewrite bool_decide_eq_true_2 by exact Hproposal.
                rewrite Hsent.
                reflexivity.
          -- rewrite Htarget_rest.
             split.
             ++ simpl.
                rewrite Hfilter.
                simpl.
                f_equal.
                exact Hremaining.
             ++ exact Hsent.
      + assert
          (Hfilter :
            proposal_is_for_watched_slot watched_slot proposal = false).
        {
          unfold proposal_is_for_watched_slot.
          apply bool_decide_eq_false_2.
          exact Hproposal.
        }
        rewrite Hfilter.
        simpl.
        rewrite bool_decide_eq_false_2 by exact Hproposal.
        rewrite Htarget_rest.
        split.
        * simpl.
          rewrite Hfilter.
          exact Hremaining.
        * exact Hsent.
  Qed.

  Lemma filter_watched_pending_only
      (pending : list ProposalT) :
    List.Forall
      (fun proposal => proposal_slot proposal = watched_slot) pending ->
    List.filter (proposal_is_for_watched_slot watched_slot) pending = pending.
  Proof.
    intros Hpending.
    induction Hpending as [|proposal rest Hproposal Hrest IH].
    - reflexivity.
    - simpl.
      assert
        (Hfilter :
          proposal_is_for_watched_slot watched_slot proposal = true).
      {
        unfold proposal_is_for_watched_slot.
        apply bool_decide_eq_true_2.
        exact Hproposal.
      }
      rewrite Hfilter, IH.
      reflexivity.
  Qed.

  Lemma run_slot_start_partition_remaining_forall
      (property : ProposalT -> Prop)
      (me : Validator) (now : LocalTime) (timer_slot : SlotT)
      (st : McpLocalStateT)
      (pending remaining : list ProposalT)
      (sent : list (Validator * McpMessageT)) :
    run_slot_start_partition me now timer_slot st pending =
      (remaining, sent) ->
    List.Forall property pending ->
    List.Forall property remaining.
  Proof.
    revert remaining sent.
    induction pending as [|proposal rest IH];
      intros remaining sent Hpartition Hforall.
    - unfold run_slot_start_partition in Hpartition.
      simpl in Hpartition.
      inversion Hpartition; constructor.
    - inversion Hforall as [|? ? Hproposal Hrest]; subst.
      unfold run_slot_start_partition in Hpartition.
      simpl in Hpartition.
      fold
        (run_slot_start_partition me now timer_slot st rest)
        in Hpartition.
      destruct
        (run_slot_start_partition me now timer_slot st rest)
        as [rest_remaining rest_sent] eqn:Hrest_partition.
      destruct (bool_decide (proposal_slot proposal = timer_slot)).
      + destruct
          (bool_decide
             (slot_resolved (proposal_slot proposal) st = true)).
        * inversion Hpartition; subst remaining sent; clear Hpartition.
          eapply IH; eauto.
        * destruct
          (bool_decide
             (own_slot_proposal me proposal = true /\
              active_participating (proposal_slot proposal) st = true /\
              slot_start network_delta (proposal_slot proposal) <= now)).
          -- inversion Hpartition; subst remaining sent; clear Hpartition.
             eapply IH; eauto.
          -- inversion Hpartition; subst remaining sent; clear Hpartition.
             constructor.
             ++ exact Hproposal.
             ++ eapply IH; eauto.
      + inversion Hpartition; subst remaining sent; clear Hpartition.
        constructor.
        * exact Hproposal.
        * eapply IH; eauto.
  Qed.

  Lemma partition_slot_start_proposals_other_stutters
      (me : Validator) (now : LocalTime) (timer_slot : SlotT)
      (st : McpLocalStateT) (pending : list ProposalT) :
    timer_slot <> watched_slot ->
    let '(remaining, sent) :=
      run_slot_start_partition me now timer_slot st pending in
    List.filter (proposal_is_for_watched_slot watched_slot) remaining =
      List.filter (proposal_is_for_watched_slot watched_slot) pending /\
    mcp_sent_for_slot watched_slot sent = [].
  Proof.
    intros Hother.
    induction pending as [|proposal rest IH].
    {
      unfold run_slot_start_partition.
      cbn [partition_slot_start_proposals].
      split; reflexivity.
    }
    simpl.
    destruct
      (run_slot_start_partition me now timer_slot st rest)
      as [remaining sent] eqn:Hrest.
    fold
      (run_slot_start_partition me now timer_slot st rest)
      in IH.
    simpl in IH.
    destruct IH as [Hremaining Hsent].
    destruct (decide (proposal_slot proposal = timer_slot))
      as [Htimer | Htimer].
    {
      assert (Hwatched : proposal_slot proposal <> watched_slot)
        by congruence.
      assert
        (Hfilter :
          proposal_is_for_watched_slot watched_slot proposal = false).
      {
        unfold proposal_is_for_watched_slot.
        apply bool_decide_eq_false_2.
        exact Hwatched.
      }
      rewrite bool_decide_eq_true_2 by exact Htimer.
      destruct
        (bool_decide
           (slot_resolved (proposal_slot proposal) st = true)).
      {
        cbn [List.filter].
        rewrite Hfilter.
        simpl.
        exact (conj Hremaining Hsent).
      }
      destruct
        (bool_decide
           (own_slot_proposal me proposal = true /\
            active_participating (proposal_slot proposal) st = true /\
            slot_start network_delta (proposal_slot proposal) <= now)).
      {
        cbn [List.filter].
        rewrite Hfilter.
        simpl.
        split.
        { exact Hremaining. }
        {
          rewrite mcp_sent_for_slot_app.
          rewrite mcp_sent_for_slot_dissemination.
          rewrite bool_decide_eq_false_2 by exact Hwatched.
          simpl.
          exact Hsent.
        }
      }
      {
        cbn [List.filter].
        rewrite Hfilter.
        simpl.
        exact (conj Hremaining Hsent).
      }
    }
    {
      rewrite bool_decide_eq_false_2 by exact Htimer.
      simpl.
      split.
      { rewrite Hremaining. reflexivity. }
      { exact Hsent. }
    }
  Qed.

  Lemma cadence_honest_slot_start_timer_other_stutters
      (now : LocalTime) (me : Validator) (other_slot : SlotT)
      (source target source' : McpLocalStateT)
      source_outputs source_sent source_commands :
    other_slot <> watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_timer now me (MTimerSlotStart other_slot) source =
      (source_outputs, source', source_sent, source_commands) ->
    source_outputs = [] /\
    mcp_sent_for_slot watched_slot source_sent = [] /\
    source_commands = [] /\
    cadence_honest_chorus_state_projects watched_slot source' target.
  Proof.
    intros Hother Hprojects Hsource.
    pose proof
      (partition_slot_start_proposals_other_stutters
         me now source (mls_pending_proposals source) Hother)
      as Hpartition.
    unfold run_honest_timer, honest_timer_handler,
      slot_phase_timer_step, slot_start_timer_step in Hsource.
    fold
      (run_slot_start_partition
         me now other_slot source (mls_pending_proposals source))
      in Hsource.
    destruct
      (run_slot_start_partition
         me now other_slot source (mls_pending_proposals source))
      as [remaining sent] eqn:Hrun.
    inversion Hsource;
      subst source_outputs source' source_sent source_commands;
      clear Hsource.
    simpl in Hpartition.
    destruct Hpartition as [Hremaining Hsent].
    split; [reflexivity |].
    split; [exact Hsent |].
    split; [reflexivity |].
    {
      destruct Hprojects as
        [Hstate Hpending Hopened Hcompleted Hskipped
         Htarget_only Hcertificate].
      constructor.
      - etransitivity.
        + reflexivity.
        + exact Hstate.
      - unfold watched_pending_proposals, set_pending_proposals.
        simpl.
        rewrite Hremaining.
        exact Hpending.
      - cbn [slot_opened set_pending_proposals].
        exact Hopened.
      - cbn [set_pending_proposals].
        exact Hcompleted.
      - cbn [set_pending_proposals].
        exact Hskipped.
      - exact Htarget_only.
      - exact Hcertificate.
    }
  Qed.

  Lemma cadence_honest_slot_start_timer_projects
      (now : LocalTime) (me : Validator)
      (source target source' target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent
      source_commands target_commands :
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_timer now me (MTimerSlotStart watched_slot) source =
      (source_outputs, source', source_sent, source_commands) ->
    run_honest_timer now me (MTimerSlotStart watched_slot) target =
      (target_outputs, target', target_sent, target_commands) ->
    source_outputs = target_outputs /\
    mcp_sent_for_slot watched_slot source_sent = target_sent /\
    source_commands = target_commands /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Hprojects Hsource Htarget.
    pose proof (cadence_projected_target_pending_only Hprojects)
      as Htarget_pending.
    pose proof
      (filter_watched_pending_only Htarget_pending)
      as Htarget_filter.
    assert
      (Hsource_filter :
        List.filter (proposal_is_for_watched_slot watched_slot)
          (mls_pending_proposals source) =
        mls_pending_proposals target).
    {
      pose proof (cadence_projected_pending_proposals Hprojects)
        as Hpending.
      unfold watched_pending_proposals in Hpending.
      rewrite Hpending.
      exact Htarget_filter.
    }
    pose proof
      (partition_slot_start_proposals_projects
         me now (mls_pending_proposals source) Hprojects)
      as Hpartition_projects.
    rewrite Hsource_filter in Hpartition_projects.
    unfold run_honest_timer, honest_timer_handler,
      slot_phase_timer_step, slot_start_timer_step in Hsource, Htarget.
    fold
      (run_slot_start_partition
         me now watched_slot source (mls_pending_proposals source))
      in Hsource.
    fold
      (run_slot_start_partition
         me now watched_slot target (mls_pending_proposals target))
      in Htarget.
    destruct
      (run_slot_start_partition
         me now watched_slot source (mls_pending_proposals source))
      as [source_remaining source_messages] eqn:Hsource_partition.
    destruct
      (run_slot_start_partition
         me now watched_slot target (mls_pending_proposals target))
      as [target_remaining target_messages] eqn:Htarget_partition.
    inversion Hsource; inversion Htarget; subst;
      clear Hsource Htarget.
    simpl in Hpartition_projects.
    destruct Hpartition_projects as [Hremaining Hmessages].
    assert
      (Htarget_remaining :
        List.Forall
          (fun proposal => proposal_slot proposal = watched_slot)
          target_remaining).
    {
      eapply run_slot_start_partition_remaining_forall.
      - exact Htarget_partition.
      - exact Htarget_pending.
    }
    split; [reflexivity |].
    split; [exact Hmessages |].
    split; [reflexivity |].
    destruct Hprojects as
      [Hstate Hpending Hopened Hcompleted Hskipped Htarget_only].
    constructor; simpl; try assumption.
    - unfold watched_pending_proposals, set_pending_proposals.
      simpl.
      rewrite (filter_watched_pending_only Htarget_remaining).
      exact Hremaining.
  Qed.

  Lemma cadence_honest_phase_timer_watched_projects
      (now : LocalTime) (me : Validator) (tm : @McpTimer Validator)
      (source target source' target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent
      source_commands target_commands :
    (tm = MTimerVote watched_slot \/
     tm = MTimerFallback watched_slot \/
     tm = MTimerMvba watched_slot) ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_timer now me tm source =
      (source_outputs, source', source_sent, source_commands) ->
    run_honest_timer now me tm target =
      (target_outputs, target', target_sent, target_commands) ->
    source_outputs = target_outputs /\
    source_sent = target_sent /\
    source_commands = target_commands /\
    cadence_honest_chorus_state_projects watched_slot source' target'.
  Proof.
    intros Htimer Hprojects Hsource Htarget.
    destruct Htimer as [Htimer | [Htimer | Htimer]]; subst tm.
    all:
      unfold run_honest_timer, honest_timer_handler,
        slot_phase_timer_step in Hsource, Htarget.
    all: fold (run_slot_phase me now source) in Hsource.
    all: fold (run_slot_phase me now target) in Htarget.
    all:
      destruct (run_slot_phase me now source)
        as [[phase_source_outputs phase_source] phase_source_sent]
        eqn:Hphase_source.
    all:
      destruct (run_slot_phase me now target)
        as [[phase_target_outputs phase_target] phase_target_sent]
        eqn:Hphase_target.
    all:
      inversion Hsource; inversion Htarget; subst;
      clear Hsource Htarget.
    all:
      destruct
        (cadence_honest_chorus_state_projects_slot_phase
           me now Hprojects Hphase_source Hphase_target)
        as [Houtputs [Hsent Hstate]].
    all:
      split; [exact Houtputs |];
      split; [exact Hsent |];
      split; [reflexivity | exact Hstate].
  Qed.

  Lemma cadence_honest_phase_timer_other_stutters
      (now : LocalTime) (me : Validator) (other_slot : SlotT)
      (tm : @McpTimer Validator)
      (source target source' : McpLocalStateT)
      source_outputs source_sent source_commands :
    (tm = MTimerVote other_slot \/
     tm = MTimerFallback other_slot \/
     tm = MTimerMvba other_slot) ->
    other_slot <> watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_timer now me tm source =
      (source_outputs, source', source_sent, source_commands) ->
    List.filter
      (fun command =>
         match command with
         | ScheduleTimerAt _ payload =>
             mcp_timer_for_slot watched_slot payload
         end)
      source_commands = [] /\
    cadence_honest_chorus_state_projects watched_slot source' target.
  Proof.
    intros Htimer Hslot Hprojects Hsource.
    assert (Hslot' : watched_slot <> other_slot) by congruence.
    destruct Htimer as [Htimer | [Htimer | Htimer]]; subst tm.
    all:
      unfold run_honest_timer, honest_timer_handler,
        slot_phase_timer_step in Hsource.
    all:
      destruct
        (@slot_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           me now other_slot source)
        as [[phase_outputs phase_state] phase_sent]
        eqn:Hphase.
    all: inversion Hsource; subst; clear Hsource.
    all:
      split; [reflexivity |];
      eapply cadence_honest_chorus_state_projects_other_slot_phase;
        eauto.
  Qed.

  Lemma cadence_honest_startup_projects
      (me : Validator) (source target : McpLocalStateT)
      (source_local : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (source' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      source_outputs source_sent source_commands :
    cls_chorus source_local = source ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    @cadence_honest_startup_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators conductor_config acs_decision_delay me source_local =
      (source_outputs, source', source_sent, source_commands) ->
    project_cadence_sent watched_slot source_sent = [] /\
    project_cadence_timer_commands watched_slot source_commands = [] /\
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source') target.
  Proof.
    intros Hsource Hprojects Hhandler.
    unfold cadence_honest_startup_handler in Hhandler.
    destruct (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'] eqn:Hstartup.
    destruct
      (cadence_route_conductor_outputs
         validators conductor_config acs_decision_delay
         me 0 conductor_outputs conductor' (cls_acs source_local))
      as [routed_outputs routed_conductor routed_acs routed_sent routed_commands]
      eqn:Hrouted.
    inversion Hhandler; subst; clear Hhandler.
    split.
    - pose proof
        (project_route_conductor_sent_empty
           me 0 conductor_outputs conductor' (cls_acs source_local))
        as Hsent.
      rewrite Hrouted in Hsent.
      exact Hsent.
    - split.
      + pose proof
          (project_route_conductor_timers_empty
             me 0 conductor_outputs conductor' (cls_acs source_local))
          as Htimers.
        rewrite Hrouted in Htimers.
        exact Htimers.
      + simpl.
        exact Hprojects.
  Qed.

  Lemma project_feed_chorus_completions_empty
      (me : Validator) (now : LocalTime)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator) :
    let routed :=
      cadence_feed_chorus_completions
        validators conductor_config acs_decision_delay
        me now outputs conductor acs in
    project_cadence_sent watched_slot
      (@cr_sent Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert routed) = [] /\
    project_cadence_timer_commands watched_slot
      (@cr_timer_commands Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert routed) = [].
  Proof.
    revert conductor acs.
    induction outputs as [|output rest IH]; intros conductor acs.
    - split; reflexivity.
    - destruct output as
        [pv | log | pv | opened_slot | completed_slot | mvba_slot mb].
      all: cbn [cadence_feed_chorus_completions].
      1-4,6: apply IH.
      destruct
        (acs_conductor_handle_input
           conductor_config (AcsCInputCompleted completed_slot now) conductor)
        as [conductor_outputs conductor'] eqn:Hconductor.
      destruct
        (cadence_route_conductor_outputs
           (Payload:=Payload) (Root:=Root) (Chunk:=Chunk)
           (MerkleProof:=MerkleProof) (Share:=Share) (Sig:=Sig)
           (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
           validators conductor_config acs_decision_delay
           me now conductor_outputs conductor' acs)
        as [route_outputs route_conductor route_acs route_sent route_commands]
        eqn:Hroute.
      destruct
        (cadence_feed_chorus_completions
           (Payload:=Payload) (Root:=Root) (Chunk:=Chunk)
           (MerkleProof:=MerkleProof) (Share:=Share) (Sig:=Sig)
           (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
           validators conductor_config acs_decision_delay
           me now rest route_conductor route_acs)
        as [rest_outputs rest_conductor rest_acs rest_sent rest_commands]
        eqn:Hrest.
      cbn.
      split.
      + rewrite project_cadence_sent_app.
        pose proof
          (project_route_conductor_sent_empty
             me now conductor_outputs conductor' acs) as Hroute_project.
        rewrite Hroute in Hroute_project.
        cbn in Hroute_project.
        rewrite Hroute_project.
        simpl.
        pose proof (IH route_conductor route_acs) as Hrest_project.
        rewrite Hrest in Hrest_project.
        cbn in Hrest_project.
        rewrite Hrest.
        cbn.
        exact (proj1 Hrest_project).
      + rewrite project_cadence_timer_commands_app.
        pose proof
          (project_route_conductor_timers_empty
             me now conductor_outputs conductor' acs) as Hroute_project.
        rewrite Hroute in Hroute_project.
        cbn in Hroute_project.
        rewrite Hroute_project.
        simpl.
        pose proof (IH route_conductor route_acs) as Hrest_project.
        rewrite Hrest in Hrest_project.
        cbn in Hrest_project.
        rewrite Hrest.
        cbn.
        exact (proj2 Hrest_project).
  Qed.

  Lemma cadence_finish_chorus_step_projects
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list (@McpOutput Validator Payload Root Sig))
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      cadence_outputs cadence_state cadence_sent cadence_commands :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay
      me now mcp_outputs chorus conductor acs =
      (cadence_outputs, cadence_state, cadence_sent, cadence_commands) ->
    cls_chorus cadence_state = chorus /\
    project_cadence_sent
      (Root:=Root) (Chunk:=Chunk) (MerkleProof:=MerkleProof)
      (Share:=Share) (Sig:=Sig)
      (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
      watched_slot cadence_sent = [] /\
    project_cadence_timer_commands watched_slot cadence_commands = [] /\
    (forall output,
      In output mcp_outputs ->
      In (COutputChorus output) cadence_outputs).
  Proof.
    intros Hfinish.
    unfold cadence_finish_chorus_step in Hfinish.
    destruct
      (cadence_feed_chorus_completions
         validators conductor_config acs_decision_delay
         me now mcp_outputs conductor acs)
      as [route_outputs route_conductor route_acs route_sent route_commands]
      eqn:Hroute.
    inversion Hfinish; subst; clear Hfinish.
    pose proof
      (project_feed_chorus_completions_empty
         me now mcp_outputs conductor acs) as Hproject.
    rewrite Hroute in Hproject.
    destruct Hproject as [Hsent Hcommands].
    repeat split; try assumption.
    intros output Hin.
    apply in_or_app.
    left.
    apply in_map.
    exact Hin.
  Qed.

  Lemma cadence_finish_acs_step_stutters
      (now : LocalTime)
      (acs_outputs : list (@CadenceAcsOutput Validator))
      (chorus : McpLocalStateT)
      (conductor : @AcsConductorState Validator)
      (acs : @CadenceAcsState Validator)
      cadence_outputs cadence_state cadence_commands :
    cadence_finish_acs_step
      conductor_config now acs_outputs chorus conductor acs =
      (cadence_outputs, cadence_state, cadence_commands) ->
    cls_chorus cadence_state = chorus /\
    project_cadence_timer_commands watched_slot cadence_commands = [].
  Proof.
    intros Hfinish.
    unfold cadence_finish_acs_step in Hfinish.
    destruct
      (cadence_feed_acs_decisions
         (Payload:=Payload) (Root:=Root) (Sig:=Sig)
         conductor_config now acs_outputs conductor)
      as [[decision_outputs conductor'] decision_commands] eqn:Hfeed.
    inversion Hfinish; subst; clear Hfinish.
    split; [reflexivity |].
    pose proof
      (project_feed_acs_decision_timers_empty
         now acs_outputs conductor) as Hproject.
    rewrite Hfeed in Hproject.
    exact Hproject.
  Qed.

  Lemma cadence_honest_input_proposal_full_projects
      (me : Validator) (proposal : ProposalT)
      (source_local source_local' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent source_commands :
    proposal_slot proposal = watched_slot ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local) target ->
    @cadence_honest_input_handler_full
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      me (CInputProposal proposal) source_local =
      (source_outputs, source_local', source_sent, source_commands) ->
    run_honest_input me (MInputProposal proposal) target =
      (target_outputs, target', target_sent) ->
    project_cadence_sent watched_slot source_sent =
      mcp_sent_for_slot watched_slot target_sent /\
    project_cadence_timer_commands watched_slot source_commands = [] /\
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target' /\
    (forall pv,
      In (MOutputFinalized pv) target_outputs ->
      In (COutputChorus (MOutputFinalized pv)) source_outputs) /\
    (forall s,
      In (MOutputOpened s) target_outputs ->
      s = watched_slot /\
      In (COutputChorus (MOutputOpened watched_slot)) source_outputs) /\
    (forall s mb,
      In (MOutputMvbaPropose s mb) target_outputs ->
      In (COutputChorus (MOutputMvbaPropose s mb)) source_outputs).
  Proof.
    intros Hslot Hprojects Hsource Htarget.
    unfold cadence_honest_input_handler_full in Hsource.
    fold
      (run_honest_input me (MInputProposal proposal)
         (cls_chorus source_local)) in Hsource.
    destruct
      (run_honest_input me (MInputProposal proposal)
         (cls_chorus source_local))
      as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
    inversion Hsource;
      subst source_outputs source_local' source_sent source_commands;
      clear Hsource.
    destruct
      (cadence_honest_input_proposal_watched_projects
         me proposal Hslot Hprojects Hmcp Htarget)
      as [Houtputs [Hsent Hstate]].
    split.
    - rewrite project_wrap_mcp_sent, Hsent.
      reflexivity.
    - split; [reflexivity |].
      split; [exact Hstate |].
      split.
      {
        intros pv Hin.
        apply in_map.
        rewrite Houtputs.
        exact Hin.
      }
      split.
      {
        intros s Hin.
        exfalso.
        cbn [run_honest_input honest_input_handler] in Htarget.
        destruct
          (own_slot_proposal me proposal &&
           negb (slot_resolved (proposal_slot proposal) target));
          inversion Htarget; subst; simpl in Hin; contradiction.
      }
      {
        intros s mb Hin.
        exfalso.
        cbn [run_honest_input honest_input_handler] in Htarget.
        destruct
          (own_slot_proposal me proposal &&
           negb (slot_resolved (proposal_slot proposal) target));
          inversion Htarget; subst; simpl in Hin; contradiction.
      }
  Qed.

  Lemma cadence_honest_input_mvba_full_projects
      (me : Validator) (now : LocalTime) (mb : MetaBlockT)
      (cert : MvbaCert)
      (source_local source_local' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent source_commands :
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local) target ->
    @cadence_honest_input_handler_full
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      me (CInputMvbaDecision now watched_slot mb cert) source_local =
      (source_outputs, source_local', source_sent, source_commands) ->
    run_honest_input me (MInputMvbaDecision watched_slot mb cert) target =
      (target_outputs, target', target_sent) ->
    project_cadence_sent watched_slot source_sent =
      mcp_sent_for_slot watched_slot target_sent /\
    project_cadence_timer_commands watched_slot source_commands = [] /\
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target' /\
    (forall pv,
      In (MOutputFinalized pv) target_outputs ->
      In (COutputChorus (MOutputFinalized pv)) source_outputs) /\
    (forall s,
      In (MOutputOpened s) target_outputs ->
      s = watched_slot /\
      In (COutputChorus (MOutputOpened watched_slot)) source_outputs) /\
    (forall s mb,
      In (MOutputMvbaPropose s mb) target_outputs ->
      In (COutputChorus (MOutputMvbaPropose s mb)) source_outputs).
  Proof.
    intros Hprojects Hsource Htarget.
    unfold cadence_honest_input_handler_full in Hsource.
    fold
      (run_honest_input me
         (MInputMvbaDecision watched_slot mb cert)
         (cls_chorus source_local)) in Hsource.
    destruct
      (run_honest_input me
         (MInputMvbaDecision watched_slot mb cert)
         (cls_chorus source_local))
      as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
    destruct
      (cadence_finish_chorus_step
         (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
         validators conductor_config acs_decision_delay
         me now mcp_outputs chorus'
         (cls_conductor source_local) (cls_acs source_local))
      as [[[finished_outputs finished_state] routed_sent] routed_commands]
      eqn:Hfinish.
    inversion Hsource; subst; clear Hsource.
    destruct
      (cadence_honest_input_mvba_watched_projects
         me mb cert Hprojects Hmcp Htarget)
      as [Houtputs [Hsent Hstate]].
    destruct
      (cadence_finish_chorus_step_projects
         Hfinish)
      as [Hchorus [Hrouted_sent [Hrouted_commands _Houtput]]].
    split.
    - rewrite project_cadence_sent_app, project_wrap_mcp_sent.
      rewrite Hrouted_sent, app_nil_r, Hsent.
      reflexivity.
    - split.
      + exact Hrouted_commands.
      + split.
        * rewrite Hchorus.
          exact Hstate.
        * split.
          {
            intros pv Hin.
            apply _Houtput.
            rewrite Houtputs.
            exact Hin.
          }
          split.
          {
            intros s Hin.
            exfalso.
            cbn [run_honest_input honest_input_handler] in Htarget.
            destruct (bool_decide _);
              inversion Htarget; subst; simpl in Hin; contradiction.
          }
          {
            intros s mb' Hin.
            apply _Houtput.
            rewrite Houtputs.
            exact Hin.
          }
  Qed.

  Lemma cadence_honest_input_proposal_other_full_stutters
      (me : Validator) (proposal : ProposalT)
      (source_local source_local' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target : McpLocalStateT)
      source_outputs source_sent source_commands :
    proposal_slot proposal <> watched_slot ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local) target ->
    @cadence_honest_input_handler_full
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      me (CInputProposal proposal) source_local =
      (source_outputs, source_local', source_sent, source_commands) ->
    project_cadence_sent watched_slot source_sent = [] /\
    project_cadence_timer_commands watched_slot source_commands = [] /\
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target.
  Proof.
    intros Hslot Hprojects Hsource.
    unfold cadence_honest_input_handler_full in Hsource.
    fold
      (run_honest_input me (MInputProposal proposal)
         (cls_chorus source_local)) in Hsource.
    destruct
      (run_honest_input me (MInputProposal proposal)
         (cls_chorus source_local))
      as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
    inversion Hsource;
      subst source_outputs source_local' source_sent source_commands;
      clear Hsource.
    destruct
      (cadence_honest_input_proposal_other_stutters
         me proposal Hslot Hprojects Hmcp)
      as [_Houtputs [Hsent Hstate]].
    split.
    {
      rewrite project_wrap_mcp_sent, Hsent.
      reflexivity.
    }
    split; [reflexivity | exact Hstate].
  Qed.

  Lemma cadence_honest_input_mvba_other_full_stutters
      (me : Validator) (now : LocalTime) (s : SlotT)
      (mb : MetaBlockT) (cert : MvbaCert)
      (source_local source_local' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target : McpLocalStateT)
      source_outputs source_sent source_commands :
    s <> watched_slot ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local) target ->
    @cadence_honest_input_handler_full
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay
      me (CInputMvbaDecision now s mb cert) source_local =
      (source_outputs, source_local', source_sent, source_commands) ->
    project_cadence_sent watched_slot source_sent = [] /\
    project_cadence_timer_commands watched_slot source_commands = [] /\
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target.
  Proof.
    intros Hslot Hprojects Hsource.
    unfold cadence_honest_input_handler_full in Hsource.
    fold
      (run_honest_input me (MInputMvbaDecision s mb cert)
         (cls_chorus source_local)) in Hsource.
    destruct
      (run_honest_input me (MInputMvbaDecision s mb cert)
         (cls_chorus source_local))
      as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
    destruct
      (cadence_finish_chorus_step
         (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
         validators conductor_config acs_decision_delay
         me now mcp_outputs chorus'
         (cls_conductor source_local) (cls_acs source_local))
      as [[[finished_outputs finished_state] routed_sent] routed_commands]
      eqn:Hfinish.
    inversion Hsource;
      subst source_outputs source_local' source_sent source_commands;
      clear Hsource.
    destruct
      (cadence_honest_input_mvba_other_stutters
         me (s:=s) mb cert Hslot Hprojects Hmcp)
      as [_Houtputs [Hsent Hstate]].
    destruct (cadence_finish_chorus_step_projects Hfinish)
      as [Hchorus [Hrouted_sent [Hrouted_commands _Houtput]]].
    split.
    {
      rewrite project_cadence_sent_app, project_wrap_mcp_sent.
      rewrite Hrouted_sent, app_nil_r, Hsent.
      reflexivity.
    }
    split.
    {
      exact Hrouted_commands.
    }
    {
      rewrite Hchorus.
      exact Hstate.
    }
  Qed.

  Lemma cadence_honest_phase_timer_full_projects
      (now : LocalTime) (me : Validator) (tm : @McpTimer Validator)
      (source_local source_local' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent
      source_commands target_commands :
    (tm = MTimerVote watched_slot \/
     tm = MTimerFallback watched_slot \/
     tm = MTimerMvba watched_slot) ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local) target ->
    @cadence_honest_timer_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerChorus tm) source_local =
      (source_outputs, source_local', source_sent, source_commands) ->
    run_honest_timer now me tm target =
      (target_outputs, target', target_sent, target_commands) ->
    project_cadence_sent watched_slot source_sent =
      mcp_sent_for_slot watched_slot target_sent /\
    project_cadence_timer_commands watched_slot source_commands =
      List.filter
        (fun command =>
           match command with
           | ScheduleTimerAt _ payload =>
               mcp_timer_for_slot watched_slot payload
           end)
        target_commands /\
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target' /\
    (forall pv,
      In (MOutputFinalized pv) target_outputs ->
      In (COutputChorus (MOutputFinalized pv)) source_outputs) /\
    (forall s mb,
      In (MOutputMvbaPropose s mb) target_outputs ->
      In (COutputChorus (MOutputMvbaPropose s mb)) source_outputs).
  Proof.
    intros Htimer Hprojects Hsource Htarget.
    cbn [cadence_honest_timer_handler] in Hsource.
    fold (run_honest_timer now me tm (cls_chorus source_local)) in Hsource.
    destruct (run_honest_timer now me tm (cls_chorus source_local))
      as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hmcp.
    destruct
      (cadence_finish_chorus_step
         (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
         validators conductor_config acs_decision_delay
         me now mcp_outputs chorus'
         (cls_conductor source_local) (cls_acs source_local))
      as [[[finished_outputs finished_state] routed_sent] routed_commands]
      eqn:Hfinish.
    inversion Hsource;
      subst source_outputs source_local' source_sent source_commands;
      clear Hsource.
    destruct
      (cadence_honest_phase_timer_watched_projects
         (tm:=tm) now me Htimer Hprojects Hmcp Htarget)
      as [Houtputs [Hsent [Hcommands Hstate]]].
    destruct (cadence_finish_chorus_step_projects Hfinish)
      as [Hchorus [Hrouted_sent [Hrouted_commands Houtput]]].
    split.
    - rewrite project_cadence_sent_app, project_wrap_mcp_sent.
      rewrite Hrouted_sent, app_nil_r, Hsent.
      reflexivity.
    - split.
      + rewrite project_cadence_timer_commands_app.
        rewrite project_wrap_mcp_timer_commands.
        rewrite Hrouted_commands, app_nil_r, Hcommands.
        reflexivity.
      + split.
        * rewrite Hchorus.
          exact Hstate.
        * split.
          {
            intros pv Hin.
            apply Houtput.
            rewrite Houtputs.
            exact Hin.
          }
          {
            intros s mb Hin.
            apply Houtput.
            rewrite Houtputs.
            exact Hin.
          }
  Qed.

  Lemma cadence_honest_slot_start_timer_full_projects
      (now : LocalTime) (me : Validator)
      (source_local source_local' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent
      source_commands target_commands :
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local) target ->
    @cadence_honest_timer_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerChorus (MTimerSlotStart watched_slot)) source_local =
      (source_outputs, source_local', source_sent, source_commands) ->
    run_honest_timer now me (MTimerSlotStart watched_slot) target =
      (target_outputs, target', target_sent, target_commands) ->
    project_cadence_sent watched_slot source_sent =
      mcp_sent_for_slot watched_slot target_sent /\
    project_cadence_timer_commands watched_slot source_commands =
      List.filter
        (fun command =>
           match command with
           | ScheduleTimerAt _ payload =>
               mcp_timer_for_slot watched_slot payload
           end)
        target_commands /\
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target' /\
    (forall pv,
      In (MOutputFinalized pv) target_outputs ->
      In (COutputChorus (MOutputFinalized pv)) source_outputs) /\
    (forall s mb,
      In (MOutputMvbaPropose s mb) target_outputs ->
      In (COutputChorus (MOutputMvbaPropose s mb)) source_outputs).
  Proof.
    intros Hprojects Hsource Htarget.
    cbn [cadence_honest_timer_handler] in Hsource.
    fold
      (run_honest_timer now me (MTimerSlotStart watched_slot)
         (cls_chorus source_local)) in Hsource.
    destruct
      (run_honest_timer now me (MTimerSlotStart watched_slot)
         (cls_chorus source_local))
      as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hmcp.
    destruct
      (cadence_finish_chorus_step
         (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
         validators conductor_config acs_decision_delay
         me now mcp_outputs chorus'
         (cls_conductor source_local) (cls_acs source_local))
      as [[[finished_outputs finished_state] routed_sent] routed_commands]
      eqn:Hfinish.
    inversion Hsource;
      subst source_outputs source_local' source_sent source_commands;
      clear Hsource.
    destruct
      (cadence_honest_slot_start_timer_projects
         now me Hprojects Hmcp Htarget)
      as [Houtputs [Hsent [Hcommands Hstate]]].
    destruct (cadence_finish_chorus_step_projects Hfinish)
      as [Hchorus [Hrouted_sent [Hrouted_commands Houtput]]].
    split.
    - rewrite project_cadence_sent_app, project_wrap_mcp_sent.
      rewrite Hrouted_sent, app_nil_r.
      rewrite <- Hsent.
      symmetry.
      apply mcp_sent_for_slot_idempotent.
    - split.
      + rewrite project_cadence_timer_commands_app.
        rewrite project_wrap_mcp_timer_commands.
        rewrite Hrouted_commands, app_nil_r, Hcommands.
        reflexivity.
      + split.
        * rewrite Hchorus.
          exact Hstate.
        * split.
          {
            intros pv Hin.
            apply Houtput.
            rewrite Houtputs.
            exact Hin.
          }
          {
            intros s mb Hin.
            apply Houtput.
            rewrite Houtputs.
            exact Hin.
          }
  Qed.

  Lemma cadence_honest_open_timer_full_projects
      (now : LocalTime) (me : Validator) (fired : SlotT)
      (watched_slot_no : nat)
      (source_local source_local' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent
      source_commands :
    watched_slot = acs_slot_at conductor_config watched_slot_no ->
    (forall scheduled_slot_no,
      In scheduled_slot_no
        (acs_scheduled_slots (cls_conductor source_local)) ->
      slot_number (acs_slot_at conductor_config scheduled_slot_no) =
      scheduled_slot_no) ->
    scheduled_prefix_reaches_slot watched_slot_no
      (acs_scheduled_slots (cls_conductor source_local)) ->
    watched_slot_no <= slot_number fired ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local) target ->
    @cadence_honest_timer_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerOpenSlot fired) source_local =
      (source_outputs, source_local', source_sent, source_commands) ->
    run_honest_input me (MInputOpenSlot watched_slot) target =
      (target_outputs, target', target_sent) ->
    project_cadence_sent watched_slot source_sent =
      mcp_sent_for_slot watched_slot target_sent /\
    project_cadence_timer_commands watched_slot source_commands =
      run_honest_input_timer_commands
        me (MInputOpenSlot watched_slot) target /\
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target' /\
    (forall pv,
      In (MOutputFinalized pv) target_outputs ->
      In (COutputChorus (MOutputFinalized pv)) source_outputs) /\
    (forall opened,
      In (MOutputOpened opened) target_outputs ->
      opened = watched_slot /\
      In (COutputChorus (MOutputOpened watched_slot)) source_outputs) /\
    (forall s mb,
      In (MOutputMvbaPropose s mb) target_outputs ->
      In (COutputChorus (MOutputMvbaPropose s mb)) source_outputs).
  Proof.
    intros Hwatched Hnumbers Hreaches Hwithin Hprojects Hsource Htarget.
    cbn [cadence_honest_timer_handler] in Hsource.
    destruct
      (run_open_scheduled_prefix
         me (slot_number fired)
         (acs_scheduled_slots (cls_conductor source_local))
         (cls_chorus source_local))
      as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hopen.
    destruct
      (cadence_finish_chorus_step
         (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
         validators conductor_config acs_decision_delay
         me now mcp_outputs chorus'
         (cls_conductor source_local) (cls_acs source_local))
      as [[[finished_outputs finished_state] routed_sent] routed_commands]
      eqn:Hfinish.
    fold
      (run_open_scheduled_prefix
         me (slot_number fired)
         (acs_scheduled_slots (cls_conductor source_local))
         (cls_chorus source_local)) in Hsource.
    rewrite Hopen, Hfinish in Hsource.
    inversion Hsource;
      subst source_outputs source_local' source_sent source_commands;
      clear Hsource.
    destruct
      (cadence_open_scheduled_prefix_projects_watched_open
         me (acs_scheduled_slots (cls_conductor source_local))
         (prefix_limit:=slot_number fired)
         (watched_slot_no:=watched_slot_no)
         Hwatched Hnumbers Hreaches Hwithin Hprojects Hopen Htarget)
      as [Hsent
            [Hcommands
              [Hstate [Houtputs Hopened_outputs]]]].
    destruct (cadence_finish_chorus_step_projects Hfinish)
      as [Hchorus [Hrouted_sent [Hrouted_commands _Houtput]]].
    split.
    {
      rewrite project_cadence_sent_app, project_wrap_mcp_sent.
      rewrite Hrouted_sent, app_nil_r.
      rewrite <- Hsent.
      symmetry.
      apply mcp_sent_for_slot_idempotent.
    }
    split.
    {
      rewrite project_cadence_timer_commands_app.
      rewrite project_wrap_mcp_timer_commands.
      rewrite Hrouted_commands, app_nil_r.
      exact Hcommands.
    }
    {
      split.
      {
        rewrite Hchorus.
        exact Hstate.
      }
      {
        split.
        {
          intros pv Hin.
          apply _Houtput.
          apply Houtputs.
          exact Hin.
        }
        split.
        {
          intros opened Hin.
          destruct (Hopened_outputs opened Hin)
            as [Hopened Hsource_opened].
          split.
          {
            exact Hopened.
          }
          {
            apply _Houtput.
            exact Hsource_opened.
          }
        }
        {
          intros s mb Hin.
          exfalso.
          eapply projection_honest_open_input_no_mvba_propose.
          {
            exact Htarget.
          }
          {
            exact Hin.
          }
        }
      }
    }
  Qed.

  Lemma cadence_honest_net_full_projects
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (source_local source_local' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent source_commands :
    mcp_message_slot msg = watched_slot ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local) target ->
    @cadence_honest_net_handler_full
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock try_fast_commit_certificate
      try_fallback_metablock conductor_config acs_decision_delay
      now me src (CMsgChorus msg) source_local =
      (source_outputs, source_local', source_sent, source_commands) ->
    run_honest_net now me src msg target =
      (target_outputs, target', target_sent) ->
    project_cadence_sent watched_slot source_sent =
      mcp_sent_for_slot watched_slot target_sent /\
    project_cadence_timer_commands watched_slot source_commands = [] /\
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target' /\
    (forall pv,
      In (MOutputFinalized pv) target_outputs ->
      In (COutputChorus (MOutputFinalized pv)) source_outputs) /\
    (forall s,
      In (MOutputOpened s) target_outputs ->
      s = watched_slot /\
      In (COutputChorus (MOutputOpened watched_slot)) source_outputs) /\
    (forall s mb,
      In (MOutputMvbaPropose s mb) target_outputs ->
      In (COutputChorus (MOutputMvbaPropose s mb)) source_outputs).
  Proof.
    intros Hslot Hprojects Hsource Htarget.
    unfold cadence_honest_net_handler_full in Hsource.
    fold (run_honest_net now me src msg (cls_chorus source_local)) in Hsource.
    destruct (run_honest_net now me src msg (cls_chorus source_local))
      as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
    destruct
      (cadence_finish_chorus_step
         (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
         validators conductor_config acs_decision_delay
         me now mcp_outputs chorus'
         (cls_conductor source_local) (cls_acs source_local))
      as [[[finished_outputs finished_state] routed_sent] routed_commands]
      eqn:Hfinish.
    inversion Hsource;
      subst source_outputs source_local' source_sent source_commands;
      clear Hsource.
    destruct
      (cadence_honest_net_message_projects
         now me src msg Hslot Hprojects Hmcp Htarget)
      as [Houtputs [Hsent Hstate]].
    destruct (cadence_finish_chorus_step_projects Hfinish)
      as [Hchorus [Hrouted_sent [Hrouted_commands Houtput_in]]].
    split.
    - rewrite project_cadence_sent_app, project_wrap_mcp_sent.
      rewrite Hrouted_sent, app_nil_r, Hsent.
      reflexivity.
    - split; [exact Hrouted_commands |].
      split.
      + rewrite Hchorus.
        exact Hstate.
      + split.
        {
          intros pv Hin.
          apply Houtput_in.
          unfold cadence_mcp_outputs_project in Houtputs.
          apply projection_outputs_without_logs_finalized_inv.
          rewrite Houtputs.
          apply projection_outputs_without_logs_preserves_finalized.
          exact Hin.
        }
        split.
        {
          intros s Hin.
          exfalso.
          eapply
            (@honest_net_handler_no_opened_output
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _ _ _ _ _ _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
               sign_entry sign_fallback_entry sign_fallback_slot
               sign_commit_entries valid_chunk_message valid_vote_message
               valid_fast_metablock valid_commit_vote
               valid_fast_commit_certificate valid_fallback_vote
               valid_mvba_input try_fast_metablock
               try_fast_commit_certificate try_fallback_metablock
               now me src msg target target'
               target_outputs target_sent s Htarget).
          exact Hin.
        }
        {
          intros s mb Hin.
          apply Houtput_in.
          unfold cadence_mcp_outputs_project in Houtputs.
          apply projection_outputs_without_logs_mvba_propose_inv.
          rewrite Houtputs.
          apply projection_outputs_without_logs_preserves_mvba_propose.
          exact Hin.
        }
  Qed.

  Lemma cadence_honest_net_acs_full_stutters
      (now : LocalTime) (me src : Validator)
      (acs_msg : @CadenceAcsMessage Validator)
      (source_local source_local' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target : McpLocalStateT)
      source_outputs source_sent source_commands :
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local) target ->
    @cadence_honest_net_handler_full
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock try_fast_commit_certificate
      try_fallback_metablock conductor_config acs_decision_delay
      now me src (CMsgAcs acs_msg) source_local =
      (source_outputs, source_local', source_sent, source_commands) ->
    project_cadence_sent watched_slot source_sent = [] /\
    project_cadence_timer_commands watched_slot source_commands = [] /\
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target.
  Proof.
    intros Hprojects Hsource.
    unfold cadence_honest_net_handler_full in Hsource.
    destruct
      (cadence_acs_handle_message
         validators me src acs_msg (cls_acs source_local))
      as [[acs_outputs acs'] acs_sent] eqn:Hacs.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs
         (cls_chorus source_local) (cls_conductor source_local) acs')
      as [[finished_outputs finished_state] finished_commands] eqn:Hfinish.
    inversion Hsource;
      subst source_outputs source_local' source_sent source_commands;
      clear Hsource.
    destruct
      (cadence_finish_acs_step_stutters
         now acs_outputs
         (cls_chorus source_local) (cls_conductor source_local) acs'
         Hfinish)
      as [Hchorus Hcommands].
    split.
    {
      exact (project_wrap_acs_sent acs_sent).
    }
    split.
    {
      exact Hcommands.
    }
    {
      rewrite Hchorus.
      exact Hprojects.
    }
  Qed.

  Lemma cadence_packet_projects_body
      (source : @timed_packet SourceTimedParams)
      (target : @timed_packet TargetTimedParams) :
    cadence_packet_projects source target ->
    project_cadence_packet_body watched_slot source =
      Some (tp_dst target, tp_body target).
  Proof.
    intros
      [Hsender [Hsrc [Hdst [Hsent_at [Hbody Hwatched]]]]].
    unfold project_cadence_packet_body.
    rewrite Hbody.
    simpl.
    rewrite Hwatched.
    rewrite <- Hdst.
    reflexivity.
  Qed.

  Lemma cadence_packet_queue_projects_target_watched_source
      (source_queue : list (@timed_packet SourceTimedParams))
      (target_queue : list (@timed_packet TargetTimedParams))
      (target : @timed_packet TargetTimedParams) :
    cadence_packet_queue_projects (watched_slot:=watched_slot)
      source_queue target_queue ->
    In target target_queue ->
    mcp_message_for_slot watched_slot (tp_body target) = true ->
    exists source,
      In source source_queue /\
      cadence_packet_projects source target.
  Proof.
    intros Hprojects.
    induction Hprojects as
      [
      | source_head source_rest target_rest
          Hsource_unprojected Hrest IH
      | target_head source_rest target_rest
          Htarget_unwatched Hrest IH
      | source_head target_head source_rest target_rest
          Hhead Hrest IH ];
      intros Hin Htarget_watched.
    {
      contradiction.
    }
    {
      destruct (IH Hin Htarget_watched)
        as [source [Hin_source Hsource_projects]].
      exists source.
      split.
      {
        simpl.
        right.
        exact Hin_source.
      }
      {
        exact Hsource_projects.
      }
    }
    {
      simpl in Hin.
      destruct Hin as [Heq | Hin].
      {
        subst target_head.
        assert (false = true).
        {
          exact
            (eq_trans
               (eq_sym Htarget_unwatched)
               Htarget_watched).
        }
        discriminate.
      }
      {
        exact (IH Hin Htarget_watched).
      }
    }
    {
      simpl in Hin.
      destruct Hin as [Heq | Hin].
      {
        subst target_head.
        exists source_head.
        split.
        {
          simpl.
          left.
          reflexivity.
        }
        {
          exact Hhead.
        }
      }
      {
        destruct (IH Hin Htarget_watched)
          as [source [Hin_source Hsource_projects]].
        exists source.
        split.
        {
          simpl.
          right.
          exact Hin_source.
        }
        {
          exact Hsource_projects.
        }
      }
    }
  Qed.

  Lemma cadence_packet_queue_projects_remove_unprojected
      (source_prefix source_suffix : list (@timed_packet SourceTimedParams))
      (source : @timed_packet SourceTimedParams)
      (target : list (@timed_packet TargetTimedParams)) :
    cadence_packet_queue_projects (watched_slot:=watched_slot)
      (source_prefix ++ source :: source_suffix) target ->
    project_cadence_packet_body watched_slot source = None ->
    cadence_packet_queue_projects (watched_slot:=watched_slot)
      (source_prefix ++ source_suffix) target.
  Proof.
    revert target.
    induction source_prefix as [|source_head source_prefix IH];
      intros target Hprojects Hunprojected.
    {
      simpl in Hprojects |- *.
      remember (source :: source_suffix) as source_queue eqn:Hsource_queue.
      induction Hprojects.
      {
        discriminate Hsource_queue.
      }
      {
        inversion Hsource_queue; subst.
        exact Hprojects.
      }
      {
        eapply CadencePacketQueueProjectsSkipTarget.
        { exact H. }
        { apply IHHprojects.
          exact Hsource_queue. }
      }
      {
        inversion Hsource_queue; subst.
        pose proof (cadence_packet_projects_body H) as Hbody.
        congruence.
      }
    }
    {
      simpl in Hprojects |- *.
      remember
        (source_head :: source_prefix ++ source :: source_suffix)
        as source_queue eqn:Hsource_queue.
      induction Hprojects.
      {
        discriminate Hsource_queue.
      }
      {
        inversion Hsource_queue; subst.
        eapply CadencePacketQueueProjectsSkip.
        { exact H. }
        { eapply IH; eassumption. }
      }
      {
        eapply CadencePacketQueueProjectsSkipTarget.
        { exact H. }
        { apply IHHprojects.
          exact Hsource_queue. }
      }
      {
        inversion Hsource_queue; subst.
        eapply CadencePacketQueueProjectsKeep.
        { exact H. }
        { eapply IH; eassumption. }
      }
    }
  Qed.

  Lemma cadence_packet_queue_projects_extract_projected
      (source_prefix source_suffix : list (@timed_packet SourceTimedParams))
      (source : @timed_packet SourceTimedParams)
      (target_queue : list (@timed_packet TargetTimedParams))
      (dst : Validator) (msg : McpMessageT) :
    cadence_packet_queue_projects (watched_slot:=watched_slot)
      (source_prefix ++ source :: source_suffix) target_queue ->
    project_cadence_packet_body watched_slot source = Some (dst, msg) ->
    exists target_prefix target target_suffix,
      target_queue = target_prefix ++ target :: target_suffix /\
      cadence_packet_projects source target /\
      cadence_packet_queue_projects (watched_slot:=watched_slot)
        (source_prefix ++ source_suffix) (target_prefix ++ target_suffix).
  Proof.
    revert target_queue.
    induction source_prefix as [|source_head source_prefix IH];
      intros target_queue Hprojects Hprojected.
    {
      simpl in Hprojects |- *.
      remember (source :: source_suffix) as source_queue eqn:Hsource_queue.
      induction Hprojects.
      {
        discriminate Hsource_queue.
      }
      {
        inversion Hsource_queue; subst.
        congruence.
      }
      {
        destruct (IHHprojects Hsource_queue)
          as [target_prefix [target' [target_suffix
              [Hqueue [Hpacket Hrest]]]]].
        exists (target :: target_prefix), target', target_suffix.
        split.
        { simpl. rewrite Hqueue. reflexivity. }
        split.
        { exact Hpacket. }
        { simpl.
          eapply CadencePacketQueueProjectsSkipTarget.
          { exact H. }
          { exact Hrest. } }
      }
      {
        inversion Hsource_queue; subst.
        exists [], target, target_rest.
        simpl.
        split.
        { reflexivity. }
        split; assumption.
      }
    }
    {
      simpl in Hprojects |- *.
      remember
        (source_head :: source_prefix ++ source :: source_suffix)
        as source_queue eqn:Hsource_queue.
      induction Hprojects.
      {
        discriminate Hsource_queue.
      }
      {
        inversion Hsource_queue; subst.
        destruct (IH _ Hprojects Hprojected)
          as [target_prefix [target' [target_suffix
              [Hqueue [Hpacket Hrest]]]]].
        exists target_prefix, target', target_suffix.
        split.
        { exact Hqueue. }
        split.
        { exact Hpacket. }
        { simpl.
          eapply CadencePacketQueueProjectsSkip.
          { exact H. }
          { exact Hrest. } }
      }
      {
        destruct (IHHprojects Hsource_queue)
          as [target_prefix [target' [target_suffix
              [Hqueue [Hpacket Hrest]]]]].
        exists (target :: target_prefix), target', target_suffix.
        split.
        { simpl. rewrite Hqueue. reflexivity. }
        split.
        { exact Hpacket. }
        { simpl.
          eapply CadencePacketQueueProjectsSkipTarget.
          { exact H. }
          { exact Hrest. } }
      }
      {
        inversion Hsource_queue; subst.
        destruct (IH _ Hprojects Hprojected)
          as [target_prefix [target' [target_suffix
              [Hqueue [Hpacket Hrest]]]]].
        exists (target :: target_prefix), target', target_suffix.
        split.
        { simpl. rewrite Hqueue. reflexivity. }
        split.
        { exact Hpacket. }
        { simpl.
          eapply CadencePacketQueueProjectsKeep.
          { exact H. }
          { exact Hrest. } }
      }
    }
  Qed.

  Lemma project_cadence_packets_tag_packets_from
      (now next next' : nat) (sender : Validator)
      (sent : list (Validator * CadenceMessageT))
      (packets : list (@timed_packet SourceTimedParams)) :
    @tag_packets_from SourceTimedParams now next sender sent =
      (packets, next') ->
    project_cadence_packets watched_slot packets =
      project_cadence_sent watched_slot sent.
  Proof.
    revert next next' packets.
    induction sent as [|[dst msg] rest IH];
      intros next next' packets Htag.
    {
      simpl in Htag.
      inversion Htag.
      reflexivity.
    }
    {
      simpl in Htag.
      destruct
        (@tag_packets_from SourceTimedParams now (S next) sender rest)
        as [rest_packets rest_next] eqn:Hrest.
      inversion Htag; subst packets next'; clear Htag.
      simpl.
      unfold project_cadence_packet_body, project_cadence_sent_item.
      simpl.
      rewrite (IH _ _ _ Hrest).
      destruct msg as [chorus_msg | acs_msg].
      { destruct (mcp_message_for_slot watched_slot chorus_msg); reflexivity. }
      { reflexivity. }
    }
  Qed.

  Lemma cadence_byzantine_replay_actions_cons_here
      (ev : SourceEventT) (rest : list SourceEventT) (v : Validator) :
    cadence_event_handler_node ev = Some v ->
    node_is_honest v = false ->
    cadence_byzantine_replay_actions watched_slot v (ev :: rest) =
      cadence_event_replay_action watched_slot ev ::
      cadence_byzantine_replay_actions watched_slot v rest.
  Proof.
    intros Hreceiver Hbyzantine.
    simpl [cadence_byzantine_replay_actions].
    rewrite Hreceiver.
    rewrite bool_decide_eq_true_2.
    { reflexivity. }
    { split; [reflexivity | exact Hbyzantine]. }
  Qed.

  Lemma cadence_byzantine_replay_actions_cons_not_here
      (ev : SourceEventT) (rest : list SourceEventT) (v : Validator) :
    cadence_event_handler_node ev <> Some v ->
    cadence_byzantine_replay_actions watched_slot v (ev :: rest) =
      cadence_byzantine_replay_actions watched_slot v rest.
  Proof.
    intros Hnot_receiver.
    simpl [cadence_byzantine_replay_actions].
    destruct (cadence_event_handler_node ev) as [receiver |] eqn:Hreceiver.
    {
      rewrite bool_decide_eq_false_2.
      { reflexivity. }
      { intros [Heq _].
        subst receiver.
        apply Hnot_receiver.
        reflexivity. }
    }
    {
      reflexivity.
    }
  Qed.

  Lemma cadence_byzantine_replay_actions_cons_honest
      (ev : SourceEventT) (rest : list SourceEventT) (v : Validator) :
    node_is_honest v = true ->
    cadence_byzantine_replay_actions watched_slot v (ev :: rest) =
      cadence_byzantine_replay_actions watched_slot v rest.
  Proof.
    intros Hhonest.
    simpl [cadence_byzantine_replay_actions].
    destruct (cadence_event_handler_node ev) as [receiver |] eqn:Hreceiver.
    {
      rewrite bool_decide_eq_false_2.
      { reflexivity. }
      { intros [Heq Hfalse].
        subst receiver.
        congruence. }
    }
    {
      reflexivity.
    }
  Qed.

  Lemma cadence_node_state_projects_advance_other
      (ev : SourceEventT) (rest : list SourceEventT) (v : Validator)
      (source : @NodeState SourceTimedParams)
      (target : @NodeState TargetTimedParams) :
    cadence_event_handler_node ev <> Some v ->
    cadence_node_state_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (ev :: rest) v source target ->
    cadence_node_state_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) rest v source target.
  Proof.
    intros Hnot_receiver Hprojects.
    destruct Hprojects as
      [source_honest target_honest Hhonest Hstate |
       source_byzantine Hbyzantine].
    {
      eapply CadenceHonestNodeStateProjects.
      { exact Hhonest. }
      { exact Hstate. }
    }
    {
      rewrite
        (cadence_byzantine_replay_actions_cons_not_here
           (v:=v) ev rest Hnot_receiver).
      eapply CadenceByzantineNodeStateProjects.
      exact Hbyzantine.
    }
  Qed.

  Lemma cadence_timer_projects_owner
      (source : @scheduled_timer SourceTimedParams)
      (target : @scheduled_timer TargetTimedParams) :
    cadence_timer_projects source target ->
    st_owner target = st_owner source.
  Proof.
    intros [Howner _].
    exact Howner.
  Qed.

  Lemma cadence_timer_projects_for_chorus_timer
      (source : @scheduled_timer SourceTimedParams) (tm : @McpTimer Validator) :
    st_timer source = CTimerChorus tm ->
    mcp_timer_for_slot watched_slot tm = true ->
    cadence_timer_projects source
      (@mkScheduledTimer TargetTimedParams
         (st_owner source) (st_deadline source) tm).
  Proof.
    intros Htimer Hwatched.
    unfold cadence_timer_projects.
    simpl.
    repeat split; try reflexivity.
    exists tm.
    repeat split; assumption.
  Qed.

  Lemma cadence_timer_queue_projects_remove_unprojectable
      (source_prefix source_suffix :
        list (@scheduled_timer SourceTimedParams))
      (source : @scheduled_timer SourceTimedParams)
      (target : list (@scheduled_timer TargetTimedParams)) :
    cadence_timer_queue_projects (watched_slot:=watched_slot)
      (source_prefix ++ source :: source_suffix) target ->
    (forall target_timer : @scheduled_timer TargetTimedParams,
      ~ cadence_timer_projects source target_timer) ->
    cadence_timer_queue_projects (watched_slot:=watched_slot)
      (source_prefix ++ source_suffix) target.
  Proof.
    revert target.
    induction source_prefix as [|source_head source_prefix IH];
      intros target Hprojects Hunprojectable.
    {
      simpl in Hprojects |- *.
      remember (source :: source_suffix) as source_queue eqn:Hsource_queue.
      induction Hprojects.
      {
        discriminate Hsource_queue.
      }
      {
        inversion Hsource_queue; subst.
        exact Hprojects.
      }
      {
        inversion Hsource_queue; subst.
        exact Hprojects.
      }
      {
        eapply CadenceTimerQueueProjectsSkipTarget.
        { exact H. }
        { apply IHHprojects.
          exact Hsource_queue. }
      }
      {
        eapply CadenceTimerQueueProjectsSkipByzantineTarget.
        { exact H. }
        { apply IHHprojects.
          exact Hsource_queue. }
      }
      {
        inversion Hsource_queue; subst.
        exact (False_rect _ (Hunprojectable target H)).
      }
    }
    {
      simpl in Hprojects |- *.
      remember
        (source_head :: source_prefix ++ source :: source_suffix)
        as source_queue eqn:Hsource_queue.
      induction Hprojects.
      {
        discriminate Hsource_queue.
      }
      {
        inversion Hsource_queue; subst.
        eapply CadenceTimerQueueProjectsSkip.
        { exact H. }
        { eapply IH; eassumption. }
      }
      {
        inversion Hsource_queue; subst.
        eapply CadenceTimerQueueProjectsSkipByzantineSource.
        { exact H. }
        { eapply IH; eassumption. }
      }
      {
        eapply CadenceTimerQueueProjectsSkipTarget.
        { exact H. }
        { apply IHHprojects.
          exact Hsource_queue. }
      }
      {
        eapply CadenceTimerQueueProjectsSkipByzantineTarget.
        { exact H. }
        { apply IHHprojects.
          exact Hsource_queue. }
      }
      {
        inversion Hsource_queue; subst.
        eapply CadenceTimerQueueProjectsKeep.
        { exact H. }
        { eapply IH; eassumption. }
      }
    }
  Qed.

  Lemma cadence_timer_queue_projects_remove_byzantine
      (source_prefix source_suffix :
        list (@scheduled_timer SourceTimedParams))
      (source : @scheduled_timer SourceTimedParams)
      (target : list (@scheduled_timer TargetTimedParams)) :
    cadence_timer_queue_projects (watched_slot:=watched_slot)
      (source_prefix ++ source :: source_suffix) target ->
    node_is_honest (st_owner source) = false ->
    cadence_timer_queue_projects (watched_slot:=watched_slot)
      (source_prefix ++ source_suffix) target.
  Proof.
    revert target.
    induction source_prefix as [|source_head source_prefix IH];
      intros target Hprojects Hbyzantine.
    {
      simpl in Hprojects |- *.
      remember (source :: source_suffix) as source_queue eqn:Hsource_queue.
      induction Hprojects.
      {
        discriminate Hsource_queue.
      }
      {
        inversion Hsource_queue; subst.
        exact Hprojects.
      }
      {
        inversion Hsource_queue; subst.
        exact Hprojects.
      }
      {
        eapply CadenceTimerQueueProjectsSkipTarget.
        { exact H. }
        { apply IHHprojects.
          exact Hsource_queue. }
      }
      {
        eapply CadenceTimerQueueProjectsSkipByzantineTarget.
        { exact H. }
        { apply IHHprojects.
          exact Hsource_queue. }
      }
      {
        inversion Hsource_queue; subst.
        eapply CadenceTimerQueueProjectsSkipByzantineTarget.
        { pose proof (cadence_timer_projects_owner H) as Howner.
          exact (eq_trans (f_equal node_is_honest Howner) Hbyzantine). }
        { exact Hprojects. }
      }
    }
    {
      simpl in Hprojects |- *.
      remember
        (source_head :: source_prefix ++ source :: source_suffix)
        as source_queue eqn:Hsource_queue.
      induction Hprojects.
      {
        discriminate Hsource_queue.
      }
      {
        inversion Hsource_queue; subst.
        eapply CadenceTimerQueueProjectsSkip.
        { exact H. }
        { eapply IH; eassumption. }
      }
      {
        inversion Hsource_queue; subst.
        eapply CadenceTimerQueueProjectsSkipByzantineSource.
        { exact H. }
        { eapply IH; eassumption. }
      }
      {
        eapply CadenceTimerQueueProjectsSkipTarget.
        { exact H. }
        { apply IHHprojects.
          exact Hsource_queue. }
      }
      {
        eapply CadenceTimerQueueProjectsSkipByzantineTarget.
        { exact H. }
        { apply IHHprojects.
          exact Hsource_queue. }
      }
      {
        inversion Hsource_queue; subst.
        eapply CadenceTimerQueueProjectsKeep.
        { exact H. }
        { eapply IH; eassumption. }
      }
    }
  Qed.

  Lemma cadence_timer_queue_projects_extract_watched_timer
      (source_prefix source_suffix :
        list (@scheduled_timer SourceTimedParams))
      (source : @scheduled_timer SourceTimedParams)
      (target_queue : list (@scheduled_timer TargetTimedParams))
      (tm : @McpTimer Validator) :
    cadence_timer_queue_projects (watched_slot:=watched_slot)
      (source_prefix ++ source :: source_suffix) target_queue ->
    st_timer source = CTimerChorus tm ->
    mcp_timer_for_slot watched_slot tm = true ->
    node_is_honest (st_owner source) = true ->
    exists target_prefix target target_suffix,
      target_queue = target_prefix ++ target :: target_suffix /\
      cadence_timer_projects source target /\
      cadence_timer_queue_projects (watched_slot:=watched_slot)
        (source_prefix ++ source_suffix) (target_prefix ++ target_suffix).
  Proof.
    revert target_queue.
    induction source_prefix as [|source_head source_prefix IH];
      intros target_queue Hprojects Htimer Hwatched Hhonest.
    {
      simpl in Hprojects |- *.
      remember (source :: source_suffix) as source_queue eqn:Hsource_queue.
      induction Hprojects.
      {
        discriminate Hsource_queue.
      }
      {
        inversion Hsource_queue; subst.
        exfalso.
        apply (H
          (@mkScheduledTimer TargetTimedParams
             (st_owner source) (st_deadline source) tm)).
        eapply cadence_timer_projects_for_chorus_timer; eassumption.
      }
      {
        inversion Hsource_queue; subst.
        pose proof (eq_trans (eq_sym Hhonest) H) as Hfalse.
        discriminate Hfalse.
      }
      {
        destruct (IHHprojects Hsource_queue)
          as [target_prefix [target' [target_suffix
              [Hqueue [Htarget Hrest]]]]].
        exists (target :: target_prefix), target', target_suffix.
        split.
        { simpl. rewrite Hqueue. reflexivity. }
        split.
        { exact Htarget. }
        { simpl.
          eapply CadenceTimerQueueProjectsSkipTarget.
          { exact H. }
          { exact Hrest. } }
      }
      {
        destruct (IHHprojects Hsource_queue)
          as [target_prefix [target' [target_suffix
              [Hqueue [Htarget Hrest]]]]].
        exists (target :: target_prefix), target', target_suffix.
        split.
        { simpl. rewrite Hqueue. reflexivity. }
        split.
        { exact Htarget. }
        { simpl.
          eapply CadenceTimerQueueProjectsSkipByzantineTarget.
          { exact H. }
          { exact Hrest. } }
      }
      {
        inversion Hsource_queue; subst.
        exists [], target, target_rest.
        simpl.
        split.
        { reflexivity. }
        split; assumption.
      }
    }
    {
      simpl in Hprojects |- *.
      remember
        (source_head :: source_prefix ++ source :: source_suffix)
        as source_queue eqn:Hsource_queue.
      induction Hprojects.
      {
        discriminate Hsource_queue.
      }
      {
        inversion Hsource_queue; subst.
        destruct (IH _ Hprojects Htimer Hwatched Hhonest)
          as [target_prefix [target' [target_suffix
              [Hqueue [Htarget Hrest]]]]].
        exists target_prefix, target', target_suffix.
        split.
        { exact Hqueue. }
        split.
        { exact Htarget. }
        { simpl.
          eapply CadenceTimerQueueProjectsSkip.
          { exact H. }
          { exact Hrest. } }
      }
      {
        inversion Hsource_queue; subst.
        destruct (IH _ Hprojects Htimer Hwatched Hhonest)
          as [target_prefix [target' [target_suffix
              [Hqueue [Htarget Hrest]]]]].
        exists target_prefix, target', target_suffix.
        split.
        { exact Hqueue. }
        split.
        { exact Htarget. }
        { simpl.
          eapply CadenceTimerQueueProjectsSkipByzantineSource.
          { exact H. }
          { exact Hrest. } }
      }
      {
        destruct (IHHprojects Hsource_queue)
          as [target_prefix [target' [target_suffix
              [Hqueue [Htarget Hrest]]]]].
        exists (target :: target_prefix), target', target_suffix.
        split.
        { simpl. rewrite Hqueue. reflexivity. }
        split.
        { exact Htarget. }
        { simpl.
          eapply CadenceTimerQueueProjectsSkipTarget.
          { exact H. }
          { exact Hrest. } }
      }
      {
        destruct (IHHprojects Hsource_queue)
          as [target_prefix [target' [target_suffix
              [Hqueue [Htarget Hrest]]]]].
        exists (target :: target_prefix), target', target_suffix.
        split.
        { simpl. rewrite Hqueue. reflexivity. }
        split.
        { exact Htarget. }
        { simpl.
          eapply CadenceTimerQueueProjectsSkipByzantineTarget.
          { exact H. }
          { exact Hrest. } }
      }
      {
        inversion Hsource_queue; subst.
        destruct (IH _ Hprojects Htimer Hwatched Hhonest)
          as [target_prefix [target' [target_suffix
              [Hqueue [Htarget Hrest]]]]].
        exists (target :: target_prefix), target', target_suffix.
        split.
        { simpl. rewrite Hqueue. reflexivity. }
        split.
        { exact Htarget. }
        { simpl.
          eapply CadenceTimerQueueProjectsKeep.
          { exact H. }
          { exact Hrest. } }
      }
    }
  Qed.

  Lemma cadence_states_projects_update_both
      (ev : SourceEventT) (rest : list SourceEventT) (h : Validator)
      (source_states : Validator -> @NodeState SourceTimedParams)
      (target_states : Validator -> @NodeState TargetTimedParams)
      (source' : @NodeState SourceTimedParams)
      (target' : @NodeState TargetTimedParams) :
    cadence_event_handler_node ev = Some h ->
    (forall v,
      cadence_node_state_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) (ev :: rest) v
        (source_states v) (target_states v)) ->
    cadence_node_state_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) rest h source' target' ->
    forall v,
      cadence_node_state_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest v
        (@update_node_state SourceTimedParams source_states h source' v)
        (@update_node_state TargetTimedParams target_states h target' v).
  Proof.
    intros Hhandler Hstates Hhandled v.
    destruct (decide (v = h)) as [Heq | Hneq].
    {
      subst v.
      rewrite !update_node_state_eq.
      exact Hhandled.
    }
    {
      rewrite !update_node_state_neq by exact Hneq.
      eapply cadence_node_state_projects_advance_other.
      {
        intros Hhere.
        rewrite Hhandler in Hhere.
        inversion Hhere.
        apply Hneq.
        symmetry.
        exact H0.
      }
      exact (Hstates v).
    }
  Qed.

  Lemma cadence_states_projects_update_source
      (ev : SourceEventT) (rest : list SourceEventT) (h : Validator)
      (source_states : Validator -> @NodeState SourceTimedParams)
      (target_states : Validator -> @NodeState TargetTimedParams)
      (source' : @NodeState SourceTimedParams) :
    cadence_event_handler_node ev = Some h ->
    (forall v,
      cadence_node_state_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) (ev :: rest) v
        (source_states v) (target_states v)) ->
    cadence_node_state_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) rest h source' (target_states h) ->
    forall v,
      cadence_node_state_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest v
        (@update_node_state SourceTimedParams source_states h source' v)
        (target_states v).
  Proof.
    intros Hhandler Hstates Hhandled v.
    destruct (decide (v = h)) as [Heq | Hneq].
    {
      subst v.
      rewrite update_node_state_eq.
      exact Hhandled.
    }
    {
      rewrite update_node_state_neq by exact Hneq.
      eapply cadence_node_state_projects_advance_other.
      {
        intros Hhere.
        rewrite Hhandler in Hhere.
        inversion Hhere.
        apply Hneq.
        symmetry.
        exact H0.
      }
      exact (Hstates v).
    }
  Qed.

  Definition cadence_event_finalizations_project
      (source : SourceEventT)
      (target : @timed_event TargetTimedParams) : Prop :=
    forall v pv,
      @event_outputs TargetTimedParams
        v (MOutputFinalized pv) target ->
      @event_outputs SourceTimedParams
        v (COutputChorus (MOutputFinalized pv)) source.

  (**
    An honest opening in the projected execution is exactly the watched
    opening performed by the composed handler in the paired source event.
    This rules out artifacts in which the ghost projection opens an unrelated
    slot through the generic external-input transition.
  *)
  Definition cadence_event_openings_project
      (source : SourceEventT)
      (target : @timed_event TargetTimedParams) : Prop :=
    forall v s,
      node_is_honest v = true ->
      @event_outputs TargetTimedParams v (MOutputOpened s) target ->
      s = watched_slot /\
      @event_outputs SourceTimedParams
        v (COutputChorus (MOutputOpened watched_slot)) source.

  Lemma cadence_idle_event_openings_project
      (source : SourceEventT) (event_time : GlobalTime) :
    cadence_event_openings_project source
      {|
        te_time := event_time;
        te_kind := @TimedEventIdle TargetTimedParams;
      |}.
  Proof.
    intros v s _Hhonest Houtput.
    cbn [event_outputs] in Houtput.
    destruct Houtput.
  Qed.

  Definition cadence_event_observations_project
      (source : SourceEventT)
      (target : @timed_event TargetTimedParams) : Prop :=
    te_time source = te_time target /\
    cadence_event_finalizations_project source target /\
    cadence_event_openings_project source target.

  (**
    Delivery observations needed to transfer post-GST synchrony to the
    projected execution.  When the source delivers a watched packet to an
    honest destination, the paired target event delivers a packet with the
    same operational contents.  Packet identifiers may differ because the
    projection filters unrelated traffic.
  *)
  Definition cadence_event_deliveries_project
      (source : SourceEventT)
      (target : @timed_event TargetTimedParams) : Prop :=
    forall
      (source_packet : @timed_packet SourceTimedParams)
      (target_packet : @timed_packet TargetTimedParams),
      node_is_honest (tp_dst target_packet) = true ->
      delivered_in_event source_packet source ->
      cadence_packet_projects source_packet target_packet ->
      exists delivered_target,
        delivered_in_event delivered_target target /\
        same_packet_contents target_packet delivered_target.

  Lemma cadence_packet_projects_same_target_contents
      (source_packet : @timed_packet SourceTimedParams)
      (target_packet target_packet' : @timed_packet TargetTimedParams) :
    cadence_packet_projects source_packet target_packet ->
    cadence_packet_projects source_packet target_packet' ->
    same_packet_contents target_packet target_packet'.
  Proof.
    intros
      [Hsender [Hsrc [Hdst [Hsent_at [Hbody _Hwatched]]]]]
      [Hsender' [Hsrc' [Hdst' [Hsent_at' [Hbody' _Hwatched']]]]].
    unfold same_packet_contents.
    repeat split.
    {
      exact (eq_trans Hsender (eq_sym Hsender')).
    }
    {
      exact (eq_trans Hsrc (eq_sym Hsrc')).
    }
    {
      exact (eq_trans Hdst (eq_sym Hdst')).
    }
    {
      pose proof (eq_trans (eq_sym Hbody) Hbody') as Hmessages.
      injection Hmessages as Htarget_body.
      exact Htarget_body.
    }
    {
      exact (eq_trans Hsent_at (eq_sym Hsent_at')).
    }
  Qed.

  (**
    An honest timer callback for the watched Chorus instance remains a timer
    callback in the projected standalone execution.  Timers for other slots
    may legitimately project to idle steps and are therefore excluded by
    [mcp_timer_for_slot].
  *)
  Definition cadence_event_chorus_timer_projects
      (source : SourceEventT)
      (target : @timed_event TargetTimedParams) : Prop :=
    forall v tm,
      node_is_honest v = true ->
      mcp_timer_for_slot watched_slot tm = true ->
      @event_timer SourceTimedParams v (CTimerChorus tm) source ->
      @event_timer TargetTimedParams v tm target.

  (**
    Scheduling projects in the opposite direction needed by timer fairness:
    when an honest watched Chorus handler schedules [tm] in the projected
    execution, the paired composed event schedules [CTimerChorus tm] at the
    same local deadline.
  *)
  Definition cadence_event_chorus_schedule_projects
      (source : SourceEventT)
      (target : @timed_event TargetTimedParams) : Prop :=
    forall v deadline tm,
      node_is_honest v = true ->
      mcp_timer_for_slot watched_slot tm = true ->
      @event_schedules_timer TargetTimedParams
        v deadline tm target ->
      @event_schedules_timer SourceTimedParams
        v deadline (CTimerChorus tm) source.

  (**
    An honest MVBA proposal visible at the standalone Chorus boundary is the
    wrapped proposal emitted by the paired executable Cadence step.
  *)
  Definition cadence_event_mvba_proposals_project
      (source : SourceEventT)
      (target : @timed_event TargetTimedParams) : Prop :=
    forall v s mb,
      node_is_honest v = true ->
      @event_outputs TargetTimedParams
        v (MOutputMvbaPropose s mb) target ->
      @event_outputs SourceTimedParams
        v (COutputChorus (MOutputMvbaPropose s mb)) source.

  (**
    Watched-slot MVBA callbacks correspond exactly across an honest executable
    Cadence step and its paired standalone Chorus step.  The Cadence-only
    local-clock argument is erased by the forward projection, while the reverse
    direction retains an existential witness for that argument.

    The reverse direction matters for transferring distributed-MVBA agreement:
    it rules out a projected Chorus callback that was not supplied to the
    executable Cadence node.
  *)
  Definition cadence_event_mvba_inputs_project
      (source : SourceEventT)
      (target : @timed_event TargetTimedParams) : Prop :=
    forall v mb cert,
      node_is_honest v = true ->
      ((exists now,
        @event_input SourceTimedParams
          v (CInputMvbaDecision now watched_slot mb cert) source) <->
       @event_input TargetTimedParams
         v (MInputMvbaDecision watched_slot mb cert) target).

  Lemma cadence_event_input_handler_node
      (ev : SourceEventT) (v : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert) :
    @event_input SourceTimedParams v inp ev ->
    cadence_event_handler_node ev = Some v.
  Proof.
    destruct ev as [event_time kind].
    destruct kind;
      cbn [event_input cadence_event_handler_node];
      try contradiction.
    intros [Hnode _].
    subst.
    reflexivity.
  Qed.

  Lemma cadence_timed_step_event_sent_packet_in_post_queue
      {params : TimedParams}
      (net net' : @timed_network params)
      (ev : @timed_event params)
      (p : @timed_packet params) :
    @timed_step params net net' ev ->
    In p (event_sent_packets ev) ->
    In p (tn_packets net').
  Proof.
    intros Hstep Hin.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs d sent
          new_packets next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hstarted Hhandler Hcommands Htag
      | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hstarted Hhandler Hcommands Htag
      | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hpackets
      | net0 event_time Htime ];
      autorewrite with timed_network_state;
      cbn [event_sent_packets] in Hin;
      try contradiction.
    {
      destruct
        (net_timer_commands
           (local_time (tp_dst delivered) event_time)
           (tp_dst delivered) (tp_src delivered) (tp_body delivered)
           (tn_state net0 (tp_dst delivered)));
        simpl in Hin.
      all: apply in_app_iff; left; exact Hin.
    }
    all: apply in_app_iff; left; exact Hin.
  Qed.

  Lemma cadence_timed_step_post_packet_at_event_was_sent
      {params : TimedParams}
      (net net' : @timed_network params)
      (ev : @timed_event params)
      (p : @timed_packet params) :
    packets_sent_by_time net ->
    @timed_step params net net' ev ->
    In p (tn_packets net') ->
    tp_sent_at p = te_time ev ->
    In p (event_sent_packets ev).
  Proof.
    intros Hsent_by_time Hstep Hin Hsent_at.
    destruct Hstep as
      [ net0 event_time pre post delivered outputs d sent
          new_packets next_id' Htime Hpackets Hstarted Hhandler Htag
      | net0 event_time h inp outputs d sent new_packets next_id'
          Htime Hstarted Hhandler Hcommands Htag
      | net0 event_time h inp outputs d sent timer_commands
          new_packets next_id' Htime Hstarted Hhandler Hcommands Htag
      | net0 event_time h outputs d sent timer_commands
          new_packets next_id' Htime Hnot_started Hhandler Htag
      | net0 event_time pre post scheduled outputs d sent timer_commands
          new_packets next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net0 event_time pre post dropped Htime Hpackets
      | net0 event_time Htime ];
      autorewrite with timed_network_state in Hin;
      cbn [te_time] in Hsent_at.
    {
      apply in_app_iff in Hin.
      destruct Hin as [Hin | Hin].
      {
        destruct
          (net_timer_commands
             (local_time (tp_dst delivered) event_time)
             (tp_dst delivered) (tp_src delivered) (tp_body delivered)
             (tn_state net0 (tp_dst delivered)));
          simpl;
          exact Hin.
      }
      {
        exfalso.
        assert (Hin_old : In p (tn_packets net0)).
        {
          rewrite Hpackets.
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
        }
        specialize (Hsent_by_time p Hin_old).
        lia.
      }
    }
    all:
      try (
        apply in_app_iff in Hin;
        destruct Hin as [Hin | Hin];
        [ exact Hin
        | exfalso;
          specialize (Hsent_by_time p Hin);
          lia ]).
    {
      exfalso.
      apply in_app_iff in Hin.
      destruct Hin as [Hin | Hin].
      {
        assert (Hin_old : In p (tn_packets net0)).
        {
          rewrite Hpackets.
          apply in_app_iff.
          left.
          exact Hin.
        }
        specialize (Hsent_by_time p Hin_old).
        lia.
      }
      {
        assert (Hin_old : In p (tn_packets net0)).
        {
          rewrite Hpackets.
          apply in_app_iff.
          right.
          simpl.
          right.
            exact Hin.
        }
        specialize (Hsent_by_time p Hin_old).
        lia.
      }
    }
    {
      exfalso.
      specialize (Hsent_by_time p Hin).
      lia.
    }
  Qed.

  (**
    Step-level witness retained for liveness transfer.  Besides pairing the
    two real timed steps, it records the actual initialized source prefix and
    the simulation invariant immediately before and after them.  The prefix
    makes the source-state witnesses usable for trace invariants; the remaining
    source suffix identifies the Byzantine replay cursor at each boundary.
  *)
  Definition cadence_timed_step_projects
      (source_event : SourceEventT)
      (target_event : @timed_event TargetTimedParams) : Prop :=
    exists prefix rest
        source_before source_after target_before target_after,
      source_trace = prefix ++ source_event :: rest /\
      @initialized_timed_execution
        SourceTimedParams prefix source_before /\
      @timed_step SourceTimedParams
        source_before source_after source_event /\
      @timed_step TargetTimedParams
        target_before target_after target_event /\
      cadence_network_projects
        (source_trace:=source_trace) (watched_slot:=watched_slot)
        (source_event :: rest) source_before target_before /\
      cadence_network_projects
        (source_trace:=source_trace) (watched_slot:=watched_slot)
        rest source_after target_after /\
      packets_sent_by_time source_before /\
      cadence_event_chorus_timer_projects source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.

  Lemma cadence_step_startup_not_started_before
      {params : TimedParams}
      (net net' : @timed_network params)
      (ev : @timed_event params) (v : @name params) :
    @timed_step params net net' ev ->
    @event_startup params v ev ->
    ~ In v (tn_started net).
  Proof.
    intros Hstep Hstartup.
    inversion Hstep; subst;
      cbn [event_startup] in Hstartup;
      try contradiction;
      try (destruct timer_commands; contradiction).
    destruct Hstartup.
    exact H0.
  Qed.

  Lemma cadence_step_startup_started_after
      {params : TimedParams}
      (net net' : @timed_network params)
      (ev : @timed_event params) (v : @name params) :
    @timed_step params net net' ev ->
    @event_startup params v ev ->
    In v (tn_started net').
  Proof.
    intros Hstep Hstartup.
    inversion Hstep; subst;
      cbn [event_startup] in Hstartup;
      try contradiction;
      try (destruct timer_commands; contradiction).
    destruct Hstartup.
    autorewrite with timed_network_state.
    simpl.
    left.
    reflexivity.
  Qed.

  Lemma cadence_projected_step_startup_iff
      (source_event : SourceEventT)
      (target_event : @timed_event TargetTimedParams) :
    cadence_timed_step_projects source_event target_event ->
    forall v,
      @event_startup TargetTimedParams v target_event <->
      @event_startup SourceTimedParams v source_event.
  Proof.
    intros
      (prefix & rest
       & source_before & source_after & target_before & target_after
       & _Htrace & _Hprefix & Hsource_step & Htarget_step
       & Hbefore & Hafter & _Htimer) v.
    assert
      (Hsource_started_before :
        tn_started source_before = tn_started target_before).
    {
      exact (cadence_projected_started Hbefore).
    }
    assert
      (Hsource_started_after :
        tn_started source_after = tn_started target_after).
    {
      exact (cadence_projected_started Hafter).
    }
    split.
    {
      intros Htarget_startup.
      assert (Htarget_not_started : ~ In v (tn_started target_before)).
      {
        exact
          (@cadence_step_startup_not_started_before
             TargetTimedParams target_before target_after target_event v
             Htarget_step Htarget_startup).
      }
      assert (Htarget_started : In v (tn_started target_after)).
      {
        exact
          (@cadence_step_startup_started_after
             TargetTimedParams target_before target_after target_event v
             Htarget_step Htarget_startup).
      }
      assert (Hsource_started : In v (tn_started source_after)).
      {
        rewrite Hsource_started_after.
        exact Htarget_started.
      }
      destruct
        (@timed_step_started_source
           SourceTimedParams
           source_before source_after source_event v
           Hsource_step Hsource_started)
        as [Hsource_old | Hsource_startup].
      {
        exfalso.
        apply Htarget_not_started.
        rewrite <- Hsource_started_before.
        exact Hsource_old.
      }
      {
        exact Hsource_startup.
      }
    }
    {
      intros Hsource_startup.
      assert (Hsource_not_started : ~ In v (tn_started source_before)).
      {
        exact
          (@cadence_step_startup_not_started_before
             SourceTimedParams source_before source_after source_event v
             Hsource_step Hsource_startup).
      }
      assert (Hsource_started : In v (tn_started source_after)).
      {
        exact
          (@cadence_step_startup_started_after
             SourceTimedParams source_before source_after source_event v
             Hsource_step Hsource_startup).
      }
      assert (Htarget_started : In v (tn_started target_after)).
      {
        rewrite <- Hsource_started_after.
        exact Hsource_started.
      }
      destruct
        (@timed_step_started_source
           TargetTimedParams
           target_before target_after target_event v
           Htarget_step Htarget_started)
        as [Htarget_old | Htarget_startup].
      {
        exfalso.
        apply Hsource_not_started.
        rewrite Hsource_started_before.
        exact Htarget_old.
      }
      {
        exact Htarget_startup.
      }
    }
  Qed.

  Lemma cadence_projected_step_time
      (source_event : SourceEventT)
      (target_event : @timed_event TargetTimedParams) :
    cadence_timed_step_projects source_event target_event ->
    te_time source_event = te_time target_event.
  Proof.
    intros
      (prefix & rest
       & source_before & source_after & target_before & target_after
       & _Htrace & _Hprefix & Hsource_step & Htarget_step
       & _Hbefore & Hafter & _Htimer).
    destruct (timed_step_time Hsource_step) as [_ Hsource_time].
    destruct (timed_step_time Htarget_step) as [_ Htarget_time].
    pose proof (cadence_projected_time Hafter) as Hfinal_time.
    rewrite Hsource_time, Htarget_time.
    exact Hfinal_time.
  Qed.

  Lemma cadence_projected_step_target_sent_packet
      (source_event : SourceEventT)
      (target_event : @timed_event TargetTimedParams)
      (target_packet : @timed_packet TargetTimedParams) :
    cadence_timed_step_projects source_event target_event ->
    In target_packet (event_sent_packets target_event) ->
    mcp_message_for_slot
      watched_slot (tp_body target_packet) = true ->
    exists source_packet,
      In source_packet (event_sent_packets source_event) /\
      cadence_packet_projects source_packet target_packet.
  Proof.
    intros Hprojects Htarget_sent Htarget_watched.
    destruct Hprojects as
      (prefix & rest
       & source_before & source_after & target_before & target_after
       & _Htrace & _Hprefix & Hsource_step & Htarget_step & Hbefore & Hafter
       & Hsource_sent_by_time & Htimer_projects & Hschedule_projects).
    assert
      (Htarget_after :
        In target_packet (tn_packets target_after)).
    {
      eapply cadence_timed_step_event_sent_packet_in_post_queue.
      {
        exact Htarget_step.
      }
      {
        exact Htarget_sent.
      }
    }
    destruct
      (@cadence_packet_queue_projects_target_watched_source
         (tn_packets source_after)
         (tn_packets target_after)
         target_packet
         (cadence_projected_packets Hafter)
         Htarget_after Htarget_watched)
      as [source_packet [Hsource_after Hpacket_projects]].
    assert
      (Hsource_sent_at :
        tp_sent_at source_packet = te_time source_event).
    {
      destruct Hpacket_projects as
        [Hsender [Hsrc [Hdst [Hsent_at [Hbody Hwatched]]]]].
      pose proof
        (@timed_step_event_sent_at
           TargetTimedParams
           target_before target_after target_event target_packet
           Htarget_step Htarget_sent)
        as Htarget_sent_at.
      destruct (timed_step_time Hsource_step)
        as [_ Hsource_time].
      destruct (timed_step_time Htarget_step)
        as [_ Htarget_time].
      pose proof (cadence_projected_time Hafter) as Hafter_time.
      assert
        (Hevent_time :
          te_time source_event = te_time target_event).
      {
        rewrite Hsource_time, Htarget_time.
        exact Hafter_time.
      }
      exact
        (eq_trans
           (eq_sym Hsent_at)
           (eq_trans Htarget_sent_at (eq_sym Hevent_time))).
    }
    exists source_packet.
    split.
    {
      eapply cadence_timed_step_post_packet_at_event_was_sent.
      {
        exact Hsource_sent_by_time.
      }
      {
        exact Hsource_step.
      }
      {
        exact Hsource_after.
      }
      {
        exact Hsource_sent_at.
      }
    }
    {
      exact Hpacket_projects.
    }
  Qed.

  Lemma cadence_forall2_projected_step_in_source
      (source_events : list SourceEventT)
      (target_events : list (@timed_event TargetTimedParams))
      (source_event : SourceEventT) :
    List.Forall2
      cadence_timed_step_projects source_events target_events ->
    In source_event source_events ->
    exists target_event,
      In target_event target_events /\
      cadence_timed_step_projects source_event target_event.
  Proof.
    intros Hprojects Hin.
    induction Hprojects as
      [|source_event' target_event source_rest target_rest
          Hhead Htail IH].
    {
      inversion Hin.
    }
    {
      simpl in Hin.
      destruct Hin as [Heq | Hin].
      {
        subst source_event'.
        exists target_event.
        split.
        {
          simpl.
          left.
          reflexivity.
        }
        {
          exact Hhead.
        }
      }
      {
        destruct (IH Hin) as [target_event' [Hin' Hprojects']].
        exists target_event'.
        split.
        {
          simpl.
          right.
          exact Hin'.
        }
        {
          exact Hprojects'.
        }
      }
    }
  Qed.

  Lemma cadence_forall2_projected_step_in_target
      (source_events : list SourceEventT)
      (target_events : list (@timed_event TargetTimedParams))
      (target_event : @timed_event TargetTimedParams) :
    List.Forall2
      cadence_timed_step_projects source_events target_events ->
    In target_event target_events ->
    exists source_event,
      In source_event source_events /\
      cadence_timed_step_projects source_event target_event.
  Proof.
    intros Hprojects Hin.
    induction Hprojects as
      [|source_event target_event' source_rest target_rest
          Hhead Htail IH].
    {
      inversion Hin.
    }
    {
      simpl in Hin.
      destruct Hin as [Heq | Hin].
      {
        subst target_event'.
        exists source_event.
        split.
        {
          simpl.
          left.
          reflexivity.
        }
        {
          exact Hhead.
        }
      }
      {
        destruct (IH Hin) as [source_event' [Hin' Hprojects']].
        exists source_event'.
        split.
        {
          simpl.
          right.
          exact Hin'.
        }
        {
          exact Hprojects'.
        }
      }
    }
  Qed.

  Lemma cadence_projected_trace_target_sent_packet
      (source_events : list SourceEventT)
      (target_events : list (@timed_event TargetTimedParams))
      (target_packet : @timed_packet TargetTimedParams) :
    List.Forall2
      cadence_timed_step_projects source_events target_events ->
    @sent_in_trace TargetTimedParams target_packet target_events ->
    mcp_message_for_slot
      watched_slot (tp_body target_packet) = true ->
    exists source_packet,
      @sent_in_trace SourceTimedParams source_packet source_events /\
      cadence_packet_projects source_packet target_packet.
  Proof.
    intros Hprojects Hsent Hwatched.
    destruct Hsent as [target_event [Hin_target Hsent_target]].
    destruct
      (cadence_forall2_projected_step_in_target
         target_event Hprojects Hin_target)
      as [source_event [Hin_source Hstep_projects]].
    destruct
      (cadence_projected_step_target_sent_packet
         target_packet Hstep_projects Hsent_target Hwatched)
      as [source_packet [Hsent_source Hpacket_projects]].
    exists source_packet.
    split.
    {
      exists source_event.
      split.
      {
        exact Hin_source.
      }
      {
        exact Hsent_source.
      }
    }
    {
      exact Hpacket_projects.
    }
  Qed.

  Lemma cadence_packet_projects_reliable
      (source_packet : @timed_packet SourceTimedParams)
      (target_packet : @timed_packet TargetTimedParams) :
    cadence_packet_projects source_packet target_packet ->
    mcp_reliable_packet target_packet ->
    cadence_reliable_packet source_packet.
  Proof using Type.
    intros Hprojects Hreliable.
    destruct Hprojects as
      [Hsender [_Hsrc [Hdst [_Hsent_at [_Hbody _Hwatched]]]]].
    destruct Hreliable as [Hhonest_sender Hhonest_dst].
    split.
    {
      unfold cadence_honest_node.
      unfold honest_node in Hhonest_sender.
      exact
        (eq_trans
           (f_equal node_is_honest (eq_sym Hsender))
           Hhonest_sender).
    }
    {
      unfold cadence_honest_node.
      unfold honest_node in Hhonest_dst.
      exact
        (eq_trans
           (f_equal node_is_honest (eq_sym Hdst))
           Hhonest_dst).
    }
  Qed.

  Lemma cadence_startup_by_projected_trace
      (source_events : list SourceEventT)
      (target_events : list (@timed_event TargetTimedParams))
      (Eligible : Validator -> Prop)
      (deadline : Validator -> GlobalTime) :
    List.Forall2
      cadence_timed_step_projects source_events target_events ->
    @startup_by SourceTimedParams Eligible deadline source_events ->
    @startup_by TargetTimedParams Eligible deadline target_events.
  Proof.
    intros Hprojects Hstartup v Heligible.
    destruct (Hstartup v Heligible)
      as [source_event [Hin_source [Hsource_startup Hsource_time]]].
    destruct
      (cadence_forall2_projected_step_in_source
         source_event Hprojects Hin_source)
      as [target_event [Hin_target Hstep_projects]].
    exists target_event.
    split.
    {
      exact Hin_target.
    }
    split.
    {
      apply
        (proj2
           (cadence_projected_step_startup_iff Hstep_projects v)).
      exact Hsource_startup.
    }
    {
      rewrite <-
        (cadence_projected_step_time Hstep_projects).
      exact Hsource_time.
    }
  Qed.

  Lemma cadence_chorus_timer_in_projected_trace
      (source_events : list SourceEventT)
      (target_events : list (@timed_event TargetTimedParams))
      (source_event : SourceEventT)
      (v : Validator) (tm : @McpTimer Validator) :
    List.Forall2
      cadence_timed_step_projects source_events target_events ->
    node_is_honest v = true ->
    mcp_timer_for_slot watched_slot tm = true ->
    In source_event source_events ->
    @event_timer SourceTimedParams v (CTimerChorus tm) source_event ->
    exists target_event,
      In target_event target_events /\
      @event_timer TargetTimedParams v tm target_event /\
      te_time source_event = te_time target_event.
  Proof.
    intros Hprojects Hhonest Hwatched Hin_source Hsource_timer.
    destruct
      (cadence_forall2_projected_step_in_source
         source_event Hprojects Hin_source)
      as [target_event [Hin_target Hstep_projects]].
    pose proof
      (cadence_projected_step_time Hstep_projects) as Htime.
    exists target_event.
    split.
    {
      exact Hin_target.
    }
    split.
    {
      destruct Hstep_projects as
        (prefix & rest
         & source_before & source_after & target_before & target_after
         & _Htrace & _Hprefix & Hsource_step & Htarget_step & Hbefore & Hafter
         & _Hsource_sent_by_time
         & Htimer_projects & _Hschedule_projects
         & _Hmvba_proposals & _Hmvba_inputs).
      exact
        (Htimer_projects
           v tm Hhonest Hwatched Hsource_timer).
    }
    {
      exact Htime.
    }
  Qed.

  Lemma cadence_chorus_schedule_in_source_trace
      (source_events : list SourceEventT)
      (target_events : list (@timed_event TargetTimedParams))
      (target_event : @timed_event TargetTimedParams)
      (v : Validator) (deadline : LocalTime)
      (tm : @McpTimer Validator) :
    List.Forall2
      cadence_timed_step_projects source_events target_events ->
    node_is_honest v = true ->
    mcp_timer_for_slot watched_slot tm = true ->
    In target_event target_events ->
    @event_schedules_timer TargetTimedParams
      v deadline tm target_event ->
    exists source_event,
      In source_event source_events /\
      @event_schedules_timer SourceTimedParams
        v deadline (CTimerChorus tm) source_event /\
      te_time source_event = te_time target_event.
  Proof.
    intros Hprojects Hhonest Hwatched Hin_target Htarget_schedule.
    destruct
      (cadence_forall2_projected_step_in_target
         target_event Hprojects Hin_target)
      as [source_event [Hin_source Hstep_projects]].
    pose proof
      (cadence_projected_step_time Hstep_projects) as Htime.
    exists source_event.
    split.
    {
      exact Hin_source.
    }
    split.
    {
      destruct Hstep_projects as
        (prefix & rest
         & source_before & source_after & target_before & target_after
         & _Htrace & _Hprefix & Hsource_step & Htarget_step & Hbefore & Hafter
         & _Hsource_sent_by_time
         & Htimer_projects & Hschedule_projects
         & _Hmvba_proposals & _Hmvba_inputs).
      exact
        (Hschedule_projects
           v deadline tm Hhonest Hwatched Htarget_schedule).
    }
    {
      exact Htime.
    }
  Qed.

  Lemma cadence_bounded_timer_fairness_projects
      (source_events : list SourceEventT)
      (target_events : list (@timed_event TargetTimedParams))
      (timer_lag end_time : GlobalTime) :
    List.Forall2
      cadence_timed_step_projects source_events target_events ->
    @bounded_local_timer_fairness
      SourceTimedParams timer_lag source_events end_time ->
    @bounded_local_timer_fairness_for
      TargetTimedParams
      (honest_node node_is_honest)
      (mcp_liveness_timer_watched [watched_slot])
      timer_lag target_events end_time.
  Proof.
    intros Hprojects Hsource_fairness
      h deadline tm ev_sched due_time
      Hhonest Htracked Hin_schedule Hschedule
      Hschedule_due Hdeadline_due Hpending Hend.
    assert (Hwatched : mcp_timer_for_slot watched_slot tm = true).
    {
      destruct tm as [s | s | s | s];
        cbn [mcp_liveness_timer_watched] in Htracked;
        simpl in Htracked;
        destruct Htracked as [Hslot | []];
        subst s;
        unfold mcp_timer_for_slot;
        cbn [mcp_timer_slot];
        apply bool_decide_eq_true_2;
        reflexivity.
    }
    destruct
      (cadence_chorus_schedule_in_source_trace
         Hprojects Hhonest Hwatched Hin_schedule Hschedule)
      as [source_schedule
        [Hin_source_schedule [Hsource_schedule Hschedule_time]]].
    assert
      (Hsource_pending :
        ~ @timer_fired_after_schedule_before
            SourceTimedParams h (CTimerChorus tm) due_time
            source_schedule source_events).
    {
      intros
        [source_fire
          [Hin_source_fire
            [Hsource_timer [Hsource_after Hsource_before]]]].
      destruct
        (cadence_chorus_timer_in_projected_trace
           source_fire tm
           Hprojects Hhonest Hwatched Hin_source_fire Hsource_timer)
        as [target_fire
          [Hin_target_fire [Htarget_timer Hfire_time]]].
      apply Hpending.
      exists target_fire.
      repeat split.
      {
        exact Hin_target_fire.
      }
      {
        exact Htarget_timer.
      }
      {
        rewrite <- Hschedule_time, <- Hfire_time.
        exact Hsource_after.
      }
      {
        rewrite <- Hfire_time.
        exact Hsource_before.
      }
    }
    destruct
      (Hsource_fairness
         h deadline (CTimerChorus tm) source_schedule due_time
         Hin_source_schedule Hsource_schedule)
      as [source_fire
        [Hin_source_fire
          [Hsource_timer [Hsource_due Hsource_bound]]]].
    {
      rewrite Hschedule_time.
      exact Hschedule_due.
    }
    {
      exact Hdeadline_due.
    }
    {
      exact Hsource_pending.
    }
    {
      exact Hend.
    }
    destruct
      (cadence_chorus_timer_in_projected_trace
         source_fire tm
         Hprojects Hhonest Hwatched Hin_source_fire Hsource_timer)
      as [target_fire
        [Hin_target_fire [Htarget_timer Hfire_time]]].
    exists target_fire.
    repeat split.
    {
      exact Hin_target_fire.
    }
    {
      exact Htarget_timer.
    }
    {
      rewrite <- Hfire_time.
      exact Hsource_due.
    }
    {
      rewrite <- Hfire_time.
      exact Hsource_bound.
    }
  Qed.

  Lemma cadence_byzantine_state_projects_after_event
      (ev : SourceEventT) (rest : list SourceEventT)
      (v : Validator) (source' : CadenceByzantineData) :
    node_is_honest v = false ->
    cadence_node_state_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) rest v
      (CadenceByzantineNodeState source')
      (McpByzantineState
         (cadence_byzantine_replay_actions watched_slot v rest)).
  Proof.
    intros Hbyzantine.
    eapply CadenceByzantineNodeStateProjects.
    exact Hbyzantine.
  Qed.

  Lemma cadence_network_projects_time_advance
      (ev : SourceEventT) (rest : list SourceEventT)
      (source : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime) :
    cadence_event_handler_node ev = None ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (ev :: rest) source target ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) rest
      (source &: _tn_time .= event_time)
      (target &: _tn_time .= event_time).
  Proof.
    intros Hhandler Hprojects.
    destruct Hprojects as [Htime Hstarted Hstates Hpackets Htimers].
    constructor.
    - rewrite !tn_time_set_tn_time.
      reflexivity.
    - rewrite !tn_started_set_tn_time.
      exact Hstarted.
    - intros v.
      rewrite !tn_state_set_tn_time.
      eapply cadence_node_state_projects_advance_other.
      + rewrite Hhandler.
        discriminate.
      + exact (Hstates v).
    - rewrite !tn_packets_set_tn_time.
      exact Hpackets.
    - rewrite !tn_timers_set_tn_time.
      exact Htimers.
  Qed.

  Lemma cadence_network_projects_after_handler
      (ev : SourceEventT) (rest : list SourceEventT) (h : Validator)
      (source_before source_after : @timed_network SourceTimedParams)
      (target_before target_after : @timed_network TargetTimedParams)
      (source_state' : @NodeState SourceTimedParams)
      (target_state' : @NodeState TargetTimedParams) :
    cadence_event_handler_node ev = Some h ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (ev :: rest)
      source_before target_before ->
    cadence_node_state_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) rest h source_state' target_state' ->
    tn_time source_after = tn_time target_after ->
    tn_started source_after = tn_started target_after ->
    tn_state source_after =
      @update_node_state SourceTimedParams
        (tn_state source_before) h source_state' ->
    tn_state target_after =
      @update_node_state TargetTimedParams
        (tn_state target_before) h target_state' ->
    cadence_packet_queue_projects (watched_slot:=watched_slot)
      (tn_packets source_after) (tn_packets target_after) ->
    cadence_timer_queue_projects (watched_slot:=watched_slot)
      (tn_timers source_after) (tn_timers target_after) ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) rest source_after target_after.
  Proof.
    intros Hhandler Hprojects Hhandled Htime Hstarted
      Hsource_state Htarget_state Hpackets Htimers.
    destruct Hprojects as [_ _ Hstates _ _].
    constructor.
    - exact Htime.
    - exact Hstarted.
    - intros v.
      pose proof
        (f_equal (fun states => states v) Hsource_state) as Hsource_v.
      pose proof
        (f_equal (fun states => states v) Htarget_state) as Htarget_v.
      cbn in Hsource_v, Htarget_v.
      assert
        (Hrelated :
          cadence_node_state_projects (source_trace:=source_trace)
            (watched_slot:=watched_slot) rest v
            (@update_node_state SourceTimedParams
               (tn_state source_before) h source_state' v)
            (@update_node_state TargetTimedParams
               (tn_state target_before) h target_state' v)).
      {
        eapply cadence_states_projects_update_both; eassumption.
      }
      pose proof
        (eq_ind_r
           (fun target_state =>
              cadence_node_state_projects (source_trace:=source_trace)
                (watched_slot:=watched_slot) rest v
                (@update_node_state SourceTimedParams
                   (tn_state source_before) h source_state' v)
                target_state)
           Hrelated Htarget_v) as Htarget_related.
      exact
        (eq_ind_r
           (fun source_state =>
              cadence_node_state_projects (source_trace:=source_trace)
                (watched_slot:=watched_slot) rest v source_state
                (tn_state target_after v))
           Htarget_related Hsource_v).
    - exact Hpackets.
    - exact Htimers.
  Qed.

  Lemma cadence_network_projects_after_source_handler
      (ev : SourceEventT) (rest : list SourceEventT) (h : Validator)
      (source_before source_after : @timed_network SourceTimedParams)
      (target_before target_after : @timed_network TargetTimedParams)
      (source_state' : @NodeState SourceTimedParams) :
    cadence_event_handler_node ev = Some h ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (ev :: rest)
      source_before target_before ->
    cadence_node_state_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) rest h source_state'
      (tn_state target_before h) ->
    tn_time source_after = tn_time target_after ->
    tn_started source_after = tn_started target_after ->
    tn_state source_after =
      @update_node_state SourceTimedParams
        (tn_state source_before) h source_state' ->
    tn_state target_after = tn_state target_before ->
    cadence_packet_queue_projects (watched_slot:=watched_slot)
      (tn_packets source_after) (tn_packets target_after) ->
    cadence_timer_queue_projects (watched_slot:=watched_slot)
      (tn_timers source_after) (tn_timers target_after) ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) rest source_after target_after.
  Proof.
    intros Hhandler Hprojects Hhandled Htime Hstarted
      Hsource_state Htarget_state Hpackets Htimers.
    destruct Hprojects as [_ _ Hstates _ _].
    constructor.
    - exact Htime.
    - exact Hstarted.
    - intros v.
      pose proof
        (f_equal (fun states => states v) Hsource_state) as Hsource_v.
      pose proof
        (f_equal (fun states => states v) Htarget_state) as Htarget_v.
      cbn in Hsource_v, Htarget_v.
      assert
        (Hrelated :
          cadence_node_state_projects (source_trace:=source_trace)
            (watched_slot:=watched_slot) rest v
            (@update_node_state SourceTimedParams
               (tn_state source_before) h source_state' v)
            (tn_state target_before v)).
      {
        eapply cadence_states_projects_update_source; eassumption.
      }
      pose proof
        (eq_ind_r
           (fun target_state =>
              cadence_node_state_projects (source_trace:=source_trace)
                (watched_slot:=watched_slot) rest v
                (@update_node_state SourceTimedParams
                   (tn_state source_before) h source_state' v)
                target_state)
           Hrelated Htarget_v) as Htarget_related.
      exact
        (eq_ind_r
           (fun source_state =>
              cadence_node_state_projects (source_trace:=source_trace)
                (watched_slot:=watched_slot) rest v source_state
                (tn_state target_after v))
           Htarget_related Hsource_v).
    - exact Hpackets.
    - exact Htimers.
  Qed.

  Lemma cadence_network_projects_after_unhandled_step
      (ev : SourceEventT) (rest : list SourceEventT)
      (source_before source_after : @timed_network SourceTimedParams)
      (target_before target_after : @timed_network TargetTimedParams) :
    cadence_event_handler_node ev = None ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (ev :: rest)
      source_before target_before ->
    tn_time source_after = tn_time target_after ->
    tn_started source_after = tn_started target_after ->
    tn_state source_after = tn_state source_before ->
    tn_state target_after = tn_state target_before ->
    cadence_packet_queue_projects (watched_slot:=watched_slot)
      (tn_packets source_after) (tn_packets target_after) ->
    cadence_timer_queue_projects (watched_slot:=watched_slot)
      (tn_timers source_after) (tn_timers target_after) ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) rest source_after target_after.
  Proof.
    intros Hhandler Hprojects Htime Hstarted
      Hsource_state Htarget_state Hpackets Htimers.
    destruct Hprojects as [_ _ Hstates _ _].
    constructor.
    - exact Htime.
    - exact Hstarted.
    - intros v.
      assert (Hnot_here : cadence_event_handler_node ev <> Some v).
      {
        rewrite Hhandler.
        discriminate.
      }
      assert
        (Hrelated :
          cadence_node_state_projects (source_trace:=source_trace)
            (watched_slot:=watched_slot) rest v
            (tn_state source_before v) (tn_state target_before v)).
      {
        eapply cadence_node_state_projects_advance_other.
        { exact Hnot_here. }
        { exact (Hstates v). }
      }
      pose proof
        (f_equal (fun states => states v) Hsource_state) as Hsource_v.
      pose proof
        (f_equal (fun states => states v) Htarget_state) as Htarget_v.
      cbn in Hsource_v, Htarget_v.
      pose proof
        (eq_ind_r
           (fun target_state =>
              cadence_node_state_projects (source_trace:=source_trace)
                (watched_slot:=watched_slot) rest v
                (tn_state source_before v) target_state)
           Hrelated Htarget_v) as Htarget_related.
      exact
        (eq_ind_r
           (fun source_state =>
              cadence_node_state_projects (source_trace:=source_trace)
                (watched_slot:=watched_slot) rest v source_state
                (tn_state target_after v))
           Htarget_related Hsource_v).
    - exact Hpackets.
    - exact Htimers.
  Qed.

  Lemma cadence_time_advance_step_projects
      (rest : list SourceEventT)
      (source : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind := TimedEventIdle;
      |} in
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    tn_time source < event_time ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest
        (source &: _tn_time .= event_time) target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hprojects Htime.
    exists (target &: _tn_time .= event_time).
    exists
      {|
        te_time := event_time;
        te_kind := TimedEventIdle;
      |}.
    split.
    {
      apply TimedStepTimeAdvance.
      pose proof (cadence_projected_time Hprojects).
      exact
        (eq_ind
           (tn_time source) (fun t => t < event_time) Htime
           (tn_time target) H).
    }
    split.
    {
      eapply
        (cadence_network_projects_time_advance
           (ev:={|
             te_time := event_time;
             te_kind := TimedEventIdle;
           |})
           (rest:=rest) (source:=source) (target:=target)
           event_time).
      { reflexivity. }
      { exact Hprojects. }
    }
    split.
    {
      intros v pv Houtput.
      change False in Houtput.
      contradiction.
    }
    split.
    {
      intros v s _Hhonest Houtput.
      cbn [event_outputs] in Houtput.
      destruct Houtput.
    }
    split.
    {
      intros v deadline tm _Hhonest _Hwatched Hschedule.
      unfold event_schedules_timer in Hschedule.
      destruct Hschedule as [commands [Hcommands _]].
      cbn [event_timer_commands] in Hcommands.
      contradiction.
    }
    split.
    {
      intros v s mb _Hhonest Houtput.
      cbn [event_outputs] in Houtput.
      contradiction.
    }
    {
      intros v mb cert _Hhonest.
      split; intros Hinput.
      {
        destruct Hinput as [now Hinput].
        cbn [event_input] in Hinput.
        contradiction.
      }
      {
        cbn [event_input] in Hinput.
        contradiction.
      }
    }
  Qed.

  Lemma cadence_drop_step_projects
      (rest : list SourceEventT)
      (source : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime)
      (source_prefix source_suffix :
        list (@timed_packet SourceTimedParams))
      (source_packet : @timed_packet SourceTimedParams) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind := TimedEventDrop source_packet;
      |} in
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    tn_time source < event_time ->
    tn_packets source =
      source_prefix ++ source_packet :: source_suffix ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest
        (source
           &: _tn_time .= event_time
           &: _tn_packets .= (source_prefix ++ source_suffix))
        target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hprojects Htime Hsource_packets.
    pose proof (cadence_projected_time Hprojects) as Hprojected_time.
    pose proof (cadence_projected_packets Hprojects) as Hprojected_packets.
    assert
      (Hprojected_packets' :
        cadence_packet_queue_projects (watched_slot:=watched_slot)
          (source_prefix ++ source_packet :: source_suffix)
          (tn_packets target)).
    {
      rewrite <- Hsource_packets.
      exact Hprojected_packets.
    }
    destruct
      (project_cadence_packet_body watched_slot source_packet)
      as [[dst msg] |] eqn:Hpacket.
    {
      destruct
        (@cadence_packet_queue_projects_extract_projected
           source_prefix source_suffix source_packet (tn_packets target)
           dst msg Hprojected_packets' Hpacket)
        as [target_prefix [target_packet [target_suffix
            [Htarget_packets [Hpacket_projects Hrest_packets]]]]].
      exists
        (target
           &: _tn_time .= event_time
           &: _tn_packets .= (target_prefix ++ target_suffix)).
      exists
        {|
          te_time := event_time;
          te_kind := TimedEventDrop target_packet;
        |}.
      split.
      {
        eapply TimedStepDrop.
        {
          exact
            (eq_ind
               (tn_time source) (fun t => t < event_time) Htime
               (tn_time target) Hprojected_time).
        }
        { exact Htarget_packets. }
      }
      split.
      {
        eapply
          (@cadence_network_projects_after_unhandled_step
             {|
               te_time := event_time;
               te_kind := TimedEventDrop source_packet;
             |}
             rest
             source
             (source
                &: _tn_time .= event_time
                &: _tn_packets .= (source_prefix ++ source_suffix))
             target
             (target
                &: _tn_time .= event_time
                &: _tn_packets .= (target_prefix ++ target_suffix))).
        { reflexivity. }
        { exact Hprojects. }
        { rewrite !tn_time_set_tn_packets, !tn_time_set_tn_time.
          reflexivity. }
        { rewrite !tn_started_set_tn_packets, !tn_started_set_tn_time.
          exact (cadence_projected_started Hprojects). }
        { rewrite !tn_state_set_tn_packets, !tn_state_set_tn_time.
          reflexivity. }
        { rewrite !tn_state_set_tn_packets, !tn_state_set_tn_time.
          reflexivity. }
        { rewrite !tn_packets_set_tn_packets.
          exact Hrest_packets. }
        { rewrite !tn_timers_set_tn_packets, !tn_timers_set_tn_time.
          exact (cadence_projected_timers Hprojects). }
      }
      split.
      {
        intros v pv Houtput.
        exact Houtput.
      }
      split.
      {
        intros v s _Hhonest Houtput.
        change False in Houtput.
        contradiction.
      }
      split.
      {
        intros v deadline tm _Hhonest _Hwatched Hschedule.
        unfold event_schedules_timer in Hschedule.
        destruct Hschedule as [commands [Hcommands _]].
        cbn [event_timer_commands] in Hcommands.
        contradiction.
      }
      split.
      {
        intros v s mb _Hhonest Houtput.
        cbn [event_outputs] in Houtput.
        contradiction.
      }
      {
        intros v mb cert _Hhonest.
        split; intros Hinput.
        {
          destruct Hinput as [now Hinput].
          cbn [event_input] in Hinput.
          contradiction.
        }
        {
          cbn [event_input] in Hinput.
          contradiction.
        }
      }
    }
    {
      pose proof
        (@cadence_packet_queue_projects_remove_unprojected
           source_prefix source_suffix source_packet (tn_packets target)
           Hprojected_packets' Hpacket) as Hrest_packets.
      exists (target &: _tn_time .= event_time).
      exists
        {|
          te_time := event_time;
          te_kind := TimedEventIdle;
        |}.
      split.
      {
        apply TimedStepTimeAdvance.
        exact
          (eq_ind
             (tn_time source) (fun t => t < event_time) Htime
             (tn_time target) Hprojected_time).
      }
      split.
      {
        eapply
          (@cadence_network_projects_after_unhandled_step
             {|
               te_time := event_time;
               te_kind := TimedEventDrop source_packet;
             |}
             rest
             source
             (source
                &: _tn_time .= event_time
                &: _tn_packets .= (source_prefix ++ source_suffix))
             target
             (target &: _tn_time .= event_time)).
        { reflexivity. }
        { exact Hprojects. }
        { rewrite tn_time_set_tn_packets, !tn_time_set_tn_time.
          reflexivity. }
        { rewrite tn_started_set_tn_packets, !tn_started_set_tn_time.
          exact (cadence_projected_started Hprojects). }
        { rewrite tn_state_set_tn_packets, !tn_state_set_tn_time.
          reflexivity. }
        { rewrite tn_state_set_tn_time.
          reflexivity. }
        { rewrite tn_packets_set_tn_packets, tn_packets_set_tn_time.
          exact Hrest_packets. }
        { rewrite tn_timers_set_tn_packets, !tn_timers_set_tn_time.
          exact (cadence_projected_timers Hprojects). }
      }
      split.
      {
        intros v pv Houtput.
        exact Houtput.
      }
      split.
      {
        intros v s _Hhonest Houtput.
        change False in Houtput.
        contradiction.
      }
      split.
      {
        intros v deadline tm _Hhonest _Hwatched Hschedule.
        unfold event_schedules_timer in Hschedule.
        destruct Hschedule as [commands [Hcommands _]].
        cbn [event_timer_commands] in Hcommands.
        contradiction.
      }
      split.
      {
        intros v s mb _Hhonest Houtput.
        cbn [event_outputs] in Houtput.
        contradiction.
      }
      {
        intros v mb cert _Hhonest.
        split; intros Hinput.
        {
          destruct Hinput as [now Hinput].
          cbn [event_input] in Hinput.
          contradiction.
        }
        {
          cbn [event_input] in Hinput.
          contradiction.
        }
      }
    }
  Qed.

  Lemma mcp_sent_for_slot_project_cadence_packets
      (packets : list (@timed_packet SourceTimedParams)) :
    mcp_sent_for_slot watched_slot
      (project_cadence_packets watched_slot packets) =
    project_cadence_packets watched_slot packets.
  Proof.
    induction packets as [|packet packets IH].
    { reflexivity. }
    simpl.
    destruct
      (project_cadence_packet_body watched_slot packet)
      as [[dst msg] |] eqn:Hproject.
    {
      assert (Hwatched : mcp_message_for_slot watched_slot msg = true).
      {
        destruct packet as
          [packet_id packet_sender packet_src packet_dst body packet_sent_at].
        unfold project_cadence_packet_body in Hproject.
        cbn in Hproject.
        destruct body as [chorus_msg | acs_msg].
        {
          simpl in Hproject.
          destruct (mcp_message_for_slot watched_slot chorus_msg)
            eqn:Hchorus; inversion Hproject; subst.
          exact Hchorus.
        }
        { discriminate Hproject. }
      }
      change
        ((if mcp_message_for_slot watched_slot msg
          then
            (dst, msg) ::
              mcp_sent_for_slot watched_slot
                (project_cadence_packets watched_slot packets)
          else
            mcp_sent_for_slot watched_slot
              (project_cadence_packets watched_slot packets)) =
         (dst, msg) :: project_cadence_packets watched_slot packets).
      rewrite Hwatched, IH.
      reflexivity.
    }
    { exact IH. }
  Qed.

  Lemma cadence_replay_tag_packets_projects
      (now source_next target_next source_next' target_next' : nat)
      (sender : Validator)
      (source_sent : list (Validator * CadenceMessageT))
      (source_packets : list (@timed_packet SourceTimedParams))
      (target_packets : list (@timed_packet TargetTimedParams)) :
    @tag_packets_from SourceTimedParams
      now source_next sender source_sent =
      (source_packets, source_next') ->
    @tag_packets_from TargetTimedParams
      now target_next sender
      (project_cadence_packets watched_slot source_packets) =
      (target_packets, target_next') ->
    cadence_packet_queue_projects (watched_slot:=watched_slot)
      source_packets target_packets.
  Proof.
    intros Hsource Htarget.
    assert
      (Hsent :
        project_cadence_sent watched_slot source_sent =
        mcp_sent_for_slot watched_slot
          (project_cadence_packets watched_slot source_packets)).
    {
      rewrite mcp_sent_for_slot_project_cadence_packets.
      symmetry.
      eapply project_cadence_packets_tag_packets_from.
      exact Hsource.
    }
    pose proof
      (cadence_tag_packets_from_projects
         now source_next target_next sender
         source_sent (project_cadence_packets watched_slot source_packets)
         Hsent) as Hprojects.
    rewrite Hsource, Htarget in Hprojects.
    exact Hprojects.
  Qed.

  Lemma cadence_apply_byzantine_source_timer_commands_projects
      (owner : Validator)
      (commands : list (timer_command CadenceTimerT))
      (source_timers : list (@scheduled_timer SourceTimedParams))
      (target_timers : list (@scheduled_timer TargetTimedParams)) :
    node_is_honest owner = false ->
    cadence_timer_queue_projects (watched_slot:=watched_slot)
      source_timers target_timers ->
    cadence_timer_queue_projects (watched_slot:=watched_slot)
      (@apply_timer_commands SourceTimedParams
         owner commands source_timers)
      target_timers.
  Proof.
    intros Hbyzantine.
    revert source_timers target_timers.
    induction commands as [|[deadline tm] commands IH];
      intros source_timers target_timers Hprojects.
    { exact Hprojects. }
    {
      cbn [apply_timer_commands].
      apply IH.
      eapply CadenceTimerQueueProjectsSkipByzantineSource.
      { exact Hbyzantine. }
      { exact Hprojects. }
    }
  Qed.

  Lemma cadence_byzantine_started_step_projects
      (ev : SourceEventT) (rest : list SourceEventT)
      (source : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime) (h : Validator)
      (source_state' : CadenceByzantineData)
      (source_sent : list (Validator * CadenceMessageT))
      (source_packets source_base :
        list (@timed_packet SourceTimedParams))
      (source_timers : list (@scheduled_timer SourceTimedParams))
      (source_next' : nat) :
    cadence_event_handler_node ev = Some h ->
    node_is_honest h = false ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (ev :: rest) source target ->
    tn_time source < event_time ->
    In h (tn_started source) ->
    event_sent_packets ev = source_packets ->
    @tag_packets_from SourceTimedParams
      event_time (tn_next_id source) h source_sent =
      (source_packets, source_next') ->
    cadence_packet_queue_projects (watched_slot:=watched_slot)
      source_base (tn_packets target) ->
    cadence_timer_queue_projects (watched_slot:=watched_slot)
      source_timers (tn_timers target) ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest
        (source
           &: _tn_time .= event_time
           &: _tn_state .=
                (@update_node_state SourceTimedParams
                   (tn_state source) h
                   (CadenceByzantineNodeState source_state'))
           &: _tn_packets .= (source_packets ++ source_base)
           &: _tn_timers .= source_timers
           &: _tn_next_id .= source_next')
        target_after /\
      cadence_event_finalizations_project ev target_event /\
      cadence_event_openings_project ev target_event /\
      cadence_event_chorus_schedule_projects ev target_event /\
      cadence_event_mvba_proposals_project ev target_event /\
      cadence_event_mvba_inputs_project ev target_event.
  Proof.
    intros Hhandler Hbyzantine Hprojects Htime Hstarted
      Hevent_packets Hsource_tag Hbase_packets Htimers.
    pose proof (cadence_projected_states Hprojects h) as Hnode.
    assert
      (Htarget_state :
        tn_state target h =
        McpByzantineState
          (cadence_byzantine_replay_actions
             watched_slot h (ev :: rest))).
    {
      inversion Hnode; subst.
      { congruence. }
      { symmetry. exact H0. }
    }
    destruct
      (@tag_packets_from TargetTimedParams
         event_time (tn_next_id target) h
         (project_cadence_packets watched_slot source_packets))
      as [target_packets target_next'] eqn:Htarget_tag.
    exists
      (target
         &: _tn_time .= event_time
         &: _tn_state .=
              (@update_node_state TargetTimedParams
                 (tn_state target) h
                 (McpByzantineState
                    (cadence_byzantine_replay_actions
                       watched_slot h rest)))
         &: _tn_packets .= (target_packets ++ tn_packets target)
         &: _tn_next_id .= target_next').
    exists
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventInput TargetTimedParams h (MInputOpenSlot watched_slot)
            [] target_packets [];
      |}.
    split.
    {
      eapply TimedStepInput.
      {
        exact
          (eq_ind
             (tn_time source) (fun t => t < event_time) Htime
             (tn_time target) (cadence_projected_time Hprojects)).
      }
      {
        exact
          (eq_ind
             (tn_started source) (fun started => In h started) Hstarted
             (tn_started target) (cadence_projected_started Hprojects)).
      }
      {
        rewrite Htarget_state.
        cbn [TargetTimedParams CadenceProjectedMcpTimedParams
          McpTimedParams McpTimedProtocolParams mcp_input_handler
          cadence_replay_byzantine_input_handler
          cadence_replay_byzantine_step].
        rewrite
          (cadence_byzantine_replay_actions_cons_here
             (v:=h) ev rest Hhandler Hbyzantine).
        cbn [cadence_replay_byzantine_step].
        reflexivity.
      }
      {
        rewrite Htarget_state.
        cbn [TargetTimedParams CadenceProjectedMcpTimedParams
          McpTimedParams McpTimedProtocolParams
          mcp_input_timer_commands].
        reflexivity.
      }
      {
        unfold cadence_event_replay_action.
        exact
          (eq_trans
             (f_equal
                (fun sent =>
                   @tag_packets_from TargetTimedParams
                     event_time (tn_next_id target) h sent)
                (f_equal
                   (project_cadence_packets watched_slot)
                   Hevent_packets))
             Htarget_tag).
      }
    }
    split.
    {
      eapply
        (@cadence_network_projects_after_handler
           ev rest h
           source
           (source
              &: _tn_time .= event_time
              &: _tn_state .=
                   (@update_node_state SourceTimedParams
                      (tn_state source) h
                      (CadenceByzantineNodeState source_state'))
              &: _tn_packets .= (source_packets ++ source_base)
              &: _tn_timers .= source_timers
              &: _tn_next_id .= source_next')
           target
           (target
              &: _tn_time .= event_time
              &: _tn_state .=
                   (@update_node_state TargetTimedParams
                      (tn_state target) h
                      (McpByzantineState
                         (cadence_byzantine_replay_actions
                            watched_slot h rest)))
              &: _tn_packets .= (target_packets ++ tn_packets target)
              &: _tn_next_id .= target_next')
           (CadenceByzantineNodeState source_state')
           (McpByzantineState
              (cadence_byzantine_replay_actions watched_slot h rest))).
      { exact Hhandler. }
      { exact Hprojects. }
      {
        exact
          (cadence_byzantine_state_projects_after_event
             ev rest source_state' Hbyzantine).
      }
      { repeat rewrite tn_time_set_tn_next_id.
        repeat rewrite tn_time_set_tn_timers.
        repeat rewrite tn_time_set_tn_packets.
        repeat rewrite tn_time_set_tn_state.
        repeat rewrite tn_time_set_tn_time.
        reflexivity. }
      { repeat rewrite tn_started_set_tn_next_id.
        repeat rewrite tn_started_set_tn_timers.
        repeat rewrite tn_started_set_tn_packets.
        repeat rewrite tn_started_set_tn_state.
        repeat rewrite tn_started_set_tn_time.
        exact (cadence_projected_started Hprojects). }
      { repeat rewrite tn_state_set_tn_next_id.
        repeat rewrite tn_state_set_tn_timers.
        repeat rewrite tn_state_set_tn_packets.
        repeat rewrite tn_state_set_tn_state.
        reflexivity. }
      { repeat rewrite tn_state_set_tn_next_id.
        repeat rewrite tn_state_set_tn_packets.
        repeat rewrite tn_state_set_tn_state.
        reflexivity. }
      {
        repeat rewrite tn_packets_set_tn_next_id.
        repeat rewrite tn_packets_set_tn_timers.
        repeat rewrite tn_packets_set_tn_packets.
        eapply cadence_packet_queue_projects_app.
        {
          eapply cadence_replay_tag_packets_projects.
          { exact Hsource_tag. }
          { exact Htarget_tag. }
        }
        { exact Hbase_packets. }
      }
      { repeat rewrite tn_timers_set_tn_next_id.
        repeat rewrite tn_timers_set_tn_timers.
        repeat rewrite tn_timers_set_tn_packets.
        repeat rewrite tn_timers_set_tn_state.
        repeat rewrite tn_timers_set_tn_time.
        exact Htimers. }
    }
    split.
    {
      intros v pv Houtput.
      change
        (h = v /\
         In (@MOutputFinalized Validator Payload Root Sig pv)
           (@nil (@McpOutput Validator Payload Root Sig))) in Houtput.
      destruct Houtput as [_ Houtput].
      contradiction.
    }
    split.
    {
      intros v opened _Hhonest Houtput.
      change
        (h = v /\
         In (@MOutputOpened Validator Payload Root Sig opened)
           (@nil (@McpOutput Validator Payload Root Sig))) in Houtput.
      destruct Houtput as [_ Houtput].
      contradiction.
    }
    split.
    {
      intros v deadline tm _Hhonest _Hwatched Hschedule.
      unfold event_schedules_timer in Hschedule.
      destruct Hschedule as [commands [Hcommands Hin]].
      cbn [event_timer_commands] in Hcommands.
      destruct Hcommands as [_ Hcommands].
      subst commands.
      inversion Hin.
    }
    split.
    {
      intros v s mb _Hhonest Houtput.
      cbn [event_outputs] in Houtput.
      destruct Houtput as [_ Houtput].
      contradiction.
    }
    {
      intros v mb cert _Hhonest.
      split; intros Hinput.
      {
        destruct Hinput as [now Hinput].
        pose proof
          (cadence_event_input_handler_node
             ev v (CInputMvbaDecision now watched_slot mb cert) Hinput)
          as Hinput_node.
        rewrite Hhandler in Hinput_node.
        inversion Hinput_node; subst.
        congruence.
      }
      {
        cbn [event_input] in Hinput.
        destruct Hinput as [_ Hinput].
        discriminate Hinput.
      }
    }
  Qed.

  Lemma cadence_byzantine_startup_step_projects
      (ev : SourceEventT) (rest : list SourceEventT)
      (source : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime) (h : Validator)
      (source_state' : CadenceByzantineData)
      (source_sent : list (Validator * CadenceMessageT))
      (source_commands : list (timer_command CadenceTimerT))
      (source_packets : list (@timed_packet SourceTimedParams))
      (source_next' : nat) :
    cadence_event_handler_node ev = Some h ->
    node_is_honest h = false ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (ev :: rest) source target ->
    tn_time source < event_time ->
    ~ In h (@tn_started SourceTimedParams source) ->
    event_sent_packets ev = source_packets ->
    @tag_packets_from SourceTimedParams
      event_time (tn_next_id source) h source_sent =
      (source_packets, source_next') ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest
        (source
           &: _tn_time .= event_time
           &: _tn_state .=
                (@update_node_state SourceTimedParams
                   (tn_state source) h
                   (CadenceByzantineNodeState source_state'))
           &: _tn_packets .= (source_packets ++ tn_packets source)
           &: _tn_timers .=
                (@apply_timer_commands SourceTimedParams
                   h source_commands (tn_timers source))
           &: (@_tn_started SourceTimedParams) .=
                (h :: @tn_started SourceTimedParams source)
           &: _tn_next_id .= source_next')
        target_after /\
      cadence_event_finalizations_project ev target_event /\
      cadence_event_openings_project ev target_event /\
      cadence_event_chorus_schedule_projects ev target_event /\
      cadence_event_mvba_proposals_project ev target_event /\
      cadence_event_mvba_inputs_project ev target_event.
  Proof.
    intros Hhandler Hbyzantine Hprojects Htime Hnot_started
      Hevent_packets Hsource_tag.
    pose proof (cadence_projected_states Hprojects h) as Hnode.
    assert
      (Htarget_state :
        tn_state target h =
        McpByzantineState
          (cadence_byzantine_replay_actions
             watched_slot h (ev :: rest))).
    {
      inversion Hnode; subst.
      { congruence. }
      { symmetry. exact H0. }
    }
    destruct
      (@tag_packets_from TargetTimedParams
         event_time (tn_next_id target) h
         (project_cadence_packets watched_slot source_packets))
      as [target_packets target_next'] eqn:Htarget_tag.
    exists
      (target
         &: _tn_time .= event_time
         &: _tn_state .=
              (@update_node_state TargetTimedParams
                 (tn_state target) h
                 (McpByzantineState
                    (cadence_byzantine_replay_actions
                       watched_slot h rest)))
         &: _tn_packets .= (target_packets ++ tn_packets target)
         &: _tn_timers .=
              (@apply_timer_commands TargetTimedParams
                 h [] (tn_timers target))
         &: (@_tn_started TargetTimedParams) .=
              (h :: @tn_started TargetTimedParams target)
         &: _tn_next_id .= target_next').
    exists
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventStartup TargetTimedParams h [] target_packets [];
      |}.
    split.
    {
      refine
        (@TimedStepStartup TargetTimedParams target event_time h []
           (McpByzantineState
              (cadence_byzantine_replay_actions watched_slot h rest))
           (project_cadence_packets watched_slot source_packets) []
           target_packets target_next' _ _ _ _).
      {
        exact
          (eq_ind
             (tn_time source) (fun t => t < event_time) Htime
             (tn_time target) (cadence_projected_time Hprojects)).
      }
      {
        exact
          (eq_ind
             (tn_started source) (fun started => ~ In h started) Hnot_started
             (tn_started target) (cadence_projected_started Hprojects)).
      }
      {
        rewrite Htarget_state.
        rewrite
          (cadence_byzantine_replay_actions_cons_here
             (v:=h) ev rest Hhandler Hbyzantine).
        change
          (((@nil (@McpOutput Validator Payload Root Sig)),
             (@McpByzantineState
                Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert ReplayState)
               (cadence_byzantine_replay_actions watched_slot h rest),
             cadence_event_replay_action watched_slot ev,
             (@nil (timer_command (@McpTimer Validator)))) =
           ((@nil (@McpOutput Validator Payload Root Sig)),
             (@McpByzantineState
                Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert ReplayState)
               (cadence_byzantine_replay_actions watched_slot h rest),
             project_cadence_packets watched_slot source_packets,
             (@nil (timer_command (@McpTimer Validator))))).
        unfold cadence_event_replay_action.
        pose proof
          (f_equal (project_cadence_packets watched_slot) Hevent_packets)
          as Hprojected_packets.
        exact
          (f_equal
             (fun sent : list (Validator * McpMessageT) =>
                ((@nil (@McpOutput Validator Payload Root Sig)),
                 (@McpByzantineState
                    Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                    ReplayState)
                   (cadence_byzantine_replay_actions watched_slot h rest),
                 sent,
                 (@nil (timer_command (@McpTimer Validator)))))
             Hprojected_packets).
      }
      {
        exact Htarget_tag.
      }
    }
    split.
    {
      eapply
        (@cadence_network_projects_after_handler
           ev rest h
           source
           (source
              &: _tn_time .= event_time
              &: _tn_state .=
                   (@update_node_state SourceTimedParams
                      (tn_state source) h
                      (CadenceByzantineNodeState source_state'))
              &: _tn_packets .= (source_packets ++ tn_packets source)
              &: _tn_timers .=
                   (@apply_timer_commands SourceTimedParams
                      h source_commands (tn_timers source))
              &: (@_tn_started SourceTimedParams) .=
                   (h :: @tn_started SourceTimedParams source)
              &: _tn_next_id .= source_next')
           target
           (target
              &: _tn_time .= event_time
              &: _tn_state .=
                   (@update_node_state TargetTimedParams
                      (tn_state target) h
                      (McpByzantineState
                         (cadence_byzantine_replay_actions
                            watched_slot h rest)))
              &: _tn_packets .= (target_packets ++ tn_packets target)
              &: _tn_timers .=
                   (@apply_timer_commands TargetTimedParams
                      h [] (tn_timers target))
              &: (@_tn_started TargetTimedParams) .=
                   (h :: @tn_started TargetTimedParams target)
              &: _tn_next_id .= target_next')
           (CadenceByzantineNodeState source_state')
           (McpByzantineState
              (cadence_byzantine_replay_actions watched_slot h rest))).
      { exact Hhandler. }
      { exact Hprojects. }
      {
        exact
          (cadence_byzantine_state_projects_after_event
             ev rest source_state' Hbyzantine).
      }
      { repeat rewrite tn_time_set_tn_next_id.
        repeat rewrite tn_time_set_tn_started.
        repeat rewrite tn_time_set_tn_timers.
        repeat rewrite tn_time_set_tn_packets.
        repeat rewrite tn_time_set_tn_state.
        repeat rewrite tn_time_set_tn_time.
        reflexivity. }
      { repeat rewrite tn_started_set_tn_next_id.
        repeat rewrite tn_started_set_tn_started.
        exact
          (f_equal (fun started => h :: started)
             (cadence_projected_started Hprojects)). }
      { repeat rewrite tn_state_set_tn_next_id.
        repeat rewrite tn_state_set_tn_started.
        repeat rewrite tn_state_set_tn_timers.
        repeat rewrite tn_state_set_tn_packets.
        repeat rewrite tn_state_set_tn_state.
        reflexivity. }
      { repeat rewrite tn_state_set_tn_next_id.
        repeat rewrite tn_state_set_tn_started.
        repeat rewrite tn_state_set_tn_timers.
        repeat rewrite tn_state_set_tn_packets.
        repeat rewrite tn_state_set_tn_state.
        reflexivity. }
      {
        repeat rewrite tn_packets_set_tn_next_id.
        repeat rewrite tn_packets_set_tn_started.
        repeat rewrite tn_packets_set_tn_timers.
        repeat rewrite tn_packets_set_tn_packets.
        eapply cadence_packet_queue_projects_app.
        {
          eapply cadence_replay_tag_packets_projects.
          { exact Hsource_tag. }
          { exact Htarget_tag. }
        }
        { exact (cadence_projected_packets Hprojects). }
      }
      { repeat rewrite tn_timers_set_tn_next_id.
        repeat rewrite tn_timers_set_tn_started.
        repeat rewrite tn_timers_set_tn_timers.
        eapply cadence_apply_byzantine_source_timer_commands_projects.
        { exact Hbyzantine. }
        { exact (cadence_projected_timers Hprojects). }
      }
    }
    split.
    {
      intros v pv Houtput.
      change
        (h = v /\
         In (@MOutputFinalized Validator Payload Root Sig pv)
           (@nil (@McpOutput Validator Payload Root Sig))) in Houtput.
      destruct Houtput as [_ Houtput].
      contradiction.
    }
    split.
    {
      intros v opened _Hhonest Houtput.
      change
        (h = v /\
         In (@MOutputOpened Validator Payload Root Sig opened)
           (@nil (@McpOutput Validator Payload Root Sig))) in Houtput.
      destruct Houtput as [_ Houtput].
      contradiction.
    }
    split.
    {
      intros v deadline tm _Hhonest _Hwatched Hschedule.
      unfold event_schedules_timer in Hschedule.
      destruct Hschedule as [commands [Hcommands Hin]].
      cbn [event_timer_commands] in Hcommands.
      destruct Hcommands as [_ Hcommands].
      subst commands.
      inversion Hin.
    }
    split.
    {
      intros v s mb _Hhonest Houtput.
      cbn [event_outputs] in Houtput.
      destruct Houtput as [_ Houtput].
      contradiction.
    }
    {
      intros v mb cert _Hhonest.
      split; intros Hinput.
      {
        destruct Hinput as [now Hinput].
        pose proof
          (cadence_event_input_handler_node
             ev v (CInputMvbaDecision now watched_slot mb cert) Hinput)
          as Hinput_node.
        rewrite Hhandler in Hinput_node.
        inversion Hinput_node; subst.
        congruence.
      }
      {
        cbn [event_input] in Hinput.
        contradiction.
      }
    }
  Qed.

  Lemma cadence_honest_startup_step_projects
      (rest : list SourceEventT)
      (source source_after : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime) (h : Validator)
      (source_outputs : list CadenceOutputT)
      (source_packets : list (@timed_packet SourceTimedParams))
      (source_commands : list (timer_command CadenceTimerT)) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventStartup SourceTimedParams
            h source_outputs source_packets source_commands;
      |} in
    node_is_honest h = true ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    @timed_step SourceTimedParams source source_after source_event ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest source_after target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hhonest Hprojects Hstep.
    inversion Hstep; subst; try discriminate.
    all: try (destruct timer_commands0; discriminate).
    pose proof (cadence_projected_states Hprojects h) as Hnode.
    inversion Hnode; subst; try congruence.
    replace (tn_state source h) with
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData source0) in H8 by exact H.
    change
      (cadence_startup_handler
         validators conductor_config acs_decision_delay
         cadence_byzantine_startup_handler h
         (@CadenceHonestNodeState
            Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
            CadenceByzantineData source0) =
       (source_outputs, d, sent, source_commands)) in H8.
    cbn [cadence_startup_handler] in H8.
    destruct
      (cadence_honest_startup_handler
         validators conductor_config acs_decision_delay h source0)
      as [[[startup_outputs startup_state] startup_sent] startup_commands]
      eqn:Hstartup.
    inversion H8; subst; clear H8.
    pose proof
      (cadence_honest_startup_projects
         (me:=h) (source:=cls_chorus source0) (target:=target0)
         (source_local:=source0) (source':=startup_state)
         (source_outputs:=source_outputs) (source_sent:=sent)
         (source_commands:=source_commands)
         eq_refl H2 Hstartup) as Hstartup_projects.
    destruct Hstartup_projects as
      [Hstartup_sent [Hstartup_commands Hstartup_state]].
    assert
      (Hsent_projection :
        project_cadence_sent watched_slot sent =
          mcp_sent_for_slot watched_slot []).
    {
      cbn.
      exact Hstartup_sent.
    }
    pose proof
      (cadence_tag_packets_from_projects
         event_time (tn_next_id source) (tn_next_id target) h sent []
         Hsent_projection) as Htag_projects.
    rewrite H9 in Htag_projects.
    cbn in Htag_projects.
    exists
      (target
         &: _tn_time .= event_time
         &: _tn_state .=
              (@update_node_state TargetTimedParams
                 (tn_state target) h (McpHonestState target0))
         &: _tn_packets .= ([] ++ tn_packets target)
         &: _tn_timers .=
              (@apply_timer_commands TargetTimedParams
                 h [] (tn_timers target))
         &: (@_tn_started TargetTimedParams) .=
              (h :: @tn_started TargetTimedParams target)
         &: _tn_next_id .= tn_next_id target).
    exists
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventStartup TargetTimedParams h [] [] [];
      |}.
    split.
    {
      refine
        (@TimedStepStartup TargetTimedParams target event_time h []
           (McpHonestState target0) [] []
           [] (tn_next_id target) _ _ _ _).
      {
        exact
          (eq_ind
             (tn_time source) (fun t => t < event_time) H5
             (tn_time target) (cadence_projected_time Hprojects)).
      }
      {
        exact
          (eq_ind
             (tn_started source) (fun started => ~ In h started) H7
             (tn_started target) (cadence_projected_started Hprojects)).
      }
      {
        replace (tn_state target h) with
          (@McpHonestState
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
             ReplayState target0) by exact H0.
        cbn [TargetTimedParams CadenceProjectedMcpTimedParams
          McpTimedParams McpTimedProtocolParams mcp_startup_handler
          honest_startup_handler].
        reflexivity.
      }
      { reflexivity. }
    }
    split.
    {
      eapply
        (@cadence_network_projects_after_handler
           {|
             te_time := event_time;
             te_kind :=
               @TimedEventStartup SourceTimedParams
                 h source_outputs source_packets source_commands;
           |}
           rest h source
           (source
              &: _tn_time .= event_time
              &: _tn_state .=
                   (@update_node_state SourceTimedParams
                      (tn_state source) h
                      (CadenceHonestNodeState startup_state))
              &: _tn_packets .= (source_packets ++ tn_packets source)
              &: _tn_timers .=
                   (@apply_timer_commands SourceTimedParams
                      h source_commands (tn_timers source))
              &: (@_tn_started SourceTimedParams) .=
                   (h :: @tn_started SourceTimedParams source)
              &: _tn_next_id .= next_id')
           target
           (target
              &: _tn_time .= event_time
              &: _tn_state .=
                   (@update_node_state TargetTimedParams
                      (tn_state target) h (McpHonestState target0))
              &: _tn_packets .= ([] ++ tn_packets target)
              &: _tn_timers .=
                   (@apply_timer_commands TargetTimedParams
                      h [] (tn_timers target))
              &: (@_tn_started TargetTimedParams) .=
                   (h :: @tn_started TargetTimedParams target)
              &: _tn_next_id .= tn_next_id target)
           (CadenceHonestNodeState startup_state)
           (McpHonestState target0)).
      { reflexivity. }
      { exact Hprojects. }
      {
        eapply CadenceHonestNodeStateProjects.
        { exact Hhonest. }
        { exact Hstartup_state. }
      }
      { repeat rewrite tn_time_set_tn_next_id.
        repeat rewrite tn_time_set_tn_started.
        repeat rewrite tn_time_set_tn_timers.
        repeat rewrite tn_time_set_tn_packets.
        repeat rewrite tn_time_set_tn_state.
        repeat rewrite tn_time_set_tn_time.
        reflexivity. }
      { repeat rewrite tn_started_set_tn_next_id.
        repeat rewrite tn_started_set_tn_started.
        exact
          (f_equal (fun started => h :: started)
             (cadence_projected_started Hprojects)). }
      { repeat rewrite tn_state_set_tn_next_id.
        repeat rewrite tn_state_set_tn_started.
        repeat rewrite tn_state_set_tn_timers.
        repeat rewrite tn_state_set_tn_packets.
        repeat rewrite tn_state_set_tn_state.
        reflexivity. }
      { repeat rewrite tn_state_set_tn_next_id.
        repeat rewrite tn_state_set_tn_started.
        repeat rewrite tn_state_set_tn_timers.
        repeat rewrite tn_state_set_tn_packets.
        repeat rewrite tn_state_set_tn_state.
        reflexivity. }
      {
        repeat rewrite tn_packets_set_tn_next_id.
        repeat rewrite tn_packets_set_tn_started.
        repeat rewrite tn_packets_set_tn_timers.
        repeat rewrite tn_packets_set_tn_packets.
        eapply cadence_packet_queue_projects_app.
        { exact Htag_projects. }
        { exact (cadence_projected_packets Hprojects). }
      }
      {
        repeat rewrite tn_timers_set_tn_next_id.
        repeat rewrite tn_timers_set_tn_started.
        repeat rewrite tn_timers_set_tn_timers.
        eapply cadence_apply_timer_commands_projects.
        {
          rewrite Hstartup_commands.
          reflexivity.
        }
        { exact (cadence_projected_timers Hprojects). }
      }
    }
    split.
    {
      intros v pv Houtput.
      change
        (h = v /\
         In (@MOutputFinalized Validator Payload Root Sig pv)
           (@nil (@McpOutput Validator Payload Root Sig))) in Houtput.
      destruct Houtput as [_ Houtput].
      contradiction.
    }
    split.
    {
      intros v opened _Hhonest Houtput.
      change
        (h = v /\
         In (@MOutputOpened Validator Payload Root Sig opened)
           (@nil (@McpOutput Validator Payload Root Sig))) in Houtput.
      destruct Houtput as [_ Houtput].
      contradiction.
    }
    split.
    {
      intros v deadline tm _Hhonest _Hwatched Hschedule.
      unfold event_schedules_timer in Hschedule.
      destruct Hschedule as [commands [Hcommands Hin]].
      cbn [event_timer_commands] in Hcommands.
      destruct Hcommands as [_ Hcommands].
      subst commands.
      inversion Hin.
    }
    split.
    {
      intros v s mb _Hhonest Houtput.
      cbn [event_outputs] in Houtput.
      destruct Houtput as [_ Houtput].
      contradiction.
    }
    {
      intros v mb cert _Hhonest.
      split; intros Hinput.
      {
        destruct Hinput as [now Hinput].
        cbn [event_input] in Hinput.
        contradiction.
      }
      {
        cbn [event_input] in Hinput.
        contradiction.
      }
    }
  Qed.

  Lemma cadence_source_input_step_inv
      (net net' : @timed_network SourceTimedParams)
      (event_time : GlobalTime) (h : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (outputs : list CadenceOutputT)
      (packets : list (@timed_packet SourceTimedParams))
      (commands : list (timer_command CadenceTimerT)) :
    @timed_step SourceTimedParams net net'
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventInput SourceTimedParams
            h inp outputs packets commands;
      |} ->
    exists d sent next_id',
      tn_time net < event_time /\
      In h (tn_started net) /\
      @input_handlers SourceTimedParams
        h inp (tn_state net h) = (outputs, d, sent) /\
      @input_timer_commands SourceTimedParams
        h inp (tn_state net h) = commands /\
      @tag_packets_from SourceTimedParams
        event_time (tn_next_id net) h sent = (packets, next_id') /\
      net' =
        (net
           &: _tn_time .= event_time
           &: _tn_state .=
                (@update_node_state SourceTimedParams (tn_state net) h d)
           &: _tn_packets .= (packets ++ tn_packets net)
           &: _tn_timers .=
                (@apply_timer_commands SourceTimedParams
                   h commands (tn_timers net))
           &: _tn_next_id .= next_id').
  Proof.
    intros Hstep.
    inversion Hstep; subst; try discriminate.
    all: try (destruct timer_commands0; discriminate).
    all: exists d, sent, next_id'.
    all: repeat split; try assumption.
    all: try (destruct net; reflexivity).
    all: reflexivity.
  Qed.

  Lemma cadence_source_deliver_step_inv
      (net net' : @timed_network SourceTimedParams)
      (event_time : GlobalTime)
      (p : @timed_packet SourceTimedParams)
      (outputs : list CadenceOutputT)
      (new_packets : list (@timed_packet SourceTimedParams))
      (commands : list (timer_command CadenceTimerT)) :
    @timed_step SourceTimedParams net net'
      {|
        te_time := event_time;
        te_kind :=
          match commands with
          | [] => TimedEventDeliver p outputs new_packets
          | _ :: _ =>
              TimedEventDeliverTimers p outputs new_packets commands
          end;
      |} ->
    exists pre post d sent next_id',
      tn_time net < event_time /\
      tn_packets net = pre ++ p :: post /\
      In (tp_dst p) (tn_started net) /\
      @net_handlers SourceTimedParams
        (local_clock (tp_dst p) event_time)
        (tp_dst p) (tp_src p) (tp_body p)
        (tn_state net (tp_dst p)) =
        (outputs, d, sent) /\
      @net_timer_commands SourceTimedParams
        (local_clock (tp_dst p) event_time)
        (tp_dst p) (tp_src p) (tp_body p)
        (tn_state net (tp_dst p)) = commands /\
      @tag_packets_from SourceTimedParams
        event_time (tn_next_id net) (tp_dst p) sent =
        (new_packets, next_id') /\
      net' =
        (net
           &: _tn_time .= event_time
           &: _tn_state .=
                (@update_node_state SourceTimedParams
                   (tn_state net) (tp_dst p) d)
           &: _tn_packets .= (new_packets ++ pre ++ post)
           &: _tn_timers .=
                (@apply_timer_commands SourceTimedParams
                   (tp_dst p) commands (tn_timers net))
           &: _tn_next_id .= next_id').
  Proof.
    destruct commands as [|command commands].
    {
      cbn.
      intros Hstep.
      inversion Hstep; subst; try discriminate.
      destruct timer_commands0 as [|computed computed_commands]
        eqn:Htimer_commands.
      2: discriminate.
      inversion H0; subst.
      exists pre, post, d, sent, next_id'.
      repeat split; try assumption; try (destruct net; reflexivity).
    }
    cbn.
    intros Hstep.
    inversion Hstep; subst; try discriminate.
    destruct timer_commands0 as [|computed computed_commands]
      eqn:Htimer_commands.
    1: discriminate.
    inversion H0; subst.
    exists pre, post, d, sent, next_id'.
    repeat split; try assumption; try (destruct net; reflexivity).
  Qed.

  Lemma cadence_source_timer_step_inv
      (net net' : @timed_network SourceTimedParams)
      (event_time : GlobalTime) (h : Validator)
      (tm : CadenceTimerT)
      (outputs : list CadenceOutputT)
      (new_packets : list (@timed_packet SourceTimedParams))
      (commands : list (timer_command CadenceTimerT)) :
    @timed_step SourceTimedParams net net'
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventTimer SourceTimedParams
            h tm outputs new_packets commands;
      |} ->
    exists pre post scheduled d sent next_id',
      tn_time net < event_time /\
      tn_timers net = pre ++ scheduled :: post /\
      st_owner scheduled = h /\
      st_timer scheduled = tm /\
      In h (tn_started net) /\
      st_deadline scheduled <= local_clock h event_time /\
      @handle_timer SourceTimedParams
        (local_clock h event_time) h tm (tn_state net h) =
        (outputs, d, sent, commands) /\
      @tag_packets_from SourceTimedParams
        event_time (tn_next_id net) h sent =
        (new_packets, next_id') /\
      net' =
        (net
           &: _tn_time .= event_time
           &: _tn_state .=
                (@update_node_state SourceTimedParams
                   (tn_state net) h d)
           &: _tn_packets .= (new_packets ++ tn_packets net)
           &: _tn_timers .=
                (@apply_timer_commands SourceTimedParams
                   h commands (pre ++ post))
           &: _tn_next_id .= next_id').
  Proof.
    intros Hstep.
    inversion Hstep; subst; try discriminate.
    all: try (destruct timer_commands0; discriminate).
    exists pre, post, scheduled, d, sent, next_id'.
    repeat split; try assumption.
    all: try (destruct net; reflexivity).
    all: reflexivity.
  Qed.

  Lemma cadence_honest_deliver_matched_step_projects
      (rest : list SourceEventT)
      (source : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime)
      (source_packet : @timed_packet SourceTimedParams)
      (target_packet : @timed_packet TargetTimedParams)
      (source_prefix source_suffix :
        list (@timed_packet SourceTimedParams))
      (target_prefix target_suffix :
        list (@timed_packet TargetTimedParams))
      (source_local source_local' :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target_local target_local' : McpLocalStateT)
      (source_outputs : list CadenceOutputT)
      (target_outputs : list (@McpOutput Validator Payload Root Sig))
      (source_sent : list (Validator * CadenceMessageT))
      (target_sent : list (Validator * McpMessageT))
      (source_commands : list (timer_command CadenceTimerT))
      (source_packets : list (@timed_packet SourceTimedParams))
      (source_next' : nat) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind :=
          match source_commands with
          | [] =>
              TimedEventDeliver
                source_packet source_outputs source_packets
          | _ :: _ =>
              TimedEventDeliverTimers
                source_packet source_outputs source_packets source_commands
          end;
      |} in
    node_is_honest (tp_dst source_packet) = true ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    cadence_packet_projects
      (watched_slot:=watched_slot) source_packet target_packet ->
    cadence_packet_queue_projects (watched_slot:=watched_slot)
      (source_prefix ++ source_suffix) (target_prefix ++ target_suffix) ->
    tn_time source < event_time ->
    tn_packets source = source_prefix ++ source_packet :: source_suffix ->
    tn_packets target = target_prefix ++ target_packet :: target_suffix ->
    In (tp_dst source_packet) (tn_started source) ->
    tn_state source (tp_dst source_packet) =
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData source_local) ->
    tn_state target (tp_dst target_packet) =
      (@McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         ReplayState target_local) ->
    @tag_packets_from SourceTimedParams
      event_time (tn_next_id source) (tp_dst source_packet) source_sent =
      (source_packets, source_next') ->
    @net_handlers TargetTimedParams
      ((@local_time TargetTimedParams) (tp_dst target_packet) event_time)
      (tp_dst target_packet) (tp_src target_packet) (tp_body target_packet)
      (tn_state target (tp_dst target_packet)) =
      (target_outputs,
       @McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         ReplayState target_local',
       target_sent) ->
    @net_timer_commands TargetTimedParams
      ((@local_time TargetTimedParams) (tp_dst target_packet) event_time)
      (tp_dst target_packet) (tp_src target_packet) (tp_body target_packet)
      (tn_state target (tp_dst target_packet)) = [] ->
    project_cadence_sent watched_slot source_sent =
      mcp_sent_for_slot watched_slot target_sent ->
    project_cadence_timer_commands watched_slot source_commands = [] ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target_local' ->
    (forall pv,
      In (MOutputFinalized pv) target_outputs ->
      In (COutputChorus (MOutputFinalized pv)) source_outputs) ->
    (forall s,
      In (MOutputOpened s) target_outputs ->
      s = watched_slot /\
      In (COutputChorus (MOutputOpened watched_slot)) source_outputs) ->
    (forall s mb,
      In (MOutputMvbaPropose s mb) target_outputs ->
      In (COutputChorus (MOutputMvbaPropose s mb)) source_outputs) ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest
        (source
           &: _tn_time .= event_time
           &: _tn_state .=
                (@update_node_state SourceTimedParams
                   (tn_state source) (tp_dst source_packet)
                   (@CadenceHonestNodeState
                      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                      CadenceByzantineData source_local'))
           &: _tn_packets .=
                (source_packets ++ source_prefix ++ source_suffix)
           &: _tn_timers .=
                (@apply_timer_commands SourceTimedParams
                   (tp_dst source_packet) source_commands (tn_timers source))
           &: _tn_next_id .= source_next')
        target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_deliveries_project source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hhonest Hprojects Hpacket Hrest_packets Htime
      Hsource_queue Htarget_queue Hstarted Hsource_state Htarget_state
      Hsource_tag Htarget_handler Htarget_commands
      Hsent_projection Hcommands_projection Hlocal_projection
      Houtputs_projection Hopened_outputs_projection
      Hmvba_outputs_projection.
    destruct source_packet as
      [source_id source_sender source_src source_dst
       source_body source_sent_at].
    destruct target_packet as
      [target_id target_sender target_src target_dst
       target_body target_sent_at].
    cbn in *.
    pose proof Hpacket as Hdelivered_packet_projects.
    destruct Hpacket as
      [Hsender [Hsrc [Hdst [Hsent_at [Hbody Hwatched]]]]].
    cbn in Hsender, Hsrc, Hdst, Hsent_at, Hbody, Hwatched.
    subst target_sender target_src target_dst target_sent_at.
    set
      (source_packet :=
         @mkTimedPacket SourceTimedParams
           source_id source_sender source_src source_dst
           source_body source_sent_at) in *.
    set
      (target_packet :=
         @mkTimedPacket TargetTimedParams
           target_id source_sender source_src source_dst
           target_body source_sent_at) in *.
    set
      (target_commands :=
         @net_timer_commands TargetTimedParams
           ((@local_time TargetTimedParams) (tp_dst target_packet) event_time)
           (tp_dst target_packet) (tp_src target_packet)
           (tp_body target_packet)
           (tn_state target (tp_dst target_packet))) in *.
    destruct
      (@tag_packets_from TargetTimedParams
         event_time (tn_next_id target) (tp_dst source_packet) target_sent)
      as [target_packets target_next'] eqn:Htarget_tag.
    pose proof
      (cadence_tag_packets_from_projects
         event_time (tn_next_id source) (tn_next_id target)
         (tp_dst source_packet) source_sent target_sent
         Hsent_projection) as Htag_projection.
    unfold source_packet in Htarget_tag, Htag_projection.
    cbn in Htarget_tag, Htag_projection.
    rewrite Hsource_tag in Htag_projection.
    rewrite Htarget_tag in Htag_projection.
    cbn in Htag_projection.
    exists
      (target
         &: _tn_time .= event_time
         &: _tn_state .=
              (@update_node_state TargetTimedParams
                 (tn_state target) (tp_dst target_packet)
                 (@McpHonestState
                    Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                    ReplayState target_local'))
         &: _tn_packets .=
              (target_packets ++ target_prefix ++ target_suffix)
         &: _tn_timers .=
              (@apply_timer_commands TargetTimedParams
                 (tp_dst target_packet) target_commands (tn_timers target))
         &: _tn_next_id .= target_next').
    exists
      {|
        te_time := event_time;
        te_kind :=
          match target_commands with
          | [] =>
              @TimedEventDeliver TargetTimedParams
                target_packet target_outputs target_packets
          | _ :: _ =>
              @TimedEventDeliverTimers TargetTimedParams
                target_packet target_outputs target_packets target_commands
          end;
      |}.
    split.
    {
      unfold target_commands.
      eapply TimedStepDeliver.
      {
        exact
          (eq_ind
             (tn_time source) (fun t => t < event_time) Htime
             (tn_time target) (cadence_projected_time Hprojects)).
      }
      { exact Htarget_queue. }
      {
        exact
          (eq_ind
             (tn_started source)
             (fun started => In (tp_dst source_packet) started)
             Hstarted
             (tn_started target) (cadence_projected_started Hprojects)).
      }
      { exact Htarget_handler. }
      { exact Htarget_tag. }
    }
    split.
    {
      eapply
        (@cadence_network_projects_after_handler
           {|
             te_time := event_time;
             te_kind :=
               match source_commands with
               | [] =>
                   TimedEventDeliver
                     source_packet source_outputs source_packets
               | _ :: _ =>
                   TimedEventDeliverTimers
                     source_packet source_outputs source_packets
                     source_commands
               end;
           |}
           rest (tp_dst source_packet) source
           (source
              &: _tn_time .= event_time
              &: _tn_state .=
                   (@update_node_state SourceTimedParams
                      (tn_state source) (tp_dst source_packet)
                      (@CadenceHonestNodeState
                         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                         CadenceByzantineData source_local'))
              &: _tn_packets .=
                   (source_packets ++ source_prefix ++ source_suffix)
              &: _tn_timers .=
                   (@apply_timer_commands SourceTimedParams
                      (tp_dst source_packet) source_commands
                      (tn_timers source))
              &: _tn_next_id .= source_next')
           target
           (target
              &: _tn_time .= event_time
              &: _tn_state .=
                   (@update_node_state TargetTimedParams
                      (tn_state target) (tp_dst target_packet)
                      (@McpHonestState
                         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                         ReplayState target_local'))
              &: _tn_packets .=
                   (target_packets ++ target_prefix ++ target_suffix)
              &: _tn_timers .=
                   (@apply_timer_commands TargetTimedParams
                      (tp_dst target_packet) target_commands
                      (tn_timers target))
              &: _tn_next_id .= target_next')
           (@CadenceHonestNodeState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              CadenceByzantineData source_local')
           (@McpHonestState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              ReplayState target_local')).
      { destruct source_commands; reflexivity. }
      { exact Hprojects. }
      {
        eapply CadenceHonestNodeStateProjects.
        { exact Hhonest. }
        { exact Hlocal_projection. }
      }
      {
        repeat rewrite tn_time_set_tn_next_id.
        repeat rewrite tn_time_set_tn_timers.
        repeat rewrite tn_time_set_tn_packets.
        repeat rewrite tn_time_set_tn_state.
        repeat rewrite tn_time_set_tn_time.
        reflexivity.
      }
      {
        repeat rewrite tn_started_set_tn_next_id.
        repeat rewrite tn_started_set_tn_timers.
        repeat rewrite tn_started_set_tn_packets.
        repeat rewrite tn_started_set_tn_state.
        repeat rewrite tn_started_set_tn_time.
        exact (cadence_projected_started Hprojects).
      }
      {
        repeat rewrite tn_state_set_tn_next_id.
        repeat rewrite tn_state_set_tn_timers.
        repeat rewrite tn_state_set_tn_packets.
        repeat rewrite tn_state_set_tn_state.
        reflexivity.
      }
      {
        repeat rewrite tn_state_set_tn_next_id.
        repeat rewrite tn_state_set_tn_timers.
        repeat rewrite tn_state_set_tn_packets.
        repeat rewrite tn_state_set_tn_state.
        reflexivity.
      }
      {
        repeat rewrite tn_packets_set_tn_next_id.
        repeat rewrite tn_packets_set_tn_timers.
        repeat rewrite tn_packets_set_tn_packets.
        eapply cadence_packet_queue_projects_app.
        { exact Htag_projection. }
        { exact Hrest_packets. }
      }
      {
        repeat rewrite tn_timers_set_tn_next_id.
        repeat rewrite tn_timers_set_tn_timers.
        repeat rewrite tn_timers_set_tn_packets.
        repeat rewrite tn_timers_set_tn_state.
        repeat rewrite tn_timers_set_tn_time.
        change
          (cadence_timer_queue_projects
             (watched_slot:=watched_slot)
             (@apply_timer_commands SourceTimedParams
                (tp_dst source_packet) source_commands (tn_timers source))
             (@apply_timer_commands TargetTimedParams
                (tp_dst target_packet) target_commands (tn_timers target))).
        unfold target_commands.
        cbn.
        change
          (cadence_timer_queue_projects
             (watched_slot:=watched_slot)
             (@apply_timer_commands SourceTimedParams
                source_dst source_commands (tn_timers source))
             (@apply_timer_commands TargetTimedParams
                source_dst [] (tn_timers target))).
        eapply cadence_apply_timer_commands_projects.
        { exact Hcommands_projection. }
        { exact (cadence_projected_timers Hprojects). }
      }
    }
    split.
    {
      intros v pv Houtput.
      unfold target_commands in Houtput.
      cbn in Houtput.
      change
        (tp_dst target_packet = v /\
         In (MOutputFinalized pv) target_outputs) in Houtput.
      destruct Houtput as [Hv Houtput].
      subst v.
      destruct source_commands; cbn.
      all: split; [reflexivity |].
      all: exact (Houtputs_projection pv Houtput).
    }
    split.
    {
      intros v opened _Hhonest Houtput.
      unfold target_commands in Houtput.
      cbn in Houtput.
      change
        (tp_dst target_packet = v /\
         In (MOutputOpened opened) target_outputs) in Houtput.
      destruct Houtput as [Hv Houtput].
      subst v.
      destruct (Hopened_outputs_projection opened Houtput)
        as [Hopened Hsource_output].
      subst opened.
      split.
      {
        reflexivity.
      }
      {
        destruct source_commands; cbn.
        all: split; [reflexivity |].
        all: exact Hsource_output.
      }
    }
    split.
    {
      intros v deadline tm _Hhonest _Hwatched Hschedule.
      unfold event_schedules_timer in Hschedule.
      destruct Hschedule as [commands [Hcommands _]].
      unfold target_commands in Hcommands.
      cbn [event_timer_commands TargetTimedParams
        CadenceProjectedMcpTimedParams McpTimedParams
        McpTimedProtocolParams net_timer_commands] in Hcommands.
      change False in Hcommands.
      contradiction.
    }
    split.
    {
      intros source_packet' target_packet' _Hhonest
        Hsource_delivery Htarget_projects.
      assert (Hsource_same : source_packet = source_packet').
      {
        destruct source_commands;
          exact Hsource_delivery.
      }
      rewrite <- Hsource_same in Htarget_projects.
      exists target_packet.
      split.
      {
        destruct target_commands;
          reflexivity.
      }
      {
        eapply cadence_packet_projects_same_target_contents;
          eassumption.
      }
    }
    split.
    {
      intros v s mb _Hhonest Houtput.
      unfold target_commands in Houtput.
      cbn in Houtput.
      change
        (tp_dst target_packet = v /\
         In (MOutputMvbaPropose s mb) target_outputs) in Houtput.
      destruct Houtput as [Hv Houtput].
      subst v.
      destruct source_commands; cbn.
      all: split; [reflexivity |].
      all: exact (Hmvba_outputs_projection _ _ Houtput).
    }
    {
      intros v mb cert _Hhonest.
      split; intros Hinput.
      {
        destruct Hinput as [now Hinput].
        destruct source_commands;
          cbn [event_input] in Hinput;
          contradiction.
      }
      {
        destruct source_commands;
          cbn [event_input] in Hinput;
          contradiction.
      }
    }
  Qed.

  Lemma cadence_honest_deliver_stutter_step_projects
      (rest : list SourceEventT)
      (source : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime)
      (source_packet : @timed_packet SourceTimedParams)
      (source_prefix source_suffix :
        list (@timed_packet SourceTimedParams))
      (source_local source_local' :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target_local : McpLocalStateT)
      (source_outputs : list CadenceOutputT)
      (source_sent : list (Validator * CadenceMessageT))
      (source_commands : list (timer_command CadenceTimerT))
      (source_packets : list (@timed_packet SourceTimedParams))
      (source_next' : nat) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind :=
          match source_commands with
          | [] =>
              TimedEventDeliver
                source_packet source_outputs source_packets
          | _ :: _ =>
              TimedEventDeliverTimers
                source_packet source_outputs source_packets source_commands
          end;
      |} in
    node_is_honest (tp_dst source_packet) = true ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    cadence_packet_queue_projects (watched_slot:=watched_slot)
      (source_prefix ++ source_suffix) (tn_packets target) ->
    tn_time source < event_time ->
    tn_packets source = source_prefix ++ source_packet :: source_suffix ->
    tn_state source (tp_dst source_packet) =
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData source_local) ->
    tn_state target (tp_dst source_packet) =
      (@McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         ReplayState target_local) ->
    @tag_packets_from SourceTimedParams
      event_time (tn_next_id source) (tp_dst source_packet) source_sent =
      (source_packets, source_next') ->
    project_cadence_sent watched_slot source_sent = [] ->
    project_cadence_timer_commands watched_slot source_commands = [] ->
    project_cadence_packet_body watched_slot source_packet = None ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target_local ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest
        (source
           &: _tn_time .= event_time
           &: _tn_state .=
                (@update_node_state SourceTimedParams
                   (tn_state source) (tp_dst source_packet)
                   (@CadenceHonestNodeState
                      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                      CadenceByzantineData source_local'))
           &: _tn_packets .=
                (source_packets ++ source_prefix ++ source_suffix)
           &: _tn_timers .=
                (@apply_timer_commands SourceTimedParams
                   (tp_dst source_packet) source_commands (tn_timers source))
           &: _tn_next_id .= source_next')
        target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_deliveries_project source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hhonest Hprojects Hrest_packets Htime Hsource_queue
      Hsource_state Htarget_state Hsource_tag
      Hsent_projection Hcommands_projection Hpacket_unprojected
      Hlocal_projection.
    pose proof
      (cadence_tag_packets_from_projects
         event_time (tn_next_id source) (tn_next_id target)
         (tp_dst source_packet) source_sent [] Hsent_projection)
      as Htag_projection.
    rewrite Hsource_tag in Htag_projection.
    cbn in Htag_projection.
    exists (target &: _tn_time .= event_time).
    exists
      {|
        te_time := event_time;
        te_kind := TimedEventIdle;
      |}.
    split.
    {
      apply TimedStepTimeAdvance.
      exact
        (eq_ind
           (tn_time source) (fun t => t < event_time) Htime
           (tn_time target) (cadence_projected_time Hprojects)).
    }
    split.
    {
      eapply
        (@cadence_network_projects_after_source_handler
           {|
             te_time := event_time;
             te_kind :=
               match source_commands with
               | [] =>
                   TimedEventDeliver
                     source_packet source_outputs source_packets
               | _ :: _ =>
                   TimedEventDeliverTimers
                     source_packet source_outputs source_packets
                     source_commands
               end;
           |}
           rest (tp_dst source_packet) source
           (source
              &: _tn_time .= event_time
              &: _tn_state .=
                   (@update_node_state SourceTimedParams
                      (tn_state source) (tp_dst source_packet)
                      (@CadenceHonestNodeState
                         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                         CadenceByzantineData source_local'))
              &: _tn_packets .=
                   (source_packets ++ source_prefix ++ source_suffix)
              &: _tn_timers .=
                   (@apply_timer_commands SourceTimedParams
                      (tp_dst source_packet) source_commands
                      (tn_timers source))
              &: _tn_next_id .= source_next')
           target (target &: _tn_time .= event_time)
           (@CadenceHonestNodeState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              CadenceByzantineData source_local')).
      { destruct source_commands; reflexivity. }
      { exact Hprojects. }
      {
        rewrite Htarget_state.
        eapply CadenceHonestNodeStateProjects.
        { exact Hhonest. }
        { exact Hlocal_projection. }
      }
      {
        repeat rewrite tn_time_set_tn_next_id.
        repeat rewrite tn_time_set_tn_timers.
        repeat rewrite tn_time_set_tn_packets.
        repeat rewrite tn_time_set_tn_state.
        repeat rewrite tn_time_set_tn_time.
        reflexivity.
      }
      {
        repeat rewrite tn_started_set_tn_next_id.
        repeat rewrite tn_started_set_tn_timers.
        repeat rewrite tn_started_set_tn_packets.
        repeat rewrite tn_started_set_tn_state.
        repeat rewrite tn_started_set_tn_time.
        exact (cadence_projected_started Hprojects).
      }
      {
        repeat rewrite tn_state_set_tn_next_id.
        repeat rewrite tn_state_set_tn_timers.
        repeat rewrite tn_state_set_tn_packets.
        repeat rewrite tn_state_set_tn_state.
        reflexivity.
      }
      {
        rewrite tn_state_set_tn_time.
        reflexivity.
      }
      {
        repeat rewrite tn_packets_set_tn_next_id.
        repeat rewrite tn_packets_set_tn_timers.
        repeat rewrite tn_packets_set_tn_packets.
        rewrite tn_packets_set_tn_time.
        change
          (cadence_packet_queue_projects
             (source_packets ++ source_prefix ++ source_suffix)
             ([] ++ tn_packets target)).
        eapply cadence_packet_queue_projects_app.
        { exact Htag_projection. }
        { exact Hrest_packets. }
      }
      {
        repeat rewrite tn_timers_set_tn_next_id.
        repeat rewrite tn_timers_set_tn_timers.
        repeat rewrite tn_timers_set_tn_packets.
        repeat rewrite tn_timers_set_tn_state.
        repeat rewrite tn_timers_set_tn_time.
        change
          (cadence_timer_queue_projects
             (watched_slot:=watched_slot)
             (@apply_timer_commands SourceTimedParams
                (tp_dst source_packet) source_commands (tn_timers source))
             (@apply_timer_commands TargetTimedParams
                (tp_dst source_packet) [] (tn_timers target))).
        eapply cadence_apply_timer_commands_projects.
        { exact Hcommands_projection. }
        { exact (cadence_projected_timers Hprojects). }
      }
    }
    split.
    {
      intros v pv Houtput.
      change False in Houtput.
      contradiction.
    }
    split.
    {
      intros v s _Hhonest Houtput.
      change False in Houtput.
      contradiction.
    }
    split.
    {
      intros v deadline tm _Hhonest _Hwatched Hschedule.
      unfold event_schedules_timer in Hschedule.
      destruct Hschedule as [commands [Hcommands _]].
      cbn [event_timer_commands] in Hcommands.
      contradiction.
    }
    split.
    {
      intros source_packet' target_packet _Hhonest
        Hsource_delivery Htarget_projects.
      assert (Hsource_same : source_packet = source_packet').
      {
        destruct source_commands;
          exact Hsource_delivery.
      }
      rewrite <- Hsource_same in Htarget_projects.
      pose proof
        (cadence_packet_projects_body Htarget_projects) as Hprojected.
      rewrite Hpacket_unprojected in Hprojected.
      discriminate Hprojected.
    }
    split.
    {
      intros v s mb _Hhonest Houtput.
      cbn [event_outputs] in Houtput.
      contradiction.
    }
    {
      intros v mb cert _Hhonest.
      split; intros Hinput.
      {
        destruct Hinput as [now Hinput].
        destruct source_commands;
          cbn [event_input] in Hinput;
          contradiction.
      }
      {
        cbn [event_input] in Hinput.
        contradiction.
      }
    }
  Qed.

  Lemma cadence_step_projects_add_vacuous_chorus_timer_preserving_delivery
      (source_event : SourceEventT) (rest : list SourceEventT)
      (source_after : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams) :
    (forall v tm,
      node_is_honest v = true ->
      mcp_timer_for_slot watched_slot tm = true ->
      @event_timer SourceTimedParams v (CTimerChorus tm) source_event ->
      False) ->
    (exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest source_after target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_deliveries_project source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event) ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest source_after target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_timer_projects source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_deliveries_project source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    intros Hvacuous
      (target_after & target_event & Hstep & Hprojects
       & Hfinalizations & Hopenings & Hschedules & Hdeliveries
       & Hmvba_proposals & Hmvba_inputs).
    exists target_after, target_event.
    split.
    {
      exact Hstep.
    }
    split.
    {
      exact Hprojects.
    }
    split.
    {
      exact Hfinalizations.
    }
    split.
    {
      exact Hopenings.
    }
    split.
    {
      intros v tm Hhonest Hwatched Htimer.
      exfalso.
      exact (Hvacuous v tm Hhonest Hwatched Htimer).
    }
    split.
    {
      exact Hschedules.
    }
    split.
    {
      exact Hdeliveries.
    }
    split.
    {
      exact Hmvba_proposals.
    }
    {
      exact Hmvba_inputs.
    }
  Qed.

  Lemma cadence_honest_input_matched_step_projects
      (rest : list SourceEventT)
      (source : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime) (h : Validator)
      (source_input : @CadenceInput Validator Payload Root Sig MvbaCert)
      (target_input : @McpInput Validator Payload Root Sig MvbaCert)
      (source_local source_local' :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target_local target_local' : McpLocalStateT)
      (source_outputs : list CadenceOutputT)
      (target_outputs : list (@McpOutput Validator Payload Root Sig))
      (source_sent : list (Validator * CadenceMessageT))
      (target_sent : list (Validator * McpMessageT))
      (source_commands : list (timer_command CadenceTimerT))
      (source_packets : list (@timed_packet SourceTimedParams))
      (source_next' : nat) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventInput SourceTimedParams
            h source_input source_outputs source_packets source_commands;
      |} in
    node_is_honest h = true ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    tn_time source < event_time ->
    In h (tn_started source) ->
    tn_state source h =
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData source_local) ->
    tn_state target h =
      (@McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         ReplayState target_local) ->
    @tag_packets_from SourceTimedParams
      event_time (tn_next_id source) h source_sent =
      (source_packets, source_next') ->
    @input_handlers TargetTimedParams h target_input (tn_state target h) =
      (target_outputs,
       @McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         ReplayState target_local',
       target_sent) ->
    @input_timer_commands TargetTimedParams
      h target_input (tn_state target h) = [] ->
    project_cadence_sent watched_slot source_sent =
      mcp_sent_for_slot watched_slot target_sent ->
    project_cadence_timer_commands watched_slot source_commands = [] ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target_local' ->
    (forall pv,
      In (MOutputFinalized pv) target_outputs ->
      In (COutputChorus (MOutputFinalized pv)) source_outputs) ->
    (forall s,
      In (MOutputOpened s) target_outputs ->
      s = watched_slot /\
      In (COutputChorus (MOutputOpened watched_slot)) source_outputs) ->
    (forall s mb,
      In (MOutputMvbaPropose s mb) target_outputs ->
      In (COutputChorus (MOutputMvbaPropose s mb)) source_outputs) ->
    (forall now mb cert,
      source_input =
        CInputMvbaDecision now watched_slot mb cert ->
      target_input = MInputMvbaDecision watched_slot mb cert) ->
    (forall mb cert,
      target_input = MInputMvbaDecision watched_slot mb cert ->
      exists now,
        source_input =
          CInputMvbaDecision now watched_slot mb cert) ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest
        (source
           &: _tn_time .= event_time
           &: _tn_state .=
                (@update_node_state SourceTimedParams
                   (tn_state source) h
                   (@CadenceHonestNodeState
                      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                      CadenceByzantineData source_local'))
           &: _tn_packets .= (source_packets ++ tn_packets source)
           &: _tn_timers .=
                (@apply_timer_commands SourceTimedParams
                   h source_commands (tn_timers source))
           &: _tn_next_id .= source_next')
        target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hhonest Hprojects Htime Hstarted
      Hsource_state Htarget_state Hsource_tag
      Htarget_handler Htarget_commands
      Hsent_projection Hcommands_projection Hlocal_projection
      Houtputs_projection Hopened_outputs_projection
      Hmvba_outputs_projection Hmvba_input_projection
      Hmvba_input_reflection.
    destruct
      (@tag_packets_from TargetTimedParams
         event_time (tn_next_id target) h target_sent)
      as [target_packets target_next'] eqn:Htarget_tag.
    pose proof
      (cadence_tag_packets_from_projects
         event_time (tn_next_id source) (tn_next_id target)
         h source_sent target_sent Hsent_projection) as Htag_projection.
    rewrite Hsource_tag, Htarget_tag in Htag_projection.
    cbn in Htag_projection.
    exists
      (target
         &: _tn_time .= event_time
         &: _tn_state .=
              (@update_node_state TargetTimedParams
                 (tn_state target) h
                 (@McpHonestState
                    Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                    ReplayState target_local'))
         &: _tn_packets .= (target_packets ++ tn_packets target)
         &: _tn_next_id .= target_next').
    exists
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventInput TargetTimedParams
            h target_input target_outputs target_packets [];
      |}.
    split.
    {
      eapply TimedStepInput.
      {
        exact
          (eq_ind
             (tn_time source) (fun t => t < event_time) Htime
             (tn_time target) (cadence_projected_time Hprojects)).
      }
      {
        exact
          (eq_ind
             (tn_started source) (fun started => In h started) Hstarted
             (tn_started target) (cadence_projected_started Hprojects)).
      }
      { exact Htarget_handler. }
      { exact Htarget_commands. }
      { exact Htarget_tag. }
    }
    split.
    {
      eapply
        (@cadence_network_projects_after_handler
           {|
             te_time := event_time;
             te_kind :=
               @TimedEventInput SourceTimedParams
                 h source_input source_outputs source_packets source_commands;
           |}
           rest h source
           (source
              &: _tn_time .= event_time
              &: _tn_state .=
                   (@update_node_state SourceTimedParams
                      (tn_state source) h
                      (@CadenceHonestNodeState
                         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                         CadenceByzantineData source_local'))
              &: _tn_packets .= (source_packets ++ tn_packets source)
              &: _tn_timers .=
                   (@apply_timer_commands SourceTimedParams
                      h source_commands (tn_timers source))
              &: _tn_next_id .= source_next')
           target
           (target
              &: _tn_time .= event_time
              &: _tn_state .=
                   (@update_node_state TargetTimedParams
                      (tn_state target) h
                      (@McpHonestState
                         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                         ReplayState target_local'))
              &: _tn_packets .= (target_packets ++ tn_packets target)
              &: _tn_next_id .= target_next')
           (@CadenceHonestNodeState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              CadenceByzantineData source_local')
           (@McpHonestState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              ReplayState target_local')).
      { reflexivity. }
      { exact Hprojects. }
      {
        eapply CadenceHonestNodeStateProjects.
        { exact Hhonest. }
        { exact Hlocal_projection. }
      }
      {
        repeat rewrite tn_time_set_tn_next_id.
        repeat rewrite tn_time_set_tn_timers.
        repeat rewrite tn_time_set_tn_packets.
        repeat rewrite tn_time_set_tn_state.
        repeat rewrite tn_time_set_tn_time.
        reflexivity.
      }
      {
        repeat rewrite tn_started_set_tn_next_id.
        repeat rewrite tn_started_set_tn_timers.
        repeat rewrite tn_started_set_tn_packets.
        repeat rewrite tn_started_set_tn_state.
        repeat rewrite tn_started_set_tn_time.
        exact (cadence_projected_started Hprojects).
      }
      {
        repeat rewrite tn_state_set_tn_next_id.
        repeat rewrite tn_state_set_tn_timers.
        repeat rewrite tn_state_set_tn_packets.
        repeat rewrite tn_state_set_tn_state.
        reflexivity.
      }
      {
        repeat rewrite tn_state_set_tn_next_id.
        repeat rewrite tn_state_set_tn_packets.
        repeat rewrite tn_state_set_tn_state.
        reflexivity.
      }
      {
        repeat rewrite tn_packets_set_tn_next_id.
        repeat rewrite tn_packets_set_tn_timers.
        repeat rewrite tn_packets_set_tn_packets.
        eapply cadence_packet_queue_projects_app.
        { exact Htag_projection. }
        { exact (cadence_projected_packets Hprojects). }
      }
      {
        repeat rewrite tn_timers_set_tn_next_id.
        repeat rewrite tn_timers_set_tn_timers.
        repeat rewrite tn_timers_set_tn_packets.
        repeat rewrite tn_timers_set_tn_state.
        repeat rewrite tn_timers_set_tn_time.
        change
          (cadence_timer_queue_projects
             (watched_slot:=watched_slot)
             (@apply_timer_commands SourceTimedParams
                h source_commands (tn_timers source))
             (@apply_timer_commands TargetTimedParams
                h [] (tn_timers target))).
        eapply cadence_apply_timer_commands_projects.
        { exact Hcommands_projection. }
        { exact (cadence_projected_timers Hprojects). }
      }
    }
    split.
    {
      intros v pv Houtput.
      change
        (h = v /\ In (MOutputFinalized pv) target_outputs) in Houtput.
      destruct Houtput as [Hhv Houtput].
      subst v.
      split; [reflexivity |].
      exact (Houtputs_projection pv Houtput).
    }
    split.
    {
      intros v s _Hhonest Houtput.
      change (h = v /\ In (MOutputOpened s) target_outputs) in Houtput.
      destruct Houtput as [Hhv Houtput].
      subst v.
      destruct (Hopened_outputs_projection s Houtput)
        as [Hs Hsource_output].
      subst s.
      split.
      {
        reflexivity.
      }
      {
        split; [reflexivity |].
        exact Hsource_output.
      }
    }
    split.
    {
      intros v deadline tm _Hhonest _Hwatched Hschedule.
      unfold event_schedules_timer in Hschedule.
      destruct Hschedule as [commands [Hcommands Hin]].
      cbn [event_timer_commands] in Hcommands.
      destruct Hcommands as [_ Hcommands].
      subst commands.
      inversion Hin.
    }
    split.
    {
      intros v s mb _Hhonest Houtput.
      change
        (h = v /\ In (MOutputMvbaPropose s mb) target_outputs)
        in Houtput.
      destruct Houtput as [Hhv Houtput].
      subst v.
      split.
      {
        reflexivity.
      }
      {
        exact (Hmvba_outputs_projection s mb Houtput).
      }
    }
    {
      intros v mb cert _Hhonest.
      split.
      {
        intros [now Hinput].
        change
          (h = v /\
           source_input =
             CInputMvbaDecision now watched_slot mb cert)
          in Hinput.
        destruct Hinput as [Hhv Hinput].
        subst v.
        change
          (h = h /\
           target_input = MInputMvbaDecision watched_slot mb cert).
        split.
        {
          reflexivity.
        }
        {
          exact (Hmvba_input_projection now mb cert Hinput).
        }
      }
      {
        intros Hinput.
        change
          (h = v /\
           target_input = MInputMvbaDecision watched_slot mb cert)
          in Hinput.
        destruct Hinput as [Hhv Hinput].
        subst v.
        destruct (Hmvba_input_reflection mb cert Hinput)
          as [now Hsource_input].
        exists now.
        change
          (h = h /\
           source_input =
             CInputMvbaDecision now watched_slot mb cert).
        split.
        {
          reflexivity.
        }
        {
          exact Hsource_input.
        }
      }
    }
  Qed.

  Lemma cadence_honest_input_stutter_step_projects
      (rest : list SourceEventT)
      (source : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime) (h : Validator)
      (source_input : @CadenceInput Validator Payload Root Sig MvbaCert)
      (source_local source_local' :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target_local : McpLocalStateT)
      (source_outputs : list CadenceOutputT)
      (source_sent : list (Validator * CadenceMessageT))
      (source_commands : list (timer_command CadenceTimerT))
      (source_packets : list (@timed_packet SourceTimedParams))
      (source_next' : nat) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventInput SourceTimedParams
            h source_input source_outputs source_packets source_commands;
      |} in
    node_is_honest h = true ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    tn_time source < event_time ->
    tn_state source h =
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData source_local) ->
    tn_state target h =
      (@McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         ReplayState target_local) ->
    @tag_packets_from SourceTimedParams
      event_time (tn_next_id source) h source_sent =
      (source_packets, source_next') ->
    project_cadence_sent watched_slot source_sent = [] ->
    project_cadence_timer_commands watched_slot source_commands = [] ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target_local ->
    (forall now mb cert,
      source_input <>
        CInputMvbaDecision now watched_slot mb cert) ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest
        (source
           &: _tn_time .= event_time
           &: _tn_state .=
                (@update_node_state SourceTimedParams
                   (tn_state source) h
                   (@CadenceHonestNodeState
                      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                      CadenceByzantineData source_local'))
           &: _tn_packets .= (source_packets ++ tn_packets source)
           &: _tn_timers .=
                (@apply_timer_commands SourceTimedParams
                   h source_commands (tn_timers source))
           &: _tn_next_id .= source_next')
        target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hhonest Hprojects Htime Hsource_state Htarget_state
      Hsource_tag Hsent_projection Hcommands_projection Hlocal_projection.
      intros Hnot_mvba.
    pose proof
      (cadence_tag_packets_from_projects
         event_time (tn_next_id source) (tn_next_id target)
         h source_sent [] Hsent_projection) as Htag_projection.
    rewrite Hsource_tag in Htag_projection.
    cbn in Htag_projection.
    exists (target &: _tn_time .= event_time).
    exists
      {|
        te_time := event_time;
        te_kind := TimedEventIdle;
      |}.
    split.
    {
      apply TimedStepTimeAdvance.
      exact
        (eq_ind
           (tn_time source) (fun t => t < event_time) Htime
           (tn_time target) (cadence_projected_time Hprojects)).
    }
    split.
    {
      eapply
        (@cadence_network_projects_after_source_handler
           {|
             te_time := event_time;
             te_kind :=
               @TimedEventInput SourceTimedParams
                 h source_input source_outputs source_packets source_commands;
           |}
           rest h source
           (source
              &: _tn_time .= event_time
              &: _tn_state .=
                   (@update_node_state SourceTimedParams
                      (tn_state source) h
                      (@CadenceHonestNodeState
                         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                         CadenceByzantineData source_local'))
              &: _tn_packets .= (source_packets ++ tn_packets source)
              &: _tn_timers .=
                   (@apply_timer_commands SourceTimedParams
                      h source_commands (tn_timers source))
              &: _tn_next_id .= source_next')
           target
           (target &: _tn_time .= event_time)
           (@CadenceHonestNodeState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              CadenceByzantineData source_local')).
      { reflexivity. }
      { exact Hprojects. }
      {
        rewrite Htarget_state.
        eapply CadenceHonestNodeStateProjects.
        { exact Hhonest. }
        { exact Hlocal_projection. }
      }
      {
        repeat rewrite tn_time_set_tn_next_id.
        repeat rewrite tn_time_set_tn_timers.
        repeat rewrite tn_time_set_tn_packets.
        repeat rewrite tn_time_set_tn_state.
        repeat rewrite tn_time_set_tn_time.
        reflexivity.
      }
      {
        repeat rewrite tn_started_set_tn_next_id.
        repeat rewrite tn_started_set_tn_timers.
        repeat rewrite tn_started_set_tn_packets.
        repeat rewrite tn_started_set_tn_state.
        repeat rewrite tn_started_set_tn_time.
        exact (cadence_projected_started Hprojects).
      }
      {
        repeat rewrite tn_state_set_tn_next_id.
        repeat rewrite tn_state_set_tn_timers.
        repeat rewrite tn_state_set_tn_packets.
        repeat rewrite tn_state_set_tn_state.
        reflexivity.
      }
      {
        repeat rewrite tn_state_set_tn_time.
        reflexivity.
      }
      {
        repeat rewrite tn_packets_set_tn_next_id.
        repeat rewrite tn_packets_set_tn_timers.
        repeat rewrite tn_packets_set_tn_packets.
        repeat rewrite tn_packets_set_tn_state.
        repeat rewrite tn_packets_set_tn_time.
        change
          (cadence_packet_queue_projects
             (source_packets ++ tn_packets source)
             ([] ++ tn_packets target)).
        eapply cadence_packet_queue_projects_app.
        { exact Htag_projection. }
        { exact (cadence_projected_packets Hprojects). }
      }
      {
        repeat rewrite tn_timers_set_tn_next_id.
        repeat rewrite tn_timers_set_tn_timers.
        repeat rewrite tn_timers_set_tn_packets.
        repeat rewrite tn_timers_set_tn_state.
        repeat rewrite tn_timers_set_tn_time.
        change
          (cadence_timer_queue_projects
             (watched_slot:=watched_slot)
             (@apply_timer_commands SourceTimedParams
                h source_commands (tn_timers source))
             (@apply_timer_commands TargetTimedParams
                h [] (tn_timers target))).
        eapply cadence_apply_timer_commands_projects.
        { exact Hcommands_projection. }
        { exact (cadence_projected_timers Hprojects). }
      }
    }
    split.
    {
      intros v pv Houtput.
      change False in Houtput.
      contradiction.
    }
    split.
    {
      intros v s _Hhonest Houtput.
      cbn [event_outputs] in Houtput.
      exact (False_rect _ Houtput).
    }
    split.
    {
      intros v deadline tm _Hhonest _Hwatched Hschedule.
      unfold event_schedules_timer in Hschedule.
      destruct Hschedule as [commands [Hcommands _]].
      cbn [event_timer_commands] in Hcommands.
      contradiction.
    }
    split.
    {
      intros v s mb _Hhonest Houtput.
      cbn [event_outputs] in Houtput.
      contradiction.
    }
    {
      intros v mb cert _Hhonest.
      split; intros Hinput.
      {
        destruct Hinput as [now Hinput].
        change
          (h = v /\
           source_input =
             CInputMvbaDecision now watched_slot mb cert)
          in Hinput.
        destruct Hinput as [_ Hinput].
        exact (Hnot_mvba now mb cert Hinput).
      }
      {
        cbn [event_input] in Hinput.
        contradiction.
      }
    }
  Qed.

  Lemma cadence_honest_input_step_projects
      (rest : list SourceEventT)
      (source source_after : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime) (h : Validator)
      (source_input : @CadenceInput Validator Payload Root Sig MvbaCert)
      (source_outputs : list CadenceOutputT)
      (source_packets : list (@timed_packet SourceTimedParams))
      (source_commands : list (timer_command CadenceTimerT)) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventInput SourceTimedParams
            h source_input source_outputs source_packets source_commands;
      |} in
    node_is_honest h = true ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    @timed_step SourceTimedParams source source_after source_event ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest source_after target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hhonest Hprojects Hstep.
    destruct
      (cadence_source_input_step_inv Hstep)
      as [source_state' [source_sent [source_next'
        [Htime [Hstarted [Hsource_handler
          [Hsource_commands [Hsource_tag Hsource_after]]]]]]]].
    subst source_after.
    pose proof (cadence_projected_states Hprojects h) as Hnode.
    inversion Hnode; subst; try congruence.
    replace (tn_state source h) with
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData source0)
      in Hsource_handler by exact H.
    change
      (cadence_input_handler
         validators decrypt_share recover_proposals fast_certificate_shares
         sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate
         valid_mvba_input valid_mvba_certificate
         conductor_config acs_decision_delay
         cadence_byzantine_input_handler
         h source_input
           (@CadenceHonestNodeState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              CadenceByzantineData source0) =
       (source_outputs, source_state', source_sent)) in Hsource_handler.
    destruct source_input as [proposal | now decided_slot mb cert].
    {
      cbn [cadence_input_handler cadence_honest_input_handler]
        in Hsource_handler.
      fold
        (run_honest_input h (MInputProposal proposal)
           (cls_chorus source0)) in Hsource_handler.
      destruct
        (run_honest_input h (MInputProposal proposal)
           (cls_chorus source0))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      inversion Hsource_handler;
        subst source_outputs source_state' source_sent;
        clear Hsource_handler.
      assert
        (Hsource_commands :
          @input_timer_commands SourceTimedParams
            h (CInputProposal proposal) (tn_state source h) = []).
      {
        replace (tn_state source h) with
          (@CadenceHonestNodeState
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
             CadenceByzantineData source0) by exact H.
        change
          (@cadence_input_timer_commands
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert CadenceByzantineData _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares
             sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate
             valid_mvba_input valid_mvba_certificate
             conductor_config acs_decision_delay
             h (CInputProposal proposal)
             (@CadenceHonestNodeState
                Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                CadenceByzantineData source0) = []).
        cbn [cadence_input_timer_commands].
        unfold cadence_honest_input_timer_commands.
        unfold cadence_honest_input_handler_full.
        fold
          (run_honest_input h (MInputProposal proposal)
             (cls_chorus source0)).
        rewrite Hmcp.
        reflexivity.
      }
      rewrite Hsource_commands in Hprojects, Hstep |- *.
      destruct
        (decide (proposal_slot proposal = watched_slot))
        as [Hslot | Hslot].
      {
        destruct
          (run_honest_input h (MInputProposal proposal) target0)
          as [[target_outputs target'] target_sent] eqn:Htarget.
        assert
          (Hsource_full :
            @cadence_honest_input_handler_full
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCert MvbaCert _ _ _
              validators decrypt_share recover_proposals fast_certificate_shares
              sign_fallback_entry sign_commit_entries
              valid_commit_vote valid_fast_commit_certificate
              valid_mvba_input valid_mvba_certificate
              conductor_config acs_decision_delay
              h (CInputProposal proposal) source0 =
            (List.map COutputChorus mcp_outputs,
             {|
               cls_chorus := chorus';
               cls_conductor := cls_conductor source0;
               cls_acs := cls_acs source0;
             |},
             wrap_mcp_sent mcp_sent,
             [])).
        {
          unfold cadence_honest_input_handler_full.
          fold
            (run_honest_input h (MInputProposal proposal)
               (cls_chorus source0)).
          rewrite Hmcp.
          reflexivity.
        }
        pose proof
          (cadence_honest_input_proposal_full_projects
             h proposal source0
             (source_local':=
                {|
                  cls_chorus := chorus';
                  cls_conductor := cls_conductor source0;
                  cls_acs := cls_acs source0;
                |})
             (target:=target0) (target':=target')
             (source_outputs:=List.map COutputChorus mcp_outputs)
             (target_outputs:=target_outputs)
             (source_sent:=wrap_mcp_sent mcp_sent)
             (target_sent:=target_sent)
             (source_commands:=[])
             Hslot H2 Hsource_full Htarget) as Hfull_projects.
        destruct Hfull_projects as
          [Hsent_projection
            [Hcommands_projection
              [Hlocal_projection
                [Houtputs_projection
                  [Hopened_outputs_projection Hmvba_outputs_projection]]]]].
        eapply
          (cadence_honest_input_matched_step_projects
             (source_local:=source0)
             (target_local:=target0)
             (target_local':=target')
             (target_outputs:=target_outputs)
             (target_sent:=target_sent)
             (source_commands:=[])
             (target_input:=MInputProposal proposal)
             {|
               cls_chorus := chorus';
               cls_conductor := cls_conductor source0;
               cls_acs := cls_acs source0;
             |}
             (wrap_mcp_sent mcp_sent)).
        { exact Hhonest. }
        { exact Hprojects. }
        { exact Htime. }
        { exact Hstarted. }
        { symmetry. exact H. }
        { symmetry. exact H0. }
        { exact Hsource_tag. }
        {
          replace (tn_state target h) with
            (@McpHonestState
               Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
               ReplayState target0) by exact H0.
          change
            (@mcp_input_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ReplayState _ _ _
               validators decrypt_share recover_proposals fast_certificate_shares
               sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate
               valid_mvba_input valid_mvba_certificate
               (@cadence_replay_byzantine_input_handler
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert)
               h (MInputProposal proposal)
               (@McpHonestState
                  Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                  ReplayState target0) =
             (target_outputs,
              @McpHonestState
                Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                ReplayState target',
              target_sent)).
          cbn [mcp_input_handler].
          fold
            (run_honest_input h (MInputProposal proposal) target0).
          rewrite Htarget.
          reflexivity.
        }
        {
          replace (tn_state target h) with
            (@McpHonestState
               Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
               ReplayState target0) by exact H0.
          change
            (@mcp_input_timer_commands
               Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
               MvbaCert ReplayState _
               network_delta phase_gap clock_epsilon
               h (MInputProposal proposal)
               (@McpHonestState
                  Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                  ReplayState target0) = []).
          cbn [mcp_input_timer_commands honest_input_timer_commands].
          reflexivity.
        }
        { exact Hsent_projection. }
        { exact Hcommands_projection. }
        { exact Hlocal_projection. }
        { exact Houtputs_projection. }
        { exact Hopened_outputs_projection. }
        { exact Hmvba_outputs_projection. }
        {
          intros now' mb' cert' Hinput.
          discriminate Hinput.
        }
        {
          intros mb' cert' Hinput.
          discriminate Hinput.
        }
      }
      {
        assert
          (Hsource_full :
            @cadence_honest_input_handler_full
              Validator Payload Root Chunk MerkleProof Share Sig
              FastCommitCert MvbaCert _ _ _
              validators decrypt_share recover_proposals fast_certificate_shares
              sign_fallback_entry sign_commit_entries
              valid_commit_vote valid_fast_commit_certificate
              valid_mvba_input valid_mvba_certificate
              conductor_config acs_decision_delay
              h (CInputProposal proposal) source0 =
            (List.map COutputChorus mcp_outputs,
             {|
               cls_chorus := chorus';
               cls_conductor := cls_conductor source0;
               cls_acs := cls_acs source0;
             |},
             wrap_mcp_sent mcp_sent,
             [])).
        {
          unfold cadence_honest_input_handler_full.
          fold
            (run_honest_input h (MInputProposal proposal)
               (cls_chorus source0)).
          rewrite Hmcp.
          reflexivity.
        }
        pose proof
          (cadence_honest_input_proposal_other_full_stutters
             h proposal source0
             (source_local':=
                {|
                  cls_chorus := chorus';
                  cls_conductor := cls_conductor source0;
                  cls_acs := cls_acs source0;
                |})
             (target:=target0)
             (source_outputs:=List.map COutputChorus mcp_outputs)
             (source_sent:=wrap_mcp_sent mcp_sent)
             (source_commands:=[])
             Hslot H2 Hsource_full) as Hfull_stutters.
        destruct Hfull_stutters as
          [Hsent_projection
            [Hcommands_projection Hlocal_projection]].
        eapply
          (cadence_honest_input_stutter_step_projects
             (source_local:=source0)
             (target_local:=target0)
             (source_outputs:=List.map COutputChorus mcp_outputs)
             (source_commands:=[])
             (source_packets:=source_packets)
             (source_next':=source_next')
             {|
               cls_chorus := chorus';
               cls_conductor := cls_conductor source0;
               cls_acs := cls_acs source0;
             |}
             (wrap_mcp_sent mcp_sent)).
        { exact Hhonest. }
        { exact Hprojects. }
        { exact Htime. }
        { symmetry. exact H. }
        { symmetry. exact H0. }
        { exact Hsource_tag. }
        { exact Hsent_projection. }
        { exact Hcommands_projection. }
        { exact Hlocal_projection. }
        {
          intros now' mb' cert' Hinput.
          discriminate Hinput.
        }
      }
    }
    {
      cbn [cadence_input_handler cadence_honest_input_handler]
        in Hsource_handler.
      fold
        (run_honest_input h
           (MInputMvbaDecision decided_slot mb cert)
           (cls_chorus source0)) in Hsource_handler.
      destruct
        (run_honest_input h
           (MInputMvbaDecision decided_slot mb cert)
           (cls_chorus source0))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
      destruct
        (cadence_finish_chorus_step
         (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
           validators conductor_config acs_decision_delay
           h now mcp_outputs chorus'
           (cls_conductor source0) (cls_acs source0))
        as [[[finished_outputs finished_state] routed_sent] routed_commands]
        eqn:Hfinish.
      inversion Hsource_handler;
        subst source_outputs source_state' source_sent;
        clear Hsource_handler.
      assert
        (Hsource_commands :
          @input_timer_commands SourceTimedParams
            h (CInputMvbaDecision now decided_slot mb cert)
            (tn_state source h) = routed_commands).
      {
        replace (tn_state source h) with
          (@CadenceHonestNodeState
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
             CadenceByzantineData source0) by exact H.
        change
          (@cadence_input_timer_commands
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert CadenceByzantineData _ _ _
             validators decrypt_share recover_proposals fast_certificate_shares
             sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate
             valid_mvba_input valid_mvba_certificate
             conductor_config acs_decision_delay
             h (CInputMvbaDecision now decided_slot mb cert)
             (@CadenceHonestNodeState
                Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                CadenceByzantineData source0) = routed_commands).
        cbn [cadence_input_timer_commands].
        unfold cadence_honest_input_timer_commands.
        unfold cadence_honest_input_handler_full.
        fold
          (run_honest_input h
             (MInputMvbaDecision decided_slot mb cert)
             (cls_chorus source0)).
        rewrite Hmcp.
        rewrite Hfinish.
        reflexivity.
      }
      rewrite Hsource_commands in Hprojects, Hstep |- *.
      assert
        (Hsource_full :
          @cadence_honest_input_handler_full
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert _ _ _
            validators decrypt_share recover_proposals fast_certificate_shares
            sign_fallback_entry sign_commit_entries
            valid_commit_vote valid_fast_commit_certificate
            valid_mvba_input valid_mvba_certificate
            conductor_config acs_decision_delay
            h (CInputMvbaDecision now decided_slot mb cert) source0 =
          (finished_outputs,
           finished_state,
           wrap_mcp_sent mcp_sent ++ routed_sent,
           routed_commands)).
      {
        unfold cadence_honest_input_handler_full.
        fold
          (run_honest_input h
             (MInputMvbaDecision decided_slot mb cert)
             (cls_chorus source0)).
        rewrite Hmcp.
        rewrite Hfinish.
        reflexivity.
      }
      destruct
        (decide (decided_slot = watched_slot))
        as [Hslot | Hslot].
      {
        subst decided_slot.
        destruct
          (run_honest_input h
             (MInputMvbaDecision watched_slot mb cert) target0)
          as [[target_outputs target'] target_sent] eqn:Htarget.
        pose proof
          (cadence_honest_input_mvba_full_projects
             h now mb cert source0
             (source_local':=finished_state)
             (target:=target0) (target':=target')
             (source_outputs:=finished_outputs)
             (target_outputs:=target_outputs)
             (source_sent:=wrap_mcp_sent mcp_sent ++ routed_sent)
             (target_sent:=target_sent)
             (source_commands:=routed_commands)
             H2 Hsource_full Htarget) as Hfull_projects.
        destruct Hfull_projects as
          [Hsent_projection
            [Hcommands_projection
              [Hlocal_projection
                [Houtputs_projection
                  [Hopened_outputs_projection Hmvba_outputs_projection]]]]].
        eapply
          (cadence_honest_input_matched_step_projects
             (source_local:=source0)
             (target_local:=target0)
             (target_local':=target')
             (target_outputs:=target_outputs)
             (target_sent:=target_sent)
             (source_commands:=routed_commands)
             (target_input:=MInputMvbaDecision watched_slot mb cert)
             finished_state
             (wrap_mcp_sent mcp_sent ++ routed_sent)).
        { exact Hhonest. }
        { exact Hprojects. }
        { exact Htime. }
        { exact Hstarted. }
        { symmetry. exact H. }
        { symmetry. exact H0. }
        { exact Hsource_tag. }
        {
          replace (tn_state target h) with
            (@McpHonestState
               Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
               ReplayState target0) by exact H0.
          change
            (@mcp_input_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert ReplayState _ _ _
               validators decrypt_share recover_proposals fast_certificate_shares
               sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate
               valid_mvba_input valid_mvba_certificate
               (@cadence_replay_byzantine_input_handler
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert)
               h (MInputMvbaDecision watched_slot mb cert)
               (@McpHonestState
                  Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                  ReplayState target0) =
             (target_outputs,
              @McpHonestState
                Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                ReplayState target',
              target_sent)).
          cbn [mcp_input_handler].
          fold
            (run_honest_input h
               (MInputMvbaDecision watched_slot mb cert) target0).
          rewrite Htarget.
          reflexivity.
        }
        {
          replace (tn_state target h) with
            (@McpHonestState
               Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
               ReplayState target0) by exact H0.
          change
            (@mcp_input_timer_commands
               Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
               MvbaCert ReplayState _
               network_delta phase_gap clock_epsilon
               h (MInputMvbaDecision watched_slot mb cert)
               (@McpHonestState
                  Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                  ReplayState target0) = []).
          cbn [mcp_input_timer_commands honest_input_timer_commands].
          reflexivity.
        }
        { exact Hsent_projection. }
        { exact Hcommands_projection. }
        { exact Hlocal_projection. }
        { exact Houtputs_projection. }
        { exact Hopened_outputs_projection. }
        { exact Hmvba_outputs_projection. }
        {
          intros now' mb' cert' Hinput.
          inversion Hinput.
          reflexivity.
        }
        {
          intros mb' cert' Hinput.
          inversion Hinput; subst.
          exists now.
          reflexivity.
        }
      }
      {
        pose proof
          (cadence_honest_input_mvba_other_full_stutters
             h now (s:=decided_slot) mb cert source0
             (source_local':=finished_state)
             (target:=target0)
             (source_outputs:=finished_outputs)
             (source_sent:=wrap_mcp_sent mcp_sent ++ routed_sent)
             (source_commands:=routed_commands)
             Hslot H2 Hsource_full) as Hfull_stutters.
        destruct Hfull_stutters as
          [Hsent_projection
            [Hcommands_projection Hlocal_projection]].
        eapply
          (cadence_honest_input_stutter_step_projects
             (source_local:=source0)
             (target_local:=target0)
             (source_outputs:=finished_outputs)
             (source_commands:=routed_commands)
             (source_packets:=source_packets)
             (source_next':=source_next')
             finished_state
             (wrap_mcp_sent mcp_sent ++ routed_sent)).
        { exact Hhonest. }
        { exact Hprojects. }
        { exact Htime. }
        { symmetry. exact H. }
        { symmetry. exact H0. }
        { exact Hsource_tag. }
        { exact Hsent_projection. }
        { exact Hcommands_projection. }
        { exact Hlocal_projection. }
        {
          intros now' mb' cert' Hinput.
          inversion Hinput; subst.
          exact (Hslot (eq_refl watched_slot)).
        }
      }
    }
  Qed.


  Definition mcp_sent_messages_for_slot
      (s : SlotT) (sent : list (Validator * McpMessageT)) : Prop :=
    forall dst msg,
      In (dst, msg) sent ->
      mcp_message_slot msg = s.

  Lemma mcp_sent_messages_for_slot_nil (s : SlotT) :
    mcp_sent_messages_for_slot s [].
  Proof.
    intros dst msg Hin.
    contradiction.
  Qed.

  Lemma mcp_sent_messages_for_slot_app
      (s : SlotT) (left right : list (Validator * McpMessageT)) :
    mcp_sent_messages_for_slot s left ->
    mcp_sent_messages_for_slot s right ->
    mcp_sent_messages_for_slot s (left ++ right).
  Proof.
    intros Hleft Hright dst msg Hin.
    apply in_app_iff in Hin.
    destruct Hin as [Hin | Hin].
    - exact (Hleft dst msg Hin).
    - exact (Hright dst msg Hin).
  Qed.

  Lemma mcp_sent_messages_for_slot_broadcast
      (s : SlotT) (msg : McpMessageT) :
    mcp_message_slot msg = s ->
    mcp_sent_messages_for_slot s (broadcast validators msg).
  Proof.
    intros Hslot dst sent_msg Hin.
    unfold broadcast in Hin.
    apply in_map_iff in Hin.
    destruct Hin as [destination [Hitem _]].
    inversion Hitem; subst sent_msg.
    exact Hslot.
  Qed.

  Lemma chunk_broadcasts_messages_for_slot
      (s : SlotT) (chunks : list ChunkMessageT) :
    mcp_sent_messages_for_slot s
      (chunk_broadcasts validators (chunks_for_slot s chunks)).
  Proof.
    pose proof (chunks_for_slot_all_match s chunks) as Hall.
    induction Hall as [|chunk rest Hchunk Hrest IH].
    - apply mcp_sent_messages_for_slot_nil.
    - simpl [chunk_broadcasts].
      apply mcp_sent_messages_for_slot_app.
      + apply mcp_sent_messages_for_slot_broadcast.
        simpl.
        exact Hchunk.
      + exact IH.
  Qed.

  Lemma try_emit_pending_fallback_commit_messages_for_slot
      (me : Validator) (s : SlotT) (slot_state slot_state' : McpSlotStateT)
      (sent : list (Validator * McpMessageT)) :
    try_emit_pending_fallback_commit
      validators decrypt_share sign_fallback_entry sign_commit_entries
      me s slot_state = (slot_state', sent) ->
    mcp_sent_messages_for_slot s sent.
  Proof.
    intros Hresult.
    unfold try_emit_pending_fallback_commit in Hresult.
    destruct (mss_pending_mvba_decision slot_state) as [mb|].
    - destruct
        (bool_decide
           (metablock_slot mb = s /\
            mss_finalized slot_state = false /\
            length (metablock_evidence mb) <= length validators)).
      + destruct
          (fallback_commit_assigned_chunks
             me (metablock_evidence mb) (mss_chunks slot_state))
          as [chunks|].
        * inversion Hresult; subst sent.
          apply mcp_sent_messages_for_slot_app.
          -- apply chunk_broadcasts_messages_for_slot.
          -- apply mcp_sent_messages_for_slot_broadcast.
             reflexivity.
        * inversion Hresult; subst sent.
          apply mcp_sent_messages_for_slot_nil.
      + inversion Hresult; subst sent.
        apply mcp_sent_messages_for_slot_nil.
    - inversion Hresult; subst sent.
      apply mcp_sent_messages_for_slot_nil.
  Qed.

  Lemma finalize_retained_certificate_messages_for_slot
      (s : SlotT)
      (cert : @RetainedFinalizationCertificate
                Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    retained_finalization_slot cert = s ->
    finalize_retained_certificate validators recover_proposals fast_certificate_shares cert st =
      (outputs, st', sent) ->
    mcp_sent_messages_for_slot s sent.
  Proof.
    intros Hslot Hresult.
    apply finalize_retained_certificate_sent in Hresult.
    subst sent.
    lazymatch goal with
    | |- context [recover_proposals ?s0 ?entries ?chunks ?shares] =>
      destruct (recover_proposals s0 entries chunks shares)
    end.
    all: apply mcp_sent_messages_for_slot_broadcast.
    2: { destruct cert; exact Hslot. }
    rewrite retained_finalization_recovery_message_has_certificate_slot.
    exact Hslot.
  Qed.

  Lemma process_retained_finalization_certificate_messages_for_slot
      (s : SlotT)
      (cert : @RetainedFinalizationCertificate
                Validator Root Share Sig FastCommitCert)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    retained_finalization_slot cert = s ->
    process_retained_finalization_certificate
      validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate cert st =
      (outputs, st', sent) ->
    mcp_sent_messages_for_slot s sent.
  Proof.
    intros Hslot Hresult.
    unfold process_retained_finalization_certificate in Hresult.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate cert st).
    - eapply finalize_retained_certificate_messages_for_slot; eassumption.
    - inversion Hresult; subst sent.
      apply mcp_sent_messages_for_slot_broadcast.
      rewrite retained_finalization_message_has_certificate_slot.
      exact Hslot.
  Qed.

  Lemma process_fast_finalization_certificate_messages_for_slot
      (s : SlotT) (entries : list EntryT) (cert : FastCommitCert)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    process_retained_finalization_certificate
      validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      (RetainedFastCommitCertificate s entries cert) st =
      (outputs, st', sent) ->
    mcp_sent_messages_for_slot s sent.
  Proof.
    apply
      (process_retained_finalization_certificate_messages_for_slot
         (s:=s) (RetainedFastCommitCertificate s entries cert) st).
    reflexivity.
  Qed.

  Lemma process_fallback_finalization_certificate_messages_for_slot
      (s : SlotT) (entries : list EntryT)
      (cert : list FallbackCommitVoteRecordT)
      (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    process_retained_finalization_certificate
      validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      (RetainedFallbackCommitCertificate s entries cert) st =
      (outputs, st', sent) ->
    mcp_sent_messages_for_slot s sent.
  Proof.
    apply
      (process_retained_finalization_certificate_messages_for_slot
         (s:=s) (RetainedFallbackCommitCertificate s entries cert) st).
    reflexivity.
  Qed.

  Lemma retry_retained_finalization_messages_for_slot
      (s : SlotT) (st st' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    retry_retained_finalization
      validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate s st =
      (outputs, st', sent) ->
    mcp_sent_messages_for_slot s sent.
  Proof.
    intros Hresult.
    unfold retry_retained_finalization in Hresult.
    destruct (slot_finalized s st); [inversion Hresult; subst sent;
      apply mcp_sent_messages_for_slot_nil |].
    destruct (slot_skipped s st); [inversion Hresult; subst sent;
      apply mcp_sent_messages_for_slot_nil |].
    destruct
      (ready_finalization_certificate_for
         validators sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate
         s st (mls_finalization_certificates st))
      as [cert|] eqn:Hcert.
    - destruct
        (retained_finalization_recovery_ready
           validators sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate cert st).
      + eapply finalize_retained_certificate_messages_for_slot.
        * eapply ready_finalization_certificate_for_spec in Hcert.
          exact (proj1 Hcert).
        * exact Hresult.
      + inversion Hresult; subst sent.
        apply mcp_sent_messages_for_slot_nil.
    - inversion Hresult; subst sent.
      apply mcp_sent_messages_for_slot_nil.
  Qed.

  Lemma continue_after_chunk_progress_messages_for_slot
      (me : Validator) (s : SlotT)
      (outputs initial_outputs : list McpOutputT)
      (st initial_st : McpLocalStateT)
      (sent initial_sent : list (Validator * McpMessageT)) :
    mcp_sent_messages_for_slot s initial_sent ->
    continue_after_chunk_progress
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      me s (initial_outputs, initial_st, initial_sent) =
      (outputs, st, sent) ->
    mcp_sent_messages_for_slot s sent.
  Proof.
    intros Hinitial Hresult.
    unfold continue_after_chunk_progress in Hresult.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s initial_st))
      as [slot_state fallback_sent] eqn:Hfallback.
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s
         (put_slot_state s slot_state initial_st))
      as [[retry_outputs retry_st] retry_sent] eqn:Hretry.
    inversion Hresult; subst sent.
    apply mcp_sent_messages_for_slot_app; [exact Hinitial |].
    apply mcp_sent_messages_for_slot_app.
    - eapply try_emit_pending_fallback_commit_messages_for_slot.
      exact Hfallback.
    - eapply retry_retained_finalization_messages_for_slot.
      exact Hretry.
  Qed.

  Lemma mcp_sent_for_slot_other_from_uniform
      (s : SlotT) (sent : list (Validator * McpMessageT)) :
    s <> watched_slot ->
    mcp_sent_messages_for_slot s sent ->
    mcp_sent_for_slot watched_slot sent = [].
  Proof.
    intros Hslot Huniform.
    induction sent as [|[dst msg] rest IH].
    - reflexivity.
    - unfold mcp_sent_messages_for_slot in Huniform.
      assert (Hmsg : mcp_message_slot msg = s).
      {
        apply (Huniform dst msg).
        simpl.
        left.
        reflexivity.
      }
      assert
        (Hrest : mcp_sent_messages_for_slot s rest).
      {
        intros dst' msg' Hin.
        apply (Huniform dst' msg').
        simpl.
        right.
        exact Hin.
      }
      simpl.
      unfold mcp_sent_item_for_slot, mcp_message_for_slot.
      simpl.
      rewrite Hmsg.
      rewrite bool_decide_eq_false_2 by exact Hslot.
      exact (IH Hrest).
  Qed.

  Lemma fallback_redissemination_messages_for_slot
      (s : SlotT) (proposer : Validator)
      (input_chunks : list ChunkMessageT)
      (root : Root) (proposer_sig : Sig) :
    mcp_sent_messages_for_slot s
      (fallback_redissemination_messages
         validators fallback_reencoded_chunk
         fallback_reencoded_merkle_proof
         s proposer root proposer_sig input_chunks).
  Proof.
    unfold fallback_redissemination_messages.
    intros dst msg Hin.
    apply in_map_iff in Hin.
    destruct Hin as [destination [Hitem _]].
    inversion Hitem; subst msg.
    reflexivity.
  Qed.

  Lemma fallback_signed_evidence_messages_for_slot
      (me : Validator) (s : SlotT) (slot_state : McpSlotStateT)
      (proposer : Validator)
      (ev : Validator * @Evidence Validator Root Sig)
      (sent : list (Validator * McpMessageT)) :
    fallback_signed_evidence_and_messages_for_proposer
      validators fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      sign_fallback_entry me s slot_state proposer = (ev, sent) ->
    mcp_sent_messages_for_slot s sent.
  Proof.
    intros Hresult.
    unfold fallback_signed_evidence_and_messages_for_proposer in Hresult.
    destruct
      (fallback_decoded_root me s proposer
         (mss_votes slot_state) (mss_chunks slot_state))
      as [[root proposer_sig] |].
    - inversion Hresult; subst sent.
      apply fallback_redissemination_messages_for_slot.
    - inversion Hresult; subst sent.
      apply mcp_sent_messages_for_slot_nil.
  Qed.

  Lemma fallback_evidence_messages_for_slot
      (me : Validator) (s : SlotT) (slot_state : McpSlotStateT)
      (proposers : list Validator)
      (evidence : list (Validator * @Evidence Validator Root Sig))
      (sent : list (Validator * McpMessageT)) :
    fallback_evidence_and_messages_for_proposers
      validators fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      sign_fallback_entry me s slot_state proposers = (evidence, sent) ->
    mcp_sent_messages_for_slot s sent.
  Proof.
    revert evidence sent.
    induction proposers as [|proposer rest IH];
      intros evidence sent Hresult.
    - simpl in Hresult.
      inversion Hresult; subst sent.
      apply mcp_sent_messages_for_slot_nil.
    - simpl in Hresult.
      destruct
        (fallback_evidence_and_messages_for_proposers
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry me s slot_state rest)
        as [rest_evidence rest_sent] eqn:Hrest.
      pose proof (IH rest_evidence rest_sent eq_refl) as Hrest_sent.
      destruct
        (lookup_evidence proposer (mss_evidence slot_state))
        as [old_evidence |].
      + destruct old_evidence.
        * inversion Hresult; subst sent.
          exact Hrest_sent.
        * destruct
            (fallback_signed_evidence_and_messages_for_proposer
               validators fallback_reencoded_chunk
               fallback_reencoded_merkle_proof fallback_decoded_root
               sign_fallback_entry me s slot_state proposer)
            as [new_evidence new_sent] eqn:Hnew.
          inversion Hresult; subst sent.
          apply mcp_sent_messages_for_slot_app.
          -- eapply fallback_signed_evidence_messages_for_slot.
             exact Hnew.
          -- exact Hrest_sent.
        * destruct
            (fallback_signed_evidence_and_messages_for_proposer
               validators fallback_reencoded_chunk
               fallback_reencoded_merkle_proof fallback_decoded_root
               sign_fallback_entry me s slot_state proposer)
            as [new_evidence new_sent] eqn:Hnew.
          inversion Hresult; subst sent.
          apply mcp_sent_messages_for_slot_app.
          -- eapply fallback_signed_evidence_messages_for_slot.
             exact Hnew.
          -- exact Hrest_sent.
        * destruct
            (fallback_signed_evidence_and_messages_for_proposer
               validators fallback_reencoded_chunk
               fallback_reencoded_merkle_proof fallback_decoded_root
               sign_fallback_entry me s slot_state proposer)
            as [new_evidence new_sent] eqn:Hnew.
          inversion Hresult; subst sent.
          apply mcp_sent_messages_for_slot_app.
          -- eapply fallback_signed_evidence_messages_for_slot.
             exact Hnew.
          -- exact Hrest_sent.
      + destruct
          (fallback_signed_evidence_and_messages_for_proposer
             validators fallback_reencoded_chunk
             fallback_reencoded_merkle_proof fallback_decoded_root
             sign_fallback_entry me s slot_state proposer)
          as [new_evidence new_sent] eqn:Hnew.
        inversion Hresult; subst sent.
        apply mcp_sent_messages_for_slot_app.
        * eapply fallback_signed_evidence_messages_for_slot.
          exact Hnew.
        * exact Hrest_sent.
  Qed.

  Lemma fallback_vote_messages_for_slot
      (me : Validator) (s : SlotT) (slot_state : McpSlotStateT)
      (vote : FallbackVoteMessageT)
      (sent : list (Validator * McpMessageT)) :
    fallback_vote_and_messages_for
      validators fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      sign_fallback_entry sign_fallback_slot
      me s slot_state = (vote, sent) ->
    mcp_sent_messages_for_slot s sent.
  Proof.
    intros Hresult.
    unfold fallback_vote_and_messages_for in Hresult.
    destruct
      (fallback_evidence_and_messages_for_proposers
         validators fallback_reencoded_chunk
         fallback_reencoded_merkle_proof fallback_decoded_root
         sign_fallback_entry me s slot_state (slot_proposers s))
      as [evidence messages] eqn:Hevidence.
    inversion Hresult; subst sent.
    eapply fallback_evidence_messages_for_slot.
    exact Hevidence.
  Qed.

  Lemma fallback_vote_and_messages_vote_slot
      (me : Validator) (s : SlotT) (slot_state : McpSlotStateT)
      (vote : FallbackVoteMessageT)
      (sent : list (Validator * McpMessageT)) :
    fallback_vote_and_messages_for
      validators fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root
      sign_fallback_entry sign_fallback_slot
      me s slot_state = (vote, sent) ->
    fallback_vote_slot vote = s.
  Proof.
    intros Hresult.
    unfold fallback_vote_and_messages_for in Hresult.
    destruct
      (fallback_evidence_and_messages_for_proposers
         validators fallback_reencoded_chunk
         fallback_reencoded_merkle_proof fallback_decoded_root
         sign_fallback_entry me s slot_state (slot_proposers s)).
    inversion Hresult.
    reflexivity.
  Qed.

  Lemma slot_vote_phase_messages_for_slot
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT)
      (sent : list (Validator * McpMessageT)) :
    slot_vote_phase_step
      validators decrypt_share sign_entry
      me now s slot_state = (slot_state', sent) ->
    mcp_sent_messages_for_slot s sent.
  Proof.
    intros Hstep.
    unfold slot_vote_phase_step in Hstep.
    destruct
      (bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false)).
    - inversion Hstep; subst sent.
      apply mcp_sent_messages_for_slot_broadcast.
      reflexivity.
    - inversion Hstep; subst sent.
      apply mcp_sent_messages_for_slot_nil.
  Qed.

  Lemma slot_fallback_phase_messages_for_slot
      (me : Validator) (now : LocalTime) (s : SlotT)
      (slot_state slot_state' : McpSlotStateT)
      (sent : list (Validator * McpMessageT)) :
    slot_fallback_phase_step
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root sign_fallback_entry sign_fallback_slot
      me now s slot_state = (slot_state', sent) ->
    mcp_sent_messages_for_slot s sent.
  Proof.
    intros Hstep.
    unfold slot_fallback_phase_step in Hstep.
    destruct
      (bool_decide
         (slot_deadline s + phase_gap <= now /\
          mss_path_vote slot_state = PathVoteNone /\
          vote_quorum_reached validators (mss_votes slot_state) = true)).
    - destruct
        (fallback_vote_and_messages_for
           validators fallback_reencoded_chunk
           fallback_reencoded_merkle_proof fallback_decoded_root
           sign_fallback_entry sign_fallback_slot
           me s slot_state)
        as [fallback_vote sent_chunks] eqn:Hfallback.
      inversion Hstep; subst sent.
      apply mcp_sent_messages_for_slot_app.
      + eapply fallback_vote_messages_for_slot.
        exact Hfallback.
      + apply mcp_sent_messages_for_slot_broadcast.
        simpl.
        eapply fallback_vote_and_messages_vote_slot.
        exact Hfallback.
    - inversion Hstep; subst sent.
      apply mcp_sent_messages_for_slot_nil.
  Qed.

  Lemma slot_phase_messages_for_slot
      (me : Validator) (now : LocalTime) (s : SlotT)
      (source source' : McpLocalStateT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator * McpMessageT)) :
    @slot_phase_step
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root sign_entry
      sign_fallback_entry sign_fallback_slot valid_fast_metablock
      valid_mvba_input try_fallback_metablock
      me now s source = (outputs, source', sent) ->
    mcp_sent_messages_for_slot s sent.
  Proof.
    intros Hstep.
    unfold slot_phase_step in Hstep.
    destruct (active_participating s source).
    - destruct
        (slot_vote_phase_step
           validators decrypt_share sign_entry
           me now s (get_slot_state s source))
        as [slot_state1 sent_vote] eqn:Hvote.
      destruct
        (slot_fallback_phase_step
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           fallback_decoded_root sign_fallback_entry sign_fallback_slot
           me now s slot_state1)
        as [slot_state2 sent_fallback] eqn:Hfallback.
      destruct
        (slot_mvba_phase_step
           phase_gap valid_fast_metablock valid_mvba_input
           try_fallback_metablock now s slot_state2)
        as [slot_state3 outputs_mvba].
      inversion Hstep; subst sent.
      apply mcp_sent_messages_for_slot_app.
      + eapply slot_vote_phase_messages_for_slot.
        exact Hvote.
      + eapply slot_fallback_phase_messages_for_slot.
        exact Hfallback.
    - inversion Hstep; subst sent.
      apply mcp_sent_messages_for_slot_nil.
  Qed.

  Lemma process_fast_metablock_messages_for_slot
      (me : Validator) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' : McpSlotStateT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator * McpMessageT)) :
    @process_fast_metablock
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _ _ _
         validators decrypt_share recover_proposals sign_commit_entries
         valid_fast_metablock valid_commit_vote
      me s mb slot_state = (slot_state', outputs, sent) ->
    mcp_sent_messages_for_slot s sent.
  Proof.
    intros Hprocess.
    unfold process_fast_metablock in Hprocess.
    repeat match type of Hprocess with
    | context[if ?decision then _ else _] =>
        destruct decision eqn:?
    end.
    all: inversion Hprocess; subst; clear Hprocess.
    - apply mcp_sent_messages_for_slot_app.
      + apply mcp_sent_messages_for_slot_broadcast.
        reflexivity.
      + apply mcp_sent_messages_for_slot_broadcast.
        reflexivity.
    - apply mcp_sent_messages_for_slot_broadcast.
      reflexivity.
    - apply mcp_sent_messages_for_slot_nil.
  Qed.

  Lemma process_fast_metablock_and_due_mvba_messages_for_slot
      (me : Validator) (now : LocalTime) (s : SlotT) (mb : MetaBlockT)
      (slot_state slot_state' : McpSlotStateT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator * McpMessageT)) :
    @process_fast_metablock_and_due_mvba
      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _ _ _
        validators phase_gap decrypt_share recover_proposals sign_commit_entries
        valid_fast_metablock valid_commit_vote valid_mvba_input try_fallback_metablock
      me now s mb slot_state = (slot_state', outputs, sent) ->
    mcp_sent_messages_for_slot s sent.
  Proof.
    intros Hprocess.
    unfold process_fast_metablock_and_due_mvba in Hprocess.
    destruct
      (@process_fast_metablock
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert MvbaCert _ _ _
         validators decrypt_share recover_proposals sign_commit_entries
         valid_fast_metablock valid_commit_vote
         me s mb slot_state)
      as [[fast_state fast_outputs] fast_sent] eqn:Hfast.
    destruct
      (slot_mvba_phase_step
         phase_gap valid_fast_metablock valid_mvba_input
         try_fallback_metablock now s fast_state)
      as [mvba_state mvba_outputs].
    inversion Hprocess; subst sent.
    eapply process_fast_metablock_messages_for_slot.
    exact Hfast.
  Qed.

  Lemma honest_protocol_message_handler_messages_for_slot
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (source source' : McpLocalStateT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator * McpMessageT)) :
    run_honest_protocol_net now me src msg source =
      (outputs, source', sent) ->
    mcp_sent_messages_for_slot (mcp_message_slot msg) sent.
  Proof.
    destruct msg as
      [chunk | vote | s mb | vote | s entries cert | vote | vote
      | s entries cert | cert chunks | s entries cert | original_src buffered];
      intros Hhandler;
      unfold run_honest_protocol_net,
        honest_protocol_message_handler in Hhandler;
      simpl.
    - destruct (valid_chunk_message chunk).
      + destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk))
                      source)) = false)).
        * destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) source).
          -- eapply continue_after_chunk_progress_messages_for_slot.
             ++ apply mcp_sent_messages_for_slot_nil.
             ++ exact Hhandler.
          -- inversion Hhandler; subst sent.
             apply mcp_sent_messages_for_slot_nil.
        * destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) source).
          -- eapply continue_after_chunk_progress_messages_for_slot.
             ++ apply mcp_sent_messages_for_slot_nil.
             ++ exact Hhandler.
          -- inversion Hhandler; subst sent.
             apply mcp_sent_messages_for_slot_nil.
      + inversion Hhandler; subst sent.
        apply mcp_sent_messages_for_slot_nil.
    - destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) source = true))
        eqn:Haccepted.
      + pose proof (bool_decide_eq_true_1 _ Haccepted)
          as [_ [_ Hactive]].
        destruct
          (vote_seen vote
             (mss_votes
                (get_slot_state (vote_message_slot vote) source))).
        all:
          set (vote_chunk_state :=
            record_valid_vote_chunks valid_chunk_message
              (bool_decide (now <= slot_deadline (vote_message_slot vote)))
              (vote_message_chunks vote)
              (get_slot_state (vote_message_slot vote) source)) in *.
        all:
          match type of Hhandler with
          | context[try_fast_metablock ?s ?votes] =>
              destruct (try_fast_metablock s votes)
                as [fast_mb |] eqn:Hfast
          end.
        * destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) fast_mb = true /\
                valid_fast_metablock fast_mb = true)).
          -- destruct
               (process_fast_metablock_and_due_mvba
                  validators phase_gap decrypt_share recover_proposals
                  sign_commit_entries valid_fast_metablock valid_commit_vote
                  valid_mvba_input try_fallback_metablock
                  me now (vote_message_slot vote) fast_mb
                  vote_chunk_state)
               as [[fast_state fast_outputs] fast_sent] eqn:Hprocess.
             eapply continue_after_chunk_progress_messages_for_slot.
             ++ eapply process_fast_metablock_and_due_mvba_messages_for_slot.
                exact Hprocess.
             ++ exact Hhandler.
          -- destruct
               (@slot_phase_step
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert _
                  validators phase_gap
                  fallback_reencoded_chunk
                  fallback_reencoded_merkle_proof decrypt_share
                  fallback_decoded_root sign_entry sign_fallback_entry
                  sign_fallback_slot valid_fast_metablock
                  valid_mvba_input try_fallback_metablock
                  me now (vote_message_slot vote)
                  (put_slot_state
                     (vote_message_slot vote)
                     vote_chunk_state
                     source))
               as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
             eapply continue_after_chunk_progress_messages_for_slot.
             ++ eapply slot_phase_messages_for_slot.
                exact Hphase.
             ++ exact Hhandler.
        * destruct
            (@slot_phase_step
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state
                  (vote_message_slot vote)
                  vote_chunk_state
                  source))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          eapply continue_after_chunk_progress_messages_for_slot.
          -- eapply slot_phase_messages_for_slot.
             exact Hphase.
          -- exact Hhandler.
        * destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) fast_mb = true /\
                valid_fast_metablock fast_mb = true)).
          -- destruct
               (process_fast_metablock_and_due_mvba
                  (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
                  validators phase_gap decrypt_share recover_proposals
                  sign_commit_entries valid_fast_metablock valid_commit_vote
                  valid_mvba_input try_fallback_metablock
                  me now (vote_message_slot vote) fast_mb
                  (record_vote vote
                     vote_chunk_state))
               as [[fast_state fast_outputs] fast_sent] eqn:Hprocess.
             eapply continue_after_chunk_progress_messages_for_slot.
             ++ eapply process_fast_metablock_and_due_mvba_messages_for_slot.
                exact Hprocess.
             ++ exact Hhandler.
          -- destruct
               (@slot_phase_step
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert _
                  validators phase_gap
                  fallback_reencoded_chunk
                  fallback_reencoded_merkle_proof decrypt_share
                  fallback_decoded_root sign_entry sign_fallback_entry
                  sign_fallback_slot valid_fast_metablock
                  valid_mvba_input try_fallback_metablock
                  me now (vote_message_slot vote)
                  (put_slot_state
                     (vote_message_slot vote)
                     (record_vote vote
                        vote_chunk_state)
                     source))
               as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
             eapply continue_after_chunk_progress_messages_for_slot.
             ++ eapply slot_phase_messages_for_slot.
                exact Hphase.
             ++ exact Hhandler.
        * destruct
            (@slot_phase_step
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state
                  (vote_message_slot vote)
                  (record_vote vote
                     vote_chunk_state)
                  source))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          eapply continue_after_chunk_progress_messages_for_slot.
          -- eapply slot_phase_messages_for_slot.
             exact Hphase.
          -- exact Hhandler.
      + inversion Hhandler; subst sent.
        apply mcp_sent_messages_for_slot_nil.
    - destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s source = true)).
      + destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals
             sign_commit_entries valid_fast_metablock valid_commit_vote
             valid_mvba_input try_fallback_metablock
             me now s mb (get_slot_state s source))
          as [[fast_state fast_outputs] fast_sent] eqn:Hprocess.
        inversion Hhandler; subst sent.
        eapply process_fast_metablock_and_due_mvba_messages_for_slot.
        exact Hprocess.
      + inversion Hhandler; subst sent.
        apply mcp_sent_messages_for_slot_nil.
    - destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) source = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) source)) = false)).
      + destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes
                (record_commit_vote vote
                   (get_slot_state (commit_vote_slot vote) source))))
          as [fast_cert |].
        * destruct
            (bool_decide
               (valid_fast_commit_certificate
                  (commit_vote_slot vote)
                  (commit_vote_entries vote) fast_cert = true)).
          -- destruct
               (process_retained_finalization_certificate
                  validators recover_proposals fast_certificate_shares sign_fallback_entry
                  sign_commit_entries valid_commit_vote
                  valid_fast_commit_certificate
                  (RetainedFastCommitCertificate
                     (commit_vote_slot vote) (commit_vote_entries vote)
                     fast_cert)
                  (remember_finalization_certificate
                     (RetainedFastCommitCertificate
                        (commit_vote_slot vote) (commit_vote_entries vote)
                        fast_cert)
                     (put_slot_state
                        (commit_vote_slot vote)
                        (record_commit_vote vote
                           (get_slot_state (commit_vote_slot vote) source))
                        source)))
               as [[retained_outputs retained_state] retained_sent]
               eqn:Hretained.
             inversion Hhandler; subst sent.
             eapply process_fast_finalization_certificate_messages_for_slot.
             exact Hretained.
          -- inversion Hhandler; subst sent.
             apply mcp_sent_messages_for_slot_nil.
        * inversion Hhandler; subst sent.
          apply mcp_sent_messages_for_slot_nil.
      + inversion Hhandler; subst sent.
        apply mcp_sent_messages_for_slot_nil.
    - destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s source = false /\
            slot_skipped s source = false)).
      + destruct (active_participating s source) eqn:Hactive.
        {
          destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate
               (RetainedFastCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFastCommitCertificate s entries cert) source))
            as [[retained_outputs retained_state] retained_sent]
            eqn:Hretained.
          inversion Hhandler; subst sent.
          eapply process_fast_finalization_certificate_messages_for_slot.
          exact Hretained.
        }
        {
          inversion Hhandler; subst sent.
          apply mcp_sent_messages_for_slot_nil.
        }
      + inversion Hhandler; subst sent.
        apply mcp_sent_messages_for_slot_nil.
    - destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) source = true)).
      + destruct
          (@slot_phase_step
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (fallback_vote_slot vote)
             (put_slot_state
                (fallback_vote_slot vote)
                (record_fallback_vote vote
                   (get_slot_state (fallback_vote_slot vote) source))
                source))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst sent.
        eapply slot_phase_messages_for_slot.
        exact Hphase.
      + inversion Hhandler; subst sent.
        apply mcp_sent_messages_for_slot_nil.
    - destruct
        (bool_decide
           (validator_member validators
                (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries
              valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating
              (fallback_commit_vote_slot vote) source = true)).
      + destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries
             valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes
                (record_fallback_commit_vote vote
                   (get_slot_state
                      (fallback_commit_vote_slot vote) source))))
          as [fallback_cert |].
        * destruct
            (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert).
          -- destruct
               (process_retained_finalization_certificate
                  validators recover_proposals fast_certificate_shares sign_fallback_entry
                  sign_commit_entries valid_commit_vote
                  valid_fast_commit_certificate
                  (RetainedFallbackCommitCertificate
                     (fallback_commit_vote_slot vote)
                     (fallback_commit_vote_entries vote) fallback_cert)
                  (remember_finalization_certificate
                     (RetainedFallbackCommitCertificate
                        (fallback_commit_vote_slot vote)
                        (fallback_commit_vote_entries vote) fallback_cert)
                     (put_slot_state
                        (fallback_commit_vote_slot vote)
                        (record_fallback_commit_vote vote
                           (get_slot_state
                              (fallback_commit_vote_slot vote) source))
                        source)))
               as [[retained_outputs retained_state] retained_sent]
               eqn:Hretained.
             inversion Hhandler; subst sent.
             eapply process_fallback_finalization_certificate_messages_for_slot.
             exact Hretained.
          -- inversion Hhandler; subst sent.
             apply mcp_sent_messages_for_slot_nil.
        * inversion Hhandler; subst sent.
          apply mcp_sent_messages_for_slot_nil.
      + inversion Hhandler; subst sent.
        apply mcp_sent_messages_for_slot_nil.
    - destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries
              valid_commit_vote
              s entries cert = true /\
            slot_finalized s source = false /\
            slot_skipped s source = false)).
      + destruct (active_participating s source) eqn:Hactive.
        {
          destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate
               (RetainedFallbackCommitCertificate s entries cert)
               (remember_finalization_certificate
                  (RetainedFallbackCommitCertificate s entries cert) source))
            as [[retained_outputs retained_state] retained_sent]
            eqn:Hretained.
          inversion Hhandler; subst sent.
          eapply process_fallback_finalization_certificate_messages_for_slot.
          exact Hretained.
        }
        {
          inversion Hhandler; subst sent.
          apply mcp_sent_messages_for_slot_nil.
        }
      + inversion Hhandler; subst sent.
        apply mcp_sent_messages_for_slot_nil.
    - destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate cert chunks = true /\
            slot_finalized (retained_finalization_slot cert) source = false /\
            slot_skipped (retained_finalization_slot cert) source = false)).
      + destruct
          (active_participating (retained_finalization_slot cert) source).
        * destruct
            (process_retained_finalization_certificate
               validators recover_proposals fast_certificate_shares sign_fallback_entry
               sign_commit_entries valid_commit_vote
               valid_fast_commit_certificate cert
               (remember_finalization_certificate cert
                  (put_slot_state
                     (retained_finalization_slot cert)
                     (record_valid_vote_chunks
                        valid_chunk_message false chunks
                        (get_slot_state
                           (retained_finalization_slot cert) source))
                     source)))
            as [[retained_outputs retained_state] retained_sent]
            eqn:Hretained.
          inversion Hhandler; subst sent.
          eapply process_retained_finalization_certificate_messages_for_slot.
          -- reflexivity.
          -- exact Hretained.
        * inversion Hhandler; subst sent.
          apply mcp_sent_messages_for_slot_nil.
      + inversion Hhandler; subst sent.
        apply mcp_sent_messages_for_slot_nil.
    - inversion Hhandler; subst sent.
      apply mcp_sent_messages_for_slot_nil.
    - inversion Hhandler; subst sent.
      apply mcp_sent_messages_for_slot_nil.
  Qed.

  Lemma honest_net_handler_messages_for_slot
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (source source' : McpLocalStateT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator * McpMessageT)) :
    run_honest_net now me src msg source = (outputs, source', sent) ->
    mcp_sent_messages_for_slot (mcp_message_slot msg) sent.
  Proof.
    intros Hhandler.
    unfold run_honest_net, honest_net_handler in Hhandler.
    fold run_honest_protocol_net in Hhandler.
    pose proof
      (honest_protocol_message_handler_messages_for_slot
         now me
         (erm_src (effective_received_message src msg))
         (erm_message (effective_received_message src msg))
         source
         Hhandler)
      as Hsent.
    rewrite effective_received_message_slot in Hsent.
    exact Hsent.
  Qed.

  Lemma cadence_retry_retained_finalization_other_projects
      (s : SlotT) (source target source' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    slot_number s <> slot_number watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    retry_retained_finalization
      validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate s source =
      (outputs, source', sent) ->
    cadence_honest_chorus_state_projects watched_slot source' target.
  Proof.
    intros Hnumber Hprojects Hresult.
    unfold retry_retained_finalization in Hresult.
    destruct (slot_finalized s source).
    - inversion Hresult; subst source'.
      exact Hprojects.
    - destruct (slot_skipped s source).
      + inversion Hresult; subst source'.
        exact Hprojects.
      + destruct
          (ready_finalization_certificate_for
             validators sign_fallback_entry sign_commit_entries
             valid_commit_vote valid_fast_commit_certificate
             s source (mls_finalization_certificates source))
          as [cert|] eqn:Hcert.
        * destruct
            (retained_finalization_recovery_ready
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote valid_fast_commit_certificate cert source).
          -- eapply cadence_finalize_retained_certificate_other_projects.
             ++ pose proof
                  (ready_finalization_certificate_for_spec
                     validators sign_fallback_entry sign_commit_entries
                     valid_commit_vote valid_fast_commit_certificate
                     s source (mls_finalization_certificates source) Hcert)
                  as [Hcert_slot _].
                rewrite Hcert_slot.
                exact Hnumber.
             ++ exact Hprojects.
             ++ exact Hresult.
          -- inversion Hresult; subst source'.
             exact Hprojects.
        * inversion Hresult; subst source'.
          exact Hprojects.
  Qed.

  Lemma cadence_process_retained_finalization_certificate_other_projects
      (cert : @RetainedFinalizationCertificate
                Validator Root Share Sig FastCommitCert)
      (source target source' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    slot_number (retained_finalization_slot cert) <>
      slot_number watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    process_retained_finalization_certificate
      validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate cert source =
      (outputs, source', sent) ->
    cadence_honest_chorus_state_projects watched_slot source' target.
  Proof.
    intros Hnumber Hprojects Hresult.
    unfold process_retained_finalization_certificate in Hresult.
    destruct
      (retained_finalization_recovery_ready
         validators sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate cert source).
    - eapply cadence_finalize_retained_certificate_other_projects;
        eassumption.
    - inversion Hresult; subst source'.
      exact Hprojects.
  Qed.

  Lemma cadence_continue_after_chunk_progress_other_projects
      (me : Validator) (s : SlotT)
      (initial_outputs outputs : list McpOutputT)
      (initial_sent sent : list (Validator * McpMessageT))
      (source target source' : McpLocalStateT) :
    slot_number s <> slot_number watched_slot ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    continue_after_chunk_progress
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      me s (initial_outputs, source, initial_sent) =
      (outputs, source', sent) ->
    cadence_honest_chorus_state_projects watched_slot source' target.
  Proof.
    intros Hnumber Hprojects Hresult.
    unfold continue_after_chunk_progress in Hresult.
    destruct
      (try_emit_pending_fallback_commit
         validators decrypt_share sign_fallback_entry sign_commit_entries
         me s (get_slot_state s source))
      as [slot_state fallback_sent] eqn:Hfallback.
    pose proof
      (cadence_honest_chorus_state_projects_put_other
         (other_slot:=s) slot_state ltac:(congruence) Hprojects)
      as Hput.
    destruct
      (retry_retained_finalization
         validators recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
         valid_commit_vote valid_fast_commit_certificate s
         (put_slot_state s slot_state source))
      as [[retry_outputs retry_state] retry_sent] eqn:Hretry.
    inversion Hresult; subst source'.
    eapply cadence_retry_retained_finalization_other_projects;
      eassumption.
  Qed.

  Definition mcp_other_projection_condition
      (msg : McpMessageT) (source : McpLocalStateT) : Prop :=
    match msg with
    | MMsgChunk chunk =>
        let s := chunk_header_slot (chunk_message_header chunk) in
        active_participating s source = true ->
        slot_number s <> slot_number watched_slot
    | MMsgVote vote =>
        active_participating (vote_message_slot vote) source = true ->
        slot_number (vote_message_slot vote) <> slot_number watched_slot
    | MMsgCommitVote vote =>
        active_participating (commit_vote_slot vote) source = true ->
        slot_number (commit_vote_slot vote) <> slot_number watched_slot
    | MMsgFastCommitQC s _ _ =>
        active_participating s source = true ->
        slot_number s <> slot_number watched_slot
    | MMsgFallbackCommitVote vote =>
        active_participating
          (fallback_commit_vote_slot vote) source = true ->
        slot_number (fallback_commit_vote_slot vote) <>
          slot_number watched_slot
    | MMsgFallbackCommitQC s _ _ =>
        active_participating s source = true ->
        slot_number s <> slot_number watched_slot
    | MMsgRecoveryBundle cert _ =>
        let s := retained_finalization_slot cert in
        active_participating s source = true ->
        slot_number s <> slot_number watched_slot
    | _ => True
    end.

  Lemma honest_protocol_message_handler_other_preserves_projection
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (source source' target : McpLocalStateT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator * McpMessageT)) :
    mcp_message_slot msg <> watched_slot ->
    mcp_other_projection_condition msg source ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_protocol_net now me src msg source =
      (outputs, source', sent) ->
    cadence_honest_chorus_state_projects watched_slot source' target.
  Proof using Type.
    destruct msg as
      [chunk | vote | s mb | vote | s entries cert | vote | vote
      | s entries cert | cert chunks | s entries cert | original_src buffered];
      simpl [mcp_other_projection_condition];
      intros Hslot Hnumber Hprojects Hhandler;
      unfold run_honest_protocol_net,
        honest_protocol_message_handler in Hhandler.
    - destruct (valid_chunk_message chunk).
      + destruct
          (bool_decide
             (chunk_seen chunk
                (mss_chunks
                   (get_slot_state
                      (chunk_header_slot (chunk_message_header chunk))
                      source)) = false)).
        * destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) source)
            eqn:Hactive.
          -- eapply
               (cadence_continue_after_chunk_progress_other_projects
                  me (chunk_header_slot (chunk_message_header chunk)) [] []
                  (source:=
                     put_slot_state
                       (chunk_header_slot (chunk_message_header chunk))
                       (record_chunk
                          (bool_decide
                             (now <=
                              slot_deadline
                                (chunk_header_slot
                                   (chunk_message_header chunk))))
                          chunk
                          (get_slot_state
                             (chunk_header_slot (chunk_message_header chunk))
                             source))
                       source)
                  (target:=target)).
             ++ exact (Hnumber eq_refl).
             ++ apply cadence_honest_chorus_state_projects_put_other;
                  assumption.
             ++ exact Hhandler.
          -- inversion Hhandler; subst source'.
             apply cadence_honest_chorus_state_projects_put_other;
               assumption.
        * destruct
            (active_participating
               (chunk_header_slot (chunk_message_header chunk)) source)
            eqn:Hactive.
          -- eapply
               (cadence_continue_after_chunk_progress_other_projects
                  me (chunk_header_slot (chunk_message_header chunk)) [] []
                  (source:=source) (target:=target)).
             ++ exact (Hnumber eq_refl).
             ++ exact Hprojects.
             ++ exact Hhandler.
          -- inversion Hhandler; subst source'.
             exact Hprojects.
      + inversion Hhandler; subst source'.
        exact Hprojects.
    - destruct
        (bool_decide
           (validator_member validators (vote_message_voter vote) = true /\
            valid_vote_message (vote_message_voter vote) vote = true /\
            active_participating (vote_message_slot vote) source = true))
        eqn:Haccepted.
      + pose proof (bool_decide_eq_true_1 _ Haccepted)
          as [_ [_ Hactive]].
        destruct
          (vote_seen vote
             (mss_votes
                (get_slot_state (vote_message_slot vote) source))).
        all:
          set (vote_chunk_state :=
            record_valid_vote_chunks valid_chunk_message
              (bool_decide (now <= slot_deadline (vote_message_slot vote)))
              (vote_message_chunks vote)
              (get_slot_state (vote_message_slot vote) source)) in *.
        all:
          match type of Hhandler with
          | context[try_fast_metablock ?message_slot ?votes] =>
              destruct (try_fast_metablock message_slot votes)
                as [fast_mb |] eqn:Hfast
          end.
        * destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) fast_mb = true /\
                valid_fast_metablock fast_mb = true)).
          -- destruct
               (process_fast_metablock_and_due_mvba
                  validators phase_gap decrypt_share recover_proposals
                  sign_commit_entries valid_fast_metablock valid_commit_vote
                  valid_mvba_input try_fallback_metablock
                  me now (vote_message_slot vote) fast_mb
                  vote_chunk_state)
               as [[fast_state fast_outputs] fast_sent].
             eapply
               (cadence_continue_after_chunk_progress_other_projects
                  me (vote_message_slot vote) fast_outputs fast_sent
                  (source:=
                     put_slot_state
                       (vote_message_slot vote) fast_state source)
                  (target:=target)).
             ++ exact (Hnumber Hactive).
             ++ apply cadence_honest_chorus_state_projects_put_other;
                  assumption.
             ++ exact Hhandler.
          -- destruct
               (@slot_phase_step
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert _
                  validators phase_gap
                  fallback_reencoded_chunk
                  fallback_reencoded_merkle_proof decrypt_share
                  fallback_decoded_root sign_entry sign_fallback_entry
                  sign_fallback_slot valid_fast_metablock
                  valid_mvba_input try_fallback_metablock
                  me now (vote_message_slot vote)
                  (put_slot_state
                     (vote_message_slot vote)
                     vote_chunk_state
                     source))
               as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
             eapply
               (cadence_continue_after_chunk_progress_other_projects
                  me (vote_message_slot vote) phase_outputs phase_sent
                  (source:=phase_state) (target:=target)).
             ++ exact (Hnumber Hactive).
             ++ eapply
                  (cadence_honest_chorus_state_projects_other_slot_phase
                     me now
                     (other_slot:=vote_message_slot vote)
                     (source:=
                        put_slot_state
                          (vote_message_slot vote)
                          vote_chunk_state
                          source)
                     (target:=target)
                     (source':=phase_state)
                     (source_outputs:=phase_outputs)
                     (source_sent:=phase_sent)).
                ** congruence.
                ** apply cadence_honest_chorus_state_projects_put_other;
                     assumption.
                ** exact Hphase.
             ++ exact Hhandler.
        * destruct
            (@slot_phase_step
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state
                  (vote_message_slot vote)
                  vote_chunk_state
                  source))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          eapply
            (cadence_continue_after_chunk_progress_other_projects
               me (vote_message_slot vote) phase_outputs phase_sent
               (source:=phase_state) (target:=target)).
          -- exact (Hnumber Hactive).
          -- eapply
               (cadence_honest_chorus_state_projects_other_slot_phase
                  me now
                  (other_slot:=vote_message_slot vote)
                  (source:=
                     put_slot_state
                       (vote_message_slot vote)
                       vote_chunk_state
                       source)
                  (target:=target)
                  (source':=phase_state)
                  (source_outputs:=phase_outputs)
                  (source_sent:=phase_sent)).
             ++ congruence.
             ++ apply cadence_honest_chorus_state_projects_put_other;
                  assumption.
             ++ exact Hphase.
          -- exact Hhandler.
        * destruct
            (bool_decide
               (metablock_for_slot (vote_message_slot vote) fast_mb = true /\
                valid_fast_metablock fast_mb = true)).
          -- destruct
               (process_fast_metablock_and_due_mvba
                  (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
                  validators phase_gap decrypt_share recover_proposals
                  sign_commit_entries valid_fast_metablock valid_commit_vote
                  valid_mvba_input try_fallback_metablock
                  me now (vote_message_slot vote) fast_mb
                  (record_vote vote
                     vote_chunk_state))
               as [[fast_state fast_outputs] fast_sent].
             eapply
               (cadence_continue_after_chunk_progress_other_projects
                  me (vote_message_slot vote) fast_outputs fast_sent
                  (source:=
                     put_slot_state
                       (vote_message_slot vote) fast_state source)
                  (target:=target)).
             ++ exact (Hnumber Hactive).
             ++ apply cadence_honest_chorus_state_projects_put_other;
                  assumption.
             ++ exact Hhandler.
          -- destruct
               (@slot_phase_step
                  Validator Payload Root Chunk MerkleProof Share Sig
                  FastCommitCert MvbaCert _
                  validators phase_gap
                  fallback_reencoded_chunk
                  fallback_reencoded_merkle_proof decrypt_share
                  fallback_decoded_root sign_entry sign_fallback_entry
                  sign_fallback_slot valid_fast_metablock
                  valid_mvba_input try_fallback_metablock
                  me now (vote_message_slot vote)
                  (put_slot_state
                     (vote_message_slot vote)
                     (record_vote vote
                        vote_chunk_state)
                     source))
               as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
             eapply
               (cadence_continue_after_chunk_progress_other_projects
                  me (vote_message_slot vote) phase_outputs phase_sent
                  (source:=phase_state) (target:=target)).
             ++ exact (Hnumber Hactive).
             ++ eapply
                  (cadence_honest_chorus_state_projects_other_slot_phase
                     me now
                     (other_slot:=vote_message_slot vote)
                     (source:=
                        put_slot_state
                          (vote_message_slot vote)
                          (record_vote vote
                             (record_valid_vote_chunks
                                valid_chunk_message
                                (bool_decide
                                   (now <=
                                    slot_deadline (vote_message_slot vote)))
                                (vote_message_chunks vote)
                                (get_slot_state
                                   (vote_message_slot vote) source)))
                          source)
                     (target:=target)
                     (source':=phase_state)
                     (source_outputs:=phase_outputs)
                     (source_sent:=phase_sent)).
                ** congruence.
                ** apply cadence_honest_chorus_state_projects_put_other;
                     assumption.
                ** exact Hphase.
             ++ exact Hhandler.
        * destruct
            (@slot_phase_step
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert _
               validators phase_gap
               fallback_reencoded_chunk fallback_reencoded_merkle_proof
               decrypt_share fallback_decoded_root sign_entry
               sign_fallback_entry sign_fallback_slot valid_fast_metablock
               valid_mvba_input try_fallback_metablock
               me now (vote_message_slot vote)
               (put_slot_state
                  (vote_message_slot vote)
                  (record_vote vote
                     vote_chunk_state)
                  source))
            as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
          eapply
            (cadence_continue_after_chunk_progress_other_projects
               me (vote_message_slot vote) phase_outputs phase_sent
               (source:=phase_state) (target:=target)).
          -- exact (Hnumber Hactive).
          -- eapply
               (cadence_honest_chorus_state_projects_other_slot_phase
                  me now
                  (other_slot:=vote_message_slot vote)
                  (source:=
                     put_slot_state
                       (vote_message_slot vote)
                       (record_vote vote
                          vote_chunk_state)
                       source)
                  (target:=target)
                  (source':=phase_state)
                  (source_outputs:=phase_outputs)
                  (source_sent:=phase_sent)).
             ++ congruence.
             ++ apply cadence_honest_chorus_state_projects_put_other;
                  assumption.
             ++ exact Hphase.
          -- exact Hhandler.
      + inversion Hhandler; subst source'.
        apply cadence_honest_chorus_state_projects_buffer_message_other;
          assumption.
    - destruct
        (bool_decide
           (valid_fast_metablock mb = true /\
            metablock_slot mb = s /\
            active_participating s source = true)).
      + destruct
          (process_fast_metablock_and_due_mvba
             validators phase_gap decrypt_share recover_proposals
             sign_commit_entries valid_fast_metablock valid_commit_vote
             valid_mvba_input try_fallback_metablock
             me now s mb (get_slot_state s source))
          as [[fast_state fast_outputs] fast_sent].
        inversion Hhandler; subst source'.
        apply cadence_honest_chorus_state_projects_put_other;
          assumption.
      + inversion Hhandler; subst source'.
        apply cadence_honest_chorus_state_projects_buffer_message_other;
          assumption.
    - destruct
        (bool_decide
           (validator_member validators (commit_vote_voter vote) = true /\
            valid_commit_vote (commit_vote_voter vote) vote = true /\
            active_participating (commit_vote_slot vote) source = true /\
            commit_vote_seen vote
              (mss_commit_votes
                 (get_slot_state (commit_vote_slot vote) source)) = false))
        eqn:Hguard.
      + destruct
          (try_fast_commit_certificate
             (commit_vote_slot vote) (commit_vote_entries vote)
             (mss_commit_votes
                (record_commit_vote vote
                   (get_slot_state (commit_vote_slot vote) source))))
          as [fast_cert |].
        * destruct
            (bool_decide
          (valid_fast_commit_certificate
                  (commit_vote_slot vote)
                  (commit_vote_entries vote) fast_cert = true)).
          -- destruct
               (process_retained_finalization_certificate
                  validators recover_proposals fast_certificate_shares sign_fallback_entry
                  sign_commit_entries valid_commit_vote
                  valid_fast_commit_certificate
                  (RetainedFastCommitCertificate
                     (commit_vote_slot vote) (commit_vote_entries vote)
                     fast_cert)
                  (remember_finalization_certificate
                     (RetainedFastCommitCertificate
                        (commit_vote_slot vote) (commit_vote_entries vote)
                        fast_cert)
                     (put_slot_state
                        (commit_vote_slot vote)
                        (record_commit_vote vote
                           (get_slot_state (commit_vote_slot vote) source))
                        source)))
               as [[retained_outputs retained_state] retained_sent]
               eqn:Hretained.
             inversion Hhandler; subst source'; clear Hhandler.
             eapply
               (cadence_process_retained_finalization_certificate_other_projects
                  (RetainedFastCommitCertificate
                     (commit_vote_slot vote)
                     (commit_vote_entries vote)
                     fast_cert)
                  (source:=
                     remember_finalization_certificate
                       (RetainedFastCommitCertificate
                          (commit_vote_slot vote)
                          (commit_vote_entries vote)
                          fast_cert)
                       (put_slot_state
                          (commit_vote_slot vote)
                          (record_commit_vote vote
                             (get_slot_state
                                (commit_vote_slot vote) source))
                          source))
                  (target:=target)).
             {
               cbn.
               apply Hnumber.
               apply bool_decide_eq_true_1 in Hguard.
               destruct Hguard as [_ [_ [Hactive _]]].
               exact Hactive.
             }
             {
               eapply
                 cadence_honest_chorus_state_projects_remember_other_finalization.
               {
                 cbn.
                 exact Hslot.
               }
               {
                 apply cadence_honest_chorus_state_projects_put_other;
                   assumption.
               }
             }
             {
               exact Hretained.
             }
          -- inversion Hhandler; subst source'.
             apply cadence_honest_chorus_state_projects_put_other;
               assumption.
        * inversion Hhandler; subst source'.
          apply cadence_honest_chorus_state_projects_put_other;
            assumption.
      + inversion Hhandler; subst source'.
        apply cadence_honest_chorus_state_projects_buffer_message_other;
          assumption.
    - destruct
        (bool_decide
           (valid_fast_commit_certificate s entries cert = true /\
            slot_finalized s source = false /\
            slot_skipped s source = false)).
      + destruct (active_participating s source) eqn:Hactive.
        {
          eapply
            (cadence_process_retained_finalization_certificate_other_projects
               (RetainedFastCommitCertificate s entries cert)
               (source:=
                  remember_finalization_certificate
                    (RetainedFastCommitCertificate s entries cert) source)
               (target:=target)
               (source':=source')
               (outputs:=outputs)
               (sent:=sent)).
          {
            cbn.
            exact (Hnumber eq_refl).
          }
          {
            apply
              cadence_honest_chorus_state_projects_remember_other_finalization.
            {
              cbn.
              exact Hslot.
            }
            {
              exact Hprojects.
            }
          }
          {
            exact Hhandler.
          }
        }
        {
          inversion Hhandler; subst source'.
          apply
            cadence_honest_chorus_state_projects_remember_other_finalization.
          {
            cbn.
            exact Hslot.
          }
          {
            exact Hprojects.
          }
        }
      + inversion Hhandler; subst source'.
        exact Hprojects.
    - destruct
        (bool_decide
           (validator_member validators (fallback_vote_voter vote) = true /\
            valid_fallback_vote (fallback_vote_voter vote) vote = true /\
            active_participating (fallback_vote_slot vote) source = true)).
      + destruct
          (@slot_phase_step
             Validator Payload Root Chunk MerkleProof Share Sig
             FastCommitCert MvbaCert _
             validators phase_gap
             fallback_reencoded_chunk fallback_reencoded_merkle_proof
             decrypt_share fallback_decoded_root sign_entry
             sign_fallback_entry sign_fallback_slot valid_fast_metablock
             valid_mvba_input try_fallback_metablock
             me now (fallback_vote_slot vote)
             (put_slot_state
                (fallback_vote_slot vote)
                (record_fallback_vote vote
                   (get_slot_state (fallback_vote_slot vote) source))
                source))
          as [[phase_outputs phase_state] phase_sent] eqn:Hphase.
        inversion Hhandler; subst source'.
        eapply
          (cadence_honest_chorus_state_projects_other_slot_phase
             me now
             (other_slot:=fallback_vote_slot vote)
             (source:=
                put_slot_state
                  (fallback_vote_slot vote)
                  (record_fallback_vote vote
                     (get_slot_state (fallback_vote_slot vote) source))
                  source)
             (target:=target)
             (source':=phase_state)
             (source_outputs:=phase_outputs)
             (source_sent:=phase_sent)).
        * congruence.
        * apply cadence_honest_chorus_state_projects_put_other;
            assumption.
        * exact Hphase.
      + inversion Hhandler; subst source'.
        apply cadence_honest_chorus_state_projects_buffer_message_other;
          assumption.
    - destruct
        (bool_decide
           (validator_member validators
                (fallback_commit_vote_voter vote) = true /\
            valid_fallback_commit_vote
              sign_fallback_entry sign_commit_entries
              valid_commit_vote
              (fallback_commit_vote_voter vote) vote = true /\
            active_participating
              (fallback_commit_vote_slot vote) source = true))
        eqn:Hguard.
      + destruct
          (try_fallback_commit_certificate
             validators sign_fallback_entry sign_commit_entries
             valid_commit_vote
             (fallback_commit_vote_slot vote)
             (fallback_commit_vote_entries vote)
             (mss_fallback_commit_votes
                (record_fallback_commit_vote vote
                   (get_slot_state
                      (fallback_commit_vote_slot vote) source))))
          as [fallback_cert |].
        * destruct
          (fallback_commit_certificate_valid
               validators sign_fallback_entry sign_commit_entries
               valid_commit_vote
               (fallback_commit_vote_slot vote)
               (fallback_commit_vote_entries vote) fallback_cert).
          -- destruct
               (process_retained_finalization_certificate
                  validators recover_proposals fast_certificate_shares sign_fallback_entry
                  sign_commit_entries valid_commit_vote
                  valid_fast_commit_certificate
                  (RetainedFallbackCommitCertificate
                     (fallback_commit_vote_slot vote)
                     (fallback_commit_vote_entries vote) fallback_cert)
                  (remember_finalization_certificate
                     (RetainedFallbackCommitCertificate
                        (fallback_commit_vote_slot vote)
                        (fallback_commit_vote_entries vote) fallback_cert)
                     (put_slot_state
                        (fallback_commit_vote_slot vote)
                        (record_fallback_commit_vote vote
                           (get_slot_state
                              (fallback_commit_vote_slot vote) source))
                        source)))
               as [[retained_outputs retained_state] retained_sent]
               eqn:Hretained.
             inversion Hhandler; subst source'; clear Hhandler.
             eapply
               (cadence_process_retained_finalization_certificate_other_projects
                  (RetainedFallbackCommitCertificate
                     (fallback_commit_vote_slot vote)
                     (fallback_commit_vote_entries vote)
                     fallback_cert)
                  (source:=
                     remember_finalization_certificate
                       (RetainedFallbackCommitCertificate
                          (fallback_commit_vote_slot vote)
                          (fallback_commit_vote_entries vote)
                          fallback_cert)
                       (put_slot_state
                          (fallback_commit_vote_slot vote)
                          (record_fallback_commit_vote vote
                             (get_slot_state
                                (fallback_commit_vote_slot vote) source))
                          source))
                  (target:=target)).
             {
               cbn.
               apply Hnumber.
               apply bool_decide_eq_true_1 in Hguard.
               destruct Hguard as [_ [_ Hactive]].
               exact Hactive.
             }
             {
               eapply
                 cadence_honest_chorus_state_projects_remember_other_finalization.
               {
                 cbn.
                 exact Hslot.
               }
               {
                 apply cadence_honest_chorus_state_projects_put_other;
                   assumption.
               }
             }
             {
               exact Hretained.
             }
          -- inversion Hhandler; subst source'.
             apply cadence_honest_chorus_state_projects_put_other;
               assumption.
        * inversion Hhandler; subst source'.
          apply cadence_honest_chorus_state_projects_put_other;
            assumption.
      + inversion Hhandler; subst source'.
        apply cadence_honest_chorus_state_projects_buffer_message_other;
          assumption.
    - destruct
        (bool_decide
           (fallback_commit_certificate_valid
              validators sign_fallback_entry sign_commit_entries
              valid_commit_vote
              s entries cert = true /\
            slot_finalized s source = false /\
            slot_skipped s source = false)).
      + destruct (active_participating s source) eqn:Hactive.
        {
          eapply
            (cadence_process_retained_finalization_certificate_other_projects
               (RetainedFallbackCommitCertificate s entries cert)
               (source:=
                  remember_finalization_certificate
                    (RetainedFallbackCommitCertificate s entries cert) source)
               (target:=target)
               (source':=source')
               (outputs:=outputs)
               (sent:=sent)).
          {
            cbn.
            exact (Hnumber eq_refl).
          }
          {
            apply
              cadence_honest_chorus_state_projects_remember_other_finalization.
            {
              cbn.
              exact Hslot.
            }
            {
              exact Hprojects.
            }
          }
          {
            exact Hhandler.
          }
        }
        {
          inversion Hhandler; subst source'.
          apply
            cadence_honest_chorus_state_projects_remember_other_finalization.
          {
            cbn.
            exact Hslot.
          }
          {
            exact Hprojects.
          }
        }
      + inversion Hhandler; subst source'.
        exact Hprojects.
    - destruct
        (bool_decide
           (recovery_bundle_valid
              validators sign_fallback_entry sign_commit_entries
              valid_chunk_message valid_commit_vote
              valid_fast_commit_certificate cert chunks = true /\
            slot_finalized (retained_finalization_slot cert) source = false /\
            slot_skipped (retained_finalization_slot cert) source = false)).
      + destruct
          (active_participating (retained_finalization_slot cert) source)
          eqn:Hactive.
        * eapply
            (cadence_process_retained_finalization_certificate_other_projects
               cert
               (source:=
                  remember_finalization_certificate cert
                    (put_slot_state
                       (retained_finalization_slot cert)
                       (record_valid_vote_chunks
                          valid_chunk_message false chunks
                          (get_slot_state
                             (retained_finalization_slot cert) source))
                       source))
               (target:=target)).
          -- exact (Hnumber eq_refl).
          -- apply
               cadence_honest_chorus_state_projects_remember_other_finalization.
             ++ exact Hslot.
             ++ apply cadence_honest_chorus_state_projects_put_other;
                  assumption.
          -- exact Hhandler.
        * inversion Hhandler; subst source'.
          apply
            cadence_honest_chorus_state_projects_remember_other_finalization.
          -- exact Hslot.
          -- apply cadence_honest_chorus_state_projects_put_other;
               assumption.
      + inversion Hhandler; subst source'.
        exact Hprojects.
    - inversion Hhandler; subst source'.
      exact Hprojects.
    - inversion Hhandler; subst source'.
      exact Hprojects.
  Qed.

  Lemma honest_net_handler_other_preserves_projection
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (source source' target : McpLocalStateT)
      (outputs : list (@McpOutput Validator Payload Root Sig))
      (sent : list (Validator * McpMessageT)) :
    mcp_message_slot msg <> watched_slot ->
    mcp_other_projection_condition
      (erm_message (effective_received_message src msg)) source ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_honest_net now me src msg source = (outputs, source', sent) ->
    cadence_honest_chorus_state_projects watched_slot source' target.
  Proof.
    intros Hslot Hnumber Hprojects Hhandler.
    unfold run_honest_net, honest_net_handler in Hhandler.
    fold run_honest_protocol_net in Hhandler.
    eapply
      (honest_protocol_message_handler_other_preserves_projection
         now me
         (erm_src (effective_received_message src msg))
         (erm_message (effective_received_message src msg))).
    - rewrite effective_received_message_slot.
      exact Hslot.
    - exact Hnumber.
    - exact Hprojects.
    - exact Hhandler.
  Qed.

  Lemma cadence_honest_net_other_full_stutters
      (now : LocalTime) (me src : Validator) (msg : McpMessageT)
      (source_local source_local' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target : McpLocalStateT)
      source_outputs source_sent source_commands :
    mcp_message_slot msg <> watched_slot ->
    mcp_other_projection_condition
      (erm_message (effective_received_message src msg))
      (cls_chorus source_local) ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local) target ->
    @cadence_honest_net_handler_full
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _ _ _ _
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock try_fast_commit_certificate
      try_fallback_metablock conductor_config acs_decision_delay
      now me src (CMsgChorus msg) source_local =
      (source_outputs, source_local', source_sent, source_commands) ->
    project_cadence_sent watched_slot source_sent = [] /\
    project_cadence_timer_commands watched_slot source_commands = [] /\
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target.
  Proof using Type.
    intros Hslot Hnumber Hprojects Hsource.
    unfold cadence_honest_net_handler_full in Hsource.
    fold
      (run_honest_net now me src msg (cls_chorus source_local)) in Hsource.
    destruct
      (run_honest_net now me src msg (cls_chorus source_local))
      as [[mcp_outputs chorus'] mcp_sent] eqn:Hmcp.
    destruct
      (cadence_finish_chorus_step
         (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
         validators conductor_config acs_decision_delay
         me now mcp_outputs chorus'
         (cls_conductor source_local) (cls_acs source_local))
      as [[[finished_outputs finished_state] routed_sent] routed_commands]
      eqn:Hfinish.
    inversion Hsource;
      subst source_outputs source_local' source_sent source_commands;
      clear Hsource.
    pose proof
      (honest_net_handler_messages_for_slot
         now me src msg (cls_chorus source_local) Hmcp) as Huniform.
    pose proof
      (mcp_sent_for_slot_other_from_uniform
         Hslot Huniform) as Hsent.
    pose proof
      (honest_net_handler_other_preserves_projection
         now me src msg Hslot Hnumber Hprojects Hmcp) as Hstate.
    destruct (cadence_finish_chorus_step_projects Hfinish)
      as [Hchorus [Hrouted_sent [Hrouted_commands _Houtput]]].
    split.
    {
      rewrite project_cadence_sent_app, project_wrap_mcp_sent.
      rewrite Hrouted_sent, app_nil_r, Hsent.
      reflexivity.
    }
    split.
    {
      exact Hrouted_commands.
    }
    {
      rewrite Hchorus.
      exact Hstate.
    }
  Qed.

  Lemma cadence_honest_deliver_step_projects
      (rest : list SourceEventT)
      (source source_after : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime)
      (source_packet : @timed_packet SourceTimedParams)
      (source_outputs : list CadenceOutputT)
      (source_packets : list (@timed_packet SourceTimedParams))
      (source_commands : list (timer_command CadenceTimerT)) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind :=
          match source_commands with
          | [] =>
              TimedEventDeliver
                source_packet source_outputs source_packets
          | _ :: _ =>
              TimedEventDeliverTimers
                source_packet source_outputs source_packets source_commands
          end;
      |} in
    node_is_honest (tp_dst source_packet) = true ->
    (forall source_local s,
      tn_state source (tp_dst source_packet) =
        (@CadenceHonestNodeState
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           CadenceByzantineData source_local) ->
      active_participating s (cls_chorus source_local) = true ->
      slot_number s = slot_number watched_slot ->
      s = watched_slot) ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    @timed_step SourceTimedParams source source_after source_event ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest source_after target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_timer_projects source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_deliveries_project source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hhonest Hactive_unique Hprojects Hstep.
    eapply
      cadence_step_projects_add_vacuous_chorus_timer_preserving_delivery.
    {
      intros v tm _Hhonest _Hwatched Htimer.
      destruct source_commands;
        cbn [event_timer] in Htimer;
        contradiction.
    }
    destruct
      (cadence_source_deliver_step_inv
         source_packet source_outputs source_packets source_commands Hstep)
      as [source_prefix [source_suffix [source_state' [source_sent
        [source_next' [Htime [Hsource_queue [Hstarted
          [Hsource_handler [Hsource_commands
            [Hsource_tag Hsource_after]]]]]]]]]]].
    subst source_after.
    pose proof
      (cadence_projected_states Hprojects (tp_dst source_packet)) as Hnode.
    inversion Hnode; subst; try congruence.
    replace (tn_state source (tp_dst source_packet)) with
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData source0)
      in Hsource_handler by exact H.
    change
      (cadence_net_handler
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
         sign_entry sign_fallback_entry sign_fallback_slot
         sign_commit_entries
         valid_chunk_message valid_vote_message valid_fast_metablock
         valid_commit_vote valid_fast_commit_certificate
         valid_fallback_vote valid_mvba_input
         try_fast_metablock try_fast_commit_certificate
         try_fallback_metablock conductor_config acs_decision_delay
         cadence_byzantine_net_handler
         (local_clock (tp_dst source_packet) event_time)
         (tp_dst source_packet) (tp_src source_packet)
         (tp_body source_packet)
         (@CadenceHonestNodeState
            Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
            CadenceByzantineData source0) =
       (source_outputs, source_state', source_sent))
      in Hsource_handler.
    cbn [cadence_net_handler] in Hsource_handler.
    destruct
      (cadence_honest_net_handler_full
         validators phase_gap
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
         sign_entry sign_fallback_entry sign_fallback_slot
         sign_commit_entries
         valid_chunk_message valid_vote_message valid_fast_metablock
         valid_commit_vote valid_fast_commit_certificate
         valid_fallback_vote valid_mvba_input
         try_fast_metablock try_fast_commit_certificate
         try_fallback_metablock conductor_config acs_decision_delay
         (local_clock (tp_dst source_packet) event_time)
         (tp_dst source_packet) (tp_src source_packet)
         (tp_body source_packet) source0)
      as [[[full_outputs full_state] full_sent] full_commands]
      eqn:Hfull.
    unfold cadence_honest_net_handler in Hsource_handler.
    rewrite Hfull in Hsource_handler.
    inversion Hsource_handler; subst source_outputs source_state' source_sent;
      clear Hsource_handler.
    assert
      (Hcommands :
        @net_timer_commands SourceTimedParams
          (local_clock (tp_dst source_packet) event_time)
          (tp_dst source_packet) (tp_src source_packet)
          (tp_body source_packet)
          (tn_state source (tp_dst source_packet)) =
        full_commands).
    {
      replace (tn_state source (tp_dst source_packet)) with
        (@CadenceHonestNodeState
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           CadenceByzantineData source0) by exact H.
      change
        (cadence_net_timer_commands
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock conductor_config acs_decision_delay
           (local_clock (tp_dst source_packet) event_time)
           (tp_dst source_packet) (tp_src source_packet)
           (tp_body source_packet)
           (@CadenceHonestNodeState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              CadenceByzantineData source0) =
         full_commands).
      cbn [cadence_net_timer_commands].
      unfold cadence_honest_net_timer_commands.
      rewrite Hfull.
      reflexivity.
    }
    rewrite Hcommands in Hprojects, Hstep |- *.
    destruct (tp_body source_packet) as [msg | acs_msg] eqn:Hbody.
    {
      destruct (mcp_message_for_slot watched_slot msg) eqn:Hwatched.
      {
        assert (Hslot : mcp_message_slot msg = watched_slot).
        {
          apply mcp_message_for_own_slot.
          exact Hwatched.
        }
          assert
            (Hsource_queue_projects :
              cadence_packet_queue_projects (watched_slot:=watched_slot)
                (source_prefix ++ source_packet :: source_suffix)
                (tn_packets target)).
          {
            rewrite <- Hsource_queue.
            exact (cadence_projected_packets Hprojects).
          }
          assert
            (Hproject_packet :
              project_cadence_packet_body watched_slot source_packet =
              Some (tp_dst source_packet, msg)).
          {
            destruct source_packet as
              [source_id source_sender source_src source_dst
                source_body source_sent_at].
            cbn in Hbody |- *.
            inversion Hbody; subst source_body.
            unfold project_cadence_packet_body.
            cbn.
            rewrite Hwatched.
            reflexivity.
          }
          destruct
            (cadence_packet_queue_projects_extract_projected
               source_prefix source_suffix source_packet
               (target_queue:=tn_packets target)
               (dst:=tp_dst source_packet) (msg:=msg)
               Hsource_queue_projects Hproject_packet)
            as [target_prefix [target_packet [target_suffix
                [Htarget_queue [Hpacket_projects Hrest_packets]]]]].
          pose proof Hpacket_projects as Hpacket_fields.
          destruct Hpacket_fields as
            [Hsender [Hsrc [Hdst [Hsent_at
              [Htarget_body Htarget_watched]]]]].
          assert
            (Htarget_body_eq :
              CMsgChorus msg = CMsgChorus (tp_body target_packet)).
          {
            transitivity (tp_body source_packet).
            {
              symmetry.
              exact Hbody.
            }
            {
              exact Htarget_body.
            }
          }
          inversion Htarget_body_eq; subst msg.
          destruct
            (run_honest_net
               (local_clock (tp_dst source_packet) event_time)
               (tp_dst source_packet) (tp_src source_packet)
               (tp_body target_packet) target0)
            as [[target_outputs target_state'] target_sent]
            eqn:Htarget.
          pose proof
            (cadence_honest_net_full_projects
               (local_clock (tp_dst source_packet) event_time)
               (tp_dst source_packet) (tp_src source_packet)
               (tp_body target_packet)
               source0
               (source_local':=full_state)
               (target:=target0) (target':=target_state')
               (source_outputs:=full_outputs)
               (target_outputs:=target_outputs)
               (source_sent:=full_sent) (target_sent:=target_sent)
               (source_commands:=full_commands)
               Hslot H2 Hfull Htarget)
            as Hfull_projects.
          destruct Hfull_projects as
            [Hsent_projection
              [Hcommands_projection
                [Hlocal_projection
                  [Houtputs_projection
                    [Hopened_outputs_projection
                      Hmvba_outputs_projection]]]]].
          eapply
            (cadence_honest_deliver_matched_step_projects
               (rest:=rest) (source:=source) (target:=target)
               (event_time:=event_time)
               (source_packet:=source_packet)
               (target_packet:=target_packet)
               source_prefix source_suffix target_prefix target_suffix
               (source_local:=source0)
               full_state
               (target_local:=target0)
               (target_local':=target_state')
               full_outputs
               (target_outputs:=target_outputs)
               full_sent
               (target_sent:=target_sent)
               full_commands
               (source_packets:=source_packets)
               (source_next':=source_next')).
          {
            exact Hhonest.
          }
          {
            exact Hprojects.
          }
          {
            exact Hpacket_projects.
          }
          {
            exact Hrest_packets.
          }
          {
            exact Htime.
          }
          {
            exact Hsource_queue.
          }
          {
            exact Htarget_queue.
          }
          {
            exact Hstarted.
          }
          {
            symmetry.
            exact H.
          }
          {
            transitivity (tn_state target (tp_dst source_packet)).
            {
              exact (f_equal (tn_state target) Hdst).
            }
            {
              symmetry.
              exact H0.
            }
          }
          {
            exact Hsource_tag.
          }
          {
            replace (tp_dst target_packet) with
              (tp_dst source_packet) by (symmetry; exact Hdst).
            replace (tp_src target_packet) with
              (tp_src source_packet) by (symmetry; exact Hsrc).
            replace (tn_state target (tp_dst source_packet)) with
              (@McpHonestState
                 Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                 ReplayState target0) by exact H0.
            change
              (@mcp_net_handler
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert ReplayState _ _ _ _ _ _
                 validators phase_gap
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
                 sign_entry sign_fallback_entry sign_fallback_slot
                 sign_commit_entries
                 valid_chunk_message valid_vote_message valid_fast_metablock
                 valid_commit_vote valid_fast_commit_certificate
                 valid_fallback_vote valid_mvba_input
                 try_fast_metablock try_fast_commit_certificate
                 try_fallback_metablock
                 (@cadence_replay_byzantine_net_handler
                    Validator Payload Root Chunk MerkleProof Share Sig
                    FastCommitCert MvbaCert)
                 (local_clock (tp_dst source_packet) event_time)
                 (tp_dst source_packet) (tp_src source_packet)
                 (tp_body target_packet)
                 (@McpHonestState
                    Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                    ReplayState target0) =
               (target_outputs,
                @McpHonestState
                  Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                  ReplayState target_state',
                target_sent)).
            cbn [mcp_net_handler].
            fold
              (run_honest_net
                 (local_clock (tp_dst source_packet) event_time)
                 (tp_dst source_packet) (tp_src source_packet)
                 (tp_body target_packet) target0).
            rewrite Htarget.
            reflexivity.
          }
          {
            replace (tp_dst target_packet) with
              (tp_dst source_packet) by (symmetry; exact Hdst).
            replace (tp_src target_packet) with
              (tp_src source_packet) by (symmetry; exact Hsrc).
            replace (tn_state target (tp_dst source_packet)) with
              (@McpHonestState
                 Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                 ReplayState target0) by exact H0.
            cbn [TargetTimedParams CadenceProjectedMcpTimedParams
              McpTimedParams McpTimedProtocolParams].
            reflexivity.
          }
          {
            exact Hsent_projection.
          }
          {
            exact Hcommands_projection.
          }
          {
            exact Hlocal_projection.
          }
          {
            exact Houtputs_projection.
          }
          {
            exact Hopened_outputs_projection.
          }
          {
            exact Hmvba_outputs_projection.
          }
      }
      {
        assert (Hother : mcp_message_slot msg <> watched_slot).
        {
          unfold mcp_message_for_slot in Hwatched.
          apply bool_decide_eq_false_1 in Hwatched.
          exact Hwatched.
        }
        assert
          (Hnumber :
            mcp_other_projection_condition
              (erm_message
                 (effective_received_message
                    (tp_src source_packet) msg))
              (cls_chorus source0)).
        {
          assert
            (Hother_effective :
              mcp_message_slot
                (erm_message
                   (effective_received_message
                      (tp_src source_packet) msg)) <>
              watched_slot).
          {
            rewrite effective_received_message_slot.
            exact Hother.
          }
          destruct
            (erm_message
               (effective_received_message (tp_src source_packet) msg)) as
            [chunk_msg
            | vote_msg
            | fast_slot fast_block
            | commit_vote
            | fast_slot fast_entries fast_certificate
            | fallback_vote
            | fallback_commit_vote
            | fallback_slot fallback_entries fallback_certificate
            | recovery_cert recovery_chunks
            | commit_slot commit_block commit_certificate
            | original_src buffered];
            cbn [mcp_other_projection_condition]
              in Hother_effective |- *.
          all: try exact I.
          all: try (
            intros Hparticipating Hsame_number;
            apply Hother_effective;
            eapply Hactive_unique;
            [symmetry; exact H
            | exact Hparticipating
            | exact Hsame_number]).
        }
        assert
          (Hstutters :
            project_cadence_sent watched_slot full_sent = [] /\
            project_cadence_timer_commands watched_slot full_commands = [] /\
            cadence_honest_chorus_state_projects
              watched_slot (cls_chorus full_state) target0).
        {
          eapply
            (cadence_honest_net_other_full_stutters
               (local_clock (tp_dst source_packet) event_time)
               (tp_dst source_packet) (tp_src source_packet) msg source0
               (source_local':=full_state) (target:=target0)
               (source_outputs:=full_outputs)
               (source_sent:=full_sent) (source_commands:=full_commands)).
          {
            exact Hother.
          }
          {
            exact Hnumber.
          }
          {
            exact H2.
          }
          {
            exact Hfull.
          }
        }
        destruct Hstutters as
          [Hsent_projection [Hcommands_projection Hlocal_projection]].
        assert
          (Hsource_queue_projects :
            cadence_packet_queue_projects (watched_slot:=watched_slot)
              (source_prefix ++ source_packet :: source_suffix)
              (tn_packets target)).
        {
          rewrite <- Hsource_queue.
          exact (cadence_projected_packets Hprojects).
        }
        assert
          (Hproject_none :
            project_cadence_packet_body watched_slot source_packet = None).
        {
          destruct source_packet as
            [source_id source_sender source_src source_dst
              source_body source_sent_at].
          cbn in Hbody |- *.
          inversion Hbody; subst source_body.
          unfold project_cadence_packet_body.
          cbn.
          rewrite Hwatched.
          reflexivity.
        }
        pose proof
          (@cadence_packet_queue_projects_remove_unprojected
             source_prefix source_suffix source_packet (tn_packets target)
             Hsource_queue_projects Hproject_none) as Hrest_packets.
        eapply
          (cadence_honest_deliver_stutter_step_projects
             (rest:=rest) (source:=source) (target:=target)
             (event_time:=event_time)
             source_packet source_prefix source_suffix
             (source_local:=source0) full_state
             (target_local:=target0)
             full_outputs full_sent full_commands
             (source_packets:=source_packets)
             (source_next':=source_next')).
        {
          exact Hhonest.
        }
        {
          exact Hprojects.
        }
        {
          exact Hrest_packets.
        }
        {
          exact Htime.
        }
        {
          exact Hsource_queue.
        }
        {
          symmetry.
          exact H.
        }
        {
          symmetry.
          exact H0.
        }
        {
          exact Hsource_tag.
        }
        {
          exact Hsent_projection.
        }
        {
          exact Hcommands_projection.
        }
        {
          exact Hproject_none.
        }
        {
          exact Hlocal_projection.
        }
      }
    }
    {
      pose proof
        (cadence_honest_net_acs_full_stutters
           (local_clock (tp_dst source_packet) event_time)
           (tp_dst source_packet) (tp_src source_packet) acs_msg source0
           (source_local':=full_state) (target:=target0)
           (source_outputs:=full_outputs)
           (source_sent:=full_sent) (source_commands:=full_commands)
           H2 Hfull) as Hstutters.
      destruct Hstutters as
        [Hsent_projection [Hcommands_projection Hlocal_projection]].
      assert
        (Hsource_queue_projects :
          cadence_packet_queue_projects (watched_slot:=watched_slot)
            (source_prefix ++ source_packet :: source_suffix)
            (tn_packets target)).
      {
        rewrite <- Hsource_queue.
        exact (cadence_projected_packets Hprojects).
      }
      assert
        (Hproject_none :
          project_cadence_packet_body watched_slot source_packet = None).
      {
        destruct source_packet as
          [source_id source_sender source_src source_dst
            source_body source_sent_at].
        cbn in Hbody |- *.
        inversion Hbody; subst source_body.
        unfold project_cadence_packet_body.
        reflexivity.
      }
      pose proof
        (@cadence_packet_queue_projects_remove_unprojected
           source_prefix source_suffix source_packet (tn_packets target)
           Hsource_queue_projects Hproject_none) as Hrest_packets.
      eapply
        (cadence_honest_deliver_stutter_step_projects
           (rest:=rest) (source:=source) (target:=target)
           (event_time:=event_time)
           source_packet source_prefix source_suffix
           (source_local:=source0) full_state
           (target_local:=target0)
           full_outputs full_sent full_commands
           (source_packets:=source_packets)
           (source_next':=source_next')).
      {
        exact Hhonest.
      }
      {
        exact Hprojects.
      }
      {
        exact Hrest_packets.
      }
      {
        exact Htime.
      }
      {
        exact Hsource_queue.
      }
      {
        symmetry.
        exact H.
      }
      {
        symmetry.
        exact H0.
      }
      {
        exact Hsource_tag.
      }
      {
        exact Hsent_projection.
      }
      {
        exact Hcommands_projection.
      }
      {
        exact Hproject_none.
      }
      {
        exact Hlocal_projection.
      }
    }
  Qed.

  Lemma cadence_honest_chorus_timer_matched_step_projects
      (rest : list SourceEventT)
      (source : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime) (h : Validator)
      (tm : @McpTimer Validator)
      (source_scheduled : @scheduled_timer SourceTimedParams)
      (target_scheduled : @scheduled_timer TargetTimedParams)
      (source_prefix source_suffix :
        list (@scheduled_timer SourceTimedParams))
      (target_prefix target_suffix :
        list (@scheduled_timer TargetTimedParams))
      (source_local source_local' :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target_local target_local' : McpLocalStateT)
      (source_outputs : list CadenceOutputT)
      (target_outputs : list (@McpOutput Validator Payload Root Sig))
      (source_sent : list (Validator * CadenceMessageT))
      (target_sent : list (Validator * McpMessageT))
      (source_commands : list (timer_command CadenceTimerT))
      (target_commands : list (timer_command (@McpTimer Validator)))
      (source_packets : list (@timed_packet SourceTimedParams))
      (source_next' : nat) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventTimer SourceTimedParams
            h (CTimerChorus tm) source_outputs
            source_packets source_commands;
      |} in
    node_is_honest h = true ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    cadence_timer_projects
      (watched_slot:=watched_slot) source_scheduled target_scheduled ->
    cadence_timer_queue_projects (watched_slot:=watched_slot)
      (source_prefix ++ source_suffix) (target_prefix ++ target_suffix) ->
    tn_time source < event_time ->
    tn_timers source =
      source_prefix ++ source_scheduled :: source_suffix ->
    tn_timers target =
      target_prefix ++ target_scheduled :: target_suffix ->
    st_owner source_scheduled = h ->
    st_timer source_scheduled = CTimerChorus tm ->
    In h (tn_started source) ->
    st_deadline source_scheduled <= local_clock h event_time ->
    tn_state source h =
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData source_local) ->
    tn_state target h =
      (@McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         ReplayState target_local) ->
    @tag_packets_from SourceTimedParams
      event_time (tn_next_id source) h source_sent =
      (source_packets, source_next') ->
    @handle_timer TargetTimedParams
      (local_clock h event_time) h tm (tn_state target h) =
      (target_outputs,
       @McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         ReplayState target_local',
       target_sent, target_commands) ->
    project_cadence_sent watched_slot source_sent =
      mcp_sent_for_slot watched_slot target_sent ->
    project_cadence_timer_commands watched_slot source_commands =
      List.filter
        (fun command =>
           match command with
           | ScheduleTimerAt _ payload =>
               mcp_timer_for_slot watched_slot payload
           end)
        target_commands ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target_local' ->
    (forall pv,
      In (MOutputFinalized pv) target_outputs ->
      In (COutputChorus (MOutputFinalized pv)) source_outputs) ->
    (forall s mb,
      In (MOutputMvbaPropose s mb) target_outputs ->
      In (COutputChorus (MOutputMvbaPropose s mb)) source_outputs) ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest
        (source
           &: _tn_time .= event_time
           &: _tn_state .=
                (@update_node_state SourceTimedParams
                   (tn_state source) h
                   (@CadenceHonestNodeState
                      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                      CadenceByzantineData source_local'))
           &: _tn_packets .= (source_packets ++ tn_packets source)
           &: _tn_timers .=
                (@apply_timer_commands SourceTimedParams
                   h source_commands (source_prefix ++ source_suffix))
           &: _tn_next_id .= source_next')
        target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_timer_projects source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hhonest Hprojects Htimer_projects Hrest_timers
      Htime Hsource_timers Htarget_timers Hsource_owner Hsource_timer
      Hstarted Hdeadline Hsource_state Htarget_state Hsource_tag
      Htarget_handler Hsent_projection Hcommands_projection
      Hlocal_projection Houtputs_projection Hmvba_outputs_projection.
    destruct source_scheduled as
      [source_owner source_deadline source_payload].
    destruct target_scheduled as
      [target_owner target_deadline target_payload].
    cbn in *.
    destruct Htimer_projects as
      [Htarget_owner [Htarget_deadline
        [projected_tm [Hprojected_source
          [Htarget_timer Htarget_for_slot]]]]].
    cbn in Htarget_owner, Htarget_deadline, Hprojected_source,
      Htarget_timer, Htarget_for_slot.
    rewrite Hsource_owner in *; clear Hsource_owner.
    rewrite Hsource_timer in *; clear Hsource_timer.
    assert (Htarget_payload : target_payload = tm) by congruence.
    rewrite Htarget_owner in *; clear Htarget_owner.
    rewrite Htarget_deadline in *; clear Htarget_deadline.
    rewrite Htarget_payload in *; clear Htarget_payload.
    destruct
      (@tag_packets_from TargetTimedParams
         event_time (tn_next_id target) h
         target_sent)
      as [target_packets target_next'] eqn:Htarget_tag.
    pose proof
      (cadence_tag_packets_from_projects
         event_time (tn_next_id source) (tn_next_id target)
         h source_sent target_sent
         Hsent_projection) as Htag_projection.
    rewrite Hsource_tag, Htarget_tag in Htag_projection.
    cbn in Htag_projection.
    exists
      (target
         &: _tn_time .= event_time
         &: _tn_state .=
              (@update_node_state TargetTimedParams
                 (tn_state target) h
                 (@McpHonestState
                    Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                    ReplayState target_local'))
         &: _tn_packets .= (target_packets ++ tn_packets target)
         &: _tn_timers .=
              (@apply_timer_commands TargetTimedParams
                 h target_commands
                 (target_prefix ++ target_suffix))
         &: _tn_next_id .= target_next').
    exists
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventTimer TargetTimedParams
            h tm target_outputs
            target_packets target_commands;
      |}.
    split.
    {
      eapply TimedStepTimer
        with
          (pre:=target_prefix)
          (post:=target_suffix)
          (sent:=target_sent)
          (scheduled:=
             @mkScheduledTimer TargetTimedParams
               h source_deadline tm).
      {
        exact
          (eq_ind
             (tn_time source) (fun t => t < event_time) Htime
             (tn_time target) (cadence_projected_time Hprojects)).
      }
      {
        exact Htarget_timers.
      }
      {
        exact
          (eq_ind
             (tn_started source)
             (fun started => In h started)
             Hstarted
             (tn_started target) (cadence_projected_started Hprojects)).
      }
      {
        cbn.
        exact Hdeadline.
      }
      {
        exact Htarget_handler.
      }
      {
        exact Htarget_tag.
      }
    }
    split.
    {
      eapply
        (@cadence_network_projects_after_handler
           {|
             te_time := event_time;
             te_kind :=
               @TimedEventTimer SourceTimedParams
                 h (CTimerChorus tm)
                 source_outputs source_packets source_commands;
           |}
           rest h source
           (source
              &: _tn_time .= event_time
              &: _tn_state .=
                   (@update_node_state SourceTimedParams
                      (tn_state source) h
                      (@CadenceHonestNodeState
                         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                         CadenceByzantineData source_local'))
              &: _tn_packets .= (source_packets ++ tn_packets source)
              &: _tn_timers .=
                   (@apply_timer_commands SourceTimedParams
                      h source_commands
                      (source_prefix ++ source_suffix))
              &: _tn_next_id .= source_next')
           target
           (target
              &: _tn_time .= event_time
              &: _tn_state .=
                   (@update_node_state TargetTimedParams
                      (tn_state target) h
                      (@McpHonestState
                         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                         ReplayState target_local'))
              &: _tn_packets .= (target_packets ++ tn_packets target)
              &: _tn_timers .=
                   (@apply_timer_commands TargetTimedParams
                      h target_commands
                      (target_prefix ++ target_suffix))
              &: _tn_next_id .= target_next')
           (@CadenceHonestNodeState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              CadenceByzantineData source_local')
           (@McpHonestState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              ReplayState target_local')).
      { reflexivity. }
      { exact Hprojects. }
      {
        eapply CadenceHonestNodeStateProjects.
        { exact Hhonest. }
        { exact Hlocal_projection. }
      }
      {
        repeat rewrite tn_time_set_tn_next_id.
        repeat rewrite tn_time_set_tn_timers.
        repeat rewrite tn_time_set_tn_packets.
        repeat rewrite tn_time_set_tn_state.
        repeat rewrite tn_time_set_tn_time.
        reflexivity.
      }
      {
        repeat rewrite tn_started_set_tn_next_id.
        repeat rewrite tn_started_set_tn_timers.
        repeat rewrite tn_started_set_tn_packets.
        repeat rewrite tn_started_set_tn_state.
        repeat rewrite tn_started_set_tn_time.
        exact (cadence_projected_started Hprojects).
      }
      {
        repeat rewrite tn_state_set_tn_next_id.
        repeat rewrite tn_state_set_tn_timers.
        repeat rewrite tn_state_set_tn_packets.
        repeat rewrite tn_state_set_tn_state.
        reflexivity.
      }
      {
        repeat rewrite tn_state_set_tn_next_id.
        repeat rewrite tn_state_set_tn_timers.
        repeat rewrite tn_state_set_tn_packets.
        repeat rewrite tn_state_set_tn_state.
        reflexivity.
      }
      {
        repeat rewrite tn_packets_set_tn_next_id.
        repeat rewrite tn_packets_set_tn_timers.
        repeat rewrite tn_packets_set_tn_packets.
        eapply cadence_packet_queue_projects_app.
        { exact Htag_projection. }
        { exact (cadence_projected_packets Hprojects). }
      }
      {
        repeat rewrite tn_timers_set_tn_next_id.
        repeat rewrite tn_timers_set_tn_timers.
        change
          (cadence_timer_queue_projects
             (watched_slot:=watched_slot)
             (@apply_timer_commands SourceTimedParams
                h source_commands
                (source_prefix ++ source_suffix))
             (@apply_timer_commands TargetTimedParams
                h target_commands
                (target_prefix ++ target_suffix))).
        eapply cadence_apply_timer_commands_projects.
        { exact Hcommands_projection. }
        { exact Hrest_timers. }
      }
    }
    split.
    {
      intros v pv Houtput.
      change
        (h = v /\
         In (MOutputFinalized pv) target_outputs) in Houtput.
      destruct Houtput as [Hv Houtput].
      subst v.
      split; [reflexivity |].
      exact (Houtputs_projection pv Houtput).
    }
    split.
    {
      intros v opened _Hhonest Houtput.
      change
        (h = v /\ In (MOutputOpened opened) target_outputs) in Houtput.
      destruct Houtput as [Hv Houtput].
      subst v.
      exfalso.
      rewrite Htarget_state in Htarget_handler.
      exact
        ((@mcp_timer_handler_honest_no_opened_output
            Validator Payload Root Chunk MerkleProof Share Sig
            FastCommitCert MvbaCert ReplayState _
            validators network_delta phase_gap proposal_root proposal_chunk
            proposal_merkle_proof fallback_reencoded_chunk
            fallback_reencoded_merkle_proof decrypt_share
            fallback_decoded_root sign_proposal_root sign_entry
            sign_fallback_entry sign_fallback_slot valid_fast_metablock valid_mvba_input
            try_fallback_metablock
            (@cadence_replay_byzantine_timer_handler
               Validator Payload Root Chunk MerkleProof Share Sig
               FastCommitCert MvbaCert)
            (local_clock h event_time) h tm target_local target_local'
            target_outputs target_sent target_commands opened
            Htarget_handler)
           Houtput).
    }
    split.
    {
      intros v target_tm Hhonest' Hwatched Hsource_timer.
      cbn [event_timer] in Hsource_timer |- *.
      destruct Hsource_timer as [Hv Htm].
      inversion Htm; subst target_tm.
      split.
      {
        exact Hv.
      }
      {
        reflexivity.
      }
    }
    split.
    {
      intros v deadline target_tm _Hhonest Hwatched Htarget_schedule.
      unfold event_schedules_timer in Htarget_schedule |- *.
      destruct Htarget_schedule
        as [commands [Htarget_event Htarget_command]].
      cbn [event_timer_commands] in Htarget_event.
      destruct Htarget_event as [Hv Hcommands].
      subst v commands.
      exists source_commands.
      split.
      {
        cbn [event_timer_commands].
        split; reflexivity.
      }
      {
        eapply project_cadence_timer_commands_in_source.
        {
          exact Hwatched.
        }
        {
          rewrite Hcommands_projection.
          apply List.filter_In.
          split.
          {
            exact Htarget_command.
          }
          {
            exact Hwatched.
          }
        }
      }
    }
    split.
    {
      intros v s mb _Hhonest Houtput.
      change
        (h = v /\ In (MOutputMvbaPropose s mb) target_outputs)
        in Houtput.
      destruct Houtput as [Hhv Houtput].
      subst v.
      split.
      {
        reflexivity.
      }
      {
        exact (Hmvba_outputs_projection s mb Houtput).
      }
    }
    {
      intros v mb cert _Hhonest.
      split; intros Hinput.
      {
        destruct Hinput as [now Hinput].
        cbn [event_input] in Hinput.
        contradiction.
      }
      {
        cbn [event_input] in Hinput.
        contradiction.
      }
    }
  Qed.

  Lemma cadence_honest_timer_stutter_step_projects
      (rest : list SourceEventT)
      (source : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime) (h : Validator)
      (source_timer : CadenceTimerT)
      (source_prefix source_suffix :
        list (@scheduled_timer SourceTimedParams))
      (source_local source_local' :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target_local : McpLocalStateT)
      (source_outputs : list CadenceOutputT)
      (source_sent : list (Validator * CadenceMessageT))
      (source_commands : list (timer_command CadenceTimerT))
      (source_packets : list (@timed_packet SourceTimedParams))
      (source_next' : nat) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventTimer SourceTimedParams
            h source_timer source_outputs source_packets source_commands;
      |} in
    node_is_honest h = true ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    cadence_timer_queue_projects (watched_slot:=watched_slot)
      (source_prefix ++ source_suffix) (tn_timers target) ->
    tn_time source < event_time ->
    tn_state source h =
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData source_local) ->
    tn_state target h =
      (@McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         ReplayState target_local) ->
    @tag_packets_from SourceTimedParams
      event_time (tn_next_id source) h source_sent =
      (source_packets, source_next') ->
    project_cadence_sent watched_slot source_sent = [] ->
    project_cadence_timer_commands watched_slot source_commands = [] ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target_local ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest
        (source
           &: _tn_time .= event_time
           &: _tn_state .=
                (@update_node_state SourceTimedParams
                   (tn_state source) h
                   (@CadenceHonestNodeState
                      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                      CadenceByzantineData source_local'))
           &: _tn_packets .= (source_packets ++ tn_packets source)
           &: _tn_timers .=
                (@apply_timer_commands SourceTimedParams
                   h source_commands (source_prefix ++ source_suffix))
           &: _tn_next_id .= source_next')
        target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hhonest Hprojects Hrest_timers Htime
      Hsource_state Htarget_state Hsource_tag
      Hsent_projection Hcommands_projection Hlocal_projection.
    pose proof
      (cadence_tag_packets_from_projects
         event_time (tn_next_id source) (tn_next_id target)
         h source_sent [] Hsent_projection) as Htag_projection.
    rewrite Hsource_tag in Htag_projection.
    cbn in Htag_projection.
    exists (target &: _tn_time .= event_time).
    exists
      {|
        te_time := event_time;
        te_kind := TimedEventIdle;
      |}.
    split.
    {
      apply TimedStepTimeAdvance.
      exact
        (eq_ind
           (tn_time source) (fun t => t < event_time) Htime
           (tn_time target) (cadence_projected_time Hprojects)).
    }
    split.
    {
      eapply
        (@cadence_network_projects_after_source_handler
           {|
             te_time := event_time;
             te_kind :=
               @TimedEventTimer SourceTimedParams
                 h source_timer source_outputs
                 source_packets source_commands;
           |}
           rest h source
           (source
              &: _tn_time .= event_time
              &: _tn_state .=
                   (@update_node_state SourceTimedParams
                      (tn_state source) h
                      (@CadenceHonestNodeState
                         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                         CadenceByzantineData source_local'))
              &: _tn_packets .= (source_packets ++ tn_packets source)
              &: _tn_timers .=
                   (@apply_timer_commands SourceTimedParams
                      h source_commands (source_prefix ++ source_suffix))
              &: _tn_next_id .= source_next')
           target (target &: _tn_time .= event_time)
           (@CadenceHonestNodeState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              CadenceByzantineData source_local')).
      { reflexivity. }
      { exact Hprojects. }
      {
        rewrite Htarget_state.
        eapply CadenceHonestNodeStateProjects.
        { exact Hhonest. }
        { exact Hlocal_projection. }
      }
      {
        repeat rewrite tn_time_set_tn_next_id.
        repeat rewrite tn_time_set_tn_timers.
        repeat rewrite tn_time_set_tn_packets.
        repeat rewrite tn_time_set_tn_state.
        repeat rewrite tn_time_set_tn_time.
        reflexivity.
      }
      {
        repeat rewrite tn_started_set_tn_next_id.
        repeat rewrite tn_started_set_tn_timers.
        repeat rewrite tn_started_set_tn_packets.
        repeat rewrite tn_started_set_tn_state.
        repeat rewrite tn_started_set_tn_time.
        exact (cadence_projected_started Hprojects).
      }
      {
        repeat rewrite tn_state_set_tn_next_id.
        repeat rewrite tn_state_set_tn_timers.
        repeat rewrite tn_state_set_tn_packets.
        repeat rewrite tn_state_set_tn_state.
        reflexivity.
      }
      {
        rewrite tn_state_set_tn_time.
        reflexivity.
      }
      {
        repeat rewrite tn_packets_set_tn_next_id.
        repeat rewrite tn_packets_set_tn_timers.
        repeat rewrite tn_packets_set_tn_packets.
        repeat rewrite tn_packets_set_tn_state.
        repeat rewrite tn_packets_set_tn_time.
        change
          (cadence_packet_queue_projects
             (source_packets ++ tn_packets source)
             ([] ++ tn_packets target)).
        eapply cadence_packet_queue_projects_app.
        { exact Htag_projection. }
        { exact (cadence_projected_packets Hprojects). }
      }
      {
        repeat rewrite tn_timers_set_tn_next_id.
        repeat rewrite tn_timers_set_tn_timers.
        repeat rewrite tn_timers_set_tn_packets.
        repeat rewrite tn_timers_set_tn_state.
        repeat rewrite tn_timers_set_tn_time.
        change
          (cadence_timer_queue_projects
             (watched_slot:=watched_slot)
             (@apply_timer_commands SourceTimedParams
                h source_commands (source_prefix ++ source_suffix))
             (@apply_timer_commands TargetTimedParams
                h [] (tn_timers target))).
        eapply cadence_apply_timer_commands_projects.
        { exact Hcommands_projection. }
        { exact Hrest_timers. }
      }
    }
    split.
    {
      intros v pv Houtput.
      change False in Houtput.
      contradiction.
    }
    split.
    {
      exact
        (cadence_idle_event_openings_project
           {|
             te_time := event_time;
             te_kind :=
               @TimedEventTimer SourceTimedParams
                 h source_timer source_outputs source_packets source_commands;
           |}
           (event_time:=event_time)).
    }
    split.
    {
      intros v deadline tm _Hhonest _Hwatched Hschedule.
      unfold event_schedules_timer in Hschedule.
      destruct Hschedule as [commands [Hcommands _]].
      cbn [event_timer_commands] in Hcommands.
      contradiction.
    }
    split.
    {
      intros v s mb _Hhonest Houtput.
      cbn [event_outputs] in Houtput.
      contradiction.
    }
    {
      intros v mb cert _Hhonest.
      split; intros Hinput.
      {
        destruct Hinput as [now Hinput].
        cbn [event_input] in Hinput.
        contradiction.
      }
      {
        cbn [event_input] in Hinput.
        contradiction.
      }
    }
  Qed.

  Lemma honest_phase_timer_messages_for_slot
      (now : LocalTime) (me : Validator) (s : SlotT)
      (tm : @McpTimer Validator)
      (source source' : McpLocalStateT)
      source_outputs source_sent source_commands :
    (tm = MTimerVote s \/
     tm = MTimerFallback s \/
     tm = MTimerMvba s) ->
    run_honest_timer now me tm source =
      (source_outputs, source', source_sent, source_commands) ->
    mcp_sent_messages_for_slot s source_sent.
  Proof.
    intros Htimer Hhandler.
    destruct Htimer as [Htimer | [Htimer | Htimer]]; subst tm;
      unfold run_honest_timer, honest_timer_handler,
        slot_phase_timer_step in Hhandler;
      destruct
        (@slot_phase_step
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root sign_entry
           sign_fallback_entry sign_fallback_slot valid_fast_metablock
           valid_mvba_input try_fallback_metablock
           me now s source)
        as [[phase_outputs phase_state] phase_sent]
        eqn:Hphase;
      inversion Hhandler; subst; clear Hhandler.
    all: eapply slot_phase_messages_for_slot; exact Hphase.
  Qed.

  Lemma cadence_honest_phase_timer_other_full_stutters
      (now : LocalTime) (me : Validator) (other_slot : SlotT)
      (tm : @McpTimer Validator)
      (source_local source_local' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target : McpLocalStateT)
      source_outputs source_sent source_commands :
    (tm = MTimerVote other_slot \/
     tm = MTimerFallback other_slot \/
     tm = MTimerMvba other_slot) ->
    other_slot <> watched_slot ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local) target ->
    @cadence_honest_timer_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerChorus tm) source_local =
      (source_outputs, source_local', source_sent, source_commands) ->
    project_cadence_sent watched_slot source_sent = [] /\
    project_cadence_timer_commands watched_slot source_commands = [] /\
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target.
  Proof.
    intros Htimer Hother Hprojects Hsource.
    cbn [cadence_honest_timer_handler] in Hsource.
    fold (run_honest_timer now me tm (cls_chorus source_local)) in Hsource.
    destruct (run_honest_timer now me tm (cls_chorus source_local))
      as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hmcp.
    destruct
      (cadence_finish_chorus_step
         (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
         validators conductor_config acs_decision_delay
         me now mcp_outputs chorus'
         (cls_conductor source_local) (cls_acs source_local))
      as [[[finished_outputs finished_state] routed_sent] routed_commands]
      eqn:Hfinish.
    inversion Hsource;
      subst source_outputs source_local' source_sent source_commands;
      clear Hsource.
    destruct
      (cadence_honest_phase_timer_other_stutters
         (other_slot:=other_slot) (tm:=tm)
         now me Htimer Hother Hprojects Hmcp)
      as [Hmcp_commands Hstate].
    pose proof
      (honest_phase_timer_messages_for_slot
         now me (s:=other_slot) (tm:=tm)
         (cls_chorus source_local) Htimer Hmcp) as Huniform.
    pose proof
      (mcp_sent_for_slot_other_from_uniform
         (s:=other_slot) (sent:=mcp_sent)
         Hother Huniform) as Hmcp_sent.
    destruct (cadence_finish_chorus_step_projects Hfinish)
      as [Hchorus [Hrouted_sent [Hrouted_commands _]]].
    split.
    {
      rewrite project_cadence_sent_app, project_wrap_mcp_sent.
      rewrite Hrouted_sent, app_nil_r, Hmcp_sent.
      reflexivity.
    }
    split.
    {
      rewrite project_cadence_timer_commands_app.
      rewrite project_wrap_mcp_timer_commands.
      rewrite Hrouted_commands, app_nil_r, Hmcp_commands.
      reflexivity.
    }
    {
      rewrite Hchorus.
      exact Hstate.
    }
  Qed.

  Lemma cadence_honest_slot_start_timer_other_full_stutters
      (now : LocalTime) (me : Validator) (other_slot : SlotT)
      (source_local source_local' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target : McpLocalStateT)
      source_outputs source_sent source_commands :
    other_slot <> watched_slot ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local) target ->
    @cadence_honest_timer_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerChorus (MTimerSlotStart other_slot)) source_local =
      (source_outputs, source_local', source_sent, source_commands) ->
    project_cadence_sent watched_slot source_sent = [] /\
    project_cadence_timer_commands watched_slot source_commands = [] /\
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target.
  Proof.
    intros Hother Hprojects Hsource.
    cbn [cadence_honest_timer_handler] in Hsource.
    fold
      (run_honest_timer now me (MTimerSlotStart other_slot)
         (cls_chorus source_local)) in Hsource.
    destruct
      (run_honest_timer now me (MTimerSlotStart other_slot)
         (cls_chorus source_local))
      as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hmcp.
    destruct
      (cadence_finish_chorus_step
         (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
         validators conductor_config acs_decision_delay
         me now mcp_outputs chorus'
         (cls_conductor source_local) (cls_acs source_local))
      as [[[finished_outputs finished_state] routed_sent] routed_commands]
      eqn:Hfinish.
    inversion Hsource;
      subst source_outputs source_local' source_sent source_commands;
      clear Hsource.
    destruct
      (cadence_honest_slot_start_timer_other_stutters
         now me Hother Hprojects Hmcp)
      as [Hmcp_outputs [Hmcp_sent [Hmcp_commands Hstate]]].
    destruct (cadence_finish_chorus_step_projects Hfinish)
      as [Hchorus [Hrouted_sent [Hrouted_commands _]]].
    split.
    {
      rewrite project_cadence_sent_app, project_wrap_mcp_sent.
      rewrite Hrouted_sent, app_nil_r, Hmcp_sent.
      reflexivity.
    }
    split.
    {
      rewrite project_cadence_timer_commands_app.
      rewrite project_wrap_mcp_timer_commands.
      rewrite Hrouted_commands, app_nil_r, Hmcp_commands.
      reflexivity.
    }
    {
      rewrite Hchorus.
      exact Hstate.
    }
  Qed.

  Lemma cadence_honest_chorus_timer_watched_full_projects
      (now : LocalTime) (me : Validator) (tm : @McpTimer Validator)
      (source_local source_local' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target target' : McpLocalStateT)
      source_outputs target_outputs source_sent target_sent
      source_commands target_commands :
    mcp_timer_for_slot watched_slot tm = true ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local) target ->
    @cadence_honest_timer_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerChorus tm) source_local =
      (source_outputs, source_local', source_sent, source_commands) ->
    run_honest_timer now me tm target =
      (target_outputs, target', target_sent, target_commands) ->
    project_cadence_sent watched_slot source_sent =
      mcp_sent_for_slot watched_slot target_sent /\
    project_cadence_timer_commands watched_slot source_commands =
      List.filter
        (fun command =>
           match command with
           | ScheduleTimerAt _ payload =>
               mcp_timer_for_slot watched_slot payload
           end)
        target_commands /\
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target' /\
    (forall pv,
      In (MOutputFinalized pv) target_outputs ->
      In (COutputChorus (MOutputFinalized pv)) source_outputs) /\
    (forall s mb,
      In (MOutputMvbaPropose s mb) target_outputs ->
      In (COutputChorus (MOutputMvbaPropose s mb)) source_outputs).
  Proof.
    intros Hwatched Hprojects Hsource Htarget.
    destruct tm as [s | s | s | s].
    all: change (bool_decide (s = watched_slot) = true) in Hwatched.
    all: apply bool_decide_eq_true_1 in Hwatched.
    all: subst s.
    - eapply cadence_honest_slot_start_timer_full_projects; eassumption.
    - eapply cadence_honest_phase_timer_full_projects.
      + left. reflexivity.
      + exact Hprojects.
      + exact Hsource.
      + exact Htarget.
    - eapply cadence_honest_phase_timer_full_projects.
      + right. left. reflexivity.
      + exact Hprojects.
      + exact Hsource.
      + exact Htarget.
    - eapply cadence_honest_phase_timer_full_projects.
      + right. right. reflexivity.
      + exact Hprojects.
      + exact Hsource.
      + exact Htarget.
  Qed.

  Lemma cadence_honest_chorus_timer_other_full_stutters
      (now : LocalTime) (me : Validator) (tm : @McpTimer Validator)
      (source_local source_local' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target : McpLocalStateT)
      source_outputs source_sent source_commands :
    mcp_timer_for_slot watched_slot tm = false ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local) target ->
    @cadence_honest_timer_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerChorus tm) source_local =
      (source_outputs, source_local', source_sent, source_commands) ->
    project_cadence_sent watched_slot source_sent = [] /\
    project_cadence_timer_commands watched_slot source_commands = [] /\
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target.
  Proof.
    intros Hother Hprojects Hsource.
    destruct tm as [s | s | s | s].
    all: change (bool_decide (s = watched_slot) = false) in Hother.
    all: apply bool_decide_eq_false_1 in Hother.
    - eapply cadence_honest_slot_start_timer_other_full_stutters;
        eassumption.
    - eapply cadence_honest_phase_timer_other_full_stutters.
      + left. reflexivity.
      + exact Hother.
      + exact Hprojects.
      + exact Hsource.
    - eapply cadence_honest_phase_timer_other_full_stutters.
      + right. left. reflexivity.
      + exact Hother.
      + exact Hprojects.
      + exact Hsource.
    - eapply cadence_honest_phase_timer_other_full_stutters.
      + right. right. reflexivity.
      + exact Hother.
      + exact Hprojects.
      + exact Hsource.
  Qed.

  Lemma cadence_honest_acs_timer_full_stutters
      (now : LocalTime) (me : Validator) (window : nat)
      (source_local source_local' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target : McpLocalStateT)
      source_outputs source_sent source_commands :
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local) target ->
    @cadence_honest_timer_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerAcsDecide window) source_local =
      (source_outputs, source_local', source_sent, source_commands) ->
    project_cadence_sent watched_slot source_sent = [] /\
    project_cadence_timer_commands watched_slot source_commands = [] /\
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target.
  Proof.
    intros Hprojects Hsource.
    cbn [cadence_honest_timer_handler] in Hsource.
    destruct
      (cadence_acs_handle_decide_timer
         validators window (cls_acs source_local))
      as [acs_outputs acs'] eqn:Hacs.
    destruct
      (cadence_finish_acs_step
         conductor_config now acs_outputs
         (cls_chorus source_local) (cls_conductor source_local) acs')
      as [[finished_outputs finished_state] finished_commands] eqn:Hfinish.
    inversion Hsource;
      subst source_outputs source_local' source_sent source_commands;
      clear Hsource.
    destruct
      (cadence_finish_acs_step_stutters
         now acs_outputs
         (cls_chorus source_local) (cls_conductor source_local) acs'
         Hfinish) as [Hchorus Hcommands].
    split; [reflexivity |].
    split.
    { exact Hcommands. }
    { rewrite Hchorus. exact Hprojects. }
  Qed.

  Lemma cadence_honest_open_timer_inactive_full_stutters
      (now : LocalTime) (me : Validator) (fired : SlotT)
      (watched_slot_no : nat)
      (source_local source_local' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target : McpLocalStateT)
      source_outputs source_sent source_commands :
    watched_slot = acs_slot_at conductor_config watched_slot_no ->
    slot_number watched_slot = watched_slot_no ->
    (forall scheduled_slot_no,
      In scheduled_slot_no
        (acs_scheduled_slots (cls_conductor source_local)) ->
      slot_number (acs_slot_at conductor_config scheduled_slot_no) =
      scheduled_slot_no) ->
    (slot_opened watched_slot (cls_chorus source_local) ||
     slot_resolved watched_slot (cls_chorus source_local)) = true ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local) target ->
    @cadence_honest_timer_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerOpenSlot fired) source_local =
      (source_outputs, source_local', source_sent, source_commands) ->
    project_cadence_sent watched_slot source_sent = [] /\
    project_cadence_timer_commands watched_slot source_commands = [] /\
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target.
  Proof using source_trace.
    intros Hwatched Hwatched_number Hnumbers Hinactive Hprojects Hsource.
    cbn [cadence_honest_timer_handler] in Hsource.
    fold
      (run_open_scheduled_prefix
         me (slot_number fired)
         (acs_scheduled_slots (cls_conductor source_local))
         (cls_chorus source_local))
      in Hsource.
    destruct
      (run_open_scheduled_prefix
         me (slot_number fired)
         (acs_scheduled_slots (cls_conductor source_local))
         (cls_chorus source_local))
      as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hopen.
    destruct
      (cadence_finish_chorus_step
         (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
         validators conductor_config acs_decision_delay
         me now mcp_outputs chorus'
         (cls_conductor source_local) (cls_acs source_local))
      as [[[finished_outputs finished_state] routed_sent] routed_commands]
      eqn:Hfinish.
    inversion Hsource;
      subst source_outputs source_local' source_sent source_commands;
      clear Hsource.
    destruct
      (cadence_open_scheduled_prefix_inactive_stutters
         me (slot_number fired)
         (acs_scheduled_slots (cls_conductor source_local))
         (watched_slot_no:=watched_slot_no)
         Hwatched Hwatched_number Hnumbers Hinactive Hprojects Hopen)
      as [Hmcp_sent [Hmcp_commands Hstate]].
    destruct (cadence_finish_chorus_step_projects Hfinish)
      as [Hchorus [Hrouted_sent [Hrouted_commands _]]].
    split.
    {
      rewrite project_cadence_sent_app, project_wrap_mcp_sent.
      rewrite Hrouted_sent, app_nil_r, Hmcp_sent.
      reflexivity.
    }
    split.
    {
      rewrite project_cadence_timer_commands_app.
      rewrite project_wrap_mcp_timer_commands.
      rewrite Hrouted_commands, app_nil_r, Hmcp_commands.
      reflexivity.
    }
    {
      rewrite Hchorus.
      exact Hstate.
    }
  Qed.

  Lemma cadence_honest_open_timer_matched_step_projects
      (rest : list SourceEventT)
      (source : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime) (h : Validator) (fired : SlotT)
      (source_prefix source_suffix :
        list (@scheduled_timer SourceTimedParams))
      (source_local source_local' :
        @CadenceLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target_local target_local' : McpLocalStateT)
      (source_outputs : list CadenceOutputT)
      (target_outputs : list (@McpOutput Validator Payload Root Sig))
      (source_sent : list (Validator * CadenceMessageT))
      (target_sent : list (Validator * McpMessageT))
      (source_commands : list (timer_command CadenceTimerT))
      (target_commands : list (timer_command (@McpTimer Validator)))
      (source_packets : list (@timed_packet SourceTimedParams))
      (source_next' : nat) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventTimer SourceTimedParams
            h (CTimerOpenSlot fired) source_outputs
            source_packets source_commands;
      |} in
    node_is_honest h = true ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    cadence_timer_queue_projects (watched_slot:=watched_slot)
      (source_prefix ++ source_suffix) (tn_timers target) ->
    tn_time source < event_time ->
    In h (tn_started source) ->
    tn_state source h =
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData source_local) ->
    tn_state target h =
      (@McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         ReplayState target_local) ->
    @tag_packets_from SourceTimedParams
      event_time (tn_next_id source) h source_sent =
      (source_packets, source_next') ->
    @input_handlers TargetTimedParams
      h (MInputOpenSlot watched_slot) (tn_state target h) =
      (target_outputs,
       @McpHonestState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         ReplayState target_local',
       target_sent) ->
    @input_timer_commands TargetTimedParams
      h (MInputOpenSlot watched_slot) (tn_state target h) =
      target_commands ->
    project_cadence_sent watched_slot source_sent =
      mcp_sent_for_slot watched_slot target_sent ->
    project_cadence_timer_commands watched_slot source_commands =
      List.filter
        (fun command =>
           match command with
           | ScheduleTimerAt _ payload =>
               mcp_timer_for_slot watched_slot payload
           end)
        target_commands ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target_local' ->
    (forall pv,
      In (MOutputFinalized pv) target_outputs ->
      In (COutputChorus (MOutputFinalized pv)) source_outputs) ->
    (forall opened,
      In (MOutputOpened opened) target_outputs ->
      opened = watched_slot /\
      In (COutputChorus (MOutputOpened watched_slot)) source_outputs) ->
    (forall s mb,
      In (MOutputMvbaPropose s mb) target_outputs ->
      In (COutputChorus (MOutputMvbaPropose s mb)) source_outputs) ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest
        (source
           &: _tn_time .= event_time
           &: _tn_state .=
                (@update_node_state SourceTimedParams
                   (tn_state source) h
                   (@CadenceHonestNodeState
                      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                      CadenceByzantineData source_local'))
           &: _tn_packets .= (source_packets ++ tn_packets source)
           &: _tn_timers .=
                (@apply_timer_commands SourceTimedParams
                   h source_commands (source_prefix ++ source_suffix))
           &: _tn_next_id .= source_next')
        target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hhonest Hprojects Hrest_timers Htime Hstarted
      Hsource_state Htarget_state Hsource_tag
      Htarget_handler Htarget_commands
      Hsent_projection Hcommands_projection Hlocal_projection
      Houtputs_projection Hopened_outputs_projection
      Hmvba_outputs_projection.
    destruct
      (@tag_packets_from TargetTimedParams
         event_time (tn_next_id target) h target_sent)
      as [target_packets target_next'] eqn:Htarget_tag.
    pose proof
      (cadence_tag_packets_from_projects
         event_time (tn_next_id source) (tn_next_id target)
         h source_sent target_sent Hsent_projection) as Htag_projection.
    rewrite Hsource_tag, Htarget_tag in Htag_projection.
    cbn in Htag_projection.
    exists
      (target
         &: _tn_time .= event_time
         &: _tn_state .=
              (@update_node_state TargetTimedParams
                 (tn_state target) h
                 (@McpHonestState
                    Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                    ReplayState target_local'))
         &: _tn_packets .= (target_packets ++ tn_packets target)
         &: _tn_timers .=
              (@apply_timer_commands TargetTimedParams
                 h target_commands (tn_timers target))
         &: _tn_next_id .= target_next').
    exists
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventInput TargetTimedParams
            h (MInputOpenSlot watched_slot) target_outputs
            target_packets target_commands;
      |}.
    split.
    {
      eapply TimedStepInputTimers.
      {
        exact
          (eq_ind
             (tn_time source) (fun t => t < event_time) Htime
             (tn_time target) (cadence_projected_time Hprojects)).
      }
      {
        exact
          (eq_ind
             (tn_started source) (fun started => In h started) Hstarted
             (tn_started target) (cadence_projected_started Hprojects)).
      }
      { exact Htarget_handler. }
      { exact Htarget_commands. }
      { exact Htarget_tag. }
    }
    split.
    {
      eapply
        (@cadence_network_projects_after_handler
           {|
             te_time := event_time;
             te_kind :=
               @TimedEventTimer SourceTimedParams
                 h (CTimerOpenSlot fired) source_outputs
                 source_packets source_commands;
           |}
           rest h source
           (source
              &: _tn_time .= event_time
              &: _tn_state .=
                   (@update_node_state SourceTimedParams
                      (tn_state source) h
                      (@CadenceHonestNodeState
                         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                         CadenceByzantineData source_local'))
              &: _tn_packets .= (source_packets ++ tn_packets source)
              &: _tn_timers .=
                   (@apply_timer_commands SourceTimedParams
                      h source_commands (source_prefix ++ source_suffix))
              &: _tn_next_id .= source_next')
           target
           (target
              &: _tn_time .= event_time
              &: _tn_state .=
                   (@update_node_state TargetTimedParams
                      (tn_state target) h
                      (@McpHonestState
                         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                         ReplayState target_local'))
              &: _tn_packets .= (target_packets ++ tn_packets target)
              &: _tn_timers .=
                   (@apply_timer_commands TargetTimedParams
                      h target_commands (tn_timers target))
              &: _tn_next_id .= target_next')
           (@CadenceHonestNodeState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              CadenceByzantineData source_local')
           (@McpHonestState
              Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
              ReplayState target_local')).
      { reflexivity. }
      { exact Hprojects. }
      {
        eapply CadenceHonestNodeStateProjects.
        { exact Hhonest. }
        { exact Hlocal_projection. }
      }
      {
        repeat rewrite tn_time_set_tn_next_id.
        repeat rewrite tn_time_set_tn_timers.
        repeat rewrite tn_time_set_tn_packets.
        repeat rewrite tn_time_set_tn_state.
        repeat rewrite tn_time_set_tn_time.
        reflexivity.
      }
      {
        repeat rewrite tn_started_set_tn_next_id.
        repeat rewrite tn_started_set_tn_timers.
        repeat rewrite tn_started_set_tn_packets.
        repeat rewrite tn_started_set_tn_state.
        repeat rewrite tn_started_set_tn_time.
        exact (cadence_projected_started Hprojects).
      }
      {
        repeat rewrite tn_state_set_tn_next_id.
        repeat rewrite tn_state_set_tn_timers.
        repeat rewrite tn_state_set_tn_packets.
        repeat rewrite tn_state_set_tn_state.
        reflexivity.
      }
      {
        repeat rewrite tn_state_set_tn_next_id.
        repeat rewrite tn_state_set_tn_timers.
        repeat rewrite tn_state_set_tn_packets.
        repeat rewrite tn_state_set_tn_state.
        reflexivity.
      }
      {
        repeat rewrite tn_packets_set_tn_next_id.
        repeat rewrite tn_packets_set_tn_timers.
        repeat rewrite tn_packets_set_tn_packets.
        eapply cadence_packet_queue_projects_app.
        { exact Htag_projection. }
        { exact (cadence_projected_packets Hprojects). }
      }
      {
        repeat rewrite tn_timers_set_tn_next_id.
        repeat rewrite tn_timers_set_tn_timers.
        change
          (cadence_timer_queue_projects
             (watched_slot:=watched_slot)
             (@apply_timer_commands SourceTimedParams
                h source_commands (source_prefix ++ source_suffix))
             (@apply_timer_commands TargetTimedParams
                h target_commands (tn_timers target))).
        eapply cadence_apply_timer_commands_projects.
        { exact Hcommands_projection. }
        { exact Hrest_timers. }
      }
    }
    split.
    {
      intros v pv Houtput.
      change
        (h = v /\
         In (MOutputFinalized pv) target_outputs) in Houtput.
      destruct Houtput as [Hv Houtput].
      subst v.
      split; [reflexivity |].
      exact (Houtputs_projection pv Houtput).
    }
    split.
    {
      intros v opened _Hhonest Houtput.
      change
        (h = v /\
         In (MOutputOpened opened) target_outputs) in Houtput.
      destruct Houtput as [Hv Houtput].
      subst v.
      destruct (Hopened_outputs_projection opened Houtput)
        as [Hopened Hsource_output].
      subst opened.
      split.
      {
        reflexivity.
      }
      {
        split.
        {
          reflexivity.
        }
        {
          exact Hsource_output.
        }
      }
    }
    split.
    {
      intros v deadline target_tm _Hhonest Hwatched Htarget_schedule.
      unfold event_schedules_timer in Htarget_schedule |- *.
      destruct Htarget_schedule
        as [commands [Htarget_event Htarget_command]].
      cbn [event_timer_commands] in Htarget_event.
      destruct Htarget_event as [Hv Hcommands].
      subst v commands.
      exists source_commands.
      split.
      {
        cbn [event_timer_commands].
        split; reflexivity.
      }
      {
        eapply project_cadence_timer_commands_in_source.
        {
          exact Hwatched.
        }
        {
          rewrite Hcommands_projection.
          apply List.filter_In.
          split.
          {
            exact Htarget_command.
          }
          {
            exact Hwatched.
          }
        }
      }
    }
    split.
    {
      intros v s mb _Hhonest Houtput.
      change
        (h = v /\ In (MOutputMvbaPropose s mb) target_outputs)
        in Houtput.
      destruct Houtput as [Hv Houtput].
      subst v.
      split.
      {
        reflexivity.
      }
      {
        exact (Hmvba_outputs_projection s mb Houtput).
      }
    }
    {
      intros v mb cert _Hhonest.
      split; intros Hinput.
      {
        destruct Hinput as [now Hinput].
        cbn [event_input] in Hinput.
        contradiction.
      }
      {
        cbn [event_input] in Hinput.
        destruct Hinput as [_ Hinput].
        discriminate Hinput.
      }
    }
  Qed.

  Lemma cadence_open_scheduled_prefix_before_watched_stutters
      (me : Validator) (prefix_limit watched_slot_no : nat)
      (scheduled_slots : list nat)
      (source target source' : McpLocalStateT)
      (source_outputs : list (@McpOutput Validator Payload Root Sig))
      (source_sent : list (Validator * McpMessageT))
      (source_commands : list (timer_command (@McpTimer Validator))) :
    watched_slot = acs_slot_at conductor_config watched_slot_no ->
    slot_number watched_slot = watched_slot_no ->
    (forall scheduled_slot_no,
      In scheduled_slot_no scheduled_slots ->
      slot_number (acs_slot_at conductor_config scheduled_slot_no) =
      scheduled_slot_no) ->
    prefix_limit < watched_slot_no ->
    cadence_honest_chorus_state_projects watched_slot source target ->
    run_open_scheduled_prefix
      me prefix_limit scheduled_slots source =
      (source_outputs, source', source_sent, source_commands) ->
    mcp_sent_for_slot watched_slot source_sent = [] /\
    List.filter
      (fun command =>
         match command with
         | ScheduleTimerAt _ tm => mcp_timer_for_slot watched_slot tm
         end)
      source_commands = [] /\
    cadence_honest_chorus_state_projects watched_slot source' target.
  Proof.
    intros Hwatched Hwatched_number Hnumbers Hbefore.
    revert source source_outputs source' source_sent source_commands.
    induction scheduled_slots as [|slot_no rest IH];
      intros source source_outputs source' source_sent source_commands
        Hprojects Hprefix.
    {
      inversion Hprefix; subst; clear Hprefix.
      split; [reflexivity |].
      split; [reflexivity |].
      exact Hprojects.
    }
    {
      cbn [run_open_scheduled_prefix cadence_open_scheduled_prefix] in Hprefix.
      destruct (bool_decide (slot_no <= prefix_limit)) eqn:Hwithin.
      {
        apply bool_decide_eq_true_1 in Hwithin.
        fold
          (run_open_chorus_slot me
             (acs_slot_at conductor_config slot_no) source)
          in Hprefix.
        destruct
          (run_open_chorus_slot me
             (acs_slot_at conductor_config slot_no) source)
          as [[[head_outputs head_state] head_sent] head_commands]
          eqn:Hhead.
        fold
          (run_open_scheduled_prefix
             me prefix_limit rest head_state)
          in Hprefix.
        destruct
          (run_open_scheduled_prefix
             me prefix_limit rest head_state)
          as [[[tail_outputs tail_state] tail_sent] tail_commands]
          eqn:Htail.
        inversion Hprefix;
          subst source_outputs source' source_sent source_commands;
          clear Hprefix.
        assert
          (Hlower :
            slot_number (acs_slot_at conductor_config slot_no) <
            slot_number watched_slot).
        {
          rewrite Hwatched_number.
          rewrite Hnumbers by (left; reflexivity).
          lia.
        }
        destruct
          (cadence_open_chorus_slot_lower_stutters
             me (acs_slot_at conductor_config slot_no)
             Hlower Hprojects Hhead)
          as [Hhead_sent [Hhead_commands Hhead_projects]].
        destruct
          (IH
             (fun scheduled_slot_no Hin =>
                Hnumbers scheduled_slot_no (or_intror Hin))
             head_state tail_outputs tail_state tail_sent tail_commands
             Hhead_projects Htail)
          as [Htail_sent [Htail_commands Htail_projects]].
        split.
        {
          rewrite mcp_sent_for_slot_app, Hhead_sent, Htail_sent.
          reflexivity.
        }
        split.
        {
          rewrite List.filter_app, Hhead_commands, Htail_commands.
          reflexivity.
        }
        {
          exact Htail_projects.
        }
      }
      {
        fold
          (run_open_scheduled_prefix
             me prefix_limit rest source)
          in Hprefix.
        destruct
          (run_open_scheduled_prefix
             me prefix_limit rest source)
          as [[[tail_outputs tail_state] tail_sent] tail_commands]
          eqn:Htail.
        cbn [coalesce_prefix_open_outputs] in Hprefix.
        inversion Hprefix;
          subst source_outputs source' source_sent source_commands;
          clear Hprefix.
        eapply IH.
        {
          intros scheduled_slot_no Hin.
          apply Hnumbers.
          right.
          exact Hin.
        }
        {
          exact Hprojects.
        }
        {
          exact Htail.
        }
      }
    }
  Qed.

  Lemma cadence_honest_open_timer_before_full_stutters
      (now : LocalTime) (me : Validator) (fired : SlotT)
      (watched_slot_no : nat)
      (source_local source_local' : @CadenceLocalState
        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert)
      (target : McpLocalStateT)
      source_outputs source_sent source_commands :
    watched_slot = acs_slot_at conductor_config watched_slot_no ->
    slot_number watched_slot = watched_slot_no ->
    (forall scheduled_slot_no,
      In scheduled_slot_no
        (acs_scheduled_slots (cls_conductor source_local)) ->
      slot_number (acs_slot_at conductor_config scheduled_slot_no) =
      scheduled_slot_no) ->
    slot_number fired < watched_slot_no ->
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local) target ->
    @cadence_honest_timer_handler
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert _ _ _
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me (CTimerOpenSlot fired) source_local =
      (source_outputs, source_local', source_sent, source_commands) ->
    project_cadence_sent watched_slot source_sent = [] /\
    project_cadence_timer_commands watched_slot source_commands = [] /\
    cadence_honest_chorus_state_projects
      watched_slot (cls_chorus source_local') target.
  Proof.
    intros Hwatched Hwatched_number Hnumbers Hbefore Hprojects Hsource.
    cbn [cadence_honest_timer_handler] in Hsource.
    fold
      (run_open_scheduled_prefix
         me (slot_number fired)
         (acs_scheduled_slots (cls_conductor source_local))
         (cls_chorus source_local))
      in Hsource.
    destruct
      (run_open_scheduled_prefix
         me (slot_number fired)
         (acs_scheduled_slots (cls_conductor source_local))
         (cls_chorus source_local))
      as [[[mcp_outputs chorus'] mcp_sent] mcp_commands] eqn:Hopen.
    destruct
      (cadence_finish_chorus_step
         (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
         validators conductor_config acs_decision_delay
         me now mcp_outputs chorus'
         (cls_conductor source_local) (cls_acs source_local))
      as [[[finished_outputs finished_state] routed_sent] routed_commands]
      eqn:Hfinish.
    inversion Hsource;
      subst source_outputs source_local' source_sent source_commands;
      clear Hsource.
    destruct
      (cadence_open_scheduled_prefix_before_watched_stutters
         me (acs_scheduled_slots (cls_conductor source_local))
         (prefix_limit:=slot_number fired)
         (watched_slot_no:=watched_slot_no)
         Hwatched Hwatched_number Hnumbers Hbefore Hprojects Hopen)
      as [Hmcp_sent [Hmcp_commands Hstate]].
    destruct (cadence_finish_chorus_step_projects Hfinish)
      as [Hchorus [Hrouted_sent [Hrouted_commands _]]].
    split.
    {
      rewrite project_cadence_sent_app, project_wrap_mcp_sent.
      rewrite Hrouted_sent, app_nil_r, Hmcp_sent.
      reflexivity.
    }
    split.
    {
      rewrite project_cadence_timer_commands_app.
      rewrite project_wrap_mcp_timer_commands.
      rewrite Hrouted_commands, app_nil_r, Hmcp_commands.
      reflexivity.
    }
    {
      rewrite Hchorus.
      exact Hstate.
    }
  Qed.

  Lemma cadence_open_scheduled_timer_unprojectable
      (scheduled : @scheduled_timer SourceTimedParams)
      (s : SlotT) :
    st_timer scheduled = CTimerOpenSlot s ->
    forall target_timer : @scheduled_timer TargetTimedParams,
      ~ cadence_timer_projects scheduled target_timer.
  Proof.
    intros Htimer target_timer Hprojects.
    unfold cadence_timer_projects in Hprojects.
    destruct Hprojects as [_ [_ [tm [Hsource _]]]].
    pose proof (eq_trans (eq_sym Htimer) Hsource) as Hdifferent.
    discriminate Hdifferent.
  Qed.

  Lemma cadence_honest_open_timer_step_projects
      (rest : list SourceEventT)
      (source source_after : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime) (h : Validator) (fired : SlotT)
      (source_outputs : list CadenceOutputT)
      (source_packets : list (@timed_packet SourceTimedParams))
      (source_commands : list (timer_command CadenceTimerT))
      (watched_slot_no : nat) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventTimer SourceTimedParams
            h (CTimerOpenSlot fired) source_outputs
            source_packets source_commands;
      |} in
    watched_slot = acs_slot_at conductor_config watched_slot_no ->
    slot_number watched_slot = watched_slot_no ->
    node_is_honest h = true ->
    (forall source_local,
      tn_state source h =
        (@CadenceHonestNodeState
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           CadenceByzantineData source_local) ->
      (forall scheduled_slot_no,
        In scheduled_slot_no
          (acs_scheduled_slots (cls_conductor source_local)) ->
        slot_number (acs_slot_at conductor_config scheduled_slot_no) =
        scheduled_slot_no) /\
      (slot_number fired < watched_slot_no \/
       (watched_slot_no <= slot_number fired /\
        scheduled_prefix_reaches_slot watched_slot_no
          (acs_scheduled_slots (cls_conductor source_local))))) ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    @timed_step SourceTimedParams source source_after source_event ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest source_after target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hwatched Hwatched_number Hhonest Hschedule Hprojects Hstep.
    destruct
      (cadence_source_timer_step_inv Hstep)
      as [source_prefix [source_suffix [scheduled [source_state'
        [source_sent [source_next'
          [Htime [Hsource_queue [Howner [Htimer [Hstarted
            [Hdeadline [Hsource_handler
              [Hsource_tag Hsource_after]]]]]]]]]]]]]].
    subst source_after.
    pose proof (cadence_projected_states Hprojects h) as Hnode.
    inversion Hnode; subst; try congruence.
    replace (tn_state source (st_owner scheduled)) with
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData source0)
      in Hsource_handler by exact H.
    change
      (cadence_timer_handler
         validators network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
         valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input try_fallback_metablock
         conductor_config acs_decision_delay cadence_byzantine_timer_handler
         (local_clock (st_owner scheduled) event_time)
         (st_owner scheduled) (CTimerOpenSlot fired)
         (@CadenceHonestNodeState
            Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
            CadenceByzantineData source0) =
       (source_outputs, source_state', source_sent, source_commands))
      in Hsource_handler.
    destruct
      (@cadence_honest_timer_handler
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _
         validators network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
         valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input try_fallback_metablock
         conductor_config acs_decision_delay
         (local_clock (st_owner scheduled) event_time)
         (st_owner scheduled) (CTimerOpenSlot fired) source0)
      as [[[full_outputs full_state] full_sent] full_commands]
      eqn:Hfull.
    cbn [cadence_timer_handler] in Hsource_handler.
    rewrite Hfull in Hsource_handler.
    inversion Hsource_handler;
      subst source_outputs source_state' source_sent source_commands;
      clear Hsource_handler.
    assert
      (Hsource_queue_projects :
        cadence_timer_queue_projects (watched_slot:=watched_slot)
          (source_prefix ++ scheduled :: source_suffix)
          (tn_timers target)).
    {
      rewrite <- Hsource_queue.
      exact (cadence_projected_timers Hprojects).
    }
    assert
      (Hrest_timers :
        cadence_timer_queue_projects (watched_slot:=watched_slot)
          (source_prefix ++ source_suffix) (tn_timers target)).
    {
      eapply cadence_timer_queue_projects_remove_unprojectable.
      {
        exact Hsource_queue_projects.
      }
      {
        eapply cadence_open_scheduled_timer_unprojectable.
        exact Htimer.
      }
    }
    destruct (Hschedule source0 (eq_sym H))
      as [Hnumbers Hready].
    destruct Hready as [Hbefore | [Hwithin Hreaches]].
    {
      assert
        (Hstutters :
          project_cadence_sent watched_slot full_sent = [] /\
          project_cadence_timer_commands watched_slot full_commands = [] /\
          cadence_honest_chorus_state_projects
            watched_slot (cls_chorus full_state) target0).
      {
        eapply cadence_honest_open_timer_before_full_stutters.
        { exact Hwatched. }
        { reflexivity. }
        { exact Hnumbers. }
        { exact Hbefore. }
        { exact H2. }
        { exact Hfull. }
      }
      destruct Hstutters
        as [Hsent_projection
          [Hcommands_projection Hlocal_projection]].
      eapply cadence_honest_timer_stutter_step_projects.
      { exact Hhonest. }
      { exact Hprojects. }
      { exact Hrest_timers. }
      { exact Htime. }
      { symmetry. exact H. }
      { symmetry. exact H0. }
      { exact Hsource_tag. }
      { exact Hsent_projection. }
      { exact Hcommands_projection. }
      { exact Hlocal_projection. }
    }
    {
      destruct
        (slot_opened watched_slot (cls_chorus source0) ||
         slot_resolved watched_slot (cls_chorus source0))
        eqn:Hinactive.
      {
        assert
          (Hstutters :
            project_cadence_sent watched_slot full_sent = [] /\
            project_cadence_timer_commands watched_slot full_commands = [] /\
            cadence_honest_chorus_state_projects
              watched_slot (cls_chorus full_state) target0).
        {
          eapply cadence_honest_open_timer_inactive_full_stutters.
          { exact Hwatched. }
          { reflexivity. }
          { exact Hnumbers. }
          { exact Hinactive. }
          { exact H2. }
          { exact Hfull. }
        }
        destruct Hstutters
          as [Hsent_projection
            [Hcommands_projection Hlocal_projection]].
        eapply cadence_honest_timer_stutter_step_projects.
        { exact Hhonest. }
        { exact Hprojects. }
        { exact Hrest_timers. }
        { exact Htime. }
        { symmetry. exact H. }
        { symmetry. exact H0. }
        { exact Hsource_tag. }
        { exact Hsent_projection. }
        { exact Hcommands_projection. }
        { exact Hlocal_projection. }
      }
      {
        destruct
          (run_honest_input
             (st_owner scheduled) (MInputOpenSlot watched_slot) target0)
          as [[target_outputs target_local'] target_sent]
          eqn:Htarget.
        assert
          (Hopen_projects :
            project_cadence_sent watched_slot full_sent =
              mcp_sent_for_slot watched_slot target_sent /\
            project_cadence_timer_commands watched_slot full_commands =
              run_honest_input_timer_commands
                (st_owner scheduled) (MInputOpenSlot watched_slot) target0 /\
            cadence_honest_chorus_state_projects
              watched_slot (cls_chorus full_state) target_local' /\
            (forall pv,
              In (MOutputFinalized pv) target_outputs ->
              In (COutputChorus (MOutputFinalized pv)) full_outputs) /\
            (forall opened,
              In (MOutputOpened opened) target_outputs ->
              opened = watched_slot /\
              In (COutputChorus (MOutputOpened watched_slot)) full_outputs) /\
            (forall s mb,
              In (MOutputMvbaPropose s mb) target_outputs ->
              In (COutputChorus (MOutputMvbaPropose s mb)) full_outputs)).
        {
          eapply cadence_honest_open_timer_full_projects.
          { exact Hwatched. }
          { exact Hnumbers. }
          { exact Hreaches. }
          { exact Hwithin. }
          { exact H2. }
          { exact Hfull. }
          { exact Htarget. }
        }
        destruct Hopen_projects
          as [Hsent_projection
            [Hcommands_projection
              [Hlocal_projection
                [Houtputs_projection
                  [Hopened_outputs_projection Hmvba_outputs_projection]]]]].
        eapply cadence_honest_open_timer_matched_step_projects.
        { exact Hhonest. }
        { exact Hprojects. }
        { exact Hrest_timers. }
        { exact Htime. }
        { exact Hstarted. }
        { symmetry. exact H. }
        { symmetry. exact H0. }
        { exact Hsource_tag. }
        {
          replace (tn_state target (st_owner scheduled)) with
            (@McpHonestState
               Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
               ReplayState target0) by exact H0.
          lazymatch goal with
          | |- _ = ?rhs =>
              change
                (@mcp_input_handler
                   Validator Payload Root Chunk MerkleProof Share Sig
                   FastCommitCert MvbaCert ReplayState _ _ _
                   validators decrypt_share recover_proposals fast_certificate_shares
                   sign_fallback_entry sign_commit_entries
                   valid_commit_vote valid_fast_commit_certificate
                   valid_mvba_input valid_mvba_certificate
                   (@cadence_replay_byzantine_input_handler
                      Validator Payload Root Chunk MerkleProof Share Sig
                      FastCommitCert MvbaCert)
                   (st_owner scheduled) (MInputOpenSlot watched_slot)
                   (@McpHonestState
                      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                      ReplayState target0) = rhs)
          end.
          cbn [mcp_input_handler].
          fold
            (run_honest_input
               (st_owner scheduled) (MInputOpenSlot watched_slot) target0).
          rewrite Htarget.
          reflexivity.
        }
        {
          replace (tn_state target (st_owner scheduled)) with
            (@McpHonestState
               Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
               ReplayState target0) by exact H0.
          lazymatch goal with
          | |- _ = ?rhs =>
              change
                (@mcp_input_timer_commands
                   Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                   MvbaCert ReplayState _
                   network_delta phase_gap clock_epsilon
                   (st_owner scheduled) (MInputOpenSlot watched_slot)
                   (@McpHonestState
                      Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                      ReplayState target0) = rhs)
          end.
          reflexivity.
        }
        { exact Hsent_projection. }
        {
          cbn [mcp_input_timer_commands].
          fold
            (run_honest_input_timer_commands
               (st_owner scheduled) (MInputOpenSlot watched_slot) target0).
          rewrite projection_filter_watched_open_input_timer_commands.
          exact Hcommands_projection.
        }
        { exact Hlocal_projection. }
        { exact Houtputs_projection. }
        { exact Hopened_outputs_projection. }
        { exact Hmvba_outputs_projection. }
      }
    }
  Qed.

  Lemma cadence_unwatched_chorus_scheduled_timer_unprojectable
      (scheduled : @scheduled_timer SourceTimedParams)
      (tm : @McpTimer Validator) :
    st_timer scheduled = CTimerChorus tm ->
    mcp_timer_for_slot watched_slot tm = false ->
    forall target_timer : @scheduled_timer TargetTimedParams,
      ~ cadence_timer_projects scheduled target_timer.
  Proof.
    intros Htimer Hother target_timer Hprojects.
    unfold cadence_timer_projects in Hprojects.
    destruct Hprojects as
      [_ [_ [projected [Hsource [_ Hprojected_watched]]]]].
    pose proof (eq_trans (eq_sym Htimer) Hsource) as Hsame_timer.
    inversion Hsame_timer; subst projected.
    rewrite Hother in Hprojected_watched.
    discriminate.
  Qed.

  Lemma cadence_honest_chorus_timer_step_projects
      (rest : list SourceEventT)
      (source source_after : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime) (h : Validator)
      (tm : @McpTimer Validator)
      (source_outputs : list CadenceOutputT)
      (source_packets : list (@timed_packet SourceTimedParams))
      (source_commands : list (timer_command CadenceTimerT)) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventTimer SourceTimedParams
            h (CTimerChorus tm) source_outputs
            source_packets source_commands;
      |} in
    node_is_honest h = true ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    @timed_step SourceTimedParams source source_after source_event ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest source_after target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_timer_projects source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hhonest Hprojects Hstep.
    destruct
      (cadence_source_timer_step_inv Hstep)
      as [source_prefix [source_suffix [scheduled [source_state'
        [source_sent [source_next'
          [Htime [Hsource_queue [Howner [Htimer [Hstarted
            [Hdeadline [Hsource_handler
              [Hsource_tag Hsource_after]]]]]]]]]]]]]].
    subst source_after.
    pose proof (cadence_projected_states Hprojects h) as Hnode.
    assert
      (Hhonest_states :
        exists source_local target_local,
          tn_state source (st_owner scheduled) =
            (@CadenceHonestNodeState
               Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
               CadenceByzantineData source_local) /\
          tn_state target (st_owner scheduled) =
            (@McpHonestState
               Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
               ReplayState target_local) /\
          cadence_honest_chorus_state_projects
            watched_slot (cls_chorus source_local) target_local).
    {
      inversion Hnode; subst; try congruence.
      exists source0, target0.
      split.
      { symmetry. exact H. }
      split.
      { symmetry. exact H0. }
      { exact H2. }
    }
    destruct Hhonest_states
      as [source_local [target_local
        [Hsource_state [Htarget_state Hlocal_projects]]]].
    subst h.
    replace (tn_state source (st_owner scheduled)) with
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData source_local)
      in Hsource_handler by (symmetry; exact Hsource_state).
    change
      (cadence_timer_handler
         validators network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
         valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input try_fallback_metablock
         conductor_config acs_decision_delay cadence_byzantine_timer_handler
         (local_clock (st_owner scheduled) event_time)
         (st_owner scheduled) (CTimerChorus tm)
         (@CadenceHonestNodeState
            Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
            CadenceByzantineData source_local) =
       (source_outputs, source_state', source_sent, source_commands))
      in Hsource_handler.
    destruct
      (@cadence_honest_timer_handler
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _
         validators network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
         valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input try_fallback_metablock
         conductor_config acs_decision_delay
         (local_clock (st_owner scheduled) event_time)
         (st_owner scheduled) (CTimerChorus tm) source_local)
      as [[[full_outputs full_state] full_sent] full_commands]
      eqn:Hfull.
    cbn [cadence_timer_handler] in Hsource_handler.
    rewrite Hfull in Hsource_handler.
    inversion Hsource_handler;
      subst source_outputs source_state' source_sent source_commands;
      clear Hsource_handler.
    assert
      (Hsource_queue_projects :
        cadence_timer_queue_projects (watched_slot:=watched_slot)
          (source_prefix ++ scheduled :: source_suffix)
          (tn_timers target)).
    {
      rewrite <- Hsource_queue.
      exact (cadence_projected_timers Hprojects).
    }
    destruct (mcp_timer_for_slot watched_slot tm) eqn:Hwatched.
    {
      destruct
        (cadence_timer_queue_projects_extract_watched_timer
           source_prefix source_suffix scheduled
           (target_queue:=tn_timers target) (tm:=tm)
           Hsource_queue_projects Htimer Hwatched Hhonest)
        as [target_prefix [target_scheduled [target_suffix
          [Htarget_queue [Htimer_projects Hrest_timers]]]]].
      destruct
        (run_honest_timer
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) tm target_local)
        as [[[target_outputs target_local'] target_sent] target_commands]
        eqn:Htarget.
      destruct
        (cadence_honest_chorus_timer_watched_full_projects
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) tm source_local
           Hwatched Hlocal_projects Hfull Htarget)
        as [Hsent_projection [Hcommands_projection
          [Hlocal_projection
            [Houtputs_projection Hmvba_outputs_projection]]]].
      eapply cadence_honest_chorus_timer_matched_step_projects.
      { exact Hhonest. }
      { exact Hprojects. }
      { exact Htimer_projects. }
      { exact Hrest_timers. }
      { exact Htime. }
      { exact Hsource_queue. }
      { exact Htarget_queue. }
      { reflexivity. }
      { exact Htimer. }
      { exact Hstarted. }
      { exact Hdeadline. }
      { exact Hsource_state. }
      { exact Htarget_state. }
      { exact Hsource_tag. }
      {
        replace (tn_state target (st_owner scheduled)) with
          (@McpHonestState
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
             ReplayState target_local)
          by (symmetry; exact Htarget_state).
        lazymatch goal with
        | |- _ = ?rhs =>
            change
              (@mcp_timer_handler
                 Validator Payload Root Chunk MerkleProof Share Sig
                 FastCommitCert MvbaCert ReplayState _
                 validators network_delta phase_gap
                 proposal_root proposal_chunk proposal_merkle_proof
                 fallback_reencoded_chunk fallback_reencoded_merkle_proof
                 decrypt_share fallback_decoded_root
                 sign_proposal_root sign_entry sign_fallback_entry
                 sign_fallback_slot
                 valid_fast_metablock valid_mvba_input
                  try_fallback_metablock
                 (@cadence_replay_byzantine_timer_handler
                    Validator Payload Root Chunk MerkleProof Share Sig
                    FastCommitCert MvbaCert)
                 (local_clock (st_owner scheduled) event_time)
                 (st_owner scheduled) tm
                 (@McpHonestState
                    Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                    ReplayState target_local) = rhs)
        end.
        cbn [mcp_timer_handler].
        fold
          (run_honest_timer
             (local_clock (st_owner scheduled) event_time)
             (st_owner scheduled) tm target_local).
        rewrite Htarget.
        reflexivity.
      }
      { exact Hsent_projection. }
      { exact Hcommands_projection. }
      { exact Hlocal_projection. }
      { exact Houtputs_projection. }
      { exact Hmvba_outputs_projection. }
    }
    {
      assert
        (Hrest_timers :
          cadence_timer_queue_projects (watched_slot:=watched_slot)
            (source_prefix ++ source_suffix) (tn_timers target)).
      {
        eapply cadence_timer_queue_projects_remove_unprojectable.
        { exact Hsource_queue_projects. }
        {
          eapply cadence_unwatched_chorus_scheduled_timer_unprojectable.
          { exact Htimer. }
          { exact Hwatched. }
        }
      }
      destruct
        (cadence_honest_chorus_timer_other_full_stutters
           (local_clock (st_owner scheduled) event_time)
           (st_owner scheduled) tm source_local
           Hwatched Hlocal_projects Hfull)
        as [Hsent_projection
          [Hcommands_projection Hlocal_projection]].
      destruct
        (cadence_honest_timer_stutter_step_projects
           (rest:=rest) (source:=source) (target:=target)
           (event_time:=event_time) (h:=st_owner scheduled)
           (source_timer:=CTimerChorus tm)
           source_prefix source_suffix
           (source_local:=source_local) full_state
           (target_local:=target_local)
           (source_outputs:=full_outputs) full_sent
           (source_commands:=full_commands)
           (source_packets:=source_packets) (source_next':=source_next')
           Hhonest Hprojects Hrest_timers Htime Hsource_state Htarget_state
           Hsource_tag Hsent_projection Hcommands_projection Hlocal_projection)
        as (target_after & target_event
          & Htarget_step & Htarget_projects
          & Hfinalizations & Hopenings & Hschedules
          & Hmvba_proposals & Hmvba_inputs).
      exists target_after, target_event.
      split.
      {
        exact Htarget_step.
      }
      split.
      {
        exact Htarget_projects.
      }
      split.
      {
        exact Hfinalizations.
      }
      split.
      {
        exact Hopenings.
      }
      split.
      {
        intros v target_tm Hhonest' Hwatched' Hsource_timer.
        cbn [event_timer] in Hsource_timer.
        destruct Hsource_timer as [_ Hsame].
        inversion Hsame; subst target_tm.
        rewrite Hwatched in Hwatched'.
        discriminate.
      }
      split.
      {
        exact Hschedules.
      }
      split.
      {
        exact Hmvba_proposals.
      }
      {
        exact Hmvba_inputs.
      }
    }
  Qed.

  Lemma cadence_acs_scheduled_timer_unprojectable
      (scheduled : @scheduled_timer SourceTimedParams) (window : nat) :
    st_timer scheduled = CTimerAcsDecide window ->
    forall target_timer : @scheduled_timer TargetTimedParams,
      ~ cadence_timer_projects scheduled target_timer.
  Proof.
    intros Htimer target_timer Hprojects.
    unfold cadence_timer_projects in Hprojects.
    destruct Hprojects as [_ [_ [tm [Hsource _]]]].
    pose proof (eq_trans (eq_sym Htimer) Hsource) as Hdifferent.
    discriminate Hdifferent.
  Qed.

  Lemma cadence_honest_acs_timer_step_projects
      (rest : list SourceEventT)
      (source source_after : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime) (h : Validator) (window : nat)
      (source_outputs : list CadenceOutputT)
      (source_packets : list (@timed_packet SourceTimedParams))
      (source_commands : list (timer_command CadenceTimerT)) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventTimer SourceTimedParams
            h (CTimerAcsDecide window) source_outputs
            source_packets source_commands;
      |} in
    node_is_honest h = true ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    @timed_step SourceTimedParams source source_after source_event ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest source_after target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hhonest Hprojects Hstep.
    destruct
      (cadence_source_timer_step_inv Hstep)
      as [source_prefix [source_suffix [scheduled [source_state'
        [source_sent [source_next'
          [Htime [Hsource_queue [Howner [Htimer [Hstarted
            [Hdeadline [Hsource_handler
              [Hsource_tag Hsource_after]]]]]]]]]]]]]].
    subst source_after.
    pose proof (cadence_projected_states Hprojects h) as Hnode.
    assert
      (Hhonest_states :
        exists source_local target_local,
          tn_state source (st_owner scheduled) =
            (@CadenceHonestNodeState
               Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
               CadenceByzantineData source_local) /\
          tn_state target (st_owner scheduled) =
            (@McpHonestState
               Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
               ReplayState target_local) /\
          cadence_honest_chorus_state_projects
            watched_slot (cls_chorus source_local) target_local).
    {
      inversion Hnode; subst; try congruence.
      exists source0, target0.
      split.
      { symmetry. exact H. }
      split.
      { symmetry. exact H0. }
      { exact H2. }
    }
    destruct Hhonest_states
      as [source_local [target_local
        [Hsource_state [Htarget_state Hlocal_projects]]]].
    subst h.
    replace (tn_state source (st_owner scheduled)) with
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData source_local)
      in Hsource_handler by (symmetry; exact Hsource_state).
    change
      (cadence_timer_handler
         validators network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
         valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input try_fallback_metablock
         conductor_config acs_decision_delay cadence_byzantine_timer_handler
         (local_clock (st_owner scheduled) event_time)
         (st_owner scheduled) (CTimerAcsDecide window)
         (@CadenceHonestNodeState
            Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
            CadenceByzantineData source_local) =
       (source_outputs, source_state', source_sent, source_commands))
      in Hsource_handler.
    destruct
      (@cadence_honest_timer_handler
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _ _ _
         validators network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
         valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input try_fallback_metablock
         conductor_config acs_decision_delay
         (local_clock (st_owner scheduled) event_time)
         (st_owner scheduled) (CTimerAcsDecide window) source_local)
      as [[[full_outputs full_state] full_sent] full_commands]
      eqn:Hfull.
    cbn [cadence_timer_handler] in Hsource_handler.
    rewrite Hfull in Hsource_handler.
    inversion Hsource_handler;
      subst source_outputs source_state' source_sent source_commands;
      clear Hsource_handler.
    assert
      (Hsource_queue_projects :
        cadence_timer_queue_projects (watched_slot:=watched_slot)
          (source_prefix ++ scheduled :: source_suffix)
          (tn_timers target)).
    {
      rewrite <- Hsource_queue.
      exact (cadence_projected_timers Hprojects).
    }
    assert
      (Hrest_timers :
        cadence_timer_queue_projects (watched_slot:=watched_slot)
          (source_prefix ++ source_suffix) (tn_timers target)).
    {
      eapply cadence_timer_queue_projects_remove_unprojectable.
      { exact Hsource_queue_projects. }
      {
        eapply cadence_acs_scheduled_timer_unprojectable.
        exact Htimer.
      }
    }
    destruct
      (cadence_honest_acs_timer_full_stutters
         (local_clock (st_owner scheduled) event_time)
         (st_owner scheduled) window source_local
         Hlocal_projects Hfull)
      as [Hsent_projection
        [Hcommands_projection Hlocal_projection]].
    eapply cadence_honest_timer_stutter_step_projects.
    { exact Hhonest. }
    { exact Hprojects. }
    { exact Hrest_timers. }
    { exact Htime. }
    { exact Hsource_state. }
    { exact Htarget_state. }
    { exact Hsource_tag. }
    { exact Hsent_projection. }
    { exact Hcommands_projection. }
    { exact Hlocal_projection. }
  Qed.

  Lemma cadence_exact_opened_same_watched_slot
      (final_source : @timed_network SourceTimedParams)
      (v : Validator) (s : SlotT) (watched_slot_no : nat) :
    @initialized_timed_execution
      SourceTimedParams source_trace final_source ->
    CadenceConductorSafetyEnvironment source_trace ->
    watched_slot = acs_slot_at conductor_config watched_slot_no ->
    slot_number watched_slot = watched_slot_no ->
    node_is_honest v = true ->
    (exists ev,
      In ev source_trace /\
      @event_outputs SourceTimedParams
        v (COutputChorus (MOutputOpened s)) ev) ->
    slot_number s = slot_number watched_slot ->
    s = watched_slot.
  Proof.
    intros Hexec Henv Hwatched Hwatched_number
      Hhonest [ev_open [Hin_open Hopened_output]] Hsame_number.
    assert
      (Hopened_by_time :
        mcp_cadence_trace_observations.cadence_slot_opened_by_time
          source_trace (te_time ev_open) v s).
    {
      exists ev_open.
      repeat split.
      {
        exact Hin_open.
      }
      {
        reflexivity.
      }
      {
        exact Hopened_output.
      }
    }
    pose proof
      (cadence_public_opened_observation_in_schedule
         (tr:=source_trace) (net:=final_source)
         (v:=v) (t:=te_time ev_open) (opened:=s)
         Hexec Henv Hhonest Hopened_by_time) as Hopened_schedule.
    unfold slot_in_schedule in Hopened_schedule.
    destruct Hopened_schedule as [_ Hopened_canonical].
    rewrite <- Hopened_canonical.
    rewrite Hsame_number, Hwatched_number.
    symmetry.
    exact Hwatched.
  Qed.

  Lemma cadence_byzantine_deliver_matched_step_projects
      (rest : list SourceEventT)
      (source : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime)
      (source_packet : @timed_packet SourceTimedParams)
      (target_packet : @timed_packet TargetTimedParams)
      (source_prefix source_suffix :
        list (@timed_packet SourceTimedParams))
      (target_prefix target_suffix :
        list (@timed_packet TargetTimedParams))
      (source_local source_local' : CadenceByzantineData)
      (source_outputs : list CadenceOutputT)
      (source_sent : list (Validator * CadenceMessageT))
      (source_packets : list (@timed_packet SourceTimedParams))
      (source_next' : nat) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind :=
          TimedEventDeliver source_packet source_outputs source_packets;
      |} in
    node_is_honest (tp_dst source_packet) = false ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    cadence_packet_projects
      (watched_slot:=watched_slot) source_packet target_packet ->
    cadence_packet_queue_projects (watched_slot:=watched_slot)
      (source_prefix ++ source_suffix) (target_prefix ++ target_suffix) ->
    tn_time source < event_time ->
    tn_packets source = source_prefix ++ source_packet :: source_suffix ->
    tn_packets target = target_prefix ++ target_packet :: target_suffix ->
    In (tp_dst source_packet) (tn_started source) ->
    tn_state source (tp_dst source_packet) =
      CadenceByzantineNodeState source_local ->
    @net_handlers SourceTimedParams
      ((@local_time SourceTimedParams) (tp_dst source_packet) event_time)
      (tp_dst source_packet) (tp_src source_packet) (tp_body source_packet)
      (tn_state source (tp_dst source_packet)) =
      (source_outputs, CadenceByzantineNodeState source_local', source_sent) ->
    @tag_packets_from SourceTimedParams
      event_time (tn_next_id source) (tp_dst source_packet) source_sent =
      (source_packets, source_next') ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest
        (source
           &: _tn_time .= event_time
           &: _tn_state .=
                (@update_node_state SourceTimedParams
                   (tn_state source) (tp_dst source_packet)
                   (CadenceByzantineNodeState source_local'))
           &: _tn_packets .=
                (source_packets ++ source_prefix ++ source_suffix)
           &: _tn_timers .= (tn_timers source)
           &: _tn_next_id .= source_next')
        target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hbyzantine Hprojects Hpacket Hrest_packets Htime
      Hsource_queue Htarget_queue Hstarted Hsource_state
      Hsource_handler Hsource_tag.
    destruct source_packet as
      [source_id source_sender source_src source_dst
       source_body source_sent_at].
    destruct target_packet as
      [target_id target_sender target_src target_dst
       target_body target_sent_at].
    cbn in *.
    destruct Hpacket as
      [Hsender [Hsrc [Hdst [Hsent_at [Hbody Hwatched]]]]].
    cbn in Hsender, Hsrc, Hdst, Hsent_at, Hbody, Hwatched.
    subst target_sender target_src target_dst target_sent_at.
    set
      (source_packet :=
         @mkTimedPacket SourceTimedParams
           source_id source_sender source_src source_dst
           source_body source_sent_at) in *.
    set
      (target_packet :=
         @mkTimedPacket TargetTimedParams
           target_id source_sender source_src source_dst
           target_body source_sent_at) in *.
    pose proof
      (cadence_projected_states Hprojects source_dst) as Hnode.
    assert
      (Htarget_state :
        tn_state target source_dst =
        McpByzantineState
          (cadence_byzantine_replay_actions
             watched_slot source_dst
             ({|
                te_time := event_time;
                te_kind :=
                  TimedEventDeliver
                    source_packet source_outputs source_packets;
              |} :: rest))).
    {
      inversion Hnode; subst.
      {
        congruence.
      }
      {
        symmetry.
        exact H0.
      }
    }
    set
      (target_sent :=
         project_cadence_packets watched_slot source_packets).
    set
      (target_commands :=
         @net_timer_commands TargetTimedParams
           ((@local_time TargetTimedParams) source_dst event_time)
           source_dst source_src target_body
           (tn_state target source_dst)).
    destruct
      (@tag_packets_from TargetTimedParams
         event_time (tn_next_id target) source_dst target_sent)
      as [target_packets target_next'] eqn:Htarget_tag.
    assert
      (Htag_projection :
        cadence_packet_queue_projects (watched_slot:=watched_slot)
          source_packets target_packets).
    {
      eapply cadence_replay_tag_packets_projects.
      {
        exact Hsource_tag.
      }
      {
        exact Htarget_tag.
      }
    }
    assert
      (Htarget_handler :
        @net_handlers TargetTimedParams
          ((@local_time TargetTimedParams) source_dst event_time)
          source_dst source_src target_body
          (tn_state target source_dst) =
        ([],
         McpByzantineState
           (cadence_byzantine_replay_actions watched_slot source_dst rest),
         target_sent)).
    {
      assert
        (Hactions :
          cadence_byzantine_replay_actions
            watched_slot source_dst
            ({|
               te_time := event_time;
               te_kind :=
                 TimedEventDeliver
                   source_packet source_outputs source_packets;
             |} :: rest) =
          cadence_event_replay_action
            watched_slot
            {|
              te_time := event_time;
              te_kind :=
                TimedEventDeliver
                  source_packet source_outputs source_packets;
            |} ::
          cadence_byzantine_replay_actions watched_slot source_dst rest).
      {
        eapply cadence_byzantine_replay_actions_cons_here.
        {
          reflexivity.
        }
        {
          exact Hbyzantine.
        }
      }
      rewrite Hactions in Htarget_state.
      rewrite Htarget_state.
      cbn [net_handlers timed_protocol_params
        TargetTimedParams CadenceProjectedMcpTimedParams
        McpTimedParams McpTimedProtocolParams mcp_net_handler
        cadence_replay_byzantine_net_handler
        cadence_replay_byzantine_step].
      unfold target_sent, cadence_event_replay_action.
      reflexivity.
    }
    exists
      (target
         &: _tn_time .= event_time
         &: _tn_state .=
              (@update_node_state TargetTimedParams
                 (tn_state target) source_dst
                 (McpByzantineState
                    (cadence_byzantine_replay_actions
                       watched_slot source_dst rest)))
         &: _tn_packets .=
              (target_packets ++ target_prefix ++ target_suffix)
         &: _tn_timers .=
              (@apply_timer_commands TargetTimedParams
                 source_dst target_commands (tn_timers target))
         &: _tn_next_id .= target_next').
    exists
      {|
        te_time := event_time;
        te_kind :=
          match target_commands with
          | [] =>
              @TimedEventDeliver TargetTimedParams
                target_packet [] target_packets
          | _ :: _ =>
              @TimedEventDeliverTimers TargetTimedParams
                target_packet [] target_packets target_commands
          end;
      |}.
    split.
    {
      unfold target_commands.
      refine
        (@TimedStepDeliver TargetTimedParams target event_time
           target_prefix target_suffix target_packet []
           (McpByzantineState
              (cadence_byzantine_replay_actions
                 watched_slot source_dst rest))
           target_sent target_packets target_next' _ _ _ _ _).
      {
        exact
          (eq_ind
             (tn_time source) (fun t => t < event_time) Htime
             (tn_time target) (cadence_projected_time Hprojects)).
      }
      {
        exact Htarget_queue.
      }
      {
        exact
          (eq_ind
             (tn_started source) (fun started => In source_dst started)
             Hstarted
             (tn_started target) (cadence_projected_started Hprojects)).
      }
      {
        exact Htarget_handler.
      }
      {
        exact Htarget_tag.
      }
    }
    split.
    {
      eapply
        (@cadence_network_projects_after_handler
           {|
             te_time := event_time;
             te_kind :=
               TimedEventDeliver
                 source_packet source_outputs source_packets;
           |}
           rest source_dst source
           (source
              &: _tn_time .= event_time
              &: _tn_state .=
                   (@update_node_state SourceTimedParams
                      (tn_state source) source_dst
                      (CadenceByzantineNodeState source_local'))
              &: _tn_packets .=
                   (source_packets ++ source_prefix ++ source_suffix)
              &: _tn_timers .= (tn_timers source)
              &: _tn_next_id .= source_next')
           target
           (target
              &: _tn_time .= event_time
              &: _tn_state .=
                   (@update_node_state TargetTimedParams
                      (tn_state target) source_dst
                      (McpByzantineState
                         (cadence_byzantine_replay_actions
                            watched_slot source_dst rest)))
              &: _tn_packets .=
                   (target_packets ++ target_prefix ++ target_suffix)
              &: _tn_timers .=
                   (@apply_timer_commands TargetTimedParams
                      source_dst target_commands (tn_timers target))
              &: _tn_next_id .= target_next')
           (CadenceByzantineNodeState source_local')
           (McpByzantineState
              (cadence_byzantine_replay_actions
                 watched_slot source_dst rest))).
      {
        reflexivity.
      }
      {
        exact Hprojects.
      }
      {
        apply CadenceByzantineNodeStateProjects.
        exact Hbyzantine.
      }
      {
        repeat rewrite tn_time_set_tn_next_id.
        repeat rewrite tn_time_set_tn_timers.
        repeat rewrite tn_time_set_tn_packets.
        repeat rewrite tn_time_set_tn_state.
        repeat rewrite tn_time_set_tn_time.
        reflexivity.
      }
      {
        repeat rewrite tn_started_set_tn_next_id.
        repeat rewrite tn_started_set_tn_timers.
        repeat rewrite tn_started_set_tn_packets.
        repeat rewrite tn_started_set_tn_state.
        repeat rewrite tn_started_set_tn_time.
        exact (cadence_projected_started Hprojects).
      }
      {
        repeat rewrite tn_state_set_tn_next_id.
        repeat rewrite tn_state_set_tn_timers.
        repeat rewrite tn_state_set_tn_packets.
        repeat rewrite tn_state_set_tn_state.
        reflexivity.
      }
      {
        repeat rewrite tn_state_set_tn_next_id.
        repeat rewrite tn_state_set_tn_timers.
        repeat rewrite tn_state_set_tn_packets.
        repeat rewrite tn_state_set_tn_state.
        reflexivity.
      }
      {
        repeat rewrite tn_packets_set_tn_next_id.
        repeat rewrite tn_packets_set_tn_timers.
        repeat rewrite tn_packets_set_tn_packets.
        eapply cadence_packet_queue_projects_app.
        {
          exact Htag_projection.
        }
        {
          exact Hrest_packets.
        }
      }
      {
        repeat rewrite tn_timers_set_tn_next_id.
        repeat rewrite tn_timers_set_tn_timers.
        repeat rewrite tn_timers_set_tn_packets.
        repeat rewrite tn_timers_set_tn_state.
        repeat rewrite tn_timers_set_tn_time.
        change
          (cadence_timer_queue_projects
             (watched_slot:=watched_slot)
             (tn_timers source)
             (@apply_timer_commands TargetTimedParams
                source_dst target_commands (tn_timers target))).
        unfold target_commands.
        cbn.
        exact (cadence_projected_timers Hprojects).
      }
    }
    split.
    {
      intros v pv Houtput.
      unfold target_commands in Houtput.
      cbn in Houtput.
      destruct Houtput as [_ Houtput].
      contradiction.
    }
    split.
    {
      intros v opened _Hhonest Houtput.
      unfold target_commands in Houtput.
      cbn [event_outputs] in Houtput.
      destruct Houtput as [_ Houtput].
      contradiction.
    }
    split.
    {
      intros v deadline tm _Hhonest _Hwatched Hschedule.
      assert (Htarget_commands_empty : target_commands = []).
      {
        unfold target_commands.
        reflexivity.
      }
      unfold event_schedules_timer in Hschedule.
      rewrite Htarget_commands_empty in Hschedule.
      destruct Hschedule as [commands [Hcommands Hin]].
      cbn [event_timer_commands] in Hcommands.
      change False in Hcommands.
      contradiction.
    }
    split.
    {
      intros v s mb _Hhonest Houtput.
      unfold target_commands in Houtput.
      cbn [event_outputs] in Houtput.
      destruct Houtput as [_ Houtput].
      contradiction.
    }
    {
      intros v mb cert _Hhonest.
      split; intros Hinput.
      {
        destruct Hinput as [now Hinput].
        cbn [event_input] in Hinput.
        contradiction.
      }
      {
        cbn [event_input] in Hinput.
        contradiction.
      }
    }
  Qed.

  Lemma cadence_byzantine_deliver_step_projects
      (rest : list SourceEventT)
      (source source_after : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime)
      (source_packet : @timed_packet SourceTimedParams)
      (source_outputs : list CadenceOutputT)
      (source_packets : list (@timed_packet SourceTimedParams))
      (source_commands : list (timer_command CadenceTimerT)) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind :=
          match source_commands with
          | [] =>
              TimedEventDeliver
                source_packet source_outputs source_packets
          | _ :: _ =>
              TimedEventDeliverTimers
                source_packet source_outputs source_packets source_commands
          end;
      |} in
    node_is_honest (tp_dst source_packet) = false ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    @timed_step SourceTimedParams source source_after source_event ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest source_after target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hbyzantine Hprojects Hstep.
    destruct
      (cadence_source_deliver_step_inv
         source_packet source_outputs source_packets source_commands Hstep)
      as [source_prefix [source_suffix [source_state' [source_sent
        [source_next' [Htime [Hsource_queue [Hstarted
          [Hsource_handler [Hsource_commands
            [Hsource_tag Hsource_after]]]]]]]]]]].
    pose proof
      (cadence_projected_states Hprojects (tp_dst source_packet)) as Hnode.
    inversion Hnode; subst; try congruence.
    replace (tn_state source (tp_dst source_packet)) with
      (@CadenceByzantineNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData source0)
      in Hsource_handler by exact H.
    destruct
      (cadence_byzantine_net_handler
         (local_clock (tp_dst source_packet) event_time)
         (tp_dst source_packet) (tp_src source_packet)
         (tp_body source_packet) source0)
      as [[byzantine_outputs byzantine_state'] byzantine_sent]
      eqn:Hbyzantine_handler.
    cbn [net_handlers timed_protocol_params
      SourceTimedParams CadenceProjectionSourceTimedParams
      CadenceTimedParams CadenceTimedProtocolParams
      cadence_net_handler] in Hsource_handler.
    rewrite Hbyzantine_handler in Hsource_handler.
    inversion Hsource_handler;
      subst source_outputs source_state' source_sent;
      clear Hsource_handler.
    assert
      (Hsource_commands_empty :
        @net_timer_commands SourceTimedParams
          (local_clock (tp_dst source_packet) event_time)
          (tp_dst source_packet) (tp_src source_packet)
          (tp_body source_packet)
          (tn_state source (tp_dst source_packet)) = []).
    {
      replace (tn_state source (tp_dst source_packet)) with
        (@CadenceByzantineNodeState
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           CadenceByzantineData source0) by exact H.
      cbn [net_timer_commands timed_protocol_params
        SourceTimedParams CadenceProjectionSourceTimedParams
        CadenceTimedParams CadenceTimedProtocolParams
        cadence_net_timer_commands].
      reflexivity.
    }
    rewrite Hsource_commands_empty in Hprojects |- *.
    cbn in Hprojects.
    change
      (exists target_after target_event,
        @timed_step TargetTimedParams target target_after target_event /\
        cadence_network_projects (source_trace:=source_trace)
          (watched_slot:=watched_slot) rest
          (source
             &: _tn_time .= event_time
             &: _tn_state .=
                  (@update_node_state SourceTimedParams
                     (tn_state source) (tp_dst source_packet)
                     (@CadenceByzantineNodeState
                        Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                        CadenceByzantineData byzantine_state'))
             &: _tn_packets .=
                  (source_packets ++ source_prefix ++ source_suffix)
             &: _tn_timers .= (tn_timers source)
             &: _tn_next_id .= source_next')
          target_after /\
        cadence_event_finalizations_project
          {|
            te_time := event_time;
            te_kind :=
              TimedEventDeliver
                source_packet byzantine_outputs source_packets;
          |}
          target_event /\
        cadence_event_openings_project
          {|
            te_time := event_time;
            te_kind :=
              TimedEventDeliver
                source_packet byzantine_outputs source_packets;
          |}
          target_event /\
        cadence_event_chorus_schedule_projects
          {|
            te_time := event_time;
            te_kind :=
              TimedEventDeliver
                  source_packet byzantine_outputs source_packets;
          |}
          target_event /\
        cadence_event_mvba_proposals_project
          {|
            te_time := event_time;
            te_kind :=
              TimedEventDeliver
                source_packet byzantine_outputs source_packets;
          |}
          target_event /\
        cadence_event_mvba_inputs_project
          {|
            te_time := event_time;
            te_kind :=
              TimedEventDeliver
                source_packet byzantine_outputs source_packets;
          |}
          target_event).
    assert
      (Hsource_queue_projects :
        cadence_packet_queue_projects (watched_slot:=watched_slot)
          (source_prefix ++ source_packet :: source_suffix)
          (tn_packets target)).
    {
      rewrite <- Hsource_queue.
      exact (cadence_projected_packets Hprojects).
    }
    destruct
      (project_cadence_packet_body watched_slot source_packet)
      as [[target_dst target_body] |] eqn:Hprojected.
    {
      destruct
        (cadence_packet_queue_projects_extract_projected
           source_prefix source_suffix source_packet
           (target_queue:=tn_packets target)
           (dst:=target_dst) (msg:=target_body)
           Hsource_queue_projects Hprojected)
        as [target_prefix [target_packet [target_suffix
            [Htarget_queue [Hpacket_projects Hrest_packets]]]]].
      eapply
        (cadence_byzantine_deliver_matched_step_projects
           (rest:=rest) (source:=source) (target:=target)
           (event_time:=event_time)
           (source_packet:=source_packet)
           (target_packet:=target_packet)
           source_prefix source_suffix target_prefix target_suffix
           (source_local:=source0)
           (source_local':=byzantine_state')
           (source_outputs:=byzantine_outputs)
           (source_sent:=byzantine_sent)
           (source_packets:=source_packets)
           (source_next':=source_next')).
      {
        exact Hbyzantine.
      }
      {
        exact Hprojects.
      }
      {
        exact Hpacket_projects.
      }
      {
        exact Hrest_packets.
      }
      {
        exact Htime.
      }
      {
        exact Hsource_queue.
      }
      {
        exact Htarget_queue.
      }
      {
        exact Hstarted.
      }
      {
        symmetry.
        exact H.
      }
      {
        replace (tn_state source (tp_dst source_packet)) with
          (@CadenceByzantineNodeState
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
             CadenceByzantineData source0) by exact H.
        cbn [net_handlers timed_protocol_params
          SourceTimedParams CadenceProjectionSourceTimedParams
          CadenceTimedParams CadenceTimedProtocolParams
          cadence_net_handler].
        replace
          (@local_time SourceTimedParams
             (tp_dst source_packet) event_time)
          with (local_clock (tp_dst source_packet) event_time)
          by reflexivity.
        rewrite Hbyzantine_handler.
        reflexivity.
      }
      {
        exact Hsource_tag.
      }
    }
    {
      assert
        (Hrest_packets :
          cadence_packet_queue_projects (watched_slot:=watched_slot)
            (source_prefix ++ source_suffix) (tn_packets target)).
      {
        eapply cadence_packet_queue_projects_remove_unprojected.
        {
          exact Hsource_queue_projects.
        }
        {
          exact Hprojected.
        }
      }
      eapply
        (cadence_byzantine_started_step_projects
           (ev:=
              {|
                te_time := event_time;
                te_kind :=
                  TimedEventDeliver
                    source_packet byzantine_outputs source_packets;
              |})
           (rest:=rest) (source:=source) (target:=target)
           (event_time:=event_time) (h:=tp_dst source_packet)
           byzantine_state' byzantine_sent
           (source_packets:=source_packets)
           (source_base:=source_prefix ++ source_suffix)
           (source_timers:=tn_timers source)
           (source_next':=source_next')).
      {
        reflexivity.
      }
      {
        exact Hbyzantine.
      }
      {
        exact Hprojects.
      }
      {
        exact Htime.
      }
      {
        exact Hstarted.
      }
      {
        reflexivity.
      }
      {
        exact Hsource_tag.
      }
      {
        exact Hrest_packets.
      }
      {
        exact (cadence_projected_timers Hprojects).
      }
    }
  Qed.

  Lemma cadence_byzantine_input_step_projects
      (rest : list SourceEventT)
      (source source_after : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime) (h : Validator)
      (source_input : @CadenceInput Validator Payload Root Sig MvbaCert)
      (source_outputs : list CadenceOutputT)
      (source_packets : list (@timed_packet SourceTimedParams))
      (source_commands : list (timer_command CadenceTimerT)) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventInput SourceTimedParams
            h source_input source_outputs source_packets source_commands;
      |} in
    node_is_honest h = false ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    @timed_step SourceTimedParams source source_after source_event ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest source_after target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hbyzantine Hprojects Hstep.
    destruct
      (cadence_source_input_step_inv Hstep)
      as [source_state' [source_sent [source_next'
        [Htime [Hstarted [Hsource_handler
          [Hsource_commands [Hsource_tag Hsource_after]]]]]]]].
    pose proof (cadence_projected_states Hprojects h) as Hnode.
    inversion Hnode; subst; try congruence.
    replace (tn_state source h) with
      (@CadenceByzantineNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData source0)
      in Hsource_handler by exact H.
    destruct
      (cadence_byzantine_input_handler h source_input source0)
      as [[byzantine_outputs byzantine_state'] byzantine_sent]
      eqn:Hbyzantine_handler.
    cbn [input_handlers timed_protocol_params
      SourceTimedParams CadenceProjectionSourceTimedParams
      CadenceTimedParams CadenceTimedProtocolParams
      cadence_input_handler] in Hsource_handler.
    rewrite Hbyzantine_handler in Hsource_handler.
    inversion Hsource_handler;
      subst source_outputs source_state' source_sent;
      clear Hsource_handler.
    assert
      (Hsource_commands_empty :
        @input_timer_commands SourceTimedParams
          h source_input (tn_state source h) = []).
    {
      replace (tn_state source h) with
        (@CadenceByzantineNodeState
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           CadenceByzantineData source0) by exact H.
      cbn [input_timer_commands timed_protocol_params
        SourceTimedParams CadenceProjectionSourceTimedParams
        CadenceTimedParams CadenceTimedProtocolParams
        cadence_input_timer_commands].
      reflexivity.
    }
    rewrite Hsource_commands_empty in Hprojects, Hstep |- *.
    cbn [apply_timer_commands] in Hprojects, Hstep |- *.
    eapply
      (cadence_byzantine_started_step_projects
         (ev:=
            {|
              te_time := event_time;
              te_kind :=
                @TimedEventInput SourceTimedParams
                  h source_input byzantine_outputs source_packets [];
            |})
         (rest:=rest) (source:=source) (target:=target)
         (event_time:=event_time) (h:=h)
         byzantine_state' byzantine_sent
         (source_packets:=source_packets)
         (source_base:=tn_packets source)
         (source_timers:=tn_timers source)
         (source_next':=source_next')).
    {
      reflexivity.
    }
    {
      exact Hbyzantine.
    }
    {
      exact Hprojects.
    }
    {
      exact Htime.
    }
    {
      exact Hstarted.
    }
    {
      reflexivity.
    }
    {
      exact Hsource_tag.
    }
    {
      exact (cadence_projected_packets Hprojects).
    }
    {
      exact (cadence_projected_timers Hprojects).
    }
  Qed.

  Lemma cadence_byzantine_timer_step_projects
      (rest : list SourceEventT)
      (source source_after : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime) (h : Validator)
      (source_timer : CadenceTimerT)
      (source_outputs : list CadenceOutputT)
      (source_packets : list (@timed_packet SourceTimedParams))
      (source_commands : list (timer_command CadenceTimerT)) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventTimer SourceTimedParams
            h source_timer source_outputs source_packets source_commands;
      |} in
    node_is_honest h = false ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    @timed_step SourceTimedParams source source_after source_event ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest source_after target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hbyzantine Hprojects Hstep.
    destruct
      (cadence_source_timer_step_inv Hstep)
      as [source_prefix [source_suffix [scheduled [source_state'
        [source_sent [source_next'
          [Htime [Hsource_queue [Howner [Htimer [Hstarted
            [Hdeadline [Hsource_handler
              [Hsource_tag Hsource_after]]]]]]]]]]]]]].
    subst source_after h source_timer.
    pose proof
      (cadence_projected_states Hprojects (st_owner scheduled)) as Hnode.
    inversion Hnode; subst; try congruence.
    replace (tn_state source (st_owner scheduled)) with
      (@CadenceByzantineNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData source0)
      in Hsource_handler by exact H.
    destruct
      (cadence_byzantine_timer_handler
         (local_clock (st_owner scheduled) event_time)
         (st_owner scheduled) (st_timer scheduled) source0)
      as [[[byzantine_outputs byzantine_state'] byzantine_sent]
        byzantine_commands]
      eqn:Hbyzantine_handler.
    cbn [handle_timer timed_protocol_params
      SourceTimedParams CadenceProjectionSourceTimedParams
      CadenceTimedParams CadenceTimedProtocolParams
      cadence_timer_handler] in Hsource_handler.
    rewrite Hbyzantine_handler in Hsource_handler.
    inversion Hsource_handler;
      subst source_outputs source_state' source_sent source_commands;
      clear Hsource_handler.
    assert
      (Hsource_queue_projects :
        cadence_timer_queue_projects (watched_slot:=watched_slot)
          (source_prefix ++ scheduled :: source_suffix)
          (tn_timers target)).
    {
      rewrite <- Hsource_queue.
      exact (cadence_projected_timers Hprojects).
    }
    assert
      (Hrest_timers :
        cadence_timer_queue_projects (watched_slot:=watched_slot)
          (source_prefix ++ source_suffix) (tn_timers target)).
    {
      eapply cadence_timer_queue_projects_remove_byzantine.
      {
        exact Hsource_queue_projects.
      }
      {
        exact Hbyzantine.
      }
    }
    assert
      (Hcommand_timers :
        cadence_timer_queue_projects (watched_slot:=watched_slot)
          (@apply_timer_commands SourceTimedParams
             (st_owner scheduled) byzantine_commands
             (source_prefix ++ source_suffix))
          (tn_timers target)).
    {
      eapply cadence_apply_byzantine_source_timer_commands_projects.
      {
        exact Hbyzantine.
      }
      {
        exact Hrest_timers.
      }
    }
    eapply
      (cadence_byzantine_started_step_projects
         (ev:=
            {|
              te_time := event_time;
              te_kind :=
                @TimedEventTimer SourceTimedParams
                  (st_owner scheduled) (st_timer scheduled)
                  byzantine_outputs source_packets byzantine_commands;
            |})
         (rest:=rest) (source:=source) (target:=target)
         (event_time:=event_time) (h:=st_owner scheduled)
         byzantine_state' byzantine_sent
         (source_packets:=source_packets)
         (source_base:=tn_packets source)
         (source_timers:=
            @apply_timer_commands SourceTimedParams
              (st_owner scheduled) byzantine_commands
              (source_prefix ++ source_suffix))
         (source_next':=source_next')).
    {
      reflexivity.
    }
    {
      exact Hbyzantine.
    }
    {
      exact Hprojects.
    }
    {
      exact Htime.
    }
    {
      exact Hstarted.
    }
    {
      reflexivity.
    }
    {
      exact Hsource_tag.
    }
    {
      exact (cadence_projected_packets Hprojects).
    }
    {
      exact Hcommand_timers.
    }
  Qed.

  Lemma cadence_source_startup_step_inv
      (net net' : @timed_network SourceTimedParams)
      (event_time : GlobalTime) (h : Validator)
      (outputs : list CadenceOutputT)
      (packets : list (@timed_packet SourceTimedParams))
      (commands : list (timer_command CadenceTimerT)) :
    @timed_step SourceTimedParams net net'
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventStartup SourceTimedParams
            h outputs packets commands;
      |} ->
    exists d sent next_id',
      tn_time net < event_time /\
      ~ In h (tn_started net) /\
      @startup_handler SourceTimedParams h (tn_state net h) =
        (outputs, d, sent, commands) /\
      @tag_packets_from SourceTimedParams
        event_time (tn_next_id net) h sent = (packets, next_id') /\
      net' =
        (net
           &: _tn_time .= event_time
           &: _tn_state .=
                (@update_node_state SourceTimedParams (tn_state net) h d)
           &: _tn_packets .= (packets ++ tn_packets net)
           &: _tn_timers .=
                (@apply_timer_commands SourceTimedParams
                   h commands (tn_timers net))
           &: (@_tn_started SourceTimedParams) .=
                (h :: @tn_started SourceTimedParams net)
           &: _tn_next_id .= next_id').
  Proof.
    intros Hstep.
    inversion Hstep; subst; try discriminate.
    all: try (destruct timer_commands0; discriminate).
    exists d, sent, next_id'.
    repeat split; try assumption.
    all: try (destruct net; reflexivity).
    all: reflexivity.
  Qed.

  Lemma cadence_byzantine_startup_event_projects
      (rest : list SourceEventT)
      (source source_after : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (event_time : GlobalTime) (h : Validator)
      (source_outputs : list CadenceOutputT)
      (source_packets : list (@timed_packet SourceTimedParams))
      (source_commands : list (timer_command CadenceTimerT)) :
    let source_event : SourceEventT :=
      {|
        te_time := event_time;
        te_kind :=
          @TimedEventStartup SourceTimedParams
            h source_outputs source_packets source_commands;
      |} in
    node_is_honest h = false ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) (source_event :: rest) source target ->
    @timed_step SourceTimedParams source source_after source_event ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest source_after target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    cbn zeta.
    intros Hbyzantine Hprojects Hstep.
    destruct
      (cadence_source_startup_step_inv Hstep)
      as [source_state' [source_sent [source_next'
        [Htime [Hnot_started [Hsource_handler
          [Hsource_tag Hsource_after]]]]]]].
    subst source_after.
    pose proof (cadence_projected_states Hprojects h) as Hnode.
    inversion Hnode; subst; try congruence.
    replace (tn_state source h) with
      (@CadenceByzantineNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData source0)
      in Hsource_handler by exact H.
    destruct
      (cadence_byzantine_startup_handler h source0)
      as [[[byzantine_outputs byzantine_state'] byzantine_sent]
        byzantine_commands]
      eqn:Hbyzantine_handler.
    cbn [startup_handler timed_protocol_params
      SourceTimedParams CadenceProjectionSourceTimedParams
      CadenceTimedParams CadenceTimedProtocolParams
      cadence_startup_handler] in Hsource_handler.
    rewrite Hbyzantine_handler in Hsource_handler.
    inversion Hsource_handler;
      subst source_outputs source_state' source_sent source_commands;
      clear Hsource_handler.
    eapply
      (cadence_byzantine_startup_step_projects
         (ev:=
            {|
              te_time := event_time;
              te_kind :=
                @TimedEventStartup SourceTimedParams
                  h byzantine_outputs source_packets byzantine_commands;
            |})
         (rest:=rest) (source:=source) (target:=target)
         (event_time:=event_time) (h:=h)
         byzantine_state' byzantine_sent byzantine_commands
         (source_packets:=source_packets)
         (source_next':=source_next')).
    {
      reflexivity.
    }
    {
      exact Hbyzantine.
    }
    {
      exact Hprojects.
    }
    {
      exact Htime.
    }
    {
      exact Hnot_started.
    }
    {
      reflexivity.
    }
    {
      exact Hsource_tag.
    }
  Qed.

  Definition projection_exact_opened_slots_source
      (st : CadenceLocalStateT) (outputs : list CadenceOutputT)
      (st' : CadenceLocalStateT) : Prop :=
    forall s,
      In s (mls_open_slots (cls_chorus st')) ->
      In s (mls_open_slots (cls_chorus st)) \/
      In (COutputChorus (MOutputOpened s)) outputs.

  Lemma projection_mcp_exact_opened_slots_source_trans_coalesce
      (st mid st' : McpLocalStateT)
      (outputs1 outputs2 : list McpOutputT) :
    exact_opened_slots_source st outputs1 mid ->
    exact_opened_slots_source mid outputs2 st' ->
    exact_opened_slots_source
      st (coalesce_prefix_open_outputs outputs1 outputs2) st'.
  Proof.
    intros Hleft Hright s Hopened.
    destruct (Hright s Hopened) as [Hmid | Hout].
    {
      destruct (Hleft s Hmid) as [Hold | Hout].
      {
        left.
        exact Hold.
      }
      {
        right.
        unfold coalesce_prefix_open_outputs.
        destruct (mcp_outputs_have_log outputs2).
        {
          apply in_or_app.
          left.
          apply mcp_outputs_without_logs_preserves_opened.
          exact Hout.
        }
        {
          apply in_or_app.
          left.
          exact Hout.
        }
      }
    }
    {
      right.
      unfold coalesce_prefix_open_outputs.
      destruct (mcp_outputs_have_log outputs2);
        apply in_or_app;
        right;
        exact Hout.
    }
  Qed.

  Lemma projection_finalize_retained_certificate_preserves_open_slots
      (cert : @RetainedFinalizationCertificate
        Validator Root Share Sig FastCommitCert)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT)) :
    finalize_retained_certificate (MvbaCert:=MvbaCert)
      validators recover_proposals fast_certificate_shares cert chorus =
      (outputs, chorus', sent) ->
    mls_open_slots chorus' = mls_open_slots chorus.
  Proof.
    intros Hfinalize.
    expose_finalization_recovery Hfinalize ltac:(
      inversion Hfinalize; subst; reflexivity).
    unfold finalize_retained_certificate,
      emit_finalization_outputs in Hfinalize.
    inversion Hfinalize; subst; clear Hfinalize.
    reflexivity.
  Qed.

  Lemma projection_open_chorus_slot_exact_opened_slots_source
      (me : Validator) (s : SlotT) (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command (@McpTimer Validator))) :
    run_open_chorus_slot me s chorus =
      (outputs, chorus', sent, timers) ->
    exact_opened_slots_source chorus outputs chorus'.
  Proof.
    intros Hopen.
    unfold run_open_chorus_slot, cadence_open_chorus_slot in Hopen.
    destruct (slot_opened s chorus || slot_resolved s chorus) eqn:Hresolved.
    {
      inversion Hopen; subst; clear Hopen.
      intros opened Hopened.
      left.
      exact Hopened.
    }
    {
      destruct
        (honest_open_slot_handler (MvbaCert:=MvbaCert)
           validators recover_proposals fast_certificate_shares sign_fallback_entry
           sign_commit_entries valid_commit_vote
           valid_fast_commit_certificate me s chorus)
        as [[open_outputs open_state] open_sent] eqn:Hhandler.
      inversion Hopen; subst; clear Hopen.
      assert
        (Hinput_handler :
          honest_input_handler
            validators decrypt_share recover_proposals fast_certificate_shares
            sign_fallback_entry sign_commit_entries valid_commit_vote
            valid_fast_commit_certificate valid_mvba_input
            valid_mvba_certificate me (MInputOpenSlot s) chorus =
          (outputs, chorus', sent)).
      {
        cbn [honest_input_handler].
        exact Hhandler.
      }
      eapply honest_input_handler_exact_opened_slots_source.
      exact Hinput_handler.
    }
  Qed.

  Lemma projection_open_scheduled_prefix_exact_opened_slots_source
      (me : Validator) (target_slot_no : nat)
      (scheduled_slots : list nat)
      (chorus chorus' : McpLocalStateT)
      (outputs : list McpOutputT)
      (sent : list (Validator * McpMessageT))
      (timers : list (timer_command (@McpTimer Validator))) :
    run_open_scheduled_prefix
      me target_slot_no scheduled_slots chorus =
      (outputs, chorus', sent, timers) ->
    exact_opened_slots_source chorus outputs chorus'.
  Proof.
    revert chorus outputs chorus' sent timers.
    induction scheduled_slots as [|slot_no rest IH];
      intros chorus outputs chorus' sent timers Hprefix.
    {
      simpl in Hprefix.
      inversion Hprefix; subst; clear Hprefix.
      intros opened Hopened.
      left.
      exact Hopened.
    }
    {
      cbn [run_open_scheduled_prefix cadence_open_scheduled_prefix] in Hprefix.
      destruct (bool_decide (slot_no <= target_slot_no)).
      {
        fold
          (run_open_chorus_slot me
             (acs_slot_at conductor_config slot_no) chorus)
          in Hprefix.
        destruct
          (run_open_chorus_slot me
             (acs_slot_at conductor_config slot_no) chorus)
          as [[[outputs1 chorus1] sent1] timers1] eqn:Hopen.
        fold
          (run_open_scheduled_prefix
             me target_slot_no rest chorus1)
          in Hprefix.
        destruct
          (run_open_scheduled_prefix
             me target_slot_no rest chorus1)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        eapply projection_mcp_exact_opened_slots_source_trans_coalesce.
        {
          eapply projection_open_chorus_slot_exact_opened_slots_source.
          exact Hopen.
        }
        {
          eapply IH.
          exact Hrest.
        }
      }
      {
        fold
          (run_open_scheduled_prefix
             me target_slot_no rest chorus)
          in Hprefix.
        destruct
          (run_open_scheduled_prefix
             me target_slot_no rest chorus)
          as [[[outputs2 chorus2] sent2] timers2] eqn:Hrest.
        inversion Hprefix; subst; clear Hprefix.
        rewrite coalesce_prefix_open_outputs_nil_left.
        eapply IH.
        exact Hrest.
      }
    }
  Qed.

  Lemma projection_finish_chorus_step_exact_opened_slots_source
      (me : Validator) (now : LocalTime)
      (mcp_outputs : list McpOutputT)
      (chorus' : McpLocalStateT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_finish_chorus_step
      validators conductor_config acs_decision_delay me now
      mcp_outputs chorus' (cls_conductor st) (cls_acs st) =
      (outputs, st', sent, timers) ->
    exact_opened_slots_source (cls_chorus st) mcp_outputs chorus' ->
    projection_exact_opened_slots_source st outputs st'.
  Proof.
    intros Hfinish Hsource s Hopened.
    pose proof Hfinish as Hfinish_copy.
    inversion Hfinish; subst; clear Hfinish.
    simpl in Hopened.
    destruct (Hsource s Hopened) as [Hold | Hout].
    {
      left.
      exact Hold.
    }
    {
      right.
      apply in_or_app.
      left.
      apply in_map.
      exact Hout.
    }
  Qed.

  Lemma projection_honest_net_handler_exact_opened_slots_source
      (now : LocalTime) (me src : Validator)
      (msg : CadenceMessageT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler
      validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate
      valid_fallback_vote valid_mvba_input
      try_fast_metablock try_fast_commit_certificate
      try_fallback_metablock conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    projection_exact_opened_slots_source st outputs st'.
  Proof.
    intros Hhandler.
    destruct msg as [chorus_msg | acs_msg];
      unfold cadence_honest_net_handler, cadence_honest_net_handler_full
        in Hhandler.
    {
      destruct
        (honest_net_handler
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (cadence_finish_chorus_step
         (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_net_handler_exact_opened_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _ _ _ _
           validators phase_gap
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
           sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate
           valid_fallback_vote valid_mvba_input
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           now me src chorus_msg (cls_chorus st)) as Hsource.
      rewrite Hchorus in Hsource.
      simpl in Hsource.
      eapply projection_finish_chorus_step_exact_opened_slots_source;
        eauto.
    }
    {
      destruct
        (cadence_acs_handle_message validators me src acs_msg (cls_acs st))
        as [[acs_outputs acs'] acs_sent].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      intros s Hopened.
      left.
      exact Hopened.
    }
  Qed.

  Lemma projection_honest_input_handler_exact_opened_slots_source
      (me : Validator)
      (inp : @CadenceInput Validator Payload Root Sig MvbaCert)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler
      validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate
      valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st =
      (outputs, st', sent) ->
    projection_exact_opened_slots_source st outputs st'.
  Proof.
    intros Hhandler.
    destruct inp as [proposal | now s mb cert];
      cbn [cadence_honest_input_handler] in Hhandler.
    {
      destruct
        (honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_input_handler_exact_opened_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           decrypt_share recover_proposals fast_certificate_shares
           valid_fast_commit_certificate
           valid_mvba_input valid_mvba_certificate
           me (MInputProposal proposal) (cls_chorus st)
           chorus' mcp_outputs mcp_sent Hchorus) as Hsource.
      intros opened Hopened.
      simpl in Hopened.
      destruct (Hsource opened Hopened) as [Hold | Hout].
      {
        left.
        exact Hold.
      }
      {
        right.
        apply in_map.
        exact Hout.
      }
    }
    {
      destruct
        (honest_input_handler
           validators decrypt_share recover_proposals fast_certificate_shares
           sign_fallback_entry sign_commit_entries
           valid_commit_vote valid_fast_commit_certificate
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st))
        as [[mcp_outputs chorus'] mcp_sent] eqn:Hchorus.
      destruct
        (cadence_finish_chorus_step
         (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_input_handler_exact_opened_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _ _ _
           validators
           sign_fallback_entry sign_commit_entries
           valid_commit_vote
           decrypt_share recover_proposals fast_certificate_shares
           valid_fast_commit_certificate
           valid_mvba_input valid_mvba_certificate
           me (MInputMvbaDecision s mb cert) (cls_chorus st)
           chorus' mcp_outputs mcp_sent Hchorus) as Hsource.
      eapply projection_finish_chorus_step_exact_opened_slots_source;
        eauto.
    }
  Qed.

  Lemma projection_honest_startup_handler_exact_opened_slots_source
      (me : Validator) (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_startup_handler
      validators conductor_config acs_decision_delay me st =
      (outputs, st', sent, timers) ->
    projection_exact_opened_slots_source st outputs st'.
  Proof.
    intros Hhandler s Hopened.
    cbn [cadence_honest_startup_handler] in Hhandler.
    destruct (acs_conductor_startup conductor_config 0)
      as [conductor_outputs conductor'].
    destruct
      (@cadence_route_conductor_outputs
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert _
         validators conductor_config acs_decision_delay me 0
         conductor_outputs conductor' (cls_acs st))
      as [routed_outputs routed_conductor routed_acs
          routed_sent routed_timer_commands].
    inversion Hhandler; subst; clear Hhandler.
    left.
    exact Hopened.
  Qed.

  Lemma projection_honest_timer_handler_exact_opened_slots_source
      (now : LocalTime) (me : Validator) (tm : CadenceTimerT)
      (st st' : CadenceLocalStateT)
      (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT))
      (timers : list (timer_command CadenceTimerT)) :
    cadence_honest_timer_handler
      validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_fast_metablock valid_commit_vote valid_fast_commit_certificate valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, timers) ->
    projection_exact_opened_slots_source st outputs st'.
  Proof.
    intros Hhandler.
    destruct tm as [chorus_timer | s | window];
      cbn [cadence_honest_timer_handler] in Hhandler.
    {
      destruct
        (honest_timer_handler
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input try_fallback_metablock
           now me chorus_timer (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands]
        eqn:Hchorus.
      destruct
        (cadence_finish_chorus_step
         (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      pose proof
        (@honest_timer_handler_exact_opened_slots_source
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert _
           validators network_delta phase_gap
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry
           sign_fallback_slot
           valid_fast_metablock valid_mvba_input
            try_fallback_metablock
           me now chorus_timer (cls_chorus st)) as Hsource.
      rewrite Hchorus in Hsource.
      simpl in Hsource.
      eapply projection_finish_chorus_step_exact_opened_slots_source;
        eauto.
    }
    {
      fold
        (run_open_scheduled_prefix
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        in Hhandler.
      destruct
        (run_open_scheduled_prefix
           me (slot_number s) (acs_scheduled_slots (cls_conductor st))
           (cls_chorus st))
        as [[[mcp_outputs chorus'] mcp_sent] mcp_timer_commands] eqn:Hopen.
      destruct
        (cadence_finish_chorus_step
         (FastCommitCert:=FastCommitCert) (MvbaCert:=MvbaCert)
           validators conductor_config acs_decision_delay me now
           mcp_outputs chorus' (cls_conductor st) (cls_acs st))
        as [[[cadence_outputs st_final] routed_sent] routed_timers]
        eqn:Hfinish.
      inversion Hhandler; subst; clear Hhandler.
      eapply projection_finish_chorus_step_exact_opened_slots_source.
      {
        exact Hfinish.
      }
      {
        eapply projection_open_scheduled_prefix_exact_opened_slots_source.
        exact Hopen.
      }
    }
    {
      destruct
        (cadence_acs_handle_decide_timer validators window (cls_acs st))
        as [acs_outputs acs'].
      unfold cadence_finish_acs_step in Hhandler.
      destruct
        (cadence_feed_acs_decisions
           conductor_config now acs_outputs (cls_conductor st))
        as [[decision_outputs conductor'] decision_timers].
      inversion Hhandler; subst; clear Hhandler.
      intros opened Hopened.
      left.
      exact Hopened.
    }
  Qed.

  Lemma projection_in_open_slots_slot_opened
      (s : SlotT) (st : McpLocalStateT) :
    In s (mls_open_slots st) ->
    slot_opened s st = true.
  Proof.
    intros Hin.
    unfold slot_opened.
    apply List.existsb_exists.
    exists s.
    split.
    {
      exact Hin.
    }
    {
      apply bool_decide_eq_true_2.
      reflexivity.
    }
  Qed.

  Lemma projection_timed_step_exact_opened_slots_source_for_node
      (net net' : @timed_network SourceTimedParams)
      (ev : SourceEventT)
      (v : Validator) (st st' : CadenceLocalStateT) :
    @timed_step SourceTimedParams net net' ev ->
    tn_state net v =
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData st) ->
    tn_state net' v =
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData st') ->
    forall s,
      In s (mls_open_slots (cls_chorus st')) ->
      In s (mls_open_slots (cls_chorus st)) \/
      @event_outputs SourceTimedParams
        v (COutputChorus (MOutputOpened s)) ev.
  Proof.
    intros Hstep Hstate Hstate_after s Hopened.
    pose proof Hstep as Hsource.
    eapply cadence_timed_step_slot_source_for_node
      with
        (marked := fun st0 _ =>
          slot_opened s (cls_chorus st0))
        (source_output := fun _ _ out =>
          out = COutputChorus (MOutputOpened s))
        (slot_no := 0)
      in Hsource.
    {
      destruct Hsource as [Hold | [out [Hout Houtputs]]].
      {
        left.
        exact (slot_opened_true_in s (cls_chorus st) Hold).
      }
      {
        subst out.
        right.
        exact Houtputs.
      }
    }
    {
      intros now me src msg st0 st1 outputs sent Hhandler _ Hmark.
      pose proof (slot_opened_true_in s (cls_chorus st1) Hmark)
        as Hopened1.
      destruct
        (projection_honest_net_handler_exact_opened_slots_source
           (st':=st1) (outputs:=outputs) (sent:=sent)
           now me src msg st0 Hhandler s Hopened1)
        as [Hold | Hout].
      {
        left.
        exact
          (projection_in_open_slots_slot_opened
             s (cls_chorus st0) Hold).
      }
      {
        right.
        exists (COutputChorus (MOutputOpened s)).
        split.
        {
          reflexivity.
        }
        {
          exact Hout.
        }
      }
    }
    {
      intros me inp st0 st1 outputs sent Hhandler _ Hmark.
      pose proof (slot_opened_true_in s (cls_chorus st1) Hmark)
        as Hopened1.
      destruct
        (projection_honest_input_handler_exact_opened_slots_source
           (st':=st1) (outputs:=outputs) (sent:=sent)
           me inp st0 Hhandler s Hopened1)
        as [Hold | Hout].
      {
        left.
        exact
          (projection_in_open_slots_slot_opened
             s (cls_chorus st0) Hold).
      }
      {
        right.
        exists (COutputChorus (MOutputOpened s)).
        split.
        {
          reflexivity.
        }
        {
          exact Hout.
        }
      }
    }
    {
      intros me st0 st1 outputs sent timer_commands Hhandler _ Hmark.
      pose proof (slot_opened_true_in s (cls_chorus st1) Hmark)
        as Hopened1.
      destruct
        (projection_honest_startup_handler_exact_opened_slots_source
           (me:=me) (st:=st0) (st':=st1)
           (outputs:=outputs) (sent:=sent) (timers:=timer_commands)
           Hhandler s Hopened1)
        as [Hold | Hout].
      {
        left.
        exact
          (projection_in_open_slots_slot_opened
             s (cls_chorus st0) Hold).
      }
      {
        right.
        exists (COutputChorus (MOutputOpened s)).
        split.
        {
          reflexivity.
        }
        {
          exact Hout.
        }
      }
    }
    {
      intros now me tm st0 st1 outputs sent timer_commands
        Hhandler _ Hmark.
      pose proof (slot_opened_true_in s (cls_chorus st1) Hmark)
        as Hopened1.
      destruct
        (projection_honest_timer_handler_exact_opened_slots_source
           (st':=st1) (outputs:=outputs) (sent:=sent)
           (timers:=timer_commands) now me tm st0 Hhandler s Hopened1)
        as [Hold | Hout].
      {
        left.
        exact
          (projection_in_open_slots_slot_opened
             s (cls_chorus st0) Hold).
      }
      {
        right.
        exists (COutputChorus (MOutputOpened s)).
        split.
        {
          reflexivity.
        }
        {
          exact Hout.
        }
      }
    }
    {
      exact Hstate.
    }
    {
      exact Hstate_after.
    }
    {
      exact
        (projection_in_open_slots_slot_opened
           s (cls_chorus st') Hopened).
    }
  Qed.

  Lemma projection_timed_step_star_exact_opened_slots_source_for_node
      (net net' : @timed_network SourceTimedParams)
      (tr : list SourceEventT)
      (v : Validator) (st st' : CadenceLocalStateT) :
    @timed_step_star SourceTimedParams net net' tr ->
    tn_state net v =
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData st) ->
    tn_state net' v =
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData st') ->
    forall s,
      In s (mls_open_slots (cls_chorus st')) ->
      In s (mls_open_slots (cls_chorus st)) \/
      exists ev,
        In ev tr /\
        @event_outputs SourceTimedParams
          v (COutputChorus (MOutputOpened s)) ev.
  Proof.
    intros Hstar.
    revert st st'.
    induction Hstar as
      [net0
      |net1 net2 net3 ev tr' Hstep Hstar IH];
      intros st0 st3 Hstate0 Hstate3 s Hopened.
    {
      rewrite Hstate0 in Hstate3.
      inversion Hstate3; subst st3.
      left.
      exact Hopened.
    }
    {
      destruct
        (cadence_timed_step_preserves_honest_state_shape_for_node
           (net:=net1) (net':=net2) (ev:=ev) (st:=st0)
           v Hstep Hstate0)
        as [st2 Hstate2].
      destruct (IH st2 st3 Hstate2 Hstate3 s Hopened)
        as [Hopened_mid | [ev_done [Hin_done Hout_done]]].
      {
        destruct
          (projection_timed_step_exact_opened_slots_source_for_node
             (net:=net1) (net':=net2) (ev:=ev)
             (st:=st0) (st':=st2)
             v Hstep Hstate0 Hstate2 s Hopened_mid)
          as [Hopened_initial | Hout_step].
        {
          left.
          exact Hopened_initial.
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

  Lemma projection_active_participating_opened_output
      (tr : list SourceEventT)
      (net : @timed_network SourceTimedParams)
      (v : Validator) (s : SlotT) (st : CadenceLocalStateT) :
    @initialized_timed_execution SourceTimedParams tr net ->
    node_is_honest v = true ->
    tn_state net v =
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData st) ->
    active_participating s (cls_chorus st) = true ->
    exists ev,
      In ev tr /\
      @event_outputs SourceTimedParams
        v (COutputChorus (MOutputOpened s)) ev.
  Proof.
    intros Hexec Hhonest Hstate Hactive.
    assert
      (Hinit_state :
        tn_state (@timed_init_network SourceTimedParams) v =
        (@CadenceHonestNodeState
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           CadenceByzantineData cadence_initial_local_state)).
    {
      replace
        (tn_state (@timed_init_network SourceTimedParams) v)
        with
          (@cadence_initial_node_state
             Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
             CadenceByzantineData
             node_is_honest cadence_byzantine_init v)
        by reflexivity.
      unfold cadence_initial_node_state.
      rewrite Hhonest.
      reflexivity.
    }
    pose proof
      (active_participating_opened s (cls_chorus st) Hactive) as Hopened.
    destruct
      (@projection_timed_step_star_exact_opened_slots_source_for_node
         (@timed_init_network SourceTimedParams) net tr v
         cadence_initial_local_state st
         Hexec Hinit_state Hstate s Hopened)
      as [Hinitial_opened | [ev [Hin Hout]]].
    {
      simpl in Hinitial_opened.
      contradiction.
    }
    {
      exists ev.
      split.
      {
        exact Hin.
      }
      {
        exact Hout.
      }
    }
  Qed.

  Lemma projection_active_slot_is_watched
      (final_source source : @timed_network SourceTimedParams)
      (prefix suffix : list SourceEventT)
      (v : Validator) (s : SlotT) (st : CadenceLocalStateT)
      (watched_slot_no : nat) :
    @initialized_timed_execution
      SourceTimedParams source_trace final_source ->
    CadenceConductorSafetyEnvironment source_trace ->
    watched_slot = acs_slot_at conductor_config watched_slot_no ->
    slot_number watched_slot = watched_slot_no ->
    source_trace = prefix ++ suffix ->
    @initialized_timed_execution SourceTimedParams prefix source ->
    node_is_honest v = true ->
    tn_state source v =
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData st) ->
    active_participating s (cls_chorus st) = true ->
    slot_number s = slot_number watched_slot ->
    s = watched_slot.
  Proof.
    intros Hexec Henv Hwatched Hwatched_number Htrace Hprefix
      Hhonest Hstate Hactive Hnumber.
    destruct
      (projection_active_participating_opened_output
         (tr:=prefix) (net:=source) (v:=v) (st:=st)
         s Hprefix Hhonest Hstate Hactive)
      as [ev [Hin Hout]].
    eapply
      (cadence_exact_opened_same_watched_slot
         (final_source:=final_source) (v:=v)
         (watched_slot_no:=watched_slot_no) s).
    {
      exact Hexec.
    }
    {
      exact Henv.
    }
    {
      exact Hwatched.
    }
    {
      exact Hwatched_number.
    }
    {
      exact Hhonest.
    }
    {
      exists ev.
      split.
      {
        rewrite Htrace.
        apply in_or_app.
        left.
        exact Hin.
      }
      {
        exact Hout.
      }
    }
    {
      exact Hnumber.
    }
  Qed.

  Lemma projection_schedule_trace_source_slot_positive
      (tr : list SourceEventT) (v : Validator) (s : SlotT) :
    CadenceConductorSafetyEnvironment tr ->
    node_is_honest v = true ->
    cadence_schedule_trace_source tr v s ->
    0 < slot_number s.
  Proof.
    intros Henv Hhonest Hsource.
    destruct
      (cadence_conductor_safety_schedule_wf Henv)
      as [Hslot_numbers _Hschedule].
    destruct Hsource as
      [slot_no Hin_initial Hslot
      | ev window pairs slot_no Hin_decision Hdecision_output
          Hin_window Hslot].
    {
      subst s.
      assert (Hpositive : 0 < slot_no).
      {
        eapply
          (@acs_conductor_window_slots_positive
             Validator conductor_config 1 slot_no).
        {
          lia.
        }
        {
          unfold acs_conductor_initial_window_slots in Hin_initial.
          exact Hin_initial.
        }
      }
      rewrite Hslot_numbers by exact Hpositive.
      exact Hpositive.
    }
    {
      subst s.
      assert
        (Hfirst_positive :
          0 <
          acs_conductor_decision_first_slot conductor_config pairs).
      {
        eapply (cadence_conductor_safety_acs_decisions_positive Henv).
        {
          exact Hhonest.
        }
        {
          exact Hin_decision.
        }
        {
          exact Hdecision_output.
        }
      }
      assert (Hpositive : 0 < slot_no).
      {
        eapply acs_conductor_window_slots_positive.
        {
          exact Hfirst_positive.
        }
        {
          exact Hin_window.
        }
      }
      rewrite Hslot_numbers by exact Hpositive.
      exact Hpositive.
    }
  Qed.

  Lemma projection_local_schedule_facts
      (final_source source : @timed_network SourceTimedParams)
      (prefix suffix : list SourceEventT)
      (v : Validator) (st : CadenceLocalStateT) :
    @initialized_timed_execution
      SourceTimedParams source_trace final_source ->
    CadenceConductorSafetyEnvironment source_trace ->
    source_trace = prefix ++ suffix ->
    @initialized_timed_execution SourceTimedParams prefix source ->
    node_is_honest v = true ->
    In v (tn_started source) ->
    tn_state source v =
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData st) ->
    (forall scheduled_slot_no,
      In scheduled_slot_no
        (acs_scheduled_slots (cls_conductor st)) ->
      slot_number (acs_slot_at conductor_config scheduled_slot_no) =
      scheduled_slot_no) /\
    (forall scheduled_slot_no,
      In scheduled_slot_no
        (acs_scheduled_slots (cls_conductor st)) ->
      scheduled_prefix_reaches_slot
        scheduled_slot_no
        (acs_scheduled_slots (cls_conductor st))).
  Proof.
    intros Hexec Henv Htrace Hprefix Hhonest Hstarted Hstate.
    assert
      (Hnetwork_history :
        cadence_network_public_history source_trace source).
    {
      eapply cadence_timed_step_star_network_public_history.
      {
        exact Henv.
      }
      {
        intros ev Hin.
        rewrite Htrace.
        apply in_or_app.
        left.
        exact Hin.
      }
      {
        exact Hprefix.
      }
      {
        intros v0 st0 _Hhonest0 Hstarted0 _Hstate0.
        simpl in Hstarted0.
        contradiction.
      }
    }
    assert
      (Hhistory :
        CadenceConductorPublicHistory
          source_trace (cls_conductor st)).
    {
      eapply Hnetwork_history.
      {
        exact Hhonest.
      }
      {
        exact Hstarted.
      }
      {
        exact Hstate.
      }
    }
    pose proof
      (cadence_public_acs_decisions_nonoverlap_holds Hexec Henv)
      as Hnonoverlap.
    split.
    {
      intros scheduled_slot_no Hin.
      pose proof
        (cadence_acs_conductor_member_in_true
           scheduled_slot_no
           (acs_scheduled_slots (cls_conductor st)) Hin)
        as Hmember.
      destruct
        (cadence_public_history_scheduled_slot_window_source
           (tr:=source_trace) (conductor:=cls_conductor st)
           scheduled_slot_no Hhistory Hmember)
        as [window [first_slot [_Hwindow Hsource]]].
      pose proof
        (cadence_public_slot_window_source_positive Henv Hsource)
        as Hpositive.
      destruct
        (cadence_conductor_safety_schedule_wf Henv)
        as [Hslot_numbers _Hschedule].
      exact (Hslot_numbers scheduled_slot_no Hpositive).
    }
    {
      intros scheduled_slot_no Hin.
      eapply cadence_public_history_scheduled_slots_reached.
      {
        exact Hhistory.
      }
      {
        exact Hnonoverlap.
      }
      {
        apply cadence_acs_conductor_member_in_true.
        exact Hin.
      }
    }
  Qed.

  Lemma projection_open_timer_schedule_facts_from_final_member
      (final_source source source_after : @timed_network SourceTimedParams)
      (prefix suffix : list SourceEventT)
      (source_event : SourceEventT)
      (v : Validator) (source_local final_local : CadenceLocalStateT)
      (fired : SlotT) (watched_slot_no : nat) :
    @initialized_timed_execution
      SourceTimedParams source_trace final_source ->
    CadenceConductorSafetyEnvironment source_trace ->
    source_trace = prefix ++ source_event :: suffix ->
    @initialized_timed_execution SourceTimedParams prefix source ->
    @timed_step SourceTimedParams source source_after source_event ->
    @timed_step_star SourceTimedParams source_after final_source suffix ->
    node_is_honest v = true ->
    In v (tn_started source) ->
    tn_state source v =
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData source_local) ->
    tn_state final_source v =
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData final_local) ->
    acs_conductor_member
      watched_slot_no
      (acs_scheduled_slots (cls_conductor final_local)) = true ->
    @event_timer SourceTimedParams
      v (CTimerOpenSlot fired) source_event ->
    (forall scheduled_slot_no,
      In scheduled_slot_no
        (acs_scheduled_slots (cls_conductor source_local)) ->
      slot_number (acs_slot_at conductor_config scheduled_slot_no) =
      scheduled_slot_no) /\
    (slot_number fired < watched_slot_no \/
     (watched_slot_no <= slot_number fired /\
      scheduled_prefix_reaches_slot watched_slot_no
        (acs_scheduled_slots (cls_conductor source_local)))).
  Proof.
    intros Hexec Henv Htrace Hprefix Hstep Hsuffix
      Hhonest Hstarted Hstate Hfinal_state Hfinal_member Htimer.
    destruct
      (projection_local_schedule_facts
         (final_source:=final_source) (source:=source)
         (prefix:=prefix)
         (v:=v) (st:=source_local)
         (source_event :: suffix)
         Hexec Henv Htrace Hprefix
         Hhonest Hstarted Hstate)
      as [Hnumbers Hreaches].
    split.
    {
      exact Hnumbers.
    }
    assert (Hin_event : In source_event source_trace).
    {
      rewrite Htrace.
      apply in_or_app.
      right.
      left.
      reflexivity.
    }
    destruct
      (cadence_open_slot_timer_firing_has_prior_conductor_output
         (tr:=source_trace) (net:=final_source)
         source_event v fired Hexec Hhonest Hin_event Htimer)
      as [deadline [ev_sched
        [Hin_sched [_Hschedules [Hschedule_output Hsched_before]]]]].
    assert (Hin_sched_prefix : In ev_sched prefix).
    {
      eapply
        (cadence_event_strictly_before_split_in_prefix
           (tr:=source_trace) prefix (post:=suffix)
           (ev_middle:=source_event) ev_sched
           (net_before_middle:=source) (net_after_middle:=source_after)
           (net_final:=final_source)).
      {
        exact Htrace.
      }
      {
        exact Hstep.
      }
      {
        exact Hsuffix.
      }
      {
        exact Hin_sched.
      }
      {
        exact Hsched_before.
      }
    }
    assert
      (Htrace_source :
        cadence_schedule_trace_source source_trace v fired).
    {
      eapply cadence_public_schedule_output_trace_source.
      {
        exact Hexec.
      }
      {
        exact Hhonest.
      }
      {
        exact Hin_sched.
      }
      {
        exact Hschedule_output.
      }
    }
    pose proof
      (projection_schedule_trace_source_slot_positive
         (tr:=source_trace) (v:=v) (s:=fired)
         Henv Hhonest Htrace_source)
      as Hfired_positive.
    destruct
      (cadence_schedule_trace_source_slot_number_window_source
         (tr:=source_trace) (v:=v) (s:=fired)
         (slot_no:=slot_number fired)
         Henv Hhonest Htrace_source eq_refl)
      as [first_slot [_Hin_window Hfired_schedule]].
    assert
      (Hschedule_output_at :
        @event_outputs SourceTimedParams v
          (COutputConductor
             (AcsCOutputScheduleOpen
                (acs_slot_at conductor_config (slot_number fired))
                deadline))
          ev_sched).
    {
      rewrite <- Hfired_schedule.
      exact Hschedule_output.
    }
    destruct
      (cadence_public_schedule_output_member_before_event
         (tr:=source_trace) (pre_event:=prefix) (post_event:=suffix)
         (net:=final_source) (net_before_event:=source)
         (net_after_event:=source_after)
         (v:=v) (ev_event:=source_event)
         ev_sched (slot_no:=slot_number fired) deadline
         Hexec Henv Hhonest Htrace Hprefix Hstep Hsuffix
         Hin_sched_prefix Hschedule_output_at Hfired_positive)
      as [st_before [Hstate_before Hfired_member]].
    pose proof
      (eq_trans (eq_sym Hstate) Hstate_before)
      as Hlocal_state.
    inversion Hlocal_state; subst st_before.
    destruct (decide (slot_number fired < watched_slot_no))
      as [Hfired_before | Hfired_not_before].
    {
      left.
      exact Hfired_before.
    }
    right.
    split.
    {
      lia.
    }
    apply Hreaches.
    apply cadence_acs_conductor_member_true_in_early.
    destruct (decide (slot_number fired = watched_slot_no))
      as [Hsame | Hdifferent].
    {
      rewrite <- Hsame.
      exact Hfired_member.
    }
    assert (Hwatched_before : watched_slot_no < slot_number fired) by lia.
    assert
      (Hcurrent_network_history :
        cadence_network_public_history source_trace source).
    {
      eapply cadence_timed_step_star_network_public_history.
      {
        exact Henv.
      }
      {
        intros ev Hin.
        rewrite Htrace.
        apply in_or_app.
        left.
        exact Hin.
      }
      {
        exact Hprefix.
      }
      {
        intros v0 st0 _Hhonest0 Hstarted0 _Hstate0.
        simpl in Hstarted0.
        contradiction.
      }
    }
    pose proof
      (Hcurrent_network_history
         v source_local Hhonest Hstarted Hstate)
      as Hcurrent_history.
    pose proof
      (cadence_initialized_network_public_history Hexec Henv)
      as Hfinal_network_history.
    pose proof
      (cadence_timed_step_started_preserved
         (net:=source) (net':=source_after) (ev:=source_event)
         v Hstep Hstarted)
      as Hstarted_after.
    pose proof
      (cadence_timed_step_star_started_preserved
         (net:=source_after) (net':=final_source) (tr:=suffix)
         v Hsuffix Hstarted_after)
      as Hstarted_final.
    pose proof
      (Hfinal_network_history
         v final_local Hhonest Hstarted_final Hfinal_state)
      as Hfinal_history.
    pose proof
      (cadence_public_acs_decisions_nonoverlap_holds Hexec Henv)
      as Hnonoverlap.
    eapply cadence_public_histories_lower_member.
    {
      exact Henv.
    }
    {
      exact Hnonoverlap.
    }
    {
      exact Hfinal_history.
    }
    {
      exact Hcurrent_history.
    }
    {
      exact Hfinal_member.
    }
    {
      exact Hfired_member.
    }
    {
      exact Hwatched_before.
    }
  Qed.

  Lemma cadence_step_projects_add_vacuous_chorus_timer
      (source_event : SourceEventT) (rest : list SourceEventT)
      (source_after : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams) :
    (forall v tm,
      node_is_honest v = true ->
      mcp_timer_for_slot watched_slot tm = true ->
      @event_timer SourceTimedParams v (CTimerChorus tm) source_event ->
      False) ->
    (forall
      (source_packet : @timed_packet SourceTimedParams)
      (target_packet : @timed_packet TargetTimedParams),
      node_is_honest (tp_dst target_packet) = true ->
      delivered_in_event source_packet source_event ->
      cadence_packet_projects source_packet target_packet ->
      False) ->
    (exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest source_after target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event) ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest source_after target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_timer_projects source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_deliveries_project source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    intros Htimer_vacuous Hdelivery_vacuous
      (target_after & target_event & Hstep & Hprojects
       & Hfinalizations & Hopenings & Hschedules
       & Hmvba_proposals & Hmvba_inputs).
    exists target_after, target_event.
    split.
    {
      exact Hstep.
    }
    split.
    {
      exact Hprojects.
    }
    split.
    {
      exact Hfinalizations.
    }
    split.
    {
      exact Hopenings.
    }
    split.
    {
      intros v tm Hhonest Hwatched Htimer.
      exfalso.
      exact (Htimer_vacuous v tm Hhonest Hwatched Htimer).
    }
    split.
    {
      exact Hschedules.
    }
    split.
    {
      intros source_packet target_packet Hhonest Hdelivery Hprojects_packet.
      exfalso.
      exact
        (Hdelivery_vacuous
           source_packet target_packet Hhonest Hdelivery Hprojects_packet).
    }
    split.
    {
      exact Hmvba_proposals.
    }
    {
      exact Hmvba_inputs.
    }
  Qed.

  Lemma cadence_step_projects_add_vacuous_delivery
      (source_event : SourceEventT) (rest : list SourceEventT)
      (source_after : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams) :
    (forall
      (source_packet : @timed_packet SourceTimedParams)
      (target_packet : @timed_packet TargetTimedParams),
      node_is_honest (tp_dst target_packet) = true ->
      delivered_in_event source_packet source_event ->
      cadence_packet_projects source_packet target_packet ->
      False) ->
    (exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest source_after target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_timer_projects source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event) ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest source_after target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_timer_projects source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_deliveries_project source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    intros Hdelivery_vacuous
      (target_after & target_event & Hstep & Hprojects
       & Hfinalizations & Hopenings & Htimers & Hschedules
       & Hmvba_proposals & Hmvba_inputs).
    exists target_after, target_event.
    split.
    {
      exact Hstep.
    }
    split.
    {
      exact Hprojects.
    }
    split.
    {
      exact Hfinalizations.
    }
    split.
    {
      exact Hopenings.
    }
    split.
    {
      exact Htimers.
    }
    split.
    {
      exact Hschedules.
    }
    split.
    {
      intros source_packet target_packet Hhonest Hdelivery Hprojects_packet.
      exfalso.
      exact
        (Hdelivery_vacuous
           source_packet target_packet Hhonest Hdelivery Hprojects_packet).
    }
    split.
    {
      exact Hmvba_proposals.
    }
    {
      exact Hmvba_inputs.
    }
  Qed.

  Lemma cadence_timed_step_projects_from_local_facts
      (source source_after : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (source_event : SourceEventT) (rest : list SourceEventT)
      (watched_slot_no : nat) :
    watched_slot = acs_slot_at conductor_config watched_slot_no ->
    slot_number watched_slot = watched_slot_no ->
    (forall v source_local s,
      node_is_honest v = true ->
      tn_state source v =
        (@CadenceHonestNodeState
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           CadenceByzantineData source_local) ->
      active_participating s (cls_chorus source_local) = true ->
      slot_number s = slot_number watched_slot ->
      s = watched_slot) ->
    (forall (v : Validator) source_local (fired : SlotT),
      @event_timer SourceTimedParams
        v (CTimerOpenSlot fired) source_event ->
      node_is_honest v = true ->
      In v (tn_started source) ->
      tn_state source v =
        (@CadenceHonestNodeState
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           CadenceByzantineData source_local) ->
      (forall scheduled_slot_no,
        In scheduled_slot_no
          (acs_scheduled_slots (cls_conductor source_local)) ->
        slot_number (acs_slot_at conductor_config scheduled_slot_no) =
        scheduled_slot_no) /\
      (slot_number fired < watched_slot_no \/
       (watched_slot_no <= slot_number fired /\
        scheduled_prefix_reaches_slot watched_slot_no
          (acs_scheduled_slots (cls_conductor source_local))))) ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot)
      (source_event :: rest) source target ->
    @timed_step SourceTimedParams source source_after source_event ->
    exists target_after target_event,
      @timed_step TargetTimedParams target target_after target_event /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) rest source_after target_after /\
      cadence_event_finalizations_project source_event target_event /\
      cadence_event_openings_project source_event target_event /\
      cadence_event_chorus_timer_projects source_event target_event /\
      cadence_event_chorus_schedule_projects source_event target_event /\
      cadence_event_deliveries_project source_event target_event /\
      cadence_event_mvba_proposals_project source_event target_event /\
      cadence_event_mvba_inputs_project source_event target_event.
  Proof.
    intros Hwatched Hwatched_number Hactive_unique Hopen_ready
      Hprojects Hstep.
    pose proof Hstep as Hsource_step.
    destruct Hstep as
      [ net event_time pre post p outputs d sent new_packets next_id'
        Htime Hpackets Hstarted Hhandler Htag
      | net event_time h inp outputs d sent new_packets next_id'
        Htime Hstarted Hhandler Hcommands Htag
      | net event_time h inp outputs d sent timer_commands
        new_packets next_id' Htime Hstarted Hhandler Hcommands Htag
      | net event_time h outputs d sent timer_commands
        new_packets next_id' Htime Hnot_started Hhandler Htag
      | net event_time pre post scheduled outputs d sent timer_commands
        new_packets next_id' Htime Htimers Hstarted Hdeadline Hhandler Htag
      | net event_time pre post p Htime Hpackets
      | net event_time Htime ].
    {
      destruct (node_is_honest (tp_dst p)) eqn:Hhonest.
      {
        eapply cadence_honest_deliver_step_projects.
        {
          exact Hhonest.
        }
        {
          intros source_local s Hstate Hactive Hnumber.
          eapply Hactive_unique; eassumption.
        }
        {
          exact Hprojects.
        }
        {
          exact Hsource_step.
        }
      }
      {
        eapply cadence_step_projects_add_vacuous_chorus_timer.
        {
          intros v tm _Hhonest _Hwatched Htimer.
          inversion Hsource_step; subst;
            cbn [event_timer] in Htimer;
            try contradiction;
            try (destruct timer_commands; contradiction).
        }
        {
          intros source_packet target_packet Htarget_honest
            Hdelivery Hpacket_projects.
          assert (Hsource_same : p = source_packet).
          {
            destruct timer_commands;
              exact Hdelivery.
          }
          destruct Hpacket_projects as
            [_Hsender [_Hsrc [Hdst _Hrest]]].
          rewrite <- Hsource_same in Hdst.
          pose proof (f_equal node_is_honest Hdst) as Hdst_honesty.
          discriminate
            (eq_trans
               (eq_sym Htarget_honest)
               (eq_trans Hdst_honesty Hhonest)).
        }
        {
          eapply cadence_byzantine_deliver_step_projects.
          {
            exact Hhonest.
          }
          {
            exact Hprojects.
          }
          {
            exact Hsource_step.
          }
        }
      }
    }
    {
      destruct (node_is_honest h) eqn:Hhonest.
      {
        eapply cadence_step_projects_add_vacuous_chorus_timer.
        {
          intros v tm _Hhonest _Hwatched Htimer.
          cbn [event_timer] in Htimer.
          contradiction.
        }
        {
          intros source_packet target_packet _Hhonest
            Hdelivery _Hpacket_projects.
          cbn [delivered_in_event] in Hdelivery.
          contradiction.
        }
        {
          eapply cadence_honest_input_step_projects; eassumption.
        }
      }
      {
        eapply cadence_step_projects_add_vacuous_chorus_timer.
        {
          intros v tm _Hhonest _Hwatched Htimer.
          cbn [event_timer] in Htimer.
          contradiction.
        }
        {
          intros source_packet target_packet _Hhonest
            Hdelivery _Hpacket_projects.
          cbn [delivered_in_event] in Hdelivery.
          contradiction.
        }
        {
          eapply cadence_byzantine_input_step_projects; eassumption.
        }
      }
    }
    {
      destruct (node_is_honest h) eqn:Hhonest.
      {
        eapply cadence_step_projects_add_vacuous_chorus_timer.
        {
          intros v tm _Hhonest _Hwatched Htimer.
          cbn [event_timer] in Htimer.
          contradiction.
        }
        {
          intros source_packet target_packet _Hhonest
            Hdelivery _Hpacket_projects.
          cbn [delivered_in_event] in Hdelivery.
          contradiction.
        }
        {
          eapply cadence_honest_input_step_projects; eassumption.
        }
      }
      {
        eapply cadence_step_projects_add_vacuous_chorus_timer.
        {
          intros v tm _Hhonest _Hwatched Htimer.
          cbn [event_timer] in Htimer.
          contradiction.
        }
        {
          intros source_packet target_packet _Hhonest
            Hdelivery _Hpacket_projects.
          cbn [delivered_in_event] in Hdelivery.
          contradiction.
        }
        {
          eapply cadence_byzantine_input_step_projects; eassumption.
        }
      }
    }
    {
      destruct (node_is_honest h) eqn:Hhonest.
      {
        eapply cadence_step_projects_add_vacuous_chorus_timer.
        {
          intros v tm _Hhonest _Hwatched Htimer.
          cbn [event_timer] in Htimer.
          contradiction.
        }
        {
          intros source_packet target_packet _Hhonest
            Hdelivery _Hpacket_projects.
          cbn [delivered_in_event] in Hdelivery.
          contradiction.
        }
        {
          eapply cadence_honest_startup_step_projects; eassumption.
        }
      }
      {
        eapply cadence_step_projects_add_vacuous_chorus_timer.
        {
          intros v tm _Hhonest _Hwatched Htimer.
          cbn [event_timer] in Htimer.
          contradiction.
        }
        {
          intros source_packet target_packet _Hhonest
            Hdelivery _Hpacket_projects.
          cbn [delivered_in_event] in Hdelivery.
          contradiction.
        }
        {
          eapply cadence_byzantine_startup_event_projects; eassumption.
        }
      }
    }
    {
      destruct (node_is_honest (st_owner scheduled)) eqn:Hhonest.
      {
        destruct (st_timer scheduled) as [tm | fired | window].
        {
          eapply cadence_step_projects_add_vacuous_delivery.
          {
            intros source_packet target_packet _Hhonest
              Hdelivery _Hpacket_projects.
            cbn [delivered_in_event] in Hdelivery.
            contradiction.
          }
          {
            eapply cadence_honest_chorus_timer_step_projects; eassumption.
          }
        }
        {
          eapply cadence_step_projects_add_vacuous_chorus_timer.
          {
            intros v tm _Hhonest _Hwatched Htimer.
            cbn [event_timer] in Htimer.
            destruct Htimer as [_ Hsame].
            discriminate Hsame.
          }
          {
            intros source_packet target_packet _Hhonest
              Hdelivery _Hpacket_projects.
            cbn [delivered_in_event] in Hdelivery.
            contradiction.
          }
          {
            eapply
              (cadence_honest_open_timer_step_projects
                 (watched_slot_no:=watched_slot_no)).
            {
              exact Hwatched.
            }
            {
              exact Hwatched_number.
            }
            {
              exact Hhonest.
            }
            {
              intros source_local Hstate.
              eapply Hopen_ready.
              {
                cbn [event_timer].
                split; reflexivity.
              }
              {
                exact Hhonest.
              }
              {
                exact Hstarted.
              }
              exact Hstate.
            }
            {
              exact Hprojects.
            }
            {
              exact Hsource_step.
            }
          }
        }
        {
          eapply cadence_step_projects_add_vacuous_chorus_timer.
          {
            intros v tm _Hhonest _Hwatched Htimer.
            cbn [event_timer] in Htimer.
            destruct Htimer as [_ Hsame].
            discriminate Hsame.
          }
          {
            intros source_packet target_packet _Hhonest
              Hdelivery _Hpacket_projects.
            cbn [delivered_in_event] in Hdelivery.
            contradiction.
          }
          {
            eapply cadence_honest_acs_timer_step_projects; eassumption.
          }
        }
      }
      {
        eapply cadence_step_projects_add_vacuous_chorus_timer.
        {
          intros v tm Hhonest' _Hwatched Htimer.
          cbn [event_timer] in Htimer.
          destruct Htimer as [Hv _Hsame].
          subst v.
          congruence.
        }
        {
          intros source_packet target_packet _Hhonest
            Hdelivery _Hpacket_projects.
          cbn [delivered_in_event] in Hdelivery.
          contradiction.
        }
        {
          eapply cadence_byzantine_timer_step_projects; eassumption.
        }
      }
    }
    {
      eapply cadence_step_projects_add_vacuous_chorus_timer.
      {
        intros v tm _Hhonest _Hwatched Htimer.
        cbn [event_timer] in Htimer.
        contradiction.
      }
      {
        intros source_packet target_packet _Hhonest
          Hdelivery _Hpacket_projects.
        cbn [delivered_in_event] in Hdelivery.
        contradiction.
      }
      {
        eapply cadence_drop_step_projects.
        {
          exact Hprojects.
        }
        {
          exact Htime.
        }
        {
          exact Hpackets.
        }
      }
    }
    {
      eapply cadence_step_projects_add_vacuous_chorus_timer.
      {
        intros v tm _Hhonest _Hwatched Htimer.
        cbn [event_timer] in Htimer.
        contradiction.
      }
      {
        intros source_packet target_packet _Hhonest
          Hdelivery _Hpacket_projects.
        cbn [delivered_in_event] in Hdelivery.
        contradiction.
      }
      {
        eapply cadence_time_advance_step_projects.
        {
          exact Hprojects.
        }
        {
          exact Htime.
        }
      }
    }
  Qed.

  Lemma cadence_timed_step_star_projects_from_step
      (source source_after : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (tr : list SourceEventT) :
    (forall source0 source1 target0 ev rest,
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) (ev :: rest) source0 target0 ->
      @timed_step SourceTimedParams source0 source1 ev ->
      exists target1 target_ev,
        @timed_step TargetTimedParams target0 target1 target_ev /\
        cadence_network_projects (source_trace:=source_trace)
          (watched_slot:=watched_slot) rest source1 target1 /\
        cadence_event_finalizations_project ev target_ev) ->
    cadence_network_projects (source_trace:=source_trace)
      (watched_slot:=watched_slot) tr source target ->
    @timed_step_star SourceTimedParams source source_after tr ->
    exists target_after target_trace,
      @timed_step_star TargetTimedParams target target_after target_trace /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) [] source_after target_after /\
      List.Forall2 cadence_event_finalizations_project tr target_trace.
  Proof.
    intros Hstep_projects Hprojects Hsteps.
    revert target Hprojects.
    induction Hsteps as
      [source0
      | source0 source1 source2 ev rest Hstep Hrest IH ];
      intros target0 Hprojects.
    {
      exists target0, [].
      split.
      {
        apply TimedStepStarRefl.
      }
      split.
      {
        exact Hprojects.
      }
      {
        constructor.
      }
    }
    {
      destruct
        (Hstep_projects
           source0 source1 target0 ev rest Hprojects Hstep)
        as [target1 [target_ev
          [Htarget_step [Htarget_projects Hevent_projects]]]].
      destruct (IH target1 Htarget_projects)
        as [target2 [target_trace
          [Htarget_steps [Hfinal_projects Htrace_projects]]]].
      exists target2, (target_ev :: target_trace).
      split.
      {
        eapply TimedStepStarStep.
        {
          exact Htarget_step.
        }
        {
          exact Htarget_steps.
        }
      }
      split.
      {
        exact Hfinal_projects.
      }
      {
        constructor.
        {
          exact Hevent_projects.
        }
        {
          exact Htrace_projects.
        }
      }
    }
  Qed.

  Lemma cadence_initialized_final_state_initial_slot_scheduled
      (final_source : @timed_network SourceTimedParams)
      (watched_slot_no : nat)
      (v : Validator) (final_local : CadenceLocalStateT) :
    @initialized_timed_execution
      SourceTimedParams source_trace final_source ->
    CadenceConductorSafetyEnvironment source_trace ->
    In watched_slot_no
      (acs_conductor_initial_window_slots conductor_config) ->
    node_is_honest v = true ->
    In v (tn_started final_source) ->
    tn_state final_source v =
      (@CadenceHonestNodeState
         Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
         CadenceByzantineData final_local) ->
    acs_conductor_member
      watched_slot_no
      (acs_scheduled_slots (cls_conductor final_local)) = true.
  Proof.
    intros Hexec Henv Hin Hhonest Hstarted Hstate.
    pose proof
      (cadence_initialized_network_public_history Hexec Henv)
      as Hnetwork_history.
    pose proof
      (Hnetwork_history v final_local Hhonest Hstarted Hstate)
      as Hlocal_history.
    eapply cadence_public_history_initial_window_scheduled.
    {
      exact Hlocal_history.
    }
    {
      exact Hin.
    }
  Qed.

  Lemma cadence_initialized_execution_projects_from_final_schedule
      (final_source : @timed_network SourceTimedParams)
      (watched_slot_no : nat) :
    @initialized_timed_execution
      SourceTimedParams source_trace final_source ->
    CadenceConductorSafetyEnvironment source_trace ->
    watched_slot = acs_slot_at conductor_config watched_slot_no ->
    slot_number watched_slot = watched_slot_no ->
    (forall v final_local,
      node_is_honest v = true ->
      In v (tn_started final_source) ->
      tn_state final_source v =
        (@CadenceHonestNodeState
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           CadenceByzantineData final_local) ->
      acs_conductor_member
        watched_slot_no
        (acs_scheduled_slots (cls_conductor final_local)) = true) ->
    exists target_final target_trace,
      @initialized_timed_execution
        TargetTimedParams target_trace target_final /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) [] final_source target_final /\
      List.Forall2
        cadence_event_observations_project source_trace target_trace /\
      List.Forall2
        cadence_timed_step_projects source_trace target_trace /\
      List.Forall2
        cadence_event_deliveries_project source_trace target_trace.
  Proof.
    intros Hexec Henv Hwatched Hwatched_number Hfinal_schedule.
    assert
      (Hproject :
        forall prefix source target rest,
          source_trace = prefix ++ rest ->
          @initialized_timed_execution SourceTimedParams prefix source ->
          @timed_step_star
            SourceTimedParams source final_source rest ->
          cadence_network_projects (source_trace:=source_trace)
            (watched_slot:=watched_slot) rest source target ->
          exists target_final target_trace,
            @timed_step_star
              TargetTimedParams target target_final target_trace /\
            cadence_network_projects (source_trace:=source_trace)
              (watched_slot:=watched_slot) []
              final_source target_final /\
            List.Forall2
              cadence_event_observations_project rest target_trace /\
            List.Forall2
              cadence_timed_step_projects rest target_trace /\
            List.Forall2
              cadence_event_deliveries_project rest target_trace).
    {
      intros prefix source target rest
        Htrace Hprefix Hremaining Hprojects.
      revert prefix target Htrace Hprefix Hprojects.
      induction Hremaining as
        [source0
        | source0 source1 source2 source_event suffix
            Hstep Hsuffix IH ];
        intros prefix target Htrace Hprefix Hprojects.
      {
        exists target, [].
        split.
        {
          constructor.
        }
        split.
        {
          exact Hprojects.
        }
        split.
        {
          constructor.
        }
        split.
        {
          constructor.
        }
        {
          constructor.
        }
      }
      {
        assert
          (Hactive_unique :
            forall v source_local s,
              node_is_honest v = true ->
              tn_state source0 v =
                (@CadenceHonestNodeState
                   Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                   CadenceByzantineData source_local) ->
              active_participating s (cls_chorus source_local) = true ->
              slot_number s = slot_number watched_slot ->
              s = watched_slot).
        {
          intros v source_local s Hhonest Hstate Hactive Hnumber.
          eapply
            (projection_active_slot_is_watched
               (final_source:=source2) (source:=source0)
               (prefix:=prefix) (source_event :: suffix)
               (v:=v) s (st:=source_local)
               (watched_slot_no:=watched_slot_no)).
          {
            exact Hexec.
          }
          {
            exact Henv.
          }
          {
            exact Hwatched.
          }
          {
            exact Hwatched_number.
          }
          {
            exact Htrace.
          }
          {
            exact Hprefix.
          }
          {
            exact Hhonest.
          }
          {
            exact Hstate.
          }
          {
            exact Hactive.
          }
          {
            exact Hnumber.
          }
        }
        assert
          (Hwhole :
            @timed_step_star SourceTimedParams
              source0 source2 (source_event :: suffix)).
        {
          econstructor.
          {
            exact Hstep.
          }
          {
            exact Hsuffix.
          }
        }
        assert
          (Hopen_ready :
            forall (v : Validator) source_local (fired : SlotT),
              @event_timer SourceTimedParams
                v (CTimerOpenSlot fired) source_event ->
              node_is_honest v = true ->
              In v (tn_started source0) ->
              tn_state source0 v =
                (@CadenceHonestNodeState
                   Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
                   CadenceByzantineData source_local) ->
              (forall scheduled_slot_no,
                In scheduled_slot_no
                  (acs_scheduled_slots (cls_conductor source_local)) ->
                slot_number
                  (acs_slot_at conductor_config scheduled_slot_no) =
                scheduled_slot_no) /\
              (slot_number fired < watched_slot_no \/
               (watched_slot_no <= slot_number fired /\
                scheduled_prefix_reaches_slot watched_slot_no
                  (acs_scheduled_slots
                     (cls_conductor source_local))))).
        {
          intros v source_local fired Htimer Hhonest Hstarted Hstate.
          destruct
            (cadence_timed_step_star_preserves_honest_state_shape_for_node
               (net:=source0) (net':=source2)
               (tr:=source_event :: suffix) (st:=source_local)
               v Hwhole Hstate)
            as [final_local Hfinal_state].
          pose proof
            (cadence_timed_step_star_started_preserved
               (net:=source0) (net':=source2)
               (tr:=source_event :: suffix)
               v Hwhole Hstarted)
            as Hstarted_final.
          eapply
            (projection_open_timer_schedule_facts_from_final_member
               (final_source:=source2) (source:=source0)
               (source_after:=source1)
               (prefix:=prefix) (suffix:=suffix)
               (source_event:=source_event)
               (v:=v) (source_local:=source_local)
               (final_local:=final_local)
               fired watched_slot_no).
          {
            exact Hexec.
          }
          {
            exact Henv.
          }
          {
            exact Htrace.
          }
          {
            exact Hprefix.
          }
          {
            exact Hstep.
          }
          {
            exact Hsuffix.
          }
          {
            exact Hhonest.
          }
          {
            exact Hstarted.
          }
          {
            exact Hstate.
          }
          {
            exact Hfinal_state.
          }
          {
            eapply Hfinal_schedule.
            {
              exact Hhonest.
            }
            {
              exact Hstarted_final.
            }
            {
              exact Hfinal_state.
            }
          }
          {
            exact Htimer.
          }
        }
        destruct
          (cadence_timed_step_projects_from_local_facts
             (source:=source0) (source_after:=source1)
             (target:=target) (source_event:=source_event)
             (rest:=suffix) (watched_slot_no:=watched_slot_no)
             Hwatched Hwatched_number Hactive_unique Hopen_ready
             Hprojects Hstep)
          as [target1 Hlocal_projection].
        destruct Hlocal_projection as [target_event Hlocal_projection].
        destruct Hlocal_projection as
          [Htarget_step
            [Hprojects1
                [Hevent_projects
                  [Hopening_projects
                    [Htimer_projects
                      [Hschedule_projects
                        [Hdelivery_projects
                          [Hmvba_proposals Hmvba_inputs]]]]]]]].
        assert
          (Hsource_sent_by_time :
            packets_sent_by_time source0).
        {
          unfold initialized_timed_execution in Hprefix.
          eapply timed_step_star_packets_sent_by_time.
          {
            exact timed_init_packets_sent_by_time.
          }
          {
            exact Hprefix.
          }
        }
        assert
          (Hprefix1 :
            @initialized_timed_execution
              SourceTimedParams (prefix ++ [source_event]) source1).
        {
          unfold initialized_timed_execution in Hprefix |- *.
          eapply cadence_timed_step_star_snoc.
          {
            exact Hprefix.
          }
          {
            exact Hstep.
          }
        }
        assert
          (Htrace1 :
            source_trace = (prefix ++ [source_event]) ++ suffix).
        {
          rewrite Htrace.
          rewrite <- app_assoc.
          reflexivity.
        }
        destruct
          (IH Hexec Hfinal_schedule
             (prefix ++ [source_event]) target1
             Htrace1 Hprefix1 Hprojects1)
          as [target2 [target_trace
            [Htarget_steps [Hfinal_projects
              [Htrace_projects
                [Hstep_projects Hdelivery_trace_projects]]]]]].
        exists target2, (target_event :: target_trace).
        split.
        {
          econstructor.
          {
            exact Htarget_step.
          }
          {
            exact Htarget_steps.
          }
        }
        split.
        {
          exact Hfinal_projects.
        }
        split.
        {
          constructor.
          {
            split.
            {
              pose proof (timed_step_time Hstep) as [_ Hsource_time].
              pose proof (timed_step_time Htarget_step) as [_ Htarget_time].
              rewrite Hsource_time, Htarget_time.
              exact (cadence_projected_time Hprojects1).
            }
            {
              split.
              {
                exact Hevent_projects.
              }
              {
                exact Hopening_projects.
              }
            }
          }
          {
            exact Htrace_projects.
          }
        }
        split.
        {
          constructor.
          {
            exists prefix, suffix, source0, source1, target, target1.
            split.
            {
              exact Htrace.
            }
            split.
            {
              exact Hprefix.
            }
            split.
            {
              exact Hstep.
            }
            split.
            {
              exact Htarget_step.
            }
            split.
            {
              exact Hprojects.
            }
            {
              split.
              {
                exact Hprojects1.
              }
              split.
              {
                exact Hsource_sent_by_time.
              }
              split.
              {
                exact Htimer_projects.
              }
              split.
              {
                exact Hschedule_projects.
              }
              split.
              {
                exact Hmvba_proposals.
              }
              {
                exact Hmvba_inputs.
              }
            }
          }
          {
            exact Hstep_projects.
          }
        }
        {
          constructor.
          {
            exact Hdelivery_projects.
          }
          {
            exact Hdelivery_trace_projects.
          }
        }
      }
    }
    destruct
      (Hproject
         [] (@timed_init_network SourceTimedParams)
         (@timed_init_network TargetTimedParams)
         source_trace
         (ltac:(simpl; reflexivity))
         (ltac:(constructor))
         Hexec cadence_initial_network_projects)
      as [target_final [target_trace
        [Htarget_steps [Hfinal_projects
          [Htrace_projects
            [Hstep_projects Hdelivery_trace_projects]]]]]].
    exists target_final, target_trace.
    split.
    {
      exact Htarget_steps.
    }
    split.
    {
      exact Hfinal_projects.
    }
    split.
    {
      exact Htrace_projects.
    }
    split.
    {
      exact Hstep_projects.
    }
    {
      exact Hdelivery_trace_projects.
    }
  Qed.

  Lemma cadence_initialized_execution_projects_initial_window_slot
      (final_source : @timed_network SourceTimedParams)
      (watched_slot_no : nat) :
    @initialized_timed_execution
      SourceTimedParams source_trace final_source ->
    CadenceConductorSafetyEnvironment source_trace ->
    watched_slot = acs_slot_at conductor_config watched_slot_no ->
    slot_number watched_slot = watched_slot_no ->
    In watched_slot_no
      (acs_conductor_initial_window_slots conductor_config) ->
    exists target_final target_trace,
      @initialized_timed_execution
        TargetTimedParams target_trace target_final /\
      cadence_network_projects (source_trace:=source_trace)
        (watched_slot:=watched_slot) [] final_source target_final /\
      List.Forall2
        cadence_event_observations_project source_trace target_trace /\
      List.Forall2
        cadence_timed_step_projects source_trace target_trace /\
      List.Forall2
        cadence_event_deliveries_project source_trace target_trace.
  Proof.
    intros Hexec Henv Hwatched Hwatched_number Hin.
    eapply cadence_initialized_execution_projects_from_final_schedule.
    {
      exact Hexec.
    }
    {
      exact Henv.
    }
    {
      exact Hwatched.
    }
    {
      exact Hwatched_number.
    }
    {
      intros v final_local Hhonest Hstarted Hstate.
      eapply cadence_initialized_final_state_initial_slot_scheduled.
      {
        exact Hexec.
      }
      {
        exact Henv.
      }
      {
        exact Hin.
      }
      {
        exact Hhonest.
      }
      {
        exact Hstarted.
      }
      {
        exact Hstate.
      }
    }
  Qed.

  Lemma cadence_forall2_projected_event_in_target
      (source_events : list SourceEventT)
      (target_events : list (@timed_event TargetTimedParams))
      (target_event : @timed_event TargetTimedParams) :
    List.Forall2
      cadence_event_observations_project source_events target_events ->
    In target_event target_events ->
    exists source_event,
      In source_event source_events /\
      cadence_event_observations_project source_event target_event.
  Proof.
    intros Hprojects Hin.
    induction Hprojects as
      [|source_event target_event' source_rest target_rest
          Hhead Htail IH].
    {
      inversion Hin.
    }
    {
      simpl in Hin.
      destruct Hin as [Heq | Hin].
      {
        subst target_event'.
        exists source_event.
        split.
        {
          simpl.
          left.
          reflexivity.
        }
        {
          exact Hhead.
        }
      }
      {
        destruct (IH Hin) as [source_event' [Hin' Hprojects']].
        exists source_event'.
        split.
        {
          simpl.
          right.
          exact Hin'.
        }
        {
          exact Hprojects'.
        }
      }
    }
  Qed.

  Lemma cadence_forall2_projected_event_in_source_with_delivery
      (source_events : list SourceEventT)
      (target_events : list (@timed_event TargetTimedParams))
      (source_event : SourceEventT) :
    List.Forall2
      cadence_event_observations_project source_events target_events ->
    List.Forall2
      cadence_event_deliveries_project source_events target_events ->
    In source_event source_events ->
    exists target_event,
      In target_event target_events /\
      cadence_event_observations_project source_event target_event /\
      cadence_event_deliveries_project source_event target_event.
  Proof.
    intros Hobservations.
    induction Hobservations as
      [|source_event' target_event source_rest target_rest
          Hobservation Hobservations IH].
    {
      intros _Hdeliveries Hin.
      inversion Hin.
    }
    {
      intros Hdeliveries Hin.
      inversion Hdeliveries as
        [|source_event'' target_event' source_rest' target_rest'
            Hdelivery Hdeliveries_rest].
      subst source_event'' target_event' source_rest' target_rest'.
      simpl in Hin.
      destruct Hin as [Heq | Hin].
      {
        subst source_event'.
        exists target_event.
        split.
        {
          simpl.
          left.
          reflexivity.
        }
        split.
        {
          exact Hobservation.
        }
        {
          exact Hdelivery.
        }
      }
      {
        destruct
          (IH Hdeliveries_rest Hin)
          as [target_event' [Hin' [Hobservation' Hdelivery']]].
        exists target_event'.
        split.
        {
          simpl.
          right.
          exact Hin'.
        }
        split.
        {
          exact Hobservation'.
        }
        {
          exact Hdelivery'.
        }
      }
    }
  Qed.

  (**
    A bounded delivery in the composed execution transfers to the projected
    Chorus execution.  The projected trace may assign a different ghost packet
    identifier, so the conclusion uses [delivered_same_contents_in_trace_by].
  *)
  Lemma cadence_delivered_same_contents_in_projected_trace_by
      (source_events : list SourceEventT)
      (target_events : list (@timed_event TargetTimedParams))
      (source_packet : @timed_packet SourceTimedParams)
      (target_packet : @timed_packet TargetTimedParams)
      (deadline : GlobalTime) :
    List.Forall2
      cadence_event_observations_project source_events target_events ->
    List.Forall2
      cadence_event_deliveries_project source_events target_events ->
    node_is_honest (tp_dst target_packet) = true ->
    cadence_packet_projects source_packet target_packet ->
    @delivered_in_trace_by
      SourceTimedParams source_packet deadline source_events ->
    @delivered_same_contents_in_trace_by
      TargetTimedParams target_packet deadline target_events.
  Proof.
    intros Hobservations Hdeliveries Hhonest Hpacket_projects Hdelivered.
    destruct Hdelivered as
      [source_event [Hin_source [Hdelivered_source Htime_source]]].
    destruct
      (cadence_forall2_projected_event_in_source_with_delivery
         source_event Hobservations Hdeliveries Hin_source)
      as [target_event
        [Hin_target [Hobservation Hdelivery_projection]]].
    destruct Hobservation as [Htime _Hfinalizations].
    destruct
      (Hdelivery_projection
         source_packet target_packet
         Hhonest Hdelivered_source Hpacket_projects)
      as [delivered_target [Hdelivered_target Hsame_contents]].
    exists delivered_target.
    split.
    {
      exact Hsame_contents.
    }
    {
      exists target_event.
      split.
      {
        exact Hin_target.
      }
      split.
      {
        exact Hdelivered_target.
      }
      {
        rewrite <- Htime.
        exact Htime_source.
      }
    }
  Qed.

  (**
    Raw bounded delivery of honest watched-slot packets in Cadence supplies the
    weaker bounded-queue synchrony expected by the standalone Chorus proof.
    The queue-retention premise is unused: every covered source packet is
    delivered by the stronger public network contract before projection.
  *)
  Lemma cadence_bounded_delivery_projects_to_chorus_synchrony
      (source_events : list SourceEventT)
      (target_events : list (@timed_event TargetTimedParams))
      (GST Delta queue_capacity end_time : nat) :
    List.Forall2
      cadence_event_observations_project source_events target_events ->
    List.Forall2
      cadence_timed_step_projects source_events target_events ->
    List.Forall2
      cadence_event_deliveries_project source_events target_events ->
    @bounded_delivery_after
      SourceTimedParams GST Delta
      (fun p =>
        node_is_honest (tp_sender p) = true /\
        node_is_honest (tp_dst p) = true)
      source_events end_time ->
    @bounded_queue_same_contents_delivery_after
      TargetTimedParams GST Delta queue_capacity
      (fun p =>
        mcp_reliable_packet p /\
        In (mcp_message_slot (tp_body p)) [watched_slot])
      target_events end_time.
  Proof.
    intros Hobservations Hsteps Hdeliveries Hsource_delivery.
    unfold bounded_queue_same_contents_delivery_after.
    intros target_packet Hsent_target Hreliable_target
      Hafter_gst_target Hdeadline_target _Hretained.
    destruct Hreliable_target as [Hreliable_target Hslot].
    assert
      (Hwatched :
        mcp_message_for_slot watched_slot (tp_body target_packet) = true).
    {
      simpl in Hslot.
      destruct Hslot as [Hslot | Hslot].
      {
        unfold mcp_message_for_slot.
        rewrite bool_decide_eq_true.
        exact (eq_sym Hslot).
      }
      {
        contradiction.
      }
    }
    destruct
      (cadence_projected_trace_target_sent_packet
         (target_packet:=target_packet) Hsteps Hsent_target Hwatched)
      as [source_packet [Hsent_source Hpacket_projects]].
    assert
      (Hreliable_source :
        node_is_honest (tp_sender source_packet) = true /\
        node_is_honest (tp_dst source_packet) = true).
    {
      eapply cadence_packet_projects_reliable; eassumption.
    }
    destruct Hpacket_projects as
      [Hsender [Hsrc [Hdst [Hsent_at [Hbody Hwatched_packet]]]]].
    assert (Hafter_gst_source : GST <= tp_sent_at source_packet).
    {
      replace (tp_sent_at source_packet) with (tp_sent_at target_packet)
        by exact Hsent_at.
      exact Hafter_gst_target.
    }
    assert
      (Hdeadline_source :
        gst_delivery_deadline GST Delta (tp_sent_at source_packet) <=
          end_time).
    {
      replace (tp_sent_at source_packet) with (tp_sent_at target_packet)
        by exact Hsent_at.
      exact Hdeadline_target.
    }
    pose proof
      (Hsource_delivery
         source_packet Hsent_source Hreliable_source
         Hafter_gst_source Hdeadline_source)
      as Hdelivered_source.
    replace (tp_sent_at target_packet) with (tp_sent_at source_packet)
      by exact (eq_sym Hsent_at).
    eapply
      (cadence_delivered_same_contents_in_projected_trace_by
         (source_packet:=source_packet) (target_packet:=target_packet)).
    {
      exact Hobservations.
    }
    {
      exact Hdeliveries.
    }
    {
      destruct Hreliable_target as [_Hsender_honest Hdst_honest].
      exact Hdst_honest.
    }
    {
      repeat split; assumption.
    }
    {
      exact Hdelivered_source.
    }
  Qed.

  (**
    The paper's reliable-channel contract projects without weakening its
    treatment of pre-GST sends.  A watched Chorus packet in the target trace
    comes from a source Cadence packet with the same sender, destination,
    payload, send time, and therefore the same
    [reliable_delivery_deadline].  Projection may allocate a different ghost
    packet identifier, so the target conclusion is stated up to
    [same_packet_contents].
  *)
  Lemma cadence_reliable_delivery_projects_to_chorus
      (source_events : list SourceEventT)
      (target_events : list (@timed_event TargetTimedParams))
      (GST Delta end_time : nat) :
    List.Forall2
      cadence_event_observations_project source_events target_events ->
    List.Forall2
      cadence_timed_step_projects source_events target_events ->
    List.Forall2
      cadence_event_deliveries_project source_events target_events ->
    @reliable_delivery_across_gst
      SourceTimedParams GST Delta
      (fun p =>
        node_is_honest (tp_sender p) = true /\
        node_is_honest (tp_dst p) = true)
      source_events end_time ->
    @same_contents_reliable_delivery_across_gst
      TargetTimedParams GST Delta
      (fun p =>
        mcp_reliable_packet p /\
        In (mcp_message_slot (tp_body p)) [watched_slot])
      target_events end_time.
  Proof.
    intros Hobservations Hsteps Hdeliveries Hsource_delivery.
    unfold same_contents_reliable_delivery_across_gst.
    intros target_packet Hsent_target Hreliable_target Hdeadline_target.
    destruct Hreliable_target as [Hreliable_target Hslot].
    assert
      (Hwatched :
        mcp_message_for_slot watched_slot (tp_body target_packet) = true).
    {
      simpl in Hslot.
      destruct Hslot as [Hslot | Hslot].
      {
        unfold mcp_message_for_slot.
        rewrite bool_decide_eq_true.
        exact (eq_sym Hslot).
      }
      {
        contradiction.
      }
    }
    destruct
      (cadence_projected_trace_target_sent_packet
         (target_packet:=target_packet) Hsteps Hsent_target Hwatched)
      as [source_packet [Hsent_source Hpacket_projects]].
    assert
      (Hreliable_source :
        node_is_honest (tp_sender source_packet) = true /\
        node_is_honest (tp_dst source_packet) = true).
    {
      eapply cadence_packet_projects_reliable; eassumption.
    }
    destruct Hpacket_projects as
      [Hsender [Hsrc [Hdst [Hsent_at [Hbody Hwatched_packet]]]]].
    assert
      (Hdeadline_source :
        reliable_delivery_deadline
          GST Delta (tp_sent_at source_packet) <= end_time).
    {
      replace
        (tp_sent_at source_packet)
        with (tp_sent_at target_packet)
        by exact Hsent_at.
      exact Hdeadline_target.
    }
    pose proof
      (Hsource_delivery
         source_packet Hsent_source Hreliable_source Hdeadline_source)
      as Hdelivered_source.
    eapply
      (cadence_delivered_same_contents_in_projected_trace_by
         (source_packet:=source_packet) (target_packet:=target_packet)).
    {
      exact Hobservations.
    }
    {
      exact Hdeliveries.
    }
    {
      destruct Hreliable_target as [_Hsender_honest Hdst_honest].
      exact Hdst_honest.
    }
    {
      repeat split; assumption.
    }
    {
      unfold reliable_delivery_deadline in *.
      pose proof
        (f_equal
           (fun sent_at => Nat.max GST sent_at + Delta)
           Hsent_at)
        as Hdeadline.
      exact
        (eq_rect_r
           (fun deadline =>
             @delivered_in_trace_by
               SourceTimedParams source_packet deadline source_events)
           Hdelivered_source
           Hdeadline).
    }
  Qed.

  (**
    Bounded-time finalization transfers from the projected standalone Chorus
    trace back to the executable Cadence trace.  The witness event is paired by
    [List.Forall2]; [cadence_event_observations_project] preserves both its
    physical timestamp and its wrapped finalization output.
  *)
  Lemma cadence_finalized_by_time_from_projected_trace
      (source_events : list SourceEventT)
      (target_events : list (@timed_event TargetTimedParams))
      (deadline : GlobalTime)
      (v : Validator)
      (pv : @ProposalVector Validator Payload) :
    List.Forall2
      cadence_event_observations_project source_events target_events ->
    mcp_finalized_by_time target_events deadline v pv ->
    cadence_finalized_by_time source_events deadline v pv.
  Proof.
    intros Hprojects Hfinalized.
    unfold mcp_finalized_by_time in Hfinalized.
    unfold cadence_finalized_by_time.
    destruct Hfinalized as
      [target_event [Hin_target [Htime_target Houtput_target]]].
    destruct
      (cadence_forall2_projected_event_in_target
         target_event Hprojects Hin_target)
      as [source_event [Hin_source Hobservations]].
    destruct Hobservations as [Htime [Houtput _Hopenings]].
    exists source_event.
    split.
    {
      exact Hin_source.
    }
    split.
    {
      change (@te_time SourceTimedParams source_event <= deadline)%nat.
      rewrite Htime.
      exact Htime_target.
    }
    {
      exact (Houtput v pv Houtput_target).
    }
  Qed.

  Lemma cadence_network_projects_honest_states
      (remaining : list SourceEventT)
      (source : @timed_network SourceTimedParams)
      (target : @timed_network TargetTimedParams)
      (v : Validator) :
    cadence_network_projects
      (source_trace:=source_trace) (watched_slot:=watched_slot)
      remaining source target ->
    node_is_honest v = true ->
    exists source_local target_local,
      tn_state source v = CadenceHonestNodeState source_local /\
      tn_state target v = McpHonestState target_local /\
      cadence_honest_chorus_state_projects
        watched_slot (cls_chorus source_local) target_local.
  Proof.
    intros Hprojects Hhonest.
    pose proof (cadence_projected_states Hprojects v) as Hnode.
    inversion Hnode as
      [source_local target_local Hhonest' Hlocal
      | source_byzantine Hbyzantine];
      subst.
    {
      match goal with
      | Hsource_generated :
          CadenceHonestNodeState source_local = tn_state source v,
        Htarget_generated :
          McpHonestState target_local = tn_state target v |- _ =>
          rename Hsource_generated into Hsource_state;
          rename Htarget_generated into Htarget_state
      end.
      exists source_local, target_local.
      split.
      {
        symmetry.
        exact Hsource_state.
      }
      split.
      {
        symmetry.
        exact Htarget_state.
      }
      {
        exact Hlocal.
      }
    }
    {
      congruence.
    }
  Qed.

  (**
    Bounded-time completion transfers from the projected standalone Chorus
    trace back to the executable Cadence trace.  Completion is stateful, so
    unlike finalization this proof cannot rely only on event-output projection:
    if the paired source step already had the slot completed, the initialized
    source prefix recorded by [cadence_timed_step_projects] supplies the earlier
    completion event.
  *)
  Lemma cadence_completed_by_time_from_projected_trace
      (target_events : list (@timed_event TargetTimedParams))
      (deadline : GlobalTime)
      (v : Validator) :
    List.Forall2
      cadence_timed_step_projects source_trace target_events ->
    node_is_honest v = true ->
    mcp_slot_completed_by_time
      target_events deadline v (slot_number watched_slot) ->
    cadence_slot_completed_by_time
      source_trace deadline v (slot_number watched_slot).
  Proof.
    intros Hsteps Hhonest Hcompleted.
    destruct Hcompleted as
      [target_event
        [Hin_target [Htarget_time Htarget_completed_output]]].
    destruct
      (cadence_forall2_projected_step_in_target
         target_event Hsteps Hin_target)
      as [source_event [Hin_source Hstep_projects]].
    pose proof
      (cadence_projected_step_time Hstep_projects)
      as Hprojected_time.
    destruct Hstep_projects as
      (prefix & rest
       & source_before & source_after & target_before & target_after
       & Htrace & Hprefix & Hsource_step & Htarget_step
       & Hbefore & Hafter
       & _Hsource_sent_by_time & _Htimer_projects & _Hschedule_projects
       & _Hmvba_proposals & _Hmvba_inputs).
    destruct
      (cadence_network_projects_honest_states
         Hbefore Hhonest)
      as [source_local_before
        [target_local_before
          [Hsource_state_before
            [Htarget_state_before Hlocal_before]]]].
    destruct
      (mcp_timed_step_completed_output_matches_post_state
         (net:=target_before) (net':=target_after)
         (ev:=target_event) v (st:=target_local_before)
         (slot_number watched_slot)
         Htarget_step Htarget_state_before Htarget_completed_output)
      as [target_local_after
        [Htarget_state_after Htarget_completed_state]].
    destruct
      (cadence_network_projects_honest_states
         Hafter Hhonest)
      as [source_local_after
        [target_local_after'
          [Hsource_state_after
            [Htarget_state_after' Hlocal_after]]]].
    assert
      (Hwrapped_target_after :
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           ReplayState target_local_after) =
        (@McpHonestState
           Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert
           ReplayState target_local_after')).
    {
      exact
        (eq_trans
           (eq_sym Htarget_state_after)
           Htarget_state_after').
    }
    inversion Hwrapped_target_after; subst target_local_after'.
        assert
          (Hsource_completed_state :
            slot_number_completed
              (slot_number watched_slot)
              (mls_completed_slots (cls_chorus source_local_after)) = true).
        {
          rewrite (cadence_projected_completed Hlocal_after).
          exact Htarget_completed_state.
        }
        destruct
          (cadence_timed_step_completed_slots_source_for_node
             (net:=source_before) (net':=source_after)
             (ev:=source_event)
             (st:=source_local_before) (st':=source_local_after)
             v Hsource_step Hsource_state_before Hsource_state_after
             (slot_number watched_slot) Hsource_completed_state)
          as [Hsource_completed_before | Hsource_completed_output].
        {
          assert
            (Hinitial_state :
              tn_state
                (@timed_init_network SourceTimedParams) v =
              CadenceHonestNodeState cadence_initial_local_state).
          {
            replace
              (tn_state (@timed_init_network SourceTimedParams) v)
              with
                (@cadence_initial_node_state
                   Validator Payload Root Chunk MerkleProof Share Sig
                   FastCommitCert CadenceByzantineData
                   node_is_honest cadence_byzantine_init v)
              by reflexivity.
            unfold cadence_initial_node_state.
            rewrite Hhonest.
            reflexivity.
          }
          destruct
            (cadence_timed_step_star_completed_slots_source_for_node
               (net:=@timed_init_network SourceTimedParams)
               (net':=source_before) (tr:=prefix)
               (st:=cadence_initial_local_state)
               (st':=source_local_before)
               v Hprefix Hinitial_state Hsource_state_before
               (slot_number watched_slot) Hsource_completed_before)
            as [Hinitial_completed
               | [completed_event
                    [Hin_completed Hcompleted_output]]].
          {
            cbn in Hinitial_completed.
            discriminate.
          }
          {
            exists completed_event.
            split.
            {
              rewrite Htrace.
              apply in_app_iff.
              left.
              exact Hin_completed.
            }
            split.
            {
              pose proof
                (@event_time_in_timed_step_star_bounds
                   SourceTimedParams
                   (@timed_init_network SourceTimedParams)
                   source_before prefix completed_event
                   Hprefix Hin_completed)
                as [_ Hcompleted_before_source].
              destruct (timed_step_time Hsource_step)
                as [Hsource_before_event _Hsource_after_event].
              eapply Nat.le_trans.
              {
                exact Hcompleted_before_source.
              }
              eapply Nat.le_trans.
              {
                exact (Nat.lt_le_incl _ _ Hsource_before_event).
              }
              {
                exact
                  (@eq_ind_r nat
                     (te_time target_event)
                     (fun t => (t <= deadline)%nat)
                     Htarget_time
                     (te_time source_event)
                     Hprojected_time).
              }
            }
            {
              exact Hcompleted_output.
            }
          }
        }
        {
          exists source_event.
          split.
          {
            exact Hin_source.
          }
          split.
          {
            exact
              (@eq_ind_r nat
                 (te_time target_event)
                 (fun t => (t <= deadline)%nat)
                 Htarget_time
                 (te_time source_event)
                 Hprojected_time).
          }
          {
            exact Hsource_completed_output.
          }
        }
  Qed.

  Lemma cadence_public_liveness_conductor_safety_environment
      (GST ell conductor_open_lag timer_lag mvba_latency
       slot_period : nat)
      (watched_slots : list SlotT)
      (tr : list SourceEventT)
      (net : @timed_network SourceTimedParams) :
    CadenceLivenessPublicEnvironment
      GST ell conductor_open_lag timer_lag mvba_latency
      slot_period watched_slots tr net ->
    CadenceConductorSafetyEnvironment tr.
  Proof.
    intros Henv.
    constructor.
    {
      exact
        (cadence_public_slot_schedule_config_wf
           (cadence_public_liveness_slot_schedule Henv)).
    }
    {
      exact
        (cadence_public_slot_schedule_wf
           (cadence_public_liveness_slot_schedule Henv)).
    }
    {
      exact (cadence_public_liveness_acs_decisions_valid Henv).
    }
    {
      exact (cadence_public_liveness_acs_decision_sets_agree Henv).
    }
    {
      intros byz Hnodup Hbyzantine.
      exact
        ((cadence_public_liveness_honest_quorum Henv)
           byz Hnodup Hbyzantine).
    }
    {
      exact (cadence_public_liveness_da_recovery_available Henv).
    }
    {
      exact (cadence_public_liveness_da_recovery_wf Henv).
    }
  Qed.

End McpCadenceChorusProjectionProofs.
