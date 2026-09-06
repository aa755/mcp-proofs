(**
  Public-facing MCP safety proofs.

  The low-level file [mcp_safety_proofs.v] proves facts directly over timed
  events and executable handlers.  This file packages those facts using the
  statement vocabulary from [mcp_theorem_statements.v].
*)

From Stdlib Require Import Lia List.
From stdpp Require Import base.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpPublicSafetyProofs.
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
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let EntryT : Type := @Entry Validator Root.
  Let VoteMessageT : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let ChunkMessageT : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let CommitVoteRecordT : Type :=
    @CommitVoteRecord Validator Root Share Sig.
  Let FallbackCommitVoteRecordT : Type :=
    @FallbackCommitVoteRecord Validator Root Share Sig.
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
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCommitCert.
  Let McpLogT : Type := @McpLog Validator Payload.

  Variable slot_at : nat -> SlotT.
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
    option (ProposalVector Validator Payload).
  Variable fast_certificate_shares : FastCommitCert -> list (Validator * Share).

  Let recovered s entries vector : Prop :=
    exists chunks shares, recover_proposals s entries chunks shares = Some vector.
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
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock.

  Let McpEventT : Type := @timed_event McpTimedParamsT.
  Let McpNetworkT : Type := @timed_network McpTimedParamsT.

  Inductive McpCommitCertificate : Type :=
  | McpFastCommitCertificate (certificate : FastCommitCert)
  | McpFallbackCommitCertificate
      (certificate : list FallbackCommitVoteRecordT).

  Definition mcp_commit_certificate_valid
      (s : SlotT) (entries : list EntryT)
      (cert : McpCommitCertificate) : bool :=
    match cert with
    | McpFastCommitCertificate fast_cert =>
        valid_fast_commit_certificate s entries fast_cert
    | McpFallbackCommitCertificate fallback_cert =>
        fallback_commit_certificate_valid
          validators sign_fallback_entry sign_commit_entries
          valid_commit_vote
          s entries fallback_cert
    end.

  Theorem mcp_log_wf_property_holds
      (tr : list McpEventT) (net : McpNetworkT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @McpSafetyEnvironment
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ByzantineData
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon
      slot_at
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock tr ->
    @mcp_log_wf_property
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ByzantineData
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon
      slot_at
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock tr.
  Proof.
    intros Hexec Henv.
    pose proof (mcp_fast_commit_certificate_scheduled Henv)
      as Hfast_scheduled.
    pose proof (mcp_fallback_commit_certificate_scheduled Henv)
      as Hfallback_scheduled.
    pose proof (mcp_mvba_certificate_scheduled Henv)
      as Hmvba_scheduled.
    pose proof (mcp_recover_proposals_slot Henv) as Hrecover_slot.
    pose proof (mcp_recover_proposals_wf Henv) as Hrecover_wf.
    unfold mcp_log_wf_property.
    intros v t log Hhonest Hlog_by_time.
    destruct Hlog_by_time as [ev [Hin [Htime Hout]]].
    change
      (@event_outputs McpTimedParamsT v (MOutputLog log) ev)
      in Hout.
    unfold honest_node in Hhonest.
    assert
      (Hopen_inputs :
        forall ev' s,
          In ev' tr ->
          @event_input McpTimedParamsT v (MInputOpenSlot s) ev' ->
          @event_outputs McpTimedParamsT v (MOutputOpened s) ev' ->
          mcp_slot_in_schedule slot_at s).
    {
      intros ev' s Hin' _Hinput Hopened.
      eapply
        (mcp_conductor_honest_openings_scheduled
           Henv (t := te_time ev')).
      {
        exact Hhonest.
      }
      {
        exists ev'.
        repeat split.
        {
          exact Hin'.
        }
        {
          reflexivity.
        }
        {
          exact Hopened.
        }
      }
    }
    split.
    {
      exact
        (@mcp_timed_trace_log_outputs_wf
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData
           _ _ _ _ _ _ _ _
           validators validators_all validators_nodup node_is_honest
           network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           byzantine_init byzantine_net_handler byzantine_input_handler
           byzantine_startup_handler byzantine_timer_handler local_clock
           tr net v ev log Hexec Hhonest
           Hrecover_wf
           Hin Hout).
    }
    {
      exact
        (@mcp_timed_trace_log_outputs_use_slots
           Validator Payload Root Chunk MerkleProof Share Sig
           FastCommitCert MvbaCert ByzantineData
           _ _ _ _ _ _ _ _
           validators validators_all validators_nodup node_is_honest
           network_delta phase_gap clock_epsilon
           proposal_root proposal_chunk proposal_merkle_proof
           fallback_reencoded_chunk fallback_reencoded_merkle_proof
           decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
           sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
           sign_commit_entries
           valid_chunk_message valid_vote_message valid_fast_metablock
           valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
           valid_mvba_input valid_mvba_certificate
           try_fast_metablock try_fast_commit_certificate
           try_fallback_metablock
           byzantine_init byzantine_net_handler byzantine_input_handler
           byzantine_startup_handler byzantine_timer_handler local_clock
           (mcp_slot_in_schedule slot_at) tr net v ev log Hexec Hhonest
           Hrecover_slot Hfast_scheduled Hfallback_scheduled Hmvba_scheduled
           Hopen_inputs Hin Hout).
    }
  Qed.

  Theorem mcp_log_vectors_certified_property_holds
      (tr : list McpEventT) (net : McpNetworkT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    forall v t log,
      @honest_node Validator node_is_honest v ->
      mcp_log_output_by_time tr t v log ->
      log_vectors_satisfy
        (recovered_vector_certified
           recovered mcp_commit_certificate_valid
           valid_mvba_certificate)
        log.
  Proof.
    intros Hexec v t log Hhonest Hlog_by_time.
    destruct Hlog_by_time as [ev [Hin [_ Hout]]].
    change
      (@event_outputs McpTimedParamsT v (MOutputLog log) ev)
      in Hout.
    unfold honest_node in Hhonest.
    eapply
      (@mcp_timed_trace_log_outputs_vectors_satisfy
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert ByzantineData
         _ _ _ _ _ _ _ _
         validators validators_all validators_nodup node_is_honest
         network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         sign_commit_entries
         valid_chunk_message valid_vote_message valid_fast_metablock
         valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
         valid_mvba_input valid_mvba_certificate
         try_fast_metablock try_fast_commit_certificate
         try_fallback_metablock
         byzantine_init byzantine_net_handler byzantine_input_handler
         byzantine_startup_handler byzantine_timer_handler local_clock
         (recovered_vector_certified
            recovered mcp_commit_certificate_valid
            valid_mvba_certificate)
         tr net v ev log Hexec Hhonest).
    {
      intros s entries cert chunks shares vector Hcert Hresult.
      econstructor 1 with (cert:=McpFastCommitCertificate cert).
      { exact Hcert. }
      { exists chunks, shares. exact Hresult. }
    }
    {
      intros s entries cert chunks shares vector Hcert Hresult.
      econstructor 1 with (cert:=McpFallbackCommitCertificate cert).
      { exact Hcert. }
      { exists chunks, shares. exact Hresult. }
    }
    {
      intros mb cert chunks shares vector Hcert Hresult.
      econstructor 2.
      { exact Hcert. }
      { exists chunks, shares. exact Hresult. }
    }
    { exact Hin. }
    { exact Hout. }
  Qed.

  Theorem mcp_log_append_only_property_holds
      (tr : list McpEventT) (net : McpNetworkT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    mcp_log_append_only_property tr.
  Proof.
    intros Hexec.
    unfold mcp_log_append_only_property.
    intros v ev_earlier ev_later log_earlier log_later
      Hhonest Hin_earlier Hin_later Htime Hout_earlier Hout_later.
    change
      (@event_outputs McpTimedParamsT
         v (MOutputLog log_earlier) ev_earlier)
      in Hout_earlier.
    change
      (@event_outputs McpTimedParamsT
         v (MOutputLog log_later) ev_later)
      in Hout_later.
    unfold honest_node in Hhonest.
    exact
      (@mcp_timed_trace_log_outputs_append_only
         Validator Payload Root Chunk MerkleProof Share Sig
         FastCommitCert MvbaCert ByzantineData
         _ _ _ _ _ _ _ _
         validators validators_all validators_nodup node_is_honest
         network_delta phase_gap clock_epsilon
         proposal_root proposal_chunk proposal_merkle_proof
         fallback_reencoded_chunk fallback_reencoded_merkle_proof
         decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
         sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
         sign_commit_entries
         valid_chunk_message valid_vote_message valid_fast_metablock
         valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
         valid_mvba_input valid_mvba_certificate
         try_fast_metablock try_fast_commit_certificate
         try_fallback_metablock
         byzantine_init byzantine_net_handler byzantine_input_handler
         byzantine_startup_handler byzantine_timer_handler local_clock
         tr net v ev_earlier ev_later log_earlier log_later
         Hexec Hhonest Hin_earlier Hin_later Htime
         Hout_earlier Hout_later).
  Qed.

  Lemma mcp_event_strictly_before_split_in_prefix
      (tr pre post : list McpEventT)
      (ev_middle ev : McpEventT)
      (net_before_middle net_after_middle net_final : McpNetworkT) :
    tr = pre ++ ev_middle :: post ->
    @timed_step McpTimedParamsT
      net_before_middle net_after_middle ev_middle ->
    @timed_step_star McpTimedParamsT net_after_middle net_final post ->
    In ev tr ->
    te_time ev < te_time ev_middle ->
    In ev pre.
  Proof.
    intros Htr Hmiddle_step Hsuffix Hin Hbefore.
    rewrite Htr in Hin.
    apply in_app_iff in Hin.
    destruct Hin as [Hin_pre | Hin_middle_or_post].
    {
      exact Hin_pre.
    }
    simpl in Hin_middle_or_post.
    destruct Hin_middle_or_post as [Heq | Hin_post].
    {
      subst ev.
      lia.
    }
    pose proof
      (@event_time_in_timed_step_star_bounds
         McpTimedParamsT net_after_middle net_final post ev
         Hsuffix Hin_post)
      as [Hafter_middle _].
    destruct (timed_step_time Hmiddle_step) as [_ Hmiddle_time].
    lia.
  Qed.

  Lemma mcp_skipped_observation_by_time
      (tr pre_open post_open : list McpEventT)
      (net : McpNetworkT)
      (ev_opened : McpEventT) (opened : SlotT)
      (net_before_open net_after_open : McpNetworkT)
      (st_before_open : McpLocalStateT)
      (v : Validator) (slot_no t : nat) :
    node_is_honest v = true ->
    tr = pre_open ++ ev_opened :: post_open ->
    @timed_step_star McpTimedParamsT
      (@timed_init_network McpTimedParamsT) net_before_open pre_open ->
    @timed_step McpTimedParamsT
      net_before_open net_after_open ev_opened ->
    @timed_step_star McpTimedParamsT
      net_after_open net post_open ->
    te_time ev_opened <= t ->
    tn_state net_before_open v = McpHonestState st_before_open ->
    slot_no < slot_number opened ->
    slot_number_opened slot_no (mls_open_slots st_before_open) = false ->
    slot_number_completed slot_no
      (mls_completed_slots st_before_open) = false ->
    @event_outputs McpTimedParamsT
      v (MOutputOpened opened) ev_opened ->
    mcp_slot_skipped_by_time tr t v slot_no.
  Proof.
    intros Hhonest Htr Hprefix_open Hopen_step Hsuffix_open Htime
      Hstate_before_open Hlt Hnot_opened Hnot_completed Hout_opened.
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
    exists opened, ev_opened.
    split.
    {
      exact Hlt.
    }
    split.
    {
      rewrite Htr.
      apply in_app_iff.
      right.
      simpl.
      left.
      reflexivity.
    }
    split.
    {
      exact Htime.
    }
    split.
    {
      change (mcp_event_outputs v (MOutputOpened opened) ev_opened).
      exact Hout_opened.
    }
    split.
    {
      intros [lower [ev_lower
        [Hlower_slot [Hin_lower [Hlower_time Hout_lower]]]]].
      assert (Hin_lower_pre : In ev_lower pre_open).
      {
        eapply mcp_event_strictly_before_split_in_prefix;
          eauto.
      }
      destruct
        (@timed_step_star_event_step
           McpTimedParamsT
           (@timed_init_network McpTimedParamsT)
           net_before_open pre_open ev_lower
           Hprefix_open Hin_lower_pre)
        as [pre_lower [post_lower [net_before_lower
          [net_after_lower
            [Hpre_decomp [Hprefix_lower
              [Hlower_step Hsuffix_lower]]]]]]].
      destruct
        (mcp_timed_step_star_preserves_honest_state_shape_for_node
           (net:=@timed_init_network McpTimedParamsT)
           (net':=net_before_lower) (tr:=pre_lower)
           (st:=initial_mcp_local_state) v Hprefix_lower Hinit_state)
        as [st_before_lower Hstate_before_lower].
      change
        (@event_outputs McpTimedParamsT
           v (MOutputOpened lower) ev_lower)
        in Hout_lower.
      destruct
        (mcp_timed_step_opened_output_matches_post_state
           (net:=net_before_lower) (net':=net_after_lower)
           (ev:=ev_lower) v (st:=st_before_lower) lower
           Hlower_step Hstate_before_lower Hout_lower)
        as [st_after_lower
          [Hstate_after_lower Hopened_after_lower]].
      pose proof
        (mcp_timed_step_star_opened_slots_preserved_for_node
           (net:=net_after_lower) (net':=net_before_open)
           (tr:=post_lower) v
           (st:=st_after_lower) (st':=st_before_open)
           Hsuffix_lower Hstate_after_lower Hstate_before_open)
        as Hopened_preserved.
      unfold opened_slots_preserved in Hopened_preserved.
      rewrite Hlower_slot in Hopened_after_lower.
      specialize (Hopened_preserved slot_no Hopened_after_lower).
      rewrite Hnot_opened in Hopened_preserved.
      discriminate.
    }
    {
      intros [ev_completed
        [Hin_completed [Hcompleted_time Hout_completed]]].
      assert (Hin_completed_pre : In ev_completed pre_open).
      {
        eapply mcp_event_strictly_before_split_in_prefix;
          eauto.
      }
      destruct
        (@timed_step_star_event_step
           McpTimedParamsT
           (@timed_init_network McpTimedParamsT)
           net_before_open pre_open ev_completed
           Hprefix_open Hin_completed_pre)
        as [pre_completed [post_completed [net_before_completed
          [net_after_completed
            [Hpre_decomp [Hprefix_completed
              [Hcompleted_step Hsuffix_completed]]]]]]].
      destruct
        (mcp_timed_step_star_preserves_honest_state_shape_for_node
           (net:=@timed_init_network McpTimedParamsT)
           (net':=net_before_completed) (tr:=pre_completed)
           (st:=initial_mcp_local_state) v Hprefix_completed Hinit_state)
        as [st_before_completed Hstate_before_completed].
      change
        (@event_outputs McpTimedParamsT
           v (MOutputCompleted slot_no) ev_completed)
        in Hout_completed.
      destruct
        (mcp_timed_step_completed_output_matches_post_state
           (net:=net_before_completed) (net':=net_after_completed)
           (ev:=ev_completed) v (st:=st_before_completed) slot_no
           Hcompleted_step Hstate_before_completed Hout_completed)
        as [st_after_completed
          [Hstate_after_completed Hcompleted_after]].
      pose proof
        (mcp_timed_step_star_completed_slots_preserved_for_node
           (net:=net_after_completed) (net':=net_before_open)
           (tr:=post_completed) v
           (st:=st_after_completed) (st':=st_before_open)
           Hsuffix_completed Hstate_after_completed Hstate_before_open)
        as Hcompleted_preserved.
      unfold completed_slots_preserved in Hcompleted_preserved.
      specialize (Hcompleted_preserved slot_no Hcompleted_after).
      rewrite Hnot_completed in Hcompleted_preserved.
      discriminate.
    }
  Qed.

  Lemma mcp_log_resolution_observed_by_time
      (tr : list McpEventT) (net : McpNetworkT)
      (v : Validator) (t : nat) (log : McpLogT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @McpSafetyEnvironment
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ByzantineData
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon
      slot_at
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock tr ->
    @honest_node Validator node_is_honest v ->
    mcp_log_output_by_time tr t v log ->
    exists (completed skipped : list nat) (finalized : list ProposalVectorT),
      log_slots_resolved log completed skipped /\
      completed_slots_have_finalized_vectors completed skipped finalized /\
      (forall slot_no,
        slot_number_completed slot_no completed = true ->
        mcp_slot_completed_by_time tr t v slot_no) /\
      forall slot_no,
        slot_number_skipped slot_no skipped = true ->
        mcp_slot_skipped_by_time tr t v slot_no.
  Proof.
    intros Hexec Henv Hhonest Hlog_by_time.
    destruct Hlog_by_time as [ev [Hin [Htime Hout]]].
    change (@event_outputs McpTimedParamsT v (MOutputLog log) ev)
      in Hout.
    pose proof Hhonest as Hhonest_bool.
    unfold honest_node in Hhonest_bool.
    destruct
      (mcp_timed_trace_log_outputs_resolution_observed
         (tr:=tr) (net:=net) v ev log
         Hexec Hhonest_bool
         (mcp_recover_proposals_slot Henv) Hin Hout)
      as [completed [skipped [finalized
        [Hresolved [Hcompleted_finalized
          [Hcompleted_observed Hskipped_observed]]]]]].
    exists completed, skipped, finalized.
    split.
    {
      exact Hresolved.
    }
    split.
    {
      exact Hcompleted_finalized.
    }
    split.
    {
      intros slot_no Hcompleted.
      destruct (Hcompleted_observed slot_no Hcompleted)
        as [ev_completed [Hin_completed
          [Hcompleted_time Hout_completed]]].
      exists ev_completed.
      split.
      {
        exact Hin_completed.
      }
      split.
      {
        lia.
      }
      {
        change
          (mcp_event_outputs v (MOutputCompleted slot_no) ev_completed).
        exact Hout_completed.
      }
    }
    {
      intros slot_no Hskipped.
      destruct (Hskipped_observed slot_no Hskipped)
        as [pre_open Hskipped_source].
      destruct Hskipped_source as [post_open Hskipped_source].
      destruct Hskipped_source as [ev_opened Hskipped_source].
      destruct Hskipped_source as [opened Hskipped_source].
      destruct Hskipped_source as [net_before_open Hskipped_source].
      destruct Hskipped_source as [net_after_open Hskipped_source].
      destruct Hskipped_source as [st_before_open Hskipped_source].
      destruct Hskipped_source as [Htr_open Hskipped_source].
      destruct Hskipped_source as [Hprefix_open Hskipped_source].
      destruct Hskipped_source as [Hopen_step Hskipped_source].
      destruct Hskipped_source as [Hsuffix_open Hskipped_source].
      destruct Hskipped_source as [Hopened_time Hskipped_source].
      destruct Hskipped_source as [Hstate_before_open Hskipped_source].
      destruct Hskipped_source as [Hlt Hskipped_source].
      destruct Hskipped_source as [Hnot_opened Hskipped_source].
      destruct Hskipped_source as [Hnot_completed Hout_opened].
      refine
        (mcp_skipped_observation_by_time
           (tr:=tr) (pre_open:=pre_open) (post_open:=post_open)
           (net:=net) (ev_opened:=ev_opened) opened
           (net_before_open:=net_before_open)
           (net_after_open:=net_after_open)
           (st_before_open:=st_before_open)
           (v:=v) (slot_no:=slot_no) (t:=t)
           Hhonest_bool Htr_open Hprefix_open Hopen_step Hsuffix_open
           _ Hstate_before_open Hlt Hnot_opened Hnot_completed
           Hout_opened).
      etransitivity.
      {
        exact Hopened_time.
      }
      {
        exact Htime.
      }
    }
  Qed.

  Theorem mcp_log_consistency_property_holds
      (tr : list McpEventT) (net : McpNetworkT) :
    @initialized_timed_execution McpTimedParamsT tr net ->
    @McpSafetyEnvironment
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ByzantineData
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon
      slot_at
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock tr ->
    @mcp_log_consistency_property
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ByzantineData
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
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
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock tr.
  Proof.
    intros Hexec Henv.
    pose proof (mcp_fast_commit_certificate_agreement Henv)
      as Hfast_agree.
    pose proof (mcp_fallback_commit_certificate_agreement Henv)
      as Hfallback_agree.
    pose proof (mcp_mvba_certificate_agreement Henv)
      as Hmvba_agree.
    pose proof (mcp_fast_mvba_certificate_agreement Henv)
      as Hfast_mvba_agree.
    pose proof (mcp_fast_fallback_commit_certificate_agreement Henv)
      as Hfast_fallback_agree.
    pose proof (mcp_fallback_mvba_certificate_agreement Henv)
      as Hfallback_mvba_agree.
    assert
      (Hcommit_agree :
        forall s entries entries' cert cert',
          mcp_commit_certificate_valid s entries cert = true ->
          mcp_commit_certificate_valid s entries' cert' = true ->
          entries = entries').
    {
      intros s entries entries' cert cert' Hcert Hcert'.
      destruct cert as [fast_cert | fallback_cert];
        destruct cert' as [fast_cert' | fallback_cert'];
        simpl in Hcert, Hcert'.
      { eapply Hfast_agree; eauto. }
      { eapply Hfast_fallback_agree; eauto. }
      { symmetry; eapply Hfast_fallback_agree; eauto. }
      { eapply Hfallback_agree; eauto. }
    }
    assert
      (Hcommit_mvba_agree :
        forall s entries cert mb mvba_cert,
          mcp_commit_certificate_valid s entries cert = true ->
          valid_mvba_certificate mb mvba_cert = true ->
          metablock_slot mb = s ->
          entries = metablock_entries mb).
    {
      intros s entries cert mb mvba_cert Hcert Hmvba Hslot.
      destruct cert as [fast_cert | fallback_cert]; simpl in Hcert.
      { eapply Hfast_mvba_agree; eauto. }
      { eapply Hfallback_mvba_agree; eauto. }
    }
    pose proof (mcp_recover_proposals_slot Henv)
      as Hrecover_slot.
    pose proof (mcp_conductor_no_honest_complete_skip_conflict Henv)
      as Hcomplete_skip_conflict.
    unfold mcp_log_consistency_property.
    intros v1 v2 t1 t2 log1 log2
      Hhonest1 Hhonest2 Hlog_by_time1 Hlog_by_time2.
    destruct
      (mcp_log_resolution_observed_by_time
         (tr:=tr) (net:=net) (v:=v1) (t:=t1) (log:=log1)
         Hexec Henv Hhonest1 Hlog_by_time1)
      as [completed1 [skipped1 [finalized1
        [Hresolved1 [Hcompleted_finalized1
          [Hcompleted_observed1 Hskipped_observed1]]]]]].
    destruct
      (mcp_log_resolution_observed_by_time
         (tr:=tr) (net:=net) (v:=v2) (t:=t2) (log:=log2)
         Hexec Henv Hhonest2 Hlog_by_time2)
      as [completed2 [skipped2 [finalized2
        [Hresolved2 [Hcompleted_finalized2
          [Hcompleted_observed2 Hskipped_observed2]]]]]].
    pose proof
      (mcp_log_wf_property_holds
         (tr:=tr) (net:=net) Hexec Henv)
      as Hwf_property.
    destruct
      (Hwf_property v1 t1 log1 Hhonest1 Hlog_by_time1)
      as [Hwf1 Huses1].
    destruct
      (Hwf_property v2 t2 log2 Hhonest2 Hlog_by_time2)
      as [Hwf2 Huses2].
    pose proof
      (mcp_log_vectors_certified_property_holds
         (tr:=tr) (net:=net) (v:=v1) (t:=t1) (log:=log1)
         Hexec Hhonest1 Hlog_by_time1)
      as Hcert1.
    pose proof
      (mcp_log_vectors_certified_property_holds
         (tr:=tr) (net:=net) (v:=v2) (t:=t2) (log:=log2)
         Hexec Hhonest2 Hlog_by_time2)
      as Hcert2.
    assert
      (Hcross12 :
        completed_skipped_cross_conflict_free completed1 skipped2).
    {
      unfold completed_skipped_cross_conflict_free.
      intros slot_no Hcompleted Hskipped.
      eapply Hcomplete_skip_conflict.
      {
        exact Hhonest1.
      }
      {
        exact Hhonest2.
      }
      {
        exact (Hcompleted_observed1 slot_no Hcompleted).
      }
      {
        exact (Hskipped_observed2 slot_no Hskipped).
      }
    }
    assert
      (Hcross21 :
        completed_skipped_cross_conflict_free completed2 skipped1).
    {
      unfold completed_skipped_cross_conflict_free.
      intros slot_no Hcompleted Hskipped.
      eapply Hcomplete_skip_conflict.
      {
        exact Hhonest2.
      }
      {
        exact Hhonest1.
      }
      {
        exact (Hcompleted_observed2 slot_no Hcompleted).
      }
      {
        exact (Hskipped_observed1 slot_no Hskipped).
      }
    }
    assert (Hrecovered_slot : forall s entries vector,
      recovered s entries vector -> pv_slot vector = s).
    { intros s entries vector [chunks [shares Hresult]].
      eapply Hrecover_slot; eassumption. }
    assert (Hrecovered_agree : forall s entries left right,
      recovered s entries left -> recovered s entries right -> left = right).
    { intros s entries left right [chunks [shares Hleft]]
        [chunks' [shares' Hright]].
      eapply (mcp_recover_proposals_agree Henv); eassumption. }
    refine
      (@logs_consistent_from_resolved_certified
         Validator Payload Root Sig McpCommitCertificate MvbaCert _
         recovered mcp_commit_certificate_valid
         valid_mvba_certificate (mcp_slot_in_schedule slot_at)
         _ Hcommit_agree Hmvba_agree Hcommit_mvba_agree Hrecovered_slot
         Hrecovered_agree
         log1 log2 completed1 skipped1 completed2 skipped2
         Hresolved1 Hresolved2 Hwf1 Hwf2 Huses1 Huses2
         Hcert1 Hcert2 Hcross12 Hcross21).
    intros s s' Hs Hs' Hnum.
    unfold mcp_slot_in_schedule, slot_in_schedule in Hs, Hs'.
    destruct Hs as [_ Hs].
    destruct Hs' as [_ Hs'].
    rewrite <- Hs.
    rewrite <- Hs'.
    rewrite Hnum.
    reflexivity.
  Qed.

  Theorem mcp_safety_statement_holds :
    @mcp_safety_statement
      Validator Payload Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert ByzantineData
      _ _ _ _ _ _ _ _
      validators validators_all validators_nodup node_is_honest
      network_delta phase_gap clock_epsilon
      slot_at
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input valid_mvba_certificate
      try_fast_metablock try_fast_commit_certificate try_fallback_metablock
      byzantine_init byzantine_net_handler byzantine_input_handler
      byzantine_startup_handler byzantine_timer_handler local_clock.
  Proof.
    intros tr net Hexec Henv.
    unfold mcp_safety_property.
    split.
    {
      exact (mcp_log_wf_property_holds Hexec Henv).
    }
    split.
    {
      exact (mcp_log_append_only_property_holds Hexec).
    }
    {
      exact (mcp_log_consistency_property_holds Hexec Henv).
    }
  Qed.
End McpPublicSafetyProofs.
