(**
  * Share Contents Of Protocol Data

  These functions enumerate raw decryption-share fields, including shares
  inside certificates, recovery bundles, and buffered messages. They deliberately
  do not run vote or certificate verification: an invalid surrounding signature
  does not hide a decryption share from an observer.

  The accompanying lemmas track copying through the honest handlers.
  Most names in these HTML files are hyperlinks to their definitions.
*)
From Stdlib Require Import List Bool Lia.
From stdpp Require Import base decidable.
Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Import ListNotations.
Set Implicit Arguments.
Set Default Goal Selector "!".

Section ShareContents.
  Context {Validator Root Chunk MerkleProof Share Sig MvbaCert : Type}.
  Let FastCert := list (@CommitVoteRecord Validator Root Share Sig).
  Let BufferedMessage := @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig.
  Let Message := @McpMessage Validator Root Chunk MerkleProof Share Sig FastCert MvbaCert.
  Let RetainedCert := @RetainedFinalizationCertificate Validator Root Share Sig FastCert.

  Definition buffered_message_shares (msg : BufferedMessage) : list Share :=
    match msg with
    | BufferedCommitVote vote => [commit_vote_share vote]
    | BufferedFallbackCommitVote vote => [fallback_commit_vote_share vote]
    | _ => []
    end.

  Definition retained_certificate_shares (cert : RetainedCert) : list Share :=
    match cert with
    | RetainedFastCommitCertificate _ _ votes => List.map commit_vote_share votes
    | RetainedFallbackCommitCertificate _ _ votes =>
        List.map fallback_commit_vote_share votes
    end.

  Definition mcp_message_shares (msg : Message) : list Share :=
    match msg with
    | MMsgCommitVote vote => [commit_vote_share vote]
    | MMsgFastCommitQC _ _ votes => List.map commit_vote_share votes
    | MMsgFallbackCommitVote vote => [fallback_commit_vote_share vote]
    | MMsgFallbackCommitQC _ _ votes => List.map fallback_commit_vote_share votes
    | MMsgRecoveryBundle cert _ => retained_certificate_shares cert
    | MMsgBufferedReplay _ buffered => buffered_message_shares buffered
    | _ => []
    end.

  Definition cadence_message_shares
      (msg : @CadenceMessage Validator Root Chunk MerkleProof Share Sig FastCert MvbaCert)
      : list Share :=
    match msg with
    | CMsgChorus msg => mcp_message_shares msg
    | CMsgAcs _ => []
    end.

  Definition slot_state_shares
      (st : @McpSlotState Validator Root Chunk MerkleProof Share Sig) : list Share :=
    List.map commit_vote_share (mss_commit_votes st) ++
    List.map fallback_commit_vote_share (mss_fallback_commit_votes st) ++
    List.flat_map (fun item => buffered_message_shares (snd item))
      (mss_buffered_messages st).

  Definition local_state_shares {Payload : Type}
      (st : @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCert)
      : list Share :=
    List.flat_map (fun item => slot_state_shares (snd item)) (mls_slots st) ++
    List.flat_map retained_certificate_shares (mls_finalization_certificates st).

  (** A direct share-bearing vote is the place where an honest handler may
      introduce its own share. QCs and replay envelopes do not count as direct
      releases here. *)
  Definition direct_message_shares (msg : Message) : list Share :=
    match msg with
    | MMsgCommitVote vote => [commit_vote_share vote]
    | MMsgFallbackCommitVote vote => [fallback_commit_vote_share vote]
    | _ => []
    end.

  Lemma direct_message_shares_incl msg :
    incl (direct_message_shares msg) (mcp_message_shares msg).
  Proof. destruct msg; simpl; apply incl_refl || apply incl_nil_l. Qed.

  Lemma buffered_payload_shares buffered :
    mcp_message_shares (buffered_mcp_message_payload buffered) =
      buffered_message_shares buffered.
  Proof. destruct buffered; reflexivity. Qed.

  Lemma effective_received_shares src msg :
    mcp_message_shares (erm_message (effective_received_message src msg)) =
      mcp_message_shares msg.
  Proof.
    destruct msg; simpl; try reflexivity.
    apply buffered_payload_shares.
  Qed.
End ShareContents.

Section HonestShareSupport.
  Context {Validator Payload Root Chunk MerkleProof Share Sig MvbaCert : Type}.
  Context `{!EqDecision Validator, !EqDecision Payload, !EqDecision Root,
    !EqDecision Chunk, !EqDecision MerkleProof, !EqDecision Share,
    !EqDecision Sig, !EqDecision MvbaCert}.
  Let SlotT := @Slot Validator.
  Let EntryT := @Entry Validator Root.
  Let ChunkT := @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let VoteT := @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let MbT := @MetaBlock Validator Root Sig.
  Let FastVoteT := @CommitVoteRecord Validator Root Share Sig.
  Let FallbackVoteT := @FallbackVoteMessage Validator Root Sig.
  Let FastCertT := list FastVoteT.
  Let MessageT := @McpMessage Validator Root Chunk MerkleProof Share Sig FastCertT MvbaCert.
  Let StateT := @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCertT.
  Let SlotStateT := @McpSlotState Validator Root Chunk MerkleProof Share Sig.
  Let OutputT := @McpOutput Validator Payload Root Sig.
  Let RetainedT := @RetainedFinalizationCertificate Validator Root Share Sig FastCertT.

  Variable validators : list Validator.
  Variable P : Share -> Prop.

  Local Lemma share_Forall_flat_map {A : Type} (f : A -> list Share) xs :
    Forall P (List.flat_map f xs) <-> Forall (fun x => Forall P (f x)) xs.
  Proof.
    induction xs as [|x xs IH]; simpl.
    { split; intros; constructor. }
    rewrite Forall_app, IH, Forall_cons_iff. reflexivity.
  Qed.

  Local Lemma share_Forall_map {A : Type} (f : A -> Share) xs :
    Forall P (List.map f xs) <-> Forall (fun x => P (f x)) xs.
  Proof. apply Forall_map. Qed.

  Local Lemma lookup_slot_state_shares
      (s : SlotT) (states : list (SlotT * SlotStateT)) st :
    lookup_slot_state s states = Some st ->
    Forall (fun item => Forall P (slot_state_shares (snd item))) states ->
    Forall P (slot_state_shares st).
  Proof.
    induction states as [|[key val] states IH]; simpl; intros Hlookup Hknown.
    { discriminate. }
    inversion Hknown as [|? ? Hval Hrest]; subst.
    case_bool_decide.
    { inversion Hlookup; subst. exact Hval. }
    eapply IH; eauto.
  Qed.

  Local Lemma get_slot_state_shares (s : SlotT) (st : StateT) :
    Forall P (local_state_shares st) ->
    Forall P (slot_state_shares (get_slot_state s st)).
  Proof.
    unfold local_state_shares.
    rewrite Forall_app, share_Forall_flat_map.
    intros [Hstates Hcerts]. unfold get_slot_state.
    destruct (lookup_slot_state s (mls_slots st)) eqn:Hlookup.
    { eapply lookup_slot_state_shares; eauto. }
    constructor.
  Qed.

  Local Lemma upsert_slot_state_shares
      (s : SlotT) (st : SlotStateT) (states : list (SlotT * SlotStateT)) :
    Forall P (slot_state_shares st) ->
    Forall (fun item => Forall P (slot_state_shares (snd item))) states ->
    Forall (fun item => Forall P (slot_state_shares (snd item)))
      (upsert_slot_state s st states).
  Proof.
    intros Hst Hstates.
    induction Hstates as [|[key val] states Hval Hrest IH]; simpl.
    { repeat constructor; assumption. }
    case_bool_decide; constructor; assumption.
  Qed.

  Local Lemma put_slot_state_shares (s : SlotT) (st : SlotStateT) (local : StateT) :
    Forall P (slot_state_shares st) ->
    Forall P (local_state_shares local) ->
    Forall P (local_state_shares (put_slot_state s st local)).
  Proof.
    unfold local_state_shares, put_slot_state; simpl.
    repeat rewrite Forall_app.
    repeat rewrite share_Forall_flat_map.
    intros Hst [Hstates Hcerts]. split; [|exact Hcerts].
    apply upsert_slot_state_shares; assumption.
  Qed.

  Local Lemma update_slot_state_shares (s : SlotT) (f : SlotStateT -> SlotStateT)
      (st : StateT) :
    (forall local, Forall P (slot_state_shares local) ->
      Forall P (slot_state_shares (f local))) ->
    Forall P (local_state_shares st) ->
    Forall P (local_state_shares (update_slot_state s f st)).
  Proof.
    intros Hf Hst. apply put_slot_state_shares; [|exact Hst].
    apply Hf, get_slot_state_shares; exact Hst.
  Qed.

  Local Lemma broadcast_shares (msg : MessageT) :
    Forall P (mcp_message_shares msg) ->
    Forall (fun item => Forall P (mcp_message_shares (snd item)))
      (broadcast validators msg).
  Proof.
    intro Hmsg. unfold broadcast. apply Forall_forall.
    intros item Hin. apply in_map_iff in Hin as [v [<- Hv]].
    exact Hmsg.
  Qed.

  Local Lemma buffered_replay_shares me s (st : SlotStateT) :
    Forall P (slot_state_shares st) ->
    Forall (fun item => Forall P (mcp_message_shares (snd item)))
      (buffered_messages_for_replay (FastCommitCert:=FastCertT) (MvbaCert:=MvbaCert)
        me s st).
  Proof.
    unfold slot_state_shares. repeat rewrite Forall_app.
    intros [_ [_ Hbuffered]].
    apply share_Forall_flat_map in Hbuffered.
    apply Forall_forall. intros item Hin.
    apply in_map_iff in Hin as [[src msg] [<- Hin]].
    apply filter_In in Hin as [Hin _]. apply in_rev in Hin.
    apply Forall_forall with (x:=(src,msg)) in Hbuffered; [|exact Hin].
    exact Hbuffered.
  Qed.

  Variable phase_gap : nat.
  Variable decrypt_share : Validator -> SlotT -> Share.
  Variable recover_proposals : SlotT -> list EntryT -> list ChunkT ->
    list (Validator * Share) -> option (@ProposalVector Validator Payload).
  Let fast_certificate_shares (cert : FastCertT) :=
    map (fun vote => (commit_vote_voter vote, commit_vote_share vote)) cert.
  Variable fallback_decoded_root :
    Validator -> SlotT -> Validator -> list VoteT -> list ChunkT -> option (Root * Sig).
  Variable sign_entry sign_fallback_entry : Validator -> EntryT -> Sig.
  Variable sign_fallback_slot : Validator -> SlotT -> Sig.
  Variable sign_commit_entries : Validator -> SlotT -> list EntryT -> Sig.
  Variable fallback_reencoded_chunk : SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> Chunk.
  Variable fallback_reencoded_merkle_proof :
    SlotT -> Validator -> Root -> Validator -> list (@ChunkMessage Validator Root Chunk MerkleProof Sig) -> MerkleProof.
  Variable valid_chunk_message : ChunkT -> bool.
  Variable valid_vote_message : Validator -> VoteT -> bool.
  Variable valid_fast_metablock valid_mvba_input : MbT -> bool.
  Variable valid_commit_vote : Validator -> FastVoteT -> bool.
  Variable valid_fast_commit_certificate : SlotT -> list EntryT -> FastCertT -> bool.
  Variable valid_fallback_vote : Validator -> FallbackVoteT -> bool.
  Variable valid_mvba_certificate : MbT -> MvbaCert -> bool.
  Variable try_fast_metablock : SlotT -> list VoteT -> option MbT.
  Let try_fast_commit_certificate :
    SlotT -> list EntryT -> list FastVoteT -> option FastCertT :=
    try_transferable_fast_commit_certificate validators decrypt_share sign_commit_entries.
  Variable try_fallback_metablock : SlotT -> list FallbackVoteT -> option MbT.

  Local Lemma buffer_message_shares should_buffer s src msg (st : StateT) :
    Forall P (buffered_message_shares msg) ->
    Forall P (local_state_shares st) ->
    Forall P (local_state_shares
      (buffer_message_for_slot should_buffer s src msg st)).
  Proof.
    intros Hmsg Hst. unfold buffer_message_for_slot.
    apply put_slot_state_shares; [|exact Hst].
    pose proof (get_slot_state_shares s st Hst) as Hslot.
    unfold slot_state_shares, set_buffered_messages in *; simpl in *.
    repeat rewrite Forall_app in *.
    destruct should_buffer; simpl; repeat rewrite Forall_app; tauto.
  Qed.

  Local Lemma record_commit_shares vote (st : SlotStateT) :
    P (commit_vote_share vote) ->
    Forall P (slot_state_shares st) ->
    Forall P (slot_state_shares (record_commit_vote vote st)).
  Proof.
    unfold record_commit_vote. intros Hv Hst.
    destruct (commit_vote_seen vote (mss_commit_votes st)).
    { exact Hst. }
    cbn [slot_state_shares]. constructor; assumption.
  Qed.

  Local Lemma record_fallback_commit_shares vote (st : SlotStateT) :
    P (fallback_commit_vote_share vote) ->
    Forall P (slot_state_shares st) ->
    Forall P (slot_state_shares (record_fallback_commit_vote vote st)).
  Proof.
    unfold record_fallback_commit_vote. intros Hv Hst.
    destruct (fallback_commit_vote_seen vote (mss_fallback_commit_votes st)).
    { exact Hst. }
    unfold slot_state_shares in *; simpl.
    repeat rewrite Forall_app in *. rewrite Forall_cons_iff, Forall_app. tauto.
  Qed.

  Local Lemma record_chunk_shares eligible chunk (st : SlotStateT) :
    slot_state_shares (record_chunk eligible chunk st) = slot_state_shares st.
  Proof.
    unfold record_chunk. destruct (chunk_seen chunk (mss_chunks st)); reflexivity.
  Qed.

  Local Lemma record_chunks_shares eligible chunks (st : SlotStateT) :
    slot_state_shares
      (record_valid_vote_chunks valid_chunk_message eligible chunks st) =
      slot_state_shares st.
  Proof.
    revert st. induction chunks as [|chunk chunks IH]; intro st; simpl.
    { reflexivity. }
    destruct (valid_chunk_message chunk).
    { rewrite IH, record_chunk_shares. reflexivity. }
    apply IH.
  Qed.

  Local Lemma record_vote_shares vote (st : SlotStateT) :
    slot_state_shares (record_vote vote st) = slot_state_shares st.
  Proof.
    unfold record_vote. destruct (vote_seen vote (mss_votes st)); reflexivity.
  Qed.

  Local Lemma record_fallback_shares vote (st : SlotStateT) :
    slot_state_shares (record_fallback_vote vote st) = slot_state_shares st.
  Proof.
    unfold record_fallback_vote.
    destruct (fallback_vote_seen vote (mss_fallback_votes st)); reflexivity.
  Qed.

  Local Lemma set_path_vote_shares (st : SlotStateT) :
    slot_state_shares (set_path_vote_fast st) = slot_state_shares st.
  Proof. reflexivity. Qed.

  Local Lemma set_pending_shares mb (st : SlotStateT) :
    slot_state_shares (set_pending_mvba_decision mb st) = slot_state_shares st.
  Proof. reflexivity. Qed.

  Local Lemma mark_finalized_shares (st : SlotStateT) :
    slot_state_shares (mark_slot_finalized st) = slot_state_shares st.
  Proof. reflexivity. Qed.

  Local Lemma remember_certificate_shares cert (st : StateT) :
    Forall P (retained_certificate_shares cert) ->
    Forall P (local_state_shares st) ->
    Forall P (local_state_shares (remember_finalization_certificate cert st)).
  Proof.
    unfold local_state_shares, remember_finalization_certificate; simpl.
    repeat rewrite Forall_app. tauto.
  Qed.

  Local Lemma ready_certificate_shares s (st : StateT) certs cert :
    ready_finalization_certificate_for validators sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate s st certs = Some cert ->
    Forall (fun c => Forall P (retained_certificate_shares c)) certs ->
    Forall P (retained_certificate_shares cert).
  Proof.
    induction certs as [|c cs IH]; simpl; intros Hfind Hcerts.
    { discriminate. }
    inversion Hcerts as [|? ? Hc Hcs]; subst.
    destruct (bool_decide (retained_finalization_slot c = s) &&
      retained_finalization_recovery_ready validators sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate c st).
    { inversion Hfind; subst. exact Hc. }
    eapply IH; eauto.
  Qed.

  Local Lemma emit_finalization_shares s pv (st : StateT) :
    local_state_shares (snd (emit_finalization_outputs s pv st)) =
      local_state_shares st.
  Proof. reflexivity. Qed.

  Local Lemma finalize_certificate_shares cert (st : StateT)
      (outputs : list OutputT) (st' : StateT) (sent : list (Validator * MessageT)) :
    finalize_retained_certificate validators recover_proposals fast_certificate_shares cert st =
      (outputs, st', sent) ->
    Forall P (retained_certificate_shares cert) ->
    Forall P (local_state_shares st) ->
    Forall P (local_state_shares st') /\
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent.
  Proof.
    unfold finalize_retained_certificate, emit_finalization_outputs.
    destruct (recover_proposals
      (retained_finalization_slot cert) (retained_finalization_entries cert)
      (mss_chunks (get_slot_state (retained_finalization_slot cert) st))
      (retained_finalization_shares fast_certificate_shares cert)).
    2: { intros Heq Hcert Hst. inversion Heq; subst.
      split; [exact Hst|]. apply broadcast_shares.
      destruct cert; exact Hcert. }
    intros Heq Hcert Hst. inversion Heq; subst; clear Heq.
    split.
    {
      apply update_slot_state_shares.
      { intros local H. rewrite mark_finalized_shares. exact H. }
      exact Hst.
    }
    apply broadcast_shares. exact Hcert.
  Qed.

  Local Lemma process_certificate_shares cert (st : StateT)
      (outputs : list OutputT) (st' : StateT) (sent : list (Validator * MessageT)) :
    process_retained_finalization_certificate
      validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate cert st =
      (outputs, st', sent) ->
    Forall P (retained_certificate_shares cert) ->
    Forall P (local_state_shares st) ->
    Forall P (local_state_shares st') /\
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent.
  Proof.
    unfold process_retained_finalization_certificate.
    destruct (retained_finalization_recovery_ready validators sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate cert st).
    { apply finalize_certificate_shares. }
    intros Heq Hcert Hst. inversion Heq; subst; clear Heq.
    split; [exact Hst |]. apply broadcast_shares.
    destruct cert; exact Hcert.
  Qed.

  Local Lemma retry_finalization_shares s (st : StateT)
      (outputs : list OutputT) (st' : StateT) (sent : list (Validator * MessageT)) :
    retry_retained_finalization validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate s st =
      (outputs, st', sent) ->
    Forall P (local_state_shares st) ->
    Forall P (local_state_shares st') /\
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent.
  Proof.
    unfold retry_retained_finalization.
    destruct (slot_finalized s st).
    { intros Heq Hst. inversion Heq; subst; split; auto. }
    destruct (slot_skipped s st).
    { intros Heq Hst. inversion Heq; subst; split; auto. }
    destruct (ready_finalization_certificate_for validators sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate s st (mls_finalization_certificates st)) eqn:Hcert.
    {
      destruct (retained_finalization_recovery_ready validators sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate r st).
      {
        intros Heq Hst. eapply finalize_certificate_shares; eauto.
        eapply ready_certificate_shares; [exact Hcert |].
        unfold local_state_shares in Hst.
        rewrite Forall_app, share_Forall_flat_map in Hst.
        apply share_Forall_flat_map. tauto.
      }
      intros Heq Hst. inversion Heq; subst; split; auto.
    }
    intros Heq Hst. inversion Heq; subst; split; auto.
  Qed.


  Hypothesis validators_all : forall v : Validator, In v validators.

  Local Lemma chunk_broadcasts_shares (chunks : list ChunkT) :
    Forall (fun item => Forall P (mcp_message_shares (snd item)))
      (chunk_broadcasts (FastCommitCert:=FastCertT) (MvbaCert:=MvbaCert)
        validators chunks).
  Proof.
    unfold chunk_broadcasts. induction chunks as [|chunk chunks IH]; simpl.
    { constructor. }
    apply Forall_app. split; [|exact IH].
    apply broadcast_shares. constructor.
  Qed.

  Local Lemma pending_commit_shares me s (st st' : SlotStateT)
      (sent : list (Validator * MessageT)) :
    try_emit_pending_fallback_commit
      validators decrypt_share sign_fallback_entry sign_commit_entries me s st =
      (st', sent) ->
    Forall P (slot_state_shares st) ->
    (forall item, In item sent -> Forall P (direct_message_shares (snd item))) ->
    Forall P (slot_state_shares st') /\
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent.
  Proof.
    unfold try_emit_pending_fallback_commit.
    destruct (mss_pending_mvba_decision st) as [mb|].
    {
      case_bool_decide.
      {
        destruct (fallback_commit_assigned_chunks
          me (metablock_evidence mb) (mss_chunks st)) as [chunks|].
        {
          intros Heq Hst Hdirect. inversion Heq; subst; clear Heq.
          split; [exact Hst |].
          apply Forall_app. split; [apply chunk_broadcasts_shares |].
          apply broadcast_shares.
          match goal with
          | |- Forall _ (mcp_message_shares ?msg) =>
              apply (Hdirect (me, msg))
          end.
          apply in_or_app. right. unfold broadcast.
          apply in_map_iff. exists me. split; [reflexivity |apply validators_all].
        }
        intros Heq Hst _. inversion Heq; subst; split; auto.
      }
      intros Heq Hst _. inversion Heq; subst; split; auto.
    }
    intros Heq Hst _. inversion Heq; subst; split; auto.
  Qed.

  Local Lemma fast_metablock_shares me s mb (st st' : SlotStateT)
      (outputs : list OutputT) (sent : list (Validator * MessageT)) :
    process_fast_metablock validators decrypt_share recover_proposals
      sign_commit_entries valid_fast_metablock valid_commit_vote me s mb st =
      (st', outputs, sent) ->
    Forall P (slot_state_shares st) ->
    (forall item, In item sent -> Forall P (direct_message_shares (snd item))) ->
    Forall P (slot_state_shares st') /\
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent.
  Proof.
    unfold process_fast_metablock.
    cbn [mss_fast_block_sent mss_path_vote mss_evidence].
    case_bool_decide.
    {
      cbn [mss_path_vote].
      case_bool_decide.
      {
        intros Heq Hst Hdirect. inversion Heq; subst; clear Heq.
        assert (Hshare : P (decrypt_share me s)).
        {
          match type of Hdirect with
          | forall item, In item (_ ++ broadcast _ ?msg) -> _ =>
              assert (Hin : In (me, msg) (broadcast validators msg)) by
                (unfold broadcast; apply in_map_iff; exists me;
                 split; [reflexivity |apply validators_all]);
              pose proof (Hdirect (me, msg) (in_or_app _ _ _ (or_intror Hin))) as Hv
          end.
          inversion Hv; assumption.
        }
        split.
        {
          rewrite set_path_vote_shares.
          apply record_commit_shares; [exact Hshare |exact Hst].
        }
        apply Forall_app. split; apply broadcast_shares; simpl; auto.
      }
      intros Heq Hst _. inversion Heq; subst; clear Heq.
      split; [exact Hst |]. apply broadcast_shares. constructor.
    }
    intros Heq Hst _. inversion Heq; subst; split; auto.
  Qed.


  Local Lemma fallback_redissemination_shares s proposer root sig input_chunks :
    Forall (fun item => Forall P (mcp_message_shares (snd item)))
      (fallback_redissemination_messages (Share:=Share) (FastCommitCert:=FastCertT)
        (MvbaCert:=MvbaCert) validators fallback_reencoded_chunk
        fallback_reencoded_merkle_proof s proposer root sig input_chunks).
  Proof.
    unfold fallback_redissemination_messages.
    apply Forall_forall. intros item Hin.
    apply in_map_iff in Hin as [v [<- Hv]]. constructor.
  Qed.

  Local Lemma fallback_proposer_messages_shares me s (st : SlotStateT) proposer :
    Forall (fun item => Forall P (mcp_message_shares (snd item)))
      (snd (fallback_signed_evidence_and_messages_for_proposer
        (FastCommitCert:=FastCertT) (MvbaCert:=MvbaCert)
        validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
        fallback_decoded_root sign_fallback_entry me s st proposer)).
  Proof.
    unfold fallback_signed_evidence_and_messages_for_proposer.
    destruct (fallback_decoded_root me s proposer (mss_votes st) (mss_chunks st))
      as [[root sig]|]; simpl.
    { apply fallback_redissemination_shares. }
    constructor.
  Qed.

  Local Lemma fallback_messages_shares me s (st : SlotStateT) proposers :
    Forall (fun item => Forall P (mcp_message_shares (snd item)))
      (snd (fallback_evidence_and_messages_for_proposers
        (FastCommitCert:=FastCertT) (MvbaCert:=MvbaCert)
        validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
        fallback_decoded_root sign_fallback_entry me s st proposers)).
  Proof.
    induction proposers as [|proposer rest IH]; simpl.
    { constructor. }
    destruct (fallback_evidence_and_messages_for_proposers
        validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
        fallback_decoded_root sign_fallback_entry me s st rest)
      as [evidence messages] eqn:Hrest.
    cbn in IH.
    pose proof (fallback_proposer_messages_shares me s st proposer) as Hproposer.
    destruct (fallback_signed_evidence_and_messages_for_proposer
      validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root sign_fallback_entry me s st proposer)
      as [ev sent] eqn:Hsent.
    cbn in Hproposer.
    destruct (lookup_evidence proposer (mss_evidence st)) as [old|].
    { destruct old; cbn; try exact IH; apply Forall_app; auto. }
    cbn. apply Forall_app; auto.
  Qed.

  Local Lemma fallback_vote_messages_shares me s (st : SlotStateT) vote
      (sent : list (Validator * MessageT)) :
    fallback_vote_and_messages_for validators fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root sign_fallback_entry
      sign_fallback_slot me s st = (vote, sent) ->
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent.
  Proof.
    unfold fallback_vote_and_messages_for.
    pose proof (fallback_messages_shares me s st (slot_proposers s)) as Hshares.
    destruct (fallback_evidence_and_messages_for_proposers
      validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
      fallback_decoded_root sign_fallback_entry me s st (slot_proposers s))
      as [ev msgs].
    intro Heq. inversion Heq; subst. exact Hshares.
  Qed.

  Local Lemma vote_phase_shares me now s (st st' : SlotStateT)
      (sent : list (Validator * MessageT)) :
    slot_vote_phase_step validators decrypt_share sign_entry me now s st =
      (st', sent) ->
    Forall P (slot_state_shares st) ->
    Forall P (slot_state_shares st') /\
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent.
  Proof.
    unfold slot_vote_phase_step. case_bool_decide; intros Heq Hst;
      inversion Heq; subst; split; try exact Hst.
    { apply broadcast_shares. constructor. }
    constructor.
  Qed.

  Local Lemma fallback_phase_shares me now s (st st' : SlotStateT)
      (sent : list (Validator * MessageT)) :
    slot_fallback_phase_step validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof fallback_decoded_root sign_fallback_entry
      sign_fallback_slot me now s st = (st', sent) ->
    Forall P (slot_state_shares st) ->
    Forall P (slot_state_shares st') /\
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent.
  Proof.
    unfold slot_fallback_phase_step. case_bool_decide.
    {
      destruct (fallback_vote_and_messages_for
        validators fallback_reencoded_chunk fallback_reencoded_merkle_proof
        fallback_decoded_root sign_fallback_entry sign_fallback_slot me s st)
        as [vote sent_chunks] eqn:Hvote.
      intros Heq Hst. inversion Heq; subst; clear Heq.
      split.
      { change (Forall P (slot_state_shares (record_fallback_vote vote st))).
        rewrite record_fallback_shares. exact Hst. }
      apply Forall_app. split.
      { eapply fallback_vote_messages_shares; exact Hvote. }
      apply broadcast_shares. constructor.
    }
    intros Heq Hst. inversion Heq; subst; split; auto.
  Qed.

  Local Lemma mvba_phase_shares now s (st st' : SlotStateT) (outputs : list OutputT) :
    slot_mvba_phase_step phase_gap valid_fast_metablock valid_mvba_input
      try_fallback_metablock now s st = (st', outputs) ->
    Forall P (slot_state_shares st) ->
    Forall P (slot_state_shares st').
  Proof.
    unfold slot_mvba_phase_step.
    repeat match goal with
    | |- context [if ?b then _ else _] => destruct b
    | |- context [match ?x with Some _ => _ | None => _ end] => destruct x
    end; intros Heq Hst; inversion Heq; subst; exact Hst.
  Qed.

  Local Lemma phase_step_shares me now s (st st' : StateT)
      (outputs : list OutputT) (sent : list (Validator * MessageT)) :
    slot_phase_step validators phase_gap fallback_reencoded_chunk
      fallback_reencoded_merkle_proof decrypt_share fallback_decoded_root
      sign_entry sign_fallback_entry sign_fallback_slot valid_fast_metablock
      valid_mvba_input try_fallback_metablock me now s st = (outputs, st', sent) ->
    Forall P (local_state_shares st) ->
    Forall P (local_state_shares st') /\
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent.
  Proof.
    unfold slot_phase_step.
    destruct (active_participating s st).
    {
      destruct (slot_vote_phase_step validators decrypt_share sign_entry
        me now s (get_slot_state s st)) as [st1 sent1] eqn:Hvote.
      destruct (slot_fallback_phase_step validators phase_gap
        fallback_reencoded_chunk fallback_reencoded_merkle_proof
        fallback_decoded_root sign_fallback_entry sign_fallback_slot me now s st1)
        as [st2 sent2] eqn:Hfallback.
      destruct (slot_mvba_phase_step phase_gap valid_fast_metablock
        valid_mvba_input try_fallback_metablock now s st2)
        as [st3 outs] eqn:Hmvba.
      intros Heq Hst. inversion Heq; subst; clear Heq.
      pose proof (get_slot_state_shares s st Hst) as Hslot.
      destruct (vote_phase_shares me now s _ Hvote Hslot) as [Hst1 Hsent1].
      destruct (fallback_phase_shares me now s _ Hfallback Hst1) as [Hst2 Hsent2].
      split.
      { apply put_slot_state_shares; [eapply mvba_phase_shares; eauto |exact Hst]. }
      apply Forall_app. auto.
    }
    intros Heq Hst. inversion Heq; subst; split; auto.
  Qed.


  Local Lemma fast_and_due_shares me now s mb (st st' : SlotStateT)
      (outputs : list OutputT) (sent : list (Validator * MessageT)) :
    process_fast_metablock_and_due_mvba validators phase_gap decrypt_share
      recover_proposals sign_commit_entries valid_fast_metablock valid_commit_vote
      valid_mvba_input try_fallback_metablock me now s mb st = (st', outputs, sent) ->
    Forall P (slot_state_shares st) ->
    (forall item, In item sent -> Forall P (direct_message_shares (snd item))) ->
    Forall P (slot_state_shares st') /\
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent.
  Proof.
    unfold process_fast_metablock_and_due_mvba.
    destruct (process_fast_metablock validators decrypt_share recover_proposals
      sign_commit_entries valid_fast_metablock valid_commit_vote me s mb st)
      as [[st1 out1] sent1] eqn:Hfast.
    destruct (slot_mvba_phase_step phase_gap valid_fast_metablock valid_mvba_input
      try_fallback_metablock now s st1) as [st2 out2] eqn:Hmvba.
    intros Heq Hst Hdirect. inversion Heq; subst; clear Heq.
    destruct (fast_metablock_shares me s mb st Hfast Hst Hdirect) as [Hstate Hsent].
    split; [eapply mvba_phase_shares; eauto |exact Hsent].
  Qed.

  Local Lemma continue_chunk_shares me s (st st' : StateT)
      (outputs outputs' : list OutputT) (sent sent' : list (Validator * MessageT)) :
    continue_after_chunk_progress validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries valid_commit_vote
      valid_fast_commit_certificate me s (outputs, st, sent) = (outputs', st', sent') ->
    Forall P (local_state_shares st) ->
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent ->
    (forall item, In item sent' -> Forall P (direct_message_shares (snd item))) ->
    Forall P (local_state_shares st') /\
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent'.
  Proof.
    unfold continue_after_chunk_progress.
    destruct (try_emit_pending_fallback_commit validators decrypt_share
      sign_fallback_entry sign_commit_entries me s (get_slot_state s st))
      as [slot1 fallback_sent] eqn:Hpending.
    destruct (retry_retained_finalization validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      s (put_slot_state s slot1 st)) as [[outs local] recovery_sent] eqn:Hretry.
    intros Heq Hst Hsent Hdirect. inversion Heq; subst; clear Heq.
    assert (Hfallback_direct : forall item, In item fallback_sent ->
      Forall P (direct_message_shares (snd item))).
    {
      intros item Hin. apply Hdirect.
      apply in_or_app. right. apply in_or_app. auto.
    }
    destruct (pending_commit_shares me s _ Hpending
      (get_slot_state_shares s st Hst) Hfallback_direct) as [Hslot Hfallback].
    assert (Hlocal : Forall P (local_state_shares (put_slot_state s slot1 st))).
    { apply put_slot_state_shares; assumption. }
    destruct (retry_finalization_shares s _ Hretry Hlocal) as [Hstate Hrecovery].
    split; [exact Hstate |].
    apply Forall_app. split; [exact Hsent |].
    apply Forall_app. split; assumption.
  Qed.

  Local Lemma fast_certificate_copies_shares s entries votes cert :
    try_fast_commit_certificate s entries votes = Some cert ->
    Forall P (List.map commit_vote_share votes) ->
    Forall P (List.map commit_vote_share cert).
  Proof.
    unfold try_fast_commit_certificate, try_transferable_fast_commit_certificate.
    destruct (transferable_fast_commit_certificate_valid _ _ _ _ _) eqn:Hvalid.
    {
      intro Heq. inversion Heq; subst; clear Heq.
      repeat rewrite Forall_map.
      intros Hvotes. apply Forall_forall. intros vote Hin.
      apply filter_In in Hin as [Hin _].
      rewrite Forall_forall in Hvotes. exact (Hvotes vote Hin).
    }
    discriminate.
  Qed.

  Local Lemma select_fallback_copies_shares registered s entries votes :
    Forall P (List.map fallback_commit_vote_share votes) ->
    Forall P (List.map fallback_commit_vote_share
      (select_fallback_commit_votes sign_fallback_entry sign_commit_entries
        valid_commit_vote registered s entries votes)).
  Proof.
    induction registered as [|v vs IH]; intros Hvotes; simpl.
    { constructor. }
    destruct (List.find _ votes) as [vote|] eqn:Hfind.
    {
      simpl. constructor; [|apply IH; exact Hvotes].
      apply find_some in Hfind as [Hin _].
      rewrite Forall_map, Forall_forall in Hvotes. exact (Hvotes vote Hin).
    }
    apply IH; exact Hvotes.
  Qed.

  Local Lemma fallback_certificate_copies_shares s entries votes cert :
    try_fallback_commit_certificate validators sign_fallback_entry
      sign_commit_entries valid_commit_vote s entries votes = Some cert ->
    Forall P (List.map fallback_commit_vote_share votes) ->
    Forall P (List.map fallback_commit_vote_share cert).
  Proof.
    unfold try_fallback_commit_certificate.
    destruct (fallback_commit_certificate_valid _ _ _ _ _ _ _) eqn:Hvalid.
    {
      intro Heq. inversion Heq; subst; clear Heq.
      apply select_fallback_copies_shares.
    }
    discriminate.
  Qed.

  Local Lemma continue_chunk_sent_incl me s outputs (st : StateT)
      (sent : list (Validator * MessageT)) outputs' st' sent' :
    continue_after_chunk_progress validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries valid_commit_vote
      valid_fast_commit_certificate me s (outputs, st, sent) =
      (outputs', st', sent') ->
    incl sent sent'.
  Proof.
    unfold continue_after_chunk_progress.
    destruct (try_emit_pending_fallback_commit _ _ _ _ _ _ _)
      as [slot1 fallback_sent].
    destruct (retry_retained_finalization _ _ _ _ _ _ _ _)
      as [[outs local] recovery_sent].
    intro Heq. inversion Heq; subst. intros item Hin.
    apply in_or_app. left; exact Hin.
  Qed.

  Local Ltac known_slot :=
    repeat first
      [ rewrite record_chunks_shares
      | rewrite record_chunk_shares
      | rewrite record_vote_shares
      | rewrite record_fallback_shares ];
    first [assumption | apply get_slot_state_shares; assumption].

  Lemma honest_protocol_message_handler_shares now me src msg
      (st st' : StateT) (outputs : list OutputT)
      (sent : list (Validator * MessageT)) :
    honest_protocol_message_handler validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root sign_entry
      sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock try_fast_commit_certificate
      try_fallback_metablock now me src msg st = (outputs, st', sent) ->
    Forall P (local_state_shares st) ->
    Forall P (mcp_message_shares msg) ->
    (forall item, In item sent -> Forall P (direct_message_shares (snd item))) ->
    Forall P (local_state_shares st') /\
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent.
  Proof.
    destruct msg as
      [chunk |vote |s mb |vote |s entries cert |vote |vote
      |s entries cert |retained chunks |s mb cert |original buffered];
      cbn [honest_protocol_message_handler].
    {
      destruct (valid_chunk_message chunk); [|intros Heq Hst _ _;
        inversion Heq; subst; split; auto].
      destruct (bool_decide _); destruct (active_participating _ st);
        intros Heq Hst _ Hdirect.
      { eapply continue_chunk_shares; [exact Heq| |constructor|exact Hdirect].
        apply put_slot_state_shares; [known_slot|exact Hst]. }
      { inversion Heq; subst. split; [|constructor].
        apply put_slot_state_shares; [known_slot|exact Hst]. }
      { eapply continue_chunk_shares; [exact Heq|exact Hst|constructor|exact Hdirect]. }
      inversion Heq; subst; split; auto.
    }
    {
      destruct (bool_decide _).
      {
        destruct (vote_seen _ _);
          destruct (try_fast_metablock _ _) as [mb|] eqn:Hmb.
        {
          destruct (bool_decide (metablock_for_slot (vote_message_slot vote) mb = true /\
            valid_fast_metablock mb = true)).
          {
            destruct (process_fast_metablock_and_due_mvba _ _ _ _ _ _ _ _ _ _ _ _ _ _)
              as [[slot1 outs1] sent1] eqn:Hfast.
            intros Heq Hst _ Hdirect.
            assert (Hdir : forall item, In item sent1 ->
              Forall P (direct_message_shares (snd item))).
            { intros item Hin. apply Hdirect.
              eapply continue_chunk_sent_incl; eauto. }
            assert (Hslot : Forall P (slot_state_shares
              (record_valid_vote_chunks valid_chunk_message
                (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                (vote_message_chunks vote)
                (get_slot_state (vote_message_slot vote) st)))) by known_slot.
            destruct (fast_and_due_shares _ _ _ _ _ Hfast Hslot Hdir) as [Hs Hsent].
            eapply continue_chunk_shares; [exact Heq| |exact Hsent|exact Hdirect].
            apply put_slot_state_shares; assumption.
          }
          destruct (slot_phase_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
            as [[outs1 local1] sent1] eqn:Hphase.
          intros Heq Hst _ Hdirect.
          assert (Hbase : Forall P (local_state_shares
            (put_slot_state (vote_message_slot vote)
              (record_valid_vote_chunks valid_chunk_message
                (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                (vote_message_chunks vote)
                (get_slot_state (vote_message_slot vote) st)) st))).
          { apply put_slot_state_shares; [known_slot|exact Hst]. }
          destruct (phase_step_shares _ _ _ _ Hphase Hbase) as [Hs Hsent].
          eapply continue_chunk_shares; eauto.
        }
        {
          destruct (slot_phase_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
            as [[outs1 local1] sent1] eqn:Hphase.
          intros Heq Hst _ Hdirect.
          assert (Hbase : Forall P (local_state_shares
            (put_slot_state (vote_message_slot vote)
              (record_valid_vote_chunks valid_chunk_message
                (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                (vote_message_chunks vote)
                (get_slot_state (vote_message_slot vote) st)) st))).
          { apply put_slot_state_shares; [known_slot|exact Hst]. }
          destruct (phase_step_shares _ _ _ _ Hphase Hbase) as [Hs Hsent].
          eapply continue_chunk_shares; eauto.
        }
        {
          destruct (bool_decide (metablock_for_slot (vote_message_slot vote) mb = true /\
            valid_fast_metablock mb = true)).
          {
            destruct (process_fast_metablock_and_due_mvba _ _ _ _ _ _ _ _ _ _ _ _ _ _)
              as [[slot1 outs1] sent1] eqn:Hfast.
            intros Heq Hst _ Hdirect.
            assert (Hdir : forall item, In item sent1 ->
              Forall P (direct_message_shares (snd item))).
            { intros item Hin. apply Hdirect.
              eapply continue_chunk_sent_incl; eauto. }
            assert (Hslot : Forall P (slot_state_shares
              (record_vote vote
              (record_valid_vote_chunks valid_chunk_message
                (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                (vote_message_chunks vote)
                (get_slot_state (vote_message_slot vote) st))))) by known_slot.
            destruct (fast_and_due_shares _ _ _ _ _ Hfast Hslot Hdir) as [Hs Hsent].
            eapply continue_chunk_shares; [exact Heq| |exact Hsent|exact Hdirect].
            apply put_slot_state_shares; assumption.
          }
          destruct (slot_phase_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
            as [[outs1 local1] sent1] eqn:Hphase.
          intros Heq Hst _ Hdirect.
          assert (Hbase : Forall P (local_state_shares
            (put_slot_state (vote_message_slot vote)
              (record_vote vote (record_valid_vote_chunks valid_chunk_message
                (bool_decide (now <= slot_deadline (vote_message_slot vote)))
                (vote_message_chunks vote)
                (get_slot_state (vote_message_slot vote) st))) st))).
          { apply put_slot_state_shares; [known_slot|exact Hst]. }
          destruct (phase_step_shares _ _ _ _ Hphase Hbase) as [Hs Hsent].
          eapply continue_chunk_shares; eauto.
        }
        destruct (slot_phase_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          as [[outs1 local1] sent1] eqn:Hphase.
        intros Heq Hst _ Hdirect.
        assert (Hbase : Forall P (local_state_shares
          (put_slot_state (vote_message_slot vote)
            (record_vote vote (record_valid_vote_chunks valid_chunk_message
              (bool_decide (now <= slot_deadline (vote_message_slot vote)))
              (vote_message_chunks vote)
              (get_slot_state (vote_message_slot vote) st))) st))).
        { apply put_slot_state_shares; [known_slot|exact Hst]. }
        destruct (phase_step_shares _ _ _ _ Hphase Hbase) as [Hs Hsent].
        eapply continue_chunk_shares; eauto.
      }
      intros Heq Hst Hmsg _. inversion Heq; subst. split; [|constructor].
      apply buffer_message_shares; assumption.
    }
    {
      destruct (bool_decide _).
      {
        destruct (process_fast_metablock_and_due_mvba _ _ _ _ _ _ _ _ _ _ _ _ _ _)
          as [[slot1 outs1] sent1] eqn:Hfast.
        intros Heq Hst _ Hdirect. inversion Heq; subst; clear Heq.
        destruct (fast_and_due_shares _ _ _ _ _ Hfast
          (get_slot_state_shares s st Hst) Hdirect) as [Hs Hsent].
        split; [apply put_slot_state_shares; assumption|exact Hsent].
      }
      intros Heq Hst Hmsg _. inversion Heq; subst. split; [|constructor].
      apply buffer_message_shares; assumption.
    }
    {
      destruct (bool_decide _).
      {
        destruct (try_fast_commit_certificate _ _ _) as [cert|] eqn:Hcert.
        {
          destruct (bool_decide _).
          {
            destruct (process_retained_finalization_certificate _ _ _ _ _ _ _ _)
              as [[out1 local1] sent1] eqn:Hprocess.
            intros Heq Hst Hmsg _. inversion Heq; subst; clear Heq.
            assert (Hslot : Forall P (slot_state_shares
              (record_commit_vote vote (get_slot_state (commit_vote_slot vote) st)))).
            { apply record_commit_shares; [inversion Hmsg; assumption|known_slot]. }
            assert (Hcertshares : Forall P (List.map commit_vote_share cert)).
            { eapply fast_certificate_copies_shares; [exact Hcert|].
              unfold slot_state_shares in Hslot. rewrite !Forall_app in Hslot.
              tauto. }
            eapply process_certificate_shares; [exact Hprocess|exact Hcertshares|].
            apply remember_certificate_shares; [exact Hcertshares|].
            apply put_slot_state_shares; assumption.
          }
          intros Heq Hst Hmsg _. inversion Heq; subst. split; [|constructor].
          apply put_slot_state_shares; [|exact Hst].
          apply record_commit_shares; [inversion Hmsg; assumption|known_slot].
        }
        intros Heq Hst Hmsg _. inversion Heq; subst. split; [|constructor].
        apply put_slot_state_shares; [|exact Hst].
        apply record_commit_shares; [inversion Hmsg; assumption|known_slot].
      }
      intros Heq Hst Hmsg _. inversion Heq; subst. split; [|constructor].
      apply buffer_message_shares; assumption.
    }
    {
      destruct (bool_decide _); [destruct (active_participating s st)|];
        intros Heq Hst Hmsg _.
      { eapply process_certificate_shares; [exact Heq|exact Hmsg|].
        apply remember_certificate_shares; assumption. }
      { inversion Heq; subst. split; [|constructor].
        apply remember_certificate_shares; assumption. }
      inversion Heq; subst; split; auto.
    }
    {
      destruct (bool_decide _); intros Heq Hst Hmsg _.
      { eapply phase_step_shares; [exact Heq|].
        apply put_slot_state_shares; [known_slot|exact Hst]. }
      inversion Heq; subst. split; [|constructor].
      apply buffer_message_shares; assumption.
    }
    {
      destruct (bool_decide _).
      {
        destruct (try_fallback_commit_certificate _ _ _ _ _ _ _) as [cert|] eqn:Hcert.
        {
          destruct (fallback_commit_certificate_valid _ _ _ _ _ _ _).
          {
            intros Heq Hst Hmsg _.
            assert (Hslot : Forall P (slot_state_shares
              (record_fallback_commit_vote vote
                (get_slot_state (fallback_commit_vote_slot vote) st)))).
            { apply record_fallback_commit_shares; [inversion Hmsg; assumption|known_slot]. }
            assert (Hcertshares : Forall P (List.map fallback_commit_vote_share cert)).
            { eapply fallback_certificate_copies_shares; [exact Hcert|].
              unfold slot_state_shares in Hslot. rewrite !Forall_app in Hslot.
              tauto. }
            eapply process_certificate_shares; [exact Heq|exact Hcertshares|].
            apply remember_certificate_shares; [exact Hcertshares|].
            apply put_slot_state_shares; assumption.
          }
          intros Heq Hst Hmsg _. inversion Heq; subst. split; [|constructor].
          apply put_slot_state_shares; [|exact Hst].
          apply record_fallback_commit_shares; [inversion Hmsg; assumption|known_slot].
        }
        intros Heq Hst Hmsg _. inversion Heq; subst. split; [|constructor].
        apply put_slot_state_shares; [|exact Hst].
        apply record_fallback_commit_shares; [inversion Hmsg; assumption|known_slot].
      }
      intros Heq Hst Hmsg _. inversion Heq; subst. split; [|constructor].
      apply buffer_message_shares; assumption.
    }
    {
      destruct (bool_decide _); [destruct (active_participating s st)|];
        intros Heq Hst Hmsg _.
      { eapply process_certificate_shares; [exact Heq|exact Hmsg|].
        apply remember_certificate_shares; assumption. }
      { inversion Heq; subst. split; [|constructor].
        apply remember_certificate_shares; assumption. }
      inversion Heq; subst; split; auto.
    }
    {
      destruct (bool_decide _); [destruct (active_participating _ st)|];
        intros Heq Hst Hmsg _.
      { eapply process_certificate_shares; [exact Heq|exact Hmsg|].
        apply remember_certificate_shares; [exact Hmsg|].
        apply put_slot_state_shares; [known_slot|exact Hst]. }
      { inversion Heq; subst. split; [|constructor].
        apply remember_certificate_shares; [exact Hmsg|].
        apply put_slot_state_shares; [known_slot|exact Hst]. }
      inversion Heq; subst; split; auto.
    }
    { intros Heq Hst _ _. inversion Heq; subst; split; auto. }
    intros Heq Hst _ _. inversion Heq; subst; split; auto.
  Qed.

  Lemma honest_net_handler_shares now me src msg
      (st st' : StateT) (outputs : list OutputT)
      (sent : list (Validator * MessageT)) :
    honest_net_handler validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root sign_entry
      sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock try_fast_commit_certificate
      try_fallback_metablock now me src msg st = (outputs, st', sent) ->
    Forall P (local_state_shares st) ->
    Forall P (mcp_message_shares msg) ->
    (forall item, In item sent -> Forall P (direct_message_shares (snd item))) ->
    Forall P (local_state_shares st') /\
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent.
  Proof.
    unfold honest_net_handler. intros Hcall Hst Hmsg Hdirect.
    eapply honest_protocol_message_handler_shares; eauto.
    destruct msg; try exact Hmsg.
    destruct replay_message; exact Hmsg.
  Qed.

  Local Lemma open_state_shares s (st : StateT) :
    Forall P (local_state_shares st) ->
    Forall P (local_state_shares (open_slot_and_skip_lower s st)).
  Proof.
    unfold open_slot_and_skip_lower, mark_skipped_many.
    change (Forall P (local_state_shares st) ->
      Forall P (local_state_shares (add_open_slot s st))).
    unfold add_open_slot. destruct (slot_opened s st); intro Hst.
    { exact Hst. }
    change (Forall P (local_state_shares
      (put_slot_state s (get_slot_state s st) st))).
    apply put_slot_state_shares; [known_slot|exact Hst].
  Qed.

  Lemma honest_open_slot_handler_shares me s
      (st st' : StateT) (outputs : list OutputT)
      (sent : list (Validator * MessageT)) :
    honest_open_slot_handler validators recover_proposals fast_certificate_shares sign_fallback_entry
      sign_commit_entries valid_commit_vote valid_fast_commit_certificate
      me s st = (outputs, st', sent) ->
    Forall P (local_state_shares st) ->
    Forall P (local_state_shares st') /\
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent.
  Proof.
    unfold honest_open_slot_handler.
    destruct (slot_opened s st || slot_resolved s st).
    { intros Heq Hst. inversion Heq; subst; split; auto. }
    destruct (ready_finalization_certificate_for _ _ _ _ _ _ _ _) as [cert|] eqn:Hcert.
    {
      destruct (retained_finalization_certificate_valid _ _ _ _ _ _).
      {
        destruct (retained_finalization_recovery_ready _ _ _ _ _ _ _).
        {
          destruct (finalize_retained_certificate _ _ _ _ _)
            as [[outs1 local1] sent1] eqn:Hfinalize.
          intros Heq Hst. inversion Heq; subst; clear Heq.
          assert (Hopen := open_state_shares s st Hst).
          eapply finalize_certificate_shares; [exact Hfinalize| |exact Hopen].
          eapply ready_certificate_shares; [exact Hcert|].
          unfold local_state_shares in Hopen.
          rewrite Forall_app in Hopen. apply share_Forall_flat_map. tauto.
        }
        intros Heq Hst. inversion Heq; subst; clear Heq.
        assert (Hopen := open_state_shares s st Hst).
        split; [exact Hopen|]. apply Forall_app. split.
        {
          apply broadcast_shares.
          assert (Hshares : Forall P (retained_certificate_shares cert)).
          { eapply ready_certificate_shares; [exact Hcert|].
            unfold local_state_shares in Hopen.
            rewrite Forall_app in Hopen. apply share_Forall_flat_map. tauto. }
          destruct cert; exact Hshares.
        }
        apply buffered_replay_shares. apply get_slot_state_shares. exact Hopen.
      }
      intros Heq Hst. inversion Heq; subst.
      split; [apply open_state_shares; exact Hst|].
      apply buffered_replay_shares. apply get_slot_state_shares.
      apply open_state_shares; exact Hst.
    }
    intros Heq Hst. inversion Heq; subst.
    split; [apply open_state_shares; exact Hst|].
    apply buffered_replay_shares. apply get_slot_state_shares.
    apply open_state_shares; exact Hst.
  Qed.

  Lemma honest_input_handler_shares me inp
      (st st' : StateT) (outputs : list OutputT)
      (sent : list (Validator * MessageT)) :
    honest_input_handler validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries valid_commit_vote
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      me inp st = (outputs, st', sent) ->
    Forall P (local_state_shares st) ->
    (forall item, In item sent -> Forall P (direct_message_shares (snd item))) ->
    Forall P (local_state_shares st') /\
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent.
  Proof.
    destruct inp as [proposal|s|s mb cert]; cbn [honest_input_handler].
    {
      unfold add_pending_proposal, set_pending_proposals.
      repeat match goal with |- context [if ?b then _ else _] => destruct b end;
        intros Heq Hst _; inversion Heq; subst; split; auto.
    }
    { intros Heq Hst _. eapply honest_open_slot_handler_shares; eauto. }
    destruct (bool_decide _).
    {
      destruct (try_emit_pending_fallback_commit _ _ _ _ _ _ _)
        as [slot1 sent1] eqn:Hpending.
      cbn [fst snd]. intros Heq Hst Hdirect. inversion Heq; subst; clear Heq.
      assert (Hslot : Forall P (slot_state_shares
        (set_pending_mvba_decision mb (get_slot_state s st)))).
      { rewrite set_pending_shares. known_slot. }
      destruct (pending_commit_shares _ _ _ Hpending Hslot Hdirect) as [Hs Hsent].
      split; [apply put_slot_state_shares; assumption|exact Hsent].
    }
    intros Heq Hst _. inversion Heq; subst; split; auto.
  Qed.

  Variable network_delta : nat.
  Variable proposal_root : @Proposal Validator Payload -> Root.
  Variable proposal_chunk : @Proposal Validator Payload -> Validator -> Chunk.
  Variable proposal_merkle_proof :
    @Proposal Validator Payload -> Validator -> MerkleProof.
  Variable sign_proposal_root : Validator -> SlotT -> Root -> Sig.

  Local Lemma dissemination_shares proposal :
    Forall (fun item => Forall P (mcp_message_shares (snd item)))
      (dissemination_messages (Share:=Share) (FastCommitCert:=FastCertT)
        (MvbaCert:=MvbaCert) validators proposal_root proposal_chunk
        proposal_merkle_proof sign_proposal_root proposal).
  Proof.
    unfold dissemination_messages. apply Forall_forall.
    intros item Hin. apply in_map_iff in Hin as [dst [<- _]]. constructor.
  Qed.

  Local Lemma partition_proposal_shares me now s (st : StateT) pending remaining sent :
    partition_slot_start_proposals (MvbaCert:=MvbaCert)
      validators network_delta proposal_root proposal_chunk
      proposal_merkle_proof sign_proposal_root me now s st pending =
      (remaining, sent) ->
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent.
  Proof.
    revert remaining sent. induction pending as [|proposal rest IH];
      intros remaining sent; simpl.
    { intro Heq. inversion Heq; subst; constructor. }
    destruct (partition_slot_start_proposals _ _ _ _ _ _ _ _ _ _ _)
      as [remaining1 sent1] eqn:Hrest.
    pose proof (IH _ _ eq_refl) as Hsent.
    repeat match goal with |- context [if ?b then _ else _] => destruct b end;
      intro Heq; inversion Heq; subst; try exact Hsent.
    apply Forall_app. split; [apply dissemination_shares|exact Hsent].
  Qed.

  Lemma honest_timer_handler_shares now me tm
      (st st' : StateT) (outputs : list OutputT)
      (sent : list (Validator * MessageT)) commands :
    honest_timer_handler validators network_delta phase_gap
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      valid_fast_metablock valid_mvba_input try_fallback_metablock
      now me tm st = (outputs, st', sent, commands) ->
    Forall P (local_state_shares st) ->
    Forall P (local_state_shares st') /\
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent.
  Proof.
    destruct tm as [s|s|s|s];
      cbn [honest_timer_handler slot_phase_timer_step].
    {
      unfold slot_start_timer_step.
      destruct (partition_slot_start_proposals _ _ _ _ _ _ _ _ _ _ _)
        as [remaining sent1] eqn:Hpartition.
      intros Heq Hst. inversion Heq; subst; clear Heq.
      split; [exact Hst|]. eapply partition_proposal_shares; exact Hpartition.
    }
    all: destruct (slot_phase_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      as [[outs1 local1] sent1] eqn:Hphase;
      intros Heq Hst; inversion Heq; subst; clear Heq;
      eapply phase_step_shares; eauto.
  Qed.

  Variable clock_epsilon : nat.
  Variable conductor_config : @mcp_conductor_acs_protocol.AcsConductorConfig Validator.
  Variable acs_decision_delay : nat.
  Let CadenceMessageT :=
    @CadenceMessage Validator Root Chunk MerkleProof Share Sig FastCertT MvbaCert.
  Let CadenceStateT :=
    @CadenceLocalState Validator Payload Root Chunk MerkleProof Share Sig FastCertT.
  Let CadenceOutputT := @CadenceOutput Validator Payload Root Sig.

  Local Lemma wrapped_chorus_shares (sent : list (Validator * MessageT)) :
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent ->
    Forall (fun item => Forall P (cadence_message_shares (snd item)))
      (wrap_mcp_sent sent).
  Proof.
    intro H. induction H; simpl; constructor; assumption.
  Qed.

  Local Lemma wrapped_acs_shares sent :
    Forall (fun item : Validator * CadenceMessageT =>
      Forall P (cadence_message_shares (snd item))) (wrap_acs_sent sent).
  Proof. induction sent; simpl; repeat constructor; assumption. Qed.

  Local Lemma routed_conductor_shares me now outputs conductor acs :
    Forall (fun item => Forall P (cadence_message_shares (snd item)))
      (cr_sent (@cadence_route_conductor_outputs
        Validator Payload Root Chunk MerkleProof Share Sig FastCertT MvbaCert _
        validators conductor_config acs_decision_delay me now outputs conductor acs)).
  Proof.
    revert conductor acs. induction outputs as [|out rest IH]; intros conductor acs;
      cbn [cadence_route_conductor_outputs cr_sent].
    { constructor. }
    destruct out as [s deadline|window first]; cbn [cr_sent].
    { apply IH. }
    destruct (cadence_acs_handle_input _ _ _ _) as [[outs1 acs1] sent1].
    destruct (cadence_feed_acs_decisions _ _ _ _) as [[outs2 conductor1] commands].
    simpl. apply Forall_app. split; [apply wrapped_acs_shares|apply IH].
  Qed.

  Local Lemma routed_completions_shares me now outputs conductor acs :
    Forall (fun item => Forall P (cadence_message_shares (snd item)))
      (cr_sent (@cadence_feed_chorus_completions
        Validator Payload Root Chunk MerkleProof Share Sig FastCertT MvbaCert _
        validators conductor_config acs_decision_delay me now outputs conductor acs)).
  Proof.
    revert conductor acs. induction outputs as [|out rest IH]; intros conductor acs;
      cbn [cadence_feed_chorus_completions cr_sent].
    { constructor. }
    destruct out; try apply IH.
    destruct (mcp_conductor_acs_protocol.acs_conductor_handle_input _ _ _)
      as [outs1 conductor1].
    simpl. apply Forall_app. split; [apply routed_conductor_shares|apply IH].
  Qed.

  Local Lemma finish_chorus_shares me now outs (chorus : StateT) conductor acs
      outputs (st' : CadenceStateT) (sent : list (Validator * CadenceMessageT)) commands :
    cadence_finish_chorus_step validators conductor_config acs_decision_delay
      me now outs chorus conductor acs = (outputs, st', sent, commands) ->
    cls_chorus st' = chorus /\
    Forall (fun item => Forall P (cadence_message_shares (snd item))) sent.
  Proof.
    unfold cadence_finish_chorus_step.
    intro Heq. inversion Heq; subst; clear Heq. split; [reflexivity|].
    apply routed_completions_shares.
  Qed.

  Local Lemma finish_acs_chorus now outs (chorus : StateT) conductor acs
      outputs (st' : CadenceStateT) commands :
    cadence_finish_acs_step conductor_config now outs chorus conductor acs =
      (outputs, st', commands) ->
    cls_chorus st' = chorus.
  Proof.
    unfold cadence_finish_acs_step.
    destruct (cadence_feed_acs_decisions _ _ _ _) as [[outs1 conductor1] cmds].
    intro Heq. inversion Heq; reflexivity.
  Qed.

  Lemma cadence_honest_net_handler_shares now me src msg
      (st st' : CadenceStateT) (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_net_handler validators phase_gap
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root sign_entry
      sign_fallback_entry sign_fallback_slot sign_commit_entries
      valid_chunk_message valid_vote_message valid_fast_metablock
      valid_commit_vote valid_fast_commit_certificate valid_fallback_vote
      valid_mvba_input try_fast_metablock try_fast_commit_certificate
      try_fallback_metablock conductor_config acs_decision_delay
      now me src msg st = (outputs, st', sent) ->
    Forall P (local_state_shares (cls_chorus st)) ->
    Forall P (cadence_message_shares msg) ->
    (forall dst msg, In (dst, CMsgChorus msg) sent ->
      Forall P (direct_message_shares msg)) ->
    Forall P (local_state_shares (cls_chorus st')) /\
    Forall (fun item => Forall P (cadence_message_shares (snd item))) sent.
  Proof.
    unfold cadence_honest_net_handler.
    destruct msg as [msg|msg]; cbn [cadence_honest_net_handler_full].
    {
      destruct (honest_net_handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
        as [[outs1 chorus1] sent1] eqn:Hnet.
      destruct (cadence_finish_chorus_step _ _ _ _ _ _ _ _ _)
        as [[[outs2 local2] sent2] commands] eqn:Hfinish.
      intros Heq Hst Hmsg Hdirect. inversion Heq; subst; clear Heq.
      assert (Hdir : forall item, In item sent1 ->
        Forall P (direct_message_shares (snd item))).
      { intros [dst msg0] Hin. eapply Hdirect.
        apply in_or_app; left. unfold wrap_mcp_sent. apply in_map_iff.
        exists (dst, msg0). split; [reflexivity|exact Hin]. }
      destruct (honest_net_handler_shares _ _ _ _ _ Hnet Hst Hmsg Hdir)
        as [Hs Hsent].
      destruct (finish_chorus_shares Hfinish) as [Hchorus Hsent2].
      split; [rewrite Hchorus; exact Hs|].
      apply Forall_app. split; [apply wrapped_chorus_shares; exact Hsent|exact Hsent2].
    }
    destruct (cadence_acs_handle_message _ _ _ _ _) as [[outs1 acs1] sent1].
    destruct (cadence_finish_acs_step _ _ _ _ _ _)
      as [[outs2 local2] commands] eqn:Hfinish.
    intros Heq Hst _ _. inversion Heq; subst; clear Heq.
    split; [rewrite (finish_acs_chorus _ _ _ _ _ Hfinish); exact Hst|].
    apply wrapped_acs_shares.
  Qed.

  Lemma cadence_honest_input_handler_shares me inp
      (st st' : CadenceStateT) (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) :
    cadence_honest_input_handler validators decrypt_share recover_proposals fast_certificate_shares
      sign_fallback_entry sign_commit_entries valid_commit_vote
      valid_fast_commit_certificate valid_mvba_input valid_mvba_certificate
      conductor_config acs_decision_delay me inp st = (outputs, st', sent) ->
    Forall P (local_state_shares (cls_chorus st)) ->
    (forall dst msg, In (dst, CMsgChorus msg) sent ->
      Forall P (direct_message_shares msg)) ->
    Forall P (local_state_shares (cls_chorus st')) /\
    Forall (fun item => Forall P (cadence_message_shares (snd item))) sent.
  Proof.
    destruct inp as [proposal|now s mb cert]; cbn [cadence_honest_input_handler].
    {
      destruct (honest_input_handler _ _ _ _ _ _ _ _ _ _ _ _)
        as [[outs1 chorus1] sent1] eqn:Hinput.
      intros Heq Hst Hdirect. inversion Heq; subst; clear Heq.
      assert (Hdir : forall item, In item sent1 ->
        Forall P (direct_message_shares (snd item))).
      { intros [dst msg] Hin. eapply Hdirect.
        unfold wrap_mcp_sent. apply in_map_iff.
        exists (dst, msg). split; [reflexivity|exact Hin]. }
      destruct (honest_input_handler_shares _ _ _ Hinput Hst Hdir) as [Hs Hsent].
      split; [exact Hs|apply wrapped_chorus_shares; exact Hsent].
    }
    destruct (honest_input_handler _ _ _ _ _ _ _ _ _ _ _ _)
      as [[outs1 chorus1] sent1] eqn:Hinput.
    destruct (cadence_finish_chorus_step _ _ _ _ _ _ _ _ _)
      as [[[outs2 local2] sent2] commands] eqn:Hfinish.
    intros Heq Hst Hdirect. inversion Heq; subst; clear Heq.
    assert (Hdir : forall item, In item sent1 ->
      Forall P (direct_message_shares (snd item))).
    { intros [dst msg] Hin. eapply Hdirect.
      apply in_or_app; left. unfold wrap_mcp_sent. apply in_map_iff.
      exists (dst, msg). split; [reflexivity|exact Hin]. }
    destruct (honest_input_handler_shares _ _ _ Hinput Hst Hdir) as [Hs Hsent].
    destruct (finish_chorus_shares Hfinish) as [Hchorus Hsent2].
    split; [rewrite Hchorus; exact Hs|].
    apply Forall_app. split; [apply wrapped_chorus_shares; exact Hsent|exact Hsent2].
  Qed.

  Local Lemma open_chorus_shares me s
      (st st' : StateT) (outputs : list OutputT)
      (sent : list (Validator * MessageT)) commands :
    cadence_open_chorus_slot validators network_delta phase_gap clock_epsilon
      recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate me s st =
      (outputs, st', sent, commands) ->
    Forall P (local_state_shares st) ->
    Forall P (local_state_shares st') /\
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent.
  Proof.
    unfold cadence_open_chorus_slot.
    destruct (slot_opened s st || slot_resolved s st).
    { intros Heq Hst. inversion Heq; subst; split; auto. }
    destruct (honest_open_slot_handler _ _ _ _ _ _ _ _ _)
      as [[outs1 local1] sent1] eqn:Hopen.
    intros Heq Hst. inversion Heq; subst; clear Heq.
    eapply honest_open_slot_handler_shares; eauto.
  Qed.

  Local Lemma open_prefix_shares me target scheduled
      (st st' : StateT) (outputs : list OutputT)
      (sent : list (Validator * MessageT)) commands :
    cadence_open_scheduled_prefix validators network_delta phase_gap clock_epsilon
      recover_proposals fast_certificate_shares sign_fallback_entry sign_commit_entries
      valid_commit_vote valid_fast_commit_certificate conductor_config
      me target scheduled st = (outputs, st', sent, commands) ->
    Forall P (local_state_shares st) ->
    Forall P (local_state_shares st') /\
    Forall (fun item => Forall P (mcp_message_shares (snd item))) sent.
  Proof.
    revert st st' outputs sent commands.
    induction scheduled as [|slot rest IH]; intros st st' outputs sent commands;
      cbn [cadence_open_scheduled_prefix].
    { intros Heq Hst. inversion Heq; subst; split; auto. }
    destruct (bool_decide (slot <= target)).
    {
      destruct (cadence_open_chorus_slot _ _ _ _ _ _ _ _ _ _ _ _)
        as [[[out1 st1] sent1] commands1] eqn:Hopen.
      destruct (cadence_open_scheduled_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _)
        as [[[out2 st2] sent2] commands2] eqn:Hrest.
      intros Heq Hst. inversion Heq; subst; clear Heq.
      destruct (open_chorus_shares _ _ _ Hopen Hst) as [Hs1 Hsent1].
      destruct (IH _ _ _ _ _ Hrest Hs1) as [Hs2 Hsent2].
      split; [exact Hs2|apply Forall_app; split; assumption].
    }
    destruct (cadence_open_scheduled_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      as [[[out2 st2] sent2] commands2] eqn:Hrest.
    intros Heq Hst. inversion Heq; subst; clear Heq.
    eapply IH; eauto.
  Qed.

  Lemma cadence_honest_startup_handler_shares me
      (st st' : CadenceStateT) (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) commands :
    cadence_honest_startup_handler validators conductor_config acs_decision_delay
      me st = (outputs, st', sent, commands) ->
    Forall P (local_state_shares (cls_chorus st)) ->
    Forall P (local_state_shares (cls_chorus st')) /\
    Forall (fun item => Forall P (cadence_message_shares (snd item))) sent.
  Proof.
    unfold cadence_honest_startup_handler.
    destruct (mcp_conductor_acs_protocol.acs_conductor_startup _ _)
      as [outs1 conductor1].
    intros Heq Hst. inversion Heq; subst; clear Heq.
    split; [exact Hst|apply routed_conductor_shares].
  Qed.

  Lemma cadence_honest_timer_handler_shares now me tm
      (st st' : CadenceStateT) (outputs : list CadenceOutputT)
      (sent : list (Validator * CadenceMessageT)) commands :
    cadence_honest_timer_handler validators network_delta phase_gap clock_epsilon
      proposal_root proposal_chunk proposal_merkle_proof
      fallback_reencoded_chunk fallback_reencoded_merkle_proof
      decrypt_share recover_proposals fast_certificate_shares fallback_decoded_root
      sign_proposal_root sign_entry sign_fallback_entry sign_fallback_slot
      sign_commit_entries valid_fast_metablock valid_commit_vote
      valid_fast_commit_certificate valid_mvba_input try_fallback_metablock
      conductor_config acs_decision_delay
      now me tm st = (outputs, st', sent, commands) ->
    Forall P (local_state_shares (cls_chorus st)) ->
    Forall P (local_state_shares (cls_chorus st')) /\
    Forall (fun item => Forall P (cadence_message_shares (snd item))) sent.
  Proof.
    destruct tm as [tm|s|window]; cbn [cadence_honest_timer_handler].
    {
      destruct (honest_timer_handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
        as [[[out1 chorus1] sent1] commands1] eqn:Htimer.
      destruct (cadence_finish_chorus_step _ _ _ _ _ _ _ _ _)
        as [[[out2 local2] sent2] commands2] eqn:Hfinish.
      intros Heq Hst. inversion Heq; subst; clear Heq.
      destruct (honest_timer_handler_shares _ _ _ _ Htimer Hst) as [Hs Hsent].
      destruct (finish_chorus_shares Hfinish) as [Hchorus Hsent2].
      split; [rewrite Hchorus; exact Hs|].
      apply Forall_app. split; [apply wrapped_chorus_shares; exact Hsent|exact Hsent2].
    }
    {
      destruct (cadence_open_scheduled_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _)
        as [[[out1 chorus1] sent1] commands1] eqn:Hopen.
      destruct (cadence_finish_chorus_step _ _ _ _ _ _ _ _ _)
        as [[[out2 local2] sent2] commands2] eqn:Hfinish.
      intros Heq Hst. inversion Heq; subst; clear Heq.
      destruct (open_prefix_shares _ _ _ _ Hopen Hst) as [Hs Hsent].
      destruct (finish_chorus_shares Hfinish) as [Hchorus Hsent2].
      split; [rewrite Hchorus; exact Hs|].
      apply Forall_app. split; [apply wrapped_chorus_shares; exact Hsent|exact Hsent2].
    }
    destruct (cadence_acs_handle_decide_timer _ _ _) as [outs1 acs1].
    destruct (cadence_finish_acs_step _ _ _ _ _ _)
      as [[outs2 local2] commands1] eqn:Hfinish.
    intros Heq Hst. inversion Heq; subst; clear Heq.
    split; [rewrite (finish_acs_chorus _ _ _ _ _ Hfinish); exact Hst|constructor].
  Qed.

End HonestShareSupport.

(** An induction rule for information support. The premises are local handler
    lemmas, not network or cryptographic assumptions. *)
Section TimedSupport.
  Import timed_nw_semantics.
  Context {params : TimedParams}.
  #[local] Existing Instance timed_protocol_params.
  #[local] Existing Instance timed_environment_params.
  Variable state_known : name -> NodeState -> Prop.
  Variable message_known : msg -> Prop.
  Variable release_allowed : name -> msg -> Prop.

  Local Lemma tag_packets_support now next me sent packets next' (R : name -> msg -> Prop) :
    tag_packets_from now next me sent = (packets, next') ->
    (Forall (fun p => R (tp_sender p) (tp_body p)) packets <->
      Forall (fun item => R me (snd item)) sent).
  Proof.
    revert next packets next'. induction sent as [|[dst body] rest IH];
      intros next packets next'; cbn [tag_packets_from].
    { intro Heq. inversion Heq; subst. split; intros; constructor. }
    destruct (tag_packets_from now (S next) me rest) as [ps n] eqn:Hrest.
    intro Heq. inversion Heq; subst; clear Heq.
    rewrite !Forall_cons_iff. cbn [tp_sender tp_body snd].
    rewrite (IH _ _ _ Hrest). reflexivity.
  Qed.

  Definition timed_state_support (net : timed_network) : Prop :=
    (forall v, state_known v (tn_state net v)) /\
    Forall (fun p => message_known (tp_body p)) (tn_packets net).

  Hypothesis net_support :
    forall now me src msg st outputs st' sent,
      net_handlers now me src msg st = (outputs, st', sent) ->
      state_known me st -> message_known msg ->
      Forall (fun item => release_allowed me (snd item)) sent ->
      state_known me st' /\
      Forall (fun item => message_known (snd item)) sent.
  Hypothesis input_support :
    forall me inp st outputs st' sent,
      input_handlers me inp st = (outputs, st', sent) ->
      state_known me st ->
      Forall (fun item => release_allowed me (snd item)) sent ->
      state_known me st' /\
      Forall (fun item => message_known (snd item)) sent.
  Hypothesis startup_support :
    forall me st outputs st' sent commands,
      startup_handler me st = (outputs, st', sent, commands) ->
      state_known me st ->
      Forall (fun item => release_allowed me (snd item)) sent ->
      state_known me st' /\
      Forall (fun item => message_known (snd item)) sent.
  Hypothesis timer_support :
    forall now me timer st outputs st' sent commands,
      handle_timer now me timer st = (outputs, st', sent, commands) ->
      state_known me st ->
      Forall (fun item => release_allowed me (snd item)) sent ->
      state_known me st' /\
      Forall (fun item => message_known (snd item)) sent.

  Local Lemma support_update state me st :
    (forall v, state_known v (state v)) -> state_known me st ->
    forall v, state_known v (update_node_state state me st v).
  Proof.
    intros Hstate Hst v.
    destruct (name_eq_dec me v) as [Heq|Hneq].
    { subst. rewrite update_node_state_eq. exact Hst. }
    rewrite update_node_state_neq; auto.
  Qed.

  Lemma timed_step_support net net' ev :
    timed_step net net' ev ->
    timed_state_support net ->
    Forall (fun p => release_allowed (tp_sender p) (tp_body p))
      (event_sent_packets ev) ->
    timed_state_support net' /\
    Forall (fun p => message_known (tp_body p)) (event_sent_packets ev).
  Proof.
    intros Hstep [Hstate Hpackets] Hrelease.
    inversion Hstep; subst; clear Hstep;
      unfold timed_state_support; autorewrite with timed_network_state.
    {
      assert (Hr : Forall (fun item => release_allowed (tp_dst p) (snd item)) sent).
      {
        eapply (proj1 (tag_packets_support _ _ _ _ release_allowed H3)).
        cbn [event_sent_packets] in Hrelease.
        destruct (net_timer_commands _ _ _ _ _); exact Hrelease.
      }
      assert (Hp : message_known (tp_body p)).
      { rewrite H0 in Hpackets. rewrite Forall_app in Hpackets.
        destruct Hpackets as [_ Hpackets]. inversion Hpackets; assumption. }
      destruct (@net_support _ _ _ _ _ _ _ _ H2 (Hstate _) Hp Hr) as [Hs Hsent].
      assert (Hnew : Forall (fun p => message_known (tp_body p)) new_packets).
      { eapply (proj2 (tag_packets_support _ _ _ _ (fun _ => message_known) H3)).
        exact Hsent. }
      split.
      {
        split; [cbn [tn_state]; apply support_update; assumption|].
        cbn [tn_packets]. apply Forall_app; split; [exact Hnew|].
        rewrite H0 in Hpackets. rewrite !Forall_app in *.
        destruct Hpackets as [Hpre Hpost]. inversion Hpost; auto.
      }
      cbn [event_sent_packets]. destruct (net_timer_commands _ _ _ _ _); exact Hnew.
    }
    {
      cbn [event_sent_packets] in Hrelease.
      pose proof (proj1 (tag_packets_support _ _ _ _ release_allowed H3) Hrelease) as Hr.
      destruct (@input_support _ _ _ _ _ _ H1 (Hstate _) Hr) as [Hs Hsent].
      assert (Hnew : Forall (fun p => message_known (tp_body p)) new_packets).
      { exact (proj2 (tag_packets_support _ _ _ _ (fun _ => message_known) H3) Hsent). }
      split; [split|exact Hnew].
      { cbn [tn_state]; apply support_update; assumption. }
      cbn [tn_packets]. apply Forall_app; split; assumption.
    }
    {
      cbn [event_sent_packets] in Hrelease.
      pose proof (proj1 (tag_packets_support _ _ _ _ release_allowed H3) Hrelease) as Hr.
      destruct (@input_support _ _ _ _ _ _ H1 (Hstate _) Hr) as [Hs Hsent].
      assert (Hnew : Forall (fun p => message_known (tp_body p)) new_packets).
      { exact (proj2 (tag_packets_support _ _ _ _ (fun _ => message_known) H3) Hsent). }
      split; [split|exact Hnew].
      { cbn [tn_state]; apply support_update; assumption. }
      cbn [tn_packets]. apply Forall_app; split; assumption.
    }
    {
      cbn [event_sent_packets] in Hrelease.
      pose proof (proj1 (tag_packets_support _ _ _ _ release_allowed H2) Hrelease) as Hr.
      destruct (@startup_support _ _ _ _ _ _ H1 (Hstate _) Hr) as [Hs Hsent].
      assert (Hnew : Forall (fun p => message_known (tp_body p)) new_packets).
      { exact (proj2 (tag_packets_support _ _ _ _ (fun _ => message_known) H2) Hsent). }
      split; [split|exact Hnew].
      { cbn [tn_state]; apply support_update; assumption. }
      cbn [tn_packets]. apply Forall_app; split; assumption.
    }
    {
      cbn [event_sent_packets] in Hrelease.
      pose proof (proj1 (tag_packets_support _ _ _ _ release_allowed H4) Hrelease) as Hr.
      destruct (@timer_support _ _ _ _ _ _ _ _ H3 (Hstate _) Hr) as [Hs Hsent].
      assert (Hnew : Forall (fun p => message_known (tp_body p)) new_packets).
      { exact (proj2 (tag_packets_support _ _ _ _ (fun _ => message_known) H4) Hsent). }
      split; [split|exact Hnew].
      { cbn [tn_state]; apply support_update; assumption. }
      cbn [tn_packets]. apply Forall_app; split; assumption.
    }
    {
      split; [split|constructor].
      { exact Hstate. }
      cbn [tn_packets]. rewrite H0 in Hpackets. rewrite Forall_app in *.
      destruct Hpackets as [Hpre Hpost]. inversion Hpost; auto.
    }
    split; [split; assumption|constructor].
  Qed.

  Lemma timed_execution_support net net' tr :
    timed_step_star net net' tr ->
    timed_state_support net ->
    Forall (fun ev => Forall (fun p =>
      release_allowed (tp_sender p) (tp_body p)) (event_sent_packets ev)) tr ->
    timed_state_support net' /\
    Forall (fun ev => Forall (fun p =>
      message_known (tp_body p)) (event_sent_packets ev)) tr.
  Proof.
    intro Hexec. induction Hexec; intros Hnet Hrelease.
    { split; [exact Hnet|constructor]. }
    inversion Hrelease as [|? ? Hev Htr]; subst.
    destruct (timed_step_support H Hnet Hev) as [Hnet2 HevKnown].
    destruct (IHHexec Hnet2 Htr) as [Hnet3 HtrKnown].
    split; [exact Hnet3|constructor; assumption].
  Qed.
End TimedSupport.
