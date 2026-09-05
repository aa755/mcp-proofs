(**
  Share-polymorphic Byzantine code and a representation-preserving compiler.

  The source sees abstract shares, persistent share memory, a colluding
  validators' slot-share oracle, and explicitly related read-only operations.
  Only the compiler sees the countable encoding.  This is an ideal capability
  interface, not a computational unguessability or protocol-release axiom.

  [cadence_compile_share_handlers_parametric] derives the existing legacy
  handler-parametricity contract from the share-polymorphic source contract.
  [cadence_compiled_share_initial_knowledge],
  [cadence_compiled_share_net_support], [cadence_compiled_share_input_support],
  [cadence_compiled_share_startup_support], and
  [cadence_compiled_share_timer_support] establish support for the actual
  decoded Byzantine memory and raw share fields in outgoing messages.
  [cadence_share_message_known_iff] connects the structural relation to unary
  share support without requiring valid surrounding messages or certificates.

  Most names in these HTML files are hyperlinks to their definitions.
*)

From Stdlib Require Import List.
From stdpp Require Import countable.
Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Require Import monad.proofs.consensus.mcp.mcp_parametricity.
Require Import monad.proofs.consensus.mcp.mcp_cadence_parametricity.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.
Set Implicit Arguments.
Set Default Goal Selector "!".

Definition CadenceShareByzantineData (Key Sig Share : Type) : Type :=
  nat * (list Key * (list Sig * list Share)).

Definition CadenceShareByzantineData_R
    {KeyA KeyB SigA SigB ShareA ShareB : Type}
    (Key_R : KeyA -> KeyB -> Prop) (Sig_R : SigA -> SigB -> Prop)
    (Share_R : ShareA -> ShareB -> Prop)
    (a : CadenceShareByzantineData KeyA SigA ShareA)
    (b : CadenceShareByzantineData KeyB SigB ShareB) : Prop :=
  fst a = fst b /\
  Forall2 Key_R (fst (snd a)) (fst (snd b)) /\
  Forall2 Sig_R (fst (snd (snd a))) (fst (snd (snd b))) /\
  Forall2 Share_R (snd (snd (snd a))) (snd (snd (snd b))).

Section ShareParametricity.
  Context {Validator Payload Root Chunk MerkleProof MvbaCert : Type}.

  Let SlotT := @Slot Validator.
  Let SigningPayloadT := @McpSigningPayload Validator Root.
  Let CommitT Share Sig := @CommitVoteRecord Validator Root Share Sig.
  Let FallbackCommitT Share Sig :=
    @FallbackCommitVoteRecord Validator Root Share Sig.
  Let RetainedT Share Sig :=
    @RetainedFinalizationCertificate Validator Root Share Sig
      (list (CommitT Share Sig)).
  Let BufferedT Share Sig :=
    @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig.
  Let MessageT Share Sig :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      (list (CommitT Share Sig)) MvbaCert.
  Let CadenceMessageT Share Sig :=
    @CadenceMessage Validator Root Chunk MerkleProof Share Sig
      (list (CommitT Share Sig)) MvbaCert.
  Let InputT Sig := @CadenceInput Validator Payload Root Sig MvbaCert.
  Let OutputT Sig := @CadenceOutput Validator Payload Root Sig.
  Let TimerT := @CadenceTimer Validator.

  Record CadenceShareCommit_R
      {ShareA ShareB SigA SigB}
      (Share_R : ShareA -> ShareB -> Prop) (Sig_R : SigA -> SigB -> Prop)
      (a : CommitT ShareA SigA) (b : CommitT ShareB SigB) : Prop := {
    share_commit_slot_R : commit_vote_slot a = commit_vote_slot b;
    share_commit_voter_R : commit_vote_voter a = commit_vote_voter b;
    share_commit_entries_R : commit_vote_entries a = commit_vote_entries b;
    share_commit_signature_R : Sig_R (commit_vote_signature a) (commit_vote_signature b);
    share_commit_share_R : Share_R (commit_vote_share a) (commit_vote_share b);
  }.

  Record CadenceShareFallbackCommit_R
      {ShareA ShareB SigA SigB}
      (Share_R : ShareA -> ShareB -> Prop) (Sig_R : SigA -> SigB -> Prop)
      (a : FallbackCommitT ShareA SigA)
      (b : FallbackCommitT ShareB SigB) : Prop := {
    share_fallback_slot_R : fallback_commit_vote_slot a = fallback_commit_vote_slot b;
    share_fallback_voter_R : fallback_commit_vote_voter a = fallback_commit_vote_voter b;
    share_fallback_entries_R : fallback_commit_vote_entries a = fallback_commit_vote_entries b;
    share_fallback_domain_R :
      Sig_R (fallback_commit_vote_domain_signature a) (fallback_commit_vote_domain_signature b);
    share_fallback_signature_R :
      Sig_R (fallback_commit_vote_entries_signature a) (fallback_commit_vote_entries_signature b);
    share_fallback_share_R :
      Share_R (fallback_commit_vote_share a) (fallback_commit_vote_share b);
  }.

  Inductive CadenceShareRetained_R
      {ShareA ShareB SigA SigB}
      (Share_R : ShareA -> ShareB -> Prop) (Sig_R : SigA -> SigB -> Prop)
      : RetainedT ShareA SigA -> RetainedT ShareB SigB -> Prop :=
  | ShareRetainedFast_R s entries certA certB :
      Forall2 (CadenceShareCommit_R Share_R Sig_R) certA certB ->
      CadenceShareRetained_R
        (RetainedFastCommitCertificate s entries certA)
        (RetainedFastCommitCertificate s entries certB)
  | ShareRetainedFallback_R s entries certA certB :
      Forall2 (CadenceShareFallbackCommit_R Share_R Sig_R) certA certB ->
      CadenceShareRetained_R
        (RetainedFallbackCommitCertificate s entries certA)
        (RetainedFallbackCommitCertificate s entries certB).

  Inductive CadenceShareBuffered_R
      {ShareA ShareB SigA SigB}
      (Share_R : ShareA -> ShareB -> Prop) (Sig_R : SigA -> SigB -> Prop)
      : BufferedT ShareA SigA -> BufferedT ShareB SigB -> Prop :=
  | ShareBufferedVote_R a b : VoteMessage_R Sig_R a b ->
      CadenceShareBuffered_R (BufferedVote a) (BufferedVote b)
  | ShareBufferedFast_R s a b : MetaBlock_R Sig_R a b ->
      CadenceShareBuffered_R (BufferedFastBlock s a) (BufferedFastBlock s b)
  | ShareBufferedCommit_R a b : CadenceShareCommit_R Share_R Sig_R a b ->
      CadenceShareBuffered_R (BufferedCommitVote a) (BufferedCommitVote b)
  | ShareBufferedFallbackVote_R a b : FallbackVoteMessage_R Sig_R a b ->
      CadenceShareBuffered_R (BufferedFallbackVote a) (BufferedFallbackVote b)
  | ShareBufferedFallbackCommit_R a b : CadenceShareFallbackCommit_R Share_R Sig_R a b ->
      CadenceShareBuffered_R
        (BufferedFallbackCommitVote a) (BufferedFallbackCommitVote b).

  (** No validity test occurs in these relations. Every wire field is covered. *)
  Inductive CadenceShareMcpMessage_R
      {ShareA ShareB SigA SigB}
      (Share_R : ShareA -> ShareB -> Prop) (Sig_R : SigA -> SigB -> Prop)
      : MessageT ShareA SigA -> MessageT ShareB SigB -> Prop :=
  | ShareChunk_R a b : ChunkMessage_R Sig_R a b ->
      CadenceShareMcpMessage_R (MMsgChunk a) (MMsgChunk b)
  | ShareVote_R a b : VoteMessage_R Sig_R a b ->
      CadenceShareMcpMessage_R (MMsgVote a) (MMsgVote b)
  | ShareFastBlock_R s a b : MetaBlock_R Sig_R a b ->
      CadenceShareMcpMessage_R (MMsgFastBlock s a) (MMsgFastBlock s b)
  | ShareCommit_R a b : CadenceShareCommit_R Share_R Sig_R a b ->
      CadenceShareMcpMessage_R (MMsgCommitVote a) (MMsgCommitVote b)
  | ShareFastQC_R s entries a b : Forall2 (CadenceShareCommit_R Share_R Sig_R) a b ->
      CadenceShareMcpMessage_R
        (MMsgFastCommitQC s entries a) (MMsgFastCommitQC s entries b)
  | ShareFallbackVote_R a b : FallbackVoteMessage_R Sig_R a b ->
      CadenceShareMcpMessage_R (MMsgFallbackVote a) (MMsgFallbackVote b)
  | ShareFallbackCommit_R a b : CadenceShareFallbackCommit_R Share_R Sig_R a b ->
      CadenceShareMcpMessage_R
        (MMsgFallbackCommitVote a) (MMsgFallbackCommitVote b)
  | ShareFallbackQC_R s entries a b : Forall2 (CadenceShareFallbackCommit_R Share_R Sig_R) a b ->
      CadenceShareMcpMessage_R
        (MMsgFallbackCommitQC s entries a) (MMsgFallbackCommitQC s entries b)
  | ShareRecovery_R certA certB chunksA chunksB :
      CadenceShareRetained_R Share_R Sig_R certA certB ->
      Forall2 (ChunkMessage_R Sig_R) chunksA chunksB ->
      CadenceShareMcpMessage_R
        (MMsgRecoveryBundle certA chunksA) (MMsgRecoveryBundle certB chunksB)
  | ShareMvbaCommit_R s a b cert : MetaBlock_R Sig_R a b ->
      CadenceShareMcpMessage_R (MMsgCommit s a cert) (MMsgCommit s b cert)
  | ShareReplay_R src a b : CadenceShareBuffered_R Share_R Sig_R a b ->
      CadenceShareMcpMessage_R
        (MMsgBufferedReplay src a) (MMsgBufferedReplay src b).

  Inductive CadenceShareMessage_R
      {ShareA ShareB SigA SigB}
      (Share_R : ShareA -> ShareB -> Prop) (Sig_R : SigA -> SigB -> Prop)
      : CadenceMessageT ShareA SigA -> CadenceMessageT ShareB SigB -> Prop :=
  | ShareChorus_R a b : CadenceShareMcpMessage_R Share_R Sig_R a b ->
      CadenceShareMessage_R (CMsgChorus a) (CMsgChorus b)
  | ShareAcs_R msg :
      CadenceShareMessage_R (CMsgAcs msg) (CMsgAcs msg).

  Definition CadenceShareSent_R
      {ShareA ShareB SigA SigB}
      (Share_R : ShareA -> ShareB -> Prop) (Sig_R : SigA -> SigB -> Prop)
      (a : Validator * CadenceMessageT ShareA SigA)
      (b : Validator * CadenceMessageT ShareB SigB) : Prop :=
    fst a = fst b /\ CadenceShareMessage_R Share_R Sig_R (snd a) (snd b).

  (** The oracle returns all colluding validators' shares at the requested
      slot. Its implementation, not this interface, determines that list.
      Read-only queries have a public numeric operation tag and result. *)
  Record CadenceShareOps (Share : Type) : Type := {
    cadence_corrupt_shares : SlotT -> list Share;
    cadence_share_equal : Share -> Share -> bool;
    cadence_share_read : nat -> list Share -> nat;
  }.

  Record CadenceShareOps_R {ShareA ShareB}
      (Share_R : ShareA -> ShareB -> Prop)
      (a : CadenceShareOps ShareA) (b : CadenceShareOps ShareB) : Prop := {
    share_oracle_R : forall s,
      Forall2 Share_R (cadence_corrupt_shares a s) (cadence_corrupt_shares b s);
    share_equal_R : forall xA xB yA yB,
      Share_R xA xB -> Share_R yA yB ->
      cadence_share_equal a xA yA = cadence_share_equal b xB yB;
    share_read_R : forall op xsA xsB,
      Forall2 Share_R xsA xsB ->
      cadence_share_read a op xsA = cadence_share_read b op xsB;
  }.

  Let ResultT Key Sig Share :=
    (list (OutputT Sig) * CadenceShareByzantineData Key Sig Share *
      list (Validator * CadenceMessageT Share Sig))%type.
  Let TimedResultT Key Sig Share :=
    (ResultT Key Sig Share * list (timer_command TimerT))%type.

  Definition CadenceShareResult_R
      {KeyA KeyB SigA SigB ShareA ShareB}
      (Key_R : KeyA -> KeyB -> Prop) (Sig_R : SigA -> SigB -> Prop)
      (Share_R : ShareA -> ShareB -> Prop)
      (a : ResultT KeyA SigA ShareA) (b : ResultT KeyB SigB ShareB) : Prop :=
    let '(outsA, stA, sentA) := a in
    let '(outsB, stB, sentB) := b in
    Forall2 (CadenceOutput_R Sig_R) outsA outsB /\
    CadenceShareByzantineData_R Key_R Sig_R Share_R stA stB /\
    Forall2 (CadenceShareSent_R Share_R Sig_R) sentA sentB.

  Definition CadenceShareTimedResult_R
      {KeyA KeyB SigA SigB ShareA ShareB}
      (Key_R : KeyA -> KeyB -> Prop) (Sig_R : SigA -> SigB -> Prop)
      (Share_R : ShareA -> ShareB -> Prop)
      (a : TimedResultT KeyA SigA ShareA) (b : TimedResultT KeyB SigB ShareB) : Prop :=
    CadenceShareResult_R Key_R Sig_R Share_R (fst a) (fst b) /\ snd a = snd b.

  Record CadenceShareByzantineHandlers : Type := {
    cadence_share_init : forall Share Key Sig,
      CadenceShareOps Share -> list Key -> Validator -> CadenceShareByzantineData Key Sig Share;
    cadence_share_net_handler : forall Share Key Sig,
      CadenceShareOps Share -> (Key -> SigningPayloadT -> Sig) ->
      LocalTime -> Validator -> Validator -> CadenceMessageT Share Sig ->
      CadenceShareByzantineData Key Sig Share -> ResultT Key Sig Share;
    cadence_share_input_handler : forall Share Key Sig,
      CadenceShareOps Share -> (Key -> SigningPayloadT -> Sig) ->
      Validator -> InputT Sig -> CadenceShareByzantineData Key Sig Share -> ResultT Key Sig Share;
    cadence_share_startup_handler : forall Share Key Sig,
      CadenceShareOps Share -> (Key -> SigningPayloadT -> Sig) ->
      Validator -> CadenceShareByzantineData Key Sig Share -> TimedResultT Key Sig Share;
    cadence_share_timer_handler : forall Share Key Sig,
      CadenceShareOps Share -> (Key -> SigningPayloadT -> Sig) ->
      LocalTime -> Validator -> TimerT ->
      CadenceShareByzantineData Key Sig Share -> TimedResultT Key Sig Share;
  }.

  Record CadenceShareHandlerRelParametricity
      (h : CadenceShareByzantineHandlers) : Prop := {
    cadence_share_init_R : forall ShareA ShareB KeyA KeyB SigA SigB
        (Share_R : ShareA -> ShareB -> Prop)
        (Key_R : KeyA -> KeyB -> Prop) (Sig_R : SigA -> SigB -> Prop)
        opsA opsB keysA keysB me,
      CadenceShareOps_R Share_R opsA opsB -> Forall2 Key_R keysA keysB ->
      CadenceShareByzantineData_R Key_R Sig_R Share_R
        (@cadence_share_init h ShareA KeyA SigA opsA keysA me)
        (@cadence_share_init h ShareB KeyB SigB opsB keysB me);
    cadence_share_net_R : forall ShareA ShareB KeyA KeyB SigA SigB
        (Share_R : ShareA -> ShareB -> Prop)
        (Key_R : KeyA -> KeyB -> Prop) (Sig_R : SigA -> SigB -> Prop)
        opsA opsB signA signB now me src msgA msgB stA stB,
      CadenceShareOps_R Share_R opsA opsB -> Sign_R Key_R Sig_R signA signB ->
      CadenceShareMessage_R Share_R Sig_R msgA msgB ->
      CadenceShareByzantineData_R Key_R Sig_R Share_R stA stB ->
      CadenceShareResult_R Key_R Sig_R Share_R
        (@cadence_share_net_handler h ShareA KeyA SigA opsA signA now me src msgA stA)
        (@cadence_share_net_handler h ShareB KeyB SigB opsB signB now me src msgB stB);
    cadence_share_input_R : forall ShareA ShareB KeyA KeyB SigA SigB
        (Share_R : ShareA -> ShareB -> Prop)
        (Key_R : KeyA -> KeyB -> Prop) (Sig_R : SigA -> SigB -> Prop)
        opsA opsB signA signB me inpA inpB stA stB,
      CadenceShareOps_R Share_R opsA opsB -> Sign_R Key_R Sig_R signA signB ->
      CadenceInput_R Sig_R inpA inpB ->
      CadenceShareByzantineData_R Key_R Sig_R Share_R stA stB ->
      CadenceShareResult_R Key_R Sig_R Share_R
        (@cadence_share_input_handler h ShareA KeyA SigA opsA signA me inpA stA)
        (@cadence_share_input_handler h ShareB KeyB SigB opsB signB me inpB stB);
    cadence_share_startup_R : forall ShareA ShareB KeyA KeyB SigA SigB
        (Share_R : ShareA -> ShareB -> Prop)
        (Key_R : KeyA -> KeyB -> Prop) (Sig_R : SigA -> SigB -> Prop)
        opsA opsB signA signB me stA stB,
      CadenceShareOps_R Share_R opsA opsB -> Sign_R Key_R Sig_R signA signB ->
      CadenceShareByzantineData_R Key_R Sig_R Share_R stA stB ->
      CadenceShareTimedResult_R Key_R Sig_R Share_R
        (@cadence_share_startup_handler h ShareA KeyA SigA opsA signA me stA)
        (@cadence_share_startup_handler h ShareB KeyB SigB opsB signB me stB);
    cadence_share_timer_R : forall ShareA ShareB KeyA KeyB SigA SigB
        (Share_R : ShareA -> ShareB -> Prop)
        (Key_R : KeyA -> KeyB -> Prop) (Sig_R : SigA -> SigB -> Prop)
        opsA opsB signA signB now me tm stA stB,
      CadenceShareOps_R Share_R opsA opsB -> Sign_R Key_R Sig_R signA signB ->
      CadenceShareByzantineData_R Key_R Sig_R Share_R stA stB ->
      CadenceShareTimedResult_R Key_R Sig_R Share_R
        (@cadence_share_timer_handler h ShareA KeyA SigA opsA signA now me tm stA)
        (@cadence_share_timer_handler h ShareB KeyB SigB opsB signB now me tm stB);
  }.
  Lemma cadence_share_forall2_impl {A B} (R S : A -> B -> Prop) xs ys :
    (forall x y, R x y -> S x y) -> Forall2 R xs ys -> Forall2 S xs ys.
  Proof.
    intros Himp Hrel. induction Hrel; constructor; auto.
  Qed.

  Lemma cadence_share_forall2_eq {A} (xs ys : list A) :
    Forall2 eq xs ys -> xs = ys.
  Proof.
    induction 1; congruence.
  Qed.

  Lemma cadence_share_forall2_refl {A} (xs : list A) : Forall2 eq xs xs.
  Proof.
    induction xs; constructor; auto.
  Qed.

  Section LegacyRelations.
    Context {Share SigA SigB : Type}.
    Variable Sig_R : SigA -> SigB -> Prop.

    Lemma cadence_share_commit_to_legacy a b :
      CadenceShareCommit_R (@eq Share) Sig_R a b -> CommitVoteRecord_R Sig_R a b.
    Proof. destruct 1; constructor; assumption. Qed.

    Lemma cadence_share_commit_of_legacy a b :
      CommitVoteRecord_R Sig_R a b -> CadenceShareCommit_R (@eq Share) Sig_R a b.
    Proof. destruct 1; constructor; assumption. Qed.

    Lemma cadence_share_fallback_to_legacy a b :
      CadenceShareFallbackCommit_R (@eq Share) Sig_R a b -> FallbackCommitVoteRecord_R Sig_R a b.
    Proof. destruct 1; constructor; assumption. Qed.

    Lemma cadence_share_fallback_of_legacy a b :
      FallbackCommitVoteRecord_R Sig_R a b -> CadenceShareFallbackCommit_R (@eq Share) Sig_R a b.
    Proof. destruct 1; constructor; assumption. Qed.

    Lemma cadence_share_fast_cert_to_legacy a b :
      Forall2 (CadenceShareCommit_R (@eq Share) Sig_R) a b -> ConcreteFastCommitCert_R Sig_R a b.
    Proof.
      apply cadence_share_forall2_impl. exact cadence_share_commit_to_legacy.
    Qed.

    Lemma cadence_share_fast_cert_of_legacy a b :
      ConcreteFastCommitCert_R Sig_R a b -> Forall2 (CadenceShareCommit_R (@eq Share) Sig_R) a b.
    Proof.
      apply cadence_share_forall2_impl. exact cadence_share_commit_of_legacy.
    Qed.

    Lemma cadence_share_fallback_cert_to_legacy a b :
      Forall2 (CadenceShareFallbackCommit_R (@eq Share) Sig_R) a b ->
      Forall2 (FallbackCommitVoteRecord_R Sig_R) a b.
    Proof.
      apply cadence_share_forall2_impl. exact cadence_share_fallback_to_legacy.
    Qed.

    Lemma cadence_share_fallback_cert_of_legacy a b :
      Forall2 (FallbackCommitVoteRecord_R Sig_R) a b ->
      Forall2 (CadenceShareFallbackCommit_R (@eq Share) Sig_R) a b.
    Proof.
      apply cadence_share_forall2_impl. exact cadence_share_fallback_of_legacy.
    Qed.

    Lemma cadence_share_retained_to_legacy a b :
      CadenceShareRetained_R (@eq Share) Sig_R a b -> RetainedFinalizationCertificate_R Sig_R a b.
    Proof.
      destruct 1; constructor;
        auto using cadence_share_fast_cert_to_legacy, cadence_share_fallback_cert_to_legacy.
    Qed.

    Lemma cadence_share_retained_of_legacy a b :
      RetainedFinalizationCertificate_R Sig_R a b -> CadenceShareRetained_R (@eq Share) Sig_R a b.
    Proof.
      destruct 1; constructor;
        auto using cadence_share_fast_cert_of_legacy, cadence_share_fallback_cert_of_legacy.
    Qed.

    Lemma cadence_share_buffered_to_legacy a b :
      CadenceShareBuffered_R (@eq Share) Sig_R a b -> BufferedMcpMessage_R Sig_R a b.
    Proof.
      destruct 1; constructor;
        auto using cadence_share_commit_to_legacy, cadence_share_fallback_to_legacy.
    Qed.

    Lemma cadence_share_buffered_of_legacy a b :
      BufferedMcpMessage_R Sig_R a b -> CadenceShareBuffered_R (@eq Share) Sig_R a b.
    Proof.
      destruct 1; constructor;
        auto using cadence_share_commit_of_legacy, cadence_share_fallback_of_legacy.
    Qed.

    Lemma cadence_share_mcp_message_to_legacy a b :
      CadenceShareMcpMessage_R (@eq Share) Sig_R a b -> ConcreteMcpMessage_R Sig_R a b.
    Proof.
      destruct 1; constructor;
        auto using cadence_share_commit_to_legacy, cadence_share_fallback_to_legacy,
          cadence_share_fast_cert_to_legacy, cadence_share_fallback_cert_to_legacy,
          cadence_share_retained_to_legacy, cadence_share_buffered_to_legacy.
    Qed.

    Lemma cadence_share_mcp_message_of_legacy a b :
      ConcreteMcpMessage_R Sig_R a b -> CadenceShareMcpMessage_R (@eq Share) Sig_R a b.
    Proof.
      destruct 1; constructor;
        auto using cadence_share_commit_of_legacy, cadence_share_fallback_of_legacy,
          cadence_share_fast_cert_of_legacy, cadence_share_fallback_cert_of_legacy,
          cadence_share_retained_of_legacy, cadence_share_buffered_of_legacy.
    Qed.

    Lemma cadence_share_message_to_legacy a b :
      CadenceShareMessage_R (@eq Share) Sig_R a b -> CadenceMessage_R Sig_R a b.
    Proof. destruct 1; constructor; auto using cadence_share_mcp_message_to_legacy. Qed.

    Lemma cadence_share_message_of_legacy a b :
      CadenceMessage_R Sig_R a b -> CadenceShareMessage_R (@eq Share) Sig_R a b.
    Proof. destruct 1; constructor; auto using cadence_share_mcp_message_of_legacy. Qed.

    Lemma cadence_share_sent_to_legacy a b :
      CadenceShareSent_R (@eq Share) Sig_R a b -> CadenceSentMessage_R Sig_R a b.
    Proof. intros [Hdst Hmsg]. split; auto using cadence_share_message_to_legacy. Qed.
  End LegacyRelations.

  Lemma cadence_share_ops_eq_related {Share} (ops : CadenceShareOps Share) :
    CadenceShareOps_R eq ops ops.
  Proof.
    constructor.
    { intros s. apply cadence_share_forall2_refl. }
    { intros xA xB yA yB -> ->. reflexivity. }
    { intros op xsA xsB Hxs. apply cadence_share_forall2_eq in Hxs. subst. reflexivity. }
  Qed.

  Section Compiler.
    Context {Share : Type} `{!EqDecision Share} `{!Countable Share}.

    Definition cadence_share_pack {Key Sig}
        (st : CadenceShareByzantineData Key Sig Share) : McpByzantineData Key Sig :=
      let '(counter, (keys, (sigs, shares))) := st in
      (encode_nat (counter, shares), (keys, sigs)).

    Definition cadence_share_unpack {Key Sig}
        (st : McpByzantineData Key Sig) : CadenceShareByzantineData Key Sig Share :=
      let '(code, (keys, sigs)) := st in
      let '(counter, shares) :=
        default (0, []) (decode_nat code : option (nat * list Share)) in
      (counter, (keys, (sigs, shares))).

    Lemma cadence_share_unpack_pack {Key Sig}
        (st : CadenceShareByzantineData Key Sig Share) :
      cadence_share_unpack (cadence_share_pack st) = st.
    Proof.
      destruct st as [counter [keys [sigs shares]]].
      unfold cadence_share_unpack, cadence_share_pack.
      rewrite decode_encode_nat. reflexivity.
    Qed.

    Lemma cadence_share_pack_injective {Key Sig}
        (a b : CadenceShareByzantineData Key Sig Share) :
      cadence_share_pack a = cadence_share_pack b -> a = b.
    Proof.
      intro Hpack. apply (f_equal (@cadence_share_unpack Key Sig)) in Hpack.
      now rewrite !cadence_share_unpack_pack in Hpack.
    Qed.

    Lemma cadence_share_pack_related {KeyA KeyB SigA SigB}
        (Key_R : KeyA -> KeyB -> Prop) (Sig_R : SigA -> SigB -> Prop) a b :
      CadenceShareByzantineData_R Key_R Sig_R eq a b ->
      McpByzantineData_R Key_R Sig_R (cadence_share_pack a) (cadence_share_pack b).
    Proof.
      destruct a as [nA [keysA [sigsA sharesA]]].
      destruct b as [nB [keysB [sigsB sharesB]]].
      intros [Hn [Hkeys [Hsigs Hshares]]].
      apply cadence_share_forall2_eq in Hshares.
      cbn in *. subst nB sharesB. repeat split; assumption || reflexivity.
    Qed.

    Lemma cadence_share_unpack_related {KeyA KeyB SigA SigB}
        (Key_R : KeyA -> KeyB -> Prop) (Sig_R : SigA -> SigB -> Prop) a b :
      McpByzantineData_R Key_R Sig_R a b ->
      CadenceShareByzantineData_R Key_R Sig_R eq
        (cadence_share_unpack a) (cadence_share_unpack b).
    Proof.
      destruct a as [codeA [keysA sigsA]].
      destruct b as [codeB [keysB sigsB]].
      intros [Hcode [Hkeys Hsigs]]. cbn in Hcode, Hkeys, Hsigs. subst codeB.
      unfold cadence_share_unpack.
      destruct (default (0, []) (decode_nat codeA : option (nat * list Share))) as [n shares].
      repeat split; try assumption; apply cadence_share_forall2_refl || reflexivity.
    Qed.

    Definition cadence_share_pack_result {Key Sig} (result : ResultT Key Sig Share) :=
      let '(outputs, st, sent) := result in
      (outputs, cadence_share_pack st, sent).

    Definition cadence_share_pack_timed_result {Key Sig} (result : TimedResultT Key Sig Share) :=
      (cadence_share_pack_result (fst result), snd result).

    Lemma cadence_share_pack_result_related {KeyA KeyB SigA SigB}
        (Key_R : KeyA -> KeyB -> Prop) (Sig_R : SigA -> SigB -> Prop) a b :
      CadenceShareResult_R Key_R Sig_R eq a b ->
      CadenceHandlerResult_R Key_R Sig_R (cadence_share_pack_result a) (cadence_share_pack_result b).
    Proof.
      destruct a as [[outsA stA] sentA]. destruct b as [[outsB stB] sentB].
      intros [Houts [Hst Hsent]]. split; [exact Houts |].
      split; [now apply cadence_share_pack_related |].
      eapply cadence_share_forall2_impl; [|exact Hsent].
      intros x y. apply cadence_share_sent_to_legacy.
    Qed.

    Lemma cadence_share_pack_timed_result_related {KeyA KeyB SigA SigB}
        (Key_R : KeyA -> KeyB -> Prop) (Sig_R : SigA -> SigB -> Prop) a b :
      CadenceShareTimedResult_R Key_R Sig_R eq a b ->
      CadenceTimerHandlerResult_R Key_R Sig_R
        (cadence_share_pack_timed_result a) (cadence_share_pack_timed_result b).
    Proof.
      destruct a as [[[outsA stA] sentA] timersA].
      destruct b as [[[outsB stB] sentB] timersB].
      intros [Hresult Htimers].
      apply cadence_share_pack_result_related in Hresult.
      destruct Hresult as [Houts [Hst Hsent]].
      split; [exact Houts |]. split; [exact Hst |]. split; assumption.
    Qed.

    Definition cadence_compile_share_handlers
        (h : CadenceShareByzantineHandlers) (ops : CadenceShareOps Share)
        : @CadenceByzantineHandlers Validator Payload Root Chunk MerkleProof Share MvbaCert :=
      {|
        cadence_parametric_init := fun Key Sig keys me =>
          cadence_share_pack (@cadence_share_init h Share Key Sig ops keys me);
        cadence_parametric_net_handler := fun Key Sig sign now me src msg st =>
          cadence_share_pack_result
            (@cadence_share_net_handler h Share Key Sig ops sign now me src msg
              (cadence_share_unpack st));
        cadence_parametric_input_handler := fun Key Sig sign me inp st =>
          cadence_share_pack_result
            (@cadence_share_input_handler h Share Key Sig ops sign me inp
              (cadence_share_unpack st));
        cadence_parametric_startup_handler := fun Key Sig sign me st =>
          cadence_share_pack_timed_result
            (@cadence_share_startup_handler h Share Key Sig ops sign me
              (cadence_share_unpack st));
        cadence_parametric_timer_handler := fun Key Sig sign now me tm st =>
          cadence_share_pack_timed_result
            (@cadence_share_timer_handler h Share Key Sig ops sign now me tm
              (cadence_share_unpack st));
      |}.

    Theorem cadence_compile_share_handlers_parametric
        (h : CadenceShareByzantineHandlers) (ops : CadenceShareOps Share) :
      CadenceShareHandlerRelParametricity h ->
      CadenceByzantineHandlerRelParametricity (cadence_compile_share_handlers h ops).
    Proof.
      intro Hparam. constructor; cbn.
      {
        intros KeyA KeyB SigA SigB Key_R Sig_R keysA keysB me Hkeys.
        apply cadence_share_pack_related.
        eapply cadence_share_init_R; eauto using cadence_share_ops_eq_related.
      }
      {
        intros KeyA KeyB SigA SigB Key_R Sig_R signA signB now me src msgA msgB stA stB
          Hsign Hmsg Hst.
        apply cadence_share_pack_result_related.
        eapply cadence_share_net_R; eauto using cadence_share_ops_eq_related,
          cadence_share_message_of_legacy, cadence_share_unpack_related.
      }
      {
        intros KeyA KeyB SigA SigB Key_R Sig_R signA signB me inpA inpB stA stB Hsign Hin Hst.
        apply cadence_share_pack_result_related.
        eapply cadence_share_input_R; eauto using cadence_share_ops_eq_related, cadence_share_unpack_related.
      }
      {
        intros KeyA KeyB SigA SigB Key_R Sig_R signA signB me stA stB Hsign Hst.
        apply cadence_share_pack_timed_result_related.
        eapply cadence_share_startup_R; eauto using cadence_share_ops_eq_related, cadence_share_unpack_related.
      }
      {
        intros KeyA KeyB SigA SigB Key_R Sig_R signA signB now me tm stA stB Hsign Hst.
        apply cadence_share_pack_timed_result_related.
        eapply cadence_share_timer_R; eauto using cadence_share_ops_eq_related, cadence_share_unpack_related.
      }
    Qed.
  End Compiler.

  Definition cadence_share_known_relation {Share} (known : Share -> Prop)
      (a b : Share) : Prop := a = b /\ known b.

  Lemma cadence_share_forall2_self {A} (P : A -> Prop) (R : A -> A -> Prop) xs :
    (forall x, P x -> R x x) -> Forall P xs -> Forall2 R xs xs.
  Proof.
    intros Hpoint Hxs. induction Hxs; constructor; auto.
  Qed.

  Lemma cadence_share_forall2_self_inv {A} (R : A -> A -> Prop) xs :
    Forall2 R xs xs -> Forall (fun x => R x x) xs.
  Proof.
    induction xs as [|x xs IH]; intro Hrel; inversion Hrel; subst; constructor; auto.
  Qed.

  Lemma cadence_share_forall2_known {Share} (known : Share -> Prop) xs :
    Forall2 (cadence_share_known_relation known) xs xs <-> Forall known xs.
  Proof.
    split.
    {
      intro Hrel. apply cadence_share_forall2_self_inv in Hrel.
      eapply Forall_impl; [|exact Hrel]. intros x [_ Hknown]. exact Hknown.
    }
    {
      apply cadence_share_forall2_self. intros x Hknown. split; auto.
    }
  Qed.

  Lemma cadence_share_ops_known_related {Share} (known : Share -> Prop)
      (ops : CadenceShareOps Share) :
    (forall s, Forall known (cadence_corrupt_shares ops s)) ->
    CadenceShareOps_R (cadence_share_known_relation known) ops ops.
  Proof.
    intro Horacle. constructor.
    { intros s. apply cadence_share_forall2_known. apply Horacle. }
    { intros xA xB yA yB [-> _] [-> _]. reflexivity. }
    {
      intros op xsA xsB Hxs.
      assert (Heq : xsA = xsB).
      {
        apply cadence_share_forall2_eq.
        eapply cadence_share_forall2_impl; [|exact Hxs].
        intros x y [Heq _]. exact Heq.
      }
      now subst xsB.
    }
  Qed.

  (** Unary support deliberately includes shares in invalid certificates and
      forged replay envelopes. Packet validation is not a precondition. *)
  Definition cadence_share_retained_known {Share Sig} (known : Share -> Prop)
      (cert : RetainedT Share Sig) : Prop :=
    match cert with
    | RetainedFastCommitCertificate _ _ votes =>
        Forall (fun vote => known (commit_vote_share vote)) votes
    | RetainedFallbackCommitCertificate _ _ votes =>
        Forall (fun vote => known (fallback_commit_vote_share vote)) votes
    end.

  Definition cadence_share_buffered_known {Share Sig} (known : Share -> Prop)
      (msg : BufferedT Share Sig) : Prop :=
    match msg with
    | BufferedCommitVote vote => known (commit_vote_share vote)
    | BufferedFallbackCommitVote vote => known (fallback_commit_vote_share vote)
    | _ => True
    end.

  Definition cadence_share_mcp_message_known {Share Sig} (known : Share -> Prop)
      (msg : MessageT Share Sig) : Prop :=
    match msg with
    | MMsgCommitVote vote => known (commit_vote_share vote)
    | MMsgFastCommitQC _ _ votes => Forall (fun vote => known (commit_vote_share vote)) votes
    | MMsgFallbackCommitVote vote => known (fallback_commit_vote_share vote)
    | MMsgFallbackCommitQC _ _ votes => Forall (fun vote => known (fallback_commit_vote_share vote)) votes
    | MMsgRecoveryBundle cert _ => cadence_share_retained_known known cert
    | MMsgBufferedReplay _ msg => cadence_share_buffered_known known msg
    | _ => True
    end.

  Definition cadence_share_message_known {Share Sig} (known : Share -> Prop)
      (msg : CadenceMessageT Share Sig) : Prop :=
    match msg with
    | CMsgChorus msg => cadence_share_mcp_message_known known msg
    | CMsgAcs _ => True
    end.

  Lemma cadence_share_forall2_pointwise {A} (R : A -> A -> Prop) xs :
    (forall x, R x x) -> Forall2 R xs xs.
  Proof. intro Hr. induction xs; constructor; auto. Qed.

  Section EqualityRelations.
    Context {Sig : Type}.

    Lemma cadence_share_signed_entry_eq (entry : @SignedEntry Validator Root Sig) :
      SignedEntry_R eq entry entry.
    Proof. constructor; reflexivity. Qed.

    Lemma cadence_share_chunk_eq (chunk : @ChunkMessage Validator Root Chunk MerkleProof Sig) :
      ChunkMessage_R eq chunk chunk.
    Proof. constructor; try reflexivity. constructor; reflexivity. Qed.

    Lemma cadence_share_vote_eq (vote : @VoteMessage Validator Root Chunk MerkleProof Sig) :
      VoteMessage_R eq vote vote.
    Proof.
      constructor; try reflexivity.
      {
        apply cadence_share_forall2_pointwise. apply cadence_share_signed_entry_eq.
      }
      {
        apply cadence_share_forall2_pointwise. apply cadence_share_chunk_eq.
      }
    Qed.

    Lemma cadence_share_evidence_eq (ev : @Evidence Validator Root Sig) :
      Evidence_R eq ev ev.
    Proof.
      destruct ev; constructor; try reflexivity.
      all: try (apply cadence_share_forall2_pointwise; apply cadence_share_signed_entry_eq).
      match goal with
      | |- option_sig_R _ ?o ?o => destruct o; cbn; auto
      end.
    Qed.

    Lemma cadence_share_evidence_item_eq (item : Validator * @Evidence Validator Root Sig) :
      EvidenceItem_R eq item item.
    Proof. split; [reflexivity | apply cadence_share_evidence_eq]. Qed.

    Lemma cadence_share_metablock_eq (mb : @MetaBlock Validator Root Sig) :
      MetaBlock_R eq mb mb.
    Proof.
      constructor; try reflexivity.
      {
        apply cadence_share_forall2_pointwise. apply cadence_share_evidence_item_eq.
      }
      {
        unfold option_list_R. destruct (metablock_fallback_certificate mb) as [votes|]; [|exact I].
        induction votes; constructor; auto. constructor; reflexivity.
      }
    Qed.

    Lemma cadence_share_fallback_vote_eq (vote : @FallbackVoteMessage Validator Root Sig) :
      FallbackVoteMessage_R eq vote vote.
    Proof.
      constructor; try reflexivity.
      apply cadence_share_forall2_pointwise. apply cadence_share_evidence_item_eq.
    Qed.

    Lemma cadence_share_input_eq (inp : InputT Sig) : CadenceInput_R eq inp inp.
    Proof. destruct inp; constructor; apply cadence_share_metablock_eq. Qed.
  End EqualityRelations.

  Section KnowledgeRelations.
    Context {Share Sig : Type}.
    Variable known : Share -> Prop.
    Let KR := cadence_share_known_relation known.

    Lemma cadence_share_commit_known vote :
      CadenceShareCommit_R KR (@eq Sig) vote vote <-> known (commit_vote_share vote).
    Proof.
      split.
      { intros [_ _ _ _ [_ Hknown]]. exact Hknown. }
      { intro Hknown. constructor; try reflexivity. split; auto. }
    Qed.

    Lemma cadence_share_fallback_known vote :
      CadenceShareFallbackCommit_R KR (@eq Sig) vote vote <-> known (fallback_commit_vote_share vote).
    Proof.
      split.
      { intros [_ _ _ _ _ [_ Hknown]]. exact Hknown. }
      { intro Hknown. constructor; try reflexivity. split; auto. }
    Qed.

    Lemma cadence_share_fast_cert_known votes :
      Forall2 (CadenceShareCommit_R KR (@eq Sig)) votes votes <->
      Forall (fun vote => known (commit_vote_share vote)) votes.
    Proof.
      split.
      {
        intro Hrel. apply cadence_share_forall2_self_inv in Hrel.
        eapply Forall_impl; [|exact Hrel]. intros x Hx. now apply cadence_share_commit_known in Hx.
      }
      {
        apply cadence_share_forall2_self. intros x Hx. now apply cadence_share_commit_known.
      }
    Qed.

    Lemma cadence_share_fallback_cert_known votes :
      Forall2 (CadenceShareFallbackCommit_R KR (@eq Sig)) votes votes <->
      Forall (fun vote => known (fallback_commit_vote_share vote)) votes.
    Proof.
      split.
      {
        intro Hrel. apply cadence_share_forall2_self_inv in Hrel.
        eapply Forall_impl; [|exact Hrel]. intros x Hx. now apply cadence_share_fallback_known in Hx.
      }
      {
        apply cadence_share_forall2_self. intros x Hx. now apply cadence_share_fallback_known.
      }
    Qed.

    Lemma cadence_share_retained_known_iff (cert : RetainedT Share Sig) :
      CadenceShareRetained_R KR eq cert cert <-> cadence_share_retained_known known cert.
    Proof.
      split.
      {
        destruct cert; intro Hrel; inversion Hrel; subst; cbn.
        { apply cadence_share_fast_cert_known. assumption. }
        { apply cadence_share_fallback_cert_known. assumption. }
      }
      {
        destruct cert; intro Hknown; constructor;
          [apply cadence_share_fast_cert_known | apply cadence_share_fallback_cert_known]; exact Hknown.
      }
    Qed.

    Lemma cadence_share_buffered_known_iff (msg : BufferedT Share Sig) :
      CadenceShareBuffered_R KR eq msg msg <-> cadence_share_buffered_known known msg.
    Proof.
      split.
      {
        intro Hrel. inversion Hrel; subst; cbn; auto.
        all: match goal with
        | H : CadenceShareCommit_R _ _ _ _ |- _ => apply cadence_share_commit_known in H; exact H
        | H : CadenceShareFallbackCommit_R _ _ _ _ |- _ => apply cadence_share_fallback_known in H; exact H
        end.
      }
      {
        destruct msg; cbn; intro Hknown; constructor;
          auto using cadence_share_vote_eq, cadence_share_metablock_eq, cadence_share_fallback_vote_eq.
        { apply cadence_share_commit_known. exact Hknown. }
        { apply cadence_share_fallback_known. exact Hknown. }
      }
    Qed.

    Lemma cadence_share_mcp_message_known_iff (msg : MessageT Share Sig) :
      CadenceShareMcpMessage_R KR eq msg msg <-> cadence_share_mcp_message_known known msg.
    Proof.
      split.
      {
        intro Hrel. inversion Hrel; subst; cbn; auto.
        all: match goal with
        | H : CadenceShareCommit_R _ _ _ _ |- _ => apply cadence_share_commit_known in H; exact H
        | H : CadenceShareFallbackCommit_R _ _ _ _ |- _ => apply cadence_share_fallback_known in H; exact H
        | H : Forall2 (CadenceShareCommit_R _ _) _ _ |- _ => apply cadence_share_fast_cert_known in H; exact H
        | H : Forall2 (CadenceShareFallbackCommit_R _ _) _ _ |- _ => apply cadence_share_fallback_cert_known in H; exact H
        | H : CadenceShareRetained_R _ _ _ _ |- _ => apply cadence_share_retained_known_iff in H; exact H
        | H : CadenceShareBuffered_R _ _ _ _ |- _ => apply cadence_share_buffered_known_iff in H; exact H
        end.
      }
      {
        destruct msg; cbn; intro Hknown; constructor;
          auto using cadence_share_chunk_eq, cadence_share_vote_eq,
            cadence_share_metablock_eq, cadence_share_fallback_vote_eq.
        { apply cadence_share_commit_known. exact Hknown. }
        { apply cadence_share_fast_cert_known. exact Hknown. }
        { apply cadence_share_fallback_known. exact Hknown. }
        { apply cadence_share_fallback_cert_known. exact Hknown. }
        { apply cadence_share_retained_known_iff. exact Hknown. }
        {
          apply cadence_share_forall2_pointwise. apply cadence_share_chunk_eq.
        }
        { apply cadence_share_buffered_known_iff. exact Hknown. }
      }
    Qed.

    Lemma cadence_share_message_known_iff (msg : CadenceMessageT Share Sig) :
      CadenceShareMessage_R KR eq msg msg <-> cadence_share_message_known known msg.
    Proof.
      split.
      {
        intro Hrel. inversion Hrel; subst; cbn; auto.
        match goal with
        | H : CadenceShareMcpMessage_R _ _ _ _ |- _ =>
          apply cadence_share_mcp_message_known_iff in H; exact H
        end.
      }
      {
        destruct msg; cbn; intro Hknown; constructor.
        apply cadence_share_mcp_message_known_iff. exact Hknown.
      }
    Qed.
  End KnowledgeRelations.

  Definition cadence_share_state_known {Share Key Sig} (known : Share -> Prop)
      (st : CadenceShareByzantineData Key Sig Share) : Prop :=
    Forall known (snd (snd (snd st))).

  Lemma cadence_share_state_known_iff {Share Key Sig} (known : Share -> Prop)
      (st : CadenceShareByzantineData Key Sig Share) :
    CadenceShareByzantineData_R eq eq (cadence_share_known_relation known) st st <->
    cadence_share_state_known known st.
  Proof.
    split.
    {
      intros [_ [_ [_ Hshares]]]. apply cadence_share_forall2_known in Hshares. exact Hshares.
    }
    {
      intro Hknown. split; [reflexivity |].
      split; [apply cadence_share_forall2_refl |].
      split; [apply cadence_share_forall2_refl |].
      apply cadence_share_forall2_known. exact Hknown.
    }
  Qed.

  Definition cadence_share_result_known {Share Key Sig} (known : Share -> Prop)
      (result : ResultT Key Sig Share) : Prop :=
    let '(_, st, sent) := result in
    cadence_share_state_known known st /\
    Forall (fun packet => cadence_share_message_known known (snd packet)) sent.

  Lemma cadence_share_result_relation_known {Share Key Sig} (known : Share -> Prop)
      (result : ResultT Key Sig Share) :
    CadenceShareResult_R eq eq (cadence_share_known_relation known) result result ->
    cadence_share_result_known known result.
  Proof.
    destruct result as [[outs st] sent]. intros [_ [Hst Hsent]]. split.
    { apply cadence_share_state_known_iff in Hst. exact Hst. }
    {
      apply cadence_share_forall2_self_inv in Hsent.
      eapply Forall_impl; [|exact Hsent].
      intros packet [_ Hmsg]. apply cadence_share_message_known_iff in Hmsg. exact Hmsg.
    }
  Qed.

  Lemma cadence_share_sign_eq_related {Key Sig} (sign : Key -> SigningPayloadT -> Sig) :
    Sign_R eq eq sign sign.
  Proof. intros keyA keyB payload ->. reflexivity. Qed.

  Section UnaryKnowledge.
    Context {Share Key Sig : Type}.
    Variable h : CadenceShareByzantineHandlers.
    Hypothesis h_parametric : CadenceShareHandlerRelParametricity h.
    Variable ops : CadenceShareOps Share.
    Variable known : Share -> Prop.
    Hypothesis ownshares_known : forall s, Forall known (cadence_corrupt_shares ops s).

    Theorem cadence_share_initial_knowledge keys me :
      cadence_share_state_known known (@cadence_share_init h Share Key Sig ops keys me).
    Proof.
      apply cadence_share_state_known_iff.
      eapply cadence_share_init_R; eauto using cadence_share_ops_known_related, cadence_share_forall2_refl.
    Qed.

    Theorem cadence_share_net_preserves_knowledge sign now me src msg st :
      cadence_share_message_known known msg -> cadence_share_state_known known st ->
      cadence_share_result_known known
        (@cadence_share_net_handler h Share Key Sig ops sign now me src msg st).
    Proof.
      intros Hmsg Hst. apply cadence_share_result_relation_known.
      eapply cadence_share_net_R; eauto using cadence_share_ops_known_related, cadence_share_sign_eq_related.
      { apply cadence_share_message_known_iff. exact Hmsg. }
      { apply cadence_share_state_known_iff. exact Hst. }
    Qed.

    (** Cadence inputs contain metadata/signatures and payloads, but no typed
        Share fields. Thus no input-share premise is required here. *)
    Theorem cadence_share_input_preserves_knowledge sign me inp st :
      cadence_share_state_known known st ->
      cadence_share_result_known known
        (@cadence_share_input_handler h Share Key Sig ops sign me inp st).
    Proof.
      intro Hst. apply cadence_share_result_relation_known.
      eapply cadence_share_input_R; eauto using cadence_share_ops_known_related,
        cadence_share_sign_eq_related, cadence_share_input_eq.
      apply cadence_share_state_known_iff. exact Hst.
    Qed.

    Theorem cadence_share_startup_preserves_knowledge sign me st :
      cadence_share_state_known known st ->
      cadence_share_result_known known
        (fst (@cadence_share_startup_handler h Share Key Sig ops sign me st)).
    Proof.
      intro Hst. apply cadence_share_result_relation_known.
      assert (Hrelated : CadenceShareTimedResult_R eq eq (cadence_share_known_relation known)
        (@cadence_share_startup_handler h Share Key Sig ops sign me st)
        (@cadence_share_startup_handler h Share Key Sig ops sign me st)).
      {
        eapply cadence_share_startup_R; eauto using cadence_share_ops_known_related, cadence_share_sign_eq_related.
        apply cadence_share_state_known_iff. exact Hst.
      }
      exact (proj1 Hrelated).
    Qed.

    Theorem cadence_share_timer_preserves_knowledge sign now me tm st :
      cadence_share_state_known known st ->
      cadence_share_result_known known
        (fst (@cadence_share_timer_handler h Share Key Sig ops sign now me tm st)).
    Proof.
      intro Hst. apply cadence_share_result_relation_known.
      assert (Hrelated : CadenceShareTimedResult_R eq eq (cadence_share_known_relation known)
        (@cadence_share_timer_handler h Share Key Sig ops sign now me tm st)
        (@cadence_share_timer_handler h Share Key Sig ops sign now me tm st)).
      {
        eapply cadence_share_timer_R; eauto using cadence_share_ops_known_related, cadence_share_sign_eq_related.
        apply cadence_share_state_known_iff. exact Hst.
      }
      exact (proj1 Hrelated).
    Qed.
  End UnaryKnowledge.

  Section CompilerEquations.
    Context {Share : Type} `{!EqDecision Share} `{!Countable Share}.
    Context {Key Sig : Type}.

    Definition cadence_share_unpack_result
        (result : list (OutputT Sig) * McpByzantineData Key Sig *
          list (Validator * CadenceMessageT Share Sig)) : ResultT Key Sig Share :=
      let '(outputs, st, sent) := result in
      (outputs, cadence_share_unpack st, sent).

    Lemma cadence_share_unpack_pack_result (result : ResultT Key Sig Share) :
      cadence_share_unpack_result (cadence_share_pack_result result) = result.
    Proof.
      destruct result as [[outputs st] sent].
      cbn [cadence_share_unpack_result cadence_share_pack_result].
      now rewrite cadence_share_unpack_pack.
    Qed.

    Variable h : CadenceShareByzantineHandlers.
    Variable ops : CadenceShareOps Share.

    Lemma cadence_compile_share_init_exact keys me :
      @cadence_parametric_init Validator Payload Root Chunk MerkleProof Share MvbaCert
        (cadence_compile_share_handlers h ops) Key Sig keys me =
      cadence_share_pack (@cadence_share_init h Share Key Sig ops keys me).
    Proof. reflexivity. Qed.

    Lemma cadence_compile_share_net_exact sign now me src msg st :
      @cadence_parametric_net_handler Validator Payload Root Chunk MerkleProof Share MvbaCert
        (cadence_compile_share_handlers h ops) Key Sig sign now me src msg (cadence_share_pack st) =
      cadence_share_pack_result
        (@cadence_share_net_handler h Share Key Sig ops sign now me src msg st).
    Proof.
      change (cadence_share_pack_result
        (@cadence_share_net_handler h Share Key Sig ops sign now me src msg
          (cadence_share_unpack (cadence_share_pack st))) =
        cadence_share_pack_result (@cadence_share_net_handler h Share Key Sig ops sign now me src msg st)).
      now rewrite cadence_share_unpack_pack.
    Qed.

    Lemma cadence_compile_share_input_exact sign me inp st :
      @cadence_parametric_input_handler Validator Payload Root Chunk MerkleProof Share MvbaCert
        (cadence_compile_share_handlers h ops) Key Sig sign me inp (cadence_share_pack st) =
      cadence_share_pack_result
        (@cadence_share_input_handler h Share Key Sig ops sign me inp st).
    Proof.
      change (cadence_share_pack_result
        (@cadence_share_input_handler h Share Key Sig ops sign me inp
          (cadence_share_unpack (cadence_share_pack st))) =
        cadence_share_pack_result (@cadence_share_input_handler h Share Key Sig ops sign me inp st)).
      now rewrite cadence_share_unpack_pack.
    Qed.

    Lemma cadence_compile_share_startup_exact sign me st :
      @cadence_parametric_startup_handler Validator Payload Root Chunk MerkleProof Share MvbaCert
        (cadence_compile_share_handlers h ops) Key Sig sign me (cadence_share_pack st) =
      cadence_share_pack_timed_result
        (@cadence_share_startup_handler h Share Key Sig ops sign me st).
    Proof.
      change (cadence_share_pack_timed_result
        (@cadence_share_startup_handler h Share Key Sig ops sign me
          (cadence_share_unpack (cadence_share_pack st))) =
        cadence_share_pack_timed_result (@cadence_share_startup_handler h Share Key Sig ops sign me st)).
      now rewrite cadence_share_unpack_pack.
    Qed.

    Lemma cadence_compile_share_timer_exact sign now me tm st :
      @cadence_parametric_timer_handler Validator Payload Root Chunk MerkleProof Share MvbaCert
        (cadence_compile_share_handlers h ops) Key Sig sign now me tm (cadence_share_pack st) =
      cadence_share_pack_timed_result
        (@cadence_share_timer_handler h Share Key Sig ops sign now me tm st).
    Proof.
      change (cadence_share_pack_timed_result
        (@cadence_share_timer_handler h Share Key Sig ops sign now me tm
          (cadence_share_unpack (cadence_share_pack st))) =
        cadence_share_pack_timed_result (@cadence_share_timer_handler h Share Key Sig ops sign now me tm st)).
      now rewrite cadence_share_unpack_pack.
    Qed.
  End CompilerEquations.

  Section CompiledKnowledge.
    Context {Share : Type} `{!EqDecision Share} `{!Countable Share}.
    Context {Key Sig : Type}.
    Variable h : CadenceShareByzantineHandlers.
    Hypothesis h_parametric : CadenceShareHandlerRelParametricity h.
    Variable ops : CadenceShareOps Share.
    Variable known : Share -> Prop.
    Hypothesis ownshares_known : forall s, Forall known (cadence_corrupt_shares ops s).

    (** These statements use the actual legacy state. In particular, all
        persistent shares are read from its decoded store, not from a ghost
        state assumed to correspond to it. *)
    Theorem cadence_compiled_share_initial_knowledge keys me :
      cadence_share_state_known known
        (cadence_share_unpack
          (@cadence_parametric_init Validator Payload Root Chunk MerkleProof Share MvbaCert
            (cadence_compile_share_handlers h ops) Key Sig keys me)).
    Proof.
      rewrite cadence_compile_share_init_exact, cadence_share_unpack_pack.
      eapply cadence_share_initial_knowledge; eauto.
    Qed.

    Theorem cadence_compiled_share_net_support sign now me src msg st outputs st' sent :
      cadence_share_message_known known msg ->
      cadence_share_state_known known (cadence_share_unpack st) ->
      @cadence_parametric_net_handler Validator Payload Root Chunk MerkleProof Share MvbaCert
        (cadence_compile_share_handlers h ops) Key Sig sign now me src msg st =
        (outputs, st', sent) ->
      cadence_share_state_known known (cadence_share_unpack st') /\
      Forall (fun packet => cadence_share_message_known known (snd packet)) sent.
    Proof.
      intros Hmsg Hst Hrun.
      assert (Hsource : cadence_share_result_known known
        (@cadence_share_net_handler h Share Key Sig ops sign now me src msg
          (cadence_share_unpack st))).
      { eapply cadence_share_net_preserves_knowledge; eauto. }
      change (cadence_share_pack_result
        (@cadence_share_net_handler h Share Key Sig ops sign now me src msg
          (cadence_share_unpack st)) = (outputs, st', sent)) in Hrun.
      apply (f_equal (cadence_share_unpack_result (Share:=Share))) in Hrun.
      rewrite cadence_share_unpack_pack_result in Hrun.
      rewrite Hrun in Hsource. exact Hsource.
    Qed.

    Theorem cadence_compiled_share_input_support sign me inp st outputs st' sent :
      cadence_share_state_known known (cadence_share_unpack st) ->
      @cadence_parametric_input_handler Validator Payload Root Chunk MerkleProof Share MvbaCert
        (cadence_compile_share_handlers h ops) Key Sig sign me inp st =
        (outputs, st', sent) ->
      cadence_share_state_known known (cadence_share_unpack st') /\
      Forall (fun packet => cadence_share_message_known known (snd packet)) sent.
    Proof.
      intros Hst Hrun.
      assert (Hsource : cadence_share_result_known known
        (@cadence_share_input_handler h Share Key Sig ops sign me inp (cadence_share_unpack st))).
      { eapply cadence_share_input_preserves_knowledge; eauto. }
      change (cadence_share_pack_result
        (@cadence_share_input_handler h Share Key Sig ops sign me inp
          (cadence_share_unpack st)) = (outputs, st', sent)) in Hrun.
      apply (f_equal (cadence_share_unpack_result (Share:=Share))) in Hrun.
      rewrite cadence_share_unpack_pack_result in Hrun.
      rewrite Hrun in Hsource. exact Hsource.
    Qed.

    Theorem cadence_compiled_share_startup_support sign me st outputs st' sent timers :
      cadence_share_state_known known (cadence_share_unpack st) ->
      @cadence_parametric_startup_handler Validator Payload Root Chunk MerkleProof Share MvbaCert
        (cadence_compile_share_handlers h ops) Key Sig sign me st =
        (outputs, st', sent, timers) ->
      cadence_share_state_known known (cadence_share_unpack st') /\
      Forall (fun packet => cadence_share_message_known known (snd packet)) sent.
    Proof.
      intros Hst Hrun.
      assert (Hsource : cadence_share_result_known known
        (fst (@cadence_share_startup_handler h Share Key Sig ops sign me (cadence_share_unpack st)))).
      { eapply cadence_share_startup_preserves_knowledge; eauto. }
      apply (f_equal fst) in Hrun.
      change (cadence_share_pack_result
        (fst (@cadence_share_startup_handler h Share Key Sig ops sign me
          (cadence_share_unpack st))) = (outputs, st', sent)) in Hrun.
      apply (f_equal (cadence_share_unpack_result (Share:=Share))) in Hrun.
      rewrite cadence_share_unpack_pack_result in Hrun.
      rewrite Hrun in Hsource. exact Hsource.
    Qed.

    Theorem cadence_compiled_share_timer_support sign now me tm st outputs st' sent timers :
      cadence_share_state_known known (cadence_share_unpack st) ->
      @cadence_parametric_timer_handler Validator Payload Root Chunk MerkleProof Share MvbaCert
        (cadence_compile_share_handlers h ops) Key Sig sign now me tm st =
        (outputs, st', sent, timers) ->
      cadence_share_state_known known (cadence_share_unpack st') /\
      Forall (fun packet => cadence_share_message_known known (snd packet)) sent.
    Proof.
      intros Hst Hrun.
      assert (Hsource : cadence_share_result_known known
        (fst (@cadence_share_timer_handler h Share Key Sig ops sign now me tm (cadence_share_unpack st)))).
      { eapply cadence_share_timer_preserves_knowledge; eauto. }
      apply (f_equal fst) in Hrun.
      change (cadence_share_pack_result
        (fst (@cadence_share_timer_handler h Share Key Sig ops sign now me tm
          (cadence_share_unpack st))) = (outputs, st', sent)) in Hrun.
      apply (f_equal (cadence_share_unpack_result (Share:=Share))) in Hrun.
      rewrite cadence_share_unpack_pack_result in Hrun.
      rewrite Hrun in Hsource. exact Hsource.
    Qed.
  End CompiledKnowledge.
End ShareParametricity.
