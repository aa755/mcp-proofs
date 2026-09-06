(**
  Relational-parametricity interface for Byzantine Cadence handlers.

  The public safety model gives Byzantine code the private keys of Byzantine
  validators, one abstract signing operation, messages it receives, and its
  private state.  The code is polymorphic in both private keys and signatures.
  [CadenceByzantineHandlerRelParametricity] is the abstraction theorem that
  ParamCoq would generate for that handler package.  It permits Byzantine
  validators to sign and equivocate with their own keys, while preventing the
  implementation from manufacturing an abstract honest key or signature.

  Most names in these HTML files are hyperlinks to their definitions.
*)

From Stdlib Require Import List.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_cadence_protocol.
Require Import monad.proofs.consensus.mcp.mcp_parametricity.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section CadenceParametricity.
  Context {Validator Payload Root Chunk MerkleProof Share MvbaCert : Type}.

  Let SlotT : Type := @Slot Validator.
  Let EntryT : Type := @Entry Validator Root.

  (** Domain tags for the single signing operation exposed to protocol code. *)
  Inductive McpSigningPayload : Type :=
  | SignProposalRootPayload
      (signing_slot : SlotT)
      (signing_root : Root)
  | SignFirstRoundEntryPayload
      (signing_entry : EntryT)
  | SignFallbackEntryPayload
      (signing_fallback_entry : EntryT)
  | SignFallbackSlotPayload
      (signing_fallback_slot : SlotT)
  | SignCommitEntriesPayload
      (signing_commit_slot : SlotT)
      (signing_commit_entries : list EntryT)
  | SignProposalPlaintextPayload
      (signing_plaintext_slot : SlotT)
      (signing_plaintext_proposer : Validator)
      (signing_plaintext_digest : Root).

  (** The payload digest and Merkle root may have the very same representation.
      It is the signed-message tag, not a different hash domain, that prevents
      a decrypted payload signature from being reused as root authorization. *)
  Lemma plaintext_signature_is_not_root_signature
      {PrivateKey Sig : Type}
      (sign : PrivateKey -> McpSigningPayload -> Sig)
      (signature_payload_binding :
        forall key payload key' payload',
          sign key payload = sign key' payload' -> payload = payload')
      key key' s proposer digest s' root :
    sign key (SignProposalPlaintextPayload s proposer digest) <>
    sign key' (SignProposalRootPayload s' root).
  Proof.
    intro Hequal. apply signature_payload_binding in Hequal. discriminate.
  Qed.

  Definition CadenceByzantineData (PrivateKey Sig : Type) : Type :=
    McpByzantineData PrivateKey Sig.

  Let ConcreteFastCommitCert (Sig : Type) : Type :=
    list (@CommitVoteRecord Validator Root Share Sig).

  Let McpMessageT (Sig : Type) : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      (ConcreteFastCommitCert Sig) MvbaCert.
  Let CadenceMessageT (Sig : Type) : Type :=
    @CadenceMessage Validator Root Chunk MerkleProof Share Sig
      (ConcreteFastCommitCert Sig) MvbaCert.
  Let CadenceInputT (Sig : Type) : Type :=
    @CadenceInput Validator Payload Root Sig MvbaCert.
  Let CadenceOutputT (Sig : Type) : Type :=
    @CadenceOutput Validator Payload Root Sig.
  Let CadenceTimerT : Type := @CadenceTimer Validator.

  Definition sign_proposal_root_with
      {PrivateKey Sig : Type}
      (sign : PrivateKey -> McpSigningPayload -> Sig)
      (key : PrivateKey) (s : SlotT) (root : Root) : Sig :=
    sign key (SignProposalRootPayload s root).

  Definition sign_entry_with
      {PrivateKey Sig : Type}
      (sign : PrivateKey -> McpSigningPayload -> Sig)
      (key : PrivateKey) (entry : EntryT) : Sig :=
    sign key (SignFirstRoundEntryPayload entry).

  Definition sign_fallback_entry_with
      {PrivateKey Sig : Type}
      (sign : PrivateKey -> McpSigningPayload -> Sig)
      (key : PrivateKey) (entry : EntryT) : Sig :=
    sign key (SignFallbackEntryPayload entry).

  Definition sign_fallback_slot_with
      {PrivateKey Sig : Type}
      (sign : PrivateKey -> McpSigningPayload -> Sig)
      (key : PrivateKey) (s : SlotT) : Sig :=
    sign key (SignFallbackSlotPayload s).

  Definition sign_commit_entries_with
      {PrivateKey Sig : Type}
      (sign : PrivateKey -> McpSigningPayload -> Sig)
      (key : PrivateKey) (s : SlotT) (entries : list EntryT) : Sig :=
    sign key (SignCommitEntriesPayload s entries).

  Definition ConcreteFastCommitCert_R
      {SigA SigB : Type} (Sig_R : SigA -> SigB -> Prop)
      (certA : ConcreteFastCommitCert SigA)
      (certB : ConcreteFastCommitCert SigB) : Prop :=
    Forall2 (@CommitVoteRecord_R Validator Root Share SigA SigB Sig_R) certA certB.

  Inductive RetainedFinalizationCertificate_R
      {SigA SigB : Type} (Sig_R : SigA -> SigB -> Prop)
      : @RetainedFinalizationCertificate Validator Root Share SigA
          (ConcreteFastCommitCert SigA) ->
        @RetainedFinalizationCertificate Validator Root Share SigB
          (ConcreteFastCommitCert SigB) -> Prop :=
  | RetainedFastCommitCertificate_R s entries certA certB :
      @ConcreteFastCommitCert_R SigA SigB Sig_R certA certB ->
      RetainedFinalizationCertificate_R
        (RetainedFastCommitCertificate s entries certA)
        (RetainedFastCommitCertificate s entries certB)
  | RetainedFallbackCommitCertificate_R s entries certA certB :
      Forall2
        (@FallbackCommitVoteRecord_R Validator Root Share SigA SigB Sig_R)
        certA certB ->
      RetainedFinalizationCertificate_R
        (RetainedFallbackCommitCertificate s entries certA)
        (RetainedFallbackCommitCertificate s entries certB).

  Inductive ConcreteMcpMessage_R
      {SigA SigB : Type} (Sig_R : SigA -> SigB -> Prop)
      : McpMessageT SigA -> McpMessageT SigB -> Prop :=
  | ConcreteMMsgChunk_R chunkA chunkB :
      @ChunkMessage_R Validator Root Chunk MerkleProof SigA SigB
        Sig_R chunkA chunkB ->
      ConcreteMcpMessage_R (MMsgChunk chunkA) (MMsgChunk chunkB)
  | ConcreteMMsgVote_R voteA voteB :
      @VoteMessage_R Validator Root Chunk MerkleProof SigA SigB
        Sig_R voteA voteB ->
      ConcreteMcpMessage_R (MMsgVote voteA) (MMsgVote voteB)
  | ConcreteMMsgFastBlock_R s mbA mbB :
      @MetaBlock_R Validator Root SigA SigB Sig_R mbA mbB ->
      ConcreteMcpMessage_R
        (MMsgFastBlock s mbA) (MMsgFastBlock s mbB)
  | ConcreteMMsgCommitVote_R voteA voteB :
      @CommitVoteRecord_R Validator Root Share SigA SigB Sig_R voteA voteB ->
      ConcreteMcpMessage_R
        (MMsgCommitVote voteA) (MMsgCommitVote voteB)
  | ConcreteMMsgFastCommitQC_R s entries certA certB :
      @ConcreteFastCommitCert_R SigA SigB Sig_R certA certB ->
      ConcreteMcpMessage_R
        (MMsgFastCommitQC s entries certA)
        (MMsgFastCommitQC s entries certB)
  | ConcreteMMsgFallbackVote_R voteA voteB :
      @FallbackVoteMessage_R Validator Root SigA SigB Sig_R voteA voteB ->
      ConcreteMcpMessage_R
        (MMsgFallbackVote voteA) (MMsgFallbackVote voteB)
  | ConcreteMMsgFallbackCommitVote_R voteA voteB :
      @FallbackCommitVoteRecord_R Validator Root Share SigA SigB Sig_R voteA voteB ->
      ConcreteMcpMessage_R
        (MMsgFallbackCommitVote voteA)
        (MMsgFallbackCommitVote voteB)
  | ConcreteMMsgFallbackCommitQC_R s entries certA certB :
      Forall2
        (@FallbackCommitVoteRecord_R Validator Root Share SigA SigB Sig_R)
        certA certB ->
      ConcreteMcpMessage_R
        (MMsgFallbackCommitQC s entries certA)
        (MMsgFallbackCommitQC s entries certB)
  | ConcreteMMsgRecoveryBundle_R certA certB chunksA chunksB :
      @RetainedFinalizationCertificate_R SigA SigB Sig_R certA certB ->
      Forall2
        (@ChunkMessage_R Validator Root Chunk MerkleProof SigA SigB Sig_R)
        chunksA chunksB ->
      ConcreteMcpMessage_R
        (MMsgRecoveryBundle certA chunksA)
        (MMsgRecoveryBundle certB chunksB)
  | ConcreteMMsgCommit_R s mbA mbB cert :
      @MetaBlock_R Validator Root SigA SigB Sig_R mbA mbB ->
      ConcreteMcpMessage_R
        (MMsgCommit s mbA cert) (MMsgCommit s mbB cert)
  | ConcreteMMsgBufferedReplay_R original_src bufferedA bufferedB :
      @BufferedMcpMessage_R
        Validator Root Chunk MerkleProof Share SigA SigB Sig_R
        bufferedA bufferedB ->
      ConcreteMcpMessage_R
        (MMsgBufferedReplay original_src bufferedA)
        (MMsgBufferedReplay original_src bufferedB).

  Inductive CadenceMessage_R
      {SigA SigB : Type} (Sig_R : SigA -> SigB -> Prop)
      : CadenceMessageT SigA -> CadenceMessageT SigB -> Prop :=
  | CMsgChorus_R msgA msgB :
      @ConcreteMcpMessage_R SigA SigB Sig_R msgA msgB ->
      CadenceMessage_R (CMsgChorus msgA) (CMsgChorus msgB)
  | CMsgAcs_R msg :
      CadenceMessage_R (CMsgAcs msg) (CMsgAcs msg).

  Inductive CadenceInput_R
      {SigA SigB : Type} (Sig_R : SigA -> SigB -> Prop)
      : CadenceInputT SigA -> CadenceInputT SigB -> Prop :=
  | CInputProposal_R proposal :
      CadenceInput_R
        (CInputProposal proposal) (CInputProposal proposal)
  | CInputMvbaDecision_R now s mbA mbB cert :
      @MetaBlock_R Validator Root SigA SigB Sig_R mbA mbB ->
      CadenceInput_R
        (CInputMvbaDecision now s mbA cert)
        (CInputMvbaDecision now s mbB cert).

  Inductive CadenceOutput_R
      {SigA SigB : Type} (Sig_R : SigA -> SigB -> Prop)
      : CadenceOutputT SigA -> CadenceOutputT SigB -> Prop :=
  | COutputChorus_R outA outB :
      @McpOutput_R Validator Payload Root SigA SigB Sig_R outA outB ->
      CadenceOutput_R
        (COutputChorus outA) (COutputChorus outB)
  | COutputConductor_R out :
      CadenceOutput_R
        (COutputConductor out) (COutputConductor out)
  | COutputAcs_R out :
      CadenceOutput_R
        (COutputAcs out) (COutputAcs out).

  Definition CadenceSentMessage_R
      {SigA SigB : Type} (Sig_R : SigA -> SigB -> Prop)
      (sentA : Validator * CadenceMessageT SigA)
      (sentB : Validator * CadenceMessageT SigB) : Prop :=
    fst sentA = fst sentB /\
    @CadenceMessage_R SigA SigB Sig_R (snd sentA) (snd sentB).

  Record CadenceByzantineHandlers : Type := {
    cadence_parametric_init :
      forall PrivateKey Sig : Type,
        list PrivateKey -> Validator -> CadenceByzantineData PrivateKey Sig;
    cadence_parametric_net_handler :
      forall PrivateKey Sig : Type,
        (PrivateKey -> McpSigningPayload -> Sig) ->
        LocalTime -> Validator -> Validator -> CadenceMessageT Sig ->
        CadenceByzantineData PrivateKey Sig ->
        list (CadenceOutputT Sig) * CadenceByzantineData PrivateKey Sig *
          list (Validator * CadenceMessageT Sig);
    cadence_parametric_input_handler :
      forall PrivateKey Sig : Type,
        (PrivateKey -> McpSigningPayload -> Sig) ->
        Validator -> CadenceInputT Sig ->
        CadenceByzantineData PrivateKey Sig ->
        list (CadenceOutputT Sig) * CadenceByzantineData PrivateKey Sig *
          list (Validator * CadenceMessageT Sig);
    cadence_parametric_startup_handler :
      forall PrivateKey Sig : Type,
        (PrivateKey -> McpSigningPayload -> Sig) ->
        Validator -> CadenceByzantineData PrivateKey Sig ->
        list (CadenceOutputT Sig) * CadenceByzantineData PrivateKey Sig *
          list (Validator * CadenceMessageT Sig) *
          list (timer_command CadenceTimerT);
    cadence_parametric_timer_handler :
      forall PrivateKey Sig : Type,
        (PrivateKey -> McpSigningPayload -> Sig) ->
        LocalTime -> Validator -> CadenceTimerT ->
        CadenceByzantineData PrivateKey Sig ->
        list (CadenceOutputT Sig) * CadenceByzantineData PrivateKey Sig *
          list (Validator * CadenceMessageT Sig) *
          list (timer_command CadenceTimerT);
  }.

  Definition CadenceHandlerResult_R
      {KeyA KeyB SigA SigB : Type}
      (Key_R : KeyA -> KeyB -> Prop) (Sig_R : SigA -> SigB -> Prop)
      (resultA :
        list (CadenceOutputT SigA) * CadenceByzantineData KeyA SigA *
          list (Validator * CadenceMessageT SigA))
      (resultB :
        list (CadenceOutputT SigB) * CadenceByzantineData KeyB SigB *
          list (Validator * CadenceMessageT SigB)) : Prop :=
    let '(outputsA, stateA, sentA) := resultA in
    let '(outputsB, stateB, sentB) := resultB in
    Forall2 (@CadenceOutput_R SigA SigB Sig_R) outputsA outputsB /\
    @McpByzantineData_R KeyA KeyB SigA SigB Key_R Sig_R stateA stateB /\
    Forall2 (@CadenceSentMessage_R SigA SigB Sig_R) sentA sentB.

  Definition CadenceTimerHandlerResult_R
      {KeyA KeyB SigA SigB : Type}
      (Key_R : KeyA -> KeyB -> Prop) (Sig_R : SigA -> SigB -> Prop)
      (resultA :
        list (CadenceOutputT SigA) * CadenceByzantineData KeyA SigA *
          list (Validator * CadenceMessageT SigA) *
          list (timer_command CadenceTimerT))
      (resultB :
        list (CadenceOutputT SigB) * CadenceByzantineData KeyB SigB *
          list (Validator * CadenceMessageT SigB) *
          list (timer_command CadenceTimerT)) : Prop :=
    let '(outputsA, stateA, sentA, timersA) := resultA in
    let '(outputsB, stateB, sentB, timersB) := resultB in
    Forall2 (@CadenceOutput_R SigA SigB Sig_R) outputsA outputsB /\
    @McpByzantineData_R KeyA KeyB SigA SigB Key_R Sig_R stateA stateB /\
    Forall2 (@CadenceSentMessage_R SigA SigB Sig_R) sentA sentB /\
    timersA = timersB.

  Definition Sign_R
      {KeyA KeyB SigA SigB : Type}
      (Key_R : KeyA -> KeyB -> Prop) (Sig_R : SigA -> SigB -> Prop)
      (signA : KeyA -> McpSigningPayload -> SigA)
      (signB : KeyB -> McpSigningPayload -> SigB) : Prop :=
    forall keyA keyB payload,
      Key_R keyA keyB -> Sig_R (signA keyA payload) (signB keyB payload).

  (** ParamCoq-style abstraction theorem for all Byzantine entry points. *)
  Record CadenceByzantineHandlerRelParametricity
      (handlers : CadenceByzantineHandlers) : Prop := {
    cadence_parametric_init_R :
      forall KeyA KeyB SigA SigB
        (Key_R : KeyA -> KeyB -> Prop)
        (Sig_R : SigA -> SigB -> Prop)
        keysA keysB validator,
        Forall2 Key_R keysA keysB ->
        @McpByzantineData_R KeyA KeyB SigA SigB Key_R Sig_R
          (@cadence_parametric_init handlers KeyA SigA keysA validator)
          (@cadence_parametric_init handlers KeyB SigB keysB validator);
    cadence_parametric_net_handler_R :
      forall KeyA KeyB SigA SigB
        (Key_R : KeyA -> KeyB -> Prop)
        (Sig_R : SigA -> SigB -> Prop)
        signA signB now me src msgA msgB stateA stateB,
        @Sign_R KeyA KeyB SigA SigB Key_R Sig_R signA signB ->
        @CadenceMessage_R SigA SigB Sig_R msgA msgB ->
        @McpByzantineData_R KeyA KeyB SigA SigB Key_R Sig_R stateA stateB ->
        @CadenceHandlerResult_R KeyA KeyB SigA SigB Key_R Sig_R
          (@cadence_parametric_net_handler
             handlers KeyA SigA signA now me src msgA stateA)
          (@cadence_parametric_net_handler
             handlers KeyB SigB signB now me src msgB stateB);
    cadence_parametric_input_handler_R :
      forall KeyA KeyB SigA SigB
        (Key_R : KeyA -> KeyB -> Prop)
        (Sig_R : SigA -> SigB -> Prop)
        signA signB me inputA inputB stateA stateB,
        @Sign_R KeyA KeyB SigA SigB Key_R Sig_R signA signB ->
        @CadenceInput_R SigA SigB Sig_R inputA inputB ->
        @McpByzantineData_R KeyA KeyB SigA SigB Key_R Sig_R stateA stateB ->
        @CadenceHandlerResult_R KeyA KeyB SigA SigB Key_R Sig_R
          (@cadence_parametric_input_handler
             handlers KeyA SigA signA me inputA stateA)
          (@cadence_parametric_input_handler
             handlers KeyB SigB signB me inputB stateB);
    cadence_parametric_startup_handler_R :
      forall KeyA KeyB SigA SigB
        (Key_R : KeyA -> KeyB -> Prop)
        (Sig_R : SigA -> SigB -> Prop)
        signA signB me stateA stateB,
        @Sign_R KeyA KeyB SigA SigB Key_R Sig_R signA signB ->
        @McpByzantineData_R KeyA KeyB SigA SigB Key_R Sig_R stateA stateB ->
        @CadenceTimerHandlerResult_R KeyA KeyB SigA SigB Key_R Sig_R
          (@cadence_parametric_startup_handler
             handlers KeyA SigA signA me stateA)
          (@cadence_parametric_startup_handler
             handlers KeyB SigB signB me stateB);
    cadence_parametric_timer_handler_R :
      forall KeyA KeyB SigA SigB
        (Key_R : KeyA -> KeyB -> Prop)
        (Sig_R : SigA -> SigB -> Prop)
        signA signB now me timer stateA stateB,
        @Sign_R KeyA KeyB SigA SigB Key_R Sig_R signA signB ->
        @McpByzantineData_R KeyA KeyB SigA SigB Key_R Sig_R stateA stateB ->
        @CadenceTimerHandlerResult_R KeyA KeyB SigA SigB Key_R Sig_R
          (@cadence_parametric_timer_handler
             handlers KeyA SigA signA now me timer stateA)
          (@cadence_parametric_timer_handler
             handlers KeyB SigB signB now me timer stateB);
  }.
End CadenceParametricity.
