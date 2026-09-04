(**
  Relational parametricity interface for Byzantine MCP/Cadence handlers.

  The executable MCP model currently treats Byzantine handlers as abstract pure
  functions.  For safety and the FastBlock part of liveness, that abstraction
  must not silently give Byzantine code access to honest signatures.  This file
  records the ParamCoq-style relational theorem shape that the final protocol
  wrapper should assume for Byzantine handlers.

  The intended model is the same one used for the Streamlet trial:

  - private keys and signatures are abstract types;
  - a Byzantine local state contains only the private keys supplied to that
    Byzantine validator plus signatures/messages it has already learned;
  - Byzantine handlers are polymorphic in the private-key and signature types;
  - they receive the public signing functions, but can call them only on keys
    present in their state;
  - the relational theorem below is what prevents handlers from manufacturing
    signatures that are not related to any available key or input signature.

  This file is interface/proof infrastructure.  It does not change the MCP
  protocol behavior by itself; the key-parametric public proof uses it to
  derive the concrete signature-authenticity lemmas needed by
  [mcp_theorem_statements].
*)

From Stdlib Require Import List.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".
Set Default Proof Using "All".

(**
  A deliberately simple Byzantine state shape.  The natural-number component
  can encode ordinary adversary bookkeeping.  The key list is the only source
  of signing authority, and the signature list can store signatures copied from
  received messages.  All non-abstract MCP data can be encoded in the numeric
  component or carried in messages, so this shape does not materially restrict
  the adversary for the signature-authenticity arguments.
*)
Definition McpByzantineData (PrivateKey Sig : Type) : Type :=
  nat * (list PrivateKey * list Sig).

Section McpParametricity.
  Context {Validator Payload Root Chunk MerkleProof Share
           FastCommitCert MvbaCert : Type}.

  Let SlotT : Type := @Slot Validator.
  Let EntryT : Type := @Entry Validator Root.
  Let ChunkMessageT (Sig : Type) : Type :=
    @ChunkMessage Validator Root Chunk MerkleProof Sig.
  Let VoteMessageT (Sig : Type) : Type :=
    @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let MetaBlockT (Sig : Type) : Type :=
    @MetaBlock Validator Root Sig.
  Let CommitVoteRecordT (Sig : Type) : Type :=
    @CommitVoteRecord Validator Root Share Sig.
  Let FallbackPathVoteRecordT (Sig : Type) : Type :=
    @FallbackPathVoteRecord Validator Sig.
  Let FallbackCommitVoteRecordT (Sig : Type) : Type :=
    @FallbackCommitVoteRecord Validator Root Share Sig.
  Let FallbackVoteMessageT (Sig : Type) : Type :=
    @FallbackVoteMessage Validator Root Sig.
  Let BufferedMcpMessageT (Sig : Type) : Type :=
    @BufferedMcpMessage Validator Root Chunk MerkleProof Share Sig.
  Let McpMessageT (Sig : Type) : Type :=
    @McpMessage Validator Root Chunk MerkleProof Share Sig
      FastCommitCert MvbaCert.
  Let McpInputT (Sig : Type) : Type :=
    @McpInput Validator Payload Root Sig MvbaCert.
  Let McpOutputT (Sig : Type) : Type :=
    @McpOutput Validator Payload Root Sig.

  Definition McpByzantineData_R
      {KeyA KeyB SigA SigB : Type}
      (Key_R : KeyA -> KeyB -> Prop)
      (Sig_R : SigA -> SigB -> Prop)
      (stA : McpByzantineData KeyA SigA)
      (stB : McpByzantineData KeyB SigB) : Prop :=
    fst stA = fst stB /\
    Forall2 Key_R (fst (snd stA)) (fst (snd stB)) /\
    Forall2 Sig_R (snd (snd stA)) (snd (snd stB)).

  Record SignedEntry_R
      {SigA SigB : Type}
      (Sig_R : SigA -> SigB -> Prop)
      (signedA : @SignedEntry Validator Root SigA)
      (signedB : @SignedEntry Validator Root SigB) : Prop := {
    signed_entry_entry_R :
      signed_entry_entry signedA = signed_entry_entry signedB;
    signed_entry_voter_R :
      signed_entry_voter signedA = signed_entry_voter signedB;
    signed_entry_signature_R :
      Sig_R (signed_entry_signature signedA)
        (signed_entry_signature signedB);
  }.

  Record ChunkHeader_R
      {SigA SigB : Type}
      (Sig_R : SigA -> SigB -> Prop)
      (headerA : @ChunkHeader Validator Root SigA)
      (headerB : @ChunkHeader Validator Root SigB) : Prop := {
    chunk_header_slot_R :
      chunk_header_slot headerA = chunk_header_slot headerB;
    chunk_header_proposer_R :
      chunk_header_proposer headerA = chunk_header_proposer headerB;
    chunk_header_root_R :
      chunk_header_root headerA = chunk_header_root headerB;
    chunk_header_signature_R :
      Sig_R (chunk_header_signature headerA)
        (chunk_header_signature headerB);
  }.

  Record ChunkMessage_R
      {SigA SigB : Type}
      (Sig_R : SigA -> SigB -> Prop)
      (chunkA : ChunkMessageT SigA)
      (chunkB : ChunkMessageT SigB) : Prop := {
    chunk_message_header_R :
      @ChunkHeader_R SigA SigB Sig_R
        (chunk_message_header chunkA) (chunk_message_header chunkB);
    chunk_message_recipient_R :
      chunk_message_recipient chunkA = chunk_message_recipient chunkB;
    chunk_message_chunk_R :
      chunk_message_chunk chunkA = chunk_message_chunk chunkB;
    chunk_message_proof_R :
      chunk_message_proof chunkA = chunk_message_proof chunkB;
  }.

  Record VoteMessage_R
      {SigA SigB : Type}
      (Sig_R : SigA -> SigB -> Prop)
      (voteA : VoteMessageT SigA)
      (voteB : VoteMessageT SigB) : Prop := {
    vote_message_slot_R :
      vote_message_slot voteA = vote_message_slot voteB;
    vote_message_voter_R :
      vote_message_voter voteA = vote_message_voter voteB;
    vote_message_entries_R :
      Forall2 (@SignedEntry_R SigA SigB Sig_R)
        (vote_message_entries voteA) (vote_message_entries voteB);
    vote_message_chunks_R :
      Forall2 (@ChunkMessage_R SigA SigB Sig_R)
        (vote_message_chunks voteA) (vote_message_chunks voteB);
  }.

  Definition option_sig_R
      {SigA SigB : Type}
      (Sig_R : SigA -> SigB -> Prop)
      (sigA : option SigA) (sigB : option SigB) : Prop :=
    match sigA, sigB with
    | Some xA, Some xB => Sig_R xA xB
    | None, None => True
    | _, _ => False
    end.

  Definition option_list_R
      {A B : Type} (R : A -> B -> Prop)
      (xs : option (list A)) (ys : option (list B)) : Prop :=
    match xs, ys with
    | Some xs', Some ys' => Forall2 R xs' ys'
    | None, None => True
    | _, _ => False
    end.

  Inductive Evidence_R
      {SigA SigB : Type}
      (Sig_R : SigA -> SigB -> Prop)
      : @Evidence Validator Root SigA ->
        @Evidence Validator Root SigB -> Prop :=
  | EvidenceFastQC_R :
      forall entry votesA votesB,
        Forall2 (@SignedEntry_R SigA SigB Sig_R) votesA votesB ->
        Evidence_R
          (EvidenceFastQC entry votesA)
          (EvidenceFastQC entry votesB)
  | EvidenceFallbackSigned_R :
      forall entry voter sigA sigB proposer_sigA proposer_sigB,
        Sig_R sigA sigB ->
        option_sig_R Sig_R proposer_sigA proposer_sigB ->
        Evidence_R
          (EvidenceFallbackSigned entry voter sigA proposer_sigA)
          (EvidenceFallbackSigned entry voter sigB proposer_sigB)
  | EvidenceFallbackQC_R :
      forall entry votesA votesB,
        Forall2 (@SignedEntry_R SigA SigB Sig_R) votesA votesB ->
        Evidence_R
          (EvidenceFallbackQC entry votesA)
          (EvidenceFallbackQC entry votesB)
  | EvidenceEquivCert_R :
      forall slot proposer root1 sig1A sig1B root2 sig2A sig2B,
        Sig_R sig1A sig1B ->
        Sig_R sig2A sig2B ->
        Evidence_R
          (EvidenceEquivCert slot proposer root1 sig1A root2 sig2A)
          (EvidenceEquivCert slot proposer root1 sig1B root2 sig2B).

  Definition EvidenceItem_R
      {SigA SigB : Type}
      (Sig_R : SigA -> SigB -> Prop)
      (itemA : Validator * @Evidence Validator Root SigA)
      (itemB : Validator * @Evidence Validator Root SigB) : Prop :=
    fst itemA = fst itemB /\
    @Evidence_R SigA SigB Sig_R (snd itemA) (snd itemB).

  Record FallbackPathVoteRecord_R
      {SigA SigB : Type}
      (Sig_R : SigA -> SigB -> Prop)
      (voteA : FallbackPathVoteRecordT SigA)
      (voteB : FallbackPathVoteRecordT SigB) : Prop := {
    fallback_path_vote_slot_R :
      fallback_path_vote_slot voteA = fallback_path_vote_slot voteB;
    fallback_path_vote_voter_R :
      fallback_path_vote_voter voteA = fallback_path_vote_voter voteB;
    fallback_path_vote_signature_R :
      Sig_R
        (fallback_path_vote_signature voteA)
        (fallback_path_vote_signature voteB);
  }.

  Record MetaBlock_R
      {SigA SigB : Type}
      (Sig_R : SigA -> SigB -> Prop)
      (mbA : MetaBlockT SigA)
      (mbB : MetaBlockT SigB) : Prop := {
    metablock_slot_R :
      metablock_slot mbA = metablock_slot mbB;
    metablock_evidence_R :
      Forall2 (@EvidenceItem_R SigA SigB Sig_R)
        (metablock_evidence mbA) (metablock_evidence mbB);
    metablock_fallback_certificate_R :
      option_list_R (@FallbackPathVoteRecord_R SigA SigB Sig_R)
        (metablock_fallback_certificate mbA)
        (metablock_fallback_certificate mbB);
  }.

  Record CommitVoteRecord_R
      {SigA SigB : Type}
      (Sig_R : SigA -> SigB -> Prop)
      (voteA : CommitVoteRecordT SigA)
      (voteB : CommitVoteRecordT SigB) : Prop := {
    commit_vote_slot_R :
      commit_vote_slot voteA = commit_vote_slot voteB;
    commit_vote_voter_R :
      commit_vote_voter voteA = commit_vote_voter voteB;
    commit_vote_entries_R :
      commit_vote_entries voteA = commit_vote_entries voteB;
    commit_vote_signature_R :
      Sig_R (commit_vote_signature voteA)
        (commit_vote_signature voteB);
    commit_vote_share_R :
      commit_vote_share voteA = commit_vote_share voteB;
  }.

  Record FallbackVoteMessage_R
      {SigA SigB : Type}
      (Sig_R : SigA -> SigB -> Prop)
      (voteA : FallbackVoteMessageT SigA)
      (voteB : FallbackVoteMessageT SigB) : Prop := {
    fallback_vote_slot_R :
      fallback_vote_slot voteA = fallback_vote_slot voteB;
    fallback_vote_voter_R :
      fallback_vote_voter voteA = fallback_vote_voter voteB;
    fallback_vote_signature_R :
      Sig_R (fallback_vote_signature voteA)
        (fallback_vote_signature voteB);
    fallback_vote_evidence_R :
      Forall2 (@EvidenceItem_R SigA SigB Sig_R)
        (fallback_vote_evidence voteA) (fallback_vote_evidence voteB);
  }.

  Record FallbackCommitVoteRecord_R
      {SigA SigB : Type}
      (Sig_R : SigA -> SigB -> Prop)
      (voteA : FallbackCommitVoteRecordT SigA)
      (voteB : FallbackCommitVoteRecordT SigB) : Prop := {
    fallback_commit_vote_slot_R :
      fallback_commit_vote_slot voteA = fallback_commit_vote_slot voteB;
    fallback_commit_vote_voter_R :
      fallback_commit_vote_voter voteA = fallback_commit_vote_voter voteB;
    fallback_commit_vote_entries_R :
      fallback_commit_vote_entries voteA =
      fallback_commit_vote_entries voteB;
    fallback_commit_vote_domain_signature_R :
      Sig_R
        (fallback_commit_vote_domain_signature voteA)
        (fallback_commit_vote_domain_signature voteB);
    fallback_commit_vote_entries_signature_R :
      Sig_R
        (fallback_commit_vote_entries_signature voteA)
        (fallback_commit_vote_entries_signature voteB);
    fallback_commit_vote_share_R :
      fallback_commit_vote_share voteA =
      fallback_commit_vote_share voteB;
  }.

  Inductive BufferedMcpMessage_R
      {SigA SigB : Type}
      (Sig_R : SigA -> SigB -> Prop)
      : BufferedMcpMessageT SigA -> BufferedMcpMessageT SigB -> Prop :=
  | BufferedVote_R :
      forall voteA voteB,
        @VoteMessage_R SigA SigB Sig_R voteA voteB ->
        BufferedMcpMessage_R
          (BufferedVote voteA) (BufferedVote voteB)
  | BufferedFastBlock_R :
      forall s mbA mbB,
        @MetaBlock_R SigA SigB Sig_R mbA mbB ->
        BufferedMcpMessage_R
          (BufferedFastBlock s mbA) (BufferedFastBlock s mbB)
  | BufferedCommitVote_R :
      forall voteA voteB,
        @CommitVoteRecord_R SigA SigB Sig_R voteA voteB ->
        BufferedMcpMessage_R
          (BufferedCommitVote voteA) (BufferedCommitVote voteB)
  | BufferedFallbackVote_R :
      forall voteA voteB,
        @FallbackVoteMessage_R SigA SigB Sig_R voteA voteB ->
        BufferedMcpMessage_R
          (BufferedFallbackVote voteA) (BufferedFallbackVote voteB)
  | BufferedFallbackCommitVote_R :
      forall voteA voteB,
        @FallbackCommitVoteRecord_R SigA SigB Sig_R voteA voteB ->
        BufferedMcpMessage_R
          (BufferedFallbackCommitVote voteA)
          (BufferedFallbackCommitVote voteB).

  Inductive McpMessage_R
      {SigA SigB : Type}
      (Sig_R : SigA -> SigB -> Prop)
      : McpMessageT SigA -> McpMessageT SigB -> Prop :=
  | MMsgChunk_R :
      forall chunkA chunkB,
        @ChunkMessage_R SigA SigB Sig_R chunkA chunkB ->
        McpMessage_R (MMsgChunk chunkA) (MMsgChunk chunkB)
  | MMsgVote_R :
      forall voteA voteB,
        @VoteMessage_R SigA SigB Sig_R voteA voteB ->
        McpMessage_R (MMsgVote voteA) (MMsgVote voteB)
  | MMsgFastBlock_R :
      forall s mbA mbB,
        @MetaBlock_R SigA SigB Sig_R mbA mbB ->
        McpMessage_R (MMsgFastBlock s mbA) (MMsgFastBlock s mbB)
  | MMsgCommitVote_R :
      forall voteA voteB,
        @CommitVoteRecord_R SigA SigB Sig_R voteA voteB ->
        McpMessage_R (MMsgCommitVote voteA) (MMsgCommitVote voteB)
  | MMsgFastCommitQC_R :
      forall s entries cert,
        McpMessage_R
          (MMsgFastCommitQC s entries cert)
          (MMsgFastCommitQC s entries cert)
  | MMsgFallbackVote_R :
      forall voteA voteB,
        @FallbackVoteMessage_R SigA SigB Sig_R voteA voteB ->
        McpMessage_R (MMsgFallbackVote voteA) (MMsgFallbackVote voteB)
  | MMsgFallbackCommitVote_R :
      forall voteA voteB,
        @FallbackCommitVoteRecord_R SigA SigB Sig_R voteA voteB ->
        McpMessage_R
          (MMsgFallbackCommitVote voteA)
          (MMsgFallbackCommitVote voteB)
  | MMsgFallbackCommitQC_R :
      forall s entries certA certB,
        Forall2
          (@FallbackCommitVoteRecord_R SigA SigB Sig_R)
          certA certB ->
        McpMessage_R
          (MMsgFallbackCommitQC s entries certA)
          (MMsgFallbackCommitQC s entries certB)
  | MMsgCommit_R :
      forall s mbA mbB cert,
        @MetaBlock_R SigA SigB Sig_R mbA mbB ->
        McpMessage_R
          (MMsgCommit s mbA cert)
          (MMsgCommit s mbB cert)
  | MMsgBufferedReplay_R :
      forall original_src bufferedA bufferedB,
        @BufferedMcpMessage_R SigA SigB Sig_R bufferedA bufferedB ->
        McpMessage_R
          (MMsgBufferedReplay original_src bufferedA)
          (MMsgBufferedReplay original_src bufferedB).

  Inductive McpInput_R
      {SigA SigB : Type}
      (Sig_R : SigA -> SigB -> Prop)
      : McpInputT SigA -> McpInputT SigB -> Prop :=
  | MInputProposal_R :
      forall proposal,
        McpInput_R (MInputProposal proposal) (MInputProposal proposal)
  | MInputOpenSlot_R :
      forall s,
        McpInput_R (MInputOpenSlot s) (MInputOpenSlot s)
  | MInputMvbaDecision_R :
      forall s mbA mbB cert,
        @MetaBlock_R SigA SigB Sig_R mbA mbB ->
        McpInput_R
          (MInputMvbaDecision s mbA cert)
          (MInputMvbaDecision s mbB cert).

  Inductive McpOutput_R
      {SigA SigB : Type}
      (Sig_R : SigA -> SigB -> Prop)
      : McpOutputT SigA -> McpOutputT SigB -> Prop :=
  | MOutputFinalized_R :
      forall pv,
        McpOutput_R (MOutputFinalized pv) (MOutputFinalized pv)
  | MOutputLog_R :
      forall log,
        McpOutput_R (MOutputLog log) (MOutputLog log)
  | MOutputSpeculative_R :
      forall pv,
        McpOutput_R (MOutputSpeculative pv) (MOutputSpeculative pv)
  | MOutputOpened_R :
      forall s,
        McpOutput_R (MOutputOpened s) (MOutputOpened s)
  | MOutputCompleted_R :
      forall slot_number,
        McpOutput_R
          (MOutputCompleted slot_number)
          (MOutputCompleted slot_number)
  | MOutputMvbaPropose_R :
      forall s mbA mbB,
        @MetaBlock_R SigA SigB Sig_R mbA mbB ->
        McpOutput_R
          (MOutputMvbaPropose s mbA)
          (MOutputMvbaPropose s mbB).

  Definition SentMessage_R
      {SigA SigB : Type}
      (Sig_R : SigA -> SigB -> Prop)
      (xA : Validator * McpMessageT SigA)
      (xB : Validator * McpMessageT SigB) : Prop :=
    fst xA = fst xB /\
    @McpMessage_R SigA SigB Sig_R (snd xA) (snd xB).

  Definition SignProposalRoot_R
      {KeyA KeyB SigA SigB : Type}
      (Key_R : KeyA -> KeyB -> Prop)
      (Sig_R : SigA -> SigB -> Prop)
      (signA : KeyA -> SlotT -> Root -> SigA)
      (signB : KeyB -> SlotT -> Root -> SigB) : Prop :=
    forall keyA keyB slot root,
      Key_R keyA keyB ->
      Sig_R (signA keyA slot root) (signB keyB slot root).

  Definition SignEntry_R
      {KeyA KeyB SigA SigB : Type}
      (Key_R : KeyA -> KeyB -> Prop)
      (Sig_R : SigA -> SigB -> Prop)
      (signA : KeyA -> EntryT -> SigA)
      (signB : KeyB -> EntryT -> SigB) : Prop :=
    forall keyA keyB entry,
      Key_R keyA keyB ->
      Sig_R (signA keyA entry) (signB keyB entry).

  Definition SignFallbackSlot_R
      {KeyA KeyB SigA SigB : Type}
      (Key_R : KeyA -> KeyB -> Prop)
      (Sig_R : SigA -> SigB -> Prop)
      (signA : KeyA -> SlotT -> SigA)
      (signB : KeyB -> SlotT -> SigB) : Prop :=
    forall keyA keyB slot,
      Key_R keyA keyB ->
      Sig_R (signA keyA slot) (signB keyB slot).

  Definition SignCommitEntries_R
      {KeyA KeyB SigA SigB : Type}
      (Key_R : KeyA -> KeyB -> Prop)
      (Sig_R : SigA -> SigB -> Prop)
      (signA : KeyA -> SlotT -> list EntryT -> SigA)
      (signB : KeyB -> SlotT -> list EntryT -> SigB) : Prop :=
    forall keyA keyB slot entries,
      Key_R keyA keyB ->
      Sig_R (signA keyA slot entries) (signB keyB slot entries).

  Record McpSigningHooks_R
      {KeyA KeyB SigA SigB : Type}
      (Key_R : KeyA -> KeyB -> Prop)
      (Sig_R : SigA -> SigB -> Prop)
      (sign_proposal_rootA : KeyA -> SlotT -> Root -> SigA)
      (sign_proposal_rootB : KeyB -> SlotT -> Root -> SigB)
      (sign_entryA : KeyA -> EntryT -> SigA)
      (sign_entryB : KeyB -> EntryT -> SigB)
      (sign_fallback_entryA : KeyA -> EntryT -> SigA)
      (sign_fallback_entryB : KeyB -> EntryT -> SigB)
      (sign_fallback_slotA : KeyA -> SlotT -> SigA)
      (sign_fallback_slotB : KeyB -> SlotT -> SigB)
      (sign_commit_entriesA : KeyA -> SlotT -> list EntryT -> SigA)
      (sign_commit_entriesB : KeyB -> SlotT -> list EntryT -> SigB)
      : Prop := {
    sign_proposal_root_R :
      @SignProposalRoot_R KeyA KeyB SigA SigB Key_R Sig_R
        sign_proposal_rootA sign_proposal_rootB;
    sign_entry_R :
      @SignEntry_R KeyA KeyB SigA SigB Key_R Sig_R
        sign_entryA sign_entryB;
    sign_fallback_entry_R :
      @SignEntry_R KeyA KeyB SigA SigB Key_R Sig_R
        sign_fallback_entryA sign_fallback_entryB;
    sign_fallback_slot_R :
      @SignFallbackSlot_R KeyA KeyB SigA SigB Key_R Sig_R
        sign_fallback_slotA sign_fallback_slotB;
    sign_commit_entries_R :
      @SignCommitEntries_R KeyA KeyB SigA SigB Key_R Sig_R
        sign_commit_entriesA sign_commit_entriesB;
  }.

  Record McpVerifierHooks_R
      {SigA SigB : Type}
      (Sig_R : SigA -> SigB -> Prop)
      (valid_chunk_messageA : ChunkMessageT SigA -> bool)
      (valid_chunk_messageB : ChunkMessageT SigB -> bool)
      (valid_vote_messageA : Validator -> VoteMessageT SigA -> bool)
      (valid_vote_messageB : Validator -> VoteMessageT SigB -> bool)
      (valid_fast_metablockA : MetaBlockT SigA -> bool)
      (valid_fast_metablockB : MetaBlockT SigB -> bool)
      (valid_commit_voteA : Validator -> CommitVoteRecordT SigA -> bool)
      (valid_commit_voteB : Validator -> CommitVoteRecordT SigB -> bool)
      (valid_fallback_voteA : Validator -> FallbackVoteMessageT SigA -> bool)
      (valid_fallback_voteB : Validator -> FallbackVoteMessageT SigB -> bool)
      (valid_mvba_inputA : MetaBlockT SigA -> bool)
      (valid_mvba_inputB : MetaBlockT SigB -> bool)
      (valid_mvba_certificateA : MetaBlockT SigA -> MvbaCert -> bool)
      (valid_mvba_certificateB : MetaBlockT SigB -> MvbaCert -> bool)
      : Prop := {
    valid_chunk_message_R :
      forall chunkA chunkB,
        @ChunkMessage_R SigA SigB Sig_R chunkA chunkB ->
        valid_chunk_messageA chunkA = valid_chunk_messageB chunkB;
    valid_vote_message_R :
      forall voter voteA voteB,
        @VoteMessage_R SigA SigB Sig_R voteA voteB ->
        valid_vote_messageA voter voteA = valid_vote_messageB voter voteB;
    valid_fast_metablock_R :
      forall mbA mbB,
        @MetaBlock_R SigA SigB Sig_R mbA mbB ->
        valid_fast_metablockA mbA = valid_fast_metablockB mbB;
    valid_commit_vote_R :
      forall voter voteA voteB,
        @CommitVoteRecord_R SigA SigB Sig_R voteA voteB ->
        valid_commit_voteA voter voteA = valid_commit_voteB voter voteB;
    valid_fallback_vote_R :
      forall voter voteA voteB,
        @FallbackVoteMessage_R SigA SigB Sig_R voteA voteB ->
        valid_fallback_voteA voter voteA = valid_fallback_voteB voter voteB;
    valid_mvba_input_R :
      forall mbA mbB,
        @MetaBlock_R SigA SigB Sig_R mbA mbB ->
        valid_mvba_inputA mbA = valid_mvba_inputB mbB;
    valid_mvba_certificate_R :
      forall mbA mbB cert,
        @MetaBlock_R SigA SigB Sig_R mbA mbB ->
        valid_mvba_certificateA mbA cert =
          valid_mvba_certificateB mbB cert;
  }.

  Definition McpHandlerResult_R
      {KeyA KeyB SigA SigB : Type}
      (Key_R : KeyA -> KeyB -> Prop)
      (Sig_R : SigA -> SigB -> Prop)
      (rA : list (McpOutputT SigA) * McpByzantineData KeyA SigA *
            list (Validator * McpMessageT SigA))
      (rB : list (McpOutputT SigB) * McpByzantineData KeyB SigB *
            list (Validator * McpMessageT SigB)) : Prop :=
    let '(outsA, stA, sentA) := rA in
    let '(outsB, stB, sentB) := rB in
    Forall2 (@McpOutput_R SigA SigB Sig_R) outsA outsB /\
    @McpByzantineData_R KeyA KeyB SigA SigB Key_R Sig_R stA stB /\
    Forall2 (@SentMessage_R SigA SigB Sig_R) sentA sentB.

  Definition McpTimerHandlerResult_R
      {KeyA KeyB SigA SigB : Type}
      (Key_R : KeyA -> KeyB -> Prop)
      (Sig_R : SigA -> SigB -> Prop)
      (rA : list (McpOutputT SigA) * McpByzantineData KeyA SigA *
            list (Validator * McpMessageT SigA) *
            list (timer_command (@McpTimer Validator)))
      (rB : list (McpOutputT SigB) * McpByzantineData KeyB SigB *
            list (Validator * McpMessageT SigB) *
            list (timer_command (@McpTimer Validator))) : Prop :=
    let '(outsA, stA, sentA, timersA) := rA in
    let '(outsB, stB, sentB, timersB) := rB in
    Forall2 (@McpOutput_R SigA SigB Sig_R) outsA outsB /\
    @McpByzantineData_R KeyA KeyB SigA SigB Key_R Sig_R stA stB /\
    Forall2 (@SentMessage_R SigA SigB Sig_R) sentA sentB /\
    timersA = timersB.

  Section HandlerTheorems.
    Variable byzantine_init :
      forall PrivateKey Sig : Type,
        list PrivateKey -> Validator -> McpByzantineData PrivateKey Sig.
    Variable byzantine_net_handler :
      forall PrivateKey Sig : Type,
        (PrivateKey -> SlotT -> Root -> Sig) ->
        (PrivateKey -> EntryT -> Sig) ->
        (PrivateKey -> EntryT -> Sig) ->
        (PrivateKey -> SlotT -> Sig) ->
        (PrivateKey -> SlotT -> list EntryT -> Sig) ->
        (ChunkMessageT Sig -> bool) ->
        (Validator -> VoteMessageT Sig -> bool) ->
        (MetaBlockT Sig -> bool) ->
        (Validator -> CommitVoteRecordT Sig -> bool) ->
        (Validator -> FallbackVoteMessageT Sig -> bool) ->
        (MetaBlockT Sig -> bool) ->
        (MetaBlockT Sig -> MvbaCert -> bool) ->
        Validator -> Validator -> McpMessageT Sig ->
        McpByzantineData PrivateKey Sig ->
        list (McpOutputT Sig) * McpByzantineData PrivateKey Sig *
          list (Validator * McpMessageT Sig).
    Variable byzantine_input_handler :
      forall PrivateKey Sig : Type,
        (PrivateKey -> SlotT -> Root -> Sig) ->
        (PrivateKey -> EntryT -> Sig) ->
        (PrivateKey -> EntryT -> Sig) ->
        (PrivateKey -> SlotT -> Sig) ->
        (PrivateKey -> SlotT -> list EntryT -> Sig) ->
        (ChunkMessageT Sig -> bool) ->
        (Validator -> VoteMessageT Sig -> bool) ->
        (MetaBlockT Sig -> bool) ->
        (Validator -> CommitVoteRecordT Sig -> bool) ->
        (Validator -> FallbackVoteMessageT Sig -> bool) ->
        (MetaBlockT Sig -> bool) ->
        (MetaBlockT Sig -> MvbaCert -> bool) ->
        Validator -> McpInputT Sig ->
        McpByzantineData PrivateKey Sig ->
        list (McpOutputT Sig) * McpByzantineData PrivateKey Sig *
          list (Validator * McpMessageT Sig).
    Variable byzantine_startup_handler :
      forall PrivateKey Sig : Type,
        (PrivateKey -> SlotT -> Root -> Sig) ->
        (PrivateKey -> EntryT -> Sig) ->
        (PrivateKey -> EntryT -> Sig) ->
        (PrivateKey -> SlotT -> Sig) ->
        (PrivateKey -> SlotT -> list EntryT -> Sig) ->
        (ChunkMessageT Sig -> bool) ->
        (Validator -> VoteMessageT Sig -> bool) ->
        (MetaBlockT Sig -> bool) ->
        (Validator -> CommitVoteRecordT Sig -> bool) ->
        (Validator -> FallbackVoteMessageT Sig -> bool) ->
        (MetaBlockT Sig -> bool) ->
        (MetaBlockT Sig -> MvbaCert -> bool) ->
        Validator -> McpByzantineData PrivateKey Sig ->
        list (McpOutputT Sig) * McpByzantineData PrivateKey Sig *
          list (Validator * McpMessageT Sig) *
          list (timer_command (@McpTimer Validator)).
    Variable byzantine_timer_handler :
      forall PrivateKey Sig : Type,
        (PrivateKey -> SlotT -> Root -> Sig) ->
        (PrivateKey -> EntryT -> Sig) ->
        (PrivateKey -> EntryT -> Sig) ->
        (PrivateKey -> SlotT -> Sig) ->
        (PrivateKey -> SlotT -> list EntryT -> Sig) ->
        (ChunkMessageT Sig -> bool) ->
        (Validator -> VoteMessageT Sig -> bool) ->
        (MetaBlockT Sig -> bool) ->
        (Validator -> CommitVoteRecordT Sig -> bool) ->
        (Validator -> FallbackVoteMessageT Sig -> bool) ->
        (MetaBlockT Sig -> bool) ->
        (MetaBlockT Sig -> MvbaCert -> bool) ->
        Validator -> @McpTimer Validator ->
        McpByzantineData PrivateKey Sig ->
        list (McpOutputT Sig) * McpByzantineData PrivateKey Sig *
          list (Validator * McpMessageT Sig) *
          list (timer_command (@McpTimer Validator)).

    Record McpByzantineHandlerRelParametricity : Prop := {
      mcp_byzantine_init_R :
        forall KeyA KeyB SigA SigB
          (Key_R : KeyA -> KeyB -> Prop)
          (Sig_R : SigA -> SigB -> Prop)
          keysA keysB v,
          Forall2 Key_R keysA keysB ->
          @McpByzantineData_R
            KeyA KeyB SigA SigB Key_R Sig_R
            (@byzantine_init KeyA SigA keysA v)
            (@byzantine_init KeyB SigB keysB v);
      mcp_byzantine_net_handler_R :
        forall KeyA KeyB SigA SigB
          (Key_R : KeyA -> KeyB -> Prop)
          (Sig_R : SigA -> SigB -> Prop)
          sign_proposal_rootA sign_proposal_rootB
          sign_entryA sign_entryB
          sign_fallback_entryA sign_fallback_entryB
          sign_fallback_slotA sign_fallback_slotB
          sign_commit_entriesA sign_commit_entriesB
          valid_chunk_messageA valid_chunk_messageB
          valid_vote_messageA valid_vote_messageB
          valid_fast_metablockA valid_fast_metablockB
          valid_commit_voteA valid_commit_voteB
          valid_fallback_voteA valid_fallback_voteB
          valid_mvba_inputA valid_mvba_inputB
          valid_mvba_certificateA valid_mvba_certificateB
          me src msgA msgB stA stB,
          @McpSigningHooks_R
            KeyA KeyB SigA SigB Key_R Sig_R
            sign_proposal_rootA sign_proposal_rootB
            sign_entryA sign_entryB
            sign_fallback_entryA sign_fallback_entryB
            sign_fallback_slotA sign_fallback_slotB
            sign_commit_entriesA sign_commit_entriesB ->
          @McpVerifierHooks_R
            SigA SigB Sig_R
            valid_chunk_messageA valid_chunk_messageB
            valid_vote_messageA valid_vote_messageB
            valid_fast_metablockA valid_fast_metablockB
            valid_commit_voteA valid_commit_voteB
            valid_fallback_voteA valid_fallback_voteB
            valid_mvba_inputA valid_mvba_inputB
            valid_mvba_certificateA valid_mvba_certificateB ->
          @McpMessage_R SigA SigB Sig_R msgA msgB ->
          @McpByzantineData_R
            KeyA KeyB SigA SigB Key_R Sig_R stA stB ->
          @McpHandlerResult_R KeyA KeyB SigA SigB Key_R Sig_R
            (@byzantine_net_handler
               KeyA SigA
               sign_proposal_rootA sign_entryA sign_fallback_entryA
               sign_fallback_slotA sign_commit_entriesA
               valid_chunk_messageA valid_vote_messageA
               valid_fast_metablockA valid_commit_voteA valid_fallback_voteA
               valid_mvba_inputA valid_mvba_certificateA me src msgA stA)
            (@byzantine_net_handler
               KeyB SigB
               sign_proposal_rootB sign_entryB sign_fallback_entryB
               sign_fallback_slotB sign_commit_entriesB
               valid_chunk_messageB valid_vote_messageB
               valid_fast_metablockB valid_commit_voteB valid_fallback_voteB
               valid_mvba_inputB valid_mvba_certificateB me src msgB stB);
      mcp_byzantine_input_handler_R :
        forall KeyA KeyB SigA SigB
          (Key_R : KeyA -> KeyB -> Prop)
          (Sig_R : SigA -> SigB -> Prop)
          sign_proposal_rootA sign_proposal_rootB
          sign_entryA sign_entryB
          sign_fallback_entryA sign_fallback_entryB
          sign_fallback_slotA sign_fallback_slotB
          sign_commit_entriesA sign_commit_entriesB
          valid_chunk_messageA valid_chunk_messageB
          valid_vote_messageA valid_vote_messageB
          valid_fast_metablockA valid_fast_metablockB
          valid_commit_voteA valid_commit_voteB
          valid_fallback_voteA valid_fallback_voteB
          valid_mvba_inputA valid_mvba_inputB
          valid_mvba_certificateA valid_mvba_certificateB
          me inpA inpB stA stB,
          @McpSigningHooks_R
            KeyA KeyB SigA SigB Key_R Sig_R
            sign_proposal_rootA sign_proposal_rootB
            sign_entryA sign_entryB
            sign_fallback_entryA sign_fallback_entryB
            sign_fallback_slotA sign_fallback_slotB
            sign_commit_entriesA sign_commit_entriesB ->
          @McpVerifierHooks_R
            SigA SigB Sig_R
            valid_chunk_messageA valid_chunk_messageB
            valid_vote_messageA valid_vote_messageB
            valid_fast_metablockA valid_fast_metablockB
            valid_commit_voteA valid_commit_voteB
            valid_fallback_voteA valid_fallback_voteB
            valid_mvba_inputA valid_mvba_inputB
            valid_mvba_certificateA valid_mvba_certificateB ->
          @McpInput_R SigA SigB Sig_R inpA inpB ->
          @McpByzantineData_R
            KeyA KeyB SigA SigB Key_R Sig_R stA stB ->
          @McpHandlerResult_R KeyA KeyB SigA SigB Key_R Sig_R
            (@byzantine_input_handler
               KeyA SigA
               sign_proposal_rootA sign_entryA sign_fallback_entryA
               sign_fallback_slotA sign_commit_entriesA
               valid_chunk_messageA valid_vote_messageA
               valid_fast_metablockA valid_commit_voteA valid_fallback_voteA
               valid_mvba_inputA valid_mvba_certificateA me inpA stA)
            (@byzantine_input_handler
               KeyB SigB
               sign_proposal_rootB sign_entryB sign_fallback_entryB
               sign_fallback_slotB sign_commit_entriesB
               valid_chunk_messageB valid_vote_messageB
               valid_fast_metablockB valid_commit_voteB valid_fallback_voteB
               valid_mvba_inputB valid_mvba_certificateB me inpB stB);
      mcp_byzantine_startup_handler_R :
        forall KeyA KeyB SigA SigB
          (Key_R : KeyA -> KeyB -> Prop)
          (Sig_R : SigA -> SigB -> Prop)
          sign_proposal_rootA sign_proposal_rootB
          sign_entryA sign_entryB
          sign_fallback_entryA sign_fallback_entryB
          sign_fallback_slotA sign_fallback_slotB
          sign_commit_entriesA sign_commit_entriesB
          valid_chunk_messageA valid_chunk_messageB
          valid_vote_messageA valid_vote_messageB
          valid_fast_metablockA valid_fast_metablockB
          valid_commit_voteA valid_commit_voteB
          valid_fallback_voteA valid_fallback_voteB
          valid_mvba_inputA valid_mvba_inputB
          valid_mvba_certificateA valid_mvba_certificateB
          me stA stB,
          @McpSigningHooks_R
            KeyA KeyB SigA SigB Key_R Sig_R
            sign_proposal_rootA sign_proposal_rootB
            sign_entryA sign_entryB
            sign_fallback_entryA sign_fallback_entryB
            sign_fallback_slotA sign_fallback_slotB
            sign_commit_entriesA sign_commit_entriesB ->
          @McpVerifierHooks_R
            SigA SigB Sig_R
            valid_chunk_messageA valid_chunk_messageB
            valid_vote_messageA valid_vote_messageB
            valid_fast_metablockA valid_fast_metablockB
            valid_commit_voteA valid_commit_voteB
            valid_fallback_voteA valid_fallback_voteB
            valid_mvba_inputA valid_mvba_inputB
            valid_mvba_certificateA valid_mvba_certificateB ->
          @McpByzantineData_R
            KeyA KeyB SigA SigB Key_R Sig_R stA stB ->
          @McpTimerHandlerResult_R
            KeyA KeyB SigA SigB Key_R Sig_R
            (@byzantine_startup_handler
               KeyA SigA
               sign_proposal_rootA sign_entryA sign_fallback_entryA
               sign_fallback_slotA sign_commit_entriesA
               valid_chunk_messageA valid_vote_messageA
               valid_fast_metablockA valid_commit_voteA valid_fallback_voteA
               valid_mvba_inputA valid_mvba_certificateA me stA)
            (@byzantine_startup_handler
               KeyB SigB
               sign_proposal_rootB sign_entryB sign_fallback_entryB
               sign_fallback_slotB sign_commit_entriesB
               valid_chunk_messageB valid_vote_messageB
               valid_fast_metablockB valid_commit_voteB valid_fallback_voteB
               valid_mvba_inputB valid_mvba_certificateB me stB);
      mcp_byzantine_timer_handler_R :
        forall KeyA KeyB SigA SigB
          (Key_R : KeyA -> KeyB -> Prop)
          (Sig_R : SigA -> SigB -> Prop)
          sign_proposal_rootA sign_proposal_rootB
          sign_entryA sign_entryB
          sign_fallback_entryA sign_fallback_entryB
          sign_fallback_slotA sign_fallback_slotB
          sign_commit_entriesA sign_commit_entriesB
          valid_chunk_messageA valid_chunk_messageB
          valid_vote_messageA valid_vote_messageB
          valid_fast_metablockA valid_fast_metablockB
          valid_commit_voteA valid_commit_voteB
          valid_fallback_voteA valid_fallback_voteB
          valid_mvba_inputA valid_mvba_inputB
          valid_mvba_certificateA valid_mvba_certificateB
          me timer stA stB,
          @McpSigningHooks_R
            KeyA KeyB SigA SigB Key_R Sig_R
            sign_proposal_rootA sign_proposal_rootB
            sign_entryA sign_entryB
            sign_fallback_entryA sign_fallback_entryB
            sign_fallback_slotA sign_fallback_slotB
            sign_commit_entriesA sign_commit_entriesB ->
          @McpVerifierHooks_R
            SigA SigB Sig_R
            valid_chunk_messageA valid_chunk_messageB
            valid_vote_messageA valid_vote_messageB
            valid_fast_metablockA valid_fast_metablockB
            valid_commit_voteA valid_commit_voteB
            valid_fallback_voteA valid_fallback_voteB
            valid_mvba_inputA valid_mvba_inputB
            valid_mvba_certificateA valid_mvba_certificateB ->
          @McpByzantineData_R
            KeyA KeyB SigA SigB Key_R Sig_R stA stB ->
          @McpTimerHandlerResult_R
            KeyA KeyB SigA SigB Key_R Sig_R
            (@byzantine_timer_handler
               KeyA SigA
               sign_proposal_rootA sign_entryA sign_fallback_entryA
               sign_fallback_slotA sign_commit_entriesA
               valid_chunk_messageA valid_vote_messageA
               valid_fast_metablockA valid_commit_voteA valid_fallback_voteA
               valid_mvba_inputA valid_mvba_certificateA me timer stA)
            (@byzantine_timer_handler
               KeyB SigB
               sign_proposal_rootB sign_entryB sign_fallback_entryB
               sign_fallback_slotB sign_commit_entriesB
               valid_chunk_messageB valid_vote_messageB
               valid_fast_metablockB valid_commit_voteB valid_fallback_voteB
               valid_mvba_inputB valid_mvba_certificateB me timer stB);
    }.

    Section SafetyPreservation.
      Variable PrivateKey Sig : Type.
      Variable KeySafe : PrivateKey -> Prop.
      Variable SignatureSafe : Sig -> Prop.
      Variable sign_proposal_root :
        PrivateKey -> SlotT -> Root -> Sig.
      Variable sign_entry :
        PrivateKey -> EntryT -> Sig.
      Variable sign_fallback_entry :
        PrivateKey -> EntryT -> Sig.
      Variable sign_fallback_slot :
        PrivateKey -> SlotT -> Sig.
      Variable sign_commit_entries :
        PrivateKey -> SlotT -> list EntryT -> Sig.

      Variable valid_chunk_message : ChunkMessageT Sig -> bool.
      Variable valid_vote_message : Validator -> VoteMessageT Sig -> bool.
      Variable valid_fast_metablock : MetaBlockT Sig -> bool.
      Variable valid_commit_vote : Validator -> CommitVoteRecordT Sig -> bool.
      Variable valid_fallback_vote :
        Validator -> FallbackVoteMessageT Sig -> bool.
      Variable valid_mvba_input : MetaBlockT Sig -> bool.
      Variable valid_mvba_certificate :
        MetaBlockT Sig -> MvbaCert -> bool.

      Hypothesis sign_proposal_root_safe :
        forall key slot root,
          KeySafe key ->
          SignatureSafe (sign_proposal_root key slot root).
      Hypothesis sign_entry_safe :
        forall key entry,
          KeySafe key ->
          SignatureSafe (sign_entry key entry).
      Hypothesis sign_fallback_entry_safe :
        forall key entry,
          KeySafe key ->
          SignatureSafe (sign_fallback_entry key entry).
      Hypothesis sign_fallback_slot_safe :
        forall key slot,
          KeySafe key ->
          SignatureSafe (sign_fallback_slot key slot).
      Hypothesis sign_commit_entries_safe :
        forall key slot entries,
          KeySafe key ->
          SignatureSafe (sign_commit_entries key slot entries).

      Definition KeySafe_R (keyA keyB : PrivateKey) : Prop :=
        keyA = keyB /\ KeySafe keyB.

      Definition SignatureSafe_R (sigA sigB : Sig) : Prop :=
        sigA = sigB /\ SignatureSafe sigB.

      Definition ByzantineStateSafe
          (st : McpByzantineData PrivateKey Sig) : Prop :=
        @McpByzantineData_R
          PrivateKey PrivateKey Sig Sig KeySafe_R SignatureSafe_R st st.

      Definition MessageSigsSafe (msg : McpMessageT Sig) : Prop :=
        @McpMessage_R Sig Sig SignatureSafe_R msg msg.

      Definition InputSigsSafe (inp : McpInputT Sig) : Prop :=
        @McpInput_R Sig Sig SignatureSafe_R inp inp.

      Definition SentMessagesSigsSafe
          (sent : list (Validator * McpMessageT Sig)) : Prop :=
        Forall2
          (@SentMessage_R Sig Sig SignatureSafe_R)
          sent sent.

      Lemma forall_key_safe_forall2_key_safe_R :
        forall keys,
          Forall KeySafe keys ->
          Forall2 KeySafe_R keys keys.
      Proof using Type.
        induction 1 as [| key keys Hkey _ IH].
        {
          constructor.
        }
        {
          constructor.
          {
            split; reflexivity || exact Hkey.
          }
          {
            exact IH.
          }
        }
      Qed.

      Lemma forall2_eq_from_rel_eq {A : Type} (R : A -> A -> Prop) :
        (forall x y, R x y -> x = y) ->
        forall xs ys,
          Forall2 R xs ys ->
          xs = ys.
      Proof using Type.
        intros Hrel_eq xs ys Hforall.
        induction Hforall as [| x y xs ys Hxy _ IH].
        {
          reflexivity.
        }
        {
          f_equal.
          {
            apply Hrel_eq.
            exact Hxy.
          }
          {
            exact IH.
          }
        }
      Qed.

      Lemma forall2_self_in_rel {A : Type} (R : A -> A -> Prop) :
        forall xs x,
          Forall2 R xs xs ->
          In x xs ->
          R x x.
      Proof using Type.
        induction xs as [| y ys IH]; intros x Hforall Hin.
        {
          contradiction.
        }
        {
          inversion Hforall as [| yA yB ysA ysB Hy Hys HeqA HeqB].
          subst.
          simpl in Hin.
          destruct Hin as [Heq | Hin].
          {
            subst x.
            exact Hy.
          }
          {
            eapply IH.
            {
              exact Hys.
            }
            {
              exact Hin.
            }
          }
        }
      Qed.

      Lemma option_sig_R_eq_safe :
        forall sigA sigB,
          option_sig_R SignatureSafe_R sigA sigB ->
          sigA = sigB.
      Proof using Type.
        intros [sigA |] [sigB |] Hrel; simpl in Hrel;
          try contradiction;
          try reflexivity.
        destruct Hrel as [Heq _].
        subst sigA.
        reflexivity.
      Qed.

      Lemma option_list_R_eq_safe {A : Type} (R : A -> A -> Prop) :
        (forall x y, R x y -> x = y) ->
        forall xs ys,
          option_list_R R xs ys ->
          xs = ys.
      Proof using Type.
        intros Hrel_eq [xs |] [ys |] Hrel; simpl in Hrel;
          try contradiction;
          try reflexivity.
        pose proof
          (@forall2_eq_from_rel_eq A R Hrel_eq xs ys Hrel) as Heq.
        subst ys.
        reflexivity.
      Qed.

      Lemma signed_entry_R_eq_safe :
        forall signedA signedB,
          @SignedEntry_R Sig Sig SignatureSafe_R signedA signedB ->
          signedA = signedB.
      Proof using Type.
        intros [entryA voterA sigA] [entryB voterB sigB] Hrel.
        destruct Hrel as [Hentry Hvoter Hsig].
        simpl in *.
        destruct Hsig as [Hsig _].
        subst.
        reflexivity.
      Qed.

      Lemma signed_entry_R_signature_safe :
        forall signed,
          @SignedEntry_R Sig Sig SignatureSafe_R signed signed ->
          SignatureSafe (signed_entry_signature signed).
      Proof using Type.
        intros signed Hrel.
        destruct Hrel as [_Hentry _Hvoter Hsig].
        exact (proj2 Hsig).
      Qed.

      Lemma signed_entry_signature_safe_from_forall2 :
        forall votes signed,
          Forall2
            (@SignedEntry_R Sig Sig SignatureSafe_R) votes votes ->
          In signed votes ->
          SignatureSafe (signed_entry_signature signed).
      Proof using Type.
        intros votes signed Hvotes Hin.
        eapply signed_entry_R_signature_safe.
        eapply forall2_self_in_rel.
        {
          exact Hvotes.
        }
        {
          exact Hin.
        }
      Qed.

      Lemma metablock_fast_qc_signature_safe :
        forall (mb : MetaBlockT Sig) proposer entry votes signed,
          @MetaBlock_R Sig Sig SignatureSafe_R mb mb ->
          In (proposer, EvidenceFastQC entry votes)
            (metablock_evidence mb) ->
          In signed votes ->
          SignatureSafe (signed_entry_signature signed).
      Proof using Type.
        intros mb proposer entry votes signed Hmb Hin_evidence Hin_signed.
        destruct Hmb as [_Hslot Hevidence _Hcert].
        pose proof
          (@forall2_self_in_rel
             (Validator * @Evidence Validator Root Sig)
             (@EvidenceItem_R Sig Sig SignatureSafe_R)
             (metablock_evidence mb)
             (proposer, EvidenceFastQC entry votes)
             Hevidence Hin_evidence)
          as Hitem.
        destruct Hitem as [_Hproposer Hevidence_item].
        inversion Hevidence_item; subst.
        match goal with
        | Hvotes :
            Forall2 (@SignedEntry_R Sig Sig SignatureSafe_R) votes votes
          |- _ =>
            eapply signed_entry_signature_safe_from_forall2;
            [exact Hvotes | exact Hin_signed]
        end.
      Qed.

      Lemma metablock_fallback_qc_signature_safe :
        forall (mb : MetaBlockT Sig) proposer entry votes signed,
          @MetaBlock_R Sig Sig SignatureSafe_R mb mb ->
          In (proposer, EvidenceFallbackQC entry votes)
            (metablock_evidence mb) ->
          In signed votes ->
          SignatureSafe (signed_entry_signature signed).
      Proof using Type.
        intros mb proposer entry votes signed Hmb Hin_evidence Hin_signed.
        destruct Hmb as [_Hslot Hevidence _Hcert].
        pose proof
          (@forall2_self_in_rel
             (Validator * @Evidence Validator Root Sig)
             (@EvidenceItem_R Sig Sig SignatureSafe_R)
             (metablock_evidence mb)
             (proposer, EvidenceFallbackQC entry votes)
             Hevidence Hin_evidence)
          as Hitem.
        destruct Hitem as [_Hproposer Hevidence_item].
        inversion Hevidence_item; subst.
        match goal with
        | Hvotes :
            Forall2 (@SignedEntry_R Sig Sig SignatureSafe_R) votes votes
          |- _ =>
            eapply signed_entry_signature_safe_from_forall2;
            [exact Hvotes | exact Hin_signed]
        end.
      Qed.

      Lemma message_fast_block_fast_qc_signature_safe :
        forall (s : SlotT) (mb : MetaBlockT Sig)
          proposer entry votes signed,
          MessageSigsSafe (MMsgFastBlock s mb) ->
          In (proposer, EvidenceFastQC entry votes)
            (metablock_evidence mb) ->
          In signed votes ->
          SignatureSafe (signed_entry_signature signed).
      Proof using Type.
        intros s mb proposer entry votes signed Hmsg Hin_evidence
          Hin_signed.
        inversion Hmsg; subst.
        match goal with
        | Hmb : @MetaBlock_R Sig Sig SignatureSafe_R mb mb |- _ =>
            eapply metablock_fast_qc_signature_safe;
            [exact Hmb | exact Hin_evidence | exact Hin_signed]
        end.
      Qed.

      Lemma sent_messages_fast_block_fast_qc_signature_safe :
        forall sent dst (s : SlotT) (mb : MetaBlockT Sig)
          proposer entry votes signed,
          SentMessagesSigsSafe sent ->
          In (dst, MMsgFastBlock s mb) sent ->
          In (proposer, EvidenceFastQC entry votes)
            (metablock_evidence mb) ->
          In signed votes ->
          SignatureSafe (signed_entry_signature signed).
      Proof using Type.
        intros sent dst s mb proposer entry votes signed Hsent Hin_sent
          Hin_evidence Hin_signed.
        pose proof
          (@forall2_self_in_rel
             (Validator * McpMessageT Sig)
             (@SentMessage_R Sig Sig SignatureSafe_R)
             sent (dst, MMsgFastBlock s mb) Hsent Hin_sent)
          as Hitem.
        destruct Hitem as [_Hdst Hmsg].
        eapply message_fast_block_fast_qc_signature_safe.
        {
          exact Hmsg.
        }
        {
          exact Hin_evidence.
        }
        {
          exact Hin_signed.
        }
      Qed.

      Lemma input_mvba_decision_fast_qc_signature_safe :
        forall (s : SlotT) (mb : MetaBlockT Sig) cert
          proposer entry votes signed,
          InputSigsSafe (MInputMvbaDecision s mb cert) ->
          In (proposer, EvidenceFastQC entry votes)
            (metablock_evidence mb) ->
          In signed votes ->
          SignatureSafe (signed_entry_signature signed).
      Proof using Type.
        intros s mb cert proposer entry votes signed Hinput
          Hin_evidence Hin_signed.
        inversion Hinput; subst.
        match goal with
        | Hmb : @MetaBlock_R Sig Sig SignatureSafe_R mb mb |- _ =>
            eapply metablock_fast_qc_signature_safe;
            [exact Hmb | exact Hin_evidence | exact Hin_signed]
        end.
      Qed.

      Lemma chunk_header_R_eq_safe :
        forall headerA headerB,
          @ChunkHeader_R Sig Sig SignatureSafe_R headerA headerB ->
          headerA = headerB.
      Proof.
        intros [slotA proposerA rootA sigA]
          [slotB proposerB rootB sigB] Hrel.
        destruct Hrel as [Hslot Hproposer Hroot Hsig].
        simpl in *.
        destruct Hsig as [Hsig _].
        subst.
        reflexivity.
      Qed.

      Lemma chunk_message_R_eq_safe :
        forall chunkA chunkB,
          @ChunkMessage_R Sig Sig SignatureSafe_R chunkA chunkB ->
          chunkA = chunkB.
      Proof.
        intros [headerA recipientA chunkA proofA]
          [headerB recipientB chunkB proofB] Hrel.
        destruct Hrel as [Hheader Hrecipient Hchunk Hproof].
        simpl in *.
        apply chunk_header_R_eq_safe in Hheader.
        subst.
        reflexivity.
      Qed.

      Lemma vote_message_R_eq_safe :
        forall voteA voteB,
          @VoteMessage_R Sig Sig SignatureSafe_R voteA voteB ->
          voteA = voteB.
      Proof.
        intros [slotA voterA entriesA chunksA]
          [slotB voterB entriesB chunksB] Hrel.
        destruct Hrel as [Hslot Hvoter Hentries Hchunks].
        simpl in *.
        pose proof
          (@forall2_eq_from_rel_eq
             (@SignedEntry Validator Root Sig)
             (@SignedEntry_R Sig Sig SignatureSafe_R)
             signed_entry_R_eq_safe entriesA entriesB Hentries)
          as Hentries_eq.
        pose proof
          (@forall2_eq_from_rel_eq
             (@ChunkMessage Validator Root Chunk MerkleProof Sig)
             (@ChunkMessage_R Sig Sig SignatureSafe_R)
             chunk_message_R_eq_safe chunksA chunksB Hchunks)
          as Hchunks_eq.
        subst.
        reflexivity.
      Qed.

      Lemma evidence_R_eq_safe :
        forall evidenceA evidenceB,
          @Evidence_R Sig Sig SignatureSafe_R evidenceA evidenceB ->
          evidenceA = evidenceB.
      Proof.
        intros evidenceA evidenceB Hrel.
        destruct Hrel as
          [entry votesA votesB Hvotes
          | entry voter sigA sigB proposer_sigA proposer_sigB Hsig Hprop_sig
          | entry votesA votesB Hvotes
          | slot proposer root1 sig1A sig1B root2 sig2A sig2B Hsig1 Hsig2].
        {
          pose proof
            (@forall2_eq_from_rel_eq
               (@SignedEntry Validator Root Sig)
               (@SignedEntry_R Sig Sig SignatureSafe_R)
               signed_entry_R_eq_safe votesA votesB Hvotes)
            as Hvotes_eq.
          subst.
          reflexivity.
        }
        {
          destruct Hsig as [Hsig _].
          apply option_sig_R_eq_safe in Hprop_sig.
          subst.
          reflexivity.
        }
        {
          pose proof
            (@forall2_eq_from_rel_eq
               (@SignedEntry Validator Root Sig)
               (@SignedEntry_R Sig Sig SignatureSafe_R)
               signed_entry_R_eq_safe votesA votesB Hvotes)
            as Hvotes_eq.
          subst.
          reflexivity.
        }
        {
          destruct Hsig1 as [Hsig1 _].
          destruct Hsig2 as [Hsig2 _].
          subst.
          reflexivity.
        }
      Qed.

      Lemma evidence_item_R_eq_safe :
        forall itemA itemB,
          @EvidenceItem_R Sig Sig SignatureSafe_R itemA itemB ->
          itemA = itemB.
      Proof.
        intros [proposerA evidenceA] [proposerB evidenceB] [Hprop Hev].
        simpl in *.
        apply evidence_R_eq_safe in Hev.
        subst.
        reflexivity.
      Qed.

      Lemma fallback_path_vote_record_R_eq_safe :
        forall voteA voteB,
          @FallbackPathVoteRecord_R Sig Sig SignatureSafe_R voteA voteB ->
          voteA = voteB.
      Proof.
        intros [slotA voterA sigA] [slotB voterB sigB] Hrel.
        destruct Hrel as [Hslot Hvoter Hsig].
        simpl in *.
        destruct Hsig as [Hsig _].
        subst.
        reflexivity.
      Qed.

      Lemma metablock_R_eq_safe :
        forall mbA mbB,
          @MetaBlock_R Sig Sig SignatureSafe_R mbA mbB ->
          mbA = mbB.
      Proof.
        intros [slotA evidenceA certA] [slotB evidenceB certB] Hrel.
        destruct Hrel as [Hslot Hevidence Hcert].
        simpl in *.
        pose proof
          (@forall2_eq_from_rel_eq
             (Validator * @Evidence Validator Root Sig)
             (@EvidenceItem_R Sig Sig SignatureSafe_R)
             evidence_item_R_eq_safe evidenceA evidenceB Hevidence)
          as Hevidence_eq.
        pose proof
          (@option_list_R_eq_safe
             (@FallbackPathVoteRecord Validator Sig)
             (@FallbackPathVoteRecord_R Sig Sig SignatureSafe_R)
             fallback_path_vote_record_R_eq_safe certA certB Hcert)
          as Hcert_eq.
        subst.
        reflexivity.
      Qed.

      Lemma commit_vote_record_R_eq_safe :
        forall voteA voteB,
          @CommitVoteRecord_R Sig Sig SignatureSafe_R voteA voteB ->
          voteA = voteB.
      Proof.
        intros [slotA voterA entriesA sigA shareA]
          [slotB voterB entriesB sigB shareB] Hrel.
        destruct Hrel as [Hslot Hvoter Hentries Hsig Hshare].
        simpl in *.
        destruct Hsig as [Hsig _].
        subst.
        reflexivity.
      Qed.

      Lemma fallback_vote_message_R_eq_safe :
        forall voteA voteB,
          @FallbackVoteMessage_R Sig Sig SignatureSafe_R voteA voteB ->
          voteA = voteB.
      Proof.
        intros [slotA voterA sigA evidenceA]
          [slotB voterB sigB evidenceB] Hrel.
        destruct Hrel as [Hslot Hvoter Hsig Hevidence].
        simpl in *.
        destruct Hsig as [Hsig _].
        pose proof
          (@forall2_eq_from_rel_eq
             (Validator * @Evidence Validator Root Sig)
             (@EvidenceItem_R Sig Sig SignatureSafe_R)
             evidence_item_R_eq_safe evidenceA evidenceB Hevidence)
          as Hevidence_eq.
        subst.
        reflexivity.
      Qed.

      Lemma fallback_commit_vote_record_R_eq_safe :
        forall voteA voteB,
          @FallbackCommitVoteRecord_R Sig Sig SignatureSafe_R voteA voteB ->
          voteA = voteB.
      Proof.
        intros [slotA voterA entriesA domain_sigA entries_sigA shareA]
          [slotB voterB entriesB domain_sigB entries_sigB shareB] Hrel.
        destruct Hrel as
          [Hslot Hvoter Hentries Hdomain_sig Hentries_sig Hshare].
        simpl in *.
        destruct Hdomain_sig as [Hdomain_sig _].
        destruct Hentries_sig as [Hentries_sig _].
        subst.
        reflexivity.
      Qed.

      Lemma sign_proposal_root_R_safe :
        @SignProposalRoot_R
          PrivateKey PrivateKey Sig Sig
          KeySafe_R SignatureSafe_R
          sign_proposal_root sign_proposal_root.
      Proof.
        intros keyA keyB slot root [Heq Hsafe].
        subst keyA.
        split.
        {
          reflexivity.
        }
        {
          apply sign_proposal_root_safe.
          exact Hsafe.
        }
      Qed.

      Lemma sign_entry_R_safe :
        @SignEntry_R
          PrivateKey PrivateKey Sig Sig
          KeySafe_R SignatureSafe_R
          sign_entry sign_entry.
      Proof.
        intros keyA keyB entry [Heq Hsafe].
        subst keyA.
        split.
        {
          reflexivity.
        }
        {
          apply sign_entry_safe.
          exact Hsafe.
        }
      Qed.

      Lemma sign_fallback_entry_R_safe :
        @SignEntry_R
          PrivateKey PrivateKey Sig Sig
          KeySafe_R SignatureSafe_R
          sign_fallback_entry sign_fallback_entry.
      Proof.
        intros keyA keyB entry [Heq Hsafe].
        subst keyA.
        split.
        {
          reflexivity.
        }
        {
          apply sign_fallback_entry_safe.
          exact Hsafe.
        }
      Qed.

      Lemma sign_fallback_slot_R_safe :
        @SignFallbackSlot_R
          PrivateKey PrivateKey Sig Sig
          KeySafe_R SignatureSafe_R
          sign_fallback_slot sign_fallback_slot.
      Proof.
        intros keyA keyB slot [Heq Hsafe].
        subst keyA.
        split.
        {
          reflexivity.
        }
        {
          apply sign_fallback_slot_safe.
          exact Hsafe.
        }
      Qed.

      Lemma sign_commit_entries_R_safe :
        @SignCommitEntries_R
          PrivateKey PrivateKey Sig Sig
          KeySafe_R SignatureSafe_R
          sign_commit_entries sign_commit_entries.
      Proof.
        intros keyA keyB slot entries [Heq Hsafe].
        subst keyA.
        split.
        {
          reflexivity.
        }
        {
          apply sign_commit_entries_safe.
          exact Hsafe.
        }
      Qed.

      Lemma mcp_signing_hooks_R_safe :
        @McpSigningHooks_R
          PrivateKey PrivateKey Sig Sig
          KeySafe_R SignatureSafe_R
          sign_proposal_root sign_proposal_root
          sign_entry sign_entry
          sign_fallback_entry sign_fallback_entry
          sign_fallback_slot sign_fallback_slot
          sign_commit_entries sign_commit_entries.
      Proof.
        constructor.
        {
          exact sign_proposal_root_R_safe.
        }
        {
          exact sign_entry_R_safe.
        }
        {
          exact sign_fallback_entry_R_safe.
        }
        {
          exact sign_fallback_slot_R_safe.
        }
        {
          exact sign_commit_entries_R_safe.
        }
      Qed.

      Lemma mcp_verifier_hooks_R_safe :
        @McpVerifierHooks_R
          Sig Sig SignatureSafe_R
          valid_chunk_message valid_chunk_message
          valid_vote_message valid_vote_message
          valid_fast_metablock valid_fast_metablock
          valid_commit_vote valid_commit_vote
          valid_fallback_vote valid_fallback_vote
          valid_mvba_input valid_mvba_input
          valid_mvba_certificate valid_mvba_certificate.
      Proof.
        constructor.
        {
          intros chunkA chunkB Hchunk.
          apply chunk_message_R_eq_safe in Hchunk.
          subst.
          reflexivity.
        }
        {
          intros voter voteA voteB Hvote.
          apply vote_message_R_eq_safe in Hvote.
          subst.
          reflexivity.
        }
        {
          intros mbA mbB Hmb.
          apply metablock_R_eq_safe in Hmb.
          subst.
          reflexivity.
        }
        {
          intros voter voteA voteB Hvote.
          apply commit_vote_record_R_eq_safe in Hvote.
          subst.
          reflexivity.
        }
        {
          intros voter voteA voteB Hvote.
          apply fallback_vote_message_R_eq_safe in Hvote.
          subst.
          reflexivity.
        }
        {
          intros mbA mbB Hmb.
          apply metablock_R_eq_safe in Hmb.
          subst.
          reflexivity.
        }
        {
          intros mbA mbB cert Hmb.
          apply metablock_R_eq_safe in Hmb.
          subst.
          reflexivity.
        }
      Qed.

      Lemma byzantine_init_safe :
        McpByzantineHandlerRelParametricity ->
        forall keys v,
          Forall KeySafe keys ->
          ByzantineStateSafe (@byzantine_init PrivateKey Sig keys v).
      Proof.
        intros Hparam keys v Hkeys.
        exact
          (mcp_byzantine_init_R Hparam
            (Key_R:=KeySafe_R) SignatureSafe_R
            (keysA:=keys) (keysB:=keys) v
            (forall_key_safe_forall2_key_safe_R Hkeys)).
      Qed.

      Lemma byzantine_net_handler_preserves_safe :
        McpByzantineHandlerRelParametricity ->
        forall me src msg st outputs st' sent,
          MessageSigsSafe msg ->
          ByzantineStateSafe st ->
          @byzantine_net_handler
            PrivateKey Sig
            sign_proposal_root sign_entry sign_fallback_entry
            sign_fallback_slot sign_commit_entries
            valid_chunk_message valid_vote_message
            valid_fast_metablock valid_commit_vote valid_fallback_vote
            valid_mvba_input valid_mvba_certificate
            me src msg st = (outputs, st', sent) ->
          ByzantineStateSafe st' /\
          SentMessagesSigsSafe sent.
      Proof.
        intros Hparam me src msg st outputs st' sent Hmsg Hst Hhandler.
        pose proof
          (mcp_byzantine_net_handler_R Hparam
            (Key_R:=KeySafe_R) (Sig_R:=SignatureSafe_R)
            (sign_proposal_rootA:=sign_proposal_root)
            (sign_proposal_rootB:=sign_proposal_root)
            (sign_entryA:=sign_entry) (sign_entryB:=sign_entry)
            (sign_fallback_entryA:=sign_fallback_entry)
            (sign_fallback_entryB:=sign_fallback_entry)
            (sign_fallback_slotA:=sign_fallback_slot)
            (sign_fallback_slotB:=sign_fallback_slot)
            (sign_commit_entriesA:=sign_commit_entries)
            (sign_commit_entriesB:=sign_commit_entries)
            (valid_chunk_messageA:=valid_chunk_message)
            (valid_chunk_messageB:=valid_chunk_message)
            (valid_vote_messageA:=valid_vote_message)
            (valid_vote_messageB:=valid_vote_message)
            (valid_fast_metablockA:=valid_fast_metablock)
            (valid_fast_metablockB:=valid_fast_metablock)
            (valid_commit_voteA:=valid_commit_vote)
            (valid_commit_voteB:=valid_commit_vote)
            (valid_fallback_voteA:=valid_fallback_vote)
            (valid_fallback_voteB:=valid_fallback_vote)
            (valid_mvba_inputA:=valid_mvba_input)
            (valid_mvba_inputB:=valid_mvba_input)
            (valid_mvba_certificateA:=valid_mvba_certificate)
            (valid_mvba_certificateB:=valid_mvba_certificate)
            me src (msgA:=msg) (msgB:=msg) (stA:=st) (stB:=st)
            mcp_signing_hooks_R_safe mcp_verifier_hooks_R_safe Hmsg Hst)
          as Hrel.
        rewrite Hhandler in Hrel.
        unfold McpHandlerResult_R in Hrel.
        simpl in Hrel.
        tauto.
      Qed.

      Lemma byzantine_input_handler_preserves_safe :
        McpByzantineHandlerRelParametricity ->
        forall me inp st outputs st' sent,
          InputSigsSafe inp ->
          ByzantineStateSafe st ->
          @byzantine_input_handler
            PrivateKey Sig
            sign_proposal_root sign_entry sign_fallback_entry
            sign_fallback_slot sign_commit_entries
            valid_chunk_message valid_vote_message
            valid_fast_metablock valid_commit_vote valid_fallback_vote
            valid_mvba_input valid_mvba_certificate
            me inp st = (outputs, st', sent) ->
          ByzantineStateSafe st' /\
          SentMessagesSigsSafe sent.
      Proof.
        intros Hparam me inp st outputs st' sent Hinp Hst Hhandler.
        pose proof
          (mcp_byzantine_input_handler_R Hparam
            (Key_R:=KeySafe_R) (Sig_R:=SignatureSafe_R)
            (sign_proposal_rootA:=sign_proposal_root)
            (sign_proposal_rootB:=sign_proposal_root)
            (sign_entryA:=sign_entry) (sign_entryB:=sign_entry)
            (sign_fallback_entryA:=sign_fallback_entry)
            (sign_fallback_entryB:=sign_fallback_entry)
            (sign_fallback_slotA:=sign_fallback_slot)
            (sign_fallback_slotB:=sign_fallback_slot)
            (sign_commit_entriesA:=sign_commit_entries)
            (sign_commit_entriesB:=sign_commit_entries)
            (valid_chunk_messageA:=valid_chunk_message)
            (valid_chunk_messageB:=valid_chunk_message)
            (valid_vote_messageA:=valid_vote_message)
            (valid_vote_messageB:=valid_vote_message)
            (valid_fast_metablockA:=valid_fast_metablock)
            (valid_fast_metablockB:=valid_fast_metablock)
            (valid_commit_voteA:=valid_commit_vote)
            (valid_commit_voteB:=valid_commit_vote)
            (valid_fallback_voteA:=valid_fallback_vote)
            (valid_fallback_voteB:=valid_fallback_vote)
            (valid_mvba_inputA:=valid_mvba_input)
            (valid_mvba_inputB:=valid_mvba_input)
            (valid_mvba_certificateA:=valid_mvba_certificate)
            (valid_mvba_certificateB:=valid_mvba_certificate)
            me (inpA:=inp) (inpB:=inp) (stA:=st) (stB:=st)
            mcp_signing_hooks_R_safe mcp_verifier_hooks_R_safe Hinp Hst)
          as Hrel.
        rewrite Hhandler in Hrel.
        unfold McpHandlerResult_R in Hrel.
        simpl in Hrel.
        tauto.
      Qed.

      Lemma byzantine_startup_handler_preserves_safe :
        McpByzantineHandlerRelParametricity ->
        forall me st outputs st' sent timer_commands,
          ByzantineStateSafe st ->
          @byzantine_startup_handler
            PrivateKey Sig
            sign_proposal_root sign_entry sign_fallback_entry
            sign_fallback_slot sign_commit_entries
            valid_chunk_message valid_vote_message
            valid_fast_metablock valid_commit_vote valid_fallback_vote
            valid_mvba_input valid_mvba_certificate
            me st = (outputs, st', sent, timer_commands) ->
          ByzantineStateSafe st' /\
          SentMessagesSigsSafe sent.
      Proof.
        intros Hparam me st outputs st' sent timer_commands Hst Hhandler.
        pose proof
          (mcp_byzantine_startup_handler_R Hparam
            (Key_R:=KeySafe_R) (Sig_R:=SignatureSafe_R)
            (sign_proposal_rootA:=sign_proposal_root)
            (sign_proposal_rootB:=sign_proposal_root)
            (sign_entryA:=sign_entry) (sign_entryB:=sign_entry)
            (sign_fallback_entryA:=sign_fallback_entry)
            (sign_fallback_entryB:=sign_fallback_entry)
            (sign_fallback_slotA:=sign_fallback_slot)
            (sign_fallback_slotB:=sign_fallback_slot)
            (sign_commit_entriesA:=sign_commit_entries)
            (sign_commit_entriesB:=sign_commit_entries)
            (valid_chunk_messageA:=valid_chunk_message)
            (valid_chunk_messageB:=valid_chunk_message)
            (valid_vote_messageA:=valid_vote_message)
            (valid_vote_messageB:=valid_vote_message)
            (valid_fast_metablockA:=valid_fast_metablock)
            (valid_fast_metablockB:=valid_fast_metablock)
            (valid_commit_voteA:=valid_commit_vote)
            (valid_commit_voteB:=valid_commit_vote)
            (valid_fallback_voteA:=valid_fallback_vote)
            (valid_fallback_voteB:=valid_fallback_vote)
            (valid_mvba_inputA:=valid_mvba_input)
            (valid_mvba_inputB:=valid_mvba_input)
            (valid_mvba_certificateA:=valid_mvba_certificate)
            (valid_mvba_certificateB:=valid_mvba_certificate)
            me (stA:=st) (stB:=st)
            mcp_signing_hooks_R_safe mcp_verifier_hooks_R_safe Hst)
          as Hrel.
        rewrite Hhandler in Hrel.
        unfold McpTimerHandlerResult_R in Hrel.
        simpl in Hrel.
        tauto.
      Qed.

      Lemma byzantine_timer_handler_preserves_safe :
        McpByzantineHandlerRelParametricity ->
        forall me tm st outputs st' sent timer_commands,
          ByzantineStateSafe st ->
          @byzantine_timer_handler
            PrivateKey Sig
            sign_proposal_root sign_entry sign_fallback_entry
            sign_fallback_slot sign_commit_entries
            valid_chunk_message valid_vote_message
            valid_fast_metablock valid_commit_vote valid_fallback_vote
            valid_mvba_input valid_mvba_certificate
            me tm st = (outputs, st', sent, timer_commands) ->
          ByzantineStateSafe st' /\
          SentMessagesSigsSafe sent.
      Proof.
        intros Hparam me tm st outputs st' sent timer_commands Hst Hhandler.
        pose proof
          (mcp_byzantine_timer_handler_R Hparam
            (Key_R:=KeySafe_R) (Sig_R:=SignatureSafe_R)
            (sign_proposal_rootA:=sign_proposal_root)
            (sign_proposal_rootB:=sign_proposal_root)
            (sign_entryA:=sign_entry) (sign_entryB:=sign_entry)
            (sign_fallback_entryA:=sign_fallback_entry)
            (sign_fallback_entryB:=sign_fallback_entry)
            (sign_fallback_slotA:=sign_fallback_slot)
            (sign_fallback_slotB:=sign_fallback_slot)
            (sign_commit_entriesA:=sign_commit_entries)
            (sign_commit_entriesB:=sign_commit_entries)
            (valid_chunk_messageA:=valid_chunk_message)
            (valid_chunk_messageB:=valid_chunk_message)
            (valid_vote_messageA:=valid_vote_message)
            (valid_vote_messageB:=valid_vote_message)
            (valid_fast_metablockA:=valid_fast_metablock)
            (valid_fast_metablockB:=valid_fast_metablock)
            (valid_commit_voteA:=valid_commit_vote)
            (valid_commit_voteB:=valid_commit_vote)
            (valid_fallback_voteA:=valid_fallback_vote)
            (valid_fallback_voteB:=valid_fallback_vote)
            (valid_mvba_inputA:=valid_mvba_input)
            (valid_mvba_inputB:=valid_mvba_input)
            (valid_mvba_certificateA:=valid_mvba_certificate)
            (valid_mvba_certificateB:=valid_mvba_certificate)
            me tm (stA:=st) (stB:=st)
            mcp_signing_hooks_R_safe mcp_verifier_hooks_R_safe Hst)
          as Hrel.
        rewrite Hhandler in Hrel.
        unfold McpTimerHandlerResult_R in Hrel.
        simpl in Hrel.
        tauto.
      Qed.
    End SafetyPreservation.
  End HandlerTheorems.
End McpParametricity.
