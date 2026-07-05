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
  protocol behavior by itself; later proof files should use it to derive the
  concrete signature-authenticity lemmas needed by [mcp_theorem_statements].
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
    @VoteMessage Validator Root Chunk MerkleProof Share Sig.
  Let MetaBlockT (Sig : Type) : Type :=
    @MetaBlock Validator Root Sig.
  Let CommitVoteRecordT (Sig : Type) : Type :=
    @CommitVoteRecord Validator Root Sig.
  Let FallbackVoteMessageT (Sig : Type) : Type :=
    @FallbackVoteMessage Validator Root Sig.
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
    vote_message_share_R :
      vote_message_share voteA = vote_message_share voteB;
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
      option_sig_R Sig_R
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
  | MMsgCommit_R :
      forall s mbA mbB cert,
        @MetaBlock_R SigA SigB Sig_R mbA mbB ->
        McpMessage_R
          (MMsgCommit s mbA cert)
          (MMsgCommit s mbB cert).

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
  End HandlerTheorems.
End McpParametricity.
