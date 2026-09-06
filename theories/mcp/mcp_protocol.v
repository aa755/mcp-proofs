(**
  Functional model of the Cadence MCP slot protocol.

  The model follows the paper's Chorus/Conductor decomposition at the level
  relevant for safety and liveness statements.  The handlers are ordinary pure
  functions plugged into [timed_nw_semantics.v].  Cryptographic operations,
  data-availability recovery, and MVBA certificates are abstract parameters:
  this file records where the protocol calls them, while the public theorem
  statement file records the assumptions those modules must satisfy.

  The model includes the protocol phases from the paper:

  - proposer dissemination sends one chunk per validator at the slot start;
  - deadline voting broadcasts one signed entry per proposer plus chunks;
  - the fast path forms fast meta-blocks and fast commit certificates;
  - the fallback path broadcasts fallback votes, redisseminates chunks for
    decoded positive fallback entries, and accepts MVBA commit certificates;
  - a validator releases its slot-key share only in a commit vote, after a
    fast meta-block or certified MVBA decision has fixed the slot entries;
  - successful commitment emits an externally visible finalization output and,
    when append-order permits, a log output.

  This is not yet a proof file.  Its purpose is to provide a concrete
  executable surface for theorem statements and later invariants.
*)

From Stdlib Require Import Arith Bool List Lia.
From stdpp Require Import base decidable numbers.

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.verditimed.timed_nw_semantics.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpProtocol.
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
  Context `{!EqDecision ByzantineData}.

  Let SlotT : Type := Slot Validator.
  Let ProposalT : Type := Proposal Validator Payload.
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let McpLogT : Type := McpLog Validator Payload.

  Ltac mcp_decide_equality :=
    intros x y;
    unfold Decision;
    decide equality;
    try apply list_eq_dec_of_decision;
    try apply eq_dec_of_decision.

  Variable validators : list Validator.
  Hypothesis validators_all : forall v : Validator, In v validators.
  Hypothesis validators_nodup : List.NoDup validators.

  Variable node_is_honest : Validator -> bool.

  Variable network_delta : nat.
  (**
    Public global-time spacing between post-deadline phases.  In the paper's
    ideal timing model this is [network_delta].  In the executable timed model
    it must also cover local timer reaction lag, because first-round votes are
    sent by a timer event rather than exactly at the deadline.
  *)
  Variable phase_gap : nat.
  (**
    Public bound on honest local-clock skew.  Timer deadlines are local-clock
    readings in [timed_nw_semantics.v], so honest nodes schedule a phase timer
    at [global_phase_time + clock_epsilon].  If the local clock is at most
    [clock_epsilon] fast, firing that timer implies the global phase time has
    really arrived.
  *)
  Variable clock_epsilon : nat.

  Record Entry : Type := mkEntry {
    (* Slot reported by this entry. *)
    entry_slot : SlotT;
    (* Proposer whose chunk/root is being reported. *)
    entry_proposer : Validator;
    (* [Some root] is a positive entry; [None] is the paper's bottom value. *)
    entry_root : option Root;
  }.

  #[global] Instance entry_eq_decision : EqDecision Entry.
  Proof. mcp_decide_equality. Defined.

  Record SignedEntry : Type := mkSignedEntry {
    (* Entry being signed. *)
    signed_entry_entry : Entry;
    (* Validator that signed the entry. *)
    signed_entry_voter : Validator;
    (* Signature on the vote-tagged entry. *)
    signed_entry_signature : Sig;
  }.

  #[global] Instance signed_entry_eq_decision : EqDecision SignedEntry.
  Proof. mcp_decide_equality. Defined.

  Record ChunkHeader : Type := mkChunkHeader {
    (* Slot for which this chunk was produced. *)
    chunk_header_slot : SlotT;
    (* Proposer that signed the Merkle root. *)
    chunk_header_proposer : Validator;
    (* Merkle root of the erasure-coded encrypted proposal. *)
    chunk_header_root : Root;
    (* Proposer signature over the slot/proposer/root tuple. *)
    chunk_header_signature : Sig;
  }.

  #[global] Instance chunk_header_eq_decision : EqDecision ChunkHeader.
  Proof. mcp_decide_equality. Defined.

  Record ChunkMessage : Type := mkChunkMessage {
    (* Signed header shared by all chunks of this proposal. *)
    chunk_message_header : ChunkHeader;
    (* Validator to whom this particular chunk is assigned. *)
    chunk_message_recipient : Validator;
    (* Erasure-code fragment. *)
    chunk_message_chunk : Chunk;
    (* Merkle authentication path for the fragment. *)
    chunk_message_proof : MerkleProof;
  }.

  #[global] Instance chunk_message_eq_decision : EqDecision ChunkMessage.
  Proof. mcp_decide_equality. Defined.

  Record VoteMessage : Type := mkVoteMessage {
    (* Slot being voted on. *)
    vote_message_slot : SlotT;
    (* Validator that sent the proposal vote. *)
    vote_message_voter : Validator;
    (* One signed positive/negative entry for each proposer. *)
    vote_message_entries : list SignedEntry;
    (* Chunks backing the positive entries. *)
    vote_message_chunks : list ChunkMessage;
  }.

  #[global] Instance vote_message_eq_decision : EqDecision VoteMessage.
  Proof. mcp_decide_equality. Defined.

  Inductive PathVote : Type :=
  | PathVoteNone
  | PathVoteFast
  | PathVoteFallback.

  #[global] Instance path_vote_eq_decision : EqDecision PathVote.
  Proof. mcp_decide_equality. Defined.

  Inductive Evidence : Type :=
  | EvidenceFastQC
      (fast_entry : Entry)
      (fast_votes : list SignedEntry)
  | EvidenceFallbackSigned
      (fallback_entry : Entry)
      (fallback_voter : Validator)
      (fallback_signature : Sig)
      (fallback_proposer_signature : option Sig)
  | EvidenceFallbackQC
      (fallback_qc_entry : Entry)
      (fallback_qc_votes : list SignedEntry)
  | EvidenceEquivCert
      (equiv_slot : SlotT)
      (equiv_proposer : Validator)
      (equiv_root1 : Root)
      (equiv_signature1 : Sig)
      (equiv_root2 : Root)
      (equiv_signature2 : Sig).

  #[global] Instance evidence_eq_decision : EqDecision Evidence.
  Proof. mcp_decide_equality. Defined.

  Definition evidence_entry (ev : Evidence) : Entry :=
    match ev with
    | EvidenceFastQC entry _ => entry
    | EvidenceFallbackSigned entry _ _ _ => entry
    | EvidenceFallbackQC entry _ => entry
    | EvidenceEquivCert slot proposer _ _ _ _ =>
        mkEntry slot proposer None
    end.

  Record FallbackPathVoteRecord : Type := mkFallbackPathVoteRecord {
    (* Slot for which this validator entered the fallback path. *)
    fallback_path_vote_slot : SlotT;
    (* Validator that cast the mutually exclusive fallback-path vote. *)
    fallback_path_vote_voter : Validator;
    (* Signature over the fallback-path domain tag and slot. *)
    fallback_path_vote_signature : Sig;
  }.

  #[global] Instance fallback_path_vote_record_eq_decision :
    EqDecision FallbackPathVoteRecord.
  Proof. mcp_decide_equality. Defined.

  #[local] Instance entry_list_eq_decision : EqDecision (list Entry) :=
    list_eq_dec_of_decision.

  #[local] Instance validator_list_eq_decision :
      EqDecision (list Validator) :=
    list_eq_dec_of_decision.

  #[local] Instance fallback_path_vote_record_list_eq_decision :
    EqDecision (list FallbackPathVoteRecord) :=
    list_eq_dec_of_decision.

  Record MetaBlock : Type := mkMetaBlock {
    (* Slot decided by this meta-block. *)
    metablock_slot : SlotT;
    (* Certified evidence, intended to contain one item per proposer. *)
    metablock_evidence : list (Validator * Evidence);
    (*
      A fallback meta-block carries the quorum of fallback-path votes from
      which it was constructed.  Keeping the signer records explicit lets the
      safety proof derive fast/fallback exclusion from [PathVote], instead of
      assuming cross-path certificate agreement.
    *)
    metablock_fallback_certificate : option (list FallbackPathVoteRecord);
  }.

  #[global] Instance metablock_eq_decision : EqDecision MetaBlock.
  Proof. mcp_decide_equality. Defined.

  Definition metablock_entries (mb : MetaBlock) : list Entry :=
    List.map (fun item => evidence_entry (snd item)) (metablock_evidence mb).

  Definition metablock_for_slot (s : SlotT) (mb : MetaBlock) : bool :=
    bool_decide (metablock_slot mb = s).

  Record CommitVoteRecord : Type := mkCommitVoteRecord {
    (* Slot for the fast-path commit vote. *)
    commit_vote_slot : SlotT;
    (* Validator that cast the commit vote. *)
    commit_vote_voter : Validator;
    (* Entries being committed. *)
    commit_vote_entries : list Entry;
    (* Signature over the commit-tagged entries. *)
    commit_vote_signature : Sig;
    (* Validated slot-key share released only after the entries are fixed. *)
    commit_vote_share : Share;
  }.

  #[global] Instance commit_vote_record_eq_decision :
    EqDecision CommitVoteRecord.
  Proof. mcp_decide_equality. Defined.

  Record FallbackCommitVoteRecord : Type := mkFallbackCommitVoteRecord {
    (* Slot of the MVBA decision being confirmed. *)
    fallback_commit_vote_slot : SlotT;
    (* Validator that confirmed the decision. *)
    fallback_commit_vote_voter : Validator;
    (* Exact entry vector decided by MVBA. *)
    fallback_commit_vote_entries : list Entry;
    (*
      Domain-separated fallback signature.  The signed entry is the canonical
      marker [mkEntry slot voter None], not a proposal entry.
    *)
    fallback_commit_vote_domain_signature : Sig;
    (* Existing commit-domain signature binding the exact entry vector. *)
    fallback_commit_vote_entries_signature : Sig;
    (* Validated slot-key share released after the certified MVBA decision. *)
    fallback_commit_vote_share : Share;
  }.

  #[global] Instance fallback_commit_vote_record_eq_decision :
    EqDecision FallbackCommitVoteRecord.
  Proof. mcp_decide_equality. Defined.

  Record FallbackVoteMessage : Type := mkFallbackVoteMessage {
    (* Slot for which the fallback path is entered. *)
    fallback_vote_slot : SlotT;
    (* Validator that cast the fallback vote. *)
    fallback_vote_voter : Validator;
    (* Signature committing to the fallback path for the slot. *)
    fallback_vote_signature : Sig;
    (*
      Per-proposer fallback-vote payload.  The paper's current fallback vote
      carries either a [FastQC] for the proposer, or this sender's own fallback
      signed entry; [FallbackQC] and [EquivCert] are constructed later from the
      collected vote set, not carried in fallback votes.
    *)
    fallback_vote_evidence : list (Validator * Evidence);
  }.

  #[global] Instance fallback_vote_message_eq_decision :
    EqDecision FallbackVoteMessage.
  Proof. mcp_decide_equality. Defined.

  Variable proposal_root : ProposalT -> Root.
  Variable proposal_chunk : ProposalT -> Validator -> Chunk.
  Variable proposal_merkle_proof : ProposalT -> Validator -> MerkleProof.
  (**
    Abstract DA re-encoding hooks used only after [fallback_decoded_root] has
    established that a positive fallback root is locally decodable.  The paper's
    fallback path then re-encodes the recovered proposal and sends each
    validator its assigned chunk; the model keeps that traffic explicit while
    leaving the concrete erasure-code operation abstract.
  *)
  Variable fallback_reencoded_chunk :
    SlotT -> Validator -> Root -> Validator -> list ChunkMessage -> Chunk.
  Variable fallback_reencoded_merkle_proof :
    SlotT -> Validator -> Root -> Validator -> list ChunkMessage -> MerkleProof.
  Variable decrypt_share : Validator -> SlotT -> Share.
  (** Recovery consumes the receiver's actual symbols and indexed shares.
      [None] leaves the slot pending; callers must not finalize on that branch. *)
  Variable recover_proposals :
    SlotT -> list Entry -> list ChunkMessage -> list (Validator * Share) ->
    option ProposalVectorT.
  (** Projection from the concrete share-bearing fast certificate. The public
      instance is a list of commit votes, so this is an ordinary list map. *)
  Variable fast_certificate_shares : FastCommitCert -> list (Validator * Share).
  Variable fallback_decoded_root :
    Validator -> SlotT -> Validator -> list VoteMessage ->
    list ChunkMessage -> option (Root * Sig).

  Variable sign_proposal_root : Validator -> SlotT -> Root -> Sig.
  Variable sign_entry : Validator -> Entry -> Sig.
  Variable sign_fallback_entry : Validator -> Entry -> Sig.
  Variable sign_fallback_slot : Validator -> SlotT -> Sig.
  Variable sign_commit_entries : Validator -> SlotT -> list Entry -> Sig.

  Definition fallback_commit_marker
      (voter : Validator) (s : SlotT) : Entry :=
    mkEntry s voter None.

  Variable valid_chunk_message : ChunkMessage -> bool.
  (* The validator parameter is the signer named by the message payload, not
     the immediate packet sender that forwarded the message. *)
  Variable valid_vote_message : Validator -> VoteMessage -> bool.
  Variable valid_fast_metablock : MetaBlock -> bool.
  (* Fast and fallback commit votes release the same kind of slot-key share.
     The supplied verifier checks both the commit-domain signature and that
     share. *)
  Variable valid_commit_vote : Validator -> CommitVoteRecord -> bool.

  Definition valid_fallback_commit_vote
      (claimed_voter : Validator) (vote : FallbackCommitVoteRecord) : bool :=
    let commit_vote :=
      mkCommitVoteRecord
        (fallback_commit_vote_slot vote)
        (fallback_commit_vote_voter vote)
        (fallback_commit_vote_entries vote)
        (fallback_commit_vote_entries_signature vote)
        (fallback_commit_vote_share vote) in
    bool_decide
      (fallback_commit_vote_voter vote = claimed_voter /\
       fallback_commit_vote_domain_signature vote =
         sign_fallback_entry
           claimed_voter
           (fallback_commit_marker claimed_voter
              (fallback_commit_vote_slot vote)) /\
       fallback_commit_vote_entries_signature vote =
         sign_commit_entries
           claimed_voter
           (fallback_commit_vote_slot vote)
           (fallback_commit_vote_entries vote)) &&
    valid_commit_vote claimed_voter commit_vote.

  Variable valid_fast_commit_certificate :
    SlotT -> list Entry -> FastCommitCert -> bool.
  (* Fallback votes are signed by [fallback_vote_voter]. *)
  Variable valid_fallback_vote : Validator -> FallbackVoteMessage -> bool.
  (**
    MVBA external-validity predicate for values proposed by honest handlers.
    This is the [Valid] predicate from the paper's validated Byzantine
    agreement module; it is distinct from checking a decided MVBA certificate.
  *)
  Variable valid_mvba_input : MetaBlock -> bool.
  Variable valid_mvba_certificate : MetaBlock -> MvbaCert -> bool.

  (**
    A valid commit vote carries the canonical slot-key share of its signer.
    The model abstracts away malformed share encodings: a commit vote that
    fails its verifier releases no usable share, while a valid vote releases
    the unique share identified by its signer and slot.  This keeps the
    cryptographic representation abstract without treating first-round votes
    as key-share releases.
  *)
  Definition usable_fast_commit_vote_share
      (claimed_voter : Validator) (vote : CommitVoteRecord) : option Share :=
    if valid_commit_vote claimed_voter vote &&
       bool_decide
         (commit_vote_share vote =
          decrypt_share claimed_voter (commit_vote_slot vote))
    then Some (commit_vote_share vote)
    else None.

  (** Fallback commit votes use the same canonical slot-key share. *)
  Definition usable_fallback_commit_vote_share
      (claimed_voter : Validator) (vote : FallbackCommitVoteRecord)
      : option Share :=
    if valid_fallback_commit_vote claimed_voter vote &&
       bool_decide
         (fallback_commit_vote_share vote =
          decrypt_share claimed_voter (fallback_commit_vote_slot vote))
    then Some (fallback_commit_vote_share vote)
    else None.

  Variable try_fast_metablock : SlotT -> list VoteMessage -> option MetaBlock.
  Variable try_fast_commit_certificate :
    SlotT -> list Entry -> list CommitVoteRecord -> option FastCommitCert.
  Variable try_fallback_metablock :
    SlotT -> list FallbackVoteMessage -> option MetaBlock.

  Definition mcp_quorum_size : nat :=
    (2 * length validators) / 3 + 1.

  Definition mcp_fallback_qc_size : nat :=
    length validators / 3 + 1.

  Definition validator_member (v : Validator) : bool :=
    existsb (fun validator => bool_decide (validator = v)) validators.

  (**
    Concrete fast-path commit-vote verification.  A vote names its signer,
    slot, and exact entry vector; the signature is checked in that domain.
    Share verification is added by the concrete Cadence instantiation before
    this verifier is supplied to the handlers.
  *)
  Definition concrete_valid_commit_vote
      (claimed_voter : Validator) (vote : CommitVoteRecord) : bool :=
    bool_decide
      (commit_vote_voter vote = claimed_voter /\
       commit_vote_signature vote =
         sign_commit_entries
           claimed_voter
           (commit_vote_slot vote)
           (commit_vote_entries vote)).

  (**
    Concrete verification used by the public Cadence model.  Besides the
    commit-domain signature, it checks the TIBE share carried by the vote.
    Equality to [decrypt_share claimed_voter slot] abstracts the soundness of
    [TIBE.VerifyShare]: a Byzantine validator may release its own share, but a
    record attributed to another validator cannot carry a usable replacement.
  *)
  Definition concrete_valid_share_commit_vote
      (claimed_voter : Validator) (vote : CommitVoteRecord) : bool :=
    concrete_valid_commit_vote claimed_voter vote &&
    bool_decide
      (commit_vote_share vote =
       decrypt_share claimed_voter (commit_vote_slot vote)).

  Definition fast_commit_vote_matches
      (s : SlotT) (entries : list Entry)
      (vote : CommitVoteRecord) : bool :=
    bool_decide (commit_vote_slot vote = s) &&
    bool_decide (commit_vote_entries vote = entries) &&
    concrete_valid_commit_vote (commit_vote_voter vote) vote.

  Fixpoint fast_commit_voters_unique
      (cert : list CommitVoteRecord) : bool :=
    match cert with
    | [] => true
    | vote :: rest =>
        negb
          (existsb
             (fun other =>
                bool_decide
                  (commit_vote_voter vote = commit_vote_voter other))
             rest) &&
        fast_commit_voters_unique rest
    end.

  (**
    A concrete fast commit certificate contains a quorum of distinct
    registered validators' votes for one slot and one exact entry vector.
    Validator membership is checked here rather than inferred from packet
    source addresses, since certificates are transferable and may be relayed.
  *)
  Definition fast_commit_certificate_valid
      (s : SlotT) (entries : list Entry)
      (cert : list CommitVoteRecord) : bool :=
    bool_decide (mcp_quorum_size <= length cert) &&
    fast_commit_voters_unique cert &&
    List.forallb
      (fun vote =>
         validator_member (commit_vote_voter vote) &&
         fast_commit_vote_matches s entries vote)
      cert.

  Definition try_concrete_fast_commit_certificate
      (s : SlotT) (entries : list Entry)
      (votes : list CommitVoteRecord)
      : option (list CommitVoteRecord) :=
    let cert :=
      List.filter
        (fun vote =>
           validator_member (commit_vote_voter vote) &&
           fast_commit_vote_matches s entries vote)
        votes in
    if fast_commit_certificate_valid s entries cert
    then Some cert
    else None.

  (**
    A transferable fast certificate contains the complete share-bearing vote
    records, rather than only their aggregate signature.  Hence any receiver
    that validates this certificate obtains the same [2f+1] slot-key shares as
    the collector that formed it.
  *)
  Definition transferable_fast_commit_certificate_valid
      (s : SlotT) (entries : list Entry)
      (cert : list CommitVoteRecord) : bool :=
    fast_commit_certificate_valid s entries cert &&
    List.forallb
      (fun vote =>
         concrete_valid_share_commit_vote
           (commit_vote_voter vote) vote)
      cert.

  (**
    Certificate construction discards malformed share records before testing
    the quorum.  A Byzantine sender can therefore withhold its own share, but
    cannot prevent a quorum of valid records already received by the collector
    from becoming a transferable recovery certificate.
  *)
  Definition try_transferable_fast_commit_certificate
      (s : SlotT) (entries : list Entry)
      (votes : list CommitVoteRecord)
      : option (list CommitVoteRecord) :=
    let cert :=
      List.filter
        (fun vote =>
           validator_member (commit_vote_voter vote) &&
           fast_commit_vote_matches s entries vote &&
           concrete_valid_share_commit_vote
             (commit_vote_voter vote) vote)
        votes in
    if transferable_fast_commit_certificate_valid s entries cert
    then Some cert
    else None.

  Fixpoint signed_entry_voters_unique
      (votes : list SignedEntry) : bool :=
    match votes with
    | [] => true
    | vote :: rest =>
        negb
          (existsb
             (fun other =>
                bool_decide
                  (signed_entry_voter vote = signed_entry_voter other))
             rest) &&
        signed_entry_voters_unique rest
    end.

  Definition signed_entry_matches
      (sign : Validator -> Entry -> Sig)
      (entry : Entry) (vote : SignedEntry) : bool :=
    validator_member (signed_entry_voter vote) &&
    bool_decide (signed_entry_entry vote = entry) &&
    bool_decide
      (signed_entry_signature vote =
       sign (signed_entry_voter vote) entry).

  Definition fast_qc_valid
      (entry : Entry) (votes : list SignedEntry) : bool :=
    bool_decide (mcp_quorum_size <= length votes) &&
    signed_entry_voters_unique votes &&
    List.forallb (signed_entry_matches sign_entry entry) votes.

  Definition fallback_qc_valid
      (entry : Entry) (votes : list SignedEntry) : bool :=
    bool_decide (mcp_fallback_qc_size <= length votes) &&
    signed_entry_voters_unique votes &&
    List.forallb (signed_entry_matches sign_fallback_entry entry) votes.

  Definition fast_evidence_valid
      (s : SlotT) (proposer : Validator) (ev : Evidence) : bool :=
    match ev with
    | EvidenceFastQC entry votes =>
        bool_decide
          (entry_slot entry = s /\ entry_proposer entry = proposer) &&
        fast_qc_valid entry votes
    | _ => false
    end.

  Definition fallback_evidence_valid
      (s : SlotT) (proposer : Validator) (ev : Evidence) : bool :=
    match ev with
    | EvidenceFastQC entry votes =>
        bool_decide
          (entry_slot entry = s /\ entry_proposer entry = proposer) &&
        fast_qc_valid entry votes
    | EvidenceFallbackSigned _ _ _ _ => false
    | EvidenceFallbackQC entry votes =>
        bool_decide
          (entry_slot entry = s /\ entry_proposer entry = proposer) &&
        fallback_qc_valid entry votes
    | EvidenceEquivCert slot proposer' root1 sig1 root2 sig2 =>
        bool_decide
          (slot = s /\ proposer' = proposer /\ root1 <> root2 /\
           sig1 = sign_proposal_root proposer s root1 /\
           sig2 = sign_proposal_root proposer s root2)
    end.

  (**
    Acceptance check for one per-proposer item carried by a fallback vote.

    The paper permits exactly two forms.  A sender may relay a concrete valid
    [EvidenceFastQC], or it may contribute its own fallback-signed entry.  A
    positive fallback entry must also carry the proposer's signature for the
    named root; a negative entry carries no proposer signature.  In particular,
    received fallback votes cannot directly inject [EvidenceFallbackQC] or
    [EvidenceEquivCert] values: those are constructed locally after collecting
    a fallback quorum.
  *)
  Definition fallback_vote_evidence_valid
      (s : SlotT) (sender proposer : Validator) (ev : Evidence) : bool :=
    match ev with
    | EvidenceFastQC _ _ =>
        fast_evidence_valid s proposer ev
    | EvidenceFallbackSigned entry voter signature proposer_signature =>
        bool_decide (entry_slot entry = s) &&
        bool_decide (entry_proposer entry = proposer) &&
        bool_decide (voter = sender) &&
        bool_decide (signature = sign_fallback_entry sender entry) &&
        match entry_root entry, proposer_signature with
        | Some root, Some signature =>
            bool_decide
              (signature = sign_proposal_root proposer s root)
        | None, None => true
        | _, _ => false
        end
    | EvidenceFallbackQC _ _
    | EvidenceEquivCert _ _ _ _ _ _ => false
    end.

  (**
    Executable validation of the paper's [FallbackVote] receive rule.

    Besides authenticating the fallback-path vote itself, the verifier requires
    one item in public proposer order and checks every item with
    [fallback_vote_evidence_valid].  Thus a Byzantine sender may equivocate or
    sign arbitrary fallback entries under its own key, but it cannot make an
    invalid FastQC or another validator's fallback signature enter the local
    aggregation state as accepted evidence.
  *)
  Definition concrete_valid_fallback_vote
      (sender : Validator) (vote : FallbackVoteMessage) : bool :=
    let s := fallback_vote_slot vote in
    validator_member sender &&
    bool_decide (fallback_vote_voter vote = sender) &&
    bool_decide
      (fallback_vote_signature vote = sign_fallback_slot sender s) &&
    bool_decide
      (List.map fst (fallback_vote_evidence vote) = slot_proposers s) &&
    List.forallb
      (fun item =>
         fallback_vote_evidence_valid s sender (fst item) (snd item))
      (fallback_vote_evidence vote).

  Definition evidence_covers_slot_proposers
      (s : SlotT) (evidence : list (Validator * Evidence)) : bool :=
    bool_decide (List.map fst evidence = slot_proposers s).

  Definition all_fast_evidence_valid
      (s : SlotT) (evidence : list (Validator * Evidence)) : bool :=
    evidence_covers_slot_proposers s evidence &&
    List.forallb
      (fun item => fast_evidence_valid s (fst item) (snd item))
      evidence.

  Definition all_fallback_evidence_valid
      (s : SlotT) (evidence : list (Validator * Evidence)) : bool :=
    evidence_covers_slot_proposers s evidence &&
    List.forallb
      (fun item => fallback_evidence_valid s (fst item) (snd item))
      evidence.

  Definition fallback_path_vote_matches
      (s : SlotT) (vote : FallbackPathVoteRecord) : bool :=
    validator_member (fallback_path_vote_voter vote) &&
    bool_decide (fallback_path_vote_slot vote = s) &&
    bool_decide
      (fallback_path_vote_signature vote =
       sign_fallback_slot (fallback_path_vote_voter vote) s).

  Fixpoint fallback_path_voters_unique
      (cert : list FallbackPathVoteRecord) : bool :=
    match cert with
    | [] => true
    | vote :: rest =>
        negb
          (existsb
             (fun other =>
                bool_decide
                  (fallback_path_vote_voter vote =
                   fallback_path_vote_voter other))
             rest) &&
        fallback_path_voters_unique rest
    end.

  Definition fallback_path_certificate_valid
      (s : SlotT) (cert : list FallbackPathVoteRecord) : bool :=
    bool_decide (mcp_quorum_size <= length cert) &&
    fallback_path_voters_unique cert &&
    List.forallb (fallback_path_vote_matches s) cert.

  (**
    Concrete verification for a fast meta-block.  There is one fast QC for
    each proposer in the slot, in the public proposer order, and a fast value
    carries no fallback-path certificate.
  *)
  Definition concrete_valid_fast_metablock (mb : MetaBlock) : bool :=
    match metablock_fallback_certificate mb with
    | Some _ => false
    | None =>
        all_fast_evidence_valid
          (metablock_slot mb) (metablock_evidence mb)
    end.

  Definition signed_entry_has_voter
      (voter : Validator) (signed : SignedEntry) : bool :=
    bool_decide (signed_entry_voter signed = voter).

  Fixpoint deduplicate_signed_entries
      (votes : list SignedEntry) : list SignedEntry :=
    match votes with
    | [] => []
    | vote :: rest =>
        let deduplicated_rest := deduplicate_signed_entries rest in
        if existsb
             (signed_entry_has_voter (signed_entry_voter vote))
             deduplicated_rest
        then deduplicated_rest
        else vote :: deduplicated_rest
    end.

  Definition signed_entries_from_votes
      (votes : list VoteMessage) : list SignedEntry :=
    List.flat_map vote_message_entries votes.

  Definition signed_entries_matching
      (entry : Entry) (votes : list SignedEntry) : list SignedEntry :=
    deduplicate_signed_entries
      (List.filter
         (fun vote => bool_decide (signed_entry_entry vote = entry))
         votes).

  Fixpoint first_fast_qc_for_proposer
      (s : SlotT) (proposer : Validator)
      (candidates all_votes : list SignedEntry) : option Evidence :=
    match candidates with
    | [] => None
    | candidate :: rest =>
        let entry := signed_entry_entry candidate in
        let certificate := signed_entries_matching entry all_votes in
        if bool_decide
             (entry_slot entry = s /\ entry_proposer entry = proposer) &&
           fast_qc_valid entry certificate
        then Some (EvidenceFastQC entry certificate)
        else first_fast_qc_for_proposer s proposer rest all_votes
    end.

  Fixpoint fast_evidence_from_votes_for_proposers
      (s : SlotT) (all_votes : list SignedEntry)
      (proposers : list Validator)
      : option (list (Validator * Evidence)) :=
    match proposers with
    | [] => Some []
    | proposer :: rest =>
        match
          first_fast_qc_for_proposer s proposer all_votes all_votes,
          fast_evidence_from_votes_for_proposers s all_votes rest
        with
        | Some evidence, Some rest_evidence =>
            Some ((proposer, evidence) :: rest_evidence)
        | _, _ => None
        end
    end.

  (**
    Executable fast-path aggregator.  It copies signed entries from the vote
    messages supplied by the handler, removes repeat deliveries from the same
    voter, and returns a meta-block only when every scheduled proposer has a
    concrete fast quorum.  In particular, it has no operation that can create
    a signature.
  *)
  Definition try_concrete_fast_metablock
      (s : SlotT) (votes : list VoteMessage) : option MetaBlock :=
    let all_votes := signed_entries_from_votes votes in
    match
      fast_evidence_from_votes_for_proposers
        s all_votes (slot_proposers s)
    with
    | Some evidence => Some (mkMetaBlock s evidence None)
    | None => None
    end.

  (**
    External validity for MVBA inputs.  An all-fast value is justified by its
    per-proposer fast QCs.  Any value using fallback evidence additionally
    carries a quorum of mutually exclusive fallback-path votes.  Bare fallback
    signed entries are never externally valid: the concrete builder must first
    turn them into a [FallbackQC] or [EquivCert].
  *)
  Definition concrete_valid_mvba_input (mb : MetaBlock) : bool :=
    let s := metablock_slot mb in
    let evidence := metablock_evidence mb in
    match metablock_fallback_certificate mb with
    | None => all_fast_evidence_valid s evidence
    | Some cert =>
        all_fallback_evidence_valid s evidence &&
        fallback_path_certificate_valid s cert
    end.

  Definition fallback_commit_vote_matches
      (s : SlotT) (entries : list Entry)
      (vote : FallbackCommitVoteRecord) : bool :=
    bool_decide (fallback_commit_vote_slot vote = s) &&
    bool_decide (fallback_commit_vote_entries vote = entries) &&
    valid_fallback_commit_vote (fallback_commit_vote_voter vote) vote.

  Fixpoint fallback_commit_voters_unique
      (cert : list FallbackCommitVoteRecord) : bool :=
    match cert with
    | [] => true
    | vote :: rest =>
        negb
          (existsb
             (fun other =>
                bool_decide
                  (fallback_commit_vote_voter vote =
                   fallback_commit_vote_voter other))
             rest) &&
        fallback_commit_voters_unique rest
    end.

  (**
    A transferable fallback certificate is the concrete list of its commit
    votes, not only an aggregate signature.  Validation therefore checks a
    quorum of distinct vote records.  [valid_fallback_commit_vote] routes each
    record's entry signature and attached TIBE share through the same
    [valid_commit_vote] supplied for the fast path.  Relaying this certificate
    therefore relays verified decryption shares rather than leaving a receiver
    dependent on shares selectively sent to the original collector.
  *)
  Definition fallback_commit_certificate_valid
      (s : SlotT) (entries : list Entry)
      (cert : list FallbackCommitVoteRecord) : bool :=
    bool_decide (mcp_quorum_size <= length cert) &&
    fallback_commit_voters_unique cert &&
    List.forallb (fallback_commit_vote_matches s entries) cert.

  (**
    Select at most one matching vote for each registered validator.  This makes
    certificate construction insensitive to duplicate packet deliveries and
    to unrelated votes for another MVBA decision, without manufacturing any
    vote or signature.
  *)
  Fixpoint select_fallback_commit_votes
      (registered : list Validator)
      (s : SlotT) (entries : list Entry)
      (votes : list FallbackCommitVoteRecord)
      : list FallbackCommitVoteRecord :=
    match registered with
    | [] => []
    | voter :: rest =>
        let selected_rest :=
          select_fallback_commit_votes rest s entries votes in
        match
          List.find
            (fun vote =>
               bool_decide (fallback_commit_vote_voter vote = voter) &&
               fallback_commit_vote_matches s entries vote)
            votes
        with
        | Some vote => vote :: selected_rest
        | None => selected_rest
        end
    end.

  Definition try_fallback_commit_certificate
      (s : SlotT) (entries : list Entry)
      (votes : list FallbackCommitVoteRecord)
      : option (list FallbackCommitVoteRecord) :=
    let cert :=
      select_fallback_commit_votes validators s entries votes in
    if fallback_commit_certificate_valid s entries cert
    then Some cert
    else None.

  Inductive RetainedFinalizationCertificate : Type :=
  | RetainedFastCommitCertificate
      (retained_fast_slot : SlotT)
      (retained_fast_entries : list Entry)
      (retained_fast_certificate : FastCommitCert)
  | RetainedFallbackCommitCertificate
      (retained_fallback_slot : SlotT)
      (retained_fallback_entries : list Entry)
      (retained_fallback_certificate : list FallbackCommitVoteRecord).

  #[global] Instance retained_finalization_certificate_eq_decision :
    EqDecision RetainedFinalizationCertificate.
  Proof. mcp_decide_equality. Defined.

  Definition retained_finalization_slot
      (cert : RetainedFinalizationCertificate) : SlotT :=
    match cert with
    | RetainedFastCommitCertificate s _ _ => s
    | RetainedFallbackCommitCertificate s _ _ => s
    end.

  Definition retained_finalization_entries
      (cert : RetainedFinalizationCertificate) : list Entry :=
    match cert with
    | RetainedFastCommitCertificate _ entries _ => entries
    | RetainedFallbackCommitCertificate _ entries _ => entries
    end.

  Definition retained_finalization_shares
      (cert : RetainedFinalizationCertificate) : list (Validator * Share) :=
    match cert with
    | RetainedFastCommitCertificate _ _ cert => fast_certificate_shares cert
    | RetainedFallbackCommitCertificate _ _ votes =>
        map (fun vote =>
          (fallback_commit_vote_voter vote, fallback_commit_vote_share vote)) votes
    end.

  (**
    Receive-triggered messages whose response may be blocked until local
    participation starts.  Commitment certificates are excluded because their
    receive rule already stores them in [RetainedFinalizationCertificate]
    without sending anything.
  *)
  Inductive BufferedMcpMessage : Type :=
  | BufferedVote
      (buffered_vote : VoteMessage)
  | BufferedFastBlock
      (buffered_fast_block_slot : SlotT)
      (buffered_fast_block : MetaBlock)
  | BufferedCommitVote
      (buffered_commit_vote : CommitVoteRecord)
  | BufferedFallbackVote
      (buffered_fallback_vote : FallbackVoteMessage)
  | BufferedFallbackCommitVote
      (buffered_fallback_commit_vote : FallbackCommitVoteRecord).

  #[global] Instance buffered_mcp_message_eq_decision :
    EqDecision BufferedMcpMessage.
  Proof. mcp_decide_equality. Defined.

  Inductive McpMessage : Type :=
  | MMsgChunk
      (chunk_msg : ChunkMessage)
  | MMsgVote
      (vote_msg : VoteMessage)
  | MMsgFastBlock
      (fast_block_slot : SlotT)
      (fast_block : MetaBlock)
  | MMsgCommitVote
      (commit_vote : CommitVoteRecord)
  | MMsgFastCommitQC
      (fast_commit_slot : SlotT)
      (fast_commit_entries : list Entry)
      (fast_commit_certificate : FastCommitCert)
  | MMsgFallbackVote
      (fallback_vote : FallbackVoteMessage)
  | MMsgFallbackCommitVote
      (fallback_commit_vote : FallbackCommitVoteRecord)
  | MMsgFallbackCommitQC
      (fallback_commit_slot : SlotT)
      (fallback_commit_entries : list Entry)
      (fallback_commit_certificate : list FallbackCommitVoteRecord)
  | MMsgRecoveryBundle
      (recovery_certificate : RetainedFinalizationCertificate)
      (recovery_chunks : list ChunkMessage)
  | MMsgCommit
      (commit_slot : SlotT)
      (commit_block : MetaBlock)
      (commit_certificate : MvbaCert)
  | MMsgBufferedReplay
      (replay_original_src : Validator)
      (replay_message : BufferedMcpMessage).

  #[global] Instance mcp_message_eq_decision : EqDecision McpMessage.
  Proof. mcp_decide_equality. Defined.

  (**
    Recover the ordinary Chorus message represented by a local buffered work
    item.  [MMsgBufferedReplay] is an internal envelope rather than a wire-level
    protocol message: it lets the existing timed semantics schedule local work
    without misclassifying a replayed vote as a fresh vote emitted by the node
    opening the slot.
  *)
  Definition buffered_mcp_message_payload
      (msg : BufferedMcpMessage) : McpMessage :=
    match msg with
    | BufferedVote vote => MMsgVote vote
    | BufferedFastBlock s mb => MMsgFastBlock s mb
    | BufferedCommitVote vote => MMsgCommitVote vote
    | BufferedFallbackVote vote => MMsgFallbackVote vote
    | BufferedFallbackCommitVote vote => MMsgFallbackCommitVote vote
    end.

  Definition buffered_mcp_message_slot
      (msg : BufferedMcpMessage) : SlotT :=
    match msg with
    | BufferedVote vote => vote_message_slot vote
    | BufferedFastBlock s _ => s
    | BufferedCommitVote vote => commit_vote_slot vote
    | BufferedFallbackVote vote => fallback_vote_slot vote
    | BufferedFallbackCommitVote vote => fallback_commit_vote_slot vote
    end.

  (** The consensus slot named by a network message. *)
  Definition mcp_message_slot (msg : McpMessage) : SlotT :=
    match msg with
    | MMsgChunk chunk => chunk_header_slot (chunk_message_header chunk)
    | MMsgVote vote => vote_message_slot vote
    | MMsgFastBlock s _ => s
    | MMsgCommitVote vote => commit_vote_slot vote
    | MMsgFastCommitQC s _ _ => s
    | MMsgFallbackVote vote => fallback_vote_slot vote
    | MMsgFallbackCommitVote vote => fallback_commit_vote_slot vote
    | MMsgFallbackCommitQC s _ _ => s
    | MMsgRecoveryBundle cert _ => retained_finalization_slot cert
    | MMsgCommit s _ _ => s
    | MMsgBufferedReplay _ buffered => buffered_mcp_message_slot buffered
    end.

  Definition retained_finalization_message
      (cert : RetainedFinalizationCertificate) : McpMessage :=
    match cert with
    | RetainedFastCommitCertificate s entries fast_cert =>
        MMsgFastCommitQC s entries fast_cert
    | RetainedFallbackCommitCertificate s entries fallback_cert =>
        MMsgFallbackCommitQC s entries fallback_cert
    end.

  Definition retained_finalization_certificate_valid
      (cert : RetainedFinalizationCertificate) : bool :=
    match cert with
    | RetainedFastCommitCertificate s entries fast_cert =>
        valid_fast_commit_certificate s entries fast_cert
    | RetainedFallbackCommitCertificate s entries fallback_cert =>
        fallback_commit_certificate_valid s entries fallback_cert
    end.

  (**
    Availability evidence carried by the concrete, non-compact commitment
    certificates used by the public Cadence model.  A certificate carries a
    quorum of shares for its own slot, rather than merely asserting that some
    collector once saw those shares.  This is the property that makes a
    re-broadcast commitment proof sufficient to transfer the TIBE shares to a
    new receiver.  Chunk availability is a separate DA obligation.
  *)
  Definition retained_certificate_carries_share_quorum
      (fast_certificate_votes : FastCommitCert -> list CommitVoteRecord)
      (cert : RetainedFinalizationCertificate) : Prop :=
    match cert with
    | RetainedFastCommitCertificate s _ fast_cert =>
        let votes := fast_certificate_votes fast_cert in
        mcp_quorum_size <= length votes /\
        Forall
          (fun vote =>
            commit_vote_share vote =
              decrypt_share (commit_vote_voter vote) s)
          votes
    | RetainedFallbackCommitCertificate s _ votes =>
        mcp_quorum_size <= length votes /\
        Forall
          (fun vote =>
            fallback_commit_vote_share vote =
              decrypt_share (fallback_commit_vote_voter vote) s)
          votes
    end.

  Inductive McpInput : Type :=
  | MInputProposal
      (input_proposal : ProposalT)
  | MInputOpenSlot
      (input_slot : SlotT)
  | MInputMvbaDecision
      (mvba_decision_slot : SlotT)
      (mvba_decision_block : MetaBlock)
      (mvba_decision_certificate : MvbaCert).

  #[global] Instance mcp_input_eq_decision : EqDecision McpInput.
  Proof. mcp_decide_equality. Defined.

  Inductive McpTimer : Type :=
  | MTimerSlotStart
      (timer_slot : SlotT)
  | MTimerVote
      (timer_slot : SlotT)
  | MTimerFallback
      (timer_slot : SlotT)
  | MTimerMvba
      (timer_slot : SlotT).

  #[global] Instance mcp_timer_eq_decision : EqDecision McpTimer.
  Proof. mcp_decide_equality. Defined.

  Inductive McpOutput : Type :=
  | MOutputFinalized
      (finalized_vector : ProposalVectorT)
  | MOutputLog
      (current_log : McpLogT)
  (** A recovered fast-path vector emitted before local certificate
      aggregation.  Its [2f+1] matching votes already suffice to construct the
      full fast commit certificate, so it is not based on a weaker quorum. *)
  | MOutputSpeculative
      (speculative_vector : ProposalVectorT)
  | MOutputOpened
      (opened_slot : SlotT)
  | MOutputCompleted
      (completed_vector_slot : nat)
  | MOutputMvbaPropose
      (mvba_slot : SlotT)
      (mvba_block : MetaBlock).

  #[global] Instance mcp_output_eq_decision : EqDecision McpOutput.
  Proof. mcp_decide_equality. Defined.

  Variable byzantine_init : Validator -> ByzantineData.
  Variable byzantine_net_handler :
    Validator -> Validator -> McpMessage -> ByzantineData ->
    list McpOutput * ByzantineData * list (Validator * McpMessage).
  Variable byzantine_input_handler :
    Validator -> McpInput -> ByzantineData ->
    list McpOutput * ByzantineData * list (Validator * McpMessage).
  Variable byzantine_startup_handler :
    Validator -> ByzantineData ->
    list McpOutput * ByzantineData * list (Validator * McpMessage) *
      list (timer_command McpTimer).
  Variable byzantine_timer_handler :
    Validator -> McpTimer -> ByzantineData ->
    list McpOutput * ByzantineData * list (Validator * McpMessage) *
      list (timer_command McpTimer).

  Record McpSlotState : Type := mkMcpSlotState {
    (* Slot whose per-slot protocol state this record stores. *)
    mss_slot : SlotT;
    (* Validated chunks known locally, including chunks that arrived late. *)
    mss_chunks : list ChunkMessage;
    (* Validated chunks that arrived before the local voting deadline. *)
    mss_vote_chunks : list ChunkMessage;
    (* Proposal votes accepted by the fast/fallback logic. *)
    mss_votes : list VoteMessage;
    (* Whether this validator already executed its own deadline vote action. *)
    mss_own_vote_sent : bool;
    (* Whether the local all-FastQC transition has already emitted FastBlock. *)
    mss_fast_block_sent : bool;
    (* Strongest per-proposer evidence known locally. *)
    mss_evidence : list (Validator * Evidence);
    (* Fallback votes accepted locally. *)
    mss_fallback_votes : list FallbackVoteMessage;
    (* Fast-path commit votes accepted locally. *)
    mss_commit_votes : list CommitVoteRecord;
    (* Fallback commit votes accepted after an MVBA decision. *)
    mss_fallback_commit_votes : list FallbackCommitVoteRecord;
    (* Whether this validator already used its second-phase vote. *)
    mss_path_vote : PathVote;
    (* Whether this validator already proposed a value to MVBA. *)
    mss_mvba_invoked : bool;
    (*
      A certified MVBA decision whose fallback commit vote is waiting for this
      validator's assigned chunks.  The paper requires those chunks to be
      re-broadcast before the share-bearing commit vote is cast.
    *)
    mss_pending_mvba_decision : option MetaBlock;
    (*
      Valid received messages whose response rule was blocked because this
      validator had not yet started participating in the slot.  The paper
      requires these messages to remain buffered; opening the slot releases
      them through the ordinary network-handler path.
    *)
    mss_buffered_messages : list (Validator * BufferedMcpMessage);
    (* Whether a finalization output has already been emitted for this slot. *)
    mss_finalized : bool;
  }.

  #[global] Instance mcp_slot_state_eq_decision :
    EqDecision McpSlotState.
  Proof. mcp_decide_equality. Defined.

  Record McpLocalState : Type := mkMcpLocalState {
    (* Per-slot state indexed by the full read-only slot record. *)
    mls_slots : list (SlotT * McpSlotState);
    (* Proposals supplied locally but not yet disseminated. *)
    mls_pending_proposals : list ProposalT;
    (* Append-only external log as represented by this validator. *)
    mls_log : McpLogT;
    (* Finalized vectors waiting for the Conductor completion frontier. *)
    mls_finalized_vectors : list ProposalVectorT;
    (*
      Valid commitment certificates retained either for later activation or
      for retransmission.  A certificate received before the slot is active
      remains here until opening executes its blocked receive rule.  After
      finalization, retaining the original wire evidence lets the node answer
      a fresh post-GST vote retry without reconstructing an abstract
      certificate.
    *)
    mls_finalization_certificates : list RetainedFinalizationCertificate;
    (* Slots opened by the conductor layer. *)
    mls_open_slots : list SlotT;
    (* Slot numbers that really finalized and were reported complete. *)
    mls_completed_slots : list nat;
    (* Slot numbers locally skipped by opening a later slot. *)
    mls_skipped_slots : list nat;
  }.

  #[global] Instance mcp_local_state_eq_decision :
    EqDecision McpLocalState.
  Proof. mcp_decide_equality. Defined.

  Inductive McpNodeState : Type :=
  | McpHonestState
      (honest_state : McpLocalState)
  | McpByzantineState
      (byzantine_state : ByzantineData).

  #[global] Instance mcp_node_state_eq_decision :
    EqDecision McpNodeState.
  Proof. mcp_decide_equality. Defined.

  Definition initial_slot_state (s : SlotT) : McpSlotState :=
    {|
      mss_slot := s;
      mss_chunks := [];
      mss_vote_chunks := [];
      mss_votes := [];
      mss_own_vote_sent := false;
      mss_fast_block_sent := false;
      mss_evidence := [];
      mss_fallback_votes := [];
      mss_commit_votes := [];
      mss_fallback_commit_votes := [];
      mss_path_vote := PathVoteNone;
      mss_mvba_invoked := false;
      mss_pending_mvba_decision := None;
      mss_buffered_messages := [];
      mss_finalized := false;
    |}.

  Definition initial_mcp_local_state : McpLocalState :=
    {|
      mls_slots := [];
      mls_pending_proposals := [];
      mls_log := [];
      mls_finalized_vectors := [];
      mls_finalization_certificates := [];
      mls_open_slots := [];
      mls_completed_slots := [];
      mls_skipped_slots := [];
    |}.

  Definition initial_node_state (v : Validator) : McpNodeState :=
    if node_is_honest v
    then McpHonestState initial_mcp_local_state
    else McpByzantineState (byzantine_init v).

  Definition broadcast (msg : McpMessage) : list (Validator * McpMessage) :=
    List.map (fun dst => (dst, msg)) validators.

  Fixpoint lookup_slot_state
      (s : SlotT) (states : list (SlotT * McpSlotState))
      : option McpSlotState :=
    match states with
    | [] => None
    | (s', st) :: rest =>
        if bool_decide (s' = s)
        then Some st
        else lookup_slot_state s rest
    end.

  Fixpoint upsert_slot_state
      (s : SlotT) (slot_state : McpSlotState)
      (states : list (SlotT * McpSlotState)) : list (SlotT * McpSlotState) :=
    match states with
    | [] => [(s, slot_state)]
    | (s', st) :: rest =>
        if bool_decide (s' = s)
        then (s, slot_state) :: rest
        else (s', st) :: upsert_slot_state s slot_state rest
    end.

  Definition get_slot_state
      (s : SlotT) (st : McpLocalState) : McpSlotState :=
    match lookup_slot_state s (mls_slots st) with
    | Some slot_state => slot_state
    | None => initial_slot_state s
    end.

  Definition put_slot_state
      (s : SlotT) (slot_state : McpSlotState)
      (st : McpLocalState) : McpLocalState :=
    {|
      mls_slots :=
        upsert_slot_state s slot_state (mls_slots st);
      mls_pending_proposals := mls_pending_proposals st;
      mls_log := mls_log st;
      mls_finalized_vectors := mls_finalized_vectors st;
      mls_finalization_certificates := mls_finalization_certificates st;
      mls_open_slots := mls_open_slots st;
      mls_completed_slots := mls_completed_slots st;
      mls_skipped_slots := mls_skipped_slots st;
    |}.

  Definition update_slot_state
      (s : SlotT) (f : McpSlotState -> McpSlotState)
      (st : McpLocalState) : McpLocalState :=
    put_slot_state s (f (get_slot_state s st)) st.

  Definition set_buffered_messages
      (messages : list (Validator * BufferedMcpMessage))
      (slot_state : McpSlotState) : McpSlotState :=
    {|
      mss_slot := mss_slot slot_state;
      mss_chunks := mss_chunks slot_state;
      mss_vote_chunks := mss_vote_chunks slot_state;
      mss_votes := mss_votes slot_state;
      mss_own_vote_sent := mss_own_vote_sent slot_state;
      mss_fast_block_sent := mss_fast_block_sent slot_state;
      mss_evidence := mss_evidence slot_state;
      mss_fallback_votes := mss_fallback_votes slot_state;
      mss_commit_votes := mss_commit_votes slot_state;
      mss_fallback_commit_votes := mss_fallback_commit_votes slot_state;
      mss_path_vote := mss_path_vote slot_state;
      mss_mvba_invoked := mss_mvba_invoked slot_state;
      mss_pending_mvba_decision := mss_pending_mvba_decision slot_state;
      mss_buffered_messages := messages;
      mss_finalized := mss_finalized slot_state;
    |}.

  Definition buffer_message_for_slot
      (should_buffer : bool)
      (s : SlotT) (src : Validator) (msg : BufferedMcpMessage)
      (st : McpLocalState) : McpLocalState :=
    let slot_state := get_slot_state s st in
    put_slot_state s
      (set_buffered_messages
         (if should_buffer
          then (src, msg) :: mss_buffered_messages slot_state
          else mss_buffered_messages slot_state)
         slot_state)
      st.

  (**
    Release a slot's receive buffer through the ordinary network-handler path.
    The local loopback envelope preserves the source of the original receive
    event and distinguishes replayed work from a newly emitted protocol
    message.  Reversing restores receive order because buffering prepends.
  *)
  Definition buffered_messages_for_replay
      (me : Validator) (s : SlotT) (slot_state : McpSlotState)
      : list (Validator * McpMessage) :=
    List.map
      (fun buffered =>
         (me, MMsgBufferedReplay (fst buffered) (snd buffered)))
      (List.filter
         (fun buffered =>
            bool_decide
              (buffered_mcp_message_slot (snd buffered) = s))
         (List.rev (mss_buffered_messages slot_state))).

  Fixpoint finalization_certificate_for
      (s : SlotT) (certificates : list RetainedFinalizationCertificate)
      : option RetainedFinalizationCertificate :=
    match certificates with
    | [] => None
    | cert :: rest =>
        if bool_decide (retained_finalization_slot cert = s)
        then Some cert
        else finalization_certificate_for s rest
    end.

  Definition remember_finalization_certificate
      (cert : RetainedFinalizationCertificate) (st : McpLocalState)
      : McpLocalState :=
    {|
      mls_slots := mls_slots st;
      mls_pending_proposals := mls_pending_proposals st;
      mls_log := mls_log st;
      mls_finalized_vectors := mls_finalized_vectors st;
      mls_finalization_certificates :=
        cert :: mls_finalization_certificates st;
      mls_open_slots := mls_open_slots st;
      mls_completed_slots := mls_completed_slots st;
      mls_skipped_slots := mls_skipped_slots st;
    |}.

  Definition slot_opened (s : SlotT) (st : McpLocalState) : bool :=
    existsb
      (fun s' => bool_decide (s' = s))
      (mls_open_slots st).

  Definition slot_number_opened
      (slot_no : nat) (opened : list SlotT) : bool :=
    existsb
      (fun s => bool_decide (slot_number s = slot_no))
      opened.

  Definition slot_number_completed
      (slot_no : nat) (completed : list nat) : bool :=
    existsb (fun n => bool_decide (n = slot_no)) completed.

  Definition slot_number_skipped
      (slot_no : nat) (skipped : list nat) : bool :=
    existsb (fun n => bool_decide (n = slot_no)) skipped.

  Definition slot_number_resolved
      (slot_no : nat) (completed skipped : list nat) : bool :=
    slot_number_completed slot_no completed ||
    slot_number_skipped slot_no skipped.

  Definition slot_finalized (s : SlotT) (st : McpLocalState) : bool :=
    mss_finalized (get_slot_state s st).

  Definition slot_skipped (s : SlotT) (st : McpLocalState) : bool :=
    slot_number_skipped (slot_number s) (mls_skipped_slots st).

  Definition slot_resolved (s : SlotT) (st : McpLocalState) : bool :=
    slot_number_resolved
      (slot_number s) (mls_completed_slots st) (mls_skipped_slots st).

  Definition active_participating (s : SlotT) (st : McpLocalState) : bool :=
    slot_opened s st &&
    negb (slot_finalized s st) &&
    negb (slot_skipped s st).

  Definition add_open_slot (s : SlotT) (st : McpLocalState) : McpLocalState :=
    if slot_opened s st
    then st
    else
      {|
        mls_slots := mls_slots (put_slot_state s (get_slot_state s st) st);
        mls_pending_proposals := mls_pending_proposals st;
        mls_log := mls_log st;
        mls_finalized_vectors := mls_finalized_vectors st;
        mls_finalization_certificates := mls_finalization_certificates st;
        mls_open_slots := s :: mls_open_slots st;
        mls_completed_slots := mls_completed_slots st;
        mls_skipped_slots := mls_skipped_slots st;
      |}.

  Definition last_log_slot_number (log : McpLogT) : nat :=
    match List.rev log with
    | [] => 0
    | pv :: _ => slot_number (pv_slot pv)
    end.

  Fixpoint finalized_vector_for_slot
      (slot_no : nat) (finalized : list ProposalVectorT)
      : option ProposalVectorT :=
    match finalized with
    | [] => None
    | pv :: rest =>
        if bool_decide (slot_number (pv_slot pv) = slot_no)
        then Some pv
        else finalized_vector_for_slot slot_no rest
    end.

  Fixpoint flush_completed_log_from
      (fuel next_slot : nat)
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) : McpLogT :=
    match fuel with
    | 0 => log
    | S fuel' =>
        if slot_number_resolved next_slot completed skipped
        then
          let log' :=
            if slot_number_skipped next_slot skipped
            then log
            else
              match finalized_vector_for_slot next_slot finalized with
              | Some pv => log ++ [pv]
              | None => log
              end in
          flush_completed_log_from
            fuel' (S next_slot) completed skipped finalized log'
        else log
    end.

  Definition flush_completed_log
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) : McpLogT :=
    flush_completed_log_from
      (length completed + length skipped)
      (S (last_log_slot_number log))
      completed skipped finalized log.

  Definition mark_completed
      (slot_no : nat) (st : McpLocalState) : McpLocalState :=
    let completed := slot_no :: mls_completed_slots st in
    let new_log :=
      flush_completed_log
        completed (mls_skipped_slots st)
        (mls_finalized_vectors st) (mls_log st) in
    {|
      mls_slots := mls_slots st;
      mls_pending_proposals := mls_pending_proposals st;
      mls_log := new_log;
      mls_finalized_vectors := mls_finalized_vectors st;
      mls_finalization_certificates := mls_finalization_certificates st;
      mls_open_slots := mls_open_slots st;
      mls_completed_slots := completed;
      mls_skipped_slots := mls_skipped_slots st;
    |}.

  Fixpoint implicit_skipped_numbers_from
      (fuel next_slot upper_slot : nat)
      (opened : list SlotT) (completed : list nat)
      : list nat :=
    match fuel with
    | 0 => []
    | S fuel' =>
        if bool_decide (next_slot < upper_slot)
        then
          let rest :=
            implicit_skipped_numbers_from
              fuel' (S next_slot) upper_slot opened completed in
          if slot_number_opened next_slot opened ||
             slot_number_completed next_slot completed
          then rest
          else next_slot :: rest
        else []
    end.

  Definition implicit_skipped_numbers
      (opened_slot : SlotT)
      (opened : list SlotT) (completed : list nat) : list nat :=
    implicit_skipped_numbers_from
      (slot_number opened_slot) 1 (slot_number opened_slot)
      opened completed.

  Definition mark_skipped_many
      (slot_nos : list nat) (st : McpLocalState) : McpLocalState :=
    let skipped := slot_nos ++ mls_skipped_slots st in
    let new_log :=
      flush_completed_log
        (mls_completed_slots st) skipped
        (mls_finalized_vectors st) (mls_log st) in
    {|
      mls_slots := mls_slots st;
      mls_pending_proposals := mls_pending_proposals st;
      mls_log := new_log;
      mls_finalized_vectors := mls_finalized_vectors st;
      mls_finalization_certificates := mls_finalization_certificates st;
      mls_open_slots := mls_open_slots st;
      mls_completed_slots := mls_completed_slots st;
      mls_skipped_slots := skipped;
    |}.

  Definition open_slot_and_skip_lower
      (s : SlotT) (st : McpLocalState) : McpLocalState :=
    let st_open := add_open_slot s st in
    mark_skipped_many
      (implicit_skipped_numbers
         s (mls_open_slots st_open) (mls_completed_slots st_open))
      st_open.

  Definition set_pending_proposals
      (pending : list ProposalT) (st : McpLocalState) : McpLocalState :=
    {|
      mls_slots := mls_slots st;
      mls_pending_proposals := pending;
      mls_log := mls_log st;
      mls_finalized_vectors := mls_finalized_vectors st;
      mls_finalization_certificates := mls_finalization_certificates st;
      mls_open_slots := mls_open_slots st;
      mls_completed_slots := mls_completed_slots st;
      mls_skipped_slots := mls_skipped_slots st;
    |}.

  Definition slot_proposer_member (me : Validator) (s : SlotT) : bool :=
    existsb (fun proposer => bool_decide (proposer = me)) (slot_proposers s).

  Definition own_slot_proposal
      (me : Validator) (proposal : ProposalT) : bool :=
    bool_decide
      (proposal_proposer proposal = me /\
       slot_proposer_member me (proposal_slot proposal) = true).

  Definition same_pending_proposal_key
      (left right : ProposalT) : bool :=
    bool_decide
      (proposal_slot left = proposal_slot right /\
       proposal_proposer left = proposal_proposer right).

  Definition pending_proposal_seen
      (proposal : ProposalT) (pending : list ProposalT) : bool :=
    existsb (same_pending_proposal_key proposal) pending.

  Definition add_pending_proposal
      (proposal : ProposalT) (st : McpLocalState) : McpLocalState :=
    if pending_proposal_seen proposal (mls_pending_proposals st)
    then st
    else set_pending_proposals (proposal :: mls_pending_proposals st) st.

  Fixpoint root_for_proposer
      (me proposer : Validator) (chunks : list ChunkMessage) : option Root :=
    match chunks with
    | [] => None
    | chunk :: rest =>
        let header := chunk_message_header chunk in
        if bool_decide
             (chunk_message_recipient chunk = me /\
              chunk_header_proposer header = proposer)
        then Some (chunk_header_root header)
        else root_for_proposer me proposer rest
    end.

  Definition chunks_for_vote
      (me : Validator) (s : SlotT) (chunks : list ChunkMessage)
      : list ChunkMessage :=
    List.filter
      (fun chunk =>
         bool_decide
           (chunk_message_recipient chunk = me /\
            chunk_header_slot (chunk_message_header chunk) = s))
      chunks.

  Definition entry_for_proposer
      (me : Validator) (s : SlotT) (chunks : list ChunkMessage)
      (proposer : Validator) : Entry :=
    (* A positive entry must have its symbol in this vote's outgoing chunks.
       Valid chunks for another slot must not select this slot's root. *)
    mkEntry s proposer
      (root_for_proposer me proposer (chunks_for_vote me s chunks)).

  Definition signed_entries_for_vote
      (me : Validator) (s : SlotT) (chunks : list ChunkMessage)
      : list SignedEntry :=
    List.map
      (fun proposer =>
         let entry := entry_for_proposer me s chunks proposer in
         mkSignedEntry entry me (sign_entry me entry))
      (slot_proposers s).

  (**
    A locally stored chunk is one distinct erasure-code symbol for [entry].
    This predicate does not repeat [valid_chunk_message]: [mss_chunks] is the
    post-validation DA store, and both standalone and vote-carried chunks pass
    that verifier before [record_chunk] inserts them.
  *)
  Definition chunk_matches_entry_for_recipient
      (entry : Entry) (recipient : Validator)
      (chunk : ChunkMessage) : bool :=
    let header := chunk_message_header chunk in
    match entry_root entry with
    | None => false
    | Some root =>
        bool_decide
          (chunk_message_recipient chunk = recipient /\
           chunk_header_slot header = entry_slot entry /\
           chunk_header_proposer header = entry_proposer entry /\
           chunk_header_root header = root)
    end.

  (**
    A positive entry is decodable once the local DA store contains [f+1]
    valid symbols at distinct registered validator indices.  Negative entries
    require no proposal data.  Counting over [validators] prevents duplicate
    packet deliveries from being counted twice.
  *)
  Definition entry_chunk_quorum_reached
      (entry : Entry) (chunks : list ChunkMessage) : bool :=
    match entry_root entry with
    | None => true
    | Some _ =>
        bool_decide
          (mcp_fallback_qc_size <=
           length
             (List.filter
                (fun recipient =>
                   existsb
                     (chunk_matches_entry_for_recipient entry recipient)
                     chunks)
                validators))
    end.

  Definition entries_chunk_quorums_reached
      (entries : list Entry) (chunks : list ChunkMessage) : bool :=
    List.forallb
      (fun entry => entry_chunk_quorum_reached entry chunks)
      entries.

  (**
    A recovery bundle is the transferable commit proof together with the
    DA symbols that made recovery possible at its sender.  The receiver checks
    the certificate, validates every supplied symbol, and checks that the
    bundle reaches the erasure-code threshold.  Wrong-slot extras are harmless:
    [entry_chunk_quorum_reached] counts only symbols matching each certified
    entry.
  *)
  Definition recovery_bundle_valid
      (cert : RetainedFinalizationCertificate)
      (chunks : list ChunkMessage) : bool :=
    retained_finalization_certificate_valid cert &&
    List.forallb valid_chunk_message chunks &&
    entries_chunk_quorums_reached
      (retained_finalization_entries cert) chunks.

  (**
    Local precondition for the paper's blocking [recoverProposals] operation.
    Certificate validity supplies a quorum of verified slot-key shares in the
    public concrete instantiation, while [entries_chunk_quorums_reached]
    checks the receiver's own DA store for enough distinct chunks.
  *)
  Definition retained_finalization_recovery_ready
      (cert : RetainedFinalizationCertificate)
      (st : McpLocalState) : bool :=
    let s := retained_finalization_slot cert in
    retained_finalization_certificate_valid cert &&
    entries_chunk_quorums_reached
      (retained_finalization_entries cert)
      (mss_chunks (get_slot_state s st)).

  (** Select a retained certificate that the local DA store can recover now.

      Several valid certificates for one slot may arrive in different orders.
      A compact certificate received after a recovery bundle must not hide the
      recoverable certificate behind it and stall [MInputOpenSlot] or a later
      chunk-triggered retry. *)
  Fixpoint ready_finalization_certificate_for
      (s : SlotT) (st : McpLocalState)
      (certificates : list RetainedFinalizationCertificate)
      : option RetainedFinalizationCertificate :=
    match certificates with
    | [] => None
    | cert :: rest =>
        if bool_decide (retained_finalization_slot cert = s) &&
           retained_finalization_recovery_ready cert st
        then Some cert
        else ready_finalization_certificate_for s st rest
    end.

  Definition set_pending_mvba_decision
      (mb : MetaBlock) (slot_state : McpSlotState) : McpSlotState :=
    {|
      mss_slot := mss_slot slot_state;
      mss_chunks := mss_chunks slot_state;
      mss_vote_chunks := mss_vote_chunks slot_state;
      mss_votes := mss_votes slot_state;
      mss_own_vote_sent := mss_own_vote_sent slot_state;
      mss_fast_block_sent := mss_fast_block_sent slot_state;
      mss_evidence := mss_evidence slot_state;
      mss_fallback_votes := mss_fallback_votes slot_state;
      mss_commit_votes := mss_commit_votes slot_state;
      mss_fallback_commit_votes := mss_fallback_commit_votes slot_state;
      mss_path_vote := mss_path_vote slot_state;
      mss_mvba_invoked := mss_mvba_invoked slot_state;
      mss_pending_mvba_decision := Some mb;
      mss_buffered_messages := mss_buffered_messages slot_state;
      mss_finalized := mss_finalized slot_state;
    |}.

  Definition clear_pending_mvba_decision
      (slot_state : McpSlotState) : McpSlotState :=
    {|
      mss_slot := mss_slot slot_state;
      mss_chunks := mss_chunks slot_state;
      mss_vote_chunks := mss_vote_chunks slot_state;
      mss_votes := mss_votes slot_state;
      mss_own_vote_sent := mss_own_vote_sent slot_state;
      mss_fast_block_sent := mss_fast_block_sent slot_state;
      mss_evidence := mss_evidence slot_state;
      mss_fallback_votes := mss_fallback_votes slot_state;
      mss_commit_votes := mss_commit_votes slot_state;
      mss_fallback_commit_votes := mss_fallback_commit_votes slot_state;
      mss_path_vote := mss_path_vote slot_state;
      mss_mvba_invoked := mss_mvba_invoked slot_state;
      mss_pending_mvba_decision := None;
      mss_buffered_messages := mss_buffered_messages slot_state;
      mss_finalized := mss_finalized slot_state;
    |}.

  Definition assigned_chunk_for_entry
      (me : Validator) (entry : Entry) (chunks : list ChunkMessage)
      : option ChunkMessage :=
    List.find (chunk_matches_entry_for_recipient entry me) chunks.

  Fixpoint fallback_commit_assigned_chunks
      (me : Validator) (evidence : list (Validator * Evidence))
      (chunks : list ChunkMessage) : option (list ChunkMessage) :=
    match evidence with
    | [] => Some []
    | (_, EvidenceFallbackQC entry _) :: rest =>
        match entry_root entry with
        | None => fallback_commit_assigned_chunks me rest chunks
        | Some _ =>
            match assigned_chunk_for_entry me entry chunks,
                  fallback_commit_assigned_chunks me rest chunks with
            | Some chunk, Some rest_chunks => Some (chunk :: rest_chunks)
            | _, _ => None
            end
        end
    | _ :: rest => fallback_commit_assigned_chunks me rest chunks
    end.

  Definition chunk_broadcasts
      (chunks : list ChunkMessage) : list (Validator * McpMessage) :=
    List.flat_map (fun chunk => broadcast (MMsgChunk chunk)) chunks.

  (** Restrict a deferred retransmission to the slot being committed. *)
  Definition chunks_for_slot
      (s : SlotT) (chunks : list ChunkMessage) : list ChunkMessage :=
    List.filter
      (fun chunk =>
         bool_decide
           (chunk_header_slot (chunk_message_header chunk) = s))
      chunks.

  (**
    Complete a pending fallback decision only after the paper's assigned-chunk
    wait has cleared.  The assigned chunks are broadcast before the commit
    vote in the returned send list, and the pending decision is cleared so a
    later chunk delivery cannot emit a duplicate vote.
  *)
  Definition try_emit_pending_fallback_commit
      (me : Validator) (s : SlotT) (slot_state : McpSlotState)
      : McpSlotState * list (Validator * McpMessage) :=
    match mss_pending_mvba_decision slot_state with
    | None => (slot_state, [])
    | Some mb =>
        (* A paper meta-block has at most one item per registered proposer.
           Enforcing that bound here also prevents a malformed MVBA callback
           from amplifying one input into an unbounded chunk broadcast. *)
        if bool_decide
             (metablock_slot mb = s /\
              mss_finalized slot_state = false /\
              length (metablock_evidence mb) <= length validators)
        then
          match
            fallback_commit_assigned_chunks
              me (metablock_evidence mb) (mss_chunks slot_state)
          with
          | None => (slot_state, [])
          | Some chunks =>
              let entries := metablock_entries mb in
              let vote :=
                mkFallbackCommitVoteRecord
                  s me entries
                  (sign_fallback_entry me (fallback_commit_marker me s))
                  (sign_commit_entries me s entries)
                  (decrypt_share me s) in
              (clear_pending_mvba_decision slot_state,
               chunk_broadcasts (chunks_for_slot s chunks) ++
               broadcast (MMsgFallbackCommitVote vote))
          end
        else (slot_state, [])
    end.

  Definition mark_slot_finalized
      (slot_state : McpSlotState) : McpSlotState :=
    {|
      mss_slot := mss_slot slot_state;
      mss_chunks := mss_chunks slot_state;
      mss_vote_chunks := mss_vote_chunks slot_state;
      mss_votes := mss_votes slot_state;
      mss_own_vote_sent := mss_own_vote_sent slot_state;
      mss_fast_block_sent := mss_fast_block_sent slot_state;
      mss_evidence := mss_evidence slot_state;
      mss_fallback_votes := mss_fallback_votes slot_state;
      mss_commit_votes := mss_commit_votes slot_state;
      mss_fallback_commit_votes := mss_fallback_commit_votes slot_state;
      mss_path_vote := mss_path_vote slot_state;
      mss_mvba_invoked := mss_mvba_invoked slot_state;
      mss_pending_mvba_decision := mss_pending_mvba_decision slot_state;
      mss_buffered_messages := mss_buffered_messages slot_state;
      mss_finalized := true;
    |}.

  Definition emit_finalization_outputs
      (s : SlotT) (pv : ProposalVectorT) (st : McpLocalState)
      : list McpOutput * McpLocalState :=
    let completed := slot_number s :: mls_completed_slots st in
    let finalized := pv :: mls_finalized_vectors st in
    let new_log :=
      flush_completed_log
        completed (mls_skipped_slots st) finalized (mls_log st) in
    let st' :=
      {|
        mls_slots := mls_slots st;
        mls_pending_proposals := mls_pending_proposals st;
        mls_log := new_log;
        mls_finalized_vectors := finalized;
        mls_finalization_certificates := mls_finalization_certificates st;
        mls_open_slots := mls_open_slots st;
        mls_completed_slots := completed;
        mls_skipped_slots := mls_skipped_slots st;
      |} in
    ([MOutputFinalized pv; MOutputLog new_log; MOutputCompleted (slot_number s)],
     st').

  Definition emit_commit_outputs
      (reference_recovery : SlotT -> list Entry -> ProposalVectorT)
      (s : SlotT) (mb : MetaBlock) (st : McpLocalState)
      : list McpOutput * McpLocalState :=
    emit_finalization_outputs
      s (reference_recovery s (metablock_entries mb)) st.

  Definition retained_finalization_recovery_message
      (cert : RetainedFinalizationCertificate)
      (st : McpLocalState) : McpMessage :=
    let s := retained_finalization_slot cert in
    MMsgRecoveryBundle cert (mss_chunks (get_slot_state s st)).

  Definition finalize_retained_certificate
      (cert : RetainedFinalizationCertificate)
      (st : McpLocalState)
      : list McpOutput * McpLocalState *
        list (Validator * McpMessage) :=
    let s := retained_finalization_slot cert in
    match recover_proposals s (retained_finalization_entries cert)
      (mss_chunks (get_slot_state s st)) (retained_finalization_shares cert) with
    | Some vector =>
        let '(outputs, st') := emit_finalization_outputs s vector st in
        (outputs,
         update_slot_state s mark_slot_finalized st',
         broadcast (retained_finalization_recovery_message cert st))
    | None =>
        (* Opening this slot may have flushed older finalized slots into the
           log before attempting recovery. Publish that snapshot, not a new
           finalization, even when this certificate must remain pending. *)
        ([MOutputLog (mls_log st)], st,
         broadcast (retained_finalization_message cert))
    end.

  (**
    Process a valid commitment proof without pretending that DA recovery is
    instantaneous.  The proof is re-broadcast immediately.  Finalization is
    emitted only when the receiver locally has the chunks and share-bearing
    certificate required by [retained_finalization_recovery_ready].
  *)
  Definition process_retained_finalization_certificate
      (cert : RetainedFinalizationCertificate)
      (st : McpLocalState)
      : list McpOutput * McpLocalState *
        list (Validator * McpMessage) :=
    if retained_finalization_recovery_ready cert st
    then finalize_retained_certificate cert st
    else ([], st, broadcast (retained_finalization_message cert)).

  (** Retry a previously retained proof after local DA state has advanced. *)
  Definition retry_retained_finalization
      (s : SlotT) (st : McpLocalState)
      : list McpOutput * McpLocalState *
        list (Validator * McpMessage) :=
    if slot_finalized s st
    then ([], st, [])
    else if slot_skipped s st
    then ([], st, [])
    else
      match
        ready_finalization_certificate_for
          s st (mls_finalization_certificates st)
      with
      | Some cert =>
          if retained_finalization_recovery_ready cert st
          then finalize_retained_certificate cert st
          else ([], st, [])
      | None => ([], st, [])
      end.

  Definition honest_open_slot_handler
      (me : Validator) (s : SlotT) (st : McpLocalState)
      : list McpOutput * McpLocalState *
        list (Validator * McpMessage) :=
    if slot_opened s st || slot_resolved s st
    then ([], st, [])
    else
      let st_open := open_slot_and_skip_lower s st in
      let slot_state := get_slot_state s st_open in
      let replay_sent := buffered_messages_for_replay me s slot_state in
      match
        ready_finalization_certificate_for
          s st_open (mls_finalization_certificates st_open)
      with
      | Some cert =>
          if retained_finalization_certificate_valid cert
          then
            if retained_finalization_recovery_ready cert st_open
            then
              let '(outputs, st', sent) :=
                finalize_retained_certificate cert st_open in
              (MOutputOpened s :: outputs, st', sent)
            else
              ([MOutputOpened s; MOutputLog (mls_log st_open)],
               st_open,
               broadcast (retained_finalization_message cert) ++ replay_sent)
          else
            ([MOutputOpened s; MOutputLog (mls_log st_open)],
             st_open,
             replay_sent)
      | None =>
          ([MOutputOpened s; MOutputLog (mls_log st_open)],
           st_open,
           replay_sent)
      end.

  Definition honest_input_handler
      (me : Validator) (inp : McpInput) (st : McpLocalState)
      : list McpOutput * McpLocalState *
        list (Validator * McpMessage) :=
    match inp with
    | MInputProposal proposal =>
        if own_slot_proposal me proposal &&
           negb (slot_resolved (proposal_slot proposal) st)
        then ([], add_pending_proposal proposal st, [])
        else ([], st, [])
    | MInputOpenSlot s =>
        honest_open_slot_handler me s st
    | MInputMvbaDecision s mb cert =>
        let slot_state := get_slot_state s st in
        if bool_decide
             (valid_mvba_input mb = true /\
              valid_mvba_certificate mb cert = true /\
              metablock_slot mb = s /\
              active_participating s st = true /\
              mss_mvba_invoked slot_state = true /\
              slot_finalized s st = false)
        then
          let slot_state_pending :=
            set_pending_mvba_decision mb slot_state in
          let pending_result :=
            try_emit_pending_fallback_commit me s slot_state_pending in
          (*
            The decision remains pending when an assigned fallback chunk is
            missing.  A later chunk receive retries this transition.  When it
            fires, the vote is deliberately not inserted locally: its normal
            self-delivery records and aggregates it, exactly like every other
            broadcast commit vote.
          *)
          ([],
           put_slot_state s (fst pending_result) st,
           snd pending_result)
        else ([], st, [])
    end.

  Definition slot_phase_timer_commands
      (s : SlotT) : list (timer_command McpTimer) :=
    [ ScheduleTimerAt
        (slot_start network_delta s + clock_epsilon)
        (MTimerSlotStart s);
      ScheduleTimerAt
        (slot_deadline s + clock_epsilon)
        (MTimerVote s);
      ScheduleTimerAt
        (slot_deadline s + phase_gap + clock_epsilon)
        (MTimerFallback s);
      ScheduleTimerAt
        (slot_deadline s + 2 * phase_gap + clock_epsilon)
        (MTimerMvba s) ].

  Definition honest_input_timer_commands
      (me : Validator) (inp : McpInput) (st : McpLocalState)
      : list (timer_command McpTimer) :=
    match inp with
    | MInputProposal _ =>
        (* Proposal inputs only queue application data.  Slot-start
           dissemination is driven by the timer scheduled when the Conductor
           opens the slot; otherwise a late proposal input could create a fresh
           overdue start timer and be disseminated as if it had been available
           at the paper's slot-start action. *)
        []
    | MInputOpenSlot s =>
        if slot_opened s st || slot_resolved s st
        then []
        else slot_phase_timer_commands s
    | MInputMvbaDecision _ _ _ => []
    end.

  Definition dissemination_messages
      (proposal : ProposalT) : list (Validator * McpMessage) :=
    let s := proposal_slot proposal in
    let proposer := proposal_proposer proposal in
    let root := proposal_root proposal in
    let header :=
      mkChunkHeader s proposer root
        (sign_proposal_root proposer s root) in
    List.map
      (fun dst =>
         (dst,
          MMsgChunk
            (mkChunkMessage
               header dst (proposal_chunk proposal dst)
               (proposal_merkle_proof proposal dst))))
      validators.

  Definition vote_message_for
      (me : Validator) (s : SlotT) (slot_state : McpSlotState)
      : VoteMessage :=
    let _share_is_withheld := decrypt_share me s in
    mkVoteMessage
      s me
      (signed_entries_for_vote me s (mss_vote_chunks slot_state))
      (chunks_for_vote me s (mss_vote_chunks slot_state)).

  Fixpoint lookup_evidence
      (proposer : Validator) (evidence : list (Validator * Evidence))
      : option Evidence :=
    match evidence with
    | [] => None
    | (p, ev) :: rest =>
        if bool_decide (p = proposer)
        then Some ev
        else lookup_evidence proposer rest
    end.

  Definition evidence_for_slot_proposer
      (s : SlotT) (proposer : Validator) (ev : Evidence) : bool :=
    let entry := evidence_entry ev in
    bool_decide
      (entry_slot entry = s /\ entry_proposer entry = proposer).

  Definition evidence_rank (ev : Evidence) : nat :=
    match ev with
    | EvidenceFallbackSigned _ _ _ _ => 1
    | EvidenceFallbackQC _ _ => 2
    | EvidenceEquivCert _ _ _ _ _ _ => 3
    | EvidenceFastQC _ _ => 4
    end.

  Definition insert_evidence
      (s : SlotT) (item : Validator * Evidence)
      (evidence : list (Validator * Evidence))
      : list (Validator * Evidence) :=
    let '(proposer, ev) := item in
    if evidence_for_slot_proposer s proposer ev
    then
      match lookup_evidence proposer evidence with
      | Some old =>
          if bool_decide (evidence_rank old < evidence_rank ev)
          then item :: evidence
          else evidence
      | None => item :: evidence
      end
    else evidence.

  Fixpoint merge_evidence
      (s : SlotT) (items : list (Validator * Evidence))
      (evidence : list (Validator * Evidence))
      : list (Validator * Evidence) :=
    match items with
    | [] => evidence
    | item :: rest => merge_evidence s rest (insert_evidence s item evidence)
    end.

  Definition insert_fallback_harvested_evidence
      (s : SlotT) (item : Validator * Evidence)
      (evidence : list (Validator * Evidence))
      : list (Validator * Evidence) :=
    match snd item with
    | EvidenceFastQC _ _ => insert_evidence s item evidence
    | _ => evidence
    end.

  Fixpoint merge_fallback_harvested_evidence
      (s : SlotT) (items : list (Validator * Evidence))
      (evidence : list (Validator * Evidence))
      : list (Validator * Evidence) :=
    match items with
    | [] => evidence
    | item :: rest =>
        merge_fallback_harvested_evidence
          s rest (insert_fallback_harvested_evidence s item evidence)
    end.

  Fixpoint fallback_harvested_evidence_from_votes
      (s : SlotT) (votes : list FallbackVoteMessage)
      (evidence : list (Validator * Evidence))
      : list (Validator * Evidence) :=
    match votes with
    | [] => evidence
    | vote :: rest =>
        fallback_harvested_evidence_from_votes
          s rest
          (merge_fallback_harvested_evidence
             s (fallback_vote_evidence vote) evidence)
    end.

  Definition fallback_signed_evidence_from_vote
      (s : SlotT) (proposer : Validator) (vote : FallbackVoteMessage)
      : option Evidence :=
    match lookup_evidence proposer (fallback_vote_evidence vote) with
    | Some (EvidenceFallbackSigned entry voter signature proposer_sig as ev) =>
        if bool_decide
             (voter = fallback_vote_voter vote /\
              evidence_for_slot_proposer s proposer ev = true)
        then Some (EvidenceFallbackSigned entry voter signature proposer_sig)
        else None
    | _ => None
    end.

  Fixpoint fallback_signed_evidence_from_votes_for_proposer
      (s : SlotT) (proposer : Validator) (votes : list FallbackVoteMessage)
      : list Evidence :=
    match votes with
    | [] => []
    | vote :: rest =>
        match fallback_signed_evidence_from_vote s proposer vote with
        | Some ev =>
            ev ::
            fallback_signed_evidence_from_votes_for_proposer
              s proposer rest
        | None =>
            fallback_signed_evidence_from_votes_for_proposer
              s proposer rest
        end
    end.

  Definition fallback_signed_entry_eq
      (entry : Entry) (ev : Evidence) : bool :=
    match ev with
    | EvidenceFallbackSigned signed_entry _ _ _ =>
        bool_decide (signed_entry = entry)
    | _ => false
    end.

  Definition fallback_signed_to_signed_entry
      (ev : Evidence) : option SignedEntry :=
    match ev with
    | EvidenceFallbackSigned entry voter signature _ =>
        Some (mkSignedEntry entry voter signature)
    | _ => None
    end.

  Fixpoint fallback_matching_signed_entries
      (entry : Entry) (evidence : list Evidence) : list SignedEntry :=
    match evidence with
    | [] => []
    | ev :: rest =>
        let rest_entries := fallback_matching_signed_entries entry rest in
        match fallback_signed_to_signed_entry ev with
        | Some signed =>
            if fallback_signed_entry_eq entry ev
            then signed :: rest_entries
            else rest_entries
        | None => rest_entries
        end
    end.

  Fixpoint first_fallback_qc_from_signed_entries
      (evidence : list Evidence) : option Evidence :=
    match evidence with
    | [] => None
    | EvidenceFallbackSigned entry _ _ _ :: rest =>
        let matches := fallback_matching_signed_entries entry evidence in
        if bool_decide (mcp_fallback_qc_size <= length matches)
        then Some (EvidenceFallbackQC entry matches)
        else first_fallback_qc_from_signed_entries rest
    | _ :: rest => first_fallback_qc_from_signed_entries rest
    end.

  Fixpoint conflicting_fallback_positive
      (first : Evidence) (rest : list Evidence) : option Evidence :=
    match first with
    | EvidenceFallbackSigned
        entry1 _ _ (Some proposer_sig1) =>
        match entry_root entry1 with
        | Some root1 =>
            match rest with
            | [] => None
            | EvidenceFallbackSigned
                entry2 _ _ (Some proposer_sig2) :: rest' =>
                match entry_root entry2 with
                | Some root2 =>
                    if bool_decide
                         (entry_slot entry1 = entry_slot entry2 /\
                          entry_proposer entry1 = entry_proposer entry2 /\
                          root1 <> root2)
                    then
                      Some
                        (EvidenceEquivCert
                           (entry_slot entry1) (entry_proposer entry1)
                           root1 proposer_sig1 root2 proposer_sig2)
                    else conflicting_fallback_positive first rest'
                | None => conflicting_fallback_positive first rest'
                end
            | _ :: rest' => conflicting_fallback_positive first rest'
            end
        | None => None
        end
    | _ => None
    end.

  Fixpoint first_equiv_cert_from_signed_entries
      (evidence : list Evidence) : option Evidence :=
    match evidence with
    | [] => None
    | ev :: rest =>
        match conflicting_fallback_positive ev rest with
        | Some equiv => Some equiv
        | None => first_equiv_cert_from_signed_entries rest
        end
    end.

  Definition fallback_certified_evidence_from_signed_entries
      (evidence : list Evidence) : option Evidence :=
    match first_equiv_cert_from_signed_entries evidence with
    | Some equiv => Some equiv
    | None => first_fallback_qc_from_signed_entries evidence
    end.

  Definition fallback_evidence_from_votes_for_proposer
      (s : SlotT) (votes : list FallbackVoteMessage)
      (harvested : list (Validator * Evidence))
      (proposer : Validator) : option (Validator * Evidence) :=
    match lookup_evidence proposer harvested with
    | Some (EvidenceFastQC _ _ as fast_qc) => Some (proposer, fast_qc)
    | _ =>
        match
          fallback_certified_evidence_from_signed_entries
            (fallback_signed_evidence_from_votes_for_proposer s proposer votes)
        with
        | Some ev => Some (proposer, ev)
        | None => None
        end
    end.

  Fixpoint fallback_evidence_from_votes_for_proposers
      (s : SlotT) (votes : list FallbackVoteMessage)
      (harvested : list (Validator * Evidence))
      (proposers : list Validator) : list (Validator * Evidence) :=
    match proposers with
    | [] => []
    | proposer :: rest =>
        match
          fallback_evidence_from_votes_for_proposer
            s votes harvested proposer
        with
        | Some item =>
            item ::
            fallback_evidence_from_votes_for_proposers
              s votes harvested rest
        | None =>
            fallback_evidence_from_votes_for_proposers
              s votes harvested rest
        end
    end.

  Definition fallback_path_vote_record_of_message
      (vote : FallbackVoteMessage) : FallbackPathVoteRecord :=
    mkFallbackPathVoteRecord
      (fallback_vote_slot vote)
      (fallback_vote_voter vote)
      (fallback_vote_signature vote).

  Definition evidence_item_is_fast
      (item : Validator * Evidence) : bool :=
    match snd item with
    | EvidenceFastQC _ _ => true
    | _ => false
    end.

  Definition fallback_vote_selectable
      (s : SlotT) (voter : Validator)
      (vote : FallbackVoteMessage) : bool :=
    bool_decide (fallback_vote_slot vote = s) &&
    concrete_valid_fallback_vote voter vote.

  (**
    Interpret the received fallback-vote list as the paper's validator-indexed
    vote set.  At most one concretely verified same-slot vote is selected for
    each registered validator.  This makes the pure aggregation helper robust
    to duplicate deliveries and unrelated list entries; the receive handler
    independently enforces the same uniqueness on reachable local state.
  *)
  Fixpoint select_fallback_votes
      (registered : list Validator)
      (s : SlotT) (votes : list FallbackVoteMessage)
      : list FallbackVoteMessage :=
    match registered with
    | [] => []
    | voter :: rest =>
        let selected_rest := select_fallback_votes rest s votes in
        match List.find (fallback_vote_selectable s voter) votes with
        | Some vote => vote :: selected_rest
        | None => selected_rest
        end
    end.

  (**
    Concrete fallback meta-block built from collected fallback votes.  The
    current paper's fallback votes carry, per proposer, only a [FastQC] or the
    sender's own fallback signed entry.  Received [FastQC]s are harvested
    directly.  Otherwise the meta-block builder derives an [EvidenceEquivCert]
    from two conflicting positive fallback signed entries, or an
    [EvidenceFallbackQC] from enough matching fallback signed entries.
  *)
  Definition fallback_metablock_from_votes
      (s : SlotT) (votes : list FallbackVoteMessage) : MetaBlock :=
    let selected_votes := select_fallback_votes validators s votes in
    let harvested :=
      fallback_harvested_evidence_from_votes s selected_votes [] in
    let evidence :=
      fallback_evidence_from_votes_for_proposers
        s selected_votes harvested (slot_proposers s) in
    let fallback_certificate :=
      if List.forallb evidence_item_is_fast evidence
      then None
      else
        Some
          (List.map
             fallback_path_vote_record_of_message selected_votes) in
    mkMetaBlock
      s
      evidence
      fallback_certificate.

  Definition evidence_fast_qc_for_slot_proposer
      (s : SlotT) (proposer : Validator) (ev : Evidence) : bool :=
    match ev with
    | EvidenceFastQC _ _ => evidence_for_slot_proposer s proposer ev
    | _ => false
    end.

  Fixpoint fast_evidence_for_proposers
      (s : SlotT) (proposers : list Validator)
      (evidence : list (Validator * Evidence))
      : option (list (Validator * Evidence)) :=
    match proposers with
    | [] => Some []
    | proposer :: rest =>
        match lookup_evidence proposer evidence with
        | Some ev =>
            if evidence_fast_qc_for_slot_proposer s proposer ev
            then
              match fast_evidence_for_proposers s rest evidence with
              | Some rest_evidence => Some ((proposer, ev) :: rest_evidence)
              | None => None
              end
            else None
        | None => None
        end
    end.

  Definition fast_metablock_from_evidence
      (s : SlotT) (evidence : list (Validator * Evidence))
      : option MetaBlock :=
    match fast_evidence_for_proposers s (slot_proposers s) evidence with
    | Some fast_evidence => Some (mkMetaBlock s fast_evidence None)
    | None => None
    end.

  Definition fallback_entry_and_proposer_signature
      (me : Validator) (s : SlotT) (slot_state : McpSlotState)
      (proposer : Validator) : Entry * option Sig :=
    match fallback_decoded_root
            me s proposer (mss_votes slot_state) (mss_chunks slot_state) with
    | Some (root, proposer_sig) =>
        (mkEntry s proposer (Some root), Some proposer_sig)
    | None =>
        (mkEntry s proposer None, None)
    end.

  Definition fallback_signed_evidence_for_proposer
      (me : Validator) (s : SlotT) (slot_state : McpSlotState)
      (proposer : Validator) : Validator * Evidence :=
    let '(entry, proposer_sig) :=
      fallback_entry_and_proposer_signature me s slot_state proposer in
    (proposer,
     EvidenceFallbackSigned
       entry me (sign_fallback_entry me entry)
       proposer_sig).

  Definition fallback_redissemination_messages
      (s : SlotT) (proposer : Validator) (root : Root)
      (proposer_sig : Sig) (input_chunks : list ChunkMessage)
      : list (Validator * McpMessage) :=
    let header := mkChunkHeader s proposer root proposer_sig in
    List.map
      (fun dst =>
         (dst,
          MMsgChunk
            (mkChunkMessage
               header dst
               (fallback_reencoded_chunk s proposer root dst input_chunks)
               (fallback_reencoded_merkle_proof s proposer root dst input_chunks))))
      validators.

  Definition fallback_signed_evidence_and_messages_for_proposer
      (me : Validator) (s : SlotT) (slot_state : McpSlotState)
      (proposer : Validator)
      : (Validator * Evidence) * list (Validator * McpMessage) :=
    match fallback_decoded_root
            me s proposer (mss_votes slot_state) (mss_chunks slot_state) with
    | Some (root, proposer_sig) =>
        let entry := mkEntry s proposer (Some root) in
        ((proposer,
          EvidenceFallbackSigned
            entry me (sign_fallback_entry me entry)
            (Some proposer_sig)),
         fallback_redissemination_messages s proposer root proposer_sig
           (mss_chunks slot_state))
    | None =>
        (fallback_signed_evidence_for_proposer me s slot_state proposer, [])
    end.

  Fixpoint fallback_evidence_and_messages_for_proposers
      (me : Validator) (s : SlotT) (slot_state : McpSlotState)
      (proposers : list Validator)
      : list (Validator * Evidence) * list (Validator * McpMessage) :=
    match proposers with
    | [] => ([], [])
    | proposer :: rest =>
        let '(rest_evidence, rest_messages) :=
          fallback_evidence_and_messages_for_proposers
            me s slot_state rest in
        match lookup_evidence proposer (mss_evidence slot_state) with
        | Some (EvidenceFastQC _ _ as ev) =>
            ((proposer, ev) :: rest_evidence, rest_messages)
        | None =>
            let '(ev, messages) :=
              fallback_signed_evidence_and_messages_for_proposer
                me s slot_state proposer in
            (ev :: rest_evidence, messages ++ rest_messages)
        | Some _ =>
            let '(ev, messages) :=
              fallback_signed_evidence_and_messages_for_proposer
                me s slot_state proposer in
            (ev :: rest_evidence, messages ++ rest_messages)
        end
    end.

  Definition fallback_vote_and_messages_for
      (me : Validator) (s : SlotT) (slot_state : McpSlotState)
      : FallbackVoteMessage * list (Validator * McpMessage) :=
    let '(evidence, messages) :=
      fallback_evidence_and_messages_for_proposers
        me s slot_state (slot_proposers s) in
    (mkFallbackVoteMessage
       s me (sign_fallback_slot me s) evidence,
     messages).

  Definition fallback_vote_for
      (me : Validator) (s : SlotT) (slot_state : McpSlotState)
      : FallbackVoteMessage :=
    fst (fallback_vote_and_messages_for me s slot_state).

  Fixpoint partition_due_proposals
      (me : Validator) (now : nat) (st : McpLocalState)
      (pending : list ProposalT)
      : list ProposalT * list (Validator * McpMessage) :=
    match pending with
    | [] => ([], [])
    | proposal :: rest =>
        let '(remaining, sent) :=
          partition_due_proposals me now st rest in
        if bool_decide
             (slot_resolved (proposal_slot proposal) st = true)
        then (remaining, sent)
        else if bool_decide
             (own_slot_proposal me proposal = true /\
              active_participating (proposal_slot proposal) st = true /\
              slot_start network_delta (proposal_slot proposal) <= now)
        then (remaining, dissemination_messages proposal ++ sent)
        else (proposal :: remaining, sent)
    end.

  (**
    Process the pending proposals whose slot-start timer just fired.

    A timer for [timer_slot] must not act as a heartbeat for proposals in
    other slots.  This mirrors the paper's per-slot
    [propose(proposal)] action: a proposal is disseminated at its own slot's
    start, while proposals for other slots remain pending for their respective
    timers.
  *)
  Fixpoint partition_slot_start_proposals
      (me : Validator) (now : nat) (timer_slot : SlotT)
      (st : McpLocalState) (pending : list ProposalT)
      : list ProposalT * list (Validator * McpMessage) :=
    match pending with
    | [] => ([], [])
    | proposal :: rest =>
        let '(remaining, sent) :=
          partition_slot_start_proposals me now timer_slot st rest in
        if bool_decide (proposal_slot proposal = timer_slot)
        then
          if bool_decide
               (slot_resolved (proposal_slot proposal) st = true)
          then (remaining, sent)
          else if bool_decide
               (own_slot_proposal me proposal = true /\
                active_participating (proposal_slot proposal) st = true /\
                slot_start network_delta (proposal_slot proposal) <= now)
          then (remaining, dissemination_messages proposal ++ sent)
          else (proposal :: remaining, sent)
        else (proposal :: remaining, sent)
    end.

  Definition chunk_seen
      (chunk : ChunkMessage) (chunks : list ChunkMessage) : bool :=
    existsb (fun old => bool_decide (old = chunk)) chunks.

  Definition vote_seen
      (vote : VoteMessage) (votes : list VoteMessage) : bool :=
    existsb
      (fun old =>
         bool_decide
           (vote_message_slot old = vote_message_slot vote /\
            vote_message_voter old = vote_message_voter vote))
      votes.

  Definition vote_from_voter_seen
      (v : Validator) (votes : list VoteMessage) : bool :=
    existsb
      (fun vote =>
         bool_decide (vote_message_voter vote = v))
      votes.

  (**
    The paper's fallback guard is a quorum of valid [Vote] messages, where the
    quorum is over validator identities, not over list cells.  The handler only
    records validated votes, and this predicate additionally counts each
    registered validator at most once.
  *)
  Definition vote_quorum_reached (votes : list VoteMessage) : bool :=
    bool_decide
      (mcp_quorum_size <=
       length
         (List.filter
            (fun v => vote_from_voter_seen v votes)
            validators)).

  Definition commit_vote_seen
      (vote : CommitVoteRecord) (votes : list CommitVoteRecord) : bool :=
    existsb
      (fun old =>
         bool_decide
           (commit_vote_slot old = commit_vote_slot vote /\
            commit_vote_voter old = commit_vote_voter vote))
      votes.

  (**
    Whether the locally accepted fast commit votes contain [2f+1] distinct
    registered signers for one fixed entry vector.  Each matching valid vote
    represents one usable slot-key share through
    [usable_fast_commit_vote_share].  The threshold is the same as the fast
    commit-certificate threshold, so plaintext is not exposed on a weaker
    quorum.
  *)
  Definition fast_commit_share_quorum_reached
      (s : SlotT) (entries : list Entry)
      (votes : list CommitVoteRecord) : bool :=
    bool_decide
      (mcp_quorum_size <=
       length
         (List.filter
            (fun voter =>
               existsb
                 (fun vote =>
                    bool_decide (commit_vote_voter vote = voter) &&
                    bool_decide (commit_vote_slot vote = s) &&
                    bool_decide (commit_vote_entries vote = entries) &&
                    valid_commit_vote voter vote &&
                    bool_decide
                      (commit_vote_share vote = decrypt_share voter s))
                 votes)
            validators)).

  (**
    Recover the fast-path plaintext only once the same [2f+1] matching commit
    votes already suffice to construct a full fast commit certificate.  The
    output may precede local certificate aggregation, but not the supporting
    quorum and therefore not by a guaranteed communication round.
  *)
  Definition speculative_fast_output_if_ready
      (s : SlotT) (mb : MetaBlock) (slot_state : McpSlotState)
      : list McpOutput :=
    let entries := metablock_entries mb in
    if bool_decide
         (metablock_slot mb = s /\ valid_fast_metablock mb = true) &&
       fast_commit_share_quorum_reached
         s entries (mss_commit_votes slot_state) &&
       entries_chunk_quorums_reached entries (mss_chunks slot_state)
    then
      match recover_proposals s entries (mss_chunks slot_state)
        (map (fun vote => (commit_vote_voter vote, commit_vote_share vote))
          (mss_commit_votes slot_state)) with
      | Some vector => [MOutputSpeculative vector]
      | None => []
      end
    else [].

  (**
    A commit-vote delivery triggers fast-path recovery exactly when it first
    raises the matching share count to [2f+1].  If the votes arrived before the
    fast meta-block, [process_fast_metablock] performs the symmetric check.
  *)
  Definition speculative_fast_output_on_new_share_quorum
      (s : SlotT) (entries : list Entry)
      (before after : McpSlotState) : list McpOutput :=
    if fast_commit_share_quorum_reached
         s entries (mss_commit_votes before)
    then []
    else
      match fast_metablock_from_evidence s (mss_evidence after) with
      | Some mb =>
          if bool_decide (metablock_entries mb = entries)
          then speculative_fast_output_if_ready s mb after
          else []
      | None => []
      end.

  Definition fallback_commit_vote_seen
      (vote : FallbackCommitVoteRecord)
      (votes : list FallbackCommitVoteRecord) : bool :=
    existsb
      (fun old =>
         bool_decide (old = vote))
      votes.

  Definition fallback_vote_seen
      (vote : FallbackVoteMessage) (votes : list FallbackVoteMessage) : bool :=
    existsb
      (fun old =>
         bool_decide
           (fallback_vote_slot old = fallback_vote_slot vote /\
            fallback_vote_voter old = fallback_vote_voter vote))
      votes.

  Definition record_fallback_vote
      (vote : FallbackVoteMessage) (slot_state : McpSlotState)
      : McpSlotState :=
    if fallback_vote_seen vote (mss_fallback_votes slot_state)
    then slot_state
    else
      {|
        mss_slot := mss_slot slot_state;
        mss_chunks := mss_chunks slot_state;
        mss_vote_chunks := mss_vote_chunks slot_state;
        mss_votes := mss_votes slot_state;
        mss_own_vote_sent := mss_own_vote_sent slot_state;
        mss_fast_block_sent := mss_fast_block_sent slot_state;
        mss_evidence :=
          merge_fallback_harvested_evidence
            (fallback_vote_slot vote)
            (fallback_vote_evidence vote)
            (mss_evidence slot_state);
        mss_fallback_votes := vote :: mss_fallback_votes slot_state;
        mss_commit_votes := mss_commit_votes slot_state;
        mss_fallback_commit_votes := mss_fallback_commit_votes slot_state;
      mss_path_vote := mss_path_vote slot_state;
      mss_mvba_invoked := mss_mvba_invoked slot_state;
      mss_pending_mvba_decision := mss_pending_mvba_decision slot_state;
      mss_buffered_messages := mss_buffered_messages slot_state;
        mss_finalized := mss_finalized slot_state;
      |}.

  Definition slot_vote_phase_step
      (me : Validator) (now : nat) (s : SlotT)
      (slot_state : McpSlotState)
      : McpSlotState * list (Validator * McpMessage) :=
    if bool_decide
         (slot_deadline s <= now /\
          mss_own_vote_sent slot_state = false)
    then
      let vote := vote_message_for me s slot_state in
      let slot_state' :=
        {|
          mss_slot := mss_slot slot_state;
          mss_chunks := mss_chunks slot_state;
          mss_vote_chunks := mss_vote_chunks slot_state;
          mss_votes := vote :: mss_votes slot_state;
          mss_own_vote_sent := true;
          mss_fast_block_sent := mss_fast_block_sent slot_state;
          mss_evidence := mss_evidence slot_state;
          mss_fallback_votes := mss_fallback_votes slot_state;
          mss_commit_votes := mss_commit_votes slot_state;
          mss_fallback_commit_votes := mss_fallback_commit_votes slot_state;
          mss_path_vote := mss_path_vote slot_state;
          mss_mvba_invoked := mss_mvba_invoked slot_state;
          mss_pending_mvba_decision := mss_pending_mvba_decision slot_state;
          mss_buffered_messages := mss_buffered_messages slot_state;
          mss_finalized := mss_finalized slot_state;
        |} in
      (slot_state', broadcast (MMsgVote vote))
    else (slot_state, []).

  Definition slot_fallback_phase_step
      (me : Validator) (now : nat) (s : SlotT)
      (slot_state : McpSlotState)
      : McpSlotState * list (Validator * McpMessage) :=
    if bool_decide
         (slot_deadline s + phase_gap <= now /\
          mss_path_vote slot_state = PathVoteNone /\
          vote_quorum_reached (mss_votes slot_state) = true)
    then
      let '(fallback_vote, sent_chunks) :=
        fallback_vote_and_messages_for me s slot_state in
      let slot_state_recorded :=
        record_fallback_vote fallback_vote slot_state in
      let slot_state' :=
        {|
          mss_slot := mss_slot slot_state_recorded;
          mss_chunks := mss_chunks slot_state_recorded;
          mss_vote_chunks := mss_vote_chunks slot_state_recorded;
          mss_votes := mss_votes slot_state_recorded;
          mss_own_vote_sent := mss_own_vote_sent slot_state_recorded;
          mss_fast_block_sent := mss_fast_block_sent slot_state_recorded;
          mss_evidence := mss_evidence slot_state_recorded;
          mss_fallback_votes := mss_fallback_votes slot_state_recorded;
          mss_commit_votes := mss_commit_votes slot_state_recorded;
          mss_fallback_commit_votes :=
            mss_fallback_commit_votes slot_state_recorded;
          mss_path_vote := PathVoteFallback;
          mss_mvba_invoked := mss_mvba_invoked slot_state_recorded;
          mss_pending_mvba_decision :=
            mss_pending_mvba_decision slot_state_recorded;
          mss_buffered_messages := mss_buffered_messages slot_state_recorded;
          mss_finalized := mss_finalized slot_state_recorded;
        |} in
      (slot_state',
       sent_chunks ++ broadcast (MMsgFallbackVote fallback_vote))
    else (slot_state, []).

  Definition slot_mvba_phase_step
      (now : nat) (s : SlotT)
      (slot_state : McpSlotState)
      : McpSlotState * list McpOutput :=
    if bool_decide
         (slot_deadline s + 2 * phase_gap <= now /\
          mss_mvba_invoked slot_state = false)
    then
      let invoke_mvba mb :=
        ({|
           mss_slot := mss_slot slot_state;
           mss_chunks := mss_chunks slot_state;
           mss_vote_chunks := mss_vote_chunks slot_state;
           mss_votes := mss_votes slot_state;
           mss_own_vote_sent := mss_own_vote_sent slot_state;
           mss_fast_block_sent := mss_fast_block_sent slot_state;
           mss_evidence := mss_evidence slot_state;
           mss_fallback_votes := mss_fallback_votes slot_state;
           mss_commit_votes := mss_commit_votes slot_state;
           mss_fallback_commit_votes := mss_fallback_commit_votes slot_state;
           mss_path_vote := mss_path_vote slot_state;
           mss_mvba_invoked := true;
           mss_pending_mvba_decision := mss_pending_mvba_decision slot_state;
           mss_buffered_messages := mss_buffered_messages slot_state;
           mss_finalized := mss_finalized slot_state;
         |},
         [MOutputMvbaPropose s mb]) in
      let fallback_path :=
        match try_fallback_metablock s (mss_fallback_votes slot_state) with
        | Some mb =>
            if bool_decide
                 (metablock_for_slot s mb = true /\
                  valid_mvba_input mb = true)
            then invoke_mvba mb
            else (slot_state, [])
        | None => (slot_state, [])
        end in
      match fast_metablock_from_evidence s (mss_evidence slot_state) with
      | Some mb =>
          if bool_decide
               (valid_fast_metablock mb = true /\
                valid_mvba_input mb = true)
          then invoke_mvba mb
          else fallback_path
      | None => fallback_path
      end
    else (slot_state, []).

  Definition slot_phase_step
      (me : Validator) (now : nat) (s : SlotT)
      (st : McpLocalState)
      : list McpOutput * McpLocalState * list (Validator * McpMessage) :=
    if active_participating s st
    then
      let slot_state := get_slot_state s st in
      let '(slot_state1, sent_vote) :=
        slot_vote_phase_step me now s slot_state in
      let '(slot_state2, sent_fallback) :=
        slot_fallback_phase_step me now s slot_state1 in
      let '(slot_state3, outs_mvba) :=
        slot_mvba_phase_step now s slot_state2 in
      (outs_mvba, put_slot_state s slot_state3 st,
       sent_vote ++ sent_fallback)
    else ([], st, []).

  Definition slot_start_timer_step
      (me : Validator) (now : LocalTime) (s : SlotT) (st : McpLocalState)
      : list McpOutput * McpLocalState *
        list (Validator * McpMessage) * list (timer_command McpTimer) :=
    let '(remaining, sent_proposals) :=
      partition_slot_start_proposals
        me now s st (mls_pending_proposals st) in
    let st1 := set_pending_proposals remaining st in
    ([], st1, sent_proposals, []).

  Definition slot_phase_timer_step
      (me : Validator) (now : LocalTime) (tm : McpTimer) (st : McpLocalState)
      : list McpOutput * McpLocalState *
        list (Validator * McpMessage) * list (timer_command McpTimer) :=
    match tm with
    | MTimerSlotStart s =>
        slot_start_timer_step me now s st
    | MTimerVote s =>
        let '(outs, st', sent) :=
          slot_phase_step me now s st in
        (outs, st', sent, [])
    | MTimerFallback s =>
        let '(outs, st', sent) :=
          slot_phase_step me now s st in
        (outs, st', sent, [])
    | MTimerMvba s =>
        let '(outs, st', sent) :=
          slot_phase_step me now s st in
        (outs, st', sent, [])
    end.

  Definition honest_timer_handler
      (now : LocalTime) (me : Validator) (tm : McpTimer) (st : McpLocalState)
      : list McpOutput * McpLocalState *
        list (Validator * McpMessage) * list (timer_command McpTimer) :=
    slot_phase_timer_step me now tm st.

  Definition record_chunk
      (eligible_for_vote : bool)
      (chunk : ChunkMessage) (slot_state : McpSlotState)
      : McpSlotState :=
    if chunk_seen chunk (mss_chunks slot_state)
    then slot_state
    else
      let vote_chunks :=
        if eligible_for_vote && negb (mss_own_vote_sent slot_state)
        then
          if chunk_seen chunk (mss_vote_chunks slot_state)
          then mss_vote_chunks slot_state
          else chunk :: mss_vote_chunks slot_state
        else mss_vote_chunks slot_state in
      {|
        mss_slot := mss_slot slot_state;
        mss_chunks := chunk :: mss_chunks slot_state;
        mss_vote_chunks := vote_chunks;
        mss_votes := mss_votes slot_state;
        mss_own_vote_sent := mss_own_vote_sent slot_state;
        mss_fast_block_sent := mss_fast_block_sent slot_state;
        mss_evidence := mss_evidence slot_state;
        mss_fallback_votes := mss_fallback_votes slot_state;
        mss_commit_votes := mss_commit_votes slot_state;
        mss_fallback_commit_votes := mss_fallback_commit_votes slot_state;
        mss_path_vote := mss_path_vote slot_state;
        mss_mvba_invoked := mss_mvba_invoked slot_state;
        mss_pending_mvba_decision := mss_pending_mvba_decision slot_state;
        mss_buffered_messages := mss_buffered_messages slot_state;
        mss_finalized := mss_finalized slot_state;
      |}.

  (**
    Ingest the chunks transported by an accepted proposal-vote message through
    the same validation and deduplication path as standalone chunk messages.
    Only chunks arriving before the local deadline may affect this validator's
    own first-round vote; all valid chunks remain available to later recovery.
  *)
  Fixpoint record_valid_vote_chunks
      (eligible_for_vote : bool) (chunks : list ChunkMessage)
      (slot_state : McpSlotState) : McpSlotState :=
    match chunks with
    | [] => slot_state
    | chunk :: rest =>
        let slot_state' :=
          if valid_chunk_message chunk
          then record_chunk eligible_for_vote chunk slot_state
          else slot_state in
        record_valid_vote_chunks eligible_for_vote rest slot_state'
    end.

  Definition record_vote
      (vote : VoteMessage) (slot_state : McpSlotState)
      : McpSlotState :=
    if vote_seen vote (mss_votes slot_state)
    then slot_state
    else
      {|
        mss_slot := mss_slot slot_state;
        mss_chunks := mss_chunks slot_state;
        mss_vote_chunks := mss_vote_chunks slot_state;
        mss_votes := vote :: mss_votes slot_state;
        mss_own_vote_sent := mss_own_vote_sent slot_state;
        mss_fast_block_sent := mss_fast_block_sent slot_state;
        mss_evidence := mss_evidence slot_state;
        mss_fallback_votes := mss_fallback_votes slot_state;
        mss_commit_votes := mss_commit_votes slot_state;
        mss_fallback_commit_votes := mss_fallback_commit_votes slot_state;
        mss_path_vote := mss_path_vote slot_state;
        mss_mvba_invoked := mss_mvba_invoked slot_state;
        mss_pending_mvba_decision := mss_pending_mvba_decision slot_state;
        mss_buffered_messages := mss_buffered_messages slot_state;
        mss_finalized := mss_finalized slot_state;
      |}.

  Definition record_commit_vote
      (vote : CommitVoteRecord) (slot_state : McpSlotState)
      : McpSlotState :=
    if commit_vote_seen vote (mss_commit_votes slot_state)
    then slot_state
    else
      {|
        mss_slot := mss_slot slot_state;
        mss_chunks := mss_chunks slot_state;
        mss_vote_chunks := mss_vote_chunks slot_state;
        mss_votes := mss_votes slot_state;
        mss_own_vote_sent := mss_own_vote_sent slot_state;
        mss_fast_block_sent := mss_fast_block_sent slot_state;
        mss_evidence := mss_evidence slot_state;
        mss_fallback_votes := mss_fallback_votes slot_state;
        mss_commit_votes := vote :: mss_commit_votes slot_state;
        mss_fallback_commit_votes := mss_fallback_commit_votes slot_state;
        mss_path_vote := mss_path_vote slot_state;
        mss_mvba_invoked := mss_mvba_invoked slot_state;
        mss_pending_mvba_decision := mss_pending_mvba_decision slot_state;
        mss_buffered_messages := mss_buffered_messages slot_state;
        mss_finalized := mss_finalized slot_state;
      |}.

  Definition record_fallback_commit_vote
      (vote : FallbackCommitVoteRecord)
      (slot_state : McpSlotState) : McpSlotState :=
    if fallback_commit_vote_seen vote (mss_fallback_commit_votes slot_state)
    then slot_state
    else
      {|
        mss_slot := mss_slot slot_state;
        mss_chunks := mss_chunks slot_state;
        mss_vote_chunks := mss_vote_chunks slot_state;
        mss_votes := mss_votes slot_state;
        mss_own_vote_sent := mss_own_vote_sent slot_state;
        mss_fast_block_sent := mss_fast_block_sent slot_state;
        mss_evidence := mss_evidence slot_state;
        mss_fallback_votes := mss_fallback_votes slot_state;
        mss_commit_votes := mss_commit_votes slot_state;
        mss_fallback_commit_votes :=
          vote :: mss_fallback_commit_votes slot_state;
        mss_path_vote := mss_path_vote slot_state;
        mss_mvba_invoked := mss_mvba_invoked slot_state;
        mss_pending_mvba_decision := mss_pending_mvba_decision slot_state;
        mss_buffered_messages := mss_buffered_messages slot_state;
        mss_finalized := mss_finalized slot_state;
      |}.

  Definition set_path_vote_fast
      (slot_state : McpSlotState) : McpSlotState :=
    {|
      mss_slot := mss_slot slot_state;
      mss_chunks := mss_chunks slot_state;
      mss_vote_chunks := mss_vote_chunks slot_state;
      mss_votes := mss_votes slot_state;
      mss_own_vote_sent := mss_own_vote_sent slot_state;
      mss_fast_block_sent := mss_fast_block_sent slot_state;
      mss_evidence := mss_evidence slot_state;
      mss_fallback_votes := mss_fallback_votes slot_state;
      mss_commit_votes := mss_commit_votes slot_state;
      mss_fallback_commit_votes := mss_fallback_commit_votes slot_state;
      mss_path_vote := PathVoteFast;
      mss_mvba_invoked := mss_mvba_invoked slot_state;
      mss_pending_mvba_decision := mss_pending_mvba_decision slot_state;
      mss_buffered_messages := mss_buffered_messages slot_state;
      mss_finalized := mss_finalized slot_state;
    |}.

  Definition process_fast_metablock
      (me : Validator) (s : SlotT) (mb : MetaBlock)
      (slot_state : McpSlotState)
      : McpSlotState * list McpOutput * list (Validator * McpMessage) :=
    let slot_state :=
      {|
        mss_slot := mss_slot slot_state;
        mss_chunks := mss_chunks slot_state;
        mss_vote_chunks := mss_vote_chunks slot_state;
        mss_votes := mss_votes slot_state;
        mss_own_vote_sent := mss_own_vote_sent slot_state;
        mss_fast_block_sent := mss_fast_block_sent slot_state;
        (*
          [lookup_evidence] selects the first value for a proposer, so placing
          the verified FastBlock evidence first implements the paper's
          per-proposer assignment [Ev(pid) <- B(pid)].  Older cached evidence
          remains observationally shadowed.
        *)
        mss_evidence :=
          metablock_evidence mb ++ mss_evidence slot_state;
        mss_fallback_votes := mss_fallback_votes slot_state;
        mss_commit_votes := mss_commit_votes slot_state;
        mss_fallback_commit_votes := mss_fallback_commit_votes slot_state;
        mss_path_vote := mss_path_vote slot_state;
        mss_mvba_invoked := mss_mvba_invoked slot_state;
        mss_pending_mvba_decision := mss_pending_mvba_decision slot_state;
        mss_buffered_messages := mss_buffered_messages slot_state;
        mss_finalized := mss_finalized slot_state;
      |} in
    if bool_decide (mss_fast_block_sent slot_state = false)
    then
      let slot_state :=
        {|
          mss_slot := mss_slot slot_state;
          mss_chunks := mss_chunks slot_state;
          mss_vote_chunks := mss_vote_chunks slot_state;
          mss_votes := mss_votes slot_state;
          mss_own_vote_sent := mss_own_vote_sent slot_state;
          mss_fast_block_sent := true;
          mss_evidence := mss_evidence slot_state;
          mss_fallback_votes := mss_fallback_votes slot_state;
          mss_commit_votes := mss_commit_votes slot_state;
          mss_fallback_commit_votes := mss_fallback_commit_votes slot_state;
          mss_path_vote := mss_path_vote slot_state;
          mss_mvba_invoked := mss_mvba_invoked slot_state;
          mss_pending_mvba_decision := mss_pending_mvba_decision slot_state;
          mss_buffered_messages := mss_buffered_messages slot_state;
          mss_finalized := mss_finalized slot_state;
        |} in
      let sent_fast_block := broadcast (MMsgFastBlock s mb) in
      if bool_decide (mss_path_vote slot_state = PathVoteNone)
      then
        let entries := metablock_entries mb in
        let vote :=
          mkCommitVoteRecord
            s me entries (sign_commit_entries me s entries)
            (decrypt_share me s) in
        let slot_state' :=
          set_path_vote_fast (record_commit_vote vote slot_state) in
        (slot_state',
         speculative_fast_output_if_ready s mb slot_state',
         sent_fast_block ++ broadcast (MMsgCommitVote vote))
      else
        (slot_state,
         speculative_fast_output_if_ready s mb slot_state,
         sent_fast_block)
    else (slot_state, [], []).

  Definition process_fast_metablock_and_due_mvba
      (me : Validator) (now : nat) (s : SlotT) (mb : MetaBlock)
      (slot_state : McpSlotState)
      : McpSlotState * list McpOutput * list (Validator * McpMessage) :=
    let '(slot_state1, outs_fast, sent_fast) :=
      process_fast_metablock me s mb slot_state in
    let '(slot_state2, outs_mvba) :=
      slot_mvba_phase_step now s slot_state1 in
    (slot_state2, outs_fast ++ outs_mvba, sent_fast).

  (**
    After a handler ingests chunks, retry the two protocol actions that may
    have been blocked on them: the assigned-chunk wait before a fallback
    commit vote, and proposal recovery behind a retained commitment proof.
  *)
  Definition continue_after_chunk_progress
      (me : Validator) (s : SlotT)
      (result : list McpOutput * McpLocalState *
        list (Validator * McpMessage))
      : list McpOutput * McpLocalState *
        list (Validator * McpMessage) :=
    let '(outputs, st, sent) := result in
    let slot_state := get_slot_state s st in
    let '(slot_state', fallback_sent) :=
      try_emit_pending_fallback_commit me s slot_state in
    let st' := put_slot_state s slot_state' st in
    let '(recovery_outputs, st'', recovery_sent) :=
      retry_retained_finalization s st' in
    (outputs ++ recovery_outputs,
     st'',
     sent ++ fallback_sent ++ recovery_sent).

  Definition honest_protocol_message_handler
      (now : LocalTime)
      (me src : Validator) (msg : McpMessage) (st : McpLocalState)
      : list McpOutput * McpLocalState * list (Validator * McpMessage) :=
    match msg with
    | MMsgChunk chunk =>
        if valid_chunk_message chunk
        then
          let s := chunk_header_slot (chunk_message_header chunk) in
          let slot_state := get_slot_state s st in
          if bool_decide (chunk_seen chunk (mss_chunks slot_state) = false)
          then
            let eligible_for_vote :=
              bool_decide (now <= slot_deadline s) in
            let st' :=
              put_slot_state
                s (record_chunk eligible_for_vote chunk slot_state) st in
            if active_participating s st
            then continue_after_chunk_progress me s ([], st', [])
            else ([], st', [])
          else
            (* The chunk may have arrived before the certificate or pending
               MVBA decision that needs it.  Rechecking on a duplicate makes
               the receive trigger independent of packet reordering; the
               pending-vote and finalization transitions are idempotent. *)
            if active_participating s st
            then continue_after_chunk_progress me s ([], st, [])
            else ([], st, [])
        else ([], st, [])
    | MMsgVote vote =>
        let s := vote_message_slot vote in
        let slot_state0 := get_slot_state s st in
        if bool_decide
             (validator_member (vote_message_voter vote) = true /\
              valid_vote_message (vote_message_voter vote) vote = true /\
              active_participating s st = true)
        then
          let already_seen := vote_seen vote (mss_votes slot_state0) in
          let slot_state :=
            if already_seen
            then
              (* A replay may preserve signed entries but omit their chunks.
                 Vote deduplication must not discard later DA evidence. *)
              record_valid_vote_chunks
                (bool_decide (now <= slot_deadline s))
                (vote_message_chunks vote) slot_state0
            else
              record_vote vote
                (record_valid_vote_chunks
                   (bool_decide (now <= slot_deadline s))
                   (vote_message_chunks vote) slot_state0) in
          (* A local deadline timer records this validator's own vote directly.
             If the own vote completes a quorum after all other votes already
             arrived, the next valid vote delivery may be a duplicate or a
             self-delivery.  Rechecking the fast quorum here matches the
             paper's "upon quorum" trigger, while [mss_fast_block_sent] keeps
             duplicate deliveries from amplifying traffic. *)
          continue_after_chunk_progress me s
            (match try_fast_metablock s (mss_votes slot_state) with
             | Some mb =>
                 if bool_decide
                      (metablock_for_slot s mb = true /\
                       valid_fast_metablock mb = true)
                 then
                   let '(slot_state', outs, sent) :=
                     process_fast_metablock_and_due_mvba
                       me now s mb slot_state in
                   (outs, put_slot_state s slot_state' st, sent)
                 else
                   let st' := put_slot_state s slot_state st in
                   slot_phase_step me now s st'
             | None =>
                let st' := put_slot_state s slot_state st in
                slot_phase_step me now s st'
             end)
        else
          let st' :=
            buffer_message_for_slot
              (bool_decide
                 (validator_member (vote_message_voter vote) = true /\
                  valid_vote_message (vote_message_voter vote) vote = true /\
                  active_participating s st = false))
              s src (BufferedVote vote) st in
          ([], st', [])
    | MMsgFastBlock s mb =>
        if bool_decide
             (valid_fast_metablock mb = true /\
              metablock_slot mb = s /\
              active_participating s st = true)
        then
          let slot_state := get_slot_state s st in
          let '(slot_state', outs, sent) :=
            process_fast_metablock_and_due_mvba me now s mb slot_state in
          (outs, put_slot_state s slot_state' st, sent)
        else
          let st' :=
            buffer_message_for_slot
              (bool_decide
                 (valid_fast_metablock mb = true /\
                  metablock_slot mb = s /\
                  active_participating s st = false))
              s src (BufferedFastBlock s mb) st in
          ([], st', [])
    | MMsgCommitVote vote =>
        let s := commit_vote_slot vote in
        let slot_state0 := get_slot_state s st in
        if bool_decide
             (validator_member (commit_vote_voter vote) = true /\
              valid_commit_vote (commit_vote_voter vote) vote = true /\
              active_participating s st = true /\
              commit_vote_seen
                vote (mss_commit_votes slot_state0) = false)
        then
          let slot_state := record_commit_vote vote slot_state0 in
          let speculative :=
            speculative_fast_output_on_new_share_quorum
              s (commit_vote_entries vote) slot_state0 slot_state in
          match
            try_fast_commit_certificate
              s (commit_vote_entries vote) (mss_commit_votes slot_state)
          with
          | Some cert =>
            let entries := commit_vote_entries vote in
            let st' := put_slot_state s slot_state st in
            if bool_decide
                 (valid_fast_commit_certificate s entries cert = true)
            then
              let retained :=
                RetainedFastCommitCertificate
                  s entries cert in
              let '(outputs, st'', sent) :=
                process_retained_finalization_certificate
                  retained (remember_finalization_certificate retained st') in
              (speculative ++ outputs, st'', sent)
            else (speculative, st', [])
          | None =>
              (speculative, put_slot_state s slot_state st, [])
          end
        else
          let st' :=
            buffer_message_for_slot
              (bool_decide
                 (validator_member (commit_vote_voter vote) = true /\
                  valid_commit_vote (commit_vote_voter vote) vote = true /\
                  active_participating s st = false))
              s src (BufferedCommitVote vote) st in
          ([], st', [])
    | MMsgFastCommitQC s entries cert =>
        if bool_decide
             (valid_fast_commit_certificate s entries cert = true /\
              slot_finalized s st = false /\
              slot_skipped s st = false)
        then
          let retained :=
            RetainedFastCommitCertificate
              s entries cert in
          let st' := remember_finalization_certificate retained st in
          (* Receiving is pure buffering until Conductor opens the slot. *)
          if active_participating s st
          then process_retained_finalization_certificate retained st'
          else ([], st', [])
        else ([], st, [])
    | MMsgFallbackVote vote =>
        let s := fallback_vote_slot vote in
        let slot_state0 := get_slot_state s st in
        if bool_decide
             (validator_member (fallback_vote_voter vote) = true /\
              valid_fallback_vote (fallback_vote_voter vote) vote = true /\
              active_participating s st = true)
        then
          (*
            Recheck the phase guard on an exact duplicate.  Since
            [record_fallback_vote] is idempotent, this implements the paper's
            independent "first time the fallback-vote set reaches quorum"
            trigger even when a stale one-shot MVBA timer fired before the
            quorum-forming receive.  [mss_mvba_invoked] prevents a second
            proposal.
          *)
          let slot_state := record_fallback_vote vote slot_state0 in
          let st' := put_slot_state s slot_state st in
          slot_phase_step me now s st'
        else
          let st' :=
            buffer_message_for_slot
              (bool_decide
                 (validator_member (fallback_vote_voter vote) = true /\
                  valid_fallback_vote (fallback_vote_voter vote) vote = true /\
                  active_participating s st = false))
              s src (BufferedFallbackVote vote) st in
          ([], st', [])
    | MMsgFallbackCommitVote vote =>
        let s := fallback_commit_vote_slot vote in
        let entries := fallback_commit_vote_entries vote in
        let slot_state0 := get_slot_state s st in
        if bool_decide
             (validator_member (fallback_commit_vote_voter vote) = true /\
              valid_fallback_commit_vote
                (fallback_commit_vote_voter vote) vote = true /\
              active_participating s st = true)
        then
          (* Recording is idempotent, but aggregation is deliberately
             rechecked on an exact duplicate.  This avoids making progress
             depend on the delivery that first completed the local quorum
             being the one that happened to run after all other matching
             votes. *)
          let slot_state :=
            record_fallback_commit_vote vote slot_state0 in
          let st' := put_slot_state s slot_state st in
          match
            try_fallback_commit_certificate
              s entries (mss_fallback_commit_votes slot_state)
          with
          | Some cert =>
              if fallback_commit_certificate_valid s entries cert
              then
                let retained :=
                  RetainedFallbackCommitCertificate
                    s entries cert in
                process_retained_finalization_certificate
                  retained (remember_finalization_certificate retained st')
              else ([], st', [])
          | None => ([], st', [])
          end
        else
          let st' :=
            buffer_message_for_slot
              (bool_decide
                 (validator_member
                    (fallback_commit_vote_voter vote) = true /\
                  valid_fallback_commit_vote
                    (fallback_commit_vote_voter vote) vote = true /\
                  active_participating s st = false))
              s src (BufferedFallbackCommitVote vote) st in
          ([], st', [])
    | MMsgFallbackCommitQC s entries cert =>
        if bool_decide
             (fallback_commit_certificate_valid s entries cert = true /\
              slot_finalized s st = false /\
              slot_skipped s st = false)
        then
          let retained :=
            RetainedFallbackCommitCertificate
              s entries cert in
          let st' := remember_finalization_certificate retained st in
          (* Receiving is pure buffering until Conductor opens the slot. *)
          if active_participating s st
          then process_retained_finalization_certificate retained st'
          else ([], st', [])
        else ([], st, [])
    | MMsgRecoveryBundle retained chunks =>
        let s := retained_finalization_slot retained in
        if bool_decide
             (recovery_bundle_valid retained chunks = true /\
              slot_finalized s st = false /\
              slot_skipped s st = false)
        then
          let slot_state :=
            record_valid_vote_chunks false chunks (get_slot_state s st) in
          let st' :=
            remember_finalization_certificate retained
              (put_slot_state s slot_state st) in
          if active_participating s st
          then process_retained_finalization_certificate retained st'
          else ([], st', [])
        else ([], st, [])
    | MMsgCommit _ _ _ => ([], st, [])
    | MMsgBufferedReplay _ _ => ([], st, [])
    end.

  Definition ordinary_mcp_message (msg : McpMessage) : Prop :=
    match msg with
    | MMsgBufferedReplay _ _ => False
    | _ => True
    end.

  Record EffectiveReceivedMessage : Type := mkEffectiveReceivedMessage {
    erm_src : Validator;
    erm_message : McpMessage;
  }.

  Definition effective_received_message
      (src : Validator) (msg : McpMessage) : EffectiveReceivedMessage :=
    match msg with
    | MMsgBufferedReplay original_src buffered =>
        {|
          erm_src := original_src;
          erm_message := buffered_mcp_message_payload buffered;
        |}
    | MMsgChunk chunk =>
        {|
          erm_src := src;
          erm_message := MMsgChunk chunk;
        |}
    | MMsgVote vote =>
        {|
          erm_src := src;
          erm_message := MMsgVote vote;
        |}
    | MMsgFastBlock s mb =>
        {|
          erm_src := src;
          erm_message := MMsgFastBlock s mb;
        |}
    | MMsgCommitVote vote =>
        {|
          erm_src := src;
          erm_message := MMsgCommitVote vote;
        |}
    | MMsgFastCommitQC s entries cert =>
        {|
          erm_src := src;
          erm_message := MMsgFastCommitQC s entries cert;
        |}
    | MMsgFallbackVote vote =>
        {|
          erm_src := src;
          erm_message := MMsgFallbackVote vote;
        |}
    | MMsgFallbackCommitVote vote =>
        {|
          erm_src := src;
          erm_message := MMsgFallbackCommitVote vote;
        |}
    | MMsgFallbackCommitQC s entries cert =>
        {|
          erm_src := src;
          erm_message := MMsgFallbackCommitQC s entries cert;
        |}
    | MMsgRecoveryBundle retained chunks =>
        {|
          erm_src := src;
          erm_message := MMsgRecoveryBundle retained chunks;
        |}
    | MMsgCommit s mb cert =>
        {|
          erm_src := src;
          erm_message := MMsgCommit s mb cert;
        |}
    end.

  Lemma effective_received_message_ordinary src msg :
    ordinary_mcp_message
      (erm_message (effective_received_message src msg)).
  Proof.
    destruct msg as
      [chunk
      | vote
      | s mb
      | vote
      | s entries cert
      | vote
      | vote
      | s entries cert
      | retained chunks
      | s mb cert
      | original_src buffered];
      simpl; try exact I.
    destruct buffered; exact I.
  Qed.

  Lemma effective_received_message_slot src msg :
    mcp_message_slot
      (erm_message (effective_received_message src msg)) =
    mcp_message_slot msg.
  Proof.
    destruct msg; simpl; try reflexivity.
    destruct replay_message; reflexivity.
  Qed.

  (**
    Handle an ordinary Chorus wire message or a local replay envelope.
    Replaying restores the transport source recorded when the message was
    buffered, then runs exactly the same receive rule as the original message.
    The envelope is one level deep because [BufferedMcpMessage] contains only
    ordinary protocol payloads.
  *)
  Definition honest_net_handler
      (now : LocalTime)
      (me src : Validator) (msg : McpMessage) (st : McpLocalState)
      : list McpOutput * McpLocalState * list (Validator * McpMessage) :=
    let effective := effective_received_message src msg in
    honest_protocol_message_handler
      now me (erm_src effective) (erm_message effective) st.

  Lemma honest_net_handler_ordinary
      (now : LocalTime)
      (me src : Validator) (msg : McpMessage) (st : McpLocalState) :
    ordinary_mcp_message msg ->
    honest_net_handler now me src msg st =
      honest_protocol_message_handler now me src msg st.
  Proof.
    destruct msg;
      simpl [ordinary_mcp_message honest_net_handler
        effective_received_message erm_src erm_message];
      tauto.
  Qed.

  Definition honest_startup_handler
      (_me : Validator) (st : McpLocalState)
      : list McpOutput * McpLocalState *
        list (Validator * McpMessage) * list (timer_command McpTimer) :=
    ([], st, [], []).

  Definition mcp_net_handler
      (now : LocalTime)
      (me src : Validator) (msg : McpMessage) (st : McpNodeState)
      : list McpOutput * McpNodeState * list (Validator * McpMessage) :=
    match st with
    | McpHonestState honest_state =>
        let '(outs, st', sent) :=
          honest_net_handler now me src msg honest_state in
        (outs, McpHonestState st', sent)
    | McpByzantineState byz_state =>
        let '(outs, st', sent) :=
          byzantine_net_handler me src msg byz_state in
        (outs, McpByzantineState st', sent)
    end.

  Definition mcp_input_handler
      (me : Validator) (inp : McpInput) (st : McpNodeState)
      : list McpOutput * McpNodeState * list (Validator * McpMessage) :=
    match st with
    | McpHonestState honest_state =>
        let '(outs, st', sent) :=
          honest_input_handler me inp honest_state in
        (outs, McpHonestState st', sent)
    | McpByzantineState byz_state =>
        let '(outs, st', sent) :=
          byzantine_input_handler me inp byz_state in
        (outs, McpByzantineState st', sent)
    end.

  Definition mcp_input_timer_commands
      (me : Validator) (inp : McpInput) (st : McpNodeState)
      : list (timer_command McpTimer) :=
    match st with
    | McpHonestState honest_state =>
        honest_input_timer_commands me inp honest_state
    | McpByzantineState _ => []
    end.

  Definition mcp_startup_handler
      (me : Validator) (st : McpNodeState)
      : list McpOutput * McpNodeState *
        list (Validator * McpMessage) * list (timer_command McpTimer) :=
    match st with
    | McpHonestState honest_state =>
        let '(outs, st', sent, timer_commands) :=
          honest_startup_handler me honest_state in
        (outs, McpHonestState st', sent, timer_commands)
    | McpByzantineState byz_state =>
        let '(outs, st', sent, timer_commands) :=
          byzantine_startup_handler me byz_state in
        (outs, McpByzantineState st', sent, timer_commands)
    end.

  Definition mcp_timer_handler
      (now : LocalTime) (me : Validator) (tm : McpTimer) (st : McpNodeState)
      : list McpOutput * McpNodeState *
        list (Validator * McpMessage) * list (timer_command McpTimer) :=
    match st with
    | McpHonestState honest_state =>
        let '(outs, st', sent, timer_commands) :=
          honest_timer_handler now me tm honest_state in
        (outs, McpHonestState st', sent, timer_commands)
    | McpByzantineState byz_state =>
        let '(outs, st', sent, timer_commands) :=
          byzantine_timer_handler me tm byz_state in
        (outs, McpByzantineState st', sent, timer_commands)
    end.

  Variable local_clock : Validator -> GlobalTime -> LocalTime.

  #[global] Instance McpTimedProtocolParams : TimedProtocolParams := {
    name := Validator;
    msg := McpMessage;
    NodeState := McpNodeState;
    input := McpInput;
    output := McpOutput;
    name_eq_dec := _;
    msg_eq_dec := _;
    nodes := validators;
    all_names_nodes := validators_all;
    no_dup_nodes := validators_nodup;
    init_handlers := initial_node_state;
    net_handlers := mcp_net_handler;
    net_timer_commands := fun _ _ _ _ _ => [];
    input_handlers := mcp_input_handler;
    timer_payload := McpTimer;
    timer_payload_eq_dec := _;
    input_timer_commands := mcp_input_timer_commands;
    startup_handler := mcp_startup_handler;
    handle_timer := mcp_timer_handler;
  }.

  #[global] Instance McpTimedEnvironmentParams :
      TimedEnvironmentParams := {
    environment_local_time := local_clock;
  }.

  #[global] Instance McpTimedParams : TimedParams := {
    timed_protocol_params := McpTimedProtocolParams;
    timed_environment_params := McpTimedEnvironmentParams;
  }.

  Definition McpPacket : Type := @timed_packet McpTimedParams.
  Definition McpEvent : Type := @timed_event McpTimedParams.
  Definition McpNetwork : Type := @timed_network McpTimedParams.
  Definition mcp_execution :
      list McpEvent -> McpNetwork -> Prop :=
    @initialized_timed_execution McpTimedParams.

End McpProtocol.
