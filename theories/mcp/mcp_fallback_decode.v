(**
  * Executable Fallback Decoding

  [fallback_decode] implements the fallback-positive choice: enough distinct
  positive voters, reconstructible ciphertext, and an authenticated header for
  the exact slot/proposer/root. Decoding another proposer's copy of the same
  codeword does not supply that header. Missing evidence returns [None], which
  the Chorus handler turns into negative fallback evidence.

  Only signature verification, erasure coding, and Merkle commitment operations
  are parameters. Header lookup, voter counting, index deduplication, and the
  re-encoding/root check are executable code. In particular, signature
  provenance is a theorem about this code, not a decoder contract.
*)

From Stdlib Require Import List Lia.
From stdpp Require Import base decidable.
Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.

Import ListNotations.
Set Implicit Arguments.
Set Default Goal Selector "!".

Section FallbackDecode.
  Context {Validator Root Chunk MerkleProof Sig Ciphertext : Type}.
  Context `{!EqDecision Validator, !EqDecision Root}.

  Let SlotT := @Slot Validator.
  Let EntryT := @Entry Validator Root.
  Let VoteT := @VoteMessage Validator Root Chunk MerkleProof Sig.
  Let ChunkT := @ChunkMessage Validator Root Chunk MerkleProof Sig.

  Variable validators : list Validator.
  Variable verify_entry : Validator -> EntryT -> Sig -> bool.
  Variable valid_chunk : ChunkT -> bool.
  (** Erasure-code decoding consumes indexed symbols, not signed messages. *)
  Variable decode : list (Validator * Chunk) -> option Ciphertext.
  Variable encode : Ciphertext -> Validator -> Chunk.
  (** Merkle commitment to an entire indexed codeword. *)
  Variable commit_codeword : list (Validator * Chunk) -> Root.

  Definition fallback_vote_supports
      (s : SlotT) (proposer : Validator) (root : Root)
      (voter : Validator) (vote : VoteT) : bool :=
    existsb
      (fun entry =>
        bool_decide (signed_entry_voter entry = voter) &&
        bool_decide
          (entry_slot (signed_entry_entry entry) = s /\
           entry_proposer (signed_entry_entry entry) = proposer /\
           entry_root (signed_entry_entry entry) = Some root) &&
        verify_entry voter (signed_entry_entry entry)
          (signed_entry_signature entry))
      (vote_message_entries vote).

  Definition fallback_positive_voters
      (s : SlotT) (proposer : Validator) (root : Root)
      (votes : list VoteT) : list Validator :=
    List.filter
      (fun voter => existsb (fallback_vote_supports s proposer root voter) votes)
      validators.

  Definition fallback_header_matches
      (s : SlotT) (proposer : Validator) (root : Root)
      (chunk : ChunkT) : bool :=
    let header := chunk_message_header chunk in
    bool_decide
      (chunk_header_slot header = s /\
       chunk_header_proposer header = proposer /\
       chunk_header_root header = root) && valid_chunk chunk.

  (** A canonical list contains at most one symbol per registered index.
      Ciphertext bytes can be shared across proposers; authorization cannot. *)
  Definition fallback_symbols (root : Root) (chunks : list ChunkT)
      : list (Validator * Chunk) :=
    flat_map
      (fun recipient =>
        match find
          (fun chunk =>
            bool_decide
              (chunk_message_recipient chunk = recipient /\
               chunk_header_root (chunk_message_header chunk) = root) &&
            valid_chunk chunk) chunks with
        | Some chunk => [(recipient, chunk_message_chunk chunk)]
        | None => []
        end)
      validators.

  Definition fallback_ciphertext_decoded
      (root : Root) (chunks : list ChunkT) : bool :=
    let symbols := fallback_symbols root chunks in
    if bool_decide (mcp_fallback_qc_size validators <= length symbols) then
      match decode symbols with
      | Some ciphertext =>
          bool_decide
            (commit_codeword
              (map (fun v => (v, encode ciphertext v)) validators) = root)
      | None => false
      end
    else false.

  Definition fallback_candidate
      (s : SlotT) (proposer : Validator) (votes : list VoteT)
      (chunks : list ChunkT) (chunk : ChunkT) : bool :=
    let root := chunk_header_root (chunk_message_header chunk) in
    fallback_header_matches s proposer root chunk &&
    bool_decide
      (mcp_fallback_qc_size validators <=
       length (fallback_positive_voters s proposer root votes)) &&
    fallback_ciphertext_decoded root chunks.

  Definition fallback_decode
      (_me : Validator) (s : SlotT) (proposer : Validator)
      (votes : list VoteT) (chunks : list ChunkT) : option (Root * Sig) :=
    match find (fallback_candidate s proposer votes chunks) chunks with
    | Some chunk =>
        let header := chunk_message_header chunk in
        Some (chunk_header_root header, chunk_header_signature header)
    | None => None
    end.

  (** Re-encoding consumes the same cache as decoding. The default branch only
      makes this helper total; a positive fallback send proves it unreachable. *)
  Definition fallback_reconstruct
      (default_ciphertext : Ciphertext) (root : Root) (chunks : list ChunkT)
      : Ciphertext :=
    match decode (fallback_symbols root chunks) with
    | Some ciphertext => ciphertext
    | None => default_ciphertext
    end.

  Definition fallback_encode_chunk
      (default_ciphertext : Ciphertext) (root : Root) (dst : Validator)
      (chunks : list ChunkT) : Chunk :=
    encode (fallback_reconstruct default_ciphertext root chunks) dst.

  Definition fallback_encode_proof
      (make_proof : Ciphertext -> Validator -> MerkleProof)
      (default_ciphertext : Ciphertext) (root : Root) (dst : Validator)
      (chunks : list ChunkT) : MerkleProof :=
    make_proof (fallback_reconstruct default_ciphertext root chunks) dst.

  Lemma fallback_ciphertext_decoded_witness root chunks :
    fallback_ciphertext_decoded root chunks = true ->
    exists ciphertext,
      decode (fallback_symbols root chunks) = Some ciphertext /\
      commit_codeword
        (map (fun v => (v, encode ciphertext v)) validators) = root.
  Proof.
    unfold fallback_ciphertext_decoded.
    destruct (bool_decide (mcp_fallback_qc_size validators <=
      length (fallback_symbols root chunks))); [|discriminate].
    destruct (decode (fallback_symbols root chunks)) as [ciphertext|]
      eqn:Hdecode; [|discriminate].
    intro Hroot. apply bool_decide_eq_true in Hroot.
    exists ciphertext. auto.
  Qed.

  Lemma fallback_decode_source me s proposer votes chunks root signature :
    fallback_decode me s proposer votes chunks = Some (root, signature) ->
    exists chunk,
      In chunk chunks /\ valid_chunk chunk = true /\
      chunk_header_slot (chunk_message_header chunk) = s /\
      chunk_header_proposer (chunk_message_header chunk) = proposer /\
      chunk_header_root (chunk_message_header chunk) = root /\
      chunk_header_signature (chunk_message_header chunk) = signature.
  Proof.
    unfold fallback_decode.
    destruct (find (fallback_candidate s proposer votes chunks) chunks)
      as [chunk|] eqn:Hfind; [|discriminate].
    intro Hresult. inversion Hresult; subst root signature.
    apply find_some in Hfind. destruct Hfind as [Hin Hcandidate].
    unfold fallback_candidate, fallback_header_matches in Hcandidate.
    repeat rewrite Bool.andb_true_iff in Hcandidate.
    destruct Hcandidate as [[[Hheader Hvalid] Hvotes] Hdecoded].
    apply bool_decide_eq_true in Hheader.
    exists chunk. intuition.
  Qed.

  (** This is the old safety decoder-source obligation, now derived from code. *)
  Corollary fallback_decode_source_in_inputs
      me s proposer votes chunks root signature :
    fallback_decode me s proposer votes chunks = Some (root, signature) ->
    exists chunk,
      In chunk (chunks ++ flat_map vote_message_chunks votes) /\
      chunk_header_slot (chunk_message_header chunk) = s /\
      chunk_header_proposer (chunk_message_header chunk) = proposer /\
      chunk_header_root (chunk_message_header chunk) = root /\
      chunk_header_signature (chunk_message_header chunk) = signature.
  Proof.
    intro Hresult. apply fallback_decode_source in Hresult.
    destruct Hresult as [chunk [Hin [Hvalid Hheader]]].
    exists chunk. split; [apply in_or_app; left; exact Hin|exact Hheader].
  Qed.

  (** The executable positive branch also establishes its voting and decoding
      guards. Counting filters the registered validator list, not occurrences
      of replayed signed entries in received messages. *)
  Lemma fallback_decode_has_quorum me s proposer votes chunks root signature :
    fallback_decode me s proposer votes chunks = Some (root, signature) ->
    mcp_fallback_qc_size validators <=
      length (fallback_positive_voters s proposer root votes) /\
    fallback_ciphertext_decoded root chunks = true.
  Proof.
    unfold fallback_decode.
    destruct (find (fallback_candidate s proposer votes chunks) chunks)
      as [chunk|] eqn:Hfind; [|discriminate].
    intro Hresult. inversion Hresult; subst root signature.
    apply find_some in Hfind. destruct Hfind as [_ Hcandidate].
    unfold fallback_candidate in Hcandidate.
    repeat rewrite Bool.andb_true_iff in Hcandidate.
    destruct Hcandidate as [[_ Hvotes] Hdecoded].
    apply bool_decide_eq_true in Hvotes. auto.
  Qed.

  Lemma fallback_positive_voters_distinct s proposer root votes :
    List.NoDup validators ->
    List.NoDup (fallback_positive_voters s proposer root votes).
  Proof. apply NoDup_filter. Qed.

  (** Authentication follows solely from soundness of chunk verification. *)
  Corollary fallback_decode_authentic
      (sign_root : Validator -> SlotT -> Root -> Sig) :
    (forall chunk, valid_chunk chunk = true ->
      let header := chunk_message_header chunk in
      chunk_header_signature header =
        sign_root (chunk_header_proposer header)
          (chunk_header_slot header) (chunk_header_root header)) ->
    forall me s proposer votes chunks root signature,
      fallback_decode me s proposer votes chunks = Some (root, signature) ->
      signature = sign_root proposer s root.
  Proof.
    intros Hsound me s proposer votes chunks root signature Hresult.
    apply fallback_decode_source in Hresult.
    destruct Hresult as [chunk [Hin [Hvalid [Hs [Hp [Hr Hsig]]]]]].
    specialize (Hsound chunk Hvalid). simpl in Hsound.
    rewrite Hs, Hp, Hr, Hsig in Hsound. exact Hsound.
  Qed.

  (** Regression: decoding an identically rooted foreign proposal cannot
      authorize a positive fallback entry for this proposer. *)
  Corollary fallback_decode_missing_header me s proposer votes chunks :
    (forall chunk, In chunk chunks ->
      chunk_header_slot (chunk_message_header chunk) <> s \/
      chunk_header_proposer (chunk_message_header chunk) <> proposer) ->
    fallback_decode me s proposer votes chunks = None.
  Proof.
    intro Hmissing.
    destruct (fallback_decode me s proposer votes chunks)
      as [[root signature]|] eqn:Hresult; [|reflexivity].
    apply fallback_decode_source in Hresult.
    destruct Hresult as [chunk [Hin [Hvalid [Hs [Hp Hrest]]]]].
    specialize (Hmissing chunk Hin). intuition.
  Qed.

  (** Re-encoding preserves an already validated header and a matching root.
      Schedule and proposer authorization checks are preserved, not bypassed.
      This does not require inversion of arbitrary signed roots. *)
  Definition encoded_chunks_valid
      (make_proof : Ciphertext -> Validator -> MerkleProof) : Prop :=
    forall ciphertext source dst,
      valid_chunk source = true ->
      In dst validators ->
      commit_codeword (map (fun v => (v, encode ciphertext v)) validators) =
        chunk_header_root (chunk_message_header source) ->
      valid_chunk
        (mkChunkMessage (chunk_message_header source)
          dst (encode ciphertext dst) (make_proof ciphertext dst)) = true.

  Theorem fallback_decode_reencoded_valid
      (make_proof : Ciphertext -> Validator -> MerkleProof)
      (default_ciphertext : Ciphertext) :
    encoded_chunks_valid make_proof ->
    forall me s proposer votes chunks root signature dst,
      In dst validators ->
      fallback_decode me s proposer votes chunks = Some (root, signature) ->
      valid_chunk (mkChunkMessage (mkChunkHeader s proposer root signature) dst
        (fallback_encode_chunk default_ciphertext root dst chunks)
        (fallback_encode_proof make_proof default_ciphertext root dst chunks)) = true.
  Proof.
    intros Hencode me s proposer votes chunks root signature dst Hdst Hdecoded.
    pose proof Hdecoded as Hsource. apply fallback_decode_source in Hsource.
    destruct Hsource as [source [_ [Hvalid [Hs [Hp [Hr Hsig]]]]]].
    assert (Hheader : chunk_message_header source =
      mkChunkHeader s proposer root signature).
    { destruct (chunk_message_header source); cbn in *; congruence. }
    apply fallback_decode_has_quorum in Hdecoded as [_ Hdecoded].
    apply fallback_ciphertext_decoded_witness in Hdecoded
      as [ciphertext [Hdecode Hroot]].
    unfold fallback_encode_chunk, fallback_encode_proof, fallback_reconstruct.
    rewrite Hdecode.
    specialize (Hencode ciphertext source dst Hvalid Hdst).
    rewrite Hheader in Hencode. cbn in Hencode.
    exact (Hencode Hroot).
  Qed.
End FallbackDecode.
