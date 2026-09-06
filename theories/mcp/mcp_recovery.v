(**
  * Recovery From Local Ciphertext Chunks And Key Shares

  [try_recover] implements the paper's blocking recovery operation as a pure
  function. [None] means that the caller must retain its certificate and retry
  when more local material arrives. [Some vector] means that every selected
  entry has been resolved, either to a checked plaintext proposal or to bottom
  after detecting invalid coding, ciphertext context, or plaintext.

  The inputs contain the actual received chunks and indexed key shares. There
  is no callable map from a Merkle root to its proposal. Erasure coding, Merkle
  verification, threshold-key reconstruction, decryption, and parsing remain
  primitive operations; the readiness checks and their sequencing are code.
  Most names in these HTML files are hyperlinks to their definitions.
*)
From Stdlib Require Import List ListDec Lia.
From stdpp Require Import base decidable.
Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.mcp_protocol.

Import ListNotations.
Set Implicit Arguments.
Set Default Goal Selector "!".

Section LocalRecovery.
  Context {Validator Payload Root Chunk MerkleProof Share Sig
           Ciphertext DecryptionKey Plaintext : Type}.
  Context `{!EqDecision Validator, !EqDecision Root}.

  #[local] Instance recovery_nodup_decision (xs : list Validator) :
      Decision (List.NoDup xs) := ListDec.NoDup_dec (fun x y => decide (x = y)) xs.

  Let SlotT := @Slot Validator.
  Let EntryT := @Entry Validator Root.
  Let ProposalT := @Proposal Validator Payload.
  Let VectorT := @ProposalVector Validator Payload.
  Let ChunkT := @ChunkMessage Validator Root Chunk MerkleProof Sig.

  Variable validators : list Validator.
  Variable valid_chunk : ChunkT -> bool.
  Variable valid_share : SlotT -> Validator -> Share -> bool.
  Variable decode : list (Validator * Chunk) -> option Ciphertext.
  Variable encode : Ciphertext -> Validator -> Chunk.
  Variable commit_codeword : list (Validator * Chunk) -> Root.
  Variable reconstruct_key : SlotT -> list (Validator * Share) -> option DecryptionKey.
  (** The envelope exposes its slot and proposer before a pad/decryption query.
      Malformed envelope encodings return [None]. *)
  Variable ciphertext_context : Ciphertext -> option (SlotT * Validator).
  Variable decrypt : DecryptionKey -> Ciphertext -> option Plaintext.
  Variable parse_proposal : Plaintext -> option (ProposalT * Sig).
  (** Verification uses the ProposalPayload signing domain, not ProposalRoot. *)
  Variable valid_payload_signature : ProposalT -> Sig -> bool.

  (** Select at most one verified local share for each registered validator.
      Replayed copies and claimed owners without a matching verified share do
      not increase the threshold count. *)
  Definition recovery_shares
      (s : SlotT) (shares : list (Validator * Share))
      : list (Validator * Share) :=
    flat_map
      (fun v =>
        match find
          (fun share => bool_decide (fst share = v) &&
            valid_share s v (snd share)) shares with
        | Some share => [share]
        | None => []
        end)
      validators.

  (** One validated symbol per registered index, with the exact selected
      slot/proposer/root header. Unrelated cached roots cannot satisfy a
      selected entry's data requirement. *)
  Definition recovery_symbols
      (s : SlotT) (proposer : Validator) (root : Root)
      (chunks : list ChunkT) : list (Validator * Chunk) :=
    flat_map
      (fun v =>
        match find
          (fun chunk =>
            let header := chunk_message_header chunk in
            bool_decide
              (chunk_message_recipient chunk = v /\
               chunk_header_slot header = s /\
               chunk_header_proposer header = proposer /\
               chunk_header_root header = root) && valid_chunk chunk) chunks with
        | Some chunk => [(v, chunk_message_chunk chunk)]
        | None => []
        end)
      validators.

  (** A resolved positive ciphertext can still represent an invalid proposal.
      Such an entry is bottom; it is not an indefinite wait for more shares. *)
  Definition recover_plaintext
      (s : SlotT) (proposer : Validator)
      (key : DecryptionKey) (ciphertext : Ciphertext) : option ProposalT :=
    match ciphertext_context ciphertext with
    | Some (context_slot, context_proposer) =>
        if bool_decide (context_slot = s /\ context_proposer = proposer) then
          match decrypt key ciphertext with
          | Some plaintext =>
              match parse_proposal plaintext with
              | Some (proposal, signature) =>
                  if bool_decide
                       (proposal_slot proposal = s /\
                        proposal_proposer proposal = proposer) &&
                     valid_payload_signature proposal signature
                  then Some proposal else None
              | None => None
              end
          | None => None
          end
        else None
    | None => None
    end.

  (** The outer option distinguishes insufficient data from a resolved invalid
      entry. A negative certified entry resolves without needing any chunks. *)
  Definition recover_entry
      (s : SlotT) (key : DecryptionKey) (chunks : list ChunkT)
      (entry : EntryT) : option (option ProposalT) :=
    if bool_decide (entry_slot entry = s) then
      match entry_root entry with
      | None => Some None
      | Some root =>
          let symbols := recovery_symbols s (entry_proposer entry) root chunks in
          if bool_decide (mcp_fallback_qc_size validators <= length symbols) then
            match decode symbols with
            | Some ciphertext =>
                if bool_decide
                     (commit_codeword
                       (map (fun v => (v, encode ciphertext v)) validators) = root)
                then Some (recover_plaintext s (entry_proposer entry) key ciphertext)
                else Some None
            | None => Some None
            end
          else None
      end
    else None.

  Fixpoint recover_entries
      (s : SlotT) (key : DecryptionKey) (chunks : list ChunkT)
      (entries : list EntryT) (proposers : list Validator)
      : option (list (Validator * option ProposalT)) :=
    match proposers with
    | [] => Some []
    | proposer :: rest =>
        match find (fun e => bool_decide (entry_proposer e = proposer)) entries with
        | Some entry =>
            match recover_entry s key chunks entry,
                  recover_entries s key chunks entries rest with
            | Some proposal, Some recovered => Some ((proposer, proposal) :: recovered)
            | _, _ => None
            end
        | None => None
        end
    end.

  Definition try_recover
      (s : SlotT) (entries : list EntryT) (chunks : list ChunkT)
      (shares : list (Validator * Share)) : option VectorT :=
    let available_shares := recovery_shares s shares in
    if bool_decide
         (List.NoDup validators /\ List.NoDup (slot_proposers s) /\
          mcp_quorum_size validators <= length available_shares) then
      match reconstruct_key s available_shares with
      | Some key =>
          match recover_entries s key chunks entries (slot_proposers s) with
          | Some recovered => Some {| pv_slot := s; pv_entries := recovered |}
          | None => None
          end
      | None => None
      end
    else None.

  (** Missing key material is a computational failure, not an environment
      assumption saying that recovery has not happened yet. *)
  Lemma try_recover_insufficient_shares s entries chunks shares :
    length (recovery_shares s shares) < mcp_quorum_size validators ->
    try_recover s entries chunks shares = None.
  Proof.
    intro Hsmall. unfold try_recover.
    case_bool_decide; [exfalso; intuition lia | reflexivity].
  Qed.

  Lemma recover_entry_insufficient_chunks s key chunks entry root :
    entry_root entry = Some root ->
    length (recovery_symbols s (entry_proposer entry) root chunks) <
      mcp_fallback_qc_size validators ->
    recover_entry s key chunks entry = None.
  Proof.
    intros Hroot Hsmall. unfold recover_entry.
    case_bool_decide; [rewrite Hroot | reflexivity].
    case_bool_decide; [lia | reflexivity].
  Qed.

  Lemma recover_plaintext_checked s proposer key ciphertext proposal :
    recover_plaintext s proposer key ciphertext = Some proposal ->
    proposal_slot proposal = s /\ proposal_proposer proposal = proposer /\
    exists plaintext signature,
      ciphertext_context ciphertext = Some (s, proposer) /\
      decrypt key ciphertext = Some plaintext /\
      parse_proposal plaintext = Some (proposal, signature) /\
      valid_payload_signature proposal signature = true.
  Proof.
    unfold recover_plaintext.
    destruct (ciphertext_context ciphertext) as [[s' proposer']|] eqn:Hcontext;
      [|discriminate].
    case_bool_decide as Hcontext_matches; [|discriminate].
    destruct Hcontext_matches as [-> ->].
    destruct (decrypt key ciphertext) as [plaintext|] eqn:Hdecrypt;
      [|discriminate].
    destruct (parse_proposal plaintext) as [[p signature]|] eqn:Hparse;
      [|discriminate].
    destruct (bool_decide
      (proposal_slot p = s /\ proposal_proposer p = proposer) &&
      valid_payload_signature p signature) eqn:Hchecked; [|discriminate].
    intro Hresult. inversion Hresult; subst p.
    apply Bool.andb_true_iff in Hchecked.
    destruct Hchecked as [Hidentity Hsignature].
    apply bool_decide_eq_true in Hidentity.
    destruct Hidentity as [Hslot Hproposer].
    repeat split; auto. exists plaintext, signature. auto.
  Qed.

  Lemma try_recover_slot s entries chunks shares vector :
    try_recover s entries chunks shares = Some vector -> pv_slot vector = s.
  Proof.
    unfold try_recover.
    case_bool_decide; [|discriminate].
    destruct (reconstruct_key s (recovery_shares s shares)) as [key|];
      [|discriminate].
    destruct (recover_entries s key chunks entries (slot_proposers s));
      [|discriminate].
    intro Hresult. inversion Hresult. reflexivity.
  Qed.

  Lemma try_recover_key_material s entries chunks shares vector :
    try_recover s entries chunks shares = Some vector ->
    List.NoDup validators /\ List.NoDup (slot_proposers s) /\
    mcp_quorum_size validators <= length (recovery_shares s shares) /\
    exists key,
      reconstruct_key s (recovery_shares s shares) = Some key /\
      recover_entries s key chunks entries (slot_proposers s) =
        Some (pv_entries vector).
  Proof.
    unfold try_recover. case_bool_decide as Hready; [|discriminate].
    destruct (reconstruct_key s (recovery_shares s shares)) as [key|]
      eqn:Hkey; [|discriminate].
    destruct (recover_entries s key chunks entries (slot_proposers s))
      as [recovered|] eqn:Hentries; [|discriminate].
    intro Hresult. inversion Hresult; subst vector. simpl.
    destruct Hready as [Hvalidators [Hproposers Hshares]].
    repeat split; auto. exists key. auto.
  Qed.

  Lemma recover_entry_positive_checked s key chunks entry proposal :
    recover_entry s key chunks entry = Some (Some proposal) ->
    proposal_slot proposal = s /\
    proposal_proposer proposal = entry_proposer entry.
  Proof.
    unfold recover_entry. case_bool_decide; [|discriminate].
    destruct (entry_root entry) as [root|]; [|discriminate].
    case_bool_decide; [|discriminate].
    destruct (decode (recovery_symbols s (entry_proposer entry) root chunks))
      as [ciphertext|]; [|discriminate].
    case_bool_decide; [|discriminate].
    intro Hresult. injection Hresult as Hplain.
    apply recover_plaintext_checked in Hplain. tauto.
  Qed.

  Lemma recover_entries_proposers s key chunks entries proposers recovered :
    recover_entries s key chunks entries proposers = Some recovered ->
    map fst recovered = proposers.
  Proof.
    revert recovered. induction proposers as [|proposer rest IH];
      intros recovered; simpl.
    { intro Hresult. inversion Hresult. reflexivity. }
    destruct (find (fun e => bool_decide (entry_proposer e = proposer)) entries)
      as [entry|]; [|discriminate].
    destruct (recover_entry s key chunks entry) as [proposal|]; [|discriminate].
    destruct (recover_entries s key chunks entries rest) as [tail|] eqn:Htail;
      [|discriminate].
    intro Hresult. inversion Hresult; subst recovered. simpl. f_equal.
    apply IH. reflexivity.
  Qed.

  Lemma recover_entries_checked s key chunks entries proposers recovered :
    recover_entries s key chunks entries proposers = Some recovered ->
    Forall (fun pair : Validator * option ProposalT =>
      match snd pair with
      | Some proposal => proposal_slot proposal = s /\
          proposal_proposer proposal = fst pair
      | None => True
      end) recovered.
  Proof.
    revert recovered. induction proposers as [|proposer rest IH];
      intros recovered; simpl.
    { intro Hresult. inversion Hresult. constructor. }
    destruct (find (fun e => bool_decide (entry_proposer e = proposer)) entries)
      as [entry|] eqn:Hfind; [|discriminate].
    destruct (recover_entry s key chunks entry) as [proposal|] eqn:Hentry;
      [|discriminate].
    destruct (recover_entries s key chunks entries rest) as [tail|] eqn:Htail;
      [|discriminate].
    intro Hresult. inversion Hresult; subst recovered.
    constructor.
    { simpl. destruct proposal as [proposal|]; [|exact I].
      apply recover_entry_positive_checked in Hentry.
      apply find_some in Hfind. destruct Hfind as [_ Hproposer].
      apply bool_decide_eq_true in Hproposer. rewrite <- Hproposer. exact Hentry. }
    apply IH. reflexivity.
  Qed.

  Lemma try_recover_well_formed s entries chunks shares vector :
    try_recover s entries chunks shares = Some vector -> proposal_vector_wf vector.
  Proof.
    intro Hresult.
    pose proof (try_recover_slot s entries chunks shares Hresult) as Hslot.
    destruct (try_recover_key_material s entries chunks shares Hresult)
      as [Hvalidators [Hproposers [Hshares [key [Hkey Hentries]]]]].
    pose proof (recover_entries_proposers s key chunks entries (slot_proposers s)
      Hentries) as Hdomains.
    pose proof (recover_entries_checked s key chunks entries (slot_proposers s)
      Hentries) as Hchecked.
    unfold proposal_vector_wf. split.
    { rewrite <- Hdomains in Hproposers. exact Hproposers. }
    split.
    { intros [proposer proposal] Hin.
      assert (Hmember : In proposer (slot_proposers s)).
      { rewrite <- Hdomains. apply in_map_iff.
        exists (proposer, proposal). auto. }
      unfold proposal_vector_entry_wf. rewrite Hslot. simpl. split; [exact Hmember|].
      apply Forall_forall with (x := (proposer, proposal)) in Hchecked; [|exact Hin].
      destruct proposal as [proposal|]; [|exact I].
      unfold proposal_for_slot_and_proposer. simpl in Hchecked. tauto. }
    intros proposer Hmember. rewrite Hslot, <- Hdomains in Hmember.
    apply in_map_iff in Hmember.
    destruct Hmember as [[proposer' proposal] [Heq Hin]]. simpl in Heq.
    subst proposer'. exists proposal. exact Hin.
  Qed.

  (** Every selected share really occurs in the caller's input. Verification
      cannot create a share or borrow one from another slot. *)
  Lemma recovery_shares_source s shares v share :
    In (v, share) (recovery_shares s shares) ->
    In v validators /\ In (v, share) shares /\ valid_share s v share = true.
  Proof.
    unfold recovery_shares. intro Hin. apply in_flat_map in Hin.
    destruct Hin as [owner [Howner Hin]].
    destruct (find (fun share => bool_decide (fst share = owner) &&
      valid_share s owner (snd share)) shares) as [selected|] eqn:Hfind;
      [|contradiction].
    simpl in Hin. destruct Hin as [Hequal|[]]. subst selected.
    apply find_some in Hfind. destruct Hfind as [Hin Hvalid].
    apply Bool.andb_true_iff in Hvalid. destruct Hvalid as [Heq Hvalid].
    apply bool_decide_eq_true in Heq. simpl in Heq, Hvalid. subst owner. auto.
  Qed.

  Lemma recovery_shares_distinct s shares :
    List.NoDup validators -> List.NoDup (map fst (recovery_shares s shares)).
  Proof.
    unfold recovery_shares. intro Hnodup.
    induction Hnodup as [|v rest Habsent Hrest IH]; simpl.
    { constructor. }
    destruct (find (fun share => bool_decide (fst share = v) &&
      valid_share s v (snd share)) shares) as [[owner share]|] eqn:Hfind;
      [|exact IH].
    apply find_some in Hfind. destruct Hfind as [_ Hvalid].
    apply Bool.andb_true_iff in Hvalid. destruct Hvalid as [Heq _].
    apply bool_decide_eq_true in Heq. simpl in Heq. subst owner. simpl.
    constructor; [|exact IH]. intro Hin. apply Habsent.
    apply in_map_iff in Hin. destruct Hin as [[owner share'] [Heq Hin]].
    simpl in Heq. subst owner. apply in_flat_map in Hin.
    destruct Hin as [owner [Howner Hin]].
    destruct (find (fun share => bool_decide (fst share = owner) &&
      valid_share s owner (snd share)) shares) as [selected|] eqn:Hfound;
      [|contradiction].
    simpl in Hin. destruct Hin as [Hequal|[]]. subst selected.
    apply find_some in Hfound. destruct Hfound as [_ Hvalid].
    apply Bool.andb_true_iff in Hvalid. destruct Hvalid as [Heq _].
    apply bool_decide_eq_true in Heq. simpl in Heq. subst owner. exact Howner.
  Qed.

  (** This is the availability guarantee needed by callers: every successful
      recovery used a quorum of distinct registered owners' verified shares,
      all present locally. No signature or certificate assumption is needed. *)
  Theorem try_recover_share_availability s entries chunks shares vector :
    try_recover s entries chunks shares = Some vector ->
    exists available,
      List.NoDup (map fst available) /\
      mcp_quorum_size validators <= length available /\
      (forall v share, In (v, share) available ->
        In v validators /\ In (v, share) shares /\ valid_share s v share = true).
  Proof.
    intro Hrecover.
    destruct (try_recover_key_material s entries chunks shares Hrecover)
      as [Hvalidators [_ [Hcount _]]].
    exists (recovery_shares s shares). split.
    { apply recovery_shares_distinct. exact Hvalidators. }
    split; [exact Hcount|]. intros v share. apply recovery_shares_source.
  Qed.

  Lemma recovery_symbols_source s proposer root chunks v symbol :
    In (v, symbol) (recovery_symbols s proposer root chunks) ->
    In v validators /\ exists chunk,
      In chunk chunks /\ chunk_message_recipient chunk = v /\
      chunk_header_slot (chunk_message_header chunk) = s /\
      chunk_header_proposer (chunk_message_header chunk) = proposer /\
      chunk_header_root (chunk_message_header chunk) = root /\
      valid_chunk chunk = true /\ chunk_message_chunk chunk = symbol.
  Proof.
    unfold recovery_symbols. intro Hin. apply in_flat_map in Hin.
    destruct Hin as [owner [Howner Hin]].
    match type of Hin with context [find ?predicate chunks] =>
      destruct (find predicate chunks) as [chunk|] eqn:Hfind end;
      [|contradiction].
    simpl in Hin. destruct Hin as [Heq|[]]. inversion Heq; subst owner symbol.
    apply find_some in Hfind. destruct Hfind as [Hin Hvalid].
    apply Bool.andb_true_iff in Hvalid. destruct Hvalid as [Hidentity Hvalid].
    apply bool_decide_eq_true in Hidentity.
    split; [exact Howner|]. exists chunk. intuition.
  Qed.

  Lemma recovery_symbols_distinct s proposer root chunks :
    List.NoDup validators ->
    List.NoDup (map fst (recovery_symbols s proposer root chunks)).
  Proof.
    unfold recovery_symbols. intro Hnodup.
    induction Hnodup as [|v rest Habsent Hrest IH]; simpl.
    { constructor. }
    match goal with |- context [find ?predicate chunks] =>
      destruct (find predicate chunks) as [chunk|] eqn:Hfind end; [|exact IH].
    simpl. constructor; [|exact IH]. intro Hin. apply Habsent.
    apply in_map_iff in Hin. destruct Hin as [[owner symbol] [Heq Hin]].
    simpl in Heq. subst owner. apply in_flat_map in Hin.
    destruct Hin as [owner [Howner Hin]].
    match type of Hin with context [find ?predicate chunks] =>
      destruct (find predicate chunks) as [selected|] end; [|contradiction].
    simpl in Hin. destruct Hin as [Heq|[]]. inversion Heq; subst owner.
    exact Howner.
  Qed.

  (** Merkle verification binds a verified leaf to the codeword's indexed
      symbol. This is a primitive commitment law, not a statement that any
      Chorus message is eventually sent or any proposal is recovered. *)
  Hypothesis verified_leaf_binding : forall chunk ciphertext,
    valid_chunk chunk = true ->
    commit_codeword (map (fun v => (v, encode ciphertext v)) validators) =
      chunk_header_root (chunk_message_header chunk) ->
    chunk_message_chunk chunk = encode ciphertext (chunk_message_recipient chunk).

  (** Erasure decoding reconstructs a codeword from sufficiently many distinct
      correct indexed symbols. It imposes no behavior on a malformed codeword. *)
  Hypothesis decode_correct : forall ciphertext symbols,
    List.NoDup (map fst symbols) ->
    mcp_fallback_qc_size validators <= length symbols ->
    Forall (fun pair : Validator * Chunk =>
      In (fst pair) validators /\ snd pair = encode ciphertext (fst pair)) symbols ->
    decode symbols = Some ciphertext.

  (** The canonical key is specification-only: [try_recover] can obtain a key
      only by calling [reconstruct_key] on the supplied, verified shares. *)
  Variable slot_key : SlotT -> DecryptionKey.
  Hypothesis reconstruct_key_correct : forall s shares,
    List.NoDup (map fst shares) ->
    mcp_quorum_size validators <= length shares ->
    Forall (fun pair : Validator * Share =>
      In (fst pair) validators /\ valid_share s (fst pair) (snd pair) = true) shares ->
    reconstruct_key s shares = Some (slot_key s).

  Lemma recovery_symbols_decode s proposer root chunks ciphertext :
    List.NoDup validators ->
    mcp_fallback_qc_size validators <=
      length (recovery_symbols s proposer root chunks) ->
    commit_codeword (map (fun v => (v, encode ciphertext v)) validators) = root ->
    decode (recovery_symbols s proposer root chunks) = Some ciphertext.
  Proof.
    intros Hvalidators Hcount Hroot. apply decode_correct.
    { apply recovery_symbols_distinct. exact Hvalidators. }
    { exact Hcount. }
    apply Forall_forall. intros [v symbol] Hin. simpl.
    apply recovery_symbols_source in Hin.
    destruct Hin as [Hv [chunk [Hin [Hrecipient [_ [_ [Hchunk [Hvalid Hsymbol]]]]]]]].
    split; [exact Hv|]. rewrite <- Hsymbol, <- Hrecipient.
    apply verified_leaf_binding; [exact Hvalid|]. congruence.
  Qed.

  Lemma recovery_shares_reconstruct s shares :
    List.NoDup validators ->
    mcp_quorum_size validators <= length (recovery_shares s shares) ->
    reconstruct_key s (recovery_shares s shares) = Some (slot_key s).
  Proof.
    intros Hvalidators Hcount. apply reconstruct_key_correct.
    { apply recovery_shares_distinct. exact Hvalidators. }
    { exact Hcount. }
    apply Forall_forall. intros [v share] Hin. simpl.
    apply recovery_shares_source in Hin. tauto.
  Qed.

  (** Sufficient verified chunks for a valid committed codeword cannot make
      one receiver output bottom while another outputs that codeword. *)
  Lemma recover_entry_committed s key chunks entry root ciphertext :
    List.NoDup validators ->
    entry_slot entry = s -> entry_root entry = Some root ->
    mcp_fallback_qc_size validators <=
      length (recovery_symbols s (entry_proposer entry) root chunks) ->
    commit_codeword (map (fun v => (v, encode ciphertext v)) validators) = root ->
    recover_entry s key chunks entry =
      Some (recover_plaintext s (entry_proposer entry) key ciphertext).
  Proof.
    intros Hvalidators Hslot Hroot Hcount Hcommitted.
    unfold recover_entry. rewrite bool_decide_true; [|exact Hslot].
    rewrite Hroot, bool_decide_true; [|exact Hcount].
    rewrite (recovery_symbols_decode s (entry_proposer entry) chunks ciphertext
      Hvalidators Hcount Hcommitted).
    rewrite bool_decide_true; [reflexivity|exact Hcommitted].
  Qed.

  Lemma recover_entry_sufficient s key chunks entry result root :
    entry_root entry = Some root ->
    recover_entry s key chunks entry = Some result ->
    entry_slot entry = s /\ mcp_fallback_qc_size validators <=
      length (recovery_symbols s (entry_proposer entry) root chunks).
  Proof.
    intros Hroot. unfold recover_entry.
    case_bool_decide; [|discriminate]. rewrite Hroot.
    case_bool_decide; [auto|discriminate].
  Qed.

  Lemma recover_entry_consistent s key chunks chunks' entry result result' :
    List.NoDup validators ->
    recover_entry s key chunks entry = Some result ->
    recover_entry s key chunks' entry = Some result' -> result = result'.
  Proof.
    intros Hvalidators Hleft Hright.
    unfold recover_entry in Hleft, Hright.
    case_bool_decide as Hslot; [|discriminate].
    destruct (entry_root entry) as [root|] eqn:Hroot.
    2: { congruence. }
    case_bool_decide as Hcount'; [|discriminate].
    case_bool_decide as Hcount; [|discriminate].
    destruct (decode (recovery_symbols s (entry_proposer entry) root chunks))
      as [ciphertext|] eqn:Hdecode.
    { case_bool_decide as Hcommitted.
      { rewrite (recovery_symbols_decode s (entry_proposer entry) chunks' ciphertext
          Hvalidators Hcount' Hcommitted) in Hright.
        rewrite bool_decide_true in Hright; [congruence|exact Hcommitted]. }
      destruct (decode (recovery_symbols s (entry_proposer entry) root chunks'))
        as [other|] eqn:Hdecode'; [|congruence].
      case_bool_decide as Hother; [|congruence].
      pose proof (recovery_symbols_decode s (entry_proposer entry) chunks other
        Hvalidators Hcount Hother) as Heq.
      assert (ciphertext = other) by congruence. subst other. contradiction. }
    destruct (decode (recovery_symbols s (entry_proposer entry) root chunks'))
      as [other|] eqn:Hdecode'; [|congruence].
    case_bool_decide as Hother; [|congruence].
    pose proof (recovery_symbols_decode s (entry_proposer entry) chunks other
      Hvalidators Hcount Hother). congruence.
  Qed.

  Lemma recover_entries_consistent s key chunks chunks' entries proposers left right :
    List.NoDup validators ->
    recover_entries s key chunks entries proposers = Some left ->
    recover_entries s key chunks' entries proposers = Some right -> left = right.
  Proof.
    intro Hvalidators. revert left right.
    induction proposers as [|proposer rest IH]; intros left right; simpl.
    { congruence. }
    destruct (find (fun entry => bool_decide (entry_proposer entry = proposer))
      entries) as [entry|]; [|discriminate].
    destruct (recover_entry s key chunks entry) as [result|] eqn:Hresult;
      [|discriminate].
    destruct (recover_entries s key chunks entries rest) as [tail|] eqn:Htail;
      [|discriminate].
    destruct (recover_entry s key chunks' entry) as [result'|] eqn:Hresult';
      [|discriminate].
    destruct (recover_entries s key chunks' entries rest) as [tail'|] eqn:Htail';
      [|discriminate].
    intros Hleft Hright. inversion Hleft; inversion Hright; subst left right.
    f_equal.
    { f_equal. eapply recover_entry_consistent; eauto. }
    apply IH; reflexivity.
  Qed.

  (** Agreement is derived from primitive binding/correctness, not assumed
      for the recovery construction. The caches and share subsets may differ. *)
  Theorem try_recover_consistent s entries chunks chunks' shares shares' left right :
    try_recover s entries chunks shares = Some left ->
    try_recover s entries chunks' shares' = Some right -> left = right.
  Proof.
    intros Hleft Hright.
    pose proof (try_recover_slot s entries chunks shares Hleft) as Hslot.
    pose proof (try_recover_slot s entries chunks' shares' Hright) as Hslot'.
    destruct (try_recover_key_material s entries chunks shares Hleft)
      as [Hvalidators [_ [Hcount [key [Hkey Hentries]]]]].
    destruct (try_recover_key_material s entries chunks' shares' Hright)
      as [_ [_ [Hcount' [key' [Hkey' Hentries']]]]].
    rewrite (recovery_shares_reconstruct s shares Hvalidators Hcount) in Hkey.
    rewrite (recovery_shares_reconstruct s shares' Hvalidators Hcount') in Hkey'.
    inversion Hkey; inversion Hkey'; subst key key'.
    assert (Hsame : pv_entries left = pv_entries right).
    { eapply recover_entries_consistent; eauto. }
    destruct left, right; simpl in *. subst. reflexivity.
  Qed.

  (** Readiness describes input bytes, not a consensus-progress premise.
      Every selected proposer has an entry and every positive entry has enough
      validated, distinct local symbols. Malformed coding resolves to bottom. *)
  Definition recovery_entries_ready
      (s : SlotT) (entries : list EntryT) (chunks : list ChunkT) : Prop :=
    forall proposer, In proposer (slot_proposers s) -> exists entry,
      find (fun e => bool_decide (entry_proposer e = proposer)) entries = Some entry /\
      entry_slot entry = s /\
      forall root, entry_root entry = Some root ->
        mcp_fallback_qc_size validators <=
          length (recovery_symbols s proposer root chunks).

  Lemma recover_entries_complete s key entries chunks proposers :
    (forall proposer, In proposer proposers -> exists entry,
      find (fun e => bool_decide (entry_proposer e = proposer)) entries = Some entry /\
      entry_slot entry = s /\
      forall root, entry_root entry = Some root ->
        mcp_fallback_qc_size validators <=
          length (recovery_symbols s proposer root chunks)) ->
    exists result, recover_entries s key chunks entries proposers = Some result.
  Proof.
    induction proposers as [|proposer rest IH]; intro Hready; simpl.
    { eexists. reflexivity. }
    destruct (Hready proposer (or_introl eq_refl))
      as [entry [Hfind [Hslot Hchunks]]].
    destruct IH as [tail Htail].
    { intros other Hin. apply Hready. right. exact Hin. }
    rewrite Hfind, Htail.
    pose proof Hfind as Hidentity. apply find_some in Hidentity.
    destruct Hidentity as [_ Hidentity]. apply bool_decide_eq_true in Hidentity.
    unfold recover_entry. rewrite bool_decide_true; [|exact Hslot].
    destruct (entry_root entry) as [root|] eqn:Hroot.
    { rewrite bool_decide_true.
      2: { rewrite Hidentity. apply Hchunks. reflexivity. }
      destruct (decode (recovery_symbols s (entry_proposer entry) root chunks))
        as [ciphertext|].
      { case_bool_decide; eexists; reflexivity. }
      eexists. reflexivity. }
    eexists. reflexivity.
  Qed.

  Theorem try_recover_complete s entries chunks shares :
    List.NoDup validators -> List.NoDup (slot_proposers s) ->
    mcp_quorum_size validators <= length (recovery_shares s shares) ->
    recovery_entries_ready s entries chunks ->
    exists vector, try_recover s entries chunks shares = Some vector.
  Proof.
    intros Hvalidators Hproposers Hshares Hentries.
    unfold try_recover. rewrite bool_decide_true; [|tauto].
    rewrite (recovery_shares_reconstruct s shares Hvalidators Hshares).
    destruct (recover_entries_complete (slot_key s) entries chunks
      (slot_proposers s) Hentries)
      as [result Hresult]. rewrite Hresult. eexists. reflexivity.
  Qed.

  Lemma recover_entries_lookup s key chunks entries proposers recovered proposer :
    recover_entries s key chunks entries proposers = Some recovered ->
    In proposer proposers -> exists entry result,
      find (fun e => bool_decide (entry_proposer e = proposer)) entries = Some entry /\
      recover_entry s key chunks entry = Some result /\ In (proposer, result) recovered.
  Proof.
    revert recovered. induction proposers as [|head rest IH]; intros recovered;
      simpl; [tauto|].
    destruct (find (fun e => bool_decide (entry_proposer e = head)) entries)
      as [entry|] eqn:Hfind; [|discriminate].
    destruct (recover_entry s key chunks entry) as [result|] eqn:Hentry;
      [|discriminate].
    destruct (recover_entries s key chunks entries rest) as [tail|] eqn:Htail;
      [|discriminate].
    intros Hresult Hin. inversion Hresult; subst recovered.
    destruct Hin as [<-|Hin].
    { exists entry, result. repeat split; auto. left. reflexivity. }
    destruct (IH tail eq_refl Hin) as [other [value [Hother [Hvalue Hmember]]]].
    exists other, value. repeat split; auto. right. exact Hmember.
  Qed.

  (** Correct primitive decryption/parsing of a committed ciphertext forces
      its actual plaintext into a successful vector. Merely returning a
      well-formed all-bottom vector cannot satisfy this theorem. The equations
      are the usual correctness premises for the encryption/serialization
      primitives, not an assumed property of [try_recover]. *)
  Theorem try_recover_plaintext
      s entries chunks shares vector proposer entry root ciphertext plaintext proposal signature :
    try_recover s entries chunks shares = Some vector ->
    In proposer (slot_proposers s) ->
    find (fun e => bool_decide (entry_proposer e = proposer)) entries = Some entry ->
    entry_root entry = Some root ->
    commit_codeword (map (fun v => (v, encode ciphertext v)) validators) = root ->
    ciphertext_context ciphertext = Some (s, proposer) ->
    decrypt (slot_key s) ciphertext = Some plaintext ->
    parse_proposal plaintext = Some (proposal, signature) ->
    proposal_slot proposal = s -> proposal_proposer proposal = proposer ->
    valid_payload_signature proposal signature = true ->
    In (proposer, Some proposal) (pv_entries vector).
  Proof.
    intros Hrecover Hproposer Hfind Hroot Hcommit Hcontext Hdecrypt Hparse
      Hslot Howner Hsignature.
    destruct (try_recover_key_material s entries chunks shares Hrecover)
      as [Hvalidators [_ [Hcount [key [Hkey Hentries]]]]].
    rewrite (recovery_shares_reconstruct s shares Hvalidators Hcount) in Hkey.
    inversion Hkey; subst key.
    destruct (recover_entries_lookup s (slot_key s) chunks entries
      (slot_proposers s) proposer Hentries Hproposer)
      as [selected [result [Hselected [Hresult Hin]]]].
    assert (selected = entry) by congruence. subst selected.
    pose proof (recover_entry_sufficient s (slot_key s) chunks entry Hroot Hresult)
      as [Hentry_slot Hchunks].
    pose proof Hfind as Hidentity. apply find_some in Hidentity.
    destruct Hidentity as [_ Hidentity]. apply bool_decide_eq_true in Hidentity.
    rewrite (recover_entry_committed (slot_key s) chunks entry ciphertext
      Hvalidators Hentry_slot Hroot Hchunks Hcommit) in Hresult.
    rewrite Hidentity in Hresult. unfold recover_plaintext in Hresult.
    rewrite Hcontext, bool_decide_true in Hresult; [|auto].
    rewrite Hdecrypt, Hparse, bool_decide_true, Hsignature in Hresult; [|auto].
    simpl in Hresult. inversion Hresult; subst result. exact Hin.
  Qed.
  (** Filtering supplied shares preserves every registered owner for whom a
      verified share is present. Duplicate copies do not affect this fact. *)
  Lemma recovery_shares_has_owner s shares v share :
    In v validators -> In (v, share) shares -> valid_share s v share = true ->
    In v (map fst (recovery_shares s shares)).
  Proof.
    intros Hregistered Hin Hvalid. unfold recovery_shares.
    destruct (find (fun item => bool_decide (fst item = v) &&
      valid_share s v (snd item)) shares) as [selected|] eqn:Hfind.
    { pose proof Hfind as Hselected. apply find_some in Hselected.
      destruct Hselected as [_ Hselected].
      apply Bool.andb_true_iff in Hselected as [Howner _].
      apply bool_decide_eq_true in Howner.
      apply in_map_iff. exists selected. split; [exact Howner|].
      apply in_flat_map. exists v. split; [exact Hregistered|].
      rewrite Hfind. left. reflexivity. }
    pose proof (find_none _ _ Hfind (v, share) Hin) as Hmissing.
    simpl in Hmissing. rewrite bool_decide_true, Hvalid in Hmissing;
      [discriminate|reflexivity].
  Qed.

  Lemma recovery_shares_preserves_quorum s shares :
    List.NoDup (map fst shares) ->
    (forall v share, In (v, share) shares ->
      In v validators /\ valid_share s v share = true) ->
    length shares <= length (recovery_shares s shares).
  Proof.
    intros Hdistinct Hvalid.
    rewrite <- (map_length (@fst Validator Share) shares),
      <- (map_length (@fst Validator Share) (recovery_shares s shares)).
    apply NoDup_incl_length; [exact Hdistinct|].
    intros v Hin. apply in_map_iff in Hin.
    destruct Hin as [[owner share] [Howner Hin]]. simpl in Howner. subst owner.
    destruct (Hvalid v share Hin) as [Hregistered Hshare].
    eapply recovery_shares_has_owner; eauto.
  Qed.

  Lemma recovery_symbols_has_owner s proposer root chunks v chunk :
    In v validators -> In chunk chunks ->
    chunk_message_recipient chunk = v ->
    chunk_header_slot (chunk_message_header chunk) = s ->
    chunk_header_proposer (chunk_message_header chunk) = proposer ->
    chunk_header_root (chunk_message_header chunk) = root ->
    valid_chunk chunk = true ->
    In v (map fst (recovery_symbols s proposer root chunks)).
  Proof.
    intros Hregistered Hin Hrecipient Hslot Hproposer Hroot Hvalid.
    unfold recovery_symbols.
    destruct (find (fun candidate =>
      bool_decide (chunk_message_recipient candidate = v /\
        chunk_header_slot (chunk_message_header candidate) = s /\
        chunk_header_proposer (chunk_message_header candidate) = proposer /\
        chunk_header_root (chunk_message_header candidate) = root) &&
      valid_chunk candidate) chunks) as [selected|] eqn:Hfind.
    { apply in_map_iff. exists (v, chunk_message_chunk selected).
      split; [reflexivity|]. apply in_flat_map.
      exists v. split; [exact Hregistered|]. rewrite Hfind. left. reflexivity. }
    pose proof (find_none _ _ Hfind chunk Hin) as Hmissing.
    cbn beta in Hmissing.
    rewrite bool_decide_true, Hvalid in Hmissing; [discriminate|auto].
  Qed.

  (** The handler's chunk-quorum test counts registered indices in its
      validated cache. Recovery selects one verified symbol at each such
      index, so the two counts agree on having enough data. *)
  Lemma recovery_symbols_protocol_quorum s entry root chunks :
    List.NoDup validators -> forallb valid_chunk chunks = true ->
    entry_slot entry = s -> entry_root entry = Some root ->
    entry_chunk_quorum_reached validators entry chunks = true ->
    mcp_fallback_qc_size validators <=
      length (recovery_symbols s (entry_proposer entry) root chunks).
  Proof.
    intros Hvalidators Hvalid Hslot Hroot Hquorum.
    unfold entry_chunk_quorum_reached in Hquorum. rewrite Hroot in Hquorum.
    apply bool_decide_eq_true in Hquorum.
    eapply PeanoNat.Nat.le_trans; [exact Hquorum|].
    rewrite <- (map_length (@fst Validator Chunk)
      (recovery_symbols s (entry_proposer entry) root chunks)).
    apply NoDup_incl_length.
    { apply NoDup_filter. exact Hvalidators. }
    intros v Hin. apply filter_In in Hin as [Hregistered Hexists].
    apply existsb_exists in Hexists as [chunk [Hin Hmatches]].
    unfold chunk_matches_entry_for_recipient in Hmatches.
    rewrite Hroot in Hmatches. apply bool_decide_eq_true in Hmatches.
    destruct Hmatches as [Hrecipient [Hchunk_slot [Hproposer Hchunk_root]]].
    eapply recovery_symbols_has_owner; eauto.
    { congruence. }
    { eapply forallb_forall in Hvalid; eauto. }
  Qed.

  Lemma recovery_entries_protocol_ready s entries chunks :
    List.NoDup validators -> forallb valid_chunk chunks = true ->
    map entry_proposer entries = slot_proposers s ->
    Forall (fun entry => entry_slot entry = s) entries ->
    entries_chunk_quorums_reached validators entries chunks = true ->
    recovery_entries_ready s entries chunks.
  Proof.
    intros Hvalidators Hvalid Hcover Hslots Hquorums proposer Hproposer.
    rewrite <- Hcover in Hproposer. apply in_map_iff in Hproposer.
    destruct Hproposer as [witness [Hidentity Hin]].
    destruct (find (fun entry => bool_decide (entry_proposer entry = proposer))
      entries) as [entry|] eqn:Hfind.
    { pose proof Hfind as Hselected. apply find_some in Hselected.
      destruct Hselected as [Hentry Howner]. apply bool_decide_eq_true in Howner.
      exists entry. split; [reflexivity|].
      apply Forall_forall with (x:=entry) in Hslots; [|exact Hentry].
      split; [exact Hslots|]. intros root Hroot. rewrite <- Howner.
      eapply recovery_symbols_protocol_quorum; eauto.
      unfold entries_chunk_quorums_reached in Hquorums.
      eapply forallb_forall in Hquorums; eauto. }
    pose proof (find_none _ _ Hfind witness Hin) as Hmissing.
    cbn beta in Hmissing.
    rewrite bool_decide_true in Hmissing; [discriminate|exact Hidentity].
  Qed.

  (** Completeness at the handler boundary. Its premises describe actual
      supplied bytes and the certified entry list, not a promised future
      recovery event. The protocol proofs must supply these facts from their
      cache, certificate, and honest-vote invariants. *)
  Theorem try_recover_protocol_inputs_complete s entries chunks shares :
    List.NoDup validators -> List.NoDup (slot_proposers s) ->
    forallb valid_chunk chunks = true ->
    map entry_proposer entries = slot_proposers s ->
    Forall (fun entry => entry_slot entry = s) entries ->
    entries_chunk_quorums_reached validators entries chunks = true ->
    List.NoDup (map fst shares) ->
    (forall v share, In (v, share) shares ->
      In v validators /\ valid_share s v share = true) ->
    mcp_quorum_size validators <= length shares ->
    exists vector, try_recover s entries chunks shares = Some vector.
  Proof.
    intros Hvalidators Hproposers Hchunks Hcover Hslots Hquorums
      Hdistinct Hshares Hcount.
    apply try_recover_complete; [exact Hvalidators|exact Hproposers| |].
    { eapply PeanoNat.Nat.le_trans; [exact Hcount|].
      apply recovery_shares_preserves_quorum; assumption. }
    apply recovery_entries_protocol_ready; assumption.
  Qed.
End LocalRecovery.
