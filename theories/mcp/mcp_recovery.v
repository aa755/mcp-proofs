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
End LocalRecovery.
