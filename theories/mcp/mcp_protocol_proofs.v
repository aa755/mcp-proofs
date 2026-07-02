(**
  Local proof facts about the executable MCP/Cadence handlers.

  This file starts with the log-flushing code because that is the first
  protocol-level ingredient needed for safety: a handler may reveal additional
  completed proposal vectors, but it must not rewrite an already emitted log
  prefix.
*)

From Stdlib Require Import Arith List Lia.
From stdpp Require Import base.
Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.core_proofs.
Require Import monad.proofs.consensus.mcp.mcp_protocol.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Section McpProtocolProofs.
  Context {Validator Payload : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.

  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let McpLogT : Type := McpLog Validator Payload.

  Lemma flush_completed_log_from_appends
      (fuel next_slot : nat)
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) :
    exists suffix,
      flush_completed_log_from
        fuel next_slot completed skipped finalized log =
      log ++ suffix.
  Proof.
    revert next_slot log.
    induction fuel as [|fuel IH]; intros next_slot log; simpl.
    { exists [].
      rewrite List.app_nil_r.
      reflexivity. }
    destruct (slot_number_resolved next_slot completed skipped) eqn:Hresolved.
    { destruct (slot_number_skipped next_slot skipped) eqn:Hskipped.
      { apply IH. }
      destruct (finalized_vector_for_slot next_slot finalized) as [pv|]
        eqn:Hfinalized.
      { destruct (IH (S next_slot) (log ++ [pv])) as [suffix Hsuffix].
        exists (pv :: suffix).
        rewrite Hsuffix.
        rewrite <- List.app_assoc.
        reflexivity. }
      apply IH. }
    exists [].
    rewrite List.app_nil_r.
    reflexivity.
  Qed.

  Lemma flush_completed_log_from_extends
      (fuel next_slot : nat)
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) :
    log_extends log
      (flush_completed_log_from
         fuel next_slot completed skipped finalized log).
  Proof.
    destruct (flush_completed_log_from_appends
                fuel next_slot completed skipped finalized log)
      as [suffix Hflush].
    rewrite Hflush.
    apply log_extends_app_right.
  Qed.

  Lemma flush_completed_log_extends
      (completed skipped : list nat)
      (finalized : list ProposalVectorT)
      (log : McpLogT) :
    log_extends log
      (flush_completed_log completed skipped finalized log).
  Proof.
    unfold flush_completed_log.
    apply flush_completed_log_from_extends.
  Qed.
End McpProtocolProofs.

Section McpLocalStateProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.

  Let SlotT : Type := Slot Validator.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig.

  Lemma mark_completed_log_extends
      (slot_no : nat) (st : McpLocalStateT) :
    log_extends (mls_log st) (mls_log (mark_completed slot_no st)).
  Proof.
    unfold mark_completed.
    simpl.
    apply flush_completed_log_extends.
  Qed.

  Lemma mark_skipped_many_log_extends
      (slot_nos : list nat) (st : McpLocalStateT) :
    log_extends (mls_log st) (mls_log (mark_skipped_many slot_nos st)).
  Proof.
    unfold mark_skipped_many.
    simpl.
    apply flush_completed_log_extends.
  Qed.

  Lemma add_open_slot_preserves_log
      (s : SlotT) (st : McpLocalStateT) :
    mls_log (add_open_slot s st) = mls_log st.
  Proof.
    unfold add_open_slot.
    destruct (slot_opened s st); reflexivity.
  Qed.

  Lemma open_slot_and_skip_lower_log_extends
      (s : SlotT) (st : McpLocalStateT) :
    log_extends
      (mls_log st)
      (mls_log (open_slot_and_skip_lower s st)).
  Proof.
    unfold open_slot_and_skip_lower.
    pose proof
      (mark_skipped_many_log_extends
         (implicit_skipped_numbers
            s
            (mls_open_slots (add_open_slot s st))
            (mls_completed_slots (add_open_slot s st)))
         (add_open_slot s st)) as Hextends.
    rewrite add_open_slot_preserves_log in Hextends.
    exact Hextends.
  Qed.
End McpLocalStateProofs.

Section McpCommitOutputProofs.
  Context {Validator Payload Root Chunk MerkleProof Share Sig : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.

  Let SlotT : Type := Slot Validator.
  Let EntryT : Type := @Entry Validator Root.
  Let ProposalVectorT : Type := ProposalVector Validator Payload.
  Let MetaBlockT : Type := @MetaBlock Validator Root Sig.
  Let McpLocalStateT : Type :=
    @McpLocalState Validator Payload Root Chunk MerkleProof Share Sig.

  Variable recover_proposals :
    SlotT -> list EntryT -> ProposalVectorT.

  Lemma emit_commit_outputs_log_extends
      (s : SlotT) (mb : MetaBlockT) (st : McpLocalStateT) :
    log_extends
      (mls_log st)
      (mls_log
         (snd
            (@emit_commit_outputs
               Validator Payload Root Chunk MerkleProof Share Sig
               recover_proposals s mb st))).
  Proof.
    unfold emit_commit_outputs.
    simpl.
    apply flush_completed_log_extends.
  Qed.
End McpCommitOutputProofs.
