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
