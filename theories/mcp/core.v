(**
  Core data model for the Multiple Concurrent Proposers problem.

  This file contains the paper-level objects that are independent of any
  concrete network handler: slots, proposals, proposal vectors, logs, and log
  consistency.  The definitions follow the MCP problem statement in the
  Cadence paper sources: a log is an ordered list of proposal vectors, and logs
  are safe when any two correct validators' logs agree on their common prefix.

  The protocol model is in [mcp_protocol.v].  The public safety and liveness
  statements are in [mcp_theorem_statements.v].
*)

From Stdlib Require Import Arith Bool List Lia.
From stdpp Require Import base decidable numbers.

Import ListNotations.

Set Implicit Arguments.
Set Default Goal Selector "!".

Definition eq_dec_of_decision {A : Type} `{!EqDecision A}
    (x y : A) : {x = y} + {x <> y} :=
  decide (x = y).

Fixpoint list_eq_dec_of_decision {A : Type} `{!EqDecision A}
    (xs ys : list A) : {xs = ys} + {xs <> ys}.
Proof.
  decide equality.
  apply eq_dec_of_decision.
Defined.

Section McpCore.
  Context {Validator Payload : Type}.
  Context `{!EqDecision Validator}.
  Context `{!EqDecision Payload}.

  Record Slot : Type := {
    (* Positive slot number in the paper.  The model uses [nat] and states
       positivity as a well-formedness predicate. *)
    slot_number : nat;
    (* Public global-time deadline of the slot. *)
    slot_deadline : nat;
    (* Validators allowed to contribute proposals for this slot. *)
    slot_proposers : list Validator;
  }.

  #[global] Instance slot_eq_decision : EqDecision Slot.
  Proof.
    intros x y.
    unfold Decision.
    decide equality;
      first [ apply list_eq_dec_of_decision | apply eq_dec_of_decision ].
  Defined.

  Record Proposal : Type := {
    (* Slot to which this proposal belongs. *)
    proposal_slot : Slot;
    (* Proposer identity.  A well-formed proposal requires this validator to
       appear in [slot_proposers proposal_slot]. *)
    proposal_proposer : Validator;
    (* Application payload, e.g. transactions.  Consensus treats it opaquely. *)
    proposal_payload : Payload;
  }.

  #[global] Instance proposal_eq_decision : EqDecision Proposal.
  Proof.
    intros x y.
    unfold Decision.
    decide equality;
      first [ apply list_eq_dec_of_decision | apply eq_dec_of_decision ].
  Defined.

  Record ProposalVector : Type := {
    (* Slot decided by this vector. *)
    pv_slot : Slot;
    (* One entry per proposer, represented as an association list.  [None]
       corresponds to the paper's bottom value. *)
    pv_entries : list (Validator * option Proposal);
  }.

  #[global] Instance proposal_vector_eq_decision :
    EqDecision ProposalVector.
  Proof.
    intros x y.
    unfold Decision.
    decide equality;
      first [ apply list_eq_dec_of_decision | apply eq_dec_of_decision ].
  Defined.

  Definition McpLog : Type := list ProposalVector.

  Definition slot_start (Delta : nat) (s : Slot) : nat :=
    slot_deadline s - Delta.

  Definition proposal_for_slot_and_proposer
      (s : Slot) (p : Validator) (proposal : Proposal) : Prop :=
    proposal_slot proposal = s /\
    proposal_proposer proposal = p /\
    In p (slot_proposers s).

  Definition proposal_vector_entry_wf
      (pv : ProposalVector) (entry : Validator * option Proposal) : Prop :=
    let '(p, maybe_proposal) := entry in
    In p (slot_proposers (pv_slot pv)) /\
    match maybe_proposal with
    | Some proposal =>
        proposal_for_slot_and_proposer (pv_slot pv) p proposal
    | None => True
    end.

  Definition proposal_vector_wf (pv : ProposalVector) : Prop :=
    List.NoDup (List.map fst (pv_entries pv)) /\
    (forall entry,
      In entry (pv_entries pv) ->
      proposal_vector_entry_wf pv entry) /\
    (forall p,
      In p (slot_proposers (pv_slot pv)) ->
      exists maybe_proposal,
        In (p, maybe_proposal) (pv_entries pv)).

  Fixpoint strictly_increasing_slot_numbers_from
      (previous : nat) (log : McpLog) : Prop :=
    match log with
    | [] => True
    | pv :: rest =>
        previous < slot_number (pv_slot pv) /\
        proposal_vector_wf pv /\
        strictly_increasing_slot_numbers_from
          (slot_number (pv_slot pv)) rest
    end.

  Definition log_wf (log : McpLog) : Prop :=
    strictly_increasing_slot_numbers_from 0 log.

  Fixpoint logs_consistent (left right : McpLog) : Prop :=
    match left, right with
    | [], _ => True
    | _, [] => True
    | pv_left :: left', pv_right :: right' =>
        pv_left = pv_right /\ logs_consistent left' right'
    end.

  Fixpoint log_contains_slot
      (slot_no : nat) (log : McpLog) : Prop :=
    match log with
    | [] => False
    | pv :: rest =>
        slot_number (pv_slot pv) = slot_no \/
        log_contains_slot slot_no rest
    end.

  Fixpoint log_contains_vector
      (pv : ProposalVector) (log : McpLog) : Prop :=
    match log with
    | [] => False
    | pv' :: rest => pv' = pv \/ log_contains_vector pv rest
    end.
End McpCore.

Arguments Slot _ : clear implicits.
Arguments Proposal _ _ : clear implicits.
Arguments ProposalVector _ _ : clear implicits.
Arguments McpLog _ _ : clear implicits.
