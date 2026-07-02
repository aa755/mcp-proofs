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

  (**
    A single slot record is well formed when it has the positive slot number
    required by the paper and its proposer list really behaves like a set.
    Deadline spacing is a property of the whole slot schedule, not of one slot
    in isolation.
  *)
  Definition slot_wf (s : Slot) : Prop :=
    0 < slot_number s /\ List.NoDup (slot_proposers s).

  (**
    [slot_at n] is the canonical paper slot with number [n].  The paper has
    exactly one slot for each positive number; in Coq we represent that global
    read-only schedule by such a function, plus the well-formedness facts
    below.
  *)
  Definition slot_in_schedule
      (slot_at : nat -> Slot) (s : Slot) : Prop :=
    0 < slot_number s /\ slot_at (slot_number s) = s.

  Definition slot_schedule_numbers_match
      (slot_at : nat -> Slot) : Prop :=
    forall n,
      0 < n ->
      slot_number (slot_at n) = n.

  Definition slot_schedule_proposers_nodup
      (slot_at : nat -> Slot) : Prop :=
    forall n,
      0 < n ->
      List.NoDup (slot_proposers (slot_at n)).

  Definition slot_schedule_proposers_subset
      (validators : list Validator) (slot_at : nat -> Slot) : Prop :=
    forall n p,
      0 < n ->
      In p (slot_proposers (slot_at n)) ->
      In p validators.

  Definition slot_schedule_deadlines_monotone
      (slot_at : nat -> Slot) : Prop :=
    forall i j,
      0 < i ->
      i < j ->
      slot_deadline (slot_at i) <= slot_deadline (slot_at j).

  Definition slot_schedule_wf (slot_at : nat -> Slot) : Prop :=
    slot_schedule_numbers_match slot_at /\
    slot_schedule_proposers_nodup slot_at /\
    slot_schedule_deadlines_monotone slot_at.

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

  Fixpoint proposal_vector_lookup_entries
      (p : Validator) (entries : list (Validator * option Proposal))
      : option (option Proposal) :=
    match entries with
    | [] => None
    | (p', maybe_proposal) :: rest =>
        if bool_decide (p = p')
        then Some maybe_proposal
        else proposal_vector_lookup_entries p rest
    end.

  Definition proposal_vector_lookup
      (pv : ProposalVector) (p : Validator)
      : option (option Proposal) :=
    proposal_vector_lookup_entries p (pv_entries pv).

  (**
    Paper proposal vectors are mappings from slot proposers to proposals or
    bottom.  The Coq representation is an association list, so raw record
    equality would incorrectly make list order observable.  This predicate is
    the paper's equality notion: same slot, and the same value for every
    proposer of that slot.
  *)
  Definition proposal_vectors_identical
      (left right : ProposalVector) : Prop :=
    pv_slot left = pv_slot right /\
    forall p,
      In p (slot_proposers (pv_slot left)) ->
      proposal_vector_lookup left p = proposal_vector_lookup right p.

  Fixpoint logs_consistent (left right : McpLog) : Prop :=
    match left, right with
    | [], _ => True
    | _, [] => True
    | pv_left :: left', pv_right :: right' =>
        proposal_vectors_identical pv_left pv_right /\
        logs_consistent left' right'
    end.

  (**
    [later] extends [earlier] when it is consistent with [earlier] and has at
    least as many entries.  This is the paper's append-only local-log notion:
    a validator may append proposal vectors, but it may not later erase or
    rewrite an already observed prefix.
  *)
  Definition log_extends (earlier later : McpLog) : Prop :=
    logs_consistent earlier later /\ length earlier <= length later.

  Fixpoint log_contains_slot
      (slot_no : nat) (log : McpLog) : Prop :=
    match log with
    | [] => False
    | pv :: rest =>
        slot_number (pv_slot pv) = slot_no \/
        log_contains_slot slot_no rest
    end.

  (**
    Paper log membership is extensional: a proposal vector is present when the
    log contains the same slot-to-proposer mapping, not necessarily the same
    association-list record.  This matches [proposal_vectors_identical] and
    avoids making the executable representation's list order observable.
  *)
  Fixpoint log_contains_vector
      (pv : ProposalVector) (log : McpLog) : Prop :=
    match log with
    | [] => False
    | pv' :: rest =>
        proposal_vectors_identical pv pv' \/ log_contains_vector pv rest
    end.
End McpCore.

Arguments Slot _ : clear implicits.
Arguments Proposal _ _ : clear implicits.
Arguments ProposalVector _ _ : clear implicits.
Arguments McpLog _ _ : clear implicits.
