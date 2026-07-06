(**
  Aggregate import for the MCP/Cadence formalization.

  The intended reading order is [core], [core_proofs], [mcp_protocol],
  [mcp_protocol_proofs], [mcp_pending_proofs], [mcp_safety_proofs],
  [mcp_theorem_statements], [mcp_conductor_protocol],
  [mcp_conductor_protocol_proofs],
  [mcp_conductor_theorem_statements],
  [mcp_conductor_theorem_proofs],
  [mcp_conductor_acs_protocol],
  [mcp_conductor_acs_theorem_statements],
  [mcp_conductor_acs_theorem_proofs],
  [mcp_conductor_interface], [mcp_conductor_acs_timed_open],
  [mcp_counterexample_audit], [mcp_paper_correspondence],
  [mcp_parametricity],
  [mcp_parametric_theorem_statements], [mcp_public_safety_proofs],
  [mcp_liveness_proofs], then [mcp_parametric_public_safety_proofs].
*)

Set Default Goal Selector "!".

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.core_proofs.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_pending_proofs.
Require Import monad.proofs.consensus.mcp.mcp_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_conductor_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_conductor_theorem_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_protocol.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_theorem_proofs.
Require Import monad.proofs.consensus.mcp.mcp_conductor_interface.
Require Import monad.proofs.consensus.mcp.mcp_conductor_acs_timed_open.
Require Import monad.proofs.consensus.mcp.mcp_counterexample_audit.
Require Import monad.proofs.consensus.mcp.mcp_paper_correspondence.
Require Import monad.proofs.consensus.mcp.mcp_parametricity.
Require Import monad.proofs.consensus.mcp.mcp_parametric_theorem_statements.
Require Import monad.proofs.consensus.mcp.mcp_public_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_liveness_proofs.
Require Import monad.proofs.consensus.mcp.mcp_parametric_public_safety_proofs.
