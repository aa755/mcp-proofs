(**
  Aggregate import for the MCP/Cadence formalization.

  The intended reading order is [core], [core_proofs], [mcp_protocol],
  [mcp_protocol_proofs], [mcp_safety_proofs], then
  [mcp_theorem_statements].  Liveness proof files will be added after the
  protocol model and public theorem surface have stabilized.
*)

Set Default Goal Selector "!".

Require Import monad.proofs.consensus.mcp.core.
Require Import monad.proofs.consensus.mcp.core_proofs.
Require Import monad.proofs.consensus.mcp.mcp_protocol.
Require Import monad.proofs.consensus.mcp.mcp_protocol_proofs.
Require Import monad.proofs.consensus.mcp.mcp_safety_proofs.
Require Import monad.proofs.consensus.mcp.mcp_theorem_statements.
