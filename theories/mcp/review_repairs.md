# Causal-share review repairs

This note maps the September review to executable definitions and proof
boundaries. It is not a claim of a computational cryptographic refinement.

## Fallback construction

`mcp_fallback_decode.v` implements registered-index chunk deduplication, distinct
positive-voter counting, decoding, re-encoding/root checking, and exact
slot/proposer header lookup. `fallback_decode_missing_header` rules out a
positive result based only on another proposer's header for the same root.
`fallback_decode_source` and `fallback_decode_authentic` derive signature
provenance; the caller does not assume it.

The protocol passes its actual input chunk cache to the re-encoding hooks.
The concrete instance re-runs the same decoder and encodes that ciphertext.
`fallback_decode_reencoded_valid` proves validity of the emitted assigned chunk
from this successful decode and `encoded_chunks_valid`. The latter is a
primitive correctness contract for a codeword and its Merkle openings, not an
inverse for every signed root. It preserves an already accepted header, so it
does not require accepting an unscheduled proposer or an unauthorized header.
Its total-function default is unreachable after
a successful fallback-positive decode.

`mcp_cadence_decoded_proofs.v` instantiates the composed safety and liveness
proofs with these executable functions. The older decoder-source,
decoder-authentication, and re-encoding fields remain only internal proof
adapter obligations, discharged by this instance. The network, clock, and
finalization/log conclusions are unchanged.

## Validation and signatures

`cadence_invalid_fallback_preserves_receive_state` proves that rejected fallback
evidence leaves every slot's receive state unchanged. This permits accepting a
later valid copy from the same registered sender. It does not assert equality
of the entire association-list representation: buffering can materialize a
previously absent default slot.

`SignProposalPlaintextPayload` is distinct from `SignProposalRootPayload`.
`plaintext_signature_is_not_root_signature` uses primitive signature binding to
exclude cross-purpose reuse. This is a domain-separation result, not a Rocq
implementation of plaintext parsing or a proof of the encryption scheme.

MVBA decisions in the concrete instance have unit callback tokens. External
validity is the executable meta-block validity check; the distributed MVBA
contract supplies authenticated local callbacks, proposal provenance, agreement,
and termination. No transferable MVBA certificate is claimed. Strongest-evidence
selection is the honest constructor's policy, not a verifier's assertion about
omitted local knowledge.

## Hiding and remaining boundaries

`mcp_cadence_share_exposure_proofs.v` proves symbolic exposure implies one
prefix-fixed vector across all admissible continuations, including raw packet
fields, Byzantine persistent memory, and finite threshold deduction. It does
not prove computational security of arbitrary programs operating on concrete
share bytes.

The revised LaTeX simulation instead counts direct honest releases and states a
joint, concurrent threshold IB-KEM partial-extraction game. It includes real
plaintext validation, public-context checks, Merkle extraction bad events, and
one shared-oracle simulator across slots. The concrete pairing construction's
reduction to that primitive game and a computational refinement of the symbolic
Rocq model are not mechanized or supplied as completed reductions.

The paper now includes the post-MVBA share-bearing commit round in its main
figure/text. Delivery and handler-delay bounds remain environment assumptions;
these results do not prove bounded-byte traffic or resistance to resource
exhaustion from forwarding a large recovery cache.

## Checking

Incremental checks use the workspace's Emacs/Proof General interface. The
aggregate check, from the workspace root, is:

```sh
dune build monad/monadproofs/proofs/consensus/mcp/all.vo
```

The concrete instance ends with fully qualified `Print Assumptions` commands for
both instantiated theorems. A source bundle must include the timed semantics and
all imported MCP files, not only the theorem names quoted in the PDF. It still
requires the workspace's Rocq/stdpp/lens dependencies; it is not a standalone
toolchain distribution.
