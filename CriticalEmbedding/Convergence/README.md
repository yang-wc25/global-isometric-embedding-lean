# Window 9: convergence

This packet belongs to `CriticalEmbedding/Convergence/`. It checks the fixed
manuscript at commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX lines
3292–3718, with its actual reference and finite-correction dependencies.

**Phase 1; the public interfaces and DAG are not frozen. Theorem 1 is not proved.**
The executable files in `Checks/` are isolated interface and scalar/control
checks. The public `CriticalEmbedding.lean` does not import them. No changes to
the Lake configuration, root DAG, public target, or another window's path belong
to this packet.

Fifteen public scalar, finite-control and kernel declarations have actual
successful Lean and independent audit receipts. The exact upstream
same-series metric-limit, actual-map Gram identity and finite-exit declarations
also have successful compiled axiom checks. The same-kernel small-L¹ bound
at TeX 3424–3440 is now proved; see [KERNEL_PROOF.md](KERNEL_PROOF.md).
The material-chart and geometric applications remain open.

## Review order

1. [BLUEPRINT.md](BLUEPRINT.md) splits L01–L05 into a topologically ordered
   subgraph, with exact source locations and remaining obligations.
2. [INTERFACE_CANDIDATES.md](INTERFACE_CANDIDATES.md) identifies the same physical
   maps, original metric and native tensor transport in the proposed consumers.
3. [REUSE_AUDIT.md](REUSE_AUDIT.md) gives exact source declarations, revisions,
   license evidence and the limits of each reuse.
4. [PROOF_ANALYSIS.md](PROOF_ANALYSIS.md) checks the transfer, propagation, finite
   exit, common summable majorant and kernel construction.
5. [AUDIT.md](AUDIT.md) is the independent mathematical and Lean review.
6. [BUILD_RECEIPT.md](BUILD_RECEIPT.md) separates successful builds from unchecked
   obligations; the raw logs accompany the checks.

The concrete [HANDOFF.md](HANDOFF.md) records the same-map Foundations
consumer, the incoming-exponent boundary, and the requested freeze decisions.

The machine-readable [dependencies.json](dependencies.json) refines this
window only. It does not replace or freeze the coordinator's root DAG.

## First inputs still needed

Installation must provide one attained smooth physical reference for the
independently given metric, fixed scales, height reserve and finite coefficient
class (3333–3351; producer 2291–2306, 2351–2355, 2443–2504). Correction must
provide the *same* realized global displacement with both bounds 3365–3367,
uniformly on the standardized state class (producer 2597–2613, 3252–3288).
These are missing Lean certificates; the manuscript states the corresponding
mathematical estimates. This packet does not claim that their absence is a
counterexample to the paper.

Within convergence, the scalar uniform signed-kernel bound is proved in
`Checks/UniformMomentKernel.lean`. Material-chart smoothing and weighted
high-grade estimates still need formal proofs. The already proved
upstream series-limit theorem can be applied only after its concrete physical
increment and original-defect premises have been proved. Height separation of
that same limit remains an additional obligation.

The absolute dimension threshold and the final empty-manifold branch belong to
the endpoint. No connectedness, orientability, parallelization, target-coordinate
increase, or dimension threshold depending on the metric is introduced here.
