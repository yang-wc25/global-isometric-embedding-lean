# Window 2: reference immersion and separating height

**Continued isolated proofs. The complete reference construction and Theorem 1 are not proved.**
Only `CriticalEmbedding/Reference/` is changed. The public entry point, shared
definitions, Lake configuration and root DAG are unchanged. The coordinator's
`dag.json` still says `frozen: false`; the new leaves do not enter the public root.
The actual continuation, exact declarations, first open nodes and reproducible
commands are in [CONTINUATION.md](CONTINUATION.md). This adds proofs to the
already published phase-one packet without replacing its reuse inventory.

## Source and scope

- Fixed paper: `yang-wc25/global-isometric-embedding` at
  `60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
  `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`,
  blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`.
- Primary lines: 42–346. The pulse at 2043–2065, actual debit H5 at 2080–2095,
  order of choices at 2249–2287, and final height argument at 3688–3715 are
  explicit dependencies.
- Initial Lean baseline: `349ac48fa159f454cdab696d10c332cbfcc2e09e`.
  The checked main `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed` adds build status
  and the manifest; that manifest exactly matches this window's Lake resolution.
  Before publication, the complete newer main
  `7c99b985a69323ae05c52f1eee903bcb1fd18e6b` was synchronized and rebuilt:
  its Foundations and Convergence phase-one packets are preserved unchanged.
- The intended endpoint remains the original independent prescribed metric on
  every compact Hausdorff boundaryless smooth manifold, including empty,
  disconnected and nonorientable sources, with one absolute dimension threshold
  and the same smooth embedding in exactly `n*(n+1)/2` coordinates.

## Contents and status

| File | Purpose and evidence |
|---|---|
| [BLUEPRINT.md](BLUEPRINT.md) | Twenty-one intermediate nodes, precise TeX locations, outputs to other windows, and order of choices. |
| [LEAF_OBLIGATIONS.md](LEAF_OBLIGATIONS.md) | Seventy smaller obligations. Their mathematical proposed types, explicit type-design gaps and direct prerequisites are distinguished from elaborated Lean declarations. |
| [reference-dag.json](reference-dag.json) | Local machine-readable graph: 70 leaves, 159 prerequisite edges, checked for local directed cycles. Not the frozen shared graph. |
| [InterfaceDraft.lean](InterfaceDraft.lean) | Elaborated candidate types in `CriticalEmbedding.Reference.Draft`; definitions of obligations, with no existential construction asserted. |
| [COORDINATOR_HANDOFF.md](COORDINATOR_HANDOFF.md) | Concrete tensor, metric, height-distance and coordinate decisions aligned with the published Foundations and Convergence proposals. |
| [REUSE_AUDIT.md](REUSE_AUDIT.md), [REUSE_INTERFACES.md](REUSE_INTERFACES.md) | Exact upstream declarations, revisions, licenses, real upstream build evidence and adaptation boundaries. |
| [ReuseChecks.lean](ReuseChecks.lean) | Fourteen existing theorem checks and their actual transitive axiom output, plus the finite-components instance. |
| [Checks/Inventory.lean](Checks/Inventory.lean) | Isolated proof of the reference coordinate inventory for `n ≥ 7`. This is not a threshold for the whole paper. |
| [Checks/Estimates.lean](Checks/Estimates.lean) | Isolated proofs of the conditional height perturbation inequality, H2's scalar endpoint reserve, and the scalar graph-projection estimate. |
| [PROOF_ANALYSIS.md](PROOF_ANALYSIS.md), [AUDIT.md](AUDIT.md) | Proof calculations and independent review, with remaining mathematical and representation obligations. |
| [BUILD_REPORT.md](BUILD_REPORT.md), [logs](logs/) | Exact build commands, exit codes, axiom output, pinned manifest, and interrupted/failed attempts kept separate from successes. |
| [HeightCharts.lean](HeightCharts.lean), [HeightStability.lean](HeightStability.lean), [HeightPathControl.lean](HeightPathControl.lean) | Actual intrinsic component-height margins, strict residual budgets, derivative-to-path control, and preservation at the same physical limit. |
| [MetricReserve.lean](MetricReserve.lean) | Actual smooth Gram tensors, positive reserved metrics, uniform compact bounds, and scaling of a selected immersion to a strictly short one. |
| [GraphSeed.lean](GraphSeed.lean), [GraphEstimates.lean](GraphEstimates.lean) | One orthogonal Euclidean graph, its exact derivative and Gram identity, and finite-order reserves for the same map. |
| [Checks/ContinuationAxioms.lean](Checks/ContinuationAxioms.lean), [continuation-validation.json](continuation-validation.json) | Transitive axiom audit of all 75 new declarations: 65 theorems and 10 data constructions. |

## Substantive dependency decisions

1. Build the fixed C¹ horizontal map, one smooth approximation and its normal
   bundle `Eref` before selecting the slow debit. Construct the compact pulse
   interval on this fixed bundle. The universal H2 lemma can be proved at this
   point. Apply it to the particular H5 debit only after the finite data are
   selected; then form the actual graph and its normal splitting. This separates
   a lemma's proof from the later selection of its witness.
2. The first missing geometric adapter is the dimension-controlled matrix
   projection at TeX 81–93. Existing finite-parameter avoidance handles tangency
   and `2n+1`-dimensional secants. At dimension `2n`, use the explicit column
   elimination and equal-dimensional critical-image theorem; the set of all
   double-point parameters must not be declared null.
3. H2's local input must be smooth and symmetric; actual H5 supplies this.
   Its arbitrary upper accuracy bound is proved at the endpoint, not at every
   partial slot. The corrected scalar endpoint estimate is kernel checked.
4. The height contract explicitly requires positive distance between distinct
   points in one component. `HeightCharts` now derives this from the original
   prescribed metric, and `HeightPathControl` proves the derivative-to-distance
   comparison. Existence of the initial height in exactly `2n+1` coordinates is
   still a separate missing geometric construction.
5. Pointwise orthogonal transport preserves norm and scalar energy means even
   when it depends on the angle. It does not generally preserve the vector mean
   or commute with differentiating a profile. These are separate obligations.

## What the successful checks establish

The baseline `lake build`, candidate interface build, reusable theorem build
and four isolated mathematical checks all returned zero. Each of the fourteen
selected upstream theorems and four isolated declarations printed exactly
`[propext, Classical.choice, Quot.sound]`. The Reference Lean files contain no
proof placeholders or custom axioms. They are not imported by the public root.

There is still no proved declaration inhabiting `PrescribedMetricTarget`, so
there is no main-theorem axiom receipt. Formal injection in dimension `2n−1`,
the complete H1/H2 construction, its C¹ limit, and smooth bundle transport
remain substantial obligations. The continuation proofs and their limits are
reported separately below the original phase-one checks in `CONTINUATION.md`.

## Concrete coordinator review

Freeze the actual map/derivative/Gram and smooth tensor representations with
Foundations; the physical norm, bundle and component-distance interfaces;
the fixed-reference versus actual-H2-witness dependency split above; and the
G/C/Installation handoff for the full material–interval–angle family. The
proposed inputs do not assume an unproved geometric theorem as a typeclass.
After those shared decisions are approved, the first implementation frontier
is the strict-dimensional projection adapters, followed by the equal-dimensional
double-point adapter and the remaining normal-index construction.
