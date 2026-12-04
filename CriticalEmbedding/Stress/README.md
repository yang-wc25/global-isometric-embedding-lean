# Stress: interfaces, actual-kernel proofs and remaining obligations

This is window 5's submission for `CriticalEmbedding/Stress/`. It is a first-stage
blueprint with subsequent isolated Lean proofs and verification receipts.
The fixed-energy epimorphism and the global
prescribed-metric theorem have **not** been proved in Lean. No shared project
entry point imports these candidate interfaces or isolated checks.

The source is
[`60a95780c6dbbfca98a43b67b6837965cf17ff1d`](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex),
TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, principally lines 1479–1563.
The initial main snapshot was `349ac48fa159f454cdab696d10c332cbfcc2e09e`;
`9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed` adds the resolved dependency manifest.
Before publication, the complete snapshot was also synchronized with
`88a480c880f0e77c33557b1231b2a0d4f98f9d0a` (Foundations phase 1) and
`7c99b985a69323ae05c52f1eee903bcb1fd18e6b` (Convergence phase 1).
The root interfaces, Lake configuration and unfrozen public graph were unchanged.
The new Foundations contraction and kernel-dimension declarations are recorded
as concrete candidate bridges in `Phase1/Reuse.md`, without importing an
unapproved shared interface. The claim and cross-window
dependency correction are in [Issue 1](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7415625245)
and its [follow-up](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7415708210).

## Reviewable contents

| File | Purpose |
| --- | --- |
| [Continuation.md](Continuation.md) | Actual-kernel, same-coefficient, local and overlap proofs, exact receipts and the first still-unclosed geometric node. |
| [SecondContinuation.md](SecondContinuation.md) | Actual bundle kernel estimates, nonpolar and two-mark readings, fixed-mark local zero-level geometry, and a same-reference prescribed-energy rank-three seed: 20 further checked proof modules. |
| [Verification/SecondContinuationManifest.json](Verification/SecondContinuationManifest.json) | Exact current source identities, strict compiler receipts, and the 116-declaration axiom audit for the second packet. |
| [Verification](Verification) | Raw successful and failed compiler attempts for the continuation, independent review and a serial reproducible checker. Historical failed logs are not proof certificates. |
| [Phase1/Nodes.json](Phase1/Nodes.json) | 29 nodes, exact source intervals, prerequisite edges, proposed signatures and proof status. The local graph is acyclic. |
| [Phase1/Proofs.md](Phase1/Proofs.md) | Mathematical proofs of the finite-dimensional leaves and the complete dependency chain, including the two branches before the final coefficient section. |
| [Phase1/Interfaces.lean.md](Phase1/Interfaces.lean.md) | Proposed moving-bundle, homotopy-fiber and smooth-section signatures. The higher geometric types remain unelaborated pending the public interface freeze. |
| [Phase1/Reuse.md](Phase1/Reuse.md) | Exact source declarations, dependency revisions, license findings, build evidence and limits of each proposed reuse. |
| [Phase1/UpstreamAlignment.md](Phase1/UpstreamAlignment.md) | Precise alignment with the published Incidence and Coefficients candidates: actual held kernel, integer character tests, named masked-row floor and remaining producers. |
| [Phase1/Audit.md](Phase1/Audit.md) | Independent review of the mathematics, orientation and quantifier conditions, counterexamples to shortcuts, and the first unresolved Lean implications. |
| [Phase1/FiberInterface.lean](Phase1/FiberInterface.lean) | Candidate algebraic formulas on the actual held kernel; coefficients depend on the slow variable only. These formulas are not an existence theorem. |
| [Phase1/DimensionChecks.lean](Phase1/DimensionChecks.lean) | Five isolated arithmetic checks of this section's dimension bills and deletion ranges. |
| [Phase1/LinearAlgebraChecks.lean](Phase1/LinearAlgebraChecks.lean) | Isolated coefficient-tangent and incidence-quotient calculations. Their hypotheses do not replace the missing geometric constructions. |
| [Phase1/TopologyChecks.lean](Phase1/TopologyChecks.lean) | Compact-mark projection, openness and positive-floor checks, including empty bases. These do not prove the connected-fiber section theorem. |
| [Phase1/DeclarationsProbe.lean](Phase1/DeclarationsProbe.lean) | A check-only list of precise imported declarations; it defines no new theorem. |
| [Phase1/Verification](Phase1/Verification) | Actual commands, source hashes, exit codes and available compiler output. Interrupted or timed-out attempts are distinguished from successful checks. |

## Required direction of the public graph

The statement announced at 1489–1494 is the final S01 output. It cannot be an
assumption of the fixed-point comparison used to prove it. Only the input data
and the compression formula precede S02.

```mermaid
flowchart TD
  Input["F04/R04/G04/C03/C05(0): actual data"] --> Incidence["S02: marked incidence"]
  Incidence --> Comparison["S03: normal and homotopy comparison"]
  Input --> Endpoint["S04a: enlarged endpoint"]
  Comparison --> Paths["S04b: paths and smoothing"]
  Endpoint --> Paths
  Paths --> Epi["S01: fixed-energy epimorphism"]
  Epi --> Variation["1561: coefficient variations"]
```

The most widely used internal nodes are `Inputs` (eight direct consumers),
`Dimensions` (six), `Incidence` (five), and `Harmonics` (three). The proposed
high-fanout work order is to freeze actual moving-kernel and energy interfaces,
check the sphere evaluations and marked incidence, and then join the comparison
and enlarged-endpoint branches. Only the coordinator may change the public DAG.

## Conditions that must pass unchanged across module boundaries

- G04 supplies a smooth epimorphism from the actual stress bundle to a **named
  trivial** rank-`q` bundle on the whole marked base. Its actual kernel has rank
  `w = 2*n - 1`; rank alone is insufficient for the stable splitting.
- C05(0) supplies spanning for every specified `k`-element list of **named** rows,
  including zero masks. The second-angle count is on the second marked fiber.
- Stress supplies an initial zero-coupling section `A_pre`. Pencil may change
  it within the same slow-variable, fixed-energy family to its final `A₀`.
  Only then is that same `A₀` held fixed while one small coupling interval
  preserves all finite strict windows. Final coupled windows are not inputs
  to the construction of `A_pre` or its permitted variations.
- C03 supplies both real tangent detection and integral detection of distinct
  torus points. Real full spark alone does not detect torsion differences.
- The coefficients are one field `A_i(y)` over `Y = M × [0,1]`, while the rows
  and kernel may depend on the full mark `(y, theta)`. Their energy is the
  Hilbert–Schmidt norm in four orthonormal energy coordinates, not the operator
  norm of the coefficient map.
- A surjective compression has a positive lower bound on its adjoint on target
  unit vectors. A lower bound on all source unit vectors would be false because
  the source has a nontrivial kernel.
- The relative normal bundle carries the orientation local system of
  `det D ⊗ (det TB)*`. The comparison cannot discard it on nonorientable data.
- The section must work on both pulse endpoints and on the whole compact base.
  Empty and disconnected manifolds remain allowed. The dimension threshold
  precedes the manifold, metric and all compactness margins.

The proved elementary tail `n ≥ 40`, and the stronger row-margin tail `n ≥ 60`,
refer only to the explicit integer inequalities checked in this folder. They
are **not** a claimed value of the paper's global dimension threshold.

## First unresolved implications and concrete next steps

At entry, there is no accepted Lean theorem delivering all the actual G04/C03/C05
inputs on the same chosen family. With those inputs in hand, the first geometric
step of S02 is the nonpolar zero-incidence manifold and the submersion obtained
by fixing one whole coefficient (1504). The audit describes an explicit local
height chart: select a spanning row minor, solve for those heights, and choose
that minor away from the coefficient whose projection is tested.

The remaining large obligations are countable smooth-image deletion relative
to chains with local coefficients, the natural integral Thom comparison under
the transverse slice, relative Hurewicz and its path-fiber consequence, stable
bundle cancellation, and the open-relation section construction. Existing
ordinary singular homology and absolute homotopy-group definitions do not prove
these statements. The smooth-image nullity part can use the pinned Mathlib
Hausdorff-dimension lemmas after the marked-incidence charts are established.

The compact projection checks apply to a **closed** subset over a compact mark
space. The space of two distinct marks is not compact; its collision limit must
be included via the non-simple-root condition, as in the manuscript.

For freezing, the coordinator needs to approve the stress/energy conventions,
the actual moving-kernel input signature, the corrected two-branch dependency
order, and the shared representations of local systems and relative topology.
Until that review, this folder remains isolated from the public entry. Actual
independent proofs continue in this path. Its checked fragments do not yet
establish S01, S02, S03, S04, or Theorem 1.
