# Continuation: common election and finite-order coefficient availability

This is the incremental proof packet for window **#4/10**. Its scope is
`CriticalEmbedding/Coefficients/`. It continues the published phase-one packet;
the earlier blueprint, dependency graph, reuse audit and algebra proofs are
retained. No shared entry point, Lake configuration or public DAG is changed.

The fixed manuscript is `yang-wc25/global-isometric-embedding` at
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`, blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The primary window is 842–1478;
the actual measuring equation at 783–798 and detector code at 722–735 are
retained as dependencies.

**The prescribed-metric Theorem 1 is not proved by this packet.**
The public `CriticalEmbedding.PrescribedMetricTarget` is still a proposition
definition. A successful default build of that definition does not prove its
existential statement. The 66 new theorems below are actual proved intermediate
results, with their hypotheses visible in Lean. They are not additional axioms
or replacements for the endpoint.

## New proof content

| Modules | Public theorems | Actual output and manuscript use |
|---|---:|---|
| `CommonElection` | 6 | One point satisfies a countable conull menu in a positive-measure region. Product slicing elects one raw tuple with conull detector sections, for every fitting layout, after a supplied numerical tuple has been fixed. Lines 1232–1248. |
| `ResidueLattice`, `FiniteResidueCRT` | 7 | Explicit coordinate rounding gives the prescribed integral residue class and one shared large positive scale for the entire array. A finite CRT combines the prescribed prime residue arrays, and the scaled integer array stays in the selected open direction neighborhood. Lines 1140–1165. |
| `NumericalRescaling` | 6 | The same diagonal sampling/coefficient transport preserves the full Gram matrix, every fixed right-hand side, support, ordinary-transpose symmetry and rank over a field. Lines 1173–1185. |
| `ScalarJetSpray`, `ScalarJetParameter`, `ZeroCutoff` | 6 | A genuine affine perturbation of the same smooth map realizes value and first derivative at a marked point. The actual parameter derivative of the finite named-jet evaluation is onto. Positive-cutoff perturbations use zero value variation; on the entire zero set of a nonnegative cutoff its actual differential, and the first jet of the cutoff product, vanish. Lines 1199–1236. |
| `NullChartProjection` | 3 | A lower-dimensional differentiable coordinate image is Lebesgue-null, with countable-chart-cover and common-election consequences. The actual cover is an explicit hypothesis, with no measurability requirement on the covered exceptional subset. Lines 1210–1230. |
| `DetectorCode`, `DetectorHostCover` | 5 | The real code is the explicit weighted sum of the same `q*m` entries. A nonzero weight supplies a parameter-direction right inverse of its genuine joint derivative. Finite-parameter avoidance gives a null exceptional projection on a supplied host; two aggregate readings and countably many potentially different hosts use the same code. Lines 722–735 and 1237–1247. |
| `FiniteOrderBounds`, `ManifoldFiniteOrder` | 12 | Joint smoothness on actual open domains gives joint continuity of spatial jets and one bound through a finite order. Coordinate pullbacks use the actual inverse material charts. Different labels may have different model spaces, ranges and compact buffers. Lines 1226–1248 and 1465–1476. |
| `CompactChartBuffers`, `ManifoldFiniteStability` | 5 | Compact Hausdorff material manifolds themselves supply a finite compact buffered atlas, with interiors covering the manifold. The same real fields have one parameter radius, a uniform finite-jet bound and uniform finite-jet closeness in those actual charts. Empty manifolds and empty label lists are permitted. |
| `FiniteAvailability`, `FiniteJetStability` | 8 | One neighborhood simultaneously retains finite compact-mark strict tests and all prescribed jet grades. Strict evaluations may be continuous only on their own open domains. A conull election can be made in the same positive-measure subball. |
| `SmallCouplingInverse`, `SmallCouplingRate`, `CouplingJetStability` | 8 | The actual operator `I - ε L` has a two-sided jointly smooth inverse on one open neighborhood of a compact coupling interval. The exact measured solution, its linear zeroth-order error and all previously fixed finite-jet errors are controlled. One strictly positive coupling also meets all finite strict windows at the same marks. Lines 783–798 and 1465–1476. |

The order of choices matters. The modulus/residue information is supplied before
the CRT construction. Integers are not obtained by rounding a conull real
choice. Numerical data, raw fields and fitting layout are fixed before the
detector is chosen. Finite derivative grades and strict tests are fixed before
the one positive coupling is shrunk. The constants and radius at that later
stage may depend on the manifold, its independently prescribed metric and the
elected data; this does not supply the absolute dimension threshold.

## Precise remaining producers

1. The numerical fiber estimates at 1051–1085 still need the actual real/complex
   incidence and specialization constructions. This packet's exact diagonal
   identities do not create those estimates.
2. The small-prime detector arrays of 1123–1138 still need the actual finite
   probability construction and absolute numerical tail. The large-prime bill,
   full-spark minors, transported named shifts and common master denominators
   must then be supplied to the CRT and rescaling results.
3. For a supplied numerical tuple, the first raw geometric producer is the
   genuinely available spray/stratum incidence at 1199–1230. Pointwise and
   parameter jet surjectivity are now proved. Actual vertical normals,
   ancillary-preserving directions, stratified covers and dimension bills have
   not been constructed by these lemmas.
4. `commonCodeOnCountablyManyDetectorHosts` still needs the actual fitting
   layout's smooth hosts, weights, coverage and dimension bound. The code
   theorem does not construct those hosts or a measurable layout selector.
5. For coupling persistence the finite operator and right-hand side must be
   the elected selectors and potentials. Other windows must supply the actual
   held-rank, kernel/orthogonal/polar identifications and continuous strict
   evaluations. Finite-jet closeness alone does not create those geometric facts.

The independent review is in `Audit.md`. Exact declaration, revision, license
evidence and actual build reuse are recorded incrementally in
`ReviewContinuation.md`. Missing first-party license evidence is explicitly
distinguished from Apache-2.0 notices for upstream dependencies.

## Verification and rerun

Pins remain Lean `v4.35.0` (commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`, and globalEmbedding
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The manifest blob remains
`a6c3c72629c4c9cf5736e04bae9707f7ec47f9b0`.

From the repository root, with the pinned toolchain and manifest dependencies:

```sh
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake build CriticalEmbedding.Coefficients.Checks.All
LEAN_NUM_THREADS=1 lake build CriticalEmbedding.Coefficients.Continuation.All
LEAN_NUM_THREADS=1 lake env lean -j 1 CriticalEmbedding/Coefficients/Continuation/Axioms.lean
```

`All.lean` is the isolated import target. `Axioms.lean` prints the dependencies
of each of the 66 proved theorems. The raw logs retain unsuccessful development
runs as well as successful final runs; an unsuccessful run is not evidence of
a proof. The publication receipt identifies the exact source blobs, main base,
final commands, lease, remote readback and postpublication compilation.

No scheduled report, inspection task, wake-up task or background continuation
is created. Further proofs are ordinary active work in this owned directory.
