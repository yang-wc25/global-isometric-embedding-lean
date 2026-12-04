# Continuation 4: material metrics, genuine constant-rank kernels and projection

This is a proof increment in `CriticalEmbedding/Foundations/` only. It continues
the previously published work; the original reuse inventory is retained. The
public entry point, Lake files and shared DAG are not changed. The fixed-paper
Theorem 1 remains unproved.

## Constructed interfaces

The increment contains 27 mathematical modules and 200 explicit public
declarations. `MaterialGeometryChecks.lean` checks every one. A separate
`MaterialSignatureChecks.lean` prints the two deeply nested signatures without
the ordinary pretty-printer depth truncation. The exact source blobs, successful
and failed development logs and hashes are in `Continuation4Manifest.json`.

| Modules | Actual constructed result | Fixed-paper TeX |
| --- | --- | --- |
| PullbackMetric, BundleMetricFlat, MarkedStress | Pull back the independently given smooth metric along the material map. Construct its actual Riesz flat/sharp maps with the original norms and topologies. The marked fiber is the stress fiber at the material point; the arbitrary marked row may depend on all parameters. | 20–41, especially 25 and 35; 2514–2527 |
| StressKernel, MarkedKernel | Actual stress and marked-material kernel prebundles, their ranks, the literal restriction of the same stress metric, and smooth orthogonal retractions into their actual kernel subtypes. These particular constructors consume actual smooth onto rows. | 29–35; 772–775; 2514–2527 |
| MetricBounds | Positive quadratic upper/lower bounds on compact sets in original finite-dimensional norms, actual chart bounds for a given bundle metric, and comparison of two given bundle metrics over an arbitrary compact set by a finite chart cover. | 25; 772–775; 2514–2527 |
| ConstantRankKernel, ManifoldKernel | Construct local charts of actual kernels from constant rank without ambient surjectivity. Pull back operator-space charts over arbitrary smooth parameter manifolds, including models with corners. | 29–35; 772–775; 2523–2527 |
| ConstantRankProjection, ConstantRankDerivative | Define the actual projection using the row restricted to its range. Prove smoothness from local center-range compression and rank-nullity. Prove `DP[k]q = -R(DB[k]q)` on an actual kernel vector, and prove that `DB[k]q` belongs to the actual row range. | 29–35; 1939; 2523–2527 |
| ConstantRankBundleKernel, ConstantRankKernelMetric | From a genuine smooth morphism of arbitrary nontrivial bundles and a fixed rank, construct the actual kernel atlas and smooth prebundle, its smooth subtype inclusion, and the given metric restricted to those fibers. Source and target models need only finite-dimensional norms. | 29–35; 772–775; 2514–2527 |
| BundleHomOperations, SubbundleProjection, ConstantRankBundleProjection | Prove smooth composition and transpose for actual Hom sections. Construct the metric adjoint retraction from the restricted Riesz map and actual inclusion. Instantiate it in the constructed constant-rank atlas, giving the exact kernel range, idempotence, self-adjointness, orthogonality, smooth Hom and total-space maps, and agreement with the actual range-restricted Gram formula. | 25, 29–35; 1939; 2514–2527 |
| BundleMetricProjection | The actual projection for an arbitrary finite-dimensional normed source bundle and a nontrivial target bundle; target-frame independence, uniqueness, self-adjointness, full Hom smoothness and actual pullback naturality. Marked rows are not required to factor through the material map. | 35; 1939; 2514–2527 |
| ModelTransport, RecoordMetric | Change the chosen model through a genuine continuous linear equivalence while preserving every original fiber, its norm, metric and topology. Transport the total space, smooth Hom sections and complete restricted metric. The sup-norm model `Fin d → ℝ` is related to Euclidean space by a continuous linear equivalence, not asserted to be isometric. | 29–35; 1538; 2514 |
| JointRowBundle, NestedKernel, NestedKernelMetric, NestedKernelComparison | Construct the actual product target with a Hilbert model, prove the same stacked row smooth, derive joint surjectivity from the held and actual restricted residual rows, and compare the constructed two-layer and joint kernels by an actual total-space diffeomorphism. The two metric restrictions agree on the actual fibers. The canonical comparison has no separate stacked-row-smoothness premise. | 35; 772–775; 1538; 1567–1575 |
| WeightedPhysicalReading, StressPhysicalReading, CoordinatePencil | Use genuine covectors, the actual stress quotient and the same metric to obtain unique row coefficients and actual local-kernel derivative readings. Identify the whole coordinate pencil with the reading of the same physical pencil, including its exact right kernel. | 1575; 1927–1931; 2527–2535 |
| ComplexPhysicalReading, ComplexPhaseHessian | Construct complex-valued real-linear covectors, their actual real/imaginary kernel conditions, same-metric coefficients and derivative readings. Prove the full complex Hessian chart formula and the real coordinate correction; its imaginary positive form is transported by the actual invertible chart derivative. | 1927–1939 and the following complex-polarization discussion |

### Precise hypotheses and preserved data

The constant-rank bundle constructor takes the original smooth fiber map
`L : ∀ x, V x →L[ℝ] T x` and a natural number `r` with
`∀ x, Module.finrank ℝ (L x).range = r`. It constructs the kernel on the
literal fibers `(L x).ker`, with common model `Fin (finrank ℝ S - r) → ℝ`.
The original source and target trivializations supply the overlap maps. No
global frame or separately postulated kernel atlas is required. Rank can be
zero and the kernel can have dimension zero. A family whose rank differs
between components must be considered on its rank domains; a single `r`
is an explicit hypothesis of this common-model constructor.

The pointwise range inverse satisfies `B (R w) = w` for `w ∈ B.range`.
It is not claimed to be a right inverse on unused ambient directions. The
constant-rank derivative proof constructs an actual local kernel section to
establish the range membership of `DB[k]q`; it does not assume that membership.
The generic Riesz-operator lemmas need positivity of the diagonal and give
left orthogonality for that form. The applications to the supplied metric
use its actual symmetry, and the bundle projections prove self-adjointness.

For a material map `f : X → M`, the marked bundle is
`f *ᵖ (stressBundleCore I M).Fiber`, with fiber `Sym²(T_{f(x)}M)` under the
previously proved fiber equivalence. It is not formed from the tangent space
of the enlarged parameter manifold. The actual four-entry stress pairing uses
`g.inner (f x)` in every entry. Neither compactness constants nor any model
change are used to choose an absolute dimension threshold.

Compact comparison constants may depend on the given metrics and compact
sets. Empty bases, empty compact sets, disconnected manifolds and absence of
orientation are not excluded by these constructions. No pointwise or local
result is labelled as the global existence theorem.

## Reuse and actual validation

The unchanged pins are Lean 4.35.0, compiler
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679` (Apache-2.0); and globalEmbedding
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The imported upstream original
modules still have no root blanket license; they are used as the existing
pinned dependency, not copied into this repository.

The compact lower-bound proof actually imports and builds
`GlobalEmbedding.Paper.compact_positive_operator_lower_bound` from
`MatrixCompactPositiveOperatorBound.lean`. Model changes use the pinned
`PiLp.continuousLinearEquiv` and `WithLp.prodContinuousLinearEquiv`.
The actual joint-row argument reuses window 5's
`CriticalEmbedding.Stress.surjective_prod_iff_held_kernel` from
`CriticalEmbedding/Stress/KernelSurjectivity.lean`, blob
`c3722abbfa214e303b9342bad9dbd2b2f817078b`, as synchronized from main
`336b96cd972065344bd28ab7cf20fd240abd9b0c`. It does not duplicate or modify that
cross-window theorem. The original SphereEversion and other reuse findings
remain in the earlier inventory; this increment makes no additional unbuilt
reuse claim.

The actual 200-declaration audit completed with 3534 jobs, exit 0. Its raw
log is 200255 bytes with SHA256
`b5ce86539a5084c908ec771b7470ce65f1975902c705283dda56fbaa110b94c1`.
Independent source-name and log checks found exactly 200 matching entries:
198 use only `propext`, `Classical.choice`, `Quot.sound`, and the remaining two
have no axiom dependencies. Source scanning found no sorry, admit, custom
axiom, unsafe declaration or native-decide shortcut in these proof modules.
All development failures are retained as failures, not counted as proof
evidence. Two ordinary signature displays had depth ellipses; the separate
signature-check module removes that display limit.

After synchronizing the stated main and 605 changed cross-window files by
exact blob/content readback, the 200-declaration build succeeded again with
3534 jobs. The full-signature build succeeded with 2621 jobs, and the default
`lake build` succeeded with 2608 jobs. Publication is followed by fresh
per-file readback and individual compilation of the fetched sources; the
separate post-publication receipt records those actual outcomes.

Reproduce with the pinned toolchain:

```sh
LEAN_NUM_THREADS=1 lake build CriticalEmbedding.Foundations.Phase1.MaterialGeometryChecks
LEAN_NUM_THREADS=1 lake build CriticalEmbedding.Foundations.Phase1.MaterialSignatureChecks
LEAN_NUM_THREADS=1 lake env lean -j 1 CriticalEmbedding/Foundations/Phase1/MaterialGeometryChecks.lean
LEAN_NUM_THREADS=1 lake build
```

The default build certifies its current public import graph. It does not
inhabit the unproved global target, and no axiom report of the main theorem
is claimed.

## First open nodes and active continuation

In the complete global dependency chain, the synchronized Reference group
still lacks the actual smooth bundle injection
`TM → M × R^(2n−1)` at fixed TeX 95–174 and its open-ample realization.
Its exact consumer `exists_strictly_short_critical_embedding_of_horizontalStart`
still takes `CriticalEmbedding.Reference.Draft.horizontalStart n M` as an
input. The proved height in `2n+1` dimensions and the inventory bound `n ≥ 7`
do not supply that input or the main theorem's absolute threshold.

At this window's geometric handoff, the first missing producer is still the
same smooth held/funded family for the independently prescribed metric with
the required row independence and uniform marked margins. Smoothness of the
actual second fundamental form does not manufacture its rank. The present
kernel constructors consume and expose their rank hypotheses; they do not
insert them into Theorem 1. A positive complex Hessian transformation law also
does not construct the positive phase or the global signed-pencil election.

The next isolated files continue with actual metric bundle splitting and its
smooth total-space inverse, the same-chart complex stress/Hessian identity,
and application of the new constant-rank constructors to the same F's genuine
second form. They are outside this exact 200-declaration packet until their
own compilation and axiom checks succeed. These are active proof steps in the
owned path, not timers, background promises or substitutes for the global
dependencies. No public integration is claimed before the coordinator freezes
the common interfaces and DAG.
