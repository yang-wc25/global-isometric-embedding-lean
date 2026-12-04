# Stress continuation: actual kernels and fixed coefficient fields

This continues the previously published phase-one package. The public entry,
Lake configuration and public DAG remain unchanged. The files here prove
isolated mathematical implications; the fixed paper's global Theorem 1 and
the global Stress section theorem are still open.

Paper: `yang-wc25/global-isometric-embedding` at
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`,
blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`.
The primary section is 1479–1563. All earlier geometric data and later Pencil,
Installation and convergence dependencies are retained.

The continuation snapshot was fully synchronized through main
`49ec7818c12d39b8daed48c854fc9d4acdd0cf43` before this packet. Later publication
and exact remote readback are recorded separately. This directory contains
API-restored source files checked against their Git blobs, rather than a local
Git checkout. The complete source pins remain those in the root Lake manifest.

## Same-reference order

The input to Stress is the actual zero-coupling held map and C05(0)'s
named-row floor. Stress produces a preliminary field `A_pre`. Pencil may
perturb it within the same slow-variable fixed-energy family and chooses its
final `A₀`, retaining the Stress open conditions. Only after that election is
one small positive coupling chosen for that **same** `A₀` and the original
marked family. The quantifier is `∃ A₀, ∃ δ > 0, ∀ ε ∈ (0, δ), ...`.

This corrects the earlier `up:C05` phrase “after coupling” as a Stress input,
following Incidence Issue 1 comment `7416866110`. The correction is confined
to this group's documents. Final coupled windows cannot be prerequisites of
their own zero-coupling election. Exact Schur-root equations need a separate
continuation theorem; their equality is not an open condition.

## Proved implications and their scope

The exact source blobs, build commands, exit codes and axiom lists are in
`Verification/ContinuationManifest.json`. A raw log containing a failed
attempt is retained as a failure and is never a proof certificate. The first
continuation batch contains 18 proof modules, with 89 public theorems and
15 data definitions or abbreviations. `AxiomChecks.lean` audits all 104 public
declarations; the data declarations are not counted as existence proofs.
Independent review receipts identify their actual reviewed source revision.
The `NamedRowEstimates.attempt02` review precedes the final lint-only revision;
the current strict certificate is identified in the manifest.

| Source | Lean result and consequence | Fixed TeX connection |
| --- | --- | --- |
| `KernelSurjectivity.lean` | `surjective_prod_iff_held_kernel`: `(B,C)` is onto iff `B` is onto and the same `C` restricted to `ker B` is onto. `ambientCompression_restrict` identifies the original slow coefficient sum with `Phase1.compression`, using the same rows, angles and coefficient field. | 1481–1494; coupling application 1465–1476 and 783–798. |
| `KernelTransport.lean` | Restricts an intertwining source isometry to the two actual held kernels. Named-row Gram values, compression, residual-kernel membership, and adjoint floors transport. Purely linear equivalences are used only for algebraic conclusions; metric constants require isometries. | 1433–1494 and 1561. |
| `KernelPersistence.lean` | For jointly continuous actual maps `B(p,k),D(p,k)` on a finite-dimensional source and compact marks, a positive initial bound `κ‖v‖² ≤ ‖D v‖²` on `ker B` persists as `κ/2` on the actual nearby kernels. No constant-kernel-rank hypothesis is added. | 1465–1476 and compact open-floor uses in 1548–1561. |
| `KernelPersistenceLocal.lean` | The same result assumes continuity only on the actual neighborhood of zero on which the rows and inverse formulas are defined, and produces a common positive interval contained in that neighborhood. | Same coupling statements; local inverses are not assumed globally defined and continuous. |
| `NamedRowEstimates.lean` | The Euclidean score operator has squared norm exactly equal to the named-list sum of squared original rows. One radius and the same half-floor work for every list of the nominated size and every compact mark, including zero masks and an empty family of lists. | C05's 1433–1476, Stress input 1485. |
| `NamedRowDetection.lean` | A nominated-list floor gives the full-row floor by nonnegativity of the extra squares. Applying an all-lists assertion first checks `m ≤ Fintype.card I`, so the list hypothesis is not vacuous. This directly feeds the actual compression tangent theorem. | 1485, 1510, 1561; the separate absolute-tail arithmetic supplies the cardinality inequality. |
| `KernelOverlapEstimates.lean` | For an arbitrary invertible stress-coordinate change, held equations and exact readings transport the floor to `κ/L²` when the forward norm is bounded by `L`. A compact overlap supplies one `L ≥ 1`. No false commutation with orthogonal projection is asserted for a non-isometry. | Actual tensor charts and 1465–1485. |
| `KernelSurjectivityPersistence.lean` | The onto locus with finite-dimensional target is open. Compactness gives one neighborhood for the actual stacked family. `exists_interval_surjective_same_compression` explicitly fixes `A₀`, slow projection, original angles and evaluation columns throughout the interval while taking the held kernel at each new coupling. | 1465–1476, 1489–1494, 1559–1561, later transfer at 1965–1993. |
| `LocalKernelSurjectivity.lean` | The actual stress and row-value fibers may depend on both coupling and mark. Each anchor may have different model types. Exact local intertwiners with a common source coordinate and joint continuity at the anchor imply one all-mark parameter neighborhood. No global frame is selected. | Smooth actual kernels at 1481–1485 and their local-to-global persistence. |
| `QuantitativeKernelSurjectivity.lean` | On compact marks, one positive constant and one parameter neighborhood bound preimages of every target vector under the actual stack. Applied to `(0,y)`, this gives `B w = 0`, `C w = y` and `‖w‖ ≤ L‖y‖` in the actual moving held kernel. A continuous global choice of right inverses is not assumed. | Quantitative surjective floors and coupling at 1465–1476, 1494 and 1561. |
| `MovingKernelAdjointFloor.lean` | The uniform preimage bound gives a positive lower bound on the adjoint of `C` restricted to the **current** `ker B(p,k)` for every nearby parameter and all marks. Each adjoint uses that fiber's inherited Hilbert norm; different kernels are not identified. | The quantitative onto margin on the actual moving stress bundle. |
| `SphereEvaluation.lean` | Rank greater than the number of prescribed independent readings supplies a genuine radial correction. For four columns and rank at least three, two complete vector readings are arbitrary in the tangent hyperplane. A positive actual-row Gram floor yields arbitrary compression variations together with all chosen second readings, using the same tangent family. | 1504–1510 and 1561. |
| `SpherePaths.lean` | The path `R(A+tH)/sqrt(R²+t² energy(H))` is an actual operator path. It starts at `A`, has time derivative `H` on every input, is smooth, and preserves the exact sum of squared column norms for every real time when the radial pairing vanishes. | Sphere tangent realization at 1510 and 1561. |
| `SphereCompressionPath.lean` | One family of those paths realizes a nominated compression derivative on every stress vector and all nominated second readings. The existence quantifier precedes all those readings. | 1561 and the two-reading calculation at 1510. |
| `SphereRankWindow.lean` | Initial lower rank bounds and surjectivity remain on one interval for the same finitely many coefficient paths and the same compression sum. Separate operator-norm estimates preserve a genuine adjoint lower bound, rather than an impossible injectivity bound on the compression source. | Open rank and surjective margins at 1494, 1559–1561. |
| `KernelGraphDifferential.lean` | The actual finite row sum is differentiated as a continuous linear operator. Every tangent velocity in the kernel graph of an onto compression is realized by one fixed-energy path with the prescribed second readings. Eventual equality of the graph range with the actual nearby kernel is proved using the invertible right-block domain. | The exact kernel derivative and its onto property at 1561. |
| `LocalSphereVariations.lean` | The actual four-column tangent field uses one fixed direction and a smooth cutoff. The resulting path is jointly smooth in time and the slow variable, preserves the exact energies everywhere, and is unchanged where the cutoff is zero. An actual smooth bump supplies any prescribed positive-radius ball support on a Hilbert model. | The supported local variation in 1561; passage to an arbitrary open bundle chart still requires a compact support contained in that chart. |
| `LocalSphereSpan.lean` | A fixed finite basis of the entire four-column coefficient space produces one multiparameter sphere family. On the inner ball it realizes every current tangent direction on all evaluation inputs using the same parameter vector. A genuine bump and basis are constructed in `exists_finite_ball_sphere_spray`. | The finite common slow-variable variation required in 1561, established on a Hilbert model rather than asserted as a global bundle spray. |

All spaces and equations in these files are parameters of proved implications.
The source of the compression can be the actual held-kernel subtype; its
kernel is then the residual kernel inside that held fiber. This is different
from varying the held kernel with the coupling. The code keeps these two
operations distinct.

Empty compact mark spaces and zero-dimensional kernels are admitted. A
compact mark space need not be connected. The estimates make no orientation
assumption. These features do not themselves prove the required global
manifold theorem; they prevent the leaf results from losing these cases.

## Reuse that was actually checked

The restored project and runtime use Lean 4.35.0, compiler commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib is pinned at
`56a005855ea17e0b0958f73ec801ae140b0a1679` (Apache-2.0), and the existing
`globalEmbedding` dependency is pinned at
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.

The continuation imports the exact existing declarations
`supportedRankKernelGraph_hasFDerivAt`,
`supportedKernelGraph_fderiv_surjective`, and
`supportedKernelParametrization_range`. These are universal finite-dimensional
operator statements in `GlobalEmbedding.Paper.SupportedKernelParametrization`
and its imports, without a parallelizability or extra ambient-dimension
hypothesis. Their transitive axiom closure is included in the new graph-path
proof's `#print axioms`. The existing export lacks a root blanket license for
its original modules; this work imports its declared dependency and does not
copy those sources. The prior detailed repository, local critical-dimension
and SphereEversion searches remain in `Phase1/Reuse.md`; no unfound global
theorem is being relabeled as reusable.

Mathlib's actual `ContinuousLinearMap.isOpen_injective` proves finite-target
onto openness after composing with a fixed continuous right inverse. Its
`isOpen_setOfPred_nat_le_rank` supplies rank openness, with the natural-rank
conversion checked in Lean. `EuclideanSpace.real_norm_sq_eq` supplies the
exact score identity. General normed operator products retain their ordinary
product norm; no Hilbert inner product is silently installed on that product.

Foundations' published `map_kernel_of_intertwining` is actually imported by
`KernelTransport`. The later `KernelBundle` and `KernelAtlas` files at main
`2734904cf1c66bfe4403bc1f542aadd75517e29f` were read and synchronized; their
fixed-source local charts do not by themselves construct the entire
nontrivial stress-bundle family. The row provenance and transition obligations
remain explicit.

## First unresolved declarations and active continuation

Before the Stress construction, the first unclosed producer remains a common
smooth geometric held family satisfying G04 and C05(0) on the entire marked
base for the independently given metric. The row-synthesis relation kernel
is not a substitute for the held stress kernel. The candidate full-rank and
Gram propositions in the upstream files are not proofs of their witnesses.

Even with those producers, the next full S02 declaration is still missing:
at a complete nonpolar mark, construct the smooth zero-incidence manifold
of the actual sphere-coefficient equations, with the one-whole-coefficient
projection a submersion and with the requisite countable charts (TeX 1504).
The finite row sums supply the linear assembly. The scalar height differential
must first be proved onto at every nonpolar sphere point, without a rank-three
hypothesis: the incidence is constructed before the low-rank locus is removed.
The rank-three two-reading results apply to the later strata and to 1561;
they do not supply this entire nonpolar incidence atlas or its implicit-function
application over the projective marked bundle.

Subsequent unclosed nodes remain the countable smooth-image deletion theorem
with local coefficients, natural integral Thom comparison with its orientation
system, relative Hurewicz, stable bundle cancellation, the enlarged endpoint,
and the open-relation section/smoothing step. The preliminary global `A_pre`
at 1559, the final Pencil election, and full Theorem 1 have not been proved.
No local condition, parallelizable hypothesis, `+1` target, or post-manifold
threshold has been substituted for that theorem.

Current solvable continuation is the actual bundle-chart extension of this
finite supported library and the general nonpolar scalar-height derivative before
the low-rank locus is removed. These are developed in this same directory independently
of the public DAG freeze. New unverified files are not included in the
successful-source manifest until their actual builds pass.

## Reproduction

From the repository root, with the pinned toolchain and existing dependency
cache available, use a new tag for each real execution:

```sh
python CriticalEmbedding/Stress/Verification/run_checks.py \
  --base-sha ACTUAL_SYNCED_MAIN_SHA --tag rerun01 \
  --modules KernelSurjectivity KernelTransport KernelPersistence \
  KernelPersistenceLocal NamedRowEstimates NamedRowDetection KernelOverlapEstimates \
  KernelSurjectivityPersistence LocalKernelSurjectivity QuantitativeKernelSurjectivity SphereEvaluation \
  SpherePaths SphereCompressionPath SphereRankWindow KernelGraphDifferential \
  LocalSphereVariations LocalSphereSpan MovingKernelAdjointFloor
python CriticalEmbedding/Stress/Verification/run_checks.py \
  --base-sha ACTUAL_SYNCED_MAIN_SHA --tag rerun01-strict --direct \
  --modules KernelSurjectivity KernelTransport KernelPersistence \
  KernelPersistenceLocal NamedRowEstimates NamedRowDetection KernelOverlapEstimates \
  KernelSurjectivityPersistence LocalKernelSurjectivity QuantitativeKernelSurjectivity SphereEvaluation \
  SpherePaths SphereCompressionPath SphereRankWindow KernelGraphDifferential \
  LocalSphereVariations LocalSphereSpan MovingKernelAdjointFloor
lake build CriticalEmbedding.Stress.AxiomChecks
lake build
```

The checker writes exact commands, source hashes, raw logs, source-stability
checks and exit codes. It creates no schedules and exits after its requested
commands. A successful root `lake build` still compiles the existing public
target definition, not a proof of Theorem 1; the isolated modules require the
explicit targets above. No final main-theorem axiom audit can be claimed
before that theorem exists.
