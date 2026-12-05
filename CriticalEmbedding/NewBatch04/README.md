# Actual Hardy coefficient operators

This directory is new batch 04, a complementary contribution to original
window 6's P02 real-pencil argument. Its claim and the exact source/dependency
graph are recorded in `DEPENDENCIES.md`. It does not change the public entry
point, the root DAG, the Lake configuration, or another owner's source files.

## Proved core

For every positive integer `m`, work in the actual complex Hilbert space

\[
 H_m=\ell^2(\mathbb N^{\mathrm{Fin}\,m};\mathbb C),\qquad
 S_j e_\alpha=\sqrt{\frac{\alpha_j+1}{|\alpha|+m}}e_{\alpha+e_j}.
\]

`HardyModel.lean` constructs bounded linear shifts and computes their actual
Hilbert adjoints. The final compactness theorem has no hypothesis asserting
either the compactness or the commutator relation. It proves

\[
 S_j^*S_l-S_lS_j^*=(\delta_{jl}I-S_lS_j^*)D,\qquad
 D e_\alpha=(|\alpha|+m)^{-1}e_\alpha.
\]

The cutoff of `D` through degree `K` has finite-dimensional range and operator
norm error at most `1/(K+1+m)`. Thus `D`, and then the displayed commutator,
are genuinely compact continuous linear maps on the complete Hilbert space.
On constants the commutator is `δ(j,l)/m`; when `m=1`, its entire operator is
the rank-one projection onto constants.

The same shifts commute with each other and satisfy the exact sphere identity
`∑ j, S_j* S_j = I`. Finite coordinate words respect permutations. Finite
rectangular block operators multiply in their original matrix order, and
entrywise compact errors produce a compact block operator. The pointwise
matrix-symbol calculation preserves that order. Normally ordered monomials
annihilate the sphere relation exactly. Two disk computations distinguish
the ordered errors `T_z T_conj(z) - T_(z conj(z)) = -P_constants` and the
reverse error, which is zero.

| Source | Main role |
|---|---|
| `L2Operators.lean` | Actual `lp` diagonals and orthogonal coordinate embeddings |
| `HardyModel.lean` | Multi-indices, normalized shifts, true adjoints, commuting shifts |
| `WeightBounds.lean` | Scalar coefficient identities and decay estimates |
| `CompactDiagonal.lean` | Finite-rank diagonals, tail estimates, norm-closed compactness |
| `CompactDegree.lean` | Actual compact reciprocal-degree multiplier |
| `Commutator.lean` | Exact operator factorization and compact Hardy commutator |
| `Checks.lean` | Constant-layer and one-variable boundary checks |
| `SphereRelation.lean` | Exact sum of adjoint-times-shift operators |
| `HardyWords.lean` | Actual holomorphic words and normally ordered monomials |
| `MatrixBlocks.lean` | Rectangular finite operator blocks and compact errors |
| `H5Audit.lean` | Ordered symbols, sphere relation, and disk sign checks |

`All.lean` imports exactly these eleven core modules. `Axioms.lean` explicitly
checks all 88 public handwritten definitions and theorems. `BUILD_STATUS.md`
records the actual successful commands and the remaining analytic edges.

## Reproducing the core checks

Use the repository's existing Lean 4.35.0 and dependency manifest:

```sh
lake build CriticalEmbedding.NewBatch04.All
lake env lean -j 1 -DwarningAsError=true CriticalEmbedding/NewBatch04/Axioms.lean
lake build
```

The last command checks the existing default entry. That entry currently
imports a target proposition definition; its successful build is not a proof
of Theorem 1. `verify.py` is a logged, serial wrapper with a shared voluntary
compile lock. It records source hashes, exact commands, exit codes and raw
output; interrupted or failed attempts are not counted as successful checks.

## Current open connections

The later packets below prove the actual unitary from the sphere polynomial
closure, continuous-symbol Toeplitz compression and its norm bound, and the
bounded Hilbert Koszul differential and compact Dirac square. The seventh packet below identifies general mixed symbols and proves their
actual compact errors for arbitrary continuous symbols. The actual completed harmonic kernel
is proved in the separate sixth packet below. H5 already consumes original window 6's published
compact-commutator calculus for finite scalar and matrix polynomials.
See `TOEPLITZ_KOSZUL_STATUS.md` and the separate K7 plans.

Fredholm index theory, the bundle obstruction, the real-pencil theorem, and
the global geometric assembly retain their explicit open dependencies.
Theorem 1 has not been proved by this contribution.

## Verified H5/K1–K3 continuation

The six-source continuation has now passed its combined explicit Lake target
and all 66 public-declaration axiom checks. It supplies actual finite scalar
and rectangular matrix polynomial compact errors, polynomial/exterior Koszul
algebra, and actual finite-rank Hardy degree projections. See
`CONTINUATION_STATUS.md`, `CONTINUATION_MANIFEST.json`, and the independent
`H5_INDEPENDENT_AUDIT.md` and `KoszulAudit.md`. Its entry is
`CriticalEmbedding.NewBatch04.ContinuationAll`; it remains separate from
the original eleven-source core. The original core has also passed its
post-publication isolated readback build and 88-target native axiom audit
(`READBACK_CORE.json`).

The withdrawn duplicate K4 sources are absent; `OWNERSHIP_CORRECTIONS.md`
records consumption of B03's unique CP14/CP15/CP16 producers. K2b, K3b,
N1–N3, and the sphere-moment leaf M1 form the separate six-module bridge
packet described below, outside the continuation's 66-declaration count.

## Normalized polynomial and degree bridges

The six-source bridge packet supplies 37 public declarations: positive
factorial normalization; the actual injective, dense polynomial coefficient
map; algebraic tensor intertwining; explicit positive-degree Koszul
primitives in their actual homogeneous span; strong Hardy degree exhaustion;
and actual complex/product Gaussian monomial moments. Its entry is
`CriticalEmbedding.NewBatch04.BridgeAll`. Exact scope, independent audit and
command evidence are in `BRIDGE_STATUS.md`, `BRIDGE_INDEPENDENT_AUDIT.md` and
`BRIDGE_MANIFEST.json`. M4 below supplies its sphere L² completion;
the later sixth packet below proves the actual harmonic kernel.

The second packet is published at
`503412ca3a8185d22246ae2d2cffee9ab0a7abe5`; all 77 changed files were read back
with matching bytes and Git blobs, and the exact tree change/main ref were
independently checked. Its isolated reproduction is recorded in
`READBACK_CONTINUATION.json`.

## Sphere measure and bounded Hilbert differential

The separate seven-source M2/M3/K5 packet now passes its explicit combined
Lake build and all 48 fresh native axiom queries. It constructs the actual
normalized sphere measure, its exact monomial moments, actual phase
invariance and cross-monomial orthogonality. The same published shifts and
B03 exterior Hilbert coordinates give the genuine complete tensor Koszul
differential, its full-domain square zero, its true adjoint, and a
self-adjoint Dirac sum. See `SPHERE_KOSZUL_STATUS.md`,
`SPHERE_KOSZUL_MANIFEST.json` and `SPHERE_KOSZUL_INDEPENDENT_AUDIT.md`.
The entry is `CriticalEmbedding.NewBatch04.SphereKoszulAll`.

The preceding bridge is published at
`0a9f473ff233d8252602e940b5ceeca2d47ff7d8`. Its isolated reproduction from
1147 fixed files completed an actual empty-build Lake run and all 191
cumulative native axiom queries; see `READBACK_BRIDGE.json`.

The polynomial sphere-L² unitary and the exact Dirac-square expansion have
their own preimplementation plans, `POLYNOMIAL_SPHERE_PLAN.md` and
`KOSZUL_SQUARE_PLAN.md`, and are excluded from the 48-declaration packet.
The later sixth packet proves the actual harmonic kernel. The equivariant
index bridge, real-pencil theorem, and global geometric construction remain open.

## Actual Hardy completion, Toeplitz operators, and compact square

The fifth eight-source packet has 30 verified public declarations: M4's
17 actual evaluation/Gram/unitary declarations, M5's 10 multiplier and
orthogonal-compression declarations, K6a's two exact square identities,
and K6b's actual compact square error. Its joint target
`CriticalEmbedding.NewBatch04.ToeplitzKoszulAll` and the existing root entry
completed 3244 jobs with exit 0. A fresh strict native query returned
precisely all 30 names with standard axioms only. This raises the cumulative
verified declaration count to 269; it does not close Theorem 1.

The sphere Hardy space is the same polynomial-image closure in the actual
probability L² space. Its constructed complex linear isometry equivalence
intertwines compressed coordinate multiplication with the original normalized
coefficient shifts. Every continuous-symbol compression has norm at most
the symbol's sup norm. The same Dirac operator has genuinely compact
`D²-I`, proved with the negative `j,i` commutator error and B03's immutable
CP16 tensor producer. `TOEPLITZ_KOSZUL_MANIFEST.json`,
`TOEPLITZ_KOSZUL_STATUS.md` and the independent audit give the full scope.

The fourth packet is published at
`c84f8c4112ddd864677eb3af7bdbe5b2c76f29e3`. Its isolated post-publication
build and all 239 cumulative native queries passed; all 1316 fixed file
hashes match. `READBACK_SPHERE_KOSZUL.json` preserves the original failed
audit-wrapper attempt as well as its successful corrected query. New K7
production files are excluded from the fifth packet; their precise plans
and continuing ownership are in `DEPENDENCIES.md`.

## Exact harmonic kernel and coordinate star-algebra density

The sixth seven-source packet has twenty verified public declarations. Its
main conclusion is the exact equality of the actual Dirac kernel and the
complex span of its norm-one constant vacuum, for every natural m, including
zero. Positive-total-degree test vectors satisfy a proved energy identity;
B03's immutable square-zero kernel theorem and the actual tensor coordinates
then eliminate every non-vacuum coefficient. The final kernel theorem has
no coefficient-vanishing, positive-dimension, compactness or closed-range
premise. The same packet gives bounded coefficient weights, the normalized
monomial derivative formula, and density of the actual sphere-coordinate
star algebra in the continuous sup norm. See HARMONIC_DENSITY_STATUS.md.

`HarmonicDensityAll` and the existing root entry passed a 3239-job Lake build.
Its twenty exact native queries all return standard Lean axioms only.
HARMONIC_DENSITY_MANIFEST.json and HARMONIC_DENSITY_INDEPENDENT_AUDIT.md
enumerate the full checked scope. Coordinate-word and parity implementations
are separately registered later work and are not included in these twenty.

The fifth publication, 50c28530118568bcde126f9ff333e96c4bf8db12, has also passed
an independent empty-build reproduction and all 269 cumulative native queries;
all 1503 fixed source/evidence files retain their recorded hashes. The global
isometric embedding theorem and its remaining geometric dependencies stay open.

## Continuous symbols and the two concrete involutions

The seventh eight-source packet proves 32 public declarations, including actual compactness of T_f T_g - T_(fg) for arbitrary continuous complex sphere symbols and m > 0. It obtains the approximations internally from the actual mixed-coordinate span. Gamma is the exterior grading and anticommutes with the actual Dirac operator; Theta combines the Hardy degree sign with Gamma and commutes with Dirac. Both fix the same vacuum and include m = 0. The actual sphere-antipodal identification is a separate registered successor.

ContinuousParityAll completed 3203 jobs with exit 0, and its fresh plain-import query returned exactly all 32 names with standard axioms only. CONTINUOUS_PARITY_MANIFEST.json, CONTINUOUS_PARITY_STATUS.md and the independent audit give the exact eight-source scope. The sixth fixed publication 51681b9 has passed an empty-build 3269-job reproduction and all 289 native queries, with all 1733 files unchanged. The cumulative verified scope is now 321 declarations; the global main theorem remains open.

## Actual sphere antipodal action and continuous matrix symbols

The eighth packet has twelve declarations in four sources. The actual antipodal L2 pullback is a complex-linear isometric involution, preserves the same closed Hardy submodule, and is intertwined by the existing U with the actual (-1)^degree coefficient operator. Arbitrary continuous rectangular matrix symbols have compact ordered multiplication errors on both the finite product and the existing completed Hilbert tensor, including empty index types. No new Hardy model is chosen.

AntipodalMatrixAll completed 3176 jobs with exit 0 and its fresh twelve-name query returned exactly the standard three axioms. ANTIPODAL_MATRIX_MANIFEST.json, ANTIPODAL_MATRIX_STATUS.md and the independent audit specify the exact scope. The preceding f725909 publication has passed its true empty-build 3280-job reproduction and all 321 native queries, with all 1899 fixed files unchanged. The union now contains 333 independently checked public declarations; the exact global theorem remains open. Actual covariance, exterior-symbol/Dirac identification and specified inverse-symbol Fredholm application are separate registered successors.
