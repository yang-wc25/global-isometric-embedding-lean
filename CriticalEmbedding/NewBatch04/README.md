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

## First open connections

The coefficient Hilbert model still needs an actual unitary identification
with the closure of holomorphic polynomials in sphere L². The current core
does not yet construct general continuous-symbol Toeplitz compression or its
uniform norm estimate. The H5 follow-on uses original window 6's published
compact-commutator calculus for actual finite scalar and matrix polynomials.
The K1/K2 plan describes actual polynomial exterior-algebra calculations;
it keeps their Hilbert transport, adjoints and harmonic-kernel conclusion
separate. See `KOSZUL_PLAN.md` and the independent `Audit.md`.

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
`BRIDGE_MANIFEST.json`. Sphere L² completion and the harmonic-kernel proof
remain further dependencies.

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
The harmonic-kernel and equivariant index bridges, real-pencil theorem,
and global geometric construction remain open.
