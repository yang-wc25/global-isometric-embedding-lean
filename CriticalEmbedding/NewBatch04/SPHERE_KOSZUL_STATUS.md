# Actual sphere moments, orthogonality and the bounded Koszul differential

The fixed fourth packet has seven producer modules and 48 public declarations.
Its three constituent groups have passed strict source compilation and native
axiom queries. The aggregate Lake build completed 3174 jobs with actual exit
zero in 8.708 seconds. The fresh strict query returned exactly all 48 names,
each with only the standard Lean axioms, with actual exit zero in 2.270
seconds. All 21 build inputs and 22 query inputs retained their hashes.
The exact source hashes and receipts are in SPHERE_KOSZUL_MANIFEST.json;
SPHERE_KOSZUL_INDEPENDENT_AUDIT.md records the separate review.
Theorem 1 remains open.

## Actual sphere realization: M2, 21 declarations

ComplexAmbientHaar.lean transports the product of ordinary complex Lebesgue
measures through the actual finite-dimensional complex Euclidean equivalence.
The measure is a proved additive Haar measure, and its norm-squared and
Bochner-integral transport formulas hold for that same map. The Gaussian
monomial moments consume the preceding M1 result.

RadialGaussianMoments.lean evaluates the radial integral for the actual
measure `volumeIoiPow (2*m-1)`. For `m>0` and `k : ℕ`, its value is
`(k+(m-1))! / 2`. This exponent is the real ambient dimension minus one.

SphereMonomialMoments.lean defines the actual unit sphere as a subtype of
complex Euclidean space and normalizes the `toSphere` measure of that very
same ambient Haar measure. Its surface mass is strictly positive; the
normalized measure is a proved probability measure. The polar formula has
the full angular argument and an arbitrary real normed target, with the
origin removed using the actual no-atoms instance. It proves, for every
multi-index `a` and `m>0`,

\[
 \int_{S^{2m-1}}\prod_j |u_j|^{2a_j}\,d\sigma(u)
 =\frac{(\prod_j a_j!)(m-1)!}{(|a|+m-1)!}=d_a^2.
\]

There is no arbitrary sphere probability law or assumed moment formula.
The positive-dimension condition is explicit exactly where the sphere
probability normalization requires it. Ambient transport and the M1 product
moment still include the zero-variable product.

## Actual phase rotations and cross moments: M3, 12 declarations

SphereRotations.lean constructs the real-linear isometry for each tuple of
complex unit phases and restricts that actual map to the sphere. It proves
preservation first of the same ambient Haar measure and then of the same
normalized surface measure. The cone preimage calculation fixes the inverse
direction of the angular action. The public statement concerns this torus
subgroup, which is enough for orthogonality.

SphereMonomialOrthogonality.lean uses continuous monomials on the compact
sphere to prove integrability of the actual cross integrand before computing
it. If two exponent vectors differ, one coordinate and a genuine complex
root of unity give a phase different from one. The preserved integral must
then vanish. The diagonal consumes M2's exact squared norm. In the complex
inner-product order used by Mathlib,

\[
 \int \phi_b(u)\overline{\phi_a(u)}\,d\sigma(u)
 =\begin{cases}d_a^2&a=b,\\0&a\ne b.\end{cases}
\]

The zero-exponent and one-complex-variable cases are included. A polynomial
map into the actual sphere `Lp`, followed by extension on its closed range,
is a separate M4 packet and is excluded from these 48 declarations.

## Actual complete tensor differential: K5, 15 declarations

NormalizedKoszulAlgebra.lean proves square zero on every vector of
`HardySpace m ⊗ ExteriorFiber m`, using the actual commuting shifts and the
already proved contraction anticommutation. The statement is not restricted
to polynomial images.

HilbertKoszul.lean consumes B03's immutable CP14/15 sources, recorded in
CP14_CP15_REUSE.json. It transports the exterior factor by the same actual
blade-coordinate equivalence into `ExteriorHilbert m`. CP15 proves that the
resulting finite-factor tensor product is already complete. The bounded
differential and its adjoint are the genuine finite sums

\[
 \delta=\sum_j S_j\otimes C_j,\qquad
 \delta^*=\sum_j S_j^*\otimes W_j.
\]

Here `C_j` and `W_j` are precisely the transported contraction and creation
operators; CP14 supplies their genuine Hilbert adjoint relation. The declared
polynomial map intertwines the actual polynomial differential with this same
bounded differential. Surjective exterior transport proves `δ²=0` on the
entire complete tensor space. Finally `D=δ+δ*` is self-adjoint. These results
hold also at `m=0`, where the finite sums are empty.

The exact identity for `D²-I`, compactness of its finite error, total-degree
harmonic analysis, Fredholm parity/index, the bundle obstruction and the
global geometric construction are not conclusions of K5. B03 alone supplies
the finite-factor tensor compactness and exterior degree/parity producers.

## Reproduction, recorded failures and previous-publication evidence

Use the existing pinned Lean 4.35.0 and repository manifest:

```sh
lake build CriticalEmbedding.NewBatch04.SphereKoszulAll
lake env lean -j 1 -DwarningAsError=true CriticalEmbedding/NewBatch04/SphereKoszulAxioms.lean
```

M2's first radial/surface elaboration failures, M3b's first final conditional
simplification, and K5's first adjoint-sum elaboration failure are retained
with their actual nonzero receipts. The corrected sources have separate
successful receipts. No failed or skipped command is counted as successful.
K5's corrected strict proof uses a concretely typed additive adjoint map;
it does not raise a heartbeat limit or disable a linter.

The preceding bridge commit `0a9f473ff233d8252602e940b5ceeca2d47ff7d8` has
passed an isolated empty-build reproduction of the core, continuation,
bridge and repository entry: 3005 jobs, actual exit zero. A fresh native
query also passed for exactly 191 cumulative declarations. All 1147 fixed
snapshot source/configuration files retained their SHA-256 and Git blobs.
READBACK_BRIDGE.json, POST_BRIDGE_INDEPENDENT_AUDIT.md and the two
`post-bridge` receipts record that distinct postpublication check. Successful
compilation of the repository's target-proposition entry is not a proof of
the main theorem.
