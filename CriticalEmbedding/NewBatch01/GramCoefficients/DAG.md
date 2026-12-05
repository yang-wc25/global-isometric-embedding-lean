# AH21 · finite scalar readings of a Gram family

This pre-implementation graph proposes one production file,
`GramCoefficients/FiniteReadings.lean`, and one public theorem in
`CriticalEmbedding.NewBatch01`. Claim review and registration precede
implementation.

## Proposed public statement

```lean
open scoped ContDiff

theorem contDiffOn_quadraticCoefficientFunctional_comp_iff_basis_readings
    {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [AddCommMonoid H] [Module ℝ H] {m : ℕ} {n : ℕ∞ω}
    (G : P → QuadraticForm ℝ H) (T : (Fin m → ℝ) →ₗ[ℝ] H) {O : Set P} :
    let b := fun i : Fin m => T (Pi.single i 1)
    ContDiffOn ℝ n (fun p => quadraticCoefficientFunctional ((G p).comp T)) O ↔
      (∀ i, ContDiffOn ℝ n (fun p => G p (b i)) O) ∧
      (∀ i j, i < j → ContDiffOn ℝ n (fun p => G p (b i + b j)) O)
```

Here `H` has the algebraic typeclasses used by `QuadraticForm` and
`QuadraticMap.comp`. The linear map `T` carries the coordinate axes
into the physical space. Its image vectors may be dependent. Its image may
be a proper subspace of `H`. The conclusion controls the coefficients of
the pullback by this particular `T`.

There are exactly (m+m(m-1)/2=m(m+1)/2) indexed scalar readings.
The first family has one reading per coordinate axis. The second has
one per strictly ordered index pair. For a degenerate `T` the resulting
physical readings can coincide. With `m = 0` both tests are vacuous and
the coefficient functional is the empty sum. With `m = 1` there is only
the diagonal reading. If `T = 0` all the physical evaluations and the
pullback vanish, for every `m`. The claim includes arbitrary `O`, arbitrary
material dimension and every Mathlib order `n : ℕ∞ω`, including zero,
finite orders, smooth order `∞` and analytic order `ω`. It places no
regularity or norm on the algebraic space of quadratic forms.

## Proof and direct dependencies

1. For fixed `v : Fin m → ℝ`, evaluate the given coefficient family at the
   fixed outer product `fun ij => v ij.1 * v ij.2`. Apply
   `ContDiffOn.clm_apply` with a constant argument. Published
   `quadraticCoefficientFunctional_apply_outer` identifies the result
   with `G p (T v)`. Use an axis or a sum of two axes to get both families
   of readings.
2. For the converse put `q p := (G p).comp T`. Mathlib
   `QuadraticForm.toMatrix'` and `LinearMap.toMatrix₂'_apply` identify
   each matrix entry with the associated form on two axes. The diagonal
   is `G p (b i)` by `QuadraticMap.associated_eq_self_apply`. For
   `i < j`, `QuadraticMap.associated_apply` expresses the entry as one
   half of `G p (b i + b j) − G p (b i) − G p (b j)`. All subtraction
   and polar-form operations here take place over the real coordinate
   model and the real scalar outputs. The lower-triangular entries follow
   from `QuadraticForm.isSymm_toMatrix'`.
3. Unfold `quadraticCoefficientFunctional` to its published finite
   expansion in fixed coordinate projections. Use two `ContDiffOn.sum`
   calls and smooth scalar multiplication to assemble the coefficient
   family. The same operations preserve every proposed regularity order.

Published `FiniteJet.lean` defines the coefficient functional and proves
entrywise matrix continuity implies continuity in the operator norm.
`QuadraticDetection.lean` proves uniqueness from basis evaluations.
Mathlib `contDiffOn_clm_apply` tests arbitrary vectors against a continuous
linear map. The original `GlobalEmbedding.Paper.smooth_frame_gram_coefficients`
proves regularity of the frame coefficient map `(A* A)⁻¹ A*`.
`Phase1.contMDiffAt_bilinear_bundle_of_chart_evaluations` works with
bilinear bundle-section readings at all pairs of constant chart vectors.
The proposed finite test applies directly to genuine quadratic values.

## Consumption

In the existing projective coordinates take
`T = (e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap`.
Smoothness of the finite material readings gives exactly the coefficient
hypothesis in AH19. Pullback along the first projection, or direct
application with `P = D × Z`, gives the coefficient input of AH16 and
AH17. The caller supplies the actual material Gram family, its scalar
regularity, and the separate positive-definiteness certificate required
by the radial normalization theorems.
