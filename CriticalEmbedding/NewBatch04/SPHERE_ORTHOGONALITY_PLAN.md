# Coordinate rotations and complex monomial orthogonality

This design concerns lines 1681–1689 of the fixed manuscript, commit `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. The claim inventory examined contains 255 Issue 1 comments through `7443125081`. Original window 6's Gram projectors and physical-pencil Gaussian calculations, B03's finite exterior Hilbert and tensor results, and B04's M1/M2 moments have different subjects. M2 supplies the specific ambient Haar measure, unit sphere, normalized probability and diagonal moment used here. The declarations below are frozen before implementation. Their claimed scope is M3a and M3b only; actual successful compilation remains a separate obligation.

Let `E = EuclideanSpace ℂ (Fin m)`, `S = ComplexUnitSphere m`, `μ = complexAmbientHaar m`, and, for `hm : 0 < m`, `ν = complexSphereProbability hm`. The convention for a complex Gram integral is `f_b * conj f_a`, matching `ContinuousMap.inner_toLp`. The dependency graph is

| Output node | Dependencies |
| --- | --- |
| Actual sphere rotation | Coordinate real linear isometry |
| Preservation of the same sphere probability | Ambient Haar preservation, cone formula, sphere rotation |
| Off-diagonal complex Gram integral | Sphere probability preservation, monomial rotation law, actual primitive-root separation |
| All monomial Gram entries | Off-diagonal integral, M2 real diagonal moment |

## M3a. SphereRotations.lean

The reuse agent owns the rotation, its sphere restriction, and preservation of the actual M2 probability.

For `t : Fin m → Circle`, set `R t := LinearIsometryEquiv.piLpCongrRight 2 (fun i => rotation (t i))`. Mathlib's `rotation` is a real linear isometry of ℂ with `rotation u z = (u : ℂ) * z`. Real linearity suffices for the radial cones and the Lebesgue measure. The coordinate formula spells out its action on complex-valued polynomials.

    coordinateRotation (t : Fin m → Circle) : E ≃ₗᵢ[ℝ] E
    coordinateRotation_apply (t : Fin m → Circle) (x : E) (i : Fin m) :
      coordinateRotation t x i = (t i : ℂ) * x i
    sphereRotation (t : Fin m → Circle) : S ≃ₜ S

Use `Homeomorph.subtype` applied to `(coordinateRotation t).toHomeomorph`. Its hypothesis `x ∈ sphere 0 1 ↔ R t x ∈ sphere 0 1` follows from `mem_sphere_zero_iff_norm` and `R.norm_map`. A value of `sphereRotation t` projects to `R t x.val` by definition. These constructions need no positive dimension.

### Preserve the M2 probability measure

    coordinateRotation_measurePreserving (t : Fin m → Circle) :
      MeasurePreserving (coordinateRotation t) μ μ
    sphereRotation_measurePreserving (hm : 0 < m) (t : Fin m → Circle) :
      MeasurePreserving (sphereRotation t) ν ν

1. By M2a, `μ.IsAddHaarMeasure`. Apply `Measure.isAddLeftInvariant_eq_smul μ volume` on the finite-dimensional **real** inner-product space underlying E. It gives `μ = c • volume` for its actual Haar scalar. `LinearIsometryEquiv.measurePreserving` for `R t`, followed by `MeasurePreserving.smul_measure` with that same scalar, gives the first statement. This proof never evaluates the scalar. It also avoids requiring the complex-coordinate `WithLp.toLp` map to preserve canonical volume.
2. For `A : Set S` let `C A := Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A)`, with pointwise real scalar multiplication of sets. Prove the elementary identity `R ⁻¹' C A = C ((sphereRotation t) ⁻¹' A)`. A representative `R x = s • u` on the left yields `x = s • R.symm u` on the right. The reverse implication uses `R.map_smul`, and the real scalar s stays in the same `Ioo` in both directions.
3. For each measurable A, use `Measure.toSphere_apply' μ` on A and its measurable preimage under the sphere homeomorphism. The two expressions have the same finite-dimensional prefactor. The cone identity and `MeasurePreserving.measure_preimage_emb` applied to the ambient homeomorphism give equality of their ambient measures for **any** cone set. This proves `MeasurePreserving (sphereRotation t) μ.toSphere μ.toSphere` by measure extensionality. Finally apply `smul_measure ((μ.toSphere Set.univ)⁻¹)`. This is exactly the normalization used in M2. The probability statement carries `hm : 0 < m`.

## M3b. SphereMonomialOrthogonality.lean

The proof agent owns this consumer of M3a and the M2 diagonal moment.

Use the concrete function `M a x := ∏ i, (x i) ^ (a i)` on E. A single public definition is sufficient for the integrals and for later continuous evaluation. Each coordinate projection is continuous, so the finite product restricts to a continuous function on S.

    complexMonomial (a : HardyIndex m) (x : E) : ℂ := ∏ i, (x i) ^ (a i)
    complexMonomial_rotate (a : HardyIndex m) (t : Fin m → Circle) (x : E) :
      complexMonomial a (coordinateRotation t x) =
        (∏ i, (t i : ℂ) ^ (a i)) * complexMonomial a x
    sphereMonomial_cross_integrable (hm : 0 < m) (a b : HardyIndex m) :
      Integrable (fun u : S => complexMonomial b u.val * star (complexMonomial a u.val)) ν
    sphereMonomial_orthogonal (hm : 0 < m) {a b : HardyIndex m} (h : a ≠ b) :
      (∫ u : S, complexMonomial b u.val * star (complexMonomial a u.val) ∂ν) = 0
    sphereMonomial_gram (hm : 0 < m) (a b : HardyIndex m) :
      (∫ u : S, complexMonomial b u.val * star (complexMonomial a u.val) ∂ν) =
        if a = b then ((hardyMonomialNorm a ^ 2 : ℝ) : ℂ) else 0

On the compact finite-dimensional sphere, the product of the two continuous monomials with conjugation is continuous. Its support has compact closure by `HasCompactSupport.of_compactSpace`. Apply `Continuous.integrable_of_hasCompactSupport` to the actual finite M2 measure to obtain the integrability theorem for all exponents.

For unequal exponents select j with `a j ≠ b j` and take `n := max (a j) (b j) + 1`. The existing `Complex.isPrimitiveRoot_exp n hn` gives an explicit primitive root `z = Complex.exp (2 * Real.pi * Complex.I / n)`. Both exponents are strictly below n, so `IsPrimitiveRoot.pow_inj` gives `z ^ (a j) ≠ z ^ (b j)`. Its unit norm follows from `IsPrimitiveRoot.norm'_eq_one`, so it defines `ζ : Circle`.

Use `t i = if i = j then ζ else 1`. Factor the finite product with `mul_pow` and `Finset.prod_mul_distrib`; the factors containing the phases collapse to `z ^ (a j)` and `z ^ (b j)` by the finite-product single-factor identity. With `I` denoting the target integral, the measure-preserving homeomorphism, `MeasurePreserving.integral_comp` and `integral_const_mul` give `I = (z ^ (b j) * conj (z ^ (a j))) * I`. Since `‖z ^ (a j)‖ = 1`, `Complex.inv_eq_conj` and the separation of the two powers show that the displayed multiplier differs from one. Cancellation in ℂ gives `I = 0`. This works when either exponent is zero and uses no regularity or invariance hypothesis supplied by a caller.

For a = b, rewrite the pointwise product by `Complex.mul_conj'`, `norm_prod`, `norm_pow` and the power laws. It is the complex cast of `complexMonomialSq a u.val`. Pull the cast through the real integral and invoke `sphereProbabilityMonomialMoment hm a`. Use `integral_complex_ofReal` for the passage through the integral.

## M3c. Subsequent polynomial and Hilbert space coordinates

Root owns the prospective consumer of M3b. Apply the Gram formula to the finite monomial expansions to compute inner products of two polynomial evaluations. In `L²(ν;ℂ)`, take the closed submodule generated by these evaluations. This supplies the norm equality and dense range required by `LinearEquiv.extendOfIsometry` for the existing N2 coefficient map and sphere evaluation. This paragraph specifies the next edge, with no M3c implementation in the present claim.

## Pinned source declarations

Paths below are relative to `Mathlib/` at `56a005855ea17e0b0958f73ec801ae140b0a1679`.

| Use | Source and declarations |
| --- | --- |
| Actual coordinate rotations | `Analysis/Complex/Isometry.lean` — root declarations `rotation`, `rotation_apply`. `Analysis/Normed/Lp/PiLp.lean` — `LinearIsometryEquiv.piLpCongrRight`, `LinearIsometryEquiv.piLpCongrRight_apply`. |
| Sphere restriction and both measures | `Topology/Homeomorph/Lemmas.lean` — `Homeomorph.subtype`. `MeasureTheory/Measure/Haar/InnerProductSpace.lean` — `LinearIsometryEquiv.measurePreserving`. `MeasureTheory/Measure/Haar/Unique.lean` — `Measure.isAddLeftInvariant_eq_smul`. `MeasureTheory/Constructions/HaarToSphere.lean` — `Measure.toSphere_apply'`. `Dynamics/Ergodic/MeasurePreserving.lean` — `MeasurePreserving.measure_preimage_emb`, `MeasurePreserving.smul_measure`. |
| Distinguish two powers | `RingTheory/RootsOfUnity/Complex.lean` — `Complex.isPrimitiveRoot_exp`, `IsPrimitiveRoot.norm'_eq_one`. `RingTheory/RootsOfUnity/PrimitiveRoots.lean` — `IsPrimitiveRoot.pow_inj`. `Analysis/Complex/Basic.lean` — `Complex.inv_eq_conj`, `Complex.mul_conj'`. |
| Transfer the integral | `MeasureTheory/Integral/Bochner/Basic.lean` — `MeasurePreserving.integral_comp`, `integral_const_mul`. `MeasureTheory/Function/LocallyIntegrable.lean` — `Continuous.integrable_of_hasCompactSupport`. `MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean` — `integral_complex_ofReal`. M2 supplies the real diagonal moment and its probability normalization. |
