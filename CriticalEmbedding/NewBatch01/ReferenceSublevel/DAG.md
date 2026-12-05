# AH19 reference-preserving material family with uniform angular sublevel decay

The review covers main f955 and the 360 Issue 1 comments through 7444617356.
This is an interface proposal for root review. The only proposed production
file is ReferenceSublevel/Gram.lean, with one public declaration. The
ReferenceFamily and FamilySublevel release inventories stay separate.

## Mathematical dependency graph

| Input | Data retained or produced |
| --- | --- |
| AH18b `exists_reference_preserving_quadratic_family` | Choose ψ, U, W and X once. Keep the equations, the local uniqueness test on X, equality to σ₀ on the reference slice, reference analyticity and all original quadratic germs. |
| Finite-dimensional angular model | Choose δ > 0 at z₀ with K = closedBall z₀ δ contained in W. The same K is compact and contains its center. |
| Material Gram coefficient map | On the independently supplied open P containing p₀, the actual coefficient functional of G is smooth and G is positive definite. Projection onto D transfers coefficient smoothness to (U ∩ P) × W. The existing ψ is jointly smooth on this set. |
| AH17 `exists_persistent_gram_unit_mixedStress_sublevel_bound` | Apply once to this ψ and K with open domain (U ∩ P) × W. Pull each original nonzero quadratic back by the specified equivalence e. Surjectivity of e proves the pullback nonzero and transfers the reference germs. |
| AH11 `mixedStress_gram_unit_readings` | For the same ξ and ν at all p in the resulting V and z in W, keep the actual Gram-unit equation and the original mixed-stress kernel identity. |

The reference solution neighborhood U stays visible. The smaller material
neighborhood V is chosen after the angular guard and before a compact
material set T or measure μ. Intersecting the AH17 neighborhood with U ∩ P
gives the explicit inclusion needed for all shell readings. The unchanged
guard and same map then serve every T and μ. The uniqueness equivalence
concerns each p ∈ U, z ∈ W and candidate x ∈ X.

## Proposed public signature

The declaration lives in CriticalEmbedding.NewBatch01 with the same opens as
FamilySublevel/Gram.lean and the Module namespace. Y denotes the mixed-stress
operator codomain. The variable W below denotes the angular open set.

```lean
variable {D E F Z V S Y : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [Nontrivial Z] [MeasurableSpace Z] [BorelSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem exists_reference_family_gram_unit_sublevel_guard
    (R : D × E → F) (σ₀ : Z → E) (Ψ : E → Z) (p₀ : D) (z₀ : Z)
    {O : Set (D × E)} (hO : IsOpen O) (hbase : (p₀, σ₀ z₀) ∈ O)
    (hR : ContDiffOn ℝ ∞ R O)
    (hσ : AnalyticAt ℝ σ₀ z₀) (hΨ : AnalyticAt ℝ Ψ (σ₀ z₀))
    (hroot : (fun z => R (p₀, σ₀ z)) =ᶠ[𝓝 z₀] 0)
    (hleft : Ψ ∘ σ₀ =ᶠ[𝓝 z₀] id)
    (honto : Function.Surjective (fderiv ℝ (fun x => R (p₀, x)) (σ₀ z₀)))
    (hdim : finrank ℝ E = finrank ℝ F + finrank ℝ Z)
    {B : Set Z} (hB : IsOpen B) (hzB : z₀ ∈ B)
    (hquad : ∀ Q : QuadraticForm ℝ (ℝ × E), Q ≠ 0 → ∀ z ∈ B,
      ¬ (fun y => Q (1, σ₀ y)) =ᶠ[𝓝 z] 0)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] Y)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V) (G : D → QuadraticForm ℝ (StrongDual ℝ V))
    {P : Set D} (hP : IsOpen P) (hpP : p₀ ∈ P)
    (hcoeff : ContDiffOn ℝ ∞ (fun p : D => quadraticCoefficientFunctional
      ((G p).comp (e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap)) P)
    (hG : ∀ p ∈ P, (G p).PosDef) :
    ∃ (U : Set D) (W : Set Z) (X : Set E) (ψ : D × Z → E),
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen W ∧ z₀ ∈ W ∧ W ⊆ B ∧
      IsOpen X ∧ σ₀ z₀ ∈ X ∧ U ×ˢ X ⊆ O ∧
      ContDiffOn ℝ ∞ ψ (U ×ˢ W) ∧
      (∀ p ∈ U, ∀ z ∈ W, ψ (p, z) ∈ X ∧ R (p, ψ (p, z)) = 0 ∧
        Ψ (ψ (p, z)) = z ∧ ∀ x ∈ X, (R (p, x) = 0 ∧ Ψ x = z) ↔ ψ (p, z) = x) ∧
      (∀ z ∈ W, ψ (p₀, z) = σ₀ z) ∧ AnalyticOnNhd ℝ (fun z => ψ (p₀, z)) W ∧
      (∀ Q : QuadraticForm ℝ (StrongDual ℝ V), Q ≠ 0 → ∀ z ∈ W,
        ¬ (fun y => Q (e (1, ψ (p₀, y)))) =ᶠ[𝓝 z] 0) ∧
      ∃ δ : ℝ, 0 < δ ∧
        let K := Metric.closedBall z₀ δ
        IsCompact K ∧ K ⊆ W ∧
        ∃ V₀ : Set D, IsOpen V₀ ∧ p₀ ∈ V₀ ∧ V₀ ⊆ U ∩ P ∧
          let ξ := fun w : D × Z => e (1, ψ w)
          let ν := fun w : D × Z => (Real.sqrt (G w.1 (ξ w)))⁻¹ • ξ w
          (∀ p ∈ V₀, ∀ z ∈ W, G p (ν (p, z)) = 1 ∧
            (mixedStressPencil j C (ν (p, z))).ker = (mixedStressPencil j C (ξ (p, z))).ker) ∧
          ∀ T : Set D, IsCompact T → T ⊆ V₀ →
            ∀ μ : Measure Z, IsAddHaarMeasure μ →
              ∃ (C₀ ε : ℝ) (A : ℕ), 0 < C₀ ∧ 0 < ε ∧ 0 < A ∧
                ∀ p ∈ T, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                  homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                    ∀ t : ℝ, 0 < t → t < ε →
                      μ {z ∈ K | |Q (ν (p, z))| ≤ t} ≤
                        ENNReal.ofReal (C₀ * t ^ ((A : ℝ)⁻¹))
```

The vertical differential in the hypotheses is the differential of the
supplied equation R itself. The physical Schur equation, its identification
with the chosen corank locus, and its transversality belong to their original
producers. Parameter-uniform Hausdorff comparison belongs to B07 HD5/6.
The integral estimate here uses the model Haar measure μ and the specified
normalized covectors. The source and all compile and publication gates
remain pending at the proposal stage.
