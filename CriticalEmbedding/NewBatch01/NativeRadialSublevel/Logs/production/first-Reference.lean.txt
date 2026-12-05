import CriticalEmbedding.NewBatch01.NativeSublevel.Reference
import CriticalEmbedding.NewBatch01.RadialFamilySublevel.Gram

/-! Uniform positive-radius sublevel estimates for the prescribed tangent cometric. -/

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Bundle Manifold
open Set Filter Topology Module MeasureTheory Measure
open scoped ContDiff NNReal ENNReal

namespace CriticalEmbedding.NewBatch01

variable {D E F Z V S Y M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [Nontrivial Z] [MeasurableSpace Z] [BorelSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

/-- The prescribed cometric and one reference-preserving family give uniform angular,
radial-model and Hausdorff image estimates on the original closed guard. -/
theorem exists_reference_family_tangent_cometric_radial_sublevel_guard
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
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V
      (TangentSpace 𝓘(ℝ, V) : M → Type _))
    (x : D → M) {P : Set D} (hP : IsOpen P) (hpP : p₀ ∈ P)
    (hx : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ x P) :
    let Fₜ := (TangentSpace 𝓘(ℝ, V) : M → Type _)
    let i := x p₀
    let P' := P ∩ x ⁻¹' (trivializationAt V Fₜ i).baseSet
    let A := fun p : D => ContinuousLinearMap.inCoordinates V Fₜ
      (StrongDual ℝ V) (fun y => StrongDual ℝ (Fₜ y))
      i (x p) i (x p) (g.inner (x p))
    let G := fun p : D => LinearMap.BilinMap.toQuadraticMap
      (CriticalEmbedding.Phase1.dualMetricInCoordinates (A p)).toLinearMap₁₂
    IsOpen P' ∧ p₀ ∈ P' ∧
    (∀ p ∈ P', (G p).PosDef ∧ ∀ η : StrongDual ℝ V, G p η = η ((A p).inverse η)) ∧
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
        ∃ V₀ : Set D, IsOpen V₀ ∧ p₀ ∈ V₀ ∧ V₀ ⊆ U ∩ P' ∧
          let ξ := fun w : D × Z => e (1, ψ w)
          let ν := fun w : D × Z => (Real.sqrt (G w.1 (ξ w)))⁻¹ • ξ w
          (∀ p ∈ V₀, ∀ z ∈ W, G p (ν (p, z)) = 1 ∧
            (mixedStressPencil j C (ν (p, z))).ker = (mixedStressPencil j C (ξ (p, z))).ker) ∧
          ∀ T : Set D, IsCompact T → T ⊆ V₀ →
            ∀ μ : Measure Z, IsAddHaarMeasure μ →
              ∃ (C₀ ε : ℝ) (N : ℕ), 0 < C₀ ∧ 0 < ε ∧ 0 < N ∧
                (∀ p ∈ T, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                  homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                    ∀ t : ℝ, 0 < t → t < ε →
                      μ {z ∈ K | |Q (ν (p, z))| ≤ t} ≤
                        ENNReal.ofReal (C₀ * t ^ ((N : ℝ)⁻¹))) ∧
                ∀ I : Set ℝ, IsCompact I → I ⊆ Ioi 0 →
                  let χ := fun p : D => fun w : ℝ × Z => w.1 • ν (p, w.2)
                  let J := I ×ˢ K
                  let Marea := fun p : D =>
                    (Measure.hausdorffMeasure (finrank ℝ (ℝ × Z) : ℝ) :
                      Measure (StrongDual ℝ V)).restrict (χ p '' J)
                  ∃ mRad : ℝ, 0 < mRad ∧ (∀ ρ ∈ I, mRad ≤ ρ ^ 2) ∧
                    0 < mRad * ε ∧
                    ∀ η : Measure (ℝ × Z), IsAddHaarMeasure η →
                      ∃ (B₁ : ℝ) (b : ℝ≥0), 0 < B₁ ∧ 0 < b ∧
                        ∀ p ∈ T, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                          homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                            ∀ t : ℝ, 0 < t → t < mRad * ε →
                              η {w ∈ J | |Q (χ p w)| ≤ t} ≤
                                  ENNReal.ofReal (B₁ * t ^ ((N : ℝ)⁻¹)) ∧
                                Marea p {ζ | |Q ζ| ≤ t} ≤
                                  ENNReal.ofReal (((b : ℝ) * B₁) * t ^ ((N : ℝ)⁻¹)) := by
  intro Fₜ i P' A G
  obtain ⟨hP', hpP', hnative, U, W, X, ψ, hU, hpU, hW, hzW, hWB, hX, hxX,
    hUX, hψ, hpoints, href, han, hgerm, δ, hδ, hK, hKW, V₀, hV₀, hpV₀,
    hVsub, hphysical, hbound⟩ :=
    exists_reference_family_tangent_cometric_sublevel_guard R σ₀ Ψ p₀ z₀ hO hbase hR
      hσ hΨ hroot hleft honto hdim hB hzB hquad j C e g x hP hpP hx
  refine ⟨hP', hpP', hnative, U, W, X, ψ, hU, hpU, hW, hzW, hWB, hX, hxX,
    hUX, hψ, hpoints, href, han, hgerm, δ, hδ, hK, hKW, V₀, hV₀, hpV₀,
    hVsub, hphysical, ?_⟩
  have hchart : MapsTo x P' (trivializationAt V Fₜ i).baseSet := fun _ h => h.2
  have hx' : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ x P' := hx.mono inter_subset_left
  obtain ⟨_, hcoeff⟩ := tangentChart_cometric_posDef_and_contDiffOn_coefficients
    g i x hx' hchart (e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap
  let O₁ := V₀ ×ˢ W
  have hO₁ : IsOpen O₁ := hV₀.prod hW
  have hψ₁ : ContDiffOn ℝ ∞ ψ O₁ :=
    hψ.mono (Set.prod_mono (hVsub.trans inter_subset_left) Subset.rfl)
  have hcoeff₁ : ContDiffOn ℝ ∞ (fun w : D × Z => quadraticCoefficientFunctional
      ((G w.1).comp (e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap)) O₁ :=
    hcoeff.comp contDiffOn_fst (fun _ hw => (hVsub hw.1).2)
  intro T hT hTV μ hμ
  obtain ⟨C₀, ε, N, hC₀, hε, hN, hangular⟩ := hbound T hT hTV μ hμ
  refine ⟨C₀, ε, N, hC₀, hε, hN, hangular, ?_⟩
  have hguard : T ×ˢ Metric.closedBall z₀ δ ⊆ interior O₁ := by
    rw [hO₁.interior_eq]
    exact Set.prod_mono hTV hKW
  obtain ⟨_, hradial⟩ := mixedStress_gram_family_radial_model_and_image_sublevel_bound
    j C e G ψ hT hK hguard hψ₁ hcoeff₁ (fun w hw => (hnative w.1 (hVsub hw.1).2).1)
  intro I hI hpos
  obtain ⟨mRad, hmRad, hmI, htransfer⟩ := hradial I hI hpos
  exact ⟨mRad, hmRad, hmI, htransfer μ hμ C₀ ε N hC₀ hε hN hangular⟩

end CriticalEmbedding.NewBatch01
