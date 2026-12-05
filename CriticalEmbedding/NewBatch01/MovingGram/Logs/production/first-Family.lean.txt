import CriticalEmbedding.NewBatch01.MovingPencil.Family
import CriticalEmbedding.NewBatch01.NativeGram.Tangent
import CriticalEmbedding.NewBatch01.GramFamily.Smooth

/-! Prescribed-cometric normalization of one moving-kernel coordinate pencil. -/

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Bundle Manifold
open Set Module
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

variable {D E Z V S Y M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

set_option maxSynthPendingDepth 4 in
/-- The chosen material chart carries the raw and Gram-unit operator fields with their
actual moving physical kernels and smooth dependence on materials and angles. -/
theorem tangent_cometric_on_moving_kernel_chart
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (B : D → S →L[ℝ] Y) (p₀ : D)
    (c : KernelAtlasChart B (B p₀).ker p₀)
    (L : D → StrongDual ℝ V →L[ℝ] StrongDual ℝ V →L[ℝ] (B p₀).ker)
    (hL : ContDiffOn ℝ ∞ L c.domain)
    (hframe : ∀ p ∈ c.domain, ∀ α : StrongDual ℝ V,
      L p α = (InnerProductSpace.toDual ℝ (B p₀).ker).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (coordinatePencilOperator j α (c.inclusion p)) ∧
      (L p α).ker = (mixedStressPencil j (B p) α).ker)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V
      (TangentSpace 𝓘(ℝ, V) : M → Type _))
    (x : D → M) {P : Set D} (hP : IsOpen P) (hpP : p₀ ∈ P)
    (hx : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ x P)
    (σ : D × Z → E) {U : Set D} {W : Set Z}
    (hU : IsOpen U) (hpU : p₀ ∈ U) (hσ : ContDiffOn ℝ ∞ σ (U ×ˢ W)) :
    let Fₜ := (TangentSpace 𝓘(ℝ, V) : M → Type _)
    let i := x p₀
    let P' := P ∩ x ⁻¹' (trivializationAt V Fₜ i).baseSet
    let A := fun p : D => ContinuousLinearMap.inCoordinates V Fₜ
      (StrongDual ℝ V) (fun y => StrongDual ℝ (Fₜ y))
      i (x p) i (x p) (g.inner (x p))
    let G := fun p : D => LinearMap.BilinMap.toQuadraticMap
      (CriticalEmbedding.Phase1.dualMetricInCoordinates (A p)).toLinearMap₁₂
    let U₁ := (U ∩ c.domain) ∩ P'
    let ξ := fun q : D × Z => e (1, σ q)
    let a := fun q : D × Z => (Real.sqrt (G q.1 (ξ q)))⁻¹
    let ν := fun q : D × Z => a q • ξ q
    IsOpen U₁ ∧ p₀ ∈ U₁ ∧
      (∀ p ∈ P', (G p).PosDef ∧ ∀ ζ : StrongDual ℝ V, G p ζ = ζ ((A p).inverse ζ)) ∧
      ContDiffOn ℝ ∞ ν (U₁ ×ˢ W) ∧
      ContDiffOn ℝ ∞ (fun q : D × Z => L q.1 (ξ q)) (U₁ ×ˢ W) ∧
      ContDiffOn ℝ ∞ (fun q : D × Z => L q.1 (ν q)) (U₁ ×ˢ W) ∧
      ∀ q ∈ U₁ ×ˢ W,
        0 < G q.1 (ξ q) ∧ G q.1 (ν q) = 1 ∧
        L q.1 (ν q) = a q • L q.1 (ξ q) ∧
        L q.1 (ν q) =
          (InnerProductSpace.toDual ℝ (B p₀).ker).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (coordinatePencilOperator j (ν q) (c.inclusion q.1)) ∧
        (L q.1 (ν q)).ker = (mixedStressPencil j (B q.1) (ν q)).ker ∧
        (mixedStressPencil j (B q.1) (ν q)).ker =
          (mixedStressPencil j (B q.1) (ξ q)).ker ∧
        (L q.1 (ξ q)).ker = (mixedStressPencil j (B q.1) (ξ q)).ker ∧
        ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), Q (ν q) = (G q.1 (ξ q))⁻¹ * Q (ξ q) := by
  intro Fₜ i P' A G U₁ ξ a ν
  have hP' : IsOpen P' :=
    hx.continuousOn.isOpen_inter_preimage hP (trivializationAt V Fₜ i).open_baseSet
  have hpP' : p₀ ∈ P' := ⟨hpP, mem_baseSet_trivializationAt V Fₜ i⟩
  have hx' : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ x P' := hx.mono inter_subset_left
  have hchart : MapsTo x P' (trivializationAt V Fₜ i).baseSet := fun _ hp => hp.2
  obtain ⟨hnative, hcoeff⟩ := tangentChart_cometric_posDef_and_contDiffOn_coefficients
    g i x hx' hchart (e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap
  have hsub : U₁ ⊆ U := fun _ hp => hp.1.1
  have hσ' := hσ.mono (Set.prod_mono hsub (Subset.rfl : W ⊆ W))
  have hcoeff' : ContDiffOn ℝ ∞ (fun q : D × Z => quadraticCoefficientFunctional
      ((G q.1).comp (e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap)) (U₁ ×ˢ W) :=
    hcoeff.comp contDiffOn_fst (fun _ hq => hq.1.2)
  have hpos : ∀ q ∈ U₁ ×ˢ W, (G q.1).PosDef := fun q hq => (hnative q.1 hq.1.2).1
  have hν : ContDiffOn ℝ ∞ ν (U₁ ×ˢ W) :=
    (mixedStress_gram_family_contDiffOn j (B p₀) e G σ hσ' hcoeff' hpos).1
  have hξ : ContDiffOn ℝ ∞ ξ (U₁ ×ˢ W) :=
    e.contDiff.comp_contDiffOn (contDiffOn_const.prodMk hσ')
  have hL' : ContDiffOn ℝ ∞ (fun q : D × Z => L q.1) (U₁ ×ˢ W) :=
    hL.comp contDiffOn_fst (fun _ hq => hq.1.1.2)
  refine ⟨(hU.inter c.isOpen_domain).inter hP', ⟨⟨hpU, c.center_mem⟩, hpP'⟩,
    hnative, hν, hL'.clm_apply hξ, hL'.clm_apply hν, ?_⟩
  intro q hq
  obtain ⟨hpositive, hunit, hker, hQ⟩ :=
    mixedStress_gram_unit_readings j (B q.1) e (G q.1) (hpos q hq) (σ q)
  obtain ⟨hcoord, hnormalized⟩ := hframe q.1 hq.1.1.2 (ν q)
  exact ⟨hpositive, hunit, (L q.1).map_smul (a q) (ξ q), hcoord, hnormalized, hker,
    (hframe q.1 hq.1.1.2 (ξ q)).2, hQ⟩

end CriticalEmbedding.NewBatch01
