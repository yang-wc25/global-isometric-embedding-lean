import CriticalEmbedding.NewBatch01.ReferenceFamily.Quadratic
import CriticalEmbedding.NewBatch01.FamilySublevel.Gram

/-! A compact Gram-unit sublevel guard for the same implicit reference family. -/

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Set Filter Topology Module MeasureTheory Measure
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

variable {D E F Z V S Y : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [Nontrivial Z] [MeasurableSpace Z] [BorelSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Produce the reference-preserving material family and one compact angular guard
for its normalized original quadratic estimates. -/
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
                        ENNReal.ofReal (C₀ * t ^ ((A : ℝ)⁻¹)) := by
  obtain ⟨U, W, X, ψ, hU, hpU, hW, hzW, hWB, hX, hxX, hUX, hψ, hpoints, href, han, hgerm⟩ :=
    exists_reference_preserving_quadratic_family R σ₀ Ψ p₀ z₀ hO hbase hR hσ hΨ
      hroot hleft honto hdim hB hzB hquad
  have hphysical (Q : QuadraticForm ℝ (StrongDual ℝ V)) (hQ : Q ≠ 0) (z) (hz : z ∈ W) :
      ¬ (fun y => Q (e (1, ψ (p₀, y)))) =ᶠ[𝓝 z] 0 := by
    have hne : Q.comp e.toLinearMap ≠ 0 := by
      intro hzero
      apply hQ
      ext x
      obtain ⟨a, rfl⟩ := e.surjective x
      exact congrArg (fun q : QuadraticForm ℝ (ℝ × E) => q a) hzero
    exact hgerm (Q.comp e.toLinearMap) hne z hz
  obtain ⟨δ, hδ, hKW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds hzW)
  let K := Metric.closedBall z₀ δ
  let := FiniteDimensional.proper ℝ Z
  have hK : IsCompact K := isCompact_closedBall z₀ δ
  let O' := (U ∩ P) ×ˢ W
  have hO' : IsOpen O' := (hU.inter hP).prod hW
  have hguard : {p₀} ×ˢ K ⊆ O' := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    have hpp : p = p₀ := hp
    subst p
    exact ⟨⟨hpU, hpP⟩, hKW hz⟩
  have hψ' : ContDiffOn ℝ ∞ ψ O' := hψ.mono (Set.prod_mono inter_subset_left Subset.rfl)
  have hcoeff' : ContDiffOn ℝ ∞ (fun w : D × Z => quadraticCoefficientFunctional
      ((G w.1).comp (e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap)) O' :=
    hcoeff.comp contDiffOn_fst (fun _ hw => hw.1.2)
  obtain ⟨V₁, hV₁, hpV₁, _, hbound⟩ :=
    exists_persistent_gram_unit_mixedStress_sublevel_bound j C e G ψ p₀ hK hO' hguard
      hψ' hcoeff' (fun w hw => hG w.1 hw.1.2)
      (fun z hz => han z (hKW hz)) (fun Q hQ z hz => hphysical Q hQ z (hKW hz))
  let V₀ := V₁ ∩ (U ∩ P)
  refine ⟨U, W, X, ψ, hU, hpU, hW, hzW, hWB, hX, hxX, hUX, hψ,
    hpoints, href, han, hphysical, δ, hδ, hK, hKW,
    V₀, hV₁.inter (hU.inter hP), ⟨hpV₁, hpU, hpP⟩, inter_subset_right, ?_, ?_⟩
  · intro p hp z _
    have h := mixedStress_gram_unit_readings j C e (G p) (hG p hp.2.2) (ψ (p, z))
    exact ⟨h.2.1, h.2.2.1⟩
  · intro T hT hTV μ hμ
    exact hbound T hT (hTV.trans inter_subset_left) μ hμ

end CriticalEmbedding.NewBatch01
