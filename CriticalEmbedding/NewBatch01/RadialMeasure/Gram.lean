import CriticalEmbedding.NewBatch01.RadialImmersion.Gram
import CriticalEmbedding.NewBatch07.Sublevel.CompactImmersedMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-! Intrinsic measure on the actual compact positive-radius Gram chart. -/

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Set Filter Topology Module MeasureTheory Measure
open scoped ContDiff NNReal ENNReal

namespace CriticalEmbedding.NewBatch01

variable {V S W P Z : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- On the compact positive-radius Gram image, the actual radial chart has a
guarded left inverse and a two-sided intrinsic measure comparison. -/
theorem mixedStress_gram_radial_hausdorff_bounds
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (G : QuadraticForm ℝ (StrongDual ℝ V)) (hG : G.PosDef)
    (σ : Z → P) (Ψ : P → Z)
    {I : Set ℝ} {K : Set Z} (hI : IsCompact I) (hpos : I ⊆ Ioi 0)
    (hK : IsCompact K)
    (hσ : ∀ z ∈ K, ContDiffAt ℝ ∞ σ z)
    (hΨ : ∀ z ∈ K, ContDiffAt ℝ ∞ Ψ (σ z))
    (hleft : ∀ z ∈ K, Ψ ∘ σ =ᶠ[𝓝 z] id) :
    let ξ := fun z => e (1, σ z)
    let ν := fun z => (Real.sqrt (G (ξ z)))⁻¹ • ξ z
    let χ := fun w : ℝ × Z => w.1 • ν w.2
    let π := fun ζ : StrongDual ℝ V => ((e.symm ζ).1)⁻¹ • (e.symm ζ).2
    let Λ := fun ζ : StrongDual ℝ V => (Real.sqrt (G ζ), Ψ (π ζ))
    let T := I ×ˢ K
    finrank ℝ (ℝ × Z) = 1 + finrank ℝ Z ∧
      LeftInvOn Λ χ T ∧ InjOn χ T ∧
      (∀ w ∈ T,
        (fderiv ℝ Λ (χ w)).comp (fderiv ℝ χ w) = ContinuousLinearMap.id ℝ (ℝ × Z) ∧
        Function.Injective (fderiv ℝ χ w)) ∧
      ∀ μ : Measure (ℝ × Z), IsAddHaarMeasure μ →
        let Pχ := (μ.restrict T).map χ
        let M := (Measure.hausdorffMeasure (finrank ℝ (ℝ × Z) : ℝ) :
          Measure (StrongDual ℝ V)).restrict (χ '' T)
        ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧
          Pχ ≤ (a : ℝ≥0∞) • M ∧ M ≤ (b : ℝ≥0∞) • Pχ := by
  let ξ := fun z => e (1, σ z)
  let ν := fun z => (Real.sqrt (G (ξ z)))⁻¹ • ξ z
  let χ := fun w : ℝ × Z => w.1 • ν w.2
  let π := fun ζ : StrongDual ℝ V => ((e.symm ζ).1)⁻¹ • (e.symm ζ).2
  let Λ := fun ζ : StrongDual ℝ V => (Real.sqrt (G ζ), Ψ (π ζ))
  let T := I ×ˢ K
  have hreg (w : ℝ × Z) (hw : w ∈ T) :=
    mixedStress_gram_radial_immersion_at j C e G hG σ Ψ w.2 w.1
      (hpos hw.1) (hσ w.2 hw.2) (hΨ w.2 hw.2) (hleft w.2 hw.2)
  have hinv : LeftInvOn Λ χ T := fun w hw => (hreg w hw).2.2.2.1.eq_of_nhds
  refine ⟨by rw [Module.finrank_prod, Module.finrank_self], hinv, hinv.injOn, ?_, ?_⟩
  · intro w hw
    have h := hreg w hw
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · intro μ hμ
    let : IsAddHaarMeasure μ := hμ
    have hχ (w) (hw : w ∈ T) : ContDiffAt ℝ 1 χ w :=
      (hreg w hw).2.1.of_le (by simp)
    have hΛ (y) (hy : y ∈ χ '' T) : ContDiffAt ℝ 1 Λ y := by
      obtain ⟨w, hw, rfl⟩ := hy
      exact (hreg w hw).2.2.1.of_le (by simp)
    exact NewBatch07.Sublevel.exists_compact_immersed_hausdorff_measure_bounds
      μ χ Λ (hI.prod hK) hχ hΛ hinv

end CriticalEmbedding.NewBatch01
