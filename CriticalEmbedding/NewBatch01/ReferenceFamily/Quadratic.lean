import CriticalEmbedding.NewBatch01.ReferenceFamily.Chart
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! Preserve the original quadratic detection on the produced reference fiber. -/

noncomputable section

open Set Filter Topology Module
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

variable {D E F Z : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- The actual family selected by the ordinary equations agrees with the given
reference chart and inherits that chart's original nonzero quadratic germs. -/
theorem exists_reference_preserving_quadratic_family
    (R : D × E → F) (σ₀ : Z → E) (Ψ : E → Z) (p₀ : D) (z₀ : Z)
    {O : Set (D × E)} (hO : IsOpen O) (hbase : (p₀,σ₀ z₀) ∈ O)
    (hR : ContDiffOn ℝ ∞ R O) (hσ : AnalyticAt ℝ σ₀ z₀) (hΨ : AnalyticAt ℝ Ψ (σ₀ z₀))
    (hroot : (fun z => R (p₀,σ₀ z)) =ᶠ[𝓝 z₀] 0)
    (hleft : Ψ ∘ σ₀ =ᶠ[𝓝 z₀] id)
    (honto : Function.Surjective (fderiv ℝ (fun x => R (p₀,x)) (σ₀ z₀)))
    (hdim : finrank ℝ E = finrank ℝ F + finrank ℝ Z)
    {B : Set Z} (hB : IsOpen B) (hzB : z₀ ∈ B)
    (hquad : ∀ Q : QuadraticForm ℝ (ℝ × E), Q ≠ 0 → ∀ z ∈ B,
      ¬ (fun y => Q (1,σ₀ y)) =ᶠ[𝓝 z] 0) :
    ∃ (U : Set D) (W : Set Z) (X : Set E) (ψ : D × Z → E),
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen W ∧ z₀ ∈ W ∧ W ⊆ B ∧
      IsOpen X ∧ σ₀ z₀ ∈ X ∧ U ×ˢ X ⊆ O ∧
      ContDiffOn ℝ ∞ ψ (U ×ˢ W) ∧
      (∀ p ∈ U, ∀ z ∈ W, ψ (p,z) ∈ X ∧ R (p,ψ (p,z)) = 0 ∧ Ψ (ψ (p,z)) = z ∧
        ∀ x ∈ X, (R (p,x) = 0 ∧ Ψ x = z) ↔ ψ (p,z) = x) ∧
      (∀ z ∈ W, ψ (p₀,z) = σ₀ z) ∧ AnalyticOnNhd ℝ (fun z => ψ (p₀,z)) W ∧
      ∀ Q : QuadraticForm ℝ (ℝ × E), Q ≠ 0 → ∀ z ∈ W,
        ¬ (fun y => Q (1,ψ (p₀,y))) =ᶠ[𝓝 z] 0 := by
  obtain ⟨U,W,X,ψ,hU,hp,hW,hz,hX,hx,hUX,hsmooth,hpoints,href,han⟩ :=
    exists_reference_preserving_submersion_family R σ₀ Ψ p₀ z₀ hO hbase hR hσ hΨ
      hroot hleft honto hdim
  refine ⟨U,W ∩ B,X,ψ,hU,hp,hW.inter hB,⟨hz,hzB⟩,inter_subset_right,hX,hx,hUX,
    hsmooth.mono (Set.prod_mono Subset.rfl inter_subset_left),
    (fun p hp z hz => hpoints p hp z hz.1),
    (fun z hz => href z hz.1),(fun z hz => han z hz.1),?_⟩
  intro Q hQ z hz hzero
  apply hquad Q hQ z hz.2
  have hread : (fun y => Q (1,ψ (p₀,y))) =ᶠ[𝓝 z] (fun y => Q (1,σ₀ y)) := by
    filter_upwards [hW.mem_nhds hz.1] with y hy
    exact congrArg (fun v : E => Q (1,v)) (href y hy)
  exact hread.symm.trans hzero

end CriticalEmbedding.NewBatch01
