import CriticalEmbedding.ThirdBatch02.ProjectedImmersion.Local

/-! Check the common projection on one open chart, including the Euclidean target of dimension 2n. -/

open MeasureTheory
open scoped ContDiff

namespace CriticalEmbedding.ThirdBatch02

example {p : ℕ} {E F Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (e : (Fin p → ℝ) ≃L[ℝ] (F →L[ℝ] Y))
    (hY : Module.finrank ℝ Y = 2 * Module.finrank ℝ E)
    {U : Set E} (hU : IsOpen U) (f : E → F)
    (hf : ContDiffOn ℝ ∞ f U)
    (hi : ∀ x ∈ U, Function.Injective (fderiv ℝ f x)) :
    ∀ᵐ t : (Fin p → ℝ) ∂volume, ∀ x ∈ U,
      Function.Injective (fderiv ℝ ((e t) ∘ f) x) :=
  ae_injective_fderiv_linear_postcomp_of_finrank_eq_twice e hY hU f hf hi

example {n N : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (hf : ContDiffOn ℝ ∞ f U)
    (hi : ∀ x ∈ U, Function.Injective (fderiv ℝ f x)) :
    ∃ A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)),
      ∀ x ∈ U, Function.Injective (fderiv ℝ (A ∘ f) x) := by
  let P := EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n))
  let p := Module.finrank ℝ P
  let e : (Fin p → ℝ) ≃L[ℝ] P := ContinuousLinearEquiv.ofFinrankEq (by simp [p])
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n))) =
      2 * Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simp
  obtain ⟨t, ht⟩ := (ae_injective_fderiv_linear_postcomp_of_finrank_eq_twice
    e hdim hU f hf hi).exists
  exact ⟨e t, ht⟩

end CriticalEmbedding.ThirdBatch02

#check @CriticalEmbedding.ThirdBatch02.ae_injective_fderiv_linear_postcomp_of_finrank_eq_twice
#print axioms CriticalEmbedding.ThirdBatch02.ae_injective_fderiv_linear_postcomp_of_finrank_eq_twice
