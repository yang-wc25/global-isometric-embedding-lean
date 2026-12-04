module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! Genuine zero-cutoff jets on the unstratified zero set of a nonnegative
smooth scalar, as used at manuscript lines 1232–1236. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Manifold Set Filter

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

/-- At a zero of a nonnegative differentiable cutoff on a boundaryless
manifold its actual differential vanishes. No regularity of the zero set is needed. -/
theorem mfderiv_nonnegativeCutoff_at_zero (ρ : M → ℝ) (x : M)
    (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ x) (hnonneg : ∀ y, 0 ≤ ρ y) (hx : ρ x = 0) :
    mfderiv I 𝓘(ℝ, ℝ) ρ x = 0 := by
  have hmin : IsLocalMin (writtenInExtChartAt I 𝓘(ℝ, ℝ) x ρ) (extChartAt I x x) := by
    apply Filter.Eventually.of_forall
    intro z
    change ρ ((extChartAt I x).symm ((extChartAt I x) x)) ≤ ρ ((extChartAt I x).symm z)
    rw [extChartAt_to_inv, hx]
    exact hnonneg _
  rw [hρ.mfderiv, I.range_eq_univ, fderivWithin_univ, hmin.fderiv_eq_zero]
  simp

/-- On the full zero set, the correction agrees in both value and first
derivative with the identically zero correction used on the larger smooth chart. -/
theorem zeroCutoffProductJet (ρ f : M → ℝ) (x : M)
    (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ x) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hnonneg : ∀ y, 0 ≤ ρ y) (hx : ρ x = 0) :
    ρ x * f x = 0 ∧ mfderiv I 𝓘(ℝ, ℝ) (fun y => ρ y * f y) x = 0 := by
  have hzero := mfderiv_nonnegativeCutoff_at_zero ρ x hρ hnonneg hx
  let dρ : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) ρ x
  let df : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f x
  have hρ' : HasMFDerivAt I 𝓘(ℝ, ℝ) ρ x dρ := hρ.hasMFDerivAt
  have hf' : HasMFDerivAt I 𝓘(ℝ, ℝ) f x df := hf.hasMFDerivAt
  have hp := (hρ'.mul hf').mfderiv
  change mfderiv I 𝓘(ℝ, ℝ) (fun y => ρ y * f y) x = ρ x • df + f x • dρ at hp
  have hd : dρ = 0 := hzero
  refine ⟨by rw [hx, zero_mul], ?_⟩
  ext v
  change (mfderiv I 𝓘(ℝ, ℝ) (fun y => ρ y * f y) x v : ℝ) = 0
  calc
    _ = ρ x * df v + f x * dρ v := congrArg (fun A : TangentSpace I x →L[ℝ] ℝ => A v) hp
    _ = 0 := by simp [hx, hd]

#print axioms mfderiv_nonnegativeCutoff_at_zero
#print axioms zeroCutoffProductJet

end CriticalEmbedding.Coefficients.Continuation
