import CriticalEmbedding.NewBatch08.ForcingSupportedCutoff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A genuine cutoff plateau with an independently chosen, nonzero forcing. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch08

open CriticalEmbedding.Phase1 GlobalEmbedding.Paper

-- The forcing is nonzero at zero and zero elsewhere. No regularity
-- of this forcing is assumed. A smooth bump centered at zero supplies
-- the actual plateau; its derivative at the observer remains in the price.
example {S V W : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (H : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] W)
    (j : S ≃ₗ[ℝ] SymmetricSquare ℝ) (P : ℝ → V) (c : ℝ → StrongDual ℝ ℝ)
    (F : StrongDual ℝ S) (hF : F ≠ 0) (χ : ContDiffBump (0 : ℝ)) (x : ℝ)
    (hP : ContDiffAt ℝ 2 P x) (hc : DifferentiableAt ℝ c x)
    (hinj : Function.Injective (fderiv ℝ P x)) :
    let T := fun y : ℝ ↦ if y = 0 then F else 0
    let Δ := projectedCovectorCoefficient H B j P (fun y ↦ χ y • c y) (T x) x -
      χ x • projectedCovectorCoefficient H B j P c (T x) x
    T 0 ≠ 0 ∧
      Δ = metricRowCoefficient H B (mixedStressCovector j (fderiv ℝ (χ : ℝ → ℝ) x) (c x)) ∧
      ‖Δ‖ ≤ ‖metricRowRightInverse H B‖ * ‖contractionKernelCovectorOperator j.toLinearMap‖ *
        ‖fderiv ℝ (χ : ℝ → ℝ) x‖ * ‖c x‖ := by
  intro T Δ
  have hs : Function.support T ⊆ ({0} : Set ℝ) := by
    intro y hy
    by_contra h
    have hy₀ : y ≠ 0 := h
    exact hy (by simp [T, hy₀])
  have hclosed : tsupport T ⊆ ({0} : Set ℝ) :=
    closure_minimal hs isClosed_singleton
  have hp : ∀ y ∈ tsupport T, χ y = 1 := by
    intro y hy
    have hy₀ : y = 0 := hclosed hy
    subst y
    exact χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
  have hχ : DifferentiableAt ℝ (χ : ℝ → ℝ) x :=
    (χ.contDiffAt (n := 1)).differentiableAt (by norm_num)
  exact ⟨by simpa [T] using hF,
    projectedCovectorCoefficient_cutoff_of_forcing_support H B j P c T χ x hP hc hχ hinj hp,
    norm_projectedCovectorCoefficient_cutoff_le_of_forcing_support H B j P c T χ x
      hP hc hχ hinj hp⟩

#check @projectedCovectorCoefficient_cutoff_of_forcing_support
#check @norm_projectedCovectorCoefficient_cutoff_le_of_forcing_support

#print axioms projectedCovectorCoefficient_cutoff_of_forcing_support
#print axioms norm_projectedCovectorCoefficient_cutoff_le_of_forcing_support

end CriticalEmbedding.NewBatch08
