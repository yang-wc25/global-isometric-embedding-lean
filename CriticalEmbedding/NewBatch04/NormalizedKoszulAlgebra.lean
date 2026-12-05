module

public import CriticalEmbedding.NewBatch04.PolynomialHardyTensor

/-! Square zero for the actual shift differential on its entire algebraic domain. -/

@[expose] public section

noncomputable section

namespace CriticalEmbedding.NewBatch04

open scoped TensorProduct

/-- The normalized differential squares to zero on every tensor, not only polynomial images. -/
theorem normalizedKoszulDelta_square (m : ℕ) :
    (normalizedKoszulDelta m).comp (normalizedKoszulDelta m) = 0 := by
  apply TensorProduct.ext'
  intro x ω
  simp only [LinearMap.comp_apply, normalizedKoszulDelta_tmul, map_sum, LinearMap.zero_apply]
  let term (i j : Fin m) :=
    (hardyShift j (hardyShift i x)) ⊗ₜ[ℂ] exteriorContract j (exteriorContract i ω)
  change (∑ i, ∑ j, term i j) = 0
  have swap (i j : Fin m) : term i j = -term j i := by
    have h := congrArg (fun A : HardySpace m →L[ℂ] HardySpace m => A x)
      (hardyShift_comp_comm j i)
    change hardyShift j (hardyShift i x) = hardyShift i (hardyShift j x) at h
    change _ ⊗ₜ[ℂ] _ = -(_ ⊗ₜ[ℂ] _)
    rw [exteriorContract_anticommute j i, TensorProduct.tmul_neg, h]
  have hs : (∑ i, ∑ j, term i j) = -(∑ i, ∑ j, term i j) := by
    calc
      (∑ i, ∑ j, term i j) = ∑ i, ∑ j, -term j i := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_congr rfl fun j _ => swap i j
      _ = -(∑ i, ∑ j, term i j) := by
        simp only [Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
  have hzero : (2 : ℂ) • (∑ i, ∑ j, term i j) = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact hs
  exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)

end CriticalEmbedding.NewBatch04
