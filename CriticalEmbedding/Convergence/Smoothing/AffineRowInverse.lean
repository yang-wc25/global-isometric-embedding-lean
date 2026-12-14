import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Recover the affine calibration from the first derivative of a measured
row and a bounded right inverse of its reference row at the same point. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/-- The derivative of the affine correction at the center factors through
the reference row. Composing with its right inverse determines the slope
and bounds its scaled operator norm. -/
theorem affine_row_slope_of_right_inverse {X S Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ref measured : X → S →L[ℝ] Y) (y : X) (L : X →L[ℝ] Y →L[ℝ] Y)
    (inv : Y →L[ℝ] S) {K R M : ℝ}
    (right : Function.RightInverse inv (ref y)) (cap : ‖inv‖ ≤ K)
    (refJet : DifferentiableAt ℝ ref y) (v : ℝ) (hv : 0 ≤ v)
    (refFirst : v * ‖fderiv ℝ ref y‖ ≤ R)
    (first : v * ‖fderiv ℝ measured y‖ ≤ M)
    (jets : fderiv ℝ (fun z => (ContinuousLinearMap.id ℝ Y + L (z-y)).comp (ref z)) y =
      fderiv ℝ measured y) :
    (∀ ξ, L ξ = ((fderiv ℝ measured y - fderiv ℝ ref y) ξ).comp inv) ∧
    v * ‖L‖ ≤ (M + R) * K := by
  let A := fun z : X => ContinuousLinearMap.id ℝ Y + L (z-y)
  let D₁ := fderiv ℝ measured y - fderiv ℝ ref y
  have idy : A y = ContinuousLinearMap.id ℝ Y := by
    simp only [A, sub_self, map_zero, add_zero]
  have dy : HasFDerivAt (fun z : X => z-y) (ContinuousLinearMap.id ℝ X) y :=
    (hasFDerivAt_id y).sub_const y
  have aJet : HasFDerivAt A L y := by
    simpa only [A, Function.comp_def, ContinuousLinearMap.comp_id] using
      (L.hasFDerivAt.comp y dy).const_add (ContinuousLinearMap.id ℝ Y)
  have deriv := (aJet.clm_comp refJet.hasFDerivAt).fderiv
  have exactSlope (ξ : X) : L ξ = (D₁ ξ).comp inv := by
    apply ContinuousLinearMap.ext
    intro w
    have atVector := congrArg (fun m : X →L[ℝ] S →L[ℝ] Y => m ξ (inv w))
      (jets.symm.trans deriv)
    change fderiv ℝ measured y ξ (inv w) =
      A y (fderiv ℝ ref y ξ (inv w)) + L ξ (ref y (inv w)) at atVector
    rw [idy, ContinuousLinearMap.id_apply, right w] at atVector
    change L ξ w = fderiv ℝ measured y ξ (inv w) - fderiv ℝ ref y ξ (inv w)
    rw [atVector, add_sub_cancel_left]
  refine ⟨exactSlope, ?_⟩
  have bound : ‖L‖ ≤ ‖D₁‖ * ‖inv‖ := by
    apply L.opNorm_le_bound (mul_nonneg (norm_nonneg D₁) (norm_nonneg inv))
    intro ξ
    calc
      ‖L ξ‖ = ‖(D₁ ξ).comp inv‖ := congrArg norm (exactSlope ξ)
      _ ≤ ‖D₁ ξ‖ * ‖inv‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖D₁‖ * ‖ξ‖) * ‖inv‖ :=
        mul_le_mul_of_nonneg_right (D₁.le_opNorm ξ) (norm_nonneg inv)
      _ = (‖D₁‖ * ‖inv‖) * ‖ξ‖ := mul_right_comm _ _ _
  have ds : v * ‖D₁‖ ≤ M + R := by
    calc
      _ ≤ v * (‖fderiv ℝ measured y‖ + ‖fderiv ℝ ref y‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le (fderiv ℝ measured y) (fderiv ℝ ref y)) hv
      _ = v * ‖fderiv ℝ measured y‖ + v * ‖fderiv ℝ ref y‖ := mul_add _ _ _
      _ ≤ M + R := add_le_add first refFirst
  calc
    v * ‖L‖ ≤ v * (‖D₁‖ * ‖inv‖) := mul_le_mul_of_nonneg_left bound hv
    _ = (v * ‖D₁‖) * ‖inv‖ := (mul_assoc _ _ _).symm
    _ ≤ (M + R) * K :=
      mul_le_mul ds cap (norm_nonneg inv) ((mul_nonneg hv (norm_nonneg D₁)).trans ds)

#print axioms affine_row_slope_of_right_inverse

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
