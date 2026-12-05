import CriticalEmbedding.NewBatch09.Normal.ProjectedHessianPair
import CriticalEmbedding.Installation.DonorJets

/-! The absolute normalized second-form row of one ambient column, with
both tangent slots retained. Its evaluations are the original native
donor readings with the modeled coefficient set to zero. -/

noncomputable section
open Set GlobalEmbedding.Paper
open scoped ContDiff

namespace CriticalEmbedding.NewBatch09

open CriticalEmbedding.Installation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {n N : ℕ}

local notation "Hess" => E n →L[ℝ] E n →L[ℝ] E N
local notation "Form" => E n →L[ℝ] E n →L[ℝ] ℝ

private local instance mapNorm : NormedAddCommGroup (E n →L[ℝ] E N) := inferInstance
private local instance mapSpace : NormedSpace ℝ (E n →L[ℝ] E N) := inferInstance
private local instance hessNorm : NormedAddCommGroup Hess := ContinuousLinearMap.toNormedAddCommGroup
private local instance hessSpace : NormedSpace ℝ Hess := inferInstance
private local instance dualNorm : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

/-- The complete absolute second-form row measured by the given column. -/
def normalizedNormalShapeRow (μ : ℝ) (F U : E n → E N) (x : E n) : Form :=
  μ⁻¹ • normalHessianPair (U x) (nativeSecondFormArray F x)

/-- The older divided donor reading with zero model evaluates precisely
this row on the two displayed tangent directions. -/
theorem normalizedNormalShapeRow_apply_eq_dividedRowError
    (μ : ℝ) (F U : E n → E N) (x v w : E n) :
    normalizedNormalShapeRow μ F U x v w =
      DonorJets.dividedRowError F U (fun _ => 0) μ 0 v w x := by
  change μ⁻¹ * inner ℝ (U x) (nativeSecondFormArray F x v w) =
    inner ℝ (nativeSecondFormArray F x v w) (U x) / μ - 0 * _
  rw [real_inner_comm (U x) _, zero_mul, sub_zero, div_eq_mul_inv, mul_comm]

/-- A true normal column sees the same entire bilinear row before and
after projection of the ambient Hessian. -/
theorem normalizedNormalShapeRow_eqOn_hessian
    (μ : ℝ) (F U : E n → E N) {O : Set (E n)}
    (hn : ∀ x ∈ O, U x ∈ PolarGap.firstJetNormal (fderiv ℝ F x)) :
    EqOn (normalizedNormalShapeRow μ F U)
      (fun x => μ⁻¹ • normalHessianPair (U x) (fderiv ℝ (fderiv ℝ F) x)) O := by
  intro x hx
  exact congrArg (fun T : Form => μ⁻¹ • T)
    (normalHessianPair_nativeSecondFormArray F x (U x) (hn x hx))

/-- On the normality window one can differentiate the raw Hessian paired
with the column. The contracted row is regular even across a rank change. -/
theorem contDiffOn_normalizedNormalShapeRow
    (μ : ℝ) (F U : E n → E N) {O : Set (E n)} (hO : IsOpen O) (k : ℕ)
    (hF : ContDiffOn ℝ (k + 2 : ℕ) F O) (hU : ContDiffOn ℝ k U O)
    (hn : ∀ x ∈ O, U x ∈ PolarGap.firstJetNormal (fderiv ℝ F x)) :
    ContDiffOn ℝ k (normalizedNormalShapeRow μ F U) O := by
  have hD : ContDiffOn ℝ (k + 1 : ℕ) (fderiv ℝ F) O :=
    hF.fderiv_of_isOpen hO (by norm_num [Nat.cast_add, add_assoc])
  have hH : ContDiffOn ℝ k (fderiv ℝ (fderiv ℝ F)) O :=
    hD.fderiv_of_isOpen hO (by simp)
  have hpair : ContDiffOn ℝ k
      (fun x => normalHessianPair (U x) (fderiv ℝ (fderiv ℝ F) x)) O :=
    (((normalHessianPair : E N →L[ℝ] Hess →L[ℝ] Form).contDiff.comp_contDiffOn hU).clm_apply hH)
  exact (hpair.const_smul μ⁻¹).congr
    fun _ hx => (normalizedNormalShapeRow_eqOn_hessian μ F U hn) hx

end CriticalEmbedding.NewBatch09
