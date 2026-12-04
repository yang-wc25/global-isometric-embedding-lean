import CriticalEmbedding.Installation.ParameterizedTangent
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open scoped Topology ContDiff
open CriticalEmbedding.Installation

namespace CriticalEmbedding.Installation.ParameterizedTangentConsumer

def H : (ℝ × ℝ) →L[ℝ] ℝ :=
  (2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
  (3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ

def phase (x : ℝ) : ℝ := x+1
def covector (_ : ℝ) : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ

/-- Actual nonaffine old graph and actual two-variable profile.
The spatial term contributes +4 and the old connection contributes -6,
while the angular fast term is +6. The real mixed strain is therefore 4. -/
theorem nonaffine_slow_profile :
    ParameterizedTangent.spatialDerivative H phase 0 1 = 2 ∧
    ParameterizedTangent.angularDerivative H phase 0 = 3 ∧
    ParameterizedTangent.slowStrain Real.exp covector H phase 0 1 1 = -2 ∧
    inner ℝ (fderiv ℝ Real.exp 0 1)
      (fderiv ℝ (ParameterizedTangent.position Real.exp covector H phase) 0 1) +
    inner ℝ (fderiv ℝ (ParameterizedTangent.position Real.exp covector H phase) 0 1)
      (fderiv ℝ Real.exp 0 1) = 4 := by
  have hdf (y v : ℝ) : fderiv ℝ Real.exp y v = Real.exp y*v := by
    rw [fderiv_eq_deriv_mul, Real.deriv_exp]
  have hd0 : fderiv ℝ Real.exp 0 1 = 1 := by simp [hdf]
  have hi : Function.Injective (fderiv ℝ Real.exp 0) := by
    intro v w he
    simpa [hdf] using he
  have hP : ContDiffAt ℝ 2 Real.exp 0 := Real.contDiff_exp.contDiffAt
  have hD : DifferentiableAt ℝ (fderiv ℝ Real.exp) 0 :=
    (hP.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfield : (fun y : ℝ => fderiv ℝ Real.exp y (1:ℝ)) = Real.exp := by
    funext y
    simp [hdf]
  have hj : fderiv ℝ (fun y : ℝ => fderiv ℝ Real.exp y (1:ℝ)) 0 1 =
      fderiv ℝ (fderiv ℝ Real.exp) 0 1 1 := by
    rw [fderiv_clm_apply hD (differentiableAt_const (1:ℝ))]
    simp
  have hHess : fderiv ℝ (fderiv ℝ Real.exp) 0 1 1 = 1 := by
    rw [← hj,hfield,hd0]
  have hc : TangentPrimitive.coefficient Real.exp covector 0 = 1 := by
    have h := TangentPrimitive.coefficient_pair Real.exp covector 0 1 hi
    simpa [covector,hd0,Real.inner_apply] using h
  have hθ : DifferentiableAt ℝ phase 0 := differentiableAt_id.add_const 1
  have hdθ : fderiv ℝ phase 0 1 = 1 := by
    rw [show fderiv ℝ phase 0 = ContinuousLinearMap.id ℝ ℝ from
      ((hasFDerivAt_id (0:ℝ)).add_const 1).fderiv]
    rfl
  have hsp : ParameterizedTangent.spatialDerivative H phase 0 1 = 2 := by
    change fderiv ℝ H (0,phase 0) (1,0) = 2
    rw [H.fderiv]
    norm_num [H]
  have hang : ParameterizedTangent.angularDerivative H phase 0 = 3 := by
    rw [ParameterizedTangent.angularDerivative_eq H phase 0 H.differentiableAt]
    rw [H.fderiv]
    norm_num [H]
  have hξ : fderiv ℝ covector 0 = 0 := fderiv_const_apply _
  have hval : ParameterizedTangent.reading H phase 0 = 3 := by
    norm_num [ParameterizedTangent.reading,H,phase]
  have hpos : ParameterizedTangent.position Real.exp covector H phase 0 = 3 := by
    simp only [ParameterizedTangent.position,hval,hc,smul_eq_mul,mul_one]
  have hslow : ParameterizedTangent.slowStrain Real.exp covector H phase 0 1 1 = -2 := by
    simp only [ParameterizedTangent.slowStrain,hsp,hHess,hpos,hval,hξ,
      zero_apply,covector,ContinuousLinearMap.id_apply,Real.inner_apply]
    norm_num
  refine ⟨hsp,hang,hslow,?_⟩
  rw [ParameterizedTangent.position_mixed_strain Real.exp covector H phase 0 1 1
    hP (differentiableAt_const _) H.differentiableAt hθ hi,hang,hdθ,hslow]
  norm_num [covector]

#print axioms nonaffine_slow_profile
#print axioms ParameterizedTangent.full_divided_metric_increment
#print axioms ParameterizedTangent.pulse_leading_cancellation

end CriticalEmbedding.Installation.ParameterizedTangentConsumer
