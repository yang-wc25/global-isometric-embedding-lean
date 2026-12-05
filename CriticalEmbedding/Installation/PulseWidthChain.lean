import CriticalEmbedding.Installation.PeriodicJointJets

/-! # Physical derivative of a radius-weighted periodic reading

The raw physical phase derivative may grow as 1/r. In the rescaled
position r f(u,ψ/r) its angular contribution cancels exactly against r.
The numerical jet constant is selected on the material class before r.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace CriticalEmbedding.Installation.PulseWidthChain

variable {D E W : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

def reading (f : E × ℝ → W) (u : D → E) (ψ : D → ℝ) (r : ℝ) (x : D) : W :=
  r • f (u x,ψ x/r)

/-- The same joint differential reads the scaled material and unscaled
angular derivatives. This identity remains valid for a negative nonzero r. -/
theorem reading_fderiv (f : E × ℝ → W) (u : D → E) (ψ : D → ℝ) (r : ℝ) (hr : r≠0)
    (x v : D) (hf : DifferentiableAt ℝ f (u x,ψ x/r)) (hu : DifferentiableAt ℝ u x)
    (hψ : DifferentiableAt ℝ ψ x) :
    fderiv ℝ (reading f u ψ r) x v =
      fderiv ℝ f (u x,ψ x/r) (r • (fderiv ℝ u x v),fderiv ℝ ψ x v) := by
  have hφ : HasFDerivAt (fun y => ψ y/r) (r⁻¹ • fderiv ℝ ψ x) x := by
    have he : (fun y => ψ y/r) = r⁻¹ • ψ := by
      funext y
      simp only [div_eq_inv_mul,Pi.smul_apply,smul_eq_mul]
    rw [he]
    exact hψ.hasFDerivAt.const_smul r⁻¹
  have h := ((hf.hasFDerivAt.comp x (hu.hasFDerivAt.prodMk hφ)).const_smul r).fderiv
  change fderiv ℝ (reading f u ψ r) x = _ at h
  rw [h]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,← map_smul,
    Prod.smul_mk,smul_smul,mul_inv_cancel₀ hr,one_smul]

/-- For all positive radii the compact numerical class pays the actual
value and the full derivative, before any material field or phase is selected. -/
theorem exists_uniform_positive_width_bound (f : E × ℝ → W) (hf : ContDiff ℝ ∞ f)
    (T : ℝ) (hT : 0<T) (hper : ∀ b, Function.Periodic (fun t => f (b,t)) T)
    (K : Set E) (hK : IsCompact K) :
    ∃ C > (0:ℝ), ∀ (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] (u : D → E) (ψ : D → ℝ) (x : D), u x ∈ K →
      DifferentiableAt ℝ u x → DifferentiableAt ℝ ψ x → ∀ r : ℝ, 0<r →
      ‖reading f u ψ r x‖ ≤ r*C ∧
      ‖fderiv ℝ (reading f u ψ r) x‖ ≤ C*max (r*‖fderiv ℝ u x‖) ‖fderiv ℝ ψ x‖ := by
  obtain ⟨C,hC,hc⟩ := PeriodicJointJets.exists_compact_cylinder_bound f hf T hT hper K hK 1
  refine ⟨C,hC,?_⟩
  intro D _ _ u ψ x hx hu hψ r hr
  have hval := hc (u x) hx (ψ x/r) 0 (by omega)
  have hder := hc (u x) hx (ψ x/r) 1 le_rfl
  rw [norm_iteratedFDeriv_zero] at hval
  rw [norm_iteratedFDeriv_one] at hder
  constructor
  · rw [reading,norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left hval hr.le
  · let B := max (r*‖fderiv ℝ u x‖) ‖fderiv ℝ ψ x‖
    have hB : 0 ≤ B := (norm_nonneg _).trans (le_max_right _ _)
    apply (fderiv ℝ (reading f u ψ r) x).opNorm_le_bound (mul_nonneg hC.le hB)
    intro v
    rw [reading_fderiv f u ψ r hr.ne' x v (hf.differentiable (by simp) _) hu hψ]
    have hv : ‖(r • (fderiv ℝ u x v),fderiv ℝ ψ x v)‖ ≤ B*‖v‖ := by
      rw [Prod.norm_def,max_le_iff,norm_smul,Real.norm_of_nonneg hr.le]
      constructor
      · calc r*‖fderiv ℝ u x v‖ ≤ r*(‖fderiv ℝ u x‖*‖v‖) :=
               mul_le_mul_of_nonneg_left ((fderiv ℝ u x).le_opNorm v) hr.le
             _ ≤ B*‖v‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · exact ((fderiv ℝ ψ x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    calc _ ≤ ‖fderiv ℝ f (u x,ψ x/r)‖*‖(r • (fderiv ℝ u x v),fderiv ℝ ψ x v)‖ :=
               (fderiv ℝ f _).le_opNorm _
         _ ≤ C*(B*‖v‖) := mul_le_mul hder hv (norm_nonneg _) hC.le
         _ = _ := (mul_assoc _ _ _).symm

#print axioms reading_fderiv
#print axioms exists_uniform_positive_width_bound
end CriticalEmbedding.Installation.PulseWidthChain
