import CriticalEmbedding.Stress.SpherePaths
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! A rank-independent hemisphere chart on a positive energy sphere, in the
ambient real inner-product model. The restriction to the radial kernel has
derivative the inclusion. Its inverse extends smoothly to the open half-space. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace CriticalEmbedding.Stress

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- On the radial tangent plane this parametrizes the open hemisphere about `A`. -/
def hemispherePoint (R : ℝ) (A H : F) : F :=
  (R / Real.sqrt (R ^ 2 + ‖H‖ ^ 2)) • (A + H)

/-- The inverse coordinates are used where the scalar pairing is positive. -/
def hemisphereCoordinates (R : ℝ) (A P : F) : F :=
  (R ^ 2 / ⟪A, P⟫_ℝ) • P - A

@[simp] theorem hemispherePoint_zero {R : ℝ} (hR : 0 < R) (A : F) :
    hemispherePoint R A 0 = A := by
  simp [hemispherePoint, Real.sqrt_sq hR.le, hR.ne']

/-- On every tangent line the chart is the same normalization used in SpherePaths. -/
theorem hemispherePoint_smul (R : ℝ) (A H : F) (t : ℝ) :
    hemispherePoint R A (t • H) = energyRadiusFactor R (‖H‖ ^ 2) t • (A + t • H) := by
  simp only [hemispherePoint, energyRadiusFactor, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

omit [InnerProductSpace ℝ F] in
private theorem hemisphere_denominator_pos {R : ℝ} (hR : 0 < R) (H : F) :
    0 < Real.sqrt (R ^ 2 + ‖H‖ ^ 2) :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (pow_pos hR 2) (sq_nonneg _))

private theorem hemisphere_denominator_eq {R : ℝ} {A H : F} (hA : ‖A‖ = R)
    (hH : ⟪A, H⟫_ℝ = 0) : Real.sqrt (R ^ 2 + ‖H‖ ^ 2) = ‖A + H‖ := by
  calc
    Real.sqrt (R ^ 2 + ‖H‖ ^ 2) = Real.sqrt (‖A + H‖ ^ 2) := by
      rw [norm_add_sq_real, hH, hA, mul_zero, add_zero]
    _ = ‖A + H‖ := Real.sqrt_sq (norm_nonneg _)

private theorem hemisphere_point_inner {R : ℝ} {A H : F} (hA : ‖A‖ = R)
    (hH : ⟪A, H⟫_ℝ = 0) :
    ⟪A, hemispherePoint R A H⟫_ℝ = (R / Real.sqrt (R ^ 2 + ‖H‖ ^ 2)) * R ^ 2 := by
  rw [hemispherePoint, real_inner_smul_right, inner_add_right, hH, add_zero,
    real_inner_self_eq_norm_sq, hA]

theorem hemispherePoint_mem {R : ℝ} (hR : 0 < R) {A H : F} (hA : ‖A‖ = R)
    (hH : ⟪A, H⟫_ℝ = 0) :
    ‖hemispherePoint R A H‖ = R ∧ 0 < ⟪A, hemispherePoint R A H⟫_ℝ := by
  have hd := hemisphere_denominator_pos hR H
  constructor
  · rw [hemispherePoint, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR hd),
      ← hemisphere_denominator_eq hA hH, div_mul_cancel₀ _ hd.ne']
  · rw [hemisphere_point_inner hA hH]
    exact mul_pos (div_pos hR hd) (pow_pos hR 2)

theorem hemisphereCoordinates_tangent {R : ℝ} {A P : F} (hA : ‖A‖ = R)
    (hP : 0 < ⟪A, P⟫_ℝ) : ⟪A, hemisphereCoordinates R A P⟫_ℝ = 0 := by
  rw [hemisphereCoordinates, inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hP.ne',
    real_inner_self_eq_norm_sq, hA, sub_self]

theorem hemisphereCoordinates_point {R : ℝ} (hR : 0 < R) {A H : F} (hA : ‖A‖ = R)
    (hH : ⟪A, H⟫_ℝ = 0) : hemisphereCoordinates R A (hemispherePoint R A H) = H := by
  let a := R / Real.sqrt (R ^ 2 + ‖H‖ ^ 2)
  have ha : 0 < a := div_pos hR (hemisphere_denominator_pos hR H)
  have hscale : R ^ 2 / (a * R ^ 2) * a = 1 := by field_simp [ha.ne', hR.ne']
  rw [hemisphereCoordinates, hemisphere_point_inner hA hH]
  change (R ^ 2 / (a * R ^ 2)) • (a • (A + H)) - A = H
  rw [smul_smul, hscale, one_smul]
  abel

theorem hemispherePoint_coordinates {R : ℝ} (hR : 0 < R) {A P : F} (hA : ‖A‖ = R)
    (hn : ‖P‖ = R) (hp : 0 < ⟪A, P⟫_ℝ) : hemispherePoint R A (hemisphereCoordinates R A P) = P := by
  let b := R ^ 2 / ⟪A, P⟫_ℝ
  have hb : 0 < b := div_pos (pow_pos hR 2) hp
  have he : A + hemisphereCoordinates R A P = b • P := by
    change A + (b • P - A) = b • P
    abel
  have hd : Real.sqrt (R ^ 2 + ‖hemisphereCoordinates R A P‖ ^ 2) = b * R := by
    rw [hemisphere_denominator_eq hA (hemisphereCoordinates_tangent hA hp), he, norm_smul,
      Real.norm_eq_abs, abs_of_pos hb, hn]
  have hscale : R / (b * R) * b = 1 := by field_simp [hb.ne', hR.ne']
  rw [hemispherePoint, hd, he, smul_smul, hscale, one_smul]

theorem hemispherePoint_image {R : ℝ} (hR : 0 < R) {A : F} (hA : ‖A‖ = R) :
    hemispherePoint R A '' {H : F | ⟪A, H⟫_ℝ = 0} = {P : F | ‖P‖ = R ∧ 0 < ⟪A, P⟫_ℝ} := by
  ext P
  constructor
  · rintro ⟨H, hH, rfl⟩
    exact hemispherePoint_mem hR hA hH
  · rintro ⟨hn, hp⟩
    exact ⟨hemisphereCoordinates R A P, hemisphereCoordinates_tangent hA hp,
      hemispherePoint_coordinates hR hA hn hp⟩

theorem hemispherePoint_contDiff {R : ℝ} (hR : 0 < R) (A : F) (n : WithTop ℕ∞) :
    ContDiff ℝ n (hemispherePoint R A) := by
  have hs : ContDiff ℝ n (fun H : F => Real.sqrt (R ^ 2 + ‖H‖ ^ 2)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun H =>
      (add_pos_of_pos_of_nonneg (pow_pos hR 2) (sq_nonneg ‖H‖)).ne'
  exact (contDiff_const.div hs fun H => (hemisphere_denominator_pos hR H).ne').smul
    (contDiff_const.add contDiff_id)

theorem isOpen_hemisphereHalfSpace (A : F) : IsOpen {P : F | 0 < ⟪A, P⟫_ℝ} :=
  isOpen_lt continuous_const (innerSL ℝ A).continuous

theorem isOpen_energyHemisphere (R : ℝ) (A : F) :
    IsOpen {P : {p : F // ‖p‖ = R} | 0 < ⟪A, (P : F)⟫_ℝ} :=
  (isOpen_hemisphereHalfSpace A).preimage continuous_subtype_val

theorem hemisphereCoordinates_contDiffOn (R : ℝ) (A : F) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (hemisphereCoordinates R A) {P : F | 0 < ⟪A, P⟫_ℝ} := by
  have hi : ContDiffOn ℝ n (fun P : F => ⟪A, P⟫_ℝ) {P : F | 0 < ⟪A, P⟫_ℝ} :=
    (innerSL ℝ A).contDiff.contDiffOn
  exact ((contDiffOn_const.div hi fun _ hp => hp.ne').smul contDiffOn_id).sub contDiffOn_const

/-- The ambient extension has identity derivative at zero. On the actual
tangent space this gives the natural inclusion into the coefficient space. -/
theorem hemispherePoint_hasFDerivAt_zero {R : ℝ} (hR : 0 < R) (A : F) :
    HasFDerivAt (hemispherePoint R A) (ContinuousLinearMap.id ℝ F) 0 := by
  let g : ℝ → ℝ := fun s => R / Real.sqrt (R ^ 2 + s)
  have hp : 0 < R ^ 2 + (0 : ℝ) := by simpa using pow_pos hR 2
  have hsum : DifferentiableAt ℝ (fun s : ℝ => R ^ 2 + s) 0 :=
    (differentiableAt_const (R ^ 2)).add differentiableAt_id
  have hg : DifferentiableAt ℝ g 0 :=
    (differentiableAt_const R).div (hsum.sqrt hp.ne')
      (Real.sqrt_pos.mpr hp).ne'
  have hq : HasFDerivAt (fun H : F => ‖H‖ ^ 2) (0 : F →L[ℝ] ℝ) 0 := by
    simpa using (hasStrictFDerivAt_norm_sq (0 : F)).hasFDerivAt
  have hs : HasFDerivAt (fun H : F => g (‖H‖ ^ 2)) (0 : F →L[ℝ] ℝ) 0 := by
    have hg' : HasFDerivAt g (fderiv ℝ g 0) (‖(0 : F)‖ ^ 2) := by simpa using hg.hasFDerivAt
    simpa only [Function.comp_def, ContinuousLinearMap.comp_zero] using hg'.comp 0 hq
  have ha : HasFDerivAt (fun H : F => A + H) (ContinuousLinearMap.id ℝ F) 0 := by
    have heq : (fun H : F => A + H) = (fun _ : F => A) + (id : F → F) := by
      funext H
      rfl
    rw [heq]
    simpa only [zero_add] using (hasFDerivAt_const (x := (0 : F)) A).add (hasFDerivAt_id (0 : F))
  have heq : hemispherePoint R A = (fun H : F => g (‖H‖ ^ 2)) • (fun H : F => A + H) := by
    funext H
    rfl
  rw [heq]
  simpa [g, Real.sqrt_sq hR.le, hR.ne'] using hs.smul ha

set_option backward.isDefEq.respectTransparency false in
theorem hemispherePoint_tangent_hasFDerivAt_zero {R : ℝ} (hR : 0 < R) (A : F) :
    HasFDerivAt (fun H : (innerSL ℝ A).ker => hemispherePoint R A H)
      (innerSL ℝ A).ker.subtypeL 0 := by
  have h : HasFDerivAt (hemispherePoint R A) (ContinuousLinearMap.id ℝ F)
      ((innerSL ℝ A).ker.subtypeL 0) := hemispherePoint_hasFDerivAt_zero hR A
  refine h.comp (0 : (innerSL ℝ A).ker) (by apply ContinuousLinearMap.hasFDerivAt)

#print axioms hemispherePoint_zero
#print axioms hemispherePoint_smul
#print axioms hemispherePoint_mem
#print axioms hemisphereCoordinates_tangent
#print axioms hemisphereCoordinates_point
#print axioms hemispherePoint_coordinates
#print axioms hemispherePoint_image
#print axioms hemispherePoint_contDiff
#print axioms isOpen_hemisphereHalfSpace
#print axioms isOpen_energyHemisphere
#print axioms hemisphereCoordinates_contDiffOn
#print axioms hemispherePoint_hasFDerivAt_zero
#print axioms hemispherePoint_tangent_hasFDerivAt_zero

end CriticalEmbedding.Stress
