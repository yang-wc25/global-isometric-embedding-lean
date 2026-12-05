import CriticalEmbedding.NewBatch08.HermitianCenterIntegral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The fixed cutoff removes a nonzero half-Hermitian value on an interval of centers. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch08

open MeasureTheory Set
open scoped SchwartzMap

private def outerBump : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
private def slotBump : ContDiffBump (0 : ℝ) := ⟨4, 5, by norm_num, by norm_num⟩
private abbrev OneSlot := EuclideanSpace ℂ (Fin 1)
private def unitSlot : OneSlot := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))

private def intervalSlot : 𝓢(ℝ, OneSlot) :=
  (slotBump.hasCompactSupport.smul_right (f' := fun _ : ℝ ↦ unitSlot)).toSchwartzMap
    (slotBump.contDiff.smul contDiff_const)

example :
    let S := Icc (0 : ℝ) 1
    let Q := fun p : ℝ ↦ iteratedFDeriv ℝ 0
      (fun y ↦ (outerBump y-1) * ((1/2 : ℝ) *
        hermitianReal (centeredProfile 1 p intervalSlot y) (centeredProfile 1 p intervalSlot y))) 3
    IntegrableOn Q S volume ∧ ‖∫ p in S, Q p‖ = 1/2 ∧
      ‖∫ p in S, Q p‖ ≤ (schwartzPacketPrice 2 0 intervalSlot * schwartzPacketPrice 0 0 intervalSlot / 2) *
        ∫ y : ℝ, ((1 + ‖y‖)^2)⁻¹ := by
  intro S Q
  have hm : MeasurableSet S := measurableSet_Icc
  have hχ : outerBump 3 = 0 := by
    apply outerBump.zero_of_le_dist
    norm_num [outerBump, Real.dist_eq]
  have hp (p : ℝ) (hp' : p ∈ S) : centeredProfile 1 p intervalSlot 3 = unitSlot := by
    have h := slotBump.one_of_mem_closedBall (x := 3-p) (by
      change |(3-p)-0| ≤ 4
      rw [sub_zero, abs_le]
      constructor <;> linarith [hp'.1, hp'.2])
    change slotBump ((1 : ℝ)⁻¹ • (3-p)) • unitSlot = _
    simp only [inv_one, one_smul, h]
  have hslot : hermitianReal unitSlot unitSlot = 1 := by
    norm_num [hermitianReal, unitSlot, PiLp.toLp_apply]
  let value := (continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm (-(1/2 : ℝ))
  have he : S.EqOn Q (fun _ ↦ value) := by
    intro p hp'
    ext
    change (outerBump 3-1) * ((1/2 : ℝ) *
      hermitianReal (centeredProfile 1 p intervalSlot 3) (centeredProfile 1 p intervalSlot 3)) = -(1/2)
    rw [hχ, hp p hp', hslot]
    norm_num
  have hQ : AEStronglyMeasurable Q (volume.restrict S) :=
    aestronglyMeasurable_const.congr (he.aeEq_restrict hm).symm
  have hi : ‖∫ p in S, Q p‖ = 1/2 := by
    rw [setIntegral_congr_fun hm he, setIntegral_const]
    have hvol : (volume : Measure ℝ).real S = 1 := by
      norm_num [S, Measure.real, Real.volume_Icc]
    rw [hvol, one_smul]
    change ‖(continuousMultilinearCurryFin0 ℝ ℝ ℝ).symm (-(1/2 : ℝ))‖ = _
    rw [LinearIsometryEquiv.norm_map]
    norm_num
  have hnonneg (K : ℕ) : 0 ≤ schwartzPacketPrice K 0 intervalSlot := by
    unfold schwartzPacketPrice
    exact mul_nonneg (by positivity) (apply_nonneg _ _)
  have h := halfHermitianKernel_centerIntegral_cutoff_jet_le volume
    (O := univ) isOpen_univ hm (x := 3) (mem_univ _) (d := 1) (ell := 1) (R := 1) (A := 1)
    zero_lt_one le_rfl zero_lt_one zero_le_one (hnonneg 2) (hnonneg 0)
    (outerBump : ℝ → ℝ) (fun _ ↦ intervalSlot) (fun _ ↦ intervalSlot) 2 0 0 0
    (by simp) le_rfl outerBump.contDiff.contDiffOn
    (by
      intro p hp' y hy
      apply outerBump.one_of_mem_closedBall
      change |y-0| ≤ 2
      have hdist : |y-p| < 1 := hy.2
      rw [abs_lt] at hdist
      rw [sub_zero, abs_le]
      constructor <;> linarith [hp'.1, hp'.2, hdist.1, hdist.2])
    (by
      intro p _ _ i hi'
      have hzero : i = 0 := by omega
      subst i
      norm_num [norm_iteratedFDeriv_zero, hχ, Real.norm_eq_abs])
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hQ
  refine ⟨h.1, hi, ?_⟩
  simpa only [one_pow, inv_one, pow_zero, one_mul] using h.2

#check @halfHermitianKernel_centerIntegral_cutoff_jet_le
#print axioms halfHermitianKernel_centerIntegral_cutoff_jet_le

end CriticalEmbedding.NewBatch08
