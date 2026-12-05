import CriticalEmbedding.NewBatch08.ObservationKernelCutoff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.NormNum

/-! Grade-zero observations of a nonconstant kernel and a genuine smooth cutoff. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch08

private def kernelCutoff : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩

-- H(y)=y. At x=3 the cutoff is zero, so the actual value defect has
-- norm three. The shell gain d/R=1/2 changes the product price 12 into 6.
example :
    ‖iteratedFDeriv ℝ 0 (fun y : ℝ ↦ (kernelCutoff y - 1) • y) 3‖ = 3 ∧
    ‖iteratedFDeriv ℝ 0 (fun y : ℝ ↦ (kernelCutoff y - 1) • y) 3‖ ≤ 6 := by
  have hout : kernelCutoff 3 = 0 := by
    apply kernelCutoff.zero_of_le_dist
    norm_num [kernelCutoff, Real.dist_eq]
  have hone : Set.EqOn (kernelCutoff : ℝ → ℝ) (fun _ ↦ 1)
      (Set.univ ∩ Metric.ball 0 2) := by
    intro y hy
    exact kernelCutoff.one_of_mem_closedBall (Metric.ball_subset_closedBall hy.2)
  have h := observationKernel_cutoff_defect_jet_le (O := Set.univ) isOpen_univ
    (x := 3) (Set.mem_univ _) (d := 1) (ell := 1) (R := 2) (A := 1) (B := 12)
    zero_lt_one le_rfl (by norm_num) zero_le_one (by norm_num)
    0 (kernelCutoff : ℝ → ℝ) (id : ℝ → ℝ) 0 1 0
    kernelCutoff.contDiff.contDiffOn contDiff_id.contDiffOn hone
    (by
      intro _ i hi
      have hi₀ : i = 0 := by omega
      subst i
      norm_num [norm_iteratedFDeriv_zero, hout, Real.norm_eq_abs])
    (by
      intro _ i hi
      have hi₀ : i = 0 := by omega
      subst i
      norm_num [norm_iteratedFDeriv_zero, packetWeight, Real.norm_eq_abs])
    0 le_rfl
  constructor
  · norm_num [norm_iteratedFDeriv_zero, hout, Real.norm_eq_abs, smul_eq_mul]
  · simpa only [id_eq, pow_zero, pow_one, one_mul, mul_one,
      show (1/2 : ℝ)*12 = 6 by norm_num] using h

-- x=2 is outside the open plateau ball but remains on its closed
-- boundary. This bump still equals one there, giving zero actual defect.
example :
    (2 : ℝ) ∉ Metric.ball 0 2 ∧
      ‖iteratedFDeriv ℝ 0 (fun y : ℝ ↦ (kernelCutoff y - 1) • y) 2‖ = 0 := by
  have htwo : kernelCutoff 2 = 1 := by
    apply kernelCutoff.one_of_mem_closedBall
    norm_num [Metric.mem_closedBall, kernelCutoff, Real.dist_eq]
  constructor
  · norm_num [Metric.mem_ball, Real.dist_eq]
  · simp [norm_iteratedFDeriv_zero, htwo]

#check @observationKernel_cutoff_defect_jet_le
#print axioms observationKernel_cutoff_defect_jet_le

end CriticalEmbedding.NewBatch08
