import GlobalEmbedding.Offline.MomentKernel

/-!
# Finite signed sums of normalized dilations

TeX 3424–3440. The dilation and Haar change-of-variables lemmas come from the
pinned export. The nodes and coefficients are parameters so that the same
choice controls the moments and the integral of the absolute value.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure GlobalEmbedding.Offline
open scoped BigOperators ContDiff

namespace CriticalEmbedding.Convergence.Checks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- Finite signed kernel with specified nodes and coefficients. -/
def weightedKernel (scale weight : Fin m → ℝ) (κ : E → ℝ) (x : E) : ℝ :=
  ∑ i, weight i * scaledMomentKernel (scale i) κ x

variable (scale weight : Fin m → ℝ) {κ : E → ℝ}

theorem weightedKernel_contDiff (hs : ContDiff ℝ ∞ κ) :
    ContDiff ℝ ∞ (weightedKernel scale weight κ) := by
  exact ContDiff.sum fun i _ =>
    contDiff_const.mul (scaledMomentKernel_contDiff hs (scale i))

theorem weightedKernel_hasCompactSupport (hc : HasCompactSupport κ)
    (hpos : ∀ i, 0 < scale i) : HasCompactSupport (weightedKernel scale weight κ) := by
  have hsum := HasCompactSupport.finset_sum (s := Finset.univ)
    (f := fun i x => weight i * scaledMomentKernel (scale i) κ x)
    (fun i _ => (scaledMomentKernel_hasCompactSupport hc (hpos i).ne').mul_left)
  have hsumeq : (∑ i : Fin m, fun x => weight i * scaledMomentKernel (scale i) κ x) =
      weightedKernel scale weight κ := by
    funext x
    simp only [weightedKernel, Finset.sum_apply]
  rwa [hsumeq] at hsum

theorem weightedKernel_tsupport_subset {ρ : ℝ}
    (hpos : ∀ i, 0 < scale i) (hle : ∀ i, scale i ≤ 1)
    (hzero : ∀ x, ρ ≤ ‖x‖ → κ x = 0) :
    tsupport (weightedKernel scale weight κ) ⊆ Metric.closedBall (0 : E) ρ := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  apply hx
  unfold weightedKernel
  exact Finset.sum_eq_zero fun i _ => by
    rw [scaledMomentKernel_zero_of_norm_ge (hpos i) (hle i) hzero x (le_of_not_ge h), mul_zero]

section Integrals

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [IsAddHaarMeasure μ]

/-- The mass equals the original mass times the sum of the signed weights. -/
theorem weightedKernel_integral (hs : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (hpos : ∀ i, 0 < scale i) :
    (∫ x, weightedKernel scale weight κ x ∂μ) = (∑ i, weight i) * ∫ x, κ x ∂μ := by
  unfold weightedKernel
  rw [integral_finsetSum Finset.univ]
  · simp_rw [integral_const_mul, scaledMomentKernel_integral μ κ (hpos _)]
    rw [Finset.sum_mul]
  · intro i _
    exact ((scaledMomentKernel_contDiff hs _).continuous.integrable_of_hasCompactSupport
      (scaledMomentKernel_hasCompactSupport hc (hpos i).ne')).const_mul _

/-- Each homogeneous moment is multiplied by the scalar moment of the nodes. -/
theorem weightedKernel_homogeneous_integral (hs : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (hpos : ∀ i, 0 < scale i) (P : E → ℝ) (hcont : Continuous P)
    (k : ℕ) (hP : ∀ a x, P (a • x) = a ^ k * P x) :
    (∫ x, P x * weightedKernel scale weight κ x ∂μ) =
      (∑ i, weight i * scale i ^ k) * ∫ x, P x * κ x ∂μ := by
  have hInt (i : Fin m) : Integrable
      (fun x => weight i * (P x * scaledMomentKernel (scale i) κ x)) μ := by
    apply Integrable.const_mul
    exact (hcont.mul (scaledMomentKernel_contDiff hs _).continuous).integrable_of_hasCompactSupport
      (scaledMomentKernel_hasCompactSupport hc (hpos i).ne').mul_left
  have hfun : (fun x => P x * weightedKernel scale weight κ x) =
      fun x => ∑ i, weight i * (P x * scaledMomentKernel (scale i) κ x) := by
    funext x
    simp only [weightedKernel, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [hfun, integral_finsetSum Finset.univ (fun i _ => hInt i)]
  simp_rw [integral_const_mul, scaledMomentKernel_homogeneous_integral μ κ P (hpos _) k hP,
    ← mul_assoc]
  rw [Finset.sum_mul]

/-- A nonnegative unit-mass bump and the same specified weights control the kernel's L¹ norm. -/
theorem weightedKernel_integral_abs_le (hs : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ)
    (hpos : ∀ i, 0 < scale i) (hnn : ∀ x, 0 ≤ κ x) (hmass : (∫ x, κ x ∂μ) = 1) :
    (∫ x, |weightedKernel scale weight κ x| ∂μ) ≤ ∑ i, |weight i| := by
  have hint (w : Fin m → ℝ) : Integrable (weightedKernel scale w κ) μ :=
    (weightedKernel_contDiff scale w hs).continuous.integrable_of_hasCompactSupport
      (weightedKernel_hasCompactSupport scale w hc hpos)
  have hnonneg (i : Fin m) (x : E) : 0 ≤ scaledMomentKernel (scale i) κ x :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg (hpos i).le _)) (hnn _)
  calc
    (∫ x, |weightedKernel scale weight κ x| ∂μ) ≤
        ∫ x, weightedKernel scale (fun i => |weight i|) κ x ∂μ := by
      apply integral_mono (hint weight).abs (hint _)
      intro x
      unfold weightedKernel
      calc
        |∑ i, weight i * scaledMomentKernel (scale i) κ x| ≤
            ∑ i, |weight i * scaledMomentKernel (scale i) κ x| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = _ := Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hnonneg i x)]
    _ = ∑ i, |weight i| := by rw [weightedKernel_integral scale _ μ hs hc hpos, hmass, mul_one]

#print axioms weightedKernel_contDiff
#print axioms weightedKernel_hasCompactSupport
#print axioms weightedKernel_tsupport_subset
#print axioms weightedKernel_integral
#print axioms weightedKernel_homogeneous_integral
#print axioms weightedKernel_integral_abs_le

end Integrals
end CriticalEmbedding.Convergence.Checks
end
