import CriticalEmbedding.Feedback.PhysicalHistoryReserve
import CriticalEmbedding.Feedback.BandSchedule
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds

/-! A common width allowance for the original finite band schedule.

The number of bands and all numerical tail fees are fixed in advance.
This construction never takes a minimum over the later physical rooms
or lattice points, whose number could depend on the failed state.
-/

noncomputable section
open Set
open scoped BigOperators
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Feedback Convergence Convergence.Smoothing

def commonHistoryRatio {I : Type*} [Fintype I] (ratio : I → ℝ) : ℝ :=
  1 / (1 + ∑ i, 1 / ratio i)

theorem common_history_ratio {I : Type*} [Fintype I] (ratio : I → ℝ)
    (positive : ∀ i, 0 < ratio i) :
    0 < commonHistoryRatio ratio ∧ commonHistoryRatio ratio ≤ 1 ∧
      ∀ i, commonHistoryRatio ratio ≤ ratio i := by
  classical
  let total := ∑ i, 1 / ratio i
  have nonneg : 0 ≤ total := Finset.sum_nonneg (fun i _ => (one_div_pos.mpr (positive i)).le)
  have den : 0 < 1 + total := by linarith only [nonneg]
  refine ⟨one_div_pos.mpr den,?_,?_⟩
  · apply (div_le_iff₀ den).mpr
    simpa only [one_mul] using le_add_of_nonneg_right nonneg
  · intro i
    have each : 1 / ratio i ≤ total := Finset.single_le_sum
      (fun j _ => (one_div_pos.mpr (positive j)).le) (Finset.mem_univ i)
    have paid := mul_le_mul_of_nonneg_left each (positive i).le
    rw [mul_one_div_cancel (positive i).ne'] at paid
    apply (div_le_iff₀ den).mpr
    exact paid.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (positive i).le)

/-- One pre-state entry works for all band ratios, with their actual
exponent beta / levels. The supplied ratios are just prior numbers. -/
theorem common_history_band_entry {n stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (levelsPositive : 0 < levels)
    (ratio : Fin levels → ℝ) (positive : ∀ i, 0 < ratio i) :
    ∃ limit : {s : ℝ // 0 < s}, ∀ h : ℝ, 0 < h → h ≤ (limit:ℝ) → h ≤ 1 ∧
      ∀ i : Fin levels,
        0 ≤ bandWidth par levels h (i.val+1) / bandWidth par levels h i.val ∧
        bandWidth par levels h (i.val+1) / bandWidth par levels h i.val ≤ ratio i := by
  have common := common_history_ratio ratio positive
  obtain ⟨lp,small,paid⟩ := fixedSourceThreshold_spec (K:=1) zero_le_one
    (step_range par levelsPositive).1 common.1
  refine ⟨⟨_,lp⟩,?_⟩
  intro h hp within
  have unit : h ≤ 1 := within.trans small.le
  have power : h^stepExponent par levels ≤ commonHistoryRatio ratio := by
    simpa only [one_mul,pow_one,mul_one] using
      paid h 1 hp within one_pos le_rfl 1 le_rfl 1 zero_le_one le_rfl
  refine ⟨unit,?_⟩
  intro i
  have width : 0 < bandWidth par levels h i.val :=
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have next : 0 < bandWidth par levels h (i.val+1) :=
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  refine ⟨div_nonneg next.le width.le,?_⟩
  apply (div_le_iff₀ width).mpr
  rw [(band_step par levelsPositive hp unit i.val).2.2.2.2.2,
    mul_comm (ratio i) (bandWidth par levels h i.val)]
  exact mul_le_mul_of_nonneg_left (power.trans (common.2.2 i)) width.le

/-- Each level may have its own degree and its own tail prices. The
same selected entry pays every signed polynomial tail by one half. -/
theorem history_band_tail_entry {n stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (levelsPositive : 0 < levels)
    (degree : Fin levels → ℕ) (fee : ∀ i, Fin (degree i) → ℝ)
    (nonneg : ∀ i j, 0 ≤ fee i j) :
    ∃ limit : {s : ℝ // 0 < s}, ∀ h : ℝ, 0 < h → h ≤ (limit:ℝ) → h ≤ 1 ∧
      ∀ i : Fin levels,
        bandWidth par levels h (i.val+1) ≤ bandWidth par levels h i.val ∧
        (bandWidth par levels h (i.val+1) / bandWidth par levels h i.val) *
          (∑ j, fee i j) ≤ 1/2 := by
  obtain ⟨limit,paid⟩ := common_history_band_entry par levelsPositive
    (fun i => historyReserveRatio (fee i)) (fun i => (history_reserve_ratio (fee i) (nonneg i)).1)
  refine ⟨limit,?_⟩
  intro h hp within
  obtain ⟨unit,each⟩ := paid h hp within
  refine ⟨unit,?_⟩
  intro i
  have bill := (history_reserve_ratio (fee i) (nonneg i)).2 _ (each i).1 (each i).2
  have width : 0 < bandWidth par levels h i.val :=
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  exact ⟨(div_le_one width).mp bill.1,bill.2⟩

#print axioms common_history_ratio
#print axioms common_history_band_entry
#print axioms history_band_tail_entry
end CriticalEmbedding.Endpoint
