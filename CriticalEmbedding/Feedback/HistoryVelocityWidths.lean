import CriticalEmbedding.Feedback.HistoryFineFlight
import CriticalEmbedding.Feedback.BandSchedule

/-! # One reference mesh on all occupied bodies

The native observation mesh lies below every registered double clock.
The same smallness condition puts each point of the original support
in the owner's open room and bounds the layer amplitude by one.
-/

noncomputable section
open Set Function Metric
open scoped BigOperators
namespace CriticalEmbedding.Feedback.PhysicalBand
open Convergence Installation CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
variable {n stage levels : ℕ}
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_velocity_widths (par : PhysicalFeedbackParameters n stage)
    (pos : 0 < levels) :
    ∃ limit : Pos, ∀ h : ℝ, 0 < h → h ≤ limit →
      let e := blockExponent stage
      let u := 33*h^(e/2-e/640)/128
      let v := Real.sqrt (h^(e+2*par.β))
      v ≤ 1 ∧ ∀ t : Fin levels, ∀ d : Pos, (d:ℝ) = bandWidth par levels h (t.val+1) →
        let d₀ := registeredPrimaryWidth d
        v ≤ (d₀:ℝ) ∧ (d₀:ℝ) ≤ 1 ∧
        (0 ≤ (h^(e/4096))^t.val ∧ (h^(e/4096))^t.val ≤ 1) ∧
        ∀ c z x : X, z ∈ closedBall c (4*u) →
          ‖x-z‖ ≤ (d:ℝ)*(2/h^par.β) → x ∈ ball c (8*u) := by
  obtain ⟨limit,run⟩ := history_fine_radius par
  refine ⟨limit,?_⟩
  intro h hp cut e u v
  have unit : h ≤ 1 := by
    let w : Pos := ⟨Real.sqrt (h^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    exact (run h hp cut w le_rfl).1
  have ep : 0 < e := blockExponent_pos stage
  have hs : h^(e+2*par.β) ≤ 1 := Real.rpow_le_one hp.le unit
    (add_nonneg ep.le (mul_nonneg (by norm_num) par.beta_pos.le))
  refine ⟨(Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one,?_⟩
  intro t d width d₀
  have cap : (d:ℝ) ≤ Real.sqrt (h^e) := by
    rw [width]
    exact (band_range par pos hp unit _ (Nat.succ_le_of_lt t.isLt)).2.2.1
  obtain ⟨_,up,us,below,above,_,_⟩ := run h hp cut d cap
  have larger : (d:ℝ) ≤ (d₀:ℝ) := by
    nlinarith only [registeredPrimaryWidth_sq d,d.property,d₀.property,sq_nonneg (d:ℝ)]
  have fit : v ≤ (d:ℝ) := by
    rw [width]
    apply (band_endpoints (h:=h) par pos).2.symm.trans_le
    apply Real.sqrt_le_sqrt
    apply Real.rpow_le_rpow_of_exponent_ge hp unit
    have step := (step_range par pos).1
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (Nat.succ_le_of_lt t.isLt)) (by positivity))
  refine ⟨fit.trans larger,below.trans (above.trans us),⟨by positivity,?_⟩,?_⟩
  · exact pow_le_one₀ (Real.rpow_nonneg hp.le _)
      (Real.rpow_le_one hp.le unit (by positivity))
  intro c z x contact nearPoint
  have spatial : (d:ℝ)*(2/h^par.β) ≤ 2*u := by
    rw [← mul_div_assoc,mul_comm (d:ℝ),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right larger (Real.rpow_nonneg hp.le _)).trans above)
      (by norm_num)
  rw [← dist_eq_norm] at nearPoint
  rw [mem_ball]
  exact (dist_triangle x z c).trans_lt (by
    have zh : dist z c ≤ 4*u := mem_closedBall.mp contact
    have xu : dist x z ≤ 2*u := nearPoint.trans spatial
    change 0 < u at up
    linarith only [up,zh,xu])

#print axioms history_velocity_widths

end CriticalEmbedding.Feedback.PhysicalBand
