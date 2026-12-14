import CriticalEmbedding.Feedback.BandSchedule
import CriticalEmbedding.Feedback.FineScaleEntry

/-! One order works for every paid band. The physical mask is charged
at its own width even when the incoming coefficient scale is smaller. -/

noncomputable section
namespace CriticalEmbedding.Feedback
open Set Filter Convergence Installation
open scoped Topology BigOperators
set_option maxHeartbeats 900000
variable {n stage : ℕ} {levels : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}


theorem stencil_order (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels) :
    ∃ q : ℕ, 0 < q ∧ blockExponent stage/640 ≤ stepExponent par levels * (q:ℝ) := by
  have p := (step_range par pos).1
  have e := blockExponent_pos stage
  obtain ⟨q,hq⟩ := exists_nat_gt ((blockExponent stage/640) / stepExponent par levels)
  have positive : 0 < (q:ℝ) := lt_trans (by positivity) hq
  exact ⟨q,by exact_mod_cast positive,
    ((div_lt_iff₀ p).mp hq).le.trans_eq (mul_comm ..)⟩

theorem stencil_power (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels)
    {q : ℕ} (order : blockExponent stage/640 ≤ stepExponent par levels * (q:ℝ))
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1)
    {B x : ℝ} (nonneg : 0 ≤ x) (fit : x ≤ B * h^stepExponent par levels)
    {k : ℕ} (le : q ≤ k) :
    x^k ≤ B^k * h^(blockExponent stage/640) := by
  have nb : 0 ≤ B := nonneg_of_mul_nonneg_left (nonneg.trans fit) (Real.rpow_pos_of_pos hp _)
  apply (pow_le_pow_left₀ nonneg fit k).trans
  rw [mul_pow,← Real.rpow_mul_natCast hp.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp small
    (order.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (step_range par pos).1.le)))
    (pow_nonneg nb _)

theorem stencil_uniform_bounds (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels)
    {q : ℕ} (order : blockExponent stage/640 ≤ stepExponent par levels * (q:ℝ))
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1)
    (i : Fin levels) (r d v u : Pos)
    (prior : (v:ℝ) = bandWidth par levels h i.val)
    (width : (d:ℝ) = bandWidth par levels h (i.val+1))
    (mesh : (r:ℝ) ≤ (d:ℝ) * h^par.β)
    (mask : 33 * h^(blockExponent stage/2-blockExponent stage/640) / 128 ≤ (u:ℝ)) :
    let gain := h^(blockExponent stage/640)
    ((d:ℝ)/u ≤ 4*gain) ∧
    (∀ k ≥ q, ((d:ℝ)/v)^k ≤ gain ∧ ((r:ℝ)/d)^k ≤ gain ∧ (h^par.β)^k ≤ gain) ∧
    ∀ A ≥ (0:ℝ), ∀ ρ ∈ Icc (0:ℝ) (A*h^par.β), ∀ k ≥ q, ρ^k ≤ A^k*gain := by
  intro gain
  have st := (band_step par pos hp small i.val).2.2.2.2.2
  have range := band_range par pos hp small (i.val+1) i.isLt
  have sep := range.2.2.2
  have ratio : (d:ℝ)/v = h^stepExponent par levels := by
    apply (div_eq_iff v.property.ne').mpr
    rw [width,prior,st,mul_comm]
  have less : (r:ℝ)/d ≤ h^par.β := (div_le_iff₀ d.property).mpr (mesh.trans_eq (mul_comm ..))
  have pwr (t : ℝ) (pt : 0 ≤ t) (fit : t ≤ h^stepExponent par levels) (k : ℕ) (hk : q ≤ k) :
      t^k ≤ gain := by
    simpa only [one_pow,one_mul] using
      (stencil_power par pos order hp small pt (B:=1) (by rwa [one_mul]) hk)
  refine ⟨?_,fun k hk => ⟨pwr _ (div_nonneg d.property.le v.property.le) ratio.le k hk,
    pwr _ (div_nonneg r.property.le d.property.le) (less.trans sep) k hk,
    pwr _ (Real.rpow_pos_of_pos hp _).le sep k hk⟩,?_⟩
  · apply (div_le_iff₀ u.property).mpr
    apply (width.trans_le range.2.2.1).trans
    have ng : 0 ≤ gain := (Real.rpow_pos_of_pos hp _).le
    let e := blockExponent stage
    have eq : Real.sqrt (h^e) = gain*h^(e/2-e/640) := by
      unfold gain
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_add hp]
      congr 1
      unfold e
      ring
    rw [eq]
    apply le_trans _ (mul_le_mul_of_nonneg_left mask (show 0 ≤ 4*gain by positivity))
    unfold e
    nlinarith only [mul_nonneg ng (Real.rpow_pos_of_pos hp
      (blockExponent stage/2-blockExponent stage/640)).le]
  · intro A na ρ hρ k hk
    exact stencil_power par pos order hp small hρ.1
      (hρ.2.trans (mul_le_mul_of_nonneg_left sep na)) hk

#print axioms stencil_order
#print axioms stencil_power
#print axioms stencil_uniform_bounds
end CriticalEmbedding.Feedback
