import CriticalEmbedding.Installation.NativeResidualNorm

/-!
# Quantitative directions and tangential prices in a two-polarization roll

The direction is chosen from the given two covectors. The upper length
and lower value use only their three norm prices. A tangent vector is
then priced by pairing with the actual first derivative, so that its
bound retains the factor from the material slope.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open scoped InnerProductSpace

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem unit_witness (ξ : StrongDual ℝ X) {c : ℝ} (hc : 0 < c)
    (low : c ≤ ‖ξ‖) : ∃ x, ‖x‖ = 1 ∧ c/2 ≤ |ξ x| := by
  by_contra! missing
  have small : ‖ξ‖ ≤ c/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    rw [Real.norm_eq_abs]
    exact (missing x hx).le
  linarith only [small,low,hc]

theorem priced_roll_direction (ξ r : StrongDual ℝ X) {c b K : ℝ}
    (hc : 0 < c) (hb : 0 < b) (low : c ≤ ‖ξ‖) (high : ‖ξ‖ ≤ K) (paid : b ≤ ‖r‖) :
    ∃ u, ξ u = 1 ∧ ‖u‖ ≤ 8/c ∧ b/(8*K) ≤ |r u| := by
  have kp : 0 < K := (hc.trans_le low).trans_le high
  have choosePoint (z : X) (size : ‖z‖ ≤ 2) (freq : c/4 ≤ |ξ z|) (showing : b/4 ≤ |r z|) :
      ∃ u, ξ u = 1 ∧ ‖u‖ ≤ 8/c ∧ b/(8*K) ≤ |r u| := by
    have hit : 0 < |ξ z| := lt_of_lt_of_le (by positivity) freq
    have bound : |ξ z| ≤ 2*K := by
      rw [← Real.norm_eq_abs,mul_comm]
      exact (ξ.le_opNorm z).trans (mul_le_mul high size (norm_nonneg _) kp.le)
    refine ⟨(ξ z)⁻¹ • z,?_,?_,?_⟩
    · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ (abs_pos.mp hit)]
    · rw [norm_smul,Real.norm_eq_abs,abs_inv,← div_eq_inv_mul,div_le_div_iff₀ hit hc]
      linarith only [mul_le_mul_of_nonneg_right size hc.le,freq]
    · rw [map_smul,smul_eq_mul,abs_mul,abs_inv,← div_eq_inv_mul,
        div_le_div_iff₀ (by positivity) hit]
      linarith only [mul_le_mul_of_nonneg_left bound hb.le,
        mul_le_mul_of_nonneg_right showing kp.le]
  obtain ⟨x,ux,fx⟩ := unit_witness ξ hc low
  obtain ⟨y,uy,ry⟩ := unit_witness r hb paid
  by_cases rx : b/4 ≤ |r x|
  · exact choosePoint x (by rw [ux]; norm_num) (by linarith only [fx,hc]) rx
  by_cases fy : c/4 ≤ |ξ y|
  · exact choosePoint y (by rw [uy]; norm_num) fy (by linarith only [ry,hb])
  refine choosePoint (x+y) ((norm_add_le x y).trans (by rw [ux,uy]; norm_num)) ?_ ?_
  · have triangle := abs_sub (ξ x + ξ y) (ξ y)
    rw [add_sub_cancel_right] at triangle
    rw [map_add]
    linarith only [triangle,fx,not_le.mp fy]
  · have triangle := abs_sub (r x + r y) (r x)
    rw [add_sub_cancel_left] at triangle
    rw [map_add]
    linarith only [triangle,ry,not_le.mp rx]

/-- A bound for a true tangent vector. At no stage do we divide an
unscaled curvature bound by the slope. -/
theorem priced_tangent_vector
    (J : X →L[ℝ] V) (a : V) {s μ α K : ℝ}
    (hs : 0 < s) (hm : 0 < μ) (ha : 0 < α) (hk : 0 ≤ K)
    (floor : ∀ x, α * ‖x‖ ≤ ‖(s⁻¹ • J) x‖)
    (tangent : ∃ x, J x = a)
    (pair : ∀ x, |(s*μ)⁻¹ * inner ℝ (J x) a| ≤ K * ‖x‖) :
    ‖a‖ ≤ μ * (K / α) := by
  obtain ⟨x,rfl⟩ := tangent
  have cost := pair x
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (by positivity),← div_eq_inv_mul,
    div_le_iff₀ (mul_pos hs hm)] at cost
  have short := floor x
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_pos hs,← div_eq_inv_mul,le_div_iff₀ hs] at short
  by_cases zero : J x = 0
  · rw [zero,norm_zero]
    positivity
  have pos := norm_pos_iff.mpr zero
  rw [← mul_div_assoc,le_div_iff₀ ha]
  apply le_of_mul_le_mul_left _ pos
  linarith only [mul_le_mul_of_nonneg_right cost ha.le,
    mul_le_mul_of_nonneg_right short (mul_nonneg hk hm.le)]

/-- A quadratic tangent bend with velocity column `p ⊗ b`. The
coefficient is allowed to include a localized smooth bump. -/
theorem priced_roll_bend
    (J : X →L[ℝ] V) (H : X →L[ℝ] X →L[ℝ] V)
    (p : StrongDual ℝ X) (q : X) (b C : V) (t : ℝ)
    {s μ α : ℝ} (hs : 0 < s) (hm : 0 < μ) (ha : 0 < α)
    (floor : ∀ x, α * ‖x‖ ≤ ‖(s⁻¹ • J) x‖)
    (tangent : ∃ x, J x = C)
    (bend : ∀ x, inner ℝ (H q q) (p x • b) + inner ℝ (J x) ((0:V)-C) = 0) :
    let r := (s*μ)⁻¹ * inner ℝ (H q q) b
    (∀ x, (s*μ)⁻¹ * inner ℝ (J x) (t • C) = t*p x*r) ∧
      ‖t • C‖ ≤ μ * (|t|*‖p‖*|r|/α) := by
  intro r
  have read (x : X) : (s*μ)⁻¹ * inner ℝ (J x) (t • C) = t*p x*r := by
    have row := bend x
    rw [real_inner_smul_right,zero_sub,inner_neg_right] at row
    rw [real_inner_smul_right]
    dsimp only [r]
    linear_combination (-(s*μ)⁻¹*t) * row
  refine ⟨read,priced_tangent_vector J _ hs hm ha (by positivity) ?_ ?_⟩
  · obtain ⟨y,hy⟩ := tangent
    exact ⟨t • y,by rw [map_smul,hy]⟩
  · intro x
    rw [read,abs_mul,abs_mul,← Real.norm_eq_abs (p x)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (p.le_opNorm x) (abs_nonneg t)) (abs_nonneg r)).trans_eq
      (by ring)

#print axioms priced_roll_direction
#print axioms priced_tangent_vector
#print axioms priced_roll_bend
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
