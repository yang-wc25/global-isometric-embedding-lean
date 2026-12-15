import CriticalEmbedding.Convergence.PhysicalPrepaidGridStages

noncomputable section
open Manifold Bundle Set Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators NNReal
namespace CriticalEmbedding.Convergence
open Correction.Phase1 Installation Smoothing

/-- Only for the outgoing width and the independent fourth correction.
The determinant and quadrature exponents of the earlier frequency bands are unchanged. -/
def fourthExitSlope (r : ℕ) : ℝ := blockExponent r / 8192

theorem fourthExitSlope_spec (r : ℕ) :
    0 < fourthExitSlope r ∧ 2 * fourthExitSlope r ≤ blockExponent r / 4096 :=
  ⟨div_pos (blockExponent_pos r) (by norm_num), by unfold fourthExitSlope; linarith⟩

theorem fourthExitSlope_order (n r m : ℕ) :
    let e := blockExponent r
    let d := nativeGridFeedbackDepth n r
    let p := d - 520
    m + p + 5 ≤ quarticFeedbackSourceOrder m d 2 ∧
    1/8 + 3*e + e/32 + 1/40 < ((p+1:ℕ):ℝ) * fourthExitSlope r := by
  intro e d p
  have paid := (nativeGridFeedbackDepth_spec n r).1
  change 4 < ((d+1:ℕ):ℝ) * ((32/10000)*e) at paid
  have he : e ≤ 1/32768 := blockExponent_le r
  have hd : 520 ≤ d := by
    by_contra! small
    have cap : ((d+1:ℕ):ℝ) ≤ 520 := by exact_mod_cast (show d+1 ≤ 520 by omega)
    have hit := mul_le_mul_of_nonneg_right cap (show 0 ≤ (32/10000)*e from
      mul_nonneg (by norm_num) (blockExponent_pos r).le)
    linarith only [hit,paid,he]
  have count : ((d+1:ℕ):ℝ) = ((p+1:ℕ):ℝ) + 520 := by
    dsimp only [p]
    exact_mod_cast (show d+1 = d-520+1+520 by omega)
  rw [count] at paid
  constructor
  · rw [(quarticFeedbackSourceOrder_values m d).2.2]
    dsimp only [p]
    omega
  · change _ < ((p+1:ℕ):ℝ) * (e/8192)
    linarith only [paid,he]

/-- The paid coarse order gives a spare power after undoing the normalization
of the fourth tensor. The domain widths here are square roots of wavelengths. -/
theorem fourthExitSlope_zero_price (n r : ℕ) {h : ℝ} (hh : 0 < h) (small : h ≤ 1) :
    let e := blockExponent r
    let p := nativeGridFeedbackDepth n r - 520
    let gain := (h^e)^(-3:ℝ)*h^(-(e/32))
    let coarse := Real.sqrt (h^e)
    let fine := Real.sqrt (h^(e + 2*fourthExitSlope r))
    gain * (fine / coarse)^(p+1) ≤ h^(1/8+1/40:ℝ) := by
  intro e p gain coarse fine
  have ratio : fine / coarse = h^(fourthExitSlope r) := by
    dsimp only [fine,coarse]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le,
      ← Real.rpow_mul hh.le, ← Real.rpow_sub hh]
    congr 1
    ring
  have order : 1/8 + 3*e + e/32 + 1/40 < ((p+1:ℕ):ℝ) * fourthExitSlope r :=
    (fourthExitSlope_order n r 0).2
  rw [ratio]
  dsimp only [gain]
  rw [← Real.rpow_natCast (h ^ fourthExitSlope r), ← Real.rpow_mul hh.le,
    ← Real.rpow_mul hh.le, ← Real.rpow_add hh, ← Real.rpow_add hh]
  apply Real.rpow_le_rpow_of_exponent_ge hh small
  linarith only [order]

theorem fourthExitSlope_width {n r : ℕ} (P : PhysicalFeedbackParameters n r)
    {h : ℝ} (hh : 0 < h) (small : h ≤ 1) :
    h^(blockExponent r + 2*fourthExitSlope r) ≤ h^(blockExponent r + 2*P.β) :=
  Real.rpow_le_rpow_of_exponent_ge hh small
    (by unfold fourthExitSlope; linarith only [P.fine_width])

#print axioms fourthExitSlope_order
#print axioms fourthExitSlope_zero_price
#print axioms fourthExitSlope_width
end CriticalEmbedding.Convergence
end
