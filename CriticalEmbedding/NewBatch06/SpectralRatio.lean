module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
The scalar roots and the actual positive/negative spectral ratio in TeX 1957.
The input `d > 0` will be the determinant of the same actual two-column Gram
matrix. No spectral identity or transversality conclusion is an input.
-/

@[expose] public section
noncomputable section
open Filter
open scoped Topology

namespace CriticalEmbedding.NewBatch06

def spectralPlus (a d : ℝ) : ℝ := 2 * (a + Real.sqrt (a ^ 2 + d))

def spectralMinus (a d : ℝ) : ℝ := 2 * (a - Real.sqrt (a ^ 2 + d))

/-- The quotient of the actual positive root by the magnitude of the negative one. -/
def spectralRatio (a d : ℝ) : ℝ := spectralPlus a d / |spectralMinus a d|

theorem spectral_gap {a d : ℝ} (hd : 0 < d) :
    |a| < Real.sqrt (a ^ 2 + d) := by
  apply (Real.lt_sqrt (abs_nonneg a)).2
  simpa only [sq_abs] using lt_add_of_pos_right (a ^ 2) hd

theorem spectralPlus_pos {a d : ℝ} (hd : 0 < d) : 0 < spectralPlus a d := by
  have hg := spectral_gap (a := a) hd
  have ha := neg_le_abs a
  unfold spectralPlus
  linarith

theorem spectralMinus_neg {a d : ℝ} (hd : 0 < d) : spectralMinus a d < 0 := by
  have hg := spectral_gap (a := a) hd
  have ha := le_abs_self a
  unfold spectralMinus
  linarith

theorem spectral_sum (a d : ℝ) : spectralPlus a d + spectralMinus a d = 4 * a := by
  unfold spectralPlus spectralMinus
  ring

theorem spectral_product {a d : ℝ} (hd : 0 ≤ d) :
    spectralPlus a d * spectralMinus a d = -4 * d := by
  have hs := Real.sq_sqrt (show 0 ≤ a ^ 2 + d by positivity)
  unfold spectralPlus spectralMinus
  nlinarith

theorem spectral_polynomial_factor {a d : ℝ} (hd : 0 ≤ d) (z : ℝ) :
    z ^ 2 - 4 * a * z - 4 * d =
      (z - spectralPlus a d) * (z - spectralMinus a d) := by
  have hs := spectral_sum a d
  have hp := spectral_product (a := a) hd
  rw [show (z - spectralPlus a d) * (z - spectralMinus a d) =
    z ^ 2 - (spectralPlus a d + spectralMinus a d) * z +
      spectralPlus a d * spectralMinus a d by ring, hs, hp]
  ring

theorem spectral_roots_iff {a d z : ℝ} (hd : 0 ≤ d) :
    z ^ 2 - 4 * a * z - 4 * d = 0 ↔
      z = spectralPlus a d ∨ z = spectralMinus a d := by
  rw [spectral_polynomial_factor hd, mul_eq_zero]
  simp only [sub_eq_zero]

theorem spectralRatio_pos {a d : ℝ} (hd : 0 < d) : 0 < spectralRatio a d := by
  exact div_pos (spectralPlus_pos hd) (abs_pos.mpr (spectralMinus_neg hd).ne)

theorem spectralRatio_eq_square {a d : ℝ} (hd : 0 < d) :
    spectralRatio a d = ((a + Real.sqrt (a ^ 2 + d)) / Real.sqrt d) ^ 2 := by
  have hg := spectral_gap (a := a) hd
  have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have has : a - Real.sqrt (a ^ 2 + d) ≠ 0 := by
    have ha := le_abs_self a
    linarith
  have hs := Real.sq_sqrt (show 0 ≤ a ^ 2 + d by positivity)
  have hp : (a + Real.sqrt (a ^ 2 + d)) * (Real.sqrt (a ^ 2 + d) - a) = d := by
    nlinarith
  have hp' := congrArg (fun x : ℝ => (a + Real.sqrt (a ^ 2 + d)) * x) hp
  unfold spectralRatio
  rw [abs_of_neg (spectralMinus_neg hd), div_pow, Real.sq_sqrt hd.le]
  unfold spectralPlus spectralMinus
  field_simp
  nlinarith

theorem sqrt_spectralRatio {a d : ℝ} (hd : 0 < d) :
    Real.sqrt (spectralRatio a d) =
      (a + Real.sqrt (a ^ 2 + d)) / Real.sqrt d := by
  rw [spectralRatio_eq_square hd, Real.sqrt_sq]
  have hg := spectral_gap (a := a) hd
  have ha := neg_le_abs a
  apply div_nonneg _ (Real.sqrt_nonneg d)
  linarith

theorem inv_sqrt_spectralRatio {a d : ℝ} (hd : 0 < d) :
    1 / Real.sqrt (spectralRatio a d) =
      (Real.sqrt (a ^ 2 + d) - a) / Real.sqrt d := by
  have hs := Real.sq_sqrt (show 0 ≤ a ^ 2 + d by positivity)
  have hsd := Real.sq_sqrt hd.le
  have hsd0 : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hp : a + Real.sqrt (a ^ 2 + d) ≠ 0 := by
    have h := spectralPlus_pos (a := a) hd
    unfold spectralPlus at h
    linarith
  rw [sqrt_spectralRatio hd]
  field_simp
  nlinarith

/-- The precise ratio identity, including the factor 2 and the imaginary-cross sign. -/
theorem spectralRatio_identity {a d : ℝ} (hd : 0 < d) :
    Real.sqrt (spectralRatio a d) - 1 / Real.sqrt (spectralRatio a d) =
      2 * a / Real.sqrt d := by
  rw [inv_sqrt_spectralRatio hd, sqrt_spectralRatio hd]
  ring

theorem spectralRatio_zero {d : ℝ} (hd : 0 < d) : spectralRatio 0 d = 1 := by
  rw [spectralRatio_eq_square hd]
  simp [ne_of_gt (Real.sqrt_pos.mpr hd)]

/-- Both entries of the Gram data may vary. At a zero cross entry, the
derivative of the determinant cancels from the ratio derivative. -/
theorem hasDerivAt_spectralRatio_at_zero_cross
    {a d : ℝ → ℝ} {a' d' t : ℝ}
    (ha : HasDerivAt a a' t) (hd : HasDerivAt d d' t)
    (ha0 : a t = 0) (hd0 : 0 < d t) :
    HasDerivAt (fun s => spectralRatio (a s) (d s))
      (2 * a' / Real.sqrt (d t)) t := by
  have hsd0 : Real.sqrt (d t) ≠ 0 := (Real.sqrt_pos.mpr hd0).ne'
  have harg : a t ^ 2 + d t ≠ 0 := by simpa [ha0] using hd0.ne'
  have hsum := HasDerivAt.add (ha.pow 2) hd
  have hnum := HasDerivAt.add ha (hsum.sqrt harg)
  have hden := hd.sqrt hd0.ne'
  have hq := (hnum.div hden hsd0).pow 2
  have hq' : HasDerivAt
      (fun s => ((a s + Real.sqrt (a s ^ 2 + d s)) / Real.sqrt (d s)) ^ 2)
      (2 * a' / Real.sqrt (d t)) t := by
    apply hq.congr_deriv
    dsimp only [Pi.div_apply, Pi.add_apply, Pi.pow_apply]
    norm_num [ha0, hsd0]
    field_simp
    ring
  apply hq'.congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hd0)] with s hs
  exact spectralRatio_eq_square hs

theorem spectralRatio_deriv_ne_zero
    {a d : ℝ → ℝ} {a' d' t : ℝ}
    (ha : HasDerivAt a a' t) (hd : HasDerivAt d d' t)
    (ha0 : a t = 0) (hd0 : 0 < d t) (ha' : a' ≠ 0) :
    deriv (fun s => spectralRatio (a s) (d s)) t ≠ 0 := by
  rw [(hasDerivAt_spectralRatio_at_zero_cross ha hd ha0 hd0).deriv]
  exact div_ne_zero (mul_ne_zero two_ne_zero ha') (Real.sqrt_pos.mpr hd0).ne'

end CriticalEmbedding.NewBatch06
