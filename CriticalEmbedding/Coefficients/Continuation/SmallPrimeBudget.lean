module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith

/-! The exact small-prime probability bill at manuscript lines 1123–1138. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

/-- The detection threshold does not exceed the true mean, and the sum of at
most `m^(n/20)` one-vector Hoeffding bills is strictly below one.
The natural divisions in the test count and threshold are the paper's floors. -/
theorem smallPrimeMeanAndUnionBudget {m n : ℕ} (hm : m.Prime) (hsmall : m ≤ 100) (hn : 0 < n) :
    (↑(7 * n / 5) : ℝ) ≤ 4 * (n : ℝ) * (1 - 1 / (m : ℝ)) ∧
    (m : ℝ) ^ (n / 20) * Real.exp
      (-(4 * (n : ℝ) * (1 - 1 / (m : ℝ)) - (↑(7 * n / 5) : ℝ)) ^ 2 /
        (4 * (n : ℝ) / 2)) < 1 := by
  let d : ℝ := 4 * (n : ℝ) * (1 - 1 / (m : ℝ)) - (↑(7 * n / 5) : ℝ)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL : (↑(7 * n / 5) : ℝ) * 5 ≤ 7 * (n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (7 * n) 5
  have hp : (↑(n / 20) : ℝ) * 20 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 20
  have hpN := mul_le_mul_of_nonneg_right hp hnR.le
  have hmass₂ : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm.two_le
  have hhalf : (1 : ℝ) / 2 ≤ 1 - 1 / (m : ℝ) := by
    linarith only [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hm₂]
  have hd : 3 * (n : ℝ) / 5 ≤ d := by
    dsimp [d]
    linarith only [hL, mul_le_mul_of_nonneg_left hhalf
      (by positivity : 0 ≤ 4 * (n : ℝ))]
  constructor
  · dsimp [d] at hd
    linarith only [hd, hnR]
  · change (m : ℝ) ^ (n / 20) * Real.exp (-d ^ 2 / (4 * (n : ℝ) / 2)) < 1
    rw [show 4 * (n : ℝ) / 2 = 2 * (n : ℝ) by ring]
    have finish (c : ℝ) (hc : (m : ℝ) ≤ Real.exp c)
        (hbill : (↑(n / 20) : ℝ) * c * (2 * (n : ℝ)) < d ^ 2) :
        (m : ℝ) ^ (n / 20) * Real.exp (-d ^ 2 / (2 * (n : ℝ))) < 1 := by
      calc
        _ ≤ (Real.exp c) ^ (n / 20) * Real.exp (-d ^ 2 / (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc _)
            (Real.exp_nonneg _)
        _ = Real.exp ((↑(n / 20) : ℝ) * c + -d ^ 2 / (2 * (n : ℝ))) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
        _ < 1 := by
          rw [Real.exp_lt_one_iff]
          have hh := (lt_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mpr hbill
          rw [neg_div, ← sub_eq_add_neg]
          exact sub_neg.mpr hh
    by_cases htwo : m = 2
    · apply finish 1 (by simpa [htwo] using hmass₂)
      have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * (n : ℝ) / 5) hd 2
      nlinarith only [hs, hpN, sq_pos_of_pos hnR]
    · have hm₃ : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by have := hm.two_le; omega)
      have hthird : (2 : ℝ) / 3 ≤ 1 - 1 / (m : ℝ) := by
        linarith only [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hm₃]
      have hd' : (n : ℝ) ≤ d := by
        dsimp [d]
        linarith only [hL, hnR, mul_le_mul_of_nonneg_left hthird
          (by positivity : 0 ≤ 4 * (n : ℝ))]
      have h100 : (100 : ℝ) ≤ Real.exp 7 := by
        calc
          _ ≤ (2 : ℝ) ^ 7 := by norm_num
          _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) hmass₂ _
          _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
      apply finish 7 ((show (m : ℝ) ≤ 100 by exact_mod_cast hsmall).trans h100)
      have hs := pow_le_pow_left₀ hnR.le hd' 2
      nlinarith only [hs, hpN, sq_pos_of_pos hnR]

#print axioms smallPrimeMeanAndUnionBudget

end CriticalEmbedding.Coefficients.Continuation
