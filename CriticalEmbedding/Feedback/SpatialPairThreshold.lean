import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds

/-! A single advance purchase for both quadratic families.
The exponent budget is twice the sampling loss. Multiplication
by the actual active-pair count leaves a positive power of h. -/

noncomputable section
open scoped NNReal
namespace CriticalEmbedding.Convergence

/-- The constant uses the chart overlap, the cost of one register
and the estimates for one mode. All three can be fixed before the
amplitude, angular nodes and actual active subsets are chosen. -/
def pairModeLimit (cells : ℕ) (register unitCost : ℝ≥0) : {v : ℝ // 0 < v} :=
  let K : ℝ := (cells:ℝ)*4*(register:ℝ)^2*(unitCost:ℝ)
  ⟨fixedSourceThreshold K (1/80) 1,
    (fixedSourceThreshold_spec (show 0 ≤ K by dsimp only [K]; positivity)
      (by norm_num : (0:ℝ) < 1/80) zero_lt_one).1⟩

/-- Square the register count, including the loss, before spending
the common power margin. This also permits an empty register. -/
theorem pairModeLimit_paid {h loss : ℝ} (hp : 0 < h)
    (cells : ℕ) (register unitCost : ℝ≥0)
    (tiny : h ≤ (pairModeLimit cells register unitCost:ℝ)) (reserve : loss ≤ 1/160)
    {active count : ℕ} (many : (active:ℝ) ≤ (register:ℝ)*h^(-loss))
    (size : count ≤ cells*(4*active^2)) :
    (count:ℝ)*((unitCost:ℝ)*h^(1/40:ℝ)) ≤ 1 := by
  let K : ℝ := (cells:ℝ)*4*(register:ℝ)^2*(unitCost:ℝ)
  have kp : 0 ≤ K := by dsimp only [K]; positivity
  have pre := fixedSourceThreshold_spec kp (by norm_num : (0:ℝ) < 1/80) zero_lt_one
  have one : h ≤ 1 := tiny.trans pre.2.1.le
  have final := pre.2.2 h 1 hp tiny zero_lt_one le_rfl 1 le_rfl K kp le_rfl
  rw [one_mul,pow_one,mul_comm] at final
  have cardinal : (count:ℝ) ≤ (cells:ℝ)*(4*(active:ℝ)^2) := by exact_mod_cast size
  have power : (h^(-loss))^2 * h^(1/40:ℝ) = h^(-loss*2+1/40) := by
    rw [Real.rpow_add hp,← Real.rpow_mul_natCast hp.le]
    norm_num
  calc
    _ ≤ (cells:ℝ)*(4*((register:ℝ)*h^(-loss))^2)*((unitCost:ℝ)*h^(1/40:ℝ)) := by
      refine mul_le_mul_of_nonneg_right (cardinal.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) many 2) (by norm_num)) (Nat.cast_nonneg _)
    _ = K * ((h^(-loss))^2*h^(1/40:ℝ)) := by dsimp only [K]; ring
    _ ≤ K * h^(1/80:ℝ) := by
      rw [power]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp one (by linarith)) kp
    _ ≤ 1 := final

/-- The two expenditures are the actual mode targets. The first
absorbs the physical determinant loss. The second pays every chosen
comparison derivative with the same constant and margin. -/
theorem pairModeLimit_fields {h δ loss : ℝ} (hp : 0 < h) (hd : 0 < δ)
    (cells : ℕ) (register unitCost : ℝ≥0)
    (tiny : h ≤ (pairModeLimit cells register unitCost:ℝ)) (reserve : loss ≤ 1/160)
    {active count : ℕ} (many : (active:ℝ) ≤ (register:ℝ)*h^(-loss))
    (size : count ≤ cells*(4*active^2)) :
    (count:ℝ)*((Real.sqrt h)^2*((unitCost:ℝ)*δ^(-3/2:ℝ))) ≤
        h^(1-1/40:ℝ)*δ^(-3/2:ℝ) ∧
    (count:ℝ)*((Real.sqrt h)^2*((unitCost:ℝ)*h^(9/8+1/40:ℝ))) ≤ h^(2+1/8:ℝ) := by
  have charge := pairModeLimit_paid hp cells register unitCost tiny reserve many size
  rw [Real.sq_sqrt hp.le]
  have shift : h^(1/40:ℝ)*h^(1-1/40:ℝ) = h := by
    rw [← Real.rpow_add hp,show (1/40:ℝ)+(1-1/40) = 1 by norm_num,Real.rpow_one]
  have second : h * h^(9/8+1/40:ℝ) = h^(1/40:ℝ)*h^(2+1/8:ℝ) := by
    rw [← Real.rpow_add hp,show (1/40:ℝ)+(2+1/8) = 1+(9/8+1/40) by norm_num,
      Real.rpow_add hp (1:ℝ) (9/8+1/40),Real.rpow_one]
  constructor
  · calc
      _ = ((count:ℝ)*((unitCost:ℝ)*h^(1/40:ℝ)))*(h^(1-1/40:ℝ)*δ^(-3/2:ℝ)) := by
        calc
          _ = (count:ℝ)*unitCost*h*δ^(-3/2:ℝ) := by ring
          _ = (count:ℝ)*unitCost*(h^(1/40:ℝ)*h^(1-1/40:ℝ))*δ^(-3/2:ℝ) := by rw [shift]
          _ = _ := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) charge
  · calc
      _ = (count:ℝ)*unitCost*(h*h^(9/8+1/40:ℝ)) := by ring
      _ = ((count:ℝ)*((unitCost:ℝ)*h^(1/40:ℝ)))*h^(2+1/8:ℝ) := by rw [second]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) charge

#print axioms pairModeLimit_paid
#print axioms pairModeLimit_fields

end CriticalEmbedding.Convergence
end
