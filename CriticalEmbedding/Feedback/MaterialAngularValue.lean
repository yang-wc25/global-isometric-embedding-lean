import CriticalEmbedding.Coefficients.NativeWeightedMaterialJets

/-!
# Values of angular weights on an actual lattice

At a fixed spatial node the angular estimate reads only the positive
part of a polynomial. The purchased coefficient jets already bound that
quantity, uniformly over every width up to the spatial scale. This
calculation uses neither a lower bound nor derivatives of a square root.
-/

noncomputable section
open Set CriticalEmbedding.Installation CriticalEmbedding.Coefficients.Continuation
open scoped BigOperators ContDiff
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

/-- The exact order-zero polynomial price used in the weighted angular
comparison. No sign assumptions on the coefficients are needed. -/
theorem angular_weight_of_coefficient_prices
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p J : ℕ) (w : {x : ℝ // 0 < x}) (O : Set V)
    (f : ℕ → V → ℝ) (C : ℕ → ℝ)
    (source : ∀ k ≤ p, WeightedJetBound (J-k) w O (fun z ↦ (w:ℝ)^k • f k z) (C k))
    (d : ℝ) (nonneg : 0 ≤ d) (within : d ≤ (w:ℝ)) (z : V) (member : z ∈ O) :
    max 0 (∑ j : Fin (p+1), d^j.val * f j.val z) ≤
      ∑ j : Fin (p+1), ((2:ℝ)^0)^(j.val+1) * |C j.val| := by
  refine max_le (Finset.sum_nonneg (fun _ _ ↦ by positivity)) ?_
  refine Finset.sum_le_sum ?_
  intro j _
  have value := (source j.val (Nat.le_of_lt_succ j.isLt)).2 0 (Nat.zero_le _) z member
  rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,smul_eq_mul,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg (pow_nonneg w.property.le _)] at value
  rw [pow_zero,one_pow,one_mul]
  calc
    _ ≤ |d^j.val * f j.val z| := le_abs_self _
    _ = d^j.val * |f j.val z| := by rw [abs_mul,abs_of_nonneg (pow_nonneg nonneg _)]
    _ ≤ (w:ℝ)^j.val * |f j.val z| :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nonneg within _) (abs_nonneg _)
    _ ≤ |C j.val| := value.trans (le_abs_self _)

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
