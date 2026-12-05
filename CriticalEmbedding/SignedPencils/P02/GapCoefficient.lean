import Mathlib.Data.Nat.Choose.Sum

/-! # The coefficient of a singular-value gap

For positive `s`, manuscript lines 1819–1821 index the sum by `1 ≤ u ≤ s`.
Here the summation index is one smaller.  Degree zero has the empty sum.
-/

namespace CriticalEmbedding.SignedPencils.P02

/-- The nonnegative integer `a_s` of the pencil gap calculation. -/
def gapCoefficient (n s : ℕ) : ℕ :=
  ∑ u ∈ Finset.range s, 2 ^ u * n.choose (u + 1) * (s - 1).choose u

@[simp] theorem gapCoefficient_zero (n : ℕ) : gapCoefficient n 0 = 0 := by
  simp [gapCoefficient]

@[simp] theorem gapCoefficient_one (n : ℕ) : gapCoefficient n 1 = n := by
  simp [gapCoefficient]

end CriticalEmbedding.SignedPencils.P02
