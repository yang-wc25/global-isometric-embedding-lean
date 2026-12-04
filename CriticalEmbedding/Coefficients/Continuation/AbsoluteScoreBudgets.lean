module

public import CriticalEmbedding.Coefficients.Continuation.SmallPrimeBudget

/-! Explicit absolute arithmetic tails for manuscript 1395, 1443 and
1452–1460. The coefficient `C` of an upstream square-root loss bound is
fixed before `n`, and no material manifold enters the threshold. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

/-- A quadratic loss estimate yields an explicit linear reserve. -/
theorem maskBudget_of_squared {C n D : ℕ} (hn : 6400 * (C + 1) ≤ n)
    (hD : D ^ 2 ≤ C * n) : 80 * D ≤ n := by
  by_contra h
  have hbig : n + 1 ≤ 80 * D := by omega
  have hsquare := Nat.pow_le_pow_left hbig 2
  have hcharge := Nat.mul_le_mul_right n hn
  nlinarith

/-- The exact ceilings leave room for every mask loss within this reserve. -/
theorem fixedScoreListBudget {n D : ℕ} (hn : 80 ≤ n) (hD : 80 * D ≤ n) :
    (123 * n + 39) / 40 + D ≤ (31 * n + 9) / 10 := by
  omega

/-- The dimension left after completing a distinguishing list exceeds the
two angular dimensions plus eight on an explicit absolute tail. Natural
subtraction is performed only after adding the distinguishing list size. -/
theorem distinguishingScoreDimension {n : ℕ} (hn : 100 ≤ n) :
    2 * (n / 20) + 8 < ((2 * n - 1) + 7 * n / 5) - (31 * n + 9) / 10 := by
  omega

/-- Full-spark tangent readings supply strictly more than the target list
size, for every positive dimension, with the exact stated floors. -/
theorem varyingScoreListBudget {n : ℕ} (hn : 0 < n) :
    (31 * n + 9) / 10 < 4 * n - n / 20 + 1 := by
  omega

/-- A threshold depends only on the absolute loss coefficient. This is an
arithmetic consequence; the geometric loss estimate is still an input. -/
theorem absoluteScoreBudgetTail (C : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ D : ℕ, D ^ 2 ≤ C * n →
      (123 * n + 39) / 40 + D ≤ (31 * n + 9) / 10 ∧
      2 * (n / 20) + 8 < ((2 * n - 1) + 7 * n / 5) - (31 * n + 9) / 10 ∧
      (31 * n + 9) / 10 < 4 * n - n / 20 + 1 := by
  refine ⟨max 100 (6400 * (C + 1)), ?_⟩
  intro n hn D hD
  have hn100 : 100 ≤ n := (le_max_left _ _).trans hn
  have hnC : 6400 * (C + 1) ≤ n := (le_max_right _ _).trans hn
  exact ⟨fixedScoreListBudget (by omega) (maskBudget_of_squared hnC hD),
    distinguishingScoreDimension hn100, varyingScoreListBudget (by omega)⟩

#print axioms maskBudget_of_squared
#print axioms fixedScoreListBudget
#print axioms distinguishingScoreDimension
#print axioms varyingScoreListBudget
#print axioms absoluteScoreBudgetTail

end CriticalEmbedding.Coefficients.Continuation
