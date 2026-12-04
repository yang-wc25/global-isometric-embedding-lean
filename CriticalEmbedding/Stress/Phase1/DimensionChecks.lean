import Lean

/-!
# Phase-one arithmetic checks for the Stress blueprint

These checks concern the exact integers in TeX lines 1481--1520 and 1535--1548
of manuscript commit 60a95780c6dbbfca98a43b67b6837965cf17ff1d.
They are independent of the unfrozen manifold and bundle interfaces.
They do not assert existence of the fixed-energy epimorphism, or the main theorem.
No public project entry point imports this verification module.
-/

namespace CriticalEmbedding.Stress.Phase1

/-- Exact arithmetic used by the Stress argument after the upstream row tests. -/
def StressDimensionBounds (n : Nat) : Prop :=
  let p := n / 20
  let h := n - 1
  let w := 2 * n - 1
  let k := (31 * n + 9) / 10
  let ell := 7 * n / 5
  -- Add before subtracting: `w - k + ell` would truncate in `Nat`.
  let r0 := w + ell - k
  let c := n + 1 - p
  let b0 := 2 * (h - 2)
  let e := min b0 (min (2 * c) (min (n + 1 + r0 - 2 * p) (2 * c + 1)))
  3 ≤ h ∧
  ell ≤ k ∧
  k ≤ 4 * n - 1 ∧
  w + ell = k + r0 ∧
  2 * p + 4 < r0 ∧
  c + p = n + 1 ∧
  2 < c ∧
  n + 1 + p < w ∧
  n + 2 < 4 * h - 1 ∧
  n + 5 < b0 ∧
  n + 5 < e

/-- A sufficient tail for this section's elementary dimension inequalities only. -/
theorem stressDimensionBounds_of_forty_le (n : Nat) (hn : 40 ≤ n) :
    StressDimensionBounds n := by
  unfold StressDimensionBounds
  omega

/-- The stronger row margin stated in the upstream second-mark comparison. -/
theorem secondMarkMargin_of_sixty_le (n : Nat) (hn : 60 ≤ n) :
    2 * (n / 20) + 8 < (2 * n - 1 + 7 * n / 5) - (31 * n + 9) / 10 := by
  omega

/-- The exact range needed before the Thom shift in line 1535. -/
theorem relativeDeletionRange (n c b0 e j : Nat)
    (hc : c ≤ n + 2) (hb0 : n + 5 < b0) (he : n + 5 < e)
    (hj : j ≤ n + 2 - c) :
    j + 1 < min b0 (e - c) := by
  omega

/-- The ambient deletion range used in the same line. -/
theorem ambientDeletionRange (n e j : Nat)
    (he : n + 5 < e) (hj : j ≤ n + 2) : j + 1 < e := by
  omega

/-- The held kernel bundle rank w exceeds the actual base dimension n+1+p. -/
theorem stableCancellationDimension (n : Nat) (hn : 4 ≤ n) :
    n + 1 + n / 20 < 2 * n - 1 := by
  omega

#print axioms stressDimensionBounds_of_forty_le
#print axioms secondMarkMargin_of_sixty_le
#print axioms relativeDeletionRange
#print axioms ambientDeletionRange
#print axioms stableCancellationDimension

end CriticalEmbedding.Stress.Phase1
