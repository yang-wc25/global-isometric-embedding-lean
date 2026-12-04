module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Int.Cast.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic checks for the correction interface

The first calculation specializes to the real eigenvalues in manuscript lines
2691–2699. The second identifies the residual of a finite number of linear
returns, as used at lines 2717–2722 and 2942–2959.
-/

public section

set_option autoImplicit false

namespace CriticalEmbedding.Correction.Phase1

/-- At the shifted occupations, condition (A) supplies the denominator floor
and, for positive ε, every denominator is nonzero. -/
theorem shiftedCurlFloor_of_diophantine {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {ε r lambdaPlus lambdaMinus : 𝕜} (hε : 0 < ε) (hm : lambdaMinus < 0)
    (hr : r = lambdaPlus / |lambdaMinus|)
    (hA : ∀ j : ℕ, 0 < j → ∀ i : ℤ, ε / (j : 𝕜) ^ 2 ≤ |(j : 𝕜) * r - (i : 𝕜)|) :
    (∀ p q : ℕ, |lambdaMinus| * ε / ((p : 𝕜) + 1) ^ 2 ≤
      |((p : 𝕜) + 1) * lambdaPlus + ((q : 𝕜) + 1) * lambdaMinus|) ∧
    (∀ p q : ℕ, 0 < |((p : 𝕜) + 1) * lambdaPlus + ((q : 𝕜) + 1) * lambdaMinus|) := by
  have habs : 0 < |lambdaMinus| := abs_pos.mpr (ne_of_lt hm)
  have hscale := (eq_div_iff habs.ne').mp hr
  have floor (p q : ℕ) : |lambdaMinus| * ε / ((p : 𝕜) + 1) ^ 2 ≤
      |((p : 𝕜) + 1) * lambdaPlus + ((q : 𝕜) + 1) * lambdaMinus| := by
    have hgap := hA (p + 1) (Nat.succ_pos p) ((q : ℤ) + 1)
    simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast,
      Int.cast_one] at hgap
    have hshift : (((p : 𝕜) + 1) * r - ((q : 𝕜) + 1)) * |lambdaMinus| =
        ((p : 𝕜) + 1) * lambdaPlus + ((q : 𝕜) + 1) * lambdaMinus := by
      rw [sub_mul, mul_assoc, hscale, abs_of_neg hm]
      ring
    calc
      |lambdaMinus| * ε / ((p : 𝕜) + 1) ^ 2
          = (ε / ((p : 𝕜) + 1) ^ 2) * |lambdaMinus| := by ring
      _ ≤ |((p : 𝕜) + 1) * r - ((q : 𝕜) + 1)| * |lambdaMinus| :=
        mul_le_mul_of_nonneg_right hgap habs.le
      _ = _ := by rw [← hshift, abs_mul, abs_abs]
  exact ⟨floor, fun p q ↦ lt_of_lt_of_le (by positivity) (floor p q)⟩

/-- For an approximate right inverse, the residual after L corrections is the
L-th power of the one-step residual on the forcing space. -/
theorem finiteCorrection_identity {k V W : Type*} [Semiring k]
    [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    (P : V →ₗ[k] W) (R : W →ₗ[k] V) (L : ℕ) :
    let E : Module.End k W := 1 - P.comp R
    let RL := R.comp (∑ j ∈ Finset.range L, E ^ j)
    P.comp RL = 1 - E ^ L := by
  dsimp only
  rw [← LinearMap.comp_assoc, ← Module.End.mul_eq_comp]
  simpa only [sub_sub_cancel] using
    (mul_neg_geom_sum (1 - P.comp R : Module.End k W) L)

#print axioms shiftedCurlFloor_of_diophantine
#print axioms finiteCorrection_identity

end CriticalEmbedding.Correction.Phase1
