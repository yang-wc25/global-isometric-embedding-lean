module

public import CriticalEmbedding.Correction.Phase1.OccupationDivisionChecks

/-!
# Coherent negative carriers on the same occupation coefficients

This verifies the coefficient-space conjugation used at TeX 2709. The physical
Hermite transform and conjugation of the geometric rows remain distinct
identifications. No new inverse is chosen for negative carrier labels.
-/

public section
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate

namespace CriticalEmbedding.Correction.Phase1

/-- Reversing the real carrier label conjugates its entire shifted multiplier. -/
theorem occupationCurlMultiplier_neg (m lp lm : ℝ) (p q : ℕ) :
    occupationCurlMultiplier (-m) lp lm p q = conj (occupationCurlMultiplier m lp lm p q) := by
  simp only [occupationCurlMultiplier_apply, map_mul, Complex.conj_I, Complex.conj_ofReal,
    neg_mul, Complex.ofReal_neg, mul_neg]

/-- Coefficientwise division commutes with conjugating both the data and the
multiplier. This uses exactly the already chosen diagonal operator. -/
theorem occupationDivision_conjugate {ι : Type*} (z f : ι → ℂ) :
    occupationDivision (fun i ↦ conj (z i)) (fun i ↦ conj (f i)) =
      fun i ↦ conj (occupationDivision z f i) := by
  funext i
  simp only [occupationDivision_apply, map_div₀]

/-- Positive and negative labels use a single coherent pair of solutions. -/
theorem occupationDivision_neg_carrier {ι : Type*} (m lp lm : ℝ)
    (p q : ι → ℕ) (f : ι → ℂ) :
    occupationDivision (fun i ↦ occupationCurlMultiplier (-m) lp lm (p i) (q i))
        (fun i ↦ conj (f i)) =
      fun i ↦ conj (occupationDivision
        (fun i ↦ occupationCurlMultiplier m lp lm (p i) (q i)) f i) := by
  simp_rw [occupationCurlMultiplier_neg]
  exact occupationDivision_conjugate _ f

/-- Every weighted square sum is identical for the coherent negative carrier;
there is no second loss or separate forcing-dependent choice. -/
theorem occupationDivision_neg_weighted_square_sum {ι : Type*} (m lp lm : ℝ)
    (p q : ι → ℕ) (f : ι → ℂ) (w : ι → ℝ)
    (hf : Summable fun i ↦ w i ^ 2 * ‖occupationDivision
      (fun j ↦ occupationCurlMultiplier m lp lm (p j) (q j)) f i‖^2) :
    let uMinus := occupationDivision
      (fun i ↦ occupationCurlMultiplier (-m) lp lm (p i) (q i)) (fun i ↦ conj (f i))
    let uPlus := occupationDivision
      (fun i ↦ occupationCurlMultiplier m lp lm (p i) (q i)) f
    Summable (fun i ↦ w i ^ 2 * ‖uMinus i‖^2) ∧
      (∑' i, w i ^ 2 * ‖uMinus i‖^2) = ∑' i, w i ^ 2 * ‖uPlus i‖^2 := by
  dsimp only
  rw [occupationDivision_neg_carrier]
  simp only [Complex.norm_conj]
  exact ⟨hf, trivial⟩

#print axioms occupationCurlMultiplier_neg
#print axioms occupationDivision_conjugate
#print axioms occupationDivision_neg_carrier
#print axioms occupationDivision_neg_weighted_square_sum

end CriticalEmbedding.Correction.Phase1
