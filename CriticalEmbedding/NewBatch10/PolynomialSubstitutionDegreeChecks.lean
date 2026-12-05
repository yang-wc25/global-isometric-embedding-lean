import CriticalEmbedding.NewBatch10.PolynomialSubstitutionDegree
import Mathlib.Data.ZMod.Basic

/-! # Kernel and boundary checks for the total degree of a substitution -/

open CriticalEmbedding.NewBatch10 MvPolynomial

#print axioms totalDegree_bind₁_le
#check @totalDegree_bind₁_le

-- Both index types are infinite and each substituted polynomial has a nonzero constant term.
example :
    let f : ℕ → MvPolynomial ℕ ℕ := fun j ↦ X j ^ 2 + 1
    (bind₁ f ((X 0 : MvPolynomial ℕ ℕ) ^ 3)).totalDegree ≤ 6 := by
  intro f
  have hf (j : ℕ) : (f j).totalDegree ≤ 2 := by
    change ((X j : MvPolynomial ℕ ℕ) ^ 2 + 1).totalDegree ≤ 2
    exact (totalDegree_add _ _).trans (by simp)
  exact (totalDegree_bind₁_le f ((X 0 : MvPolynomial ℕ ℕ) ^ 3) 2 hf).trans
    (Nat.mul_le_mul_right 2 (totalDegree_X_pow (R := ℕ) (0 : ℕ) 3).le)

-- A degree-zero substitution produces a constant for arbitrary source and target types.
example {R σ τ : Type*} [CommSemiring R] (c : σ → R) (P : MvPolynomial σ R) :
    (bind₁ (fun i ↦ (C (c i) : MvPolynomial τ R)) P).totalDegree = 0 := by
  apply Nat.le_zero.mp
  simpa only [Nat.mul_zero] using
    totalDegree_bind₁_le (fun i ↦ (C (c i) : MvPolynomial τ R)) P 0 (fun _ ↦ by simp)

-- The two distinct source generators become one target generator and cancel modulo two.
example :
    let f : Fin 2 → MvPolynomial ℕ (ZMod 2) := fun _ ↦ X 0
    let P : MvPolynomial (Fin 2) (ZMod 2) := X 0 + X 1
    (bind₁ f P).totalDegree ≤ P.totalDegree * 1 ∧ (bind₁ f P).totalDegree = 0 := by
  intro f P
  constructor
  · exact totalDegree_bind₁_le f P 1 (fun _ ↦ by simp [f])
  · have h : bind₁ f P = 0 := by
      dsimp only [P]
      rw [map_add, bind₁_X_right, bind₁_X_right]
      exact ZModModule.add_self (X 0 : MvPolynomial ℕ (ZMod 2))
    rw [h, totalDegree_zero]
