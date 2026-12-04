module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The first-batch minor product and unexceptional primes, lines 1140–1163. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

variable {J K : Type*} [Fintype J] {p : ℕ}

/-- A nonzero vector can vanish on fewer than `p` rows of a full-spark matrix.
This also applies over the reals to the tangent readings. -/
theorem fewZeroRowsOfFullSpark [Field K] [DecidableEq K] (A : Matrix J (Fin p) K)
    (hA : ∀ e : Fin p ↪ J, (A.submatrix e id).det ≠ 0)
    (v : Fin p → K) (hv : v ≠ 0) :
    (Finset.univ.filter fun i => dotProduct (A i) v = 0).card < p := by
  classical
  by_contra! hcount
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin p)
    (s := Finset.univ.filter fun i => dotProduct (A i) v = 0) (by simpa using hcount)
  let C := A.submatrix e id
  have hC : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr (hA e))
  have hz : C.mulVec v = 0 := by
    funext i
    exact (Finset.mem_filter.mp (he (Set.mem_range_self i))).2
  apply hv
  exact Matrix.mulVec_injective_iff_isUnit.mpr hC (hz.trans (Matrix.mulVec_zero C).symm)

/-- The integer product of all named square maximal minors of the first row batch. -/
noncomputable def rowMinorProduct (A : Matrix J (Fin p) ℤ) : ℤ := by
  classical
  exact ∏ e : Fin p ↪ J, (A.submatrix e id).det

theorem rowMinorProduct_ne_zero (A : Matrix J (Fin p) ℤ)
    (hA : ∀ e : Fin p ↪ J, (A.submatrix e id).det ≠ 0) : rowMinorProduct A ≠ 0 := by
  classical
  exact Finset.prod_ne_zero_iff.mpr fun e _ => hA e

/-- Reduction modulo a prime outside the determinant-product divisors preserves
all square minors and the resulting bound on vanishing readings. -/
theorem fewZeroRowsAwayFromMinorProduct (A : Matrix J (Fin p) ℤ) {m : ℕ} [Fact m.Prime]
    (hm : ¬ (m : ℤ) ∣ rowMinorProduct A) (v : Fin p → ZMod m) (hv : v ≠ 0) :
    (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ZMod m)) v = 0).card < p := by
  classical
  let B := A.map (Int.cast : ℤ → ZMod m)
  apply fewZeroRowsOfFullSpark B _ v hv
  intro e
  change ((A.submatrix e id).map (Int.cast : ℤ → ZMod m)).det ≠ 0
  rw [← Int.cast_det, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  apply hm
  exact h.trans (Finset.dvd_prod_of_mem (fun f : Fin p ↪ J => (A.submatrix f id).det)
    (Finset.mem_univ e))

/-- The single computed finite set of exceptional primes is the set of prime
divisors of the absolute value of the nonzero integer minor product. -/
theorem rowMinorPrimeFactors (A : Matrix J (Fin p) ℤ)
    (hA : ∀ e : Fin p ↪ J, (A.submatrix e id).det ≠ 0) (m : ℕ) :
    m ∈ (rowMinorProduct A).natAbs.primeFactors ↔ m.Prime ∧ (m : ℤ) ∣ rowMinorProduct A := by
  have hD := rowMinorProduct_ne_zero A hA
  have hN : (rowMinorProduct A).natAbs ≠ 0 := by simpa using hD
  rw [Nat.mem_primeFactors_of_ne_zero hN, Int.natCast_dvd]

#print axioms fewZeroRowsOfFullSpark
#print axioms rowMinorProduct_ne_zero
#print axioms fewZeroRowsAwayFromMinorProduct
#print axioms rowMinorPrimeFactors

end CriticalEmbedding.Coefficients.Continuation
