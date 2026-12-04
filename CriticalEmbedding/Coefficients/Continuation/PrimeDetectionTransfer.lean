module

public import CriticalEmbedding.Coefficients.Continuation.PrimeMinorDetection

/-! The finite exceptional-prime split at manuscript lines 1145–1163.
All reading counts below refer to the same actual integral row array. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

/-- Restricting a row array along an embedding cannot create extra detecting
rows. This preserves the actual entries and the tested vector. -/
theorem detectionCard_le_of_rowEmbedding {I J H K : Type*}
    [Fintype I] [Fintype J] [Fintype H] [Field K] [DecidableEq K]
    (A : H → I → K) (e : J ↪ H) (v : I → K) :
    (Finset.univ.filter fun i => dotProduct (A (e i)) v ≠ 0).card ≤
      (Finset.univ.filter fun i => dotProduct (A i) v ≠ 0).card := by
  classical
  have hsub : (Finset.univ.filter fun i => dotProduct (A (e i)) v ≠ 0).map e ⊆
      Finset.univ.filter (fun i => dotProduct (A i) v ≠ 0) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  simpa only [Finset.card_map] using Finset.card_le_card hsub

/-- Outside the first batch's actual minor-product divisors, its own rows
already meet the detector threshold. No probabilistic choice remains here. -/
theorem firstBatchDetectsAwayFromMinorProduct {n m : ℕ} [Fact m.Prime]
    (A : Fin (2 * n) → Fin (n / 20) → ℤ)
    (hm : ¬ (m : ℤ) ∣ rowMinorProduct A)
    (v : Fin (n / 20) → ZMod m) (hv : v ≠ 0) :
    7 * n / 5 ≤
      (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ZMod m)) v ≠ 0).card := by
  classical
  have hz := fewZeroRowsAwayFromMinorProduct A hm v hv
  have hc : (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ZMod m)) v = 0).card +
      (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ZMod m)) v ≠ 0).card =
      2 * n := by
    simpa only [Finset.card_univ, Fintype.card_fin, ne_eq] using
      (Finset.univ : Finset (Fin (2 * n))).card_filter_add_card_filter_not
        (fun i => dotProduct (fun j => (A i j : ZMod m)) v = 0)
  omega

/-- Only finitely many prime residue conditions remain after choosing the
first batch. This theorem transfers those concrete conditions to every prime
for the same full integral array; it does not assume an all-prime conclusion. -/
theorem allPrimeDetectionOfTwoBatches {n : ℕ} {H : Type*} [Fintype H]
    (A : H → Fin (n / 20) → ℤ)
    (first second : Fin (2 * n) ↪ H)
    (hfirst : ∀ e : Fin (n / 20) ↪ Fin (2 * n),
      Matrix.det (Matrix.submatrix (fun i j => A (first i) j) e id) ≠ 0)
    (hsmall : ∀ m : ℕ, m.Prime → m ≤ 100 →
      ∀ v : Fin (n / 20) → ZMod m, v ≠ 0 →
        7 * n / 5 ≤
          (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ZMod m)) v ≠ 0).card)
    (hexceptional : ∀ m ∈ (rowMinorProduct (fun i j => A (first i) j)).natAbs.primeFactors,
      100 < m → ∀ v : Fin (n / 20) → ZMod m, v ≠ 0 →
        7 * n / 5 ≤
          (Finset.univ.filter fun i => dotProduct (fun j => (A (second i) j : ZMod m)) v ≠ 0).card) :
    ∀ m : ℕ, m.Prime → ∀ v : Fin (n / 20) → ZMod m, v ≠ 0 →
      7 * n / 5 ≤
        (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ZMod m)) v ≠ 0).card := by
  classical
  intro m hm v hv
  letI : Fact m.Prime := ⟨hm⟩
  by_cases hsmallm : m ≤ 100
  · exact hsmall m hm hsmallm v hv
  · have hlarge : 100 < m := Nat.lt_of_not_ge hsmallm
    by_cases hdiv : (m : ℤ) ∣ rowMinorProduct (fun i j => A (first i) j)
    · have hmem := (rowMinorPrimeFactors (fun i j => A (first i) j) hfirst m).mpr ⟨hm, hdiv⟩
      exact (hexceptional m hmem hlarge v hv).trans
        (detectionCard_le_of_rowEmbedding (fun i j => (A i j : ZMod m)) second v)
    · exact (firstBatchDetectsAwayFromMinorProduct (fun i j => A (first i) j) hdiv v hv).trans
        (detectionCard_le_of_rowEmbedding (fun i j => (A i j : ZMod m)) first v)

#print axioms detectionCard_le_of_rowEmbedding
#print axioms firstBatchDetectsAwayFromMinorProduct
#print axioms allPrimeDetectionOfTwoBatches

end CriticalEmbedding.Coefficients.Continuation
