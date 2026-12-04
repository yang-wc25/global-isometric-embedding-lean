module

public import CriticalEmbedding.Coefficients.Continuation.FiniteFieldDetection
public import Mathlib.Data.Nat.Choose.Bounds

/-! The second batch of rows in manuscript lines 1149–1158. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Set MeasureTheory ProbabilityTheory

variable {I J K : Type*} [Fintype I] [Fintype J] [Field K] [Fintype K]
  [MeasurableSpace K] [MeasurableSingletonClass K]

/-- The probability that a named set of distinct rows has zero reading on one vector. -/
theorem uniformRowsZeroOnSubset (v : I → K) (hv : v ≠ 0) (s : Finset J) :
    (Measure.pi fun _ : J => uniformOn (Set.univ : Set (I → K))).real
      {A : J → I → K | ∀ i ∈ s, dotProduct (A i) v = 0} =
        (1 / (Fintype.card K : ℝ)) ^ s.card := by
  change (Measure.pi fun _ : J => uniformOn (Set.univ : Set (I → K))).real
    ((s : Set J).pi fun _ => {x : I → K | dotProduct x v = 0}) = _
  rw [measureReal_def, Measure.pi_pi_finset, ENNReal.toReal_prod]
  simp only [← measureReal_def, uniformDotReadoutReal v hv 0, Finset.prod_const]

/-- If the finite union bound is below one, one actual array has fewer than
`k` vanishing rows on each nonzero vector over the field. -/
theorem existsUniformArrayFewZeroRows [DecidableEq K] (k : ℕ)
    (hbudget : (Fintype.card K) ^ Fintype.card I * 2 ^ Fintype.card J <
      (Fintype.card K) ^ k) :
    ∃ A : J → I → K, ∀ v : I → K, v ≠ 0 →
      (Finset.univ.filter fun i => dotProduct (A i) v = 0).card < k := by
  classical
  let T : Finset (I → K) := Finset.univ.erase 0
  let B : Finset (Finset J) := Finset.univ.powersetCard k
  let μ := Measure.pi fun _ : J => uniformOn (Set.univ : Set (I → K))
  let E (v : I → K) (s : Finset J) := {A : J → I → K | ∀ i ∈ s, dotProduct (A i) v = 0}
  let bad := ⋃ v ∈ T, ⋃ s ∈ B, E v s
  have hT : T.card ≤ (Fintype.card K) ^ Fintype.card I := by
    calc
      _ ≤ (Finset.univ : Finset (I → K)).card := Finset.card_le_card (Finset.erase_subset ..)
      _ = _ := by simp
  have hB : B.card ≤ 2 ^ Fintype.card J := by
    simpa [B] using Nat.choose_le_two_pow (Fintype.card J) k
  have hnat := (Nat.mul_le_mul hT hB).trans_lt hbudget
  have hq : 0 < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsmall : (T.card : ℝ) * B.card * (1 / (Fintype.card K : ℝ)) ^ k < 1 := by
    rw [div_pow, one_pow, mul_one_div, div_lt_one (pow_pos hq _)]
    exact_mod_cast hnat
  have hbad : μ.real bad < 1 := by
    refine lt_of_le_of_lt ?_ hsmall
    calc
      μ.real bad ≤ ∑ v ∈ T, μ.real (⋃ s ∈ B, E v s) := measureReal_biUnion_finset_le T _
      _ ≤ ∑ v ∈ T, ∑ s ∈ B, μ.real (E v s) :=
        Finset.sum_le_sum fun v _ => measureReal_biUnion_finset_le B (E v)
      _ = ∑ _v ∈ T, ∑ _s ∈ B, (1 / (Fintype.card K : ℝ)) ^ k := by
        apply Finset.sum_congr rfl
        intro v hv
        have hv' : v ≠ 0 := (Finset.mem_erase.mp hv).1
        apply Finset.sum_congr rfl
        intro s hs
        exact (uniformRowsZeroOnSubset v hv' s).trans
          (congrArg (fun d : ℕ => (1 / (Fintype.card K : ℝ)) ^ d)
            (Finset.mem_powersetCard.mp hs).2)
      _ = _ := by simp [mul_assoc]
  have hex : ∃ A, A ∉ bad := by
    by_contra! h
    have hall : bad = Set.univ := Set.eq_univ_of_forall h
    simp [hall] at hbad
  obtain ⟨A, hA⟩ := hex
  refine ⟨A, fun v hv => ?_⟩
  by_contra! hz
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq hz
  apply hA
  refine Set.mem_iUnion₂.mpr ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, ?_⟩
  refine Set.mem_iUnion₂.mpr ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, ?_⟩
  exact fun i hi => (Finset.mem_filter.mp (hsub hi)).2

/-- Integer arithmetic suffices for the large-prime budget at every positive dimension. -/
theorem secondBatchUnionBudget {m n : ℕ} (hn : 0 < n) (hm : 100 < m) :
    m ^ (n / 20) * 2 ^ (2 * n) < m ^ (2 * n - 7 * n / 5) := by
  let p := n / 20
  let k := 2 * n - 7 * n / 5
  have hgap : n ≤ 2 * (k - p) := by dsimp [k, p]; omega
  have hpk : p ≤ k := by dsimp [k, p]; omega
  have hpow : (4 : ℕ) ^ n < m ^ (k - p) := by
    apply (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
    calc
      ((4 : ℕ) ^ n) ^ 2 = 16 ^ n := by rw [← pow_mul, Nat.mul_comm n 2, pow_mul]; rfl
      _ < m ^ n := pow_lt_pow_left₀ (by omega) (Nat.zero_le _) hn.ne'
      _ ≤ m ^ (2 * (k - p)) := pow_le_pow_right₀ (by omega) hgap
      _ = _ := by rw [Nat.mul_comm 2, pow_mul]
  change m ^ p * 2 ^ (2 * n) < m ^ k
  calc
    _ = m ^ p * 4 ^ n := by rw [pow_mul]; rfl
    _ < m ^ p * m ^ (k-p) := Nat.mul_lt_mul_of_pos_left hpow (pow_pos (by omega) _)
    _ = m ^ k := by rw [← pow_add, Nat.add_sub_of_le hpk]

/-- For every prime above 100 the second batch alone achieves the manuscript's
detection threshold on all nonzero vectors simultaneously. -/
theorem existsLargePrimeResidueArray {m n : ℕ} [Fact m.Prime] (hn : 0 < n) (hm : 100 < m) :
    ∃ A : Fin (2 * n) → Fin (n / 20) → ZMod m, ∀ v : Fin (n / 20) → ZMod m, v ≠ 0 →
      7 * n / 5 ≤ (Finset.univ.filter fun i => dotProduct (A i) v ≠ 0).card := by
  obtain ⟨A, hA⟩ := existsUniformArrayFewZeroRows
    (I := Fin (n / 20)) (J := Fin (2 * n)) (K := ZMod m) (2 * n - 7 * n / 5)
    (by simpa only [ZMod.card, Fintype.card_fin] using secondBatchUnionBudget hn hm)
  refine ⟨A, fun v hv => ?_⟩
  have hzero := hA v hv
  have hsum := (Finset.univ : Finset (Fin (2 * n))).card_filter_add_card_filter_not
    (fun i => dotProduct (A i) v = 0)
  have hcount : (Finset.univ.filter fun i => dotProduct (A i) v = 0).card +
      (Finset.univ.filter fun i => dotProduct (A i) v ≠ 0).card = 2 * n := by
    simpa only [ne_eq, Finset.card_univ, Fintype.card_fin] using hsum
  omega

#print axioms uniformRowsZeroOnSubset
#print axioms existsUniformArrayFewZeroRows
#print axioms secondBatchUnionBudget
#print axioms existsLargePrimeResidueArray

end CriticalEmbedding.Coefficients.Continuation
