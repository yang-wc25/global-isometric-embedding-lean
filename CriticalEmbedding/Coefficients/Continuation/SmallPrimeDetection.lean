module

public import CriticalEmbedding.Coefficients.Continuation.DetectorConcentration
public import CriticalEmbedding.Coefficients.Continuation.FiniteFieldDetection
public import CriticalEmbedding.Coefficients.Continuation.SmallPrimeBudget

/-! Actual simultaneous small-prime residue arrays, fixed manuscript
lines 1123–1138. All nonzero vectors are tested using the same random array.
The only independence used is that of distinct rows for a fixed vector. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

theorem rowDetectionSum_eq_card {I J K : Type*} [Fintype I] [Fintype J]
    [Field K] [DecidableEq K] (v : I → K) (A : J → I → K) :
    (∑ i, rowDetectionIndicator v (A i)) =
      ((Finset.univ.filter fun i => dotProduct (A i) v ≠ 0).card : ℝ) := by
  classical
  simp [rowDetectionIndicator_apply, Finset.sum_ite]

/-- The first batch's actual array exists for every positive `n` and every
prime at most 100. The test-space and threshold use the paper's natural floors;
when `n / 20 = 0` the nonzero-vector condition is correctly vacuous. -/
theorem existsSmallPrimeResidueArray {m n : ℕ} [Fact m.Prime]
    (hn : 0 < n) (hm : m ≤ 100) :
    ∃ A : Fin (4 * n) → Fin (n / 20) → ZMod m,
      ∀ v : Fin (n / 20) → ZMod m, v ≠ 0 →
        7 * n / 5 ≤ (Finset.univ.filter fun i => dotProduct (A i) v ≠ 0).card := by
  classical
  let T := {v : Fin (n / 20) → ZMod m // v ≠ 0}
  let Ω := Fin (4 * n) → Fin (n / 20) → ZMod m
  let μ : Measure Ω := Measure.pi fun _ : Fin (4 * n) =>
    uniformOn (Set.univ : Set (Fin (n / 20) → ZMod m))
  let X (v : T) (i : Fin (4 * n)) (A : Ω) : ℝ := rowDetectionIndicator v.val (A i)
  let b : ℝ := 4 * (n : ℝ) * (1 - 1 / (m : ℝ))
  have hmean (v : T) : (∑ i, ∫ A, X v i A ∂μ) = b := by
    calc
      _ = ∑ _i : Fin (4 * n), (1 - 1 / (m : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact zmodUniformArrayDetectionMean (J := Fin (4 * n)) v.val v.property i
      _ = b := by simp [b, Nat.cast_mul]; ring
  have hbound (v : T) (i : Fin (4 * n)) : ∀ᵐ A ∂μ, X v i A ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [] with A
    simp only [X, rowDetectionIndicator_apply]
    split_ifs <;> norm_num
  have hcard : (Fintype.card T : ℝ) ≤ (m : ℝ) ^ (n / 20) := by
    have hc := Fintype.card_subtype_le (fun v : Fin (n / 20) → ZMod m => v ≠ 0)
    have hc' : Fintype.card T ≤ m ^ (n / 20) := by
      simpa only [T, Fintype.card_fun, Fintype.card_fin, ZMod.card] using hc
    exact_mod_cast hc'
  obtain ⟨hthreshold, hbudget⟩ := smallPrimeMeanAndUnionBudget (Fact.out : m.Prime) hm hn
  obtain ⟨A, hA⟩ := existsCommonIndependentDetections μ X
    (fun v => iIndepUniformRowDetection v.val)
    (fun _ _ => (measurable_of_finite _).aemeasurable) hbound
    (fun _ => (7 * n / 5 : ℕ))
    (fun v => by rw [hmean]; exact hthreshold)
    (by
      simp only [hmean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
      exact (mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)).trans_lt hbudget)
  refine ⟨A, fun v hv => ?_⟩
  have h := hA (⟨v, hv⟩ : T)
  change ((7 * n / 5 : ℕ) : ℝ) ≤ ∑ i, rowDetectionIndicator v (A i) at h
  rw [rowDetectionSum_eq_card] at h
  exact_mod_cast h

#print axioms rowDetectionSum_eq_card
#print axioms existsSmallPrimeResidueArray

end CriticalEmbedding.Coefficients.Continuation
