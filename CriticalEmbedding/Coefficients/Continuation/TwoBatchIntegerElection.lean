module

public import CriticalEmbedding.Coefficients.Continuation.SmallPrimeDetection
public import CriticalEmbedding.Coefficients.Continuation.LargePrimeDetection
public import CriticalEmbedding.Coefficients.Continuation.PrimeResidueFullSpark
public import CriticalEmbedding.Coefficients.Continuation.PrimeDetectionTransfer

/-! The actual two-batch integer election, fixed manuscript 1123–1165.
The second modulus list is formed only after the first integral minor product
has been computed. The same final integer array satisfies every prime test. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Set

theorem detectionCard_reindex {I J H K : Type*} [Fintype I] [Fintype J] [Fintype H]
    [Field K] [DecidableEq K] (A : H → I → K) (e : J ≃ H) (v : I → K) :
    (Finset.univ.filter fun i => dotProduct (A (e i)) v ≠ 0).card =
      (Finset.univ.filter fun i => dotProduct (A i) v ≠ 0).card := by
  classical
  apply Nat.le_antisymm (detectionCard_le_of_rowEmbedding A e.toEmbedding v)
  simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using
    detectionCard_le_of_rowEmbedding (fun i => A (e i)) e.symm.toEmbedding v

/-- Recover the actual integral minors from a nonzero normalized determinant.
Different rows may have different normalizing factors. -/
theorem integerFullSparkOfScaledRows {J : Type*} [Fintype J] {p : ℕ}
    (A : Matrix J (Fin p) ℤ) (s : J → ℝ)
    (h : ∀ e : Fin p ↪ J,
      Matrix.det (Matrix.submatrix (fun i j => s i * (A i j : ℝ)) e id) ≠ 0) :
    ∀ e : Fin p ↪ J, (A.submatrix e id).det ≠ 0 := by
  classical
  intro e he
  apply h e
  change (Matrix.of fun i j => s (e i) * ((A.submatrix e id).map (Int.cast : ℤ → ℝ)) i j).det = 0
  rw [Matrix.det_mul_column, ← Int.cast_det, he, Int.cast_zero, mul_zero]

private theorem continuous_appendLeft {J₁ J₂ I : Type*}
    (B : J₂ → I → ℝ) :
    Continuous (fun A : J₁ → I → ℝ => Sum.elim A B) := by
  apply continuous_pi
  intro i
  cases i with
  | inl i => exact continuous_apply i
  | inr i => exact continuous_const

private theorem continuous_appendRight {J₁ J₂ I : Type*}
    (A : J₁ → I → ℝ) :
    Continuous (fun B : J₂ → I → ℝ => Sum.elim A B) := by
  apply continuous_pi
  intro i
  cases i with
  | inl i => exact continuous_const
  | inr i => exact continuous_apply i

/-- In any prescribed nonempty open class of real old-row arrays, choose one
integral array with all maximal minors nonzero and the manuscript's uniform
detection bound at every prime. Each batch has its own positive common scale.
No modulus list is assumed in advance for the second batch. -/
theorem integralRowsInOpenDetectEveryPrime {n : ℕ} (hn : 0 < n)
    (V : Set (Matrix (Fin (2 * n) ⊕ Fin (2 * n)) (Fin (n / 20)) ℝ))
    (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ N₁ N₂ : ℕ, 0 < N₁ ∧ 0 < N₂ ∧
      ∃ A : Matrix (Fin (2 * n) ⊕ Fin (2 * n)) (Fin (n / 20)) ℤ,
        (fun i j => (A i j : ℝ) / Sum.elim (fun _ => (N₁ : ℝ)) (fun _ => (N₂ : ℝ)) i) ∈ V ∧
        (∀ e : Fin (n / 20) ↪ (Fin (2 * n) ⊕ Fin (2 * n)), (A.submatrix e id).det ≠ 0) ∧
        ∀ m : ℕ, m.Prime → ∀ v : Fin (n / 20) → ZMod m, v ≠ 0 →
          7 * n / 5 ≤ (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ZMod m)) v ≠ 0).card := by
  classical
  let J := Fin (2 * n)
  let R := J ⊕ J
  let S₀ : Finset ℕ := (Finset.range 101).filter Nat.Prime
  have hS₀ (m : ℕ) : m ∈ S₀ ↔ m.Prime ∧ m ≤ 100 := by
    change m ∈ (Finset.range 101).filter Nat.Prime ↔ _
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hp⟩; exact ⟨hp, by omega⟩
    · rintro ⟨hp, hle⟩; exact ⟨by omega, hp⟩
  have hprime₀ : ∀ m ∈ S₀, m.Prime := fun m hm => ((hS₀ m).mp hm).1
  let e : R ≃ Fin (4 * n) := finSumFinEquiv.trans (finCongr (by omega))
  have hres₀ (m : S₀) : ∃ B : Matrix R (Fin (n / 20)) (ZMod m.val),
      ∀ v : Fin (n / 20) → ZMod m.val, v ≠ 0 →
        7 * n / 5 ≤ (Finset.univ.filter fun i => dotProduct (B i) v ≠ 0).card := by
    letI : Fact m.val.Prime := ⟨hprime₀ m.val m.property⟩
    obtain ⟨B, hB⟩ := existsSmallPrimeResidueArray (m := m.val) hn ((hS₀ m.val).mp m.property).2
    refine ⟨fun i => B (e i), fun v hv => ?_⟩
    rw [detectionCard_reindex B e v]
    exact hB v hv
  choose residue₀ hresidue₀ using hres₀
  let good : Set (Matrix R (Fin (n / 20)) ℝ) :=
    {B | ∀ e : Fin (n / 20) ↪ R, (B.submatrix e id).det ≠ 0}
  obtain ⟨hgood, hdense⟩ : IsOpen good ∧ Dense good := fullSparkRowsOpenDense
  obtain ⟨W, hWV, hWgood⟩ := hdense.inter_open_nonempty V hV hVne
  let W₁ : Matrix J (Fin (n / 20)) ℝ := fun i => W (.inl i)
  let W₂ : Matrix J (Fin (n / 20)) ℝ := fun i => W (.inr i)
  have hsplit : Sum.elim W₁ W₂ = W := by funext i; cases i <;> rfl
  let V₁ : Set (Matrix J (Fin (n / 20)) ℝ) := (fun B => Sum.elim B W₂) ⁻¹' (V ∩ good)
  have hV₁ : IsOpen V₁ := (hV.inter hgood).preimage (continuous_appendLeft W₂)
  have hW₁ : W₁ ∈ V₁ := by change Sum.elim W₁ W₂ ∈ V ∩ good; rw [hsplit]; exact ⟨hWV,hWgood⟩
  obtain ⟨N₁, hN₁, A₁, hA₁res, hA₁V, hA₁spark⟩ := primeResidueFullSparkInOpen S₀ hprime₀
    (fun m i => residue₀ m (.inl i)) V₁ hV₁ ⟨W₁, hW₁⟩ 0
  let A₁norm : Matrix J (Fin (n / 20)) ℝ := fun i j => (A₁ i j : ℝ) / N₁
  let D : ℤ := rowMinorProduct A₁
  let S₁ : Finset ℕ := S₀ ∪ (D.natAbs.primeFactors.filter fun m => 100 < m)
  have hprime₁ : ∀ m ∈ S₁, m.Prime := by
    intro m hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact hprime₀ m hm
    · exact ((rowMinorPrimeFactors A₁ hA₁spark m).mp (Finset.mem_filter.mp hm).1).1
  have secondData (m : S₁) : ∃ B : Matrix J (Fin (n / 20)) (ZMod m.val),
      (∀ hm : m.val ∈ S₀, B = fun i => residue₀ ⟨m.val, hm⟩ (.inr i)) ∧
      (100 < m.val → ∀ v : Fin (n / 20) → ZMod m.val, v ≠ 0 →
        7 * n / 5 ≤ (Finset.univ.filter fun i => dotProduct (B i) v ≠ 0).card) := by
    by_cases hm : m.val ∈ S₀
    · refine ⟨(fun i => residue₀ ⟨m.val, hm⟩ (.inr i)), fun _ => rfl, ?_⟩
      intro hl v hv
      have hle := ((hS₀ m.val).mp hm).2
      omega
    · letI : Fact m.val.Prime := ⟨hprime₁ m.val m.property⟩
      have hlarge : 100 < m.val :=
        Nat.lt_of_not_ge fun hle => hm ((hS₀ m.val).mpr ⟨hprime₁ m.val m.property, hle⟩)
      obtain ⟨B, hB⟩ := existsLargePrimeResidueArray (m := m.val) hn hlarge
      exact ⟨B, fun hh => (hm hh).elim, fun _ => hB⟩
  choose residue₁ hresidue₁small hresidue₁large using secondData
  let V₂ : Set (Matrix J (Fin (n / 20)) ℝ) := (fun B => Sum.elim A₁norm B) ⁻¹' (V ∩ good)
  have hV₂ : IsOpen V₂ := (hV.inter hgood).preimage (continuous_appendRight A₁norm)
  have hW₂ : W₂ ∈ V₂ := hA₁V
  obtain ⟨N₂, hN₂, A₂, hA₂res, hA₂V, _hA₂spark⟩ :=
    primeResidueFullSparkInOpen S₁ hprime₁ residue₁ V₂ hV₂ ⟨W₂, hW₂⟩ 0
  let A : Matrix R (Fin (n / 20)) ℤ := Sum.elim A₁ A₂
  let normA : Matrix R (Fin (n / 20)) ℝ := Sum.elim A₁norm (fun i j => (A₂ i j : ℝ) / N₂)
  have hnorm : normA ∈ V ∩ good := hA₂V
  have hnormeq : normA = fun i j => (A i j : ℝ) /
      Sum.elim (fun _ : J => (N₁ : ℝ)) (fun _ : J => (N₂ : ℝ)) i := by
    funext i j; cases i <;> rfl
  refine ⟨N₁, N₂, hN₁, hN₂, A, ?_, ?_, ?_⟩
  · rw [← hnormeq]; exact hnorm.1
  · apply integerFullSparkOfScaledRows A
      (fun i => (Sum.elim (fun _ : J => (N₁ : ℝ)) (fun _ : J => (N₂ : ℝ)) i)⁻¹)
    intro f
    convert hnorm.2 f using 1
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, hnormeq, div_eq_mul_inv, mul_comm]
  · apply allPrimeDetectionOfTwoBatches A Function.Embedding.inl Function.Embedding.inr hA₁spark
    · intro m hm hsmall v hv
      letI : Fact m.Prime := ⟨hm⟩
      have hm₀ : m ∈ S₀ := (hS₀ m).mpr ⟨hm, hsmall⟩
      have hm₁ : m ∈ S₁ := Finset.mem_union_left _ hm₀
      have hres₁ := hresidue₁small ⟨m, hm₁⟩ hm₀
      have hAe : (fun i j => (A i j : ZMod m)) = residue₀ ⟨m, hm₀⟩ := by
        funext i j
        cases i with
        | inl i => exact hA₁res ⟨m, hm₀⟩ i j
        | inr i => exact (hA₂res ⟨m, hm₁⟩ i j).trans (congrFun (congrFun hres₁ i) j)
      have hcount := congrArg (fun B : Matrix R (Fin (n / 20)) (ZMod m) =>
        (Finset.univ.filter fun i => dotProduct (B i) v ≠ 0).card) hAe
      exact hcount.symm ▸ hresidue₀ ⟨m, hm₀⟩ v hv
    · intro m hm hlarge v hv
      have hm₁ : m ∈ S₁ := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hlarge⟩)
      have hmp := hprime₁ m hm₁
      letI : Fact m.Prime := ⟨hmp⟩
      have hAe : (fun i j => (A₂ i j : ZMod m)) = residue₁ ⟨m, hm₁⟩ := by
        funext i j; exact hA₂res ⟨m, hm₁⟩ i j
      change 7 * n / 5 ≤ (Finset.univ.filter fun i => dotProduct (fun j => (A₂ i j : ZMod m)) v ≠ 0).card
      have hresbound : 7 * n / 5 ≤
          (Finset.univ.filter fun i => dotProduct (residue₁ ⟨m, hm₁⟩ i) v ≠ 0).card :=
        hresidue₁large ⟨m, hm₁⟩ hlarge v hv
      have hcount := congrArg (fun B : Matrix J (Fin (n / 20)) (ZMod m) =>
        (Finset.univ.filter fun i => dotProduct (B i) v ≠ 0).card) hAe
      exact hcount.symm ▸ hresbound

#print axioms detectionCard_reindex
#print axioms integerFullSparkOfScaledRows
#print axioms integralRowsInOpenDetectEveryPrime

end CriticalEmbedding.Coefficients.Continuation
