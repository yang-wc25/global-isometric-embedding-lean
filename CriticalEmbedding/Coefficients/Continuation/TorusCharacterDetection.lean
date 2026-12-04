module

public import CriticalEmbedding.Coefficients.Continuation.TorsionCharacterDetection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Arbitrary angle differences in the actual period-`2π` torus, lines 1187–1196. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open scoped Classical

variable {G I J H : Type*} [AddCommGroup G]

/-- Integer matrices compose as their induced maps on tuples in any abelian group. -/
theorem integerRowCharacter_matrix_mul [Fintype I] [Fintype J]
    (A : Matrix H I ℤ) (B : Matrix I J ℤ) (θ : J → G) (i : H) :
    integerRowCharacter ((A * B) i) θ =
      integerRowCharacter (A i) (fun j => integerRowCharacter (B j) θ) := by
  simp only [integerRowCharacter_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

/-- An actual integral maximal minor whose rows all kill a tuple annihilates
that tuple by its determinant, including on the additive circle. -/
theorem integerMinorAnnihilates [Fintype I] [DecidableEq I] (C : Matrix I I ℤ) (θ : I → G)
    (hz : ∀ i, integerRowCharacter (C i) θ = 0) :
    C.det • θ = 0 := by
  have hrows : (fun i => integerRowCharacter (C i) θ) = 0 := funext hz
  funext i
  have h := integerRowCharacter_matrix_mul C.adjugate C θ i
  rw [hrows, map_zero, Matrix.adjugate_mul] at h
  have hdiag : integerRowCharacter ((C.det • (1 : Matrix I I ℤ)) i) θ = C.det • θ i := by
    rw [integerRowCharacter_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji.symm]
    · simp
  exact hdiag.symm.trans h

variable {p : ℕ}

/-- Fewer than `p` rows always have a common nonzero binary null-vector. -/
theorem existsBinaryNullVectorOfFewRows (A : Matrix J (Fin p) ℤ) (s : Finset J)
    (hs : s.card < p) :
    ∃ v : Fin p → ZMod 2, v ≠ 0 ∧
      ∀ i ∈ s, dotProduct (fun j => (A i j : ZMod 2)) v = 0 := by
  let f (u : Fin p → ZMod 2) (i : s) := dotProduct (fun j => (A i.val j : ZMod 2)) u
  have hnot : ¬ Function.Injective f := by
    intro hinj
    have hcard : 2 ^ p ≤ 2 ^ s.card := by
      simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card]
        using Fintype.card_le_of_injective f hinj
    exact (Nat.not_le_of_lt (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) hs)) hcard
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hnot
  refine ⟨x - y, sub_ne_zero.mpr hne, ?_⟩
  intro i hi
  rw [dotProduct_sub]
  exact sub_eq_zero.mpr (congrFun hxy ⟨i, hi⟩)

variable [Fintype J]

/-- Every nonzero tuple of angles, including one of infinite order, is
detected at least `L` times. The case of too few vanishing rows uses the
binary tests directly, so the conclusion needs no additional row-count bound. -/
theorem circleCharacterDetection (T : ℝ) [Fact (0 < T)] (A : Matrix J (Fin p) ℤ) (L : ℕ)
    (hminor : ∀ e : Fin p ↪ J, (A.submatrix e id).det ≠ 0)
    (hdet : ∀ (m : ℕ), m.Prime → ∀ v : Fin p → ZMod m, v ≠ 0 →
      L ≤ (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ZMod m)) v ≠ 0).card)
    (θ : Fin p → AddCircle T) (hθ : θ ≠ 0) :
    L ≤ (Finset.univ.filter fun i => integerRowCharacter (A i) θ ≠ 0).card := by
  let s := Finset.univ.filter fun i => integerRowCharacter (A i) θ = 0
  by_cases hs : p ≤ s.card
  · obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin p) (s := s)
      (by simpa only [Fintype.card_fin] using hs)
    have hkill : (A.submatrix e id).det • θ = 0 :=
      integerMinorAnnihilates (A.submatrix e id) θ fun i =>
        (Finset.mem_filter.mp (he (Set.mem_range_self i))).2
    exact finiteOrderCharacterDetection T A L hdet θ hθ
      (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨_, hminor e, hkill⟩)
  · obtain ⟨v, hv, hnull⟩ := existsBinaryNullVectorOfFewRows A s (lt_of_not_ge hs)
    apply (hdet 2 Nat.prime_two v hv).trans
    apply Finset.card_le_card
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hz
    exact (Finset.mem_filter.mp hi).2 (hnull i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩))

/-- The actual period-`2π` torus characters separate two distinct angles in
at least `L` named rows, from the real full-spark and prime residue tests. -/
theorem torusCharacterSeparation (A : Matrix J (Fin p) ℤ) (L : ℕ)
    (hreal : ∀ e : Fin p ↪ J, ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0)
    (hdet : ∀ (m : ℕ), m.Prime → ∀ v : Fin p → ZMod m, v ≠ 0 →
      L ≤ (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ZMod m)) v ≠ 0).card)
    (θ φ : Fin p → AddCircle (2 * Real.pi)) (hne : θ ≠ φ) :
    L ≤ (Finset.univ.filter fun i => integerRowCharacter (A i) θ ≠ integerRowCharacter (A i) φ).card := by
  let : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  have hminor (e : Fin p ↪ J) : (A.submatrix e id).det ≠ 0 := by
    intro hzero
    apply hreal e
    rw [← Int.cast_det, hzero, Int.cast_zero]
  have h := circleCharacterDetection (2 * Real.pi) A L hminor hdet (θ - φ) (sub_ne_zero.mpr hne)
  simpa only [map_sub, sub_ne_zero] using h

#print axioms integerRowCharacter_matrix_mul
#print axioms integerMinorAnnihilates
#print axioms existsBinaryNullVectorOfFewRows
#print axioms circleCharacterDetection
#print axioms torusCharacterSeparation

end CriticalEmbedding.Coefficients.Continuation
