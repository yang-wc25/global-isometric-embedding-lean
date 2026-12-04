module

public import CriticalEmbedding.Coefficients.Continuation.TorusCharacterDetection
public import CriticalEmbedding.Coefficients.Continuation.TwoBatchIntegerElection

/-! Common numerical, angular and real tangent readings, lines 1123–1196. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open scoped Classical
open Set

/-- Real full spark bounds the zero rows. A binary null-vector of these rows
transfers the same lower bound on detections to each nonzero real direction. -/
theorem realTangentRowDetection {J : Type*} [Fintype J] {p : ℕ}
    (A : Matrix J (Fin p) ℤ) (L : ℕ)
    (hreal : ∀ e : Fin p ↪ J, ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0)
    (hbinary : ∀ u : Fin p → ZMod 2, u ≠ 0 →
      L ≤ (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ZMod 2)) u ≠ 0).card)
    (v : Fin p → ℝ) (hv : v ≠ 0) :
    (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ℝ)) v = 0).card < p ∧
      L ≤ (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ℝ)) v ≠ 0).card := by
  let s := Finset.univ.filter fun i => dotProduct (fun j => (A i j : ℝ)) v = 0
  have hs : s.card < p := fewZeroRowsOfFullSpark (A.map (Int.cast : ℤ → ℝ)) hreal v hv
  refine ⟨hs, ?_⟩
  obtain ⟨u, hu, hnull⟩ := existsBinaryNullVectorOfFewRows A s hs
  apply (hbinary u hu).trans
  apply Finset.card_le_card
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro hz
  exact (Finset.mem_filter.mp hi).2 (hnull i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩))

/-- The same integer matrix, with its two actual normalization factors, meets
the real window, has full spark, passes all prime tests, distinguishes angles
of the period-`2π` torus and detects real tangent directions. -/
theorem integralRowsSeparateAnglesAndTangentsInOpen {n : ℕ} (hn : 0 < n)
    (V : Set (Matrix (Fin (2 * n) ⊕ Fin (2 * n)) (Fin (n / 20)) ℝ))
    (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ N₁ N₂ : ℕ, 0 < N₁ ∧ 0 < N₂ ∧
      ∃ A : Matrix (Fin (2 * n) ⊕ Fin (2 * n)) (Fin (n / 20)) ℤ,
        (fun i j => (A i j : ℝ) / Sum.elim (fun _ => (N₁ : ℝ)) (fun _ => (N₂ : ℝ)) i) ∈ V ∧
        (∀ e : Fin (n / 20) ↪ (Fin (2 * n) ⊕ Fin (2 * n)), (A.submatrix e id).det ≠ 0) ∧
        (∀ m : ℕ, m.Prime → ∀ v : Fin (n / 20) → ZMod m, v ≠ 0 →
          7 * n / 5 ≤ (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ZMod m)) v ≠ 0).card) ∧
        (∀ θ φ : Fin (n / 20) → AddCircle (2 * Real.pi), θ ≠ φ →
          7 * n / 5 ≤ (Finset.univ.filter fun i => integerRowCharacter (A i) θ ≠ integerRowCharacter (A i) φ).card) ∧
        ∀ v : Fin (n / 20) → ℝ, v ≠ 0 →
          (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ℝ)) v = 0).card < n / 20 ∧
          7 * n / 5 ≤ (Finset.univ.filter fun i => dotProduct (fun j => (A i j : ℝ)) v ≠ 0).card := by
  obtain ⟨N₁, N₂, hN₁, hN₂, A, hAV, hminor, hmod⟩ := integralRowsInOpenDetectEveryPrime hn V hV hVne
  have hreal (e : Fin (n / 20) ↪ (Fin (2 * n) ⊕ Fin (2 * n))) :
      ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hminor e
  exact ⟨N₁, N₂, hN₁, hN₂, A, hAV, hminor, hmod,
    torusCharacterSeparation A _ hreal hmod, realTangentRowDetection A _ hreal (hmod 2 Nat.prime_two)⟩

#print axioms realTangentRowDetection
#print axioms integralRowsSeparateAnglesAndTangentsInOpen

end CriticalEmbedding.Coefficients.Continuation
