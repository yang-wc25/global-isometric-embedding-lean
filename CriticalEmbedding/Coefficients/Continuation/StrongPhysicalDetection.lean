module

public import CriticalEmbedding.Coefficients.Continuation.MaterialCharacterDualImage

/-! Counts of actual varying labels and the fixed-size list at manuscript
lines 1395, 1443–1446 and 1458–1460. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Manifold
open scoped Classical

/-- The complement of the vanishing real readouts has size at least
`card J + 1 - p`. This order of natural operations also handles short arrays. -/
theorem fullSparkVaryingRows {J K : Type*} [Fintype J] [Field K] [DecidableEq K] {p : ℕ}
    (A : Matrix J (Fin p) K) (hA : ∀ e : Fin p ↪ J, (A.submatrix e id).det ≠ 0)
    (v : Fin p → K) (hv : v ≠ 0) :
    Fintype.card J + 1 - p ≤ (Finset.univ.filter fun i => dotProduct (A i) v ≠ 0).card := by
  let P (i : J) := dotProduct (A i) v = 0
  have hsmall : (Finset.univ.filter P).card < p := fewZeroRowsOfFullSpark A hA v hv
  have htotal : (Finset.univ.filter P).card + (Finset.univ.filter fun i => ¬ P i).card =
      Fintype.card J := by
    simpa only [Finset.card_univ] using Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  change Fintype.card J + 1 - p ≤ (Finset.univ.filter fun i => ¬ P i).card
  omega

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- For any fixed integer rows and any differentiable material map, every
direction with nonzero slow derivative activates the full-spark lower count. -/
theorem materialVaryingRows {J : Type*} [Fintype J] {p : ℕ} (A : Matrix J (Fin p) ℤ)
    (hA : ∀ e : Fin p ↪ J, (A.submatrix e id).det ≠ 0)
    (Ψ : M → Fin p → ℝ) (s : ℝ) (hs : 0 < s) (x : M) (w : TangentSpace I x)
    (hΨ : MDifferentiableAt I 𝓘(ℝ, Fin p → ℝ) Ψ x) (hw : mvfderiv I Ψ x w ≠ 0) :
    Fintype.card J + 1 - p ≤ (Finset.univ.filter fun i => mvfderiv I
      (fun y => dotProduct (fun j => (A i j : ℝ)) (Ψ y) / s) x w ≠ 0).card := by
  let B := A.map (Int.cast : ℤ → ℝ)
  have hB (e : Fin p ↪ J) : (B.submatrix e id).det ≠ 0 := by
    change ((A.submatrix e id).map (Int.cast : ℤ → ℝ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hA e
  apply (fullSparkVaryingRows B hB (mvfderiv I Ψ x w) hw).trans
  apply Finset.card_le_card
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hrow : mvfderiv I (fun y => dotProduct (fun j => (A i j : ℝ)) (Ψ y) / s) x w =
      dotProduct (B i) (mvfderiv I Ψ x w) / s := mfderiv_physicalCharacterLift (A i) Ψ s x hΨ w
  exact hrow.trans_ne (div_ne_zero (Finset.mem_filter.mp hi).2 hs.ne')

/-- The actual two-batch array supplies at least `4*n-p+1` nonzero lifted
phase derivatives, hence a list of exactly `k₁ = ⌈31n/10⌉` varying labels. -/
theorem twoBatchPhysicalVaryingLabels {n : ℕ}
    (A : Matrix (Fin (2 * n) ⊕ Fin (2 * n)) (Fin (n / 20)) ℤ)
    (hA : ∀ e : Fin (n / 20) ↪ (Fin (2 * n) ⊕ Fin (2 * n)), (A.submatrix e id).det ≠ 0)
    (Ψ : M → Fin (n / 20) → ℝ) (s : ℝ) (hs : 0 < s) (x : M) (w : TangentSpace I x)
    (hΨ : MDifferentiableAt I 𝓘(ℝ, Fin (n / 20) → ℝ) Ψ x) (hw : mvfderiv I Ψ x w ≠ 0) :
    let active := Finset.univ.filter fun i => mvfderiv I
      (fun y => dotProduct (fun j => (A i j : ℝ)) (Ψ y) / s) x w ≠ 0
    4 * n - n / 20 + 1 ≤ active.card ∧ ∃ S ⊆ active, S.card = (31 * n + 9) / 10 := by
  dsimp only
  have h := materialVaryingRows A hA Ψ s hs x w hΨ hw
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  refine ⟨by omega, Finset.exists_subset_card_eq ?_⟩
  omega

#print axioms fullSparkVaryingRows
#print axioms materialVaryingRows
#print axioms twoBatchPhysicalVaryingLabels

end CriticalEmbedding.Coefficients.Continuation
