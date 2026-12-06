import CriticalEmbedding.ThirdBatch03.RectangularLossTwo
import CriticalEmbedding.ThirdBatch03.SparseKernelBridge

/-! Isolated candidate for the shared-parameter, all-material-points short null
conclusion at manuscript line 363. The full matrix is a given joint family. -/

namespace CriticalEmbedding.ThirdBatch03

open Set MeasureTheory CriticalEmbedding.Incidence
open scoped ContDiff

/-- Read named columns without introducing a matrix with independent entries. -/
private noncomputable def readColumns {α β : Type*} [Fintype α] [Fintype β]
    (n : ℕ) (name : α → β) : (Fin n → β → ℝ) →L[ℝ] (Fin n → α → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun k =>
    (ContinuousLinearMap.proj (name k) : (β → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i)

private theorem onto_readColumns_equiv {α β : Type*} [Fintype α] [Fintype β]
    (n : ℕ) (e : α ≃ β) : Function.Surjective (readColumns n e) := by
  intro v
  refine ⟨fun i k => v i (e.symm k), ?_⟩
  funext i k
  change v i (e.symm (e k)) = v i k
  rw [e.symm_apply_apply]

theorem ae_uniqueShortNull_on_chart
    {p n d : ℕ} {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hX : Module.finrank ℝ X = n) (hd : 4 * d < n + 4)
    (U : Set X) (hU : IsOpen U)
    (P : (Fin p → ℝ) × X → (Fin n → ι → ℝ))
    (hP : ContDiffOn ℝ ∞ P (univ ×ˢ U))
    (hsub : ∀ (S : Finset ι), 2 ≤ S.card → S.card ≤ 2 * d →
      ∀ (z : (Fin p → ℝ) × X), z.2 ∈ U →
      ((Matrix.of (P z)).submatrix id (fun k : S => (k : ι))).rank + 2 ≤ S.card →
      Function.Surjective
        (fderiv ℝ (fun q (i : Fin n) (k : S) => P (q, z.2) i (k : ι)) z.1)) :
    ∀ᵐ (q : Fin p → ℝ) ∂volume,
      ∀ x ∈ U, UniqueShortNull (Matrix.of (P (q, x))) d := by
  classical
  let Tests := {S : Finset ι // 2 ≤ S.card ∧ S.card ≤ 2 * d}
  have good (test : Tests) : ∀ᵐ (q : Fin p → ℝ) ∂volume, ∀ x ∈ U,
      test.val.card ≤ ((Matrix.of (P (q, x))).submatrix id (fun k : test.val => (k : ι))).rank + 1 := by
    let S := test.val
    let e : Fin S.card ≃ S := S.equivFin.symm
    let restrict := readColumns n (fun k : S => (k : ι))
    let renumber := readColumns n e
    let a (z : (Fin p → ℝ) × X) := renumber (restrict (P z))
    have hrank (z) : (Matrix.of (a z)).rank =
        ((Matrix.of (P z)).submatrix id (fun k : S => (k : ι))).rank :=
      ((Matrix.of (P z)).submatrix id (fun k : S => (k : ι))).rank_submatrix (Equiv.refl _) e
    have hrestrict : ContDiffOn ℝ ∞ (fun z => restrict (P z)) (univ ×ˢ U) :=
      restrict.contDiff.comp_contDiffOn hP
    have null := rectangularLossTwo_projection_null_of_short_support hX hd test.property.2 U hU a
      (renumber.contDiff.comp_contDiffOn hrestrict) (by
        intro z hz hzrank
        have hs := hsub S test.property.1 test.property.2 z hz (by rwa [← hrank])
        have hmem : z ∈ (univ ×ˢ U) := ⟨mem_univ _, hz⟩
        have joint := (hrestrict.contDiffAt ((isOpen_univ.prod hU).mem_nhds hmem)).differentiableAt (by simp)
        have hfix := hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2
        have hslice : DifferentiableAt ℝ ((fun z => restrict (P z)) ∘ fun q => (q, z.2)) z.1 :=
          joint.comp z.1 hfix.differentiableAt
        have chain := (renumber.hasFDerivAt.comp z.1 hslice.hasFDerivAt).fderiv
        change Function.Surjective (fderiv ℝ (renumber ∘ ((fun z => restrict (P z)) ∘ fun q => (q, z.2))) z.1)
        rw [chain]
        exact (onto_readColumns_equiv n e).comp hs)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with q hq
    intro x hx
    change S.card ≤ ((Matrix.of (P (q,x))).submatrix id (fun k : S => (k : ι))).rank + 1
    rw [← hrank]
    by_contra h
    have hdef : (Matrix.of (a (q,x))).rank + 2 ≤ S.card := by omega
    exact hq ⟨(q,x), ⟨hx, hdef⟩, rfl⟩
  filter_upwards [ae_all_iff.mpr good] with q hq
  intro x hx
  exact uniqueShortNull_of_columnRanks _ d fun S h₂ hd' => hq ⟨S,h₂,hd'⟩ x hx

#print axioms ae_uniqueShortNull_on_chart

end CriticalEmbedding.ThirdBatch03
