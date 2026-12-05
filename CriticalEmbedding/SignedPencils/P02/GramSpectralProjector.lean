import CriticalEmbedding.SignedPencils.P02.SpectralGapProjector
import Mathlib.Order.Interval.Finset.Fin

namespace CriticalEmbedding.SignedPencils.P02

open Set Module

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

noncomputable def pencilGram (T : E →L[ℝ] F) : E →L[ℝ] E :=
  (T.toLinearMap.adjoint ∘ₗ T.toLinearMap).toContinuousLinearMap

theorem continuous_pencilGram : Continuous (@pencilGram E F _ _ _ _ _ _) := by
  let := FiniteDimensional.complete ℝ E
  let := FiniteDimensional.complete ℝ F
  exact (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := F)).continuous.clm_comp continuous_id

noncomputable abbrev gramBasis (T : E →L[ℝ] F) {n : ℕ} (hn : finrank ℝ E = n) :=
  (T.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).toBasis

theorem gram_apply_basis (T : E →L[ℝ] F) {n : ℕ} (hn : finrank ℝ E = n) (i : Fin n) :
    pencilGram T (gramBasis T hn i) = (T.toLinearMap.singularValues i ^ 2) • gramBasis T hn i := by
  rw [T.toLinearMap.sq_singularValues_fin hn i]
  exact T.toLinearMap.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn i

/-- For decreasing singular values the small cluster consists of `k,…,n-1`.
On the paper's positive `j`-gap, `k=n-j`. -/
noncomputable def gramSmallProjector {n : ℕ} (k : Fin n) (T : E →L[ℝ] F) : E →L[ℝ] E :=
  clusterProjector (pencilGram T) (fun i : Fin n => T.toLinearMap.singularValues i ^ 2)
    (Finset.Iio k).toList (Finset.Ici k).toList

private theorem square_gap_separates {n : ℕ} (k : Fin n) (T : E →L[ℝ] F)
    (hg : T.toLinearMap.singularValues k < T.toLinearMap.singularValues (k.val - 1)) :
    ∀ i ∈ (Finset.Iio k).toList, ∀ j ∈ (Finset.Ici k).toList,
      T.toLinearMap.singularValues i ^ 2 ≠ T.toLinearMap.singularValues j ^ 2 := by
  intro i hi j hj
  simp only [Finset.mem_toList, Finset.mem_Iio] at hi
  simp only [Finset.mem_toList, Finset.mem_Ici] at hj
  have hi' : i.val ≤ k.val - 1 := by omega
  have hlt := ((T.toLinearMap.singularValues_antitone hj).trans_lt hg).trans_le
    (T.toLinearMap.singularValues_antitone hi')
  exact (pow_lt_pow_left₀ hlt (T.toLinearMap.singularValues_nonneg _) (by decide : 2 ≠ 0)).ne'

theorem gramSmallProjector_apply_eigenvector {n : ℕ} (hn : finrank ℝ E = n) (k : Fin n)
    (T : E →L[ℝ] F)
    (hg : T.toLinearMap.singularValues k < T.toLinearMap.singularValues (k.val - 1)) (i : Fin n) (v : E)
    (hv : pencilGram T v = T.toLinearMap.singularValues i ^ 2 • v) :
    gramSmallProjector k T v = if i < k then 0 else v := by
  simpa [gramSmallProjector] using clusterProjector_apply_eigenvector (gramBasis T hn) (pencilGram T)
    (fun i : Fin n => T.toLinearMap.singularValues i ^ 2)
    (Finset.Iio k).toList (Finset.Ici k).toList (gram_apply_basis T hn)
    (fun i => by simp [lt_or_ge i k]) (square_gap_separates k T hg) i v hv

theorem gramSmallProjector_apply_basis {n : ℕ} (hn : finrank ℝ E = n) (k : Fin n)
    (T : E →L[ℝ] F)
    (hg : T.toLinearMap.singularValues k < T.toLinearMap.singularValues (k.val - 1)) (i : Fin n) :
    gramSmallProjector k T (gramBasis T hn i) = if i < k then 0 else gramBasis T hn i :=
  gramSmallProjector_apply_eigenvector hn k T hg i _ (gram_apply_basis T hn i)

theorem continuousOn_gramSmallProjector {n : ℕ} (hn : finrank ℝ E = n) (k : Fin n) :
    ContinuousOn (gramSmallProjector (E := E) (F := F) k)
      {T | T.toLinearMap.singularValues k < T.toLinearMap.singularValues (k.val - 1)} := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_clusterProjector
  · exact continuous_pencilGram.comp continuous_subtype_val
  · intro i
    exact ((continuous_singularValue i).comp continuous_subtype_val).pow 2
  · intro x
    exact ⟨gramBasis x.val hn, gram_apply_basis x.val hn⟩
  · intro i
    simp [lt_or_ge i k]
  · intro x
    exact square_gap_separates k x.val x.property

/-- The operator is an idempotent of the exact small-cluster dimension. -/
theorem gramSmallProjector_rank {n : ℕ} (hn : finrank ℝ E = n) (k : Fin n)
    (T : E →L[ℝ] F)
    (hg : T.toLinearMap.singularValues k < T.toLinearMap.singularValues (k.val - 1)) :
    let P := gramSmallProjector k T
    P * P = P ∧ finrank ℝ P.toLinearMap.range = n - k.val := by
  let P := gramSmallProjector k T
  let b := gramBasis T hn
  have hb (i : Fin n) : P (b i) = if i < k then 0 else b i :=
    gramSmallProjector_apply_basis hn k T hg i
  constructor
  · apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    change P (P (b i)) = P (b i)
    by_cases hi : i < k <;> simp [hb, hi]
  · let S := Submodule.span ℝ (Set.range fun i : ↥(Finset.Ici k) => b i)
    have hS : P.toLinearMap.range = S := by
      apply le_antisymm
      · rintro y ⟨x, rfl⟩
        rw [← b.sum_repr x, map_sum]
        apply Submodule.sum_mem
        intro i _
        rw [map_smul]
        apply Submodule.smul_mem
        change P (b i) ∈ S
        rw [hb]
        split_ifs with hi
        · exact S.zero_mem
        · exact Submodule.subset_span ⟨⟨i, Finset.mem_Ici.mpr (le_of_not_gt hi)⟩, rfl⟩
      · apply Submodule.span_le.mpr
        rintro y ⟨i, rfl⟩
        refine ⟨b i, ?_⟩
        exact (hb i).trans (ite_eq_right (not_lt.mpr (Finset.mem_Ici.mp i.property)))
    have hind : LinearIndependent ℝ (fun i : ↥(Finset.Ici k) => b i) :=
      b.linearIndependent.comp _ Subtype.val_injective
    rw [hS, show finrank ℝ S = _ from finrank_span_eq_card hind]
    exact (Fintype.card_coe (Finset.Ici k)).trans (Fin.card_Ici k)

#print axioms continuousOn_gramSmallProjector
#print axioms gramSmallProjector_rank

end CriticalEmbedding.SignedPencils.P02
