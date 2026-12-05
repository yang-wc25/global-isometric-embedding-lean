import CriticalEmbedding.NewBatch09.Normal.InImageNormalStrain

/-! Independent checks of the actual row synthesis, its in-image
coefficient and the full strain of the resulting normal displacement. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.NewBatch09

private local instance checkDualNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance checkDualSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance checkFormNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance checkFormSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] ℝ) := inferInstance

/-- There are no ordered basis slots to read in dimension zero. -/
theorem zero_dimensional_bilinear_entries (T : E 0 →L[ℝ] E 0 →L[ℝ] ℝ) :
    bilinearEntries 0 T = 0 := by
  apply (EuclideanSpace.equiv (Fin 0 × Fin 0) ℝ).injective
  funext ij
  exact Fin.elim0 ij.1

/-- With zero normal rows, membership in the actual synthesis image
forces the entire prescribed bilinear form to vanish. -/
theorem empty_normal_rows_force_zero {n p : ℕ} (μ : ℝ) (F : E n → E p)
    (U : Fin 0 → E n → E p) (x : E n) (T : E n →L[ℝ] E n →L[ℝ] ℝ)
    (hT : bilinearEntries n T ∈ (normalRowEntryMap μ F U x).range) : T = 0 := by
  obtain ⟨a, ha⟩ := hT
  have hz : a = 0 := by
    apply (EuclideanSpace.equiv (Fin 0) ℝ).injective
    funext i
    exact Fin.elim0 i
  apply bilinearEntries_injective n
  rw [map_zero]
  calc
    bilinearEntries n T = normalRowEntryMap μ F U x a := ha.symm
    _ = 0 := by rw [hz, map_zero]

#check @bilinearEntries
#check @bilinearEntries_apply
#check @bilinearEntries_injective
#check @normalRowSynthesis
#check @normalRowSynthesis_apply
#check @normalRowEntryMap
#check @normalRowEntryMap_apply
#check @contDiffOn_normalRowEntryMap
#check @halfFrameCoefficient
#check @twice_map_halfFrameCoefficient
#check @halfFrameCoefficient_unique
#check @contDiffOn_halfFrameCoefficient
#check @inImageNormalCoefficient
#check @contDiffOn_inImageNormalCoefficient
#check @twice_normalRowSynthesis_inImageNormalCoefficient
#check @inImage_normal_strain_eqOn

#print axioms GlobalEmbedding.Paper.frame_gram_inverse_identities
#print axioms GlobalEmbedding.Paper.smooth_frame_gram_coefficients
#print axioms bilinearEntries
#print axioms bilinearEntries_apply
#print axioms bilinearEntries_injective
#print axioms normalRowSynthesis
#print axioms normalRowSynthesis_apply
#print axioms normalRowEntryMap
#print axioms normalRowEntryMap_apply
#print axioms contDiffOn_normalRowEntryMap
#print axioms halfFrameCoefficient
#print axioms twice_map_halfFrameCoefficient
#print axioms halfFrameCoefficient_unique
#print axioms contDiffOn_halfFrameCoefficient
#print axioms inImageNormalCoefficient
#print axioms contDiffOn_inImageNormalCoefficient
#print axioms twice_normalRowSynthesis_inImageNormalCoefficient
#print axioms inImage_normal_strain_eqOn
#print axioms zero_dimensional_bilinear_entries
#print axioms empty_normal_rows_force_zero

end CriticalEmbedding.NewBatch09
