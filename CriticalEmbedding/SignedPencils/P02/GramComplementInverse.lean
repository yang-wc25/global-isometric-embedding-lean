import CriticalEmbedding.SignedPencils.P02.GramComplement
import CriticalEmbedding.SignedPencils.P02.ProjectiveGapCover

namespace CriticalEmbedding.SignedPencils.P02

open Module

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Inverse on the large singular spaces, extended to an ambient operator. -/
noncomputable def gramComplementInverse {n : ℕ} (k : Fin n) (T : E →L[ℝ] F) : F →L[ℝ] E :=
  (Ring.inverse (pencilGram T + gramSmallProjector k T)).comp (pencilAdjoint T)

theorem continuous_pencilAdjoint : Continuous (@pencilAdjoint E F _ _ _ _ _ _) := by
  let := FiniteDimensional.complete ℝ E
  let := FiniteDimensional.complete ℝ F
  exact (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := F)).continuous

theorem gramComplementInverse_left {n : ℕ} (hn : finrank ℝ E = n) (k : Fin n) (T : E →L[ℝ] F)
    (hg : T.toLinearMap.singularValues k < T.toLinearMap.singularValues (k.val - 1))
    (v : E) (hv : v ∈ (gramSmallProjector k T).toLinearMap.ker) :
    gramComplementInverse k T (T v) = v := by
  let M := pencilGram T + gramSmallProjector k T
  have hu := gram_add_small_isUnit hn k T hg
  have h := congrArg (fun g : E →L[ℝ] E => g v) (Ring.inverse_mul_cancel M hu)
  change Ring.inverse M (pencilGram T v + gramSmallProjector k T v) = v at h
  rw [show gramSmallProjector k T v = 0 from hv, add_zero] at h
  exact h

theorem gramComplementInverse_right {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    (k : Fin n) (T : E →L[ℝ] F)
    (hg : T.toLinearMap.singularValues k < T.toLinearMap.singularValues (k.val - 1))
    (w : F) (hw : w ∈ (gramSmallProjector k (pencilAdjoint T)).toLinearMap.rangeᗮ) :
    gramComplementInverse k T w ∈ (gramSmallProjector k T).toLinearMap.rangeᗮ ∧
      T (gramComplementInverse k T w) = w := by
  obtain ⟨e, he⟩ := gramComplementEquiv hE hF k T hg
  obtain ⟨v, hv⟩ := e.surjective ⟨w, hw⟩
  have hTv : T v.val = w := (he v).symm.trans (congrArg Subtype.val hv)
  have hvker := ((SetLike.ext_iff.mp (gramSmallProjector_orthogonal_range hE k T hg)) v.val).mp v.property
  rw [← hTv, gramComplementInverse_left hE k T hg v.val hvker]
  exact ⟨v.property, rfl⟩

theorem continuousOn_gramComplementInverse {n : ℕ} (hn : finrank ℝ E = n) (k : Fin n) :
    ContinuousOn (gramComplementInverse (E := E) (F := F) k)
      {T | T.toLinearMap.singularValues k < T.toLinearMap.singularValues (k.val - 1)} := by
  let := FiniteDimensional.complete ℝ E
  intro T hT
  obtain ⟨u, hu⟩ := gram_add_small_isUnit hn k T hT
  have hunit := NormedRing.inverse_continuousAt u
  rw [hu] at hunit
  have hsum := (continuous_pencilGram.continuousOn.add (continuousOn_gramSmallProjector hn k)) T hT
  have hcont := hunit.comp_continuousWithinAt (f := fun S => pencilGram S + gramSmallProjector k S) hsum
  exact hcont.clm_comp (continuous_pencilAdjoint.continuousWithinAt)

theorem gramSmallProjector_neg {n : ℕ} (k : Fin n) (T : E →L[ℝ] F) :
    gramSmallProjector k (-T) = gramSmallProjector k T := by
  have hg : pencilGram (-T) = pencilGram T := by
    ext v
    change (-(T.toLinearMap)).adjoint ((-T.toLinearMap) v) = _
    simp [pencilGram]
  unfold gramSmallProjector
  rw [hg]
  congr 1
  funext i
  change (-(T.toLinearMap)).singularValues i ^ 2 = _
  rw [singularValues_neg]

theorem gramComplementInverse_neg {n : ℕ} (k : Fin n) (T : E →L[ℝ] F) :
    gramComplementInverse k (-T) = -gramComplementInverse k T := by
  have hg : pencilGram (-T) = pencilGram T := by
    ext v
    change (-(T.toLinearMap)).adjoint ((-T.toLinearMap) v) = _
    simp [pencilGram]
  have ha : pencilAdjoint (-T) = -pencilAdjoint T := by ext v; change (-(T.toLinearMap)).adjoint v = _; simp [pencilAdjoint]
  simp [gramComplementInverse, hg, ha, gramSmallProjector_neg]

#print axioms gramComplementInverse_right
#print axioms continuousOn_gramComplementInverse

end CriticalEmbedding.SignedPencils.P02
