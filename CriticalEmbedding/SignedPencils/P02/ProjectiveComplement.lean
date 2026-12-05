import CriticalEmbedding.SignedPencils.P02.GramComplementInverse
import CriticalEmbedding.SignedPencils.P02.ProjectivePencilMap

import Mathlib.LinearAlgebra.Projection

namespace CriticalEmbedding.SignedPencils.P02

open Set Metric Module
open scoped RealInnerProductSpace

variable {V E F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The regularized inverse changes sign under `u ↦ -u`; tensoring its
values with `u` cancels that sign and gives a map on projective space. -/
noncomputable def projectiveComplementInverse {n : ℕ} (k : Fin n) (A : V →L[ℝ] (E →L[ℝ] F)) :
    ProjectiveTestPlane V → (F →L[ℝ] (V →L[ℝ] E)) :=
  Quotient.lift (fun u => (tautologicalEmbed u.val).comp (gramComplementInverse k (A u.val))) (by
    rintro u v (rfl | rfl)
    · rfl
    · ext f w
      change ⟪(-v.val),w⟫ • gramComplementInverse k (A (-v.val)) f = _
      simp [gramComplementInverse_neg, tautologicalEmbed_apply])

theorem continuousOn_projectiveComplementInverse {n : ℕ} (hE : finrank ℝ E = n)
    (k : Fin n) (A : V →L[ℝ] (E →L[ℝ] F)) :
    ContinuousOn (projectiveComplementInverse k A) (projectiveCut A k) := by
  apply (projectiveQuotientOpen.isQuotientMap.continuousOn_isOpen_iff
    (isOpen_projectiveCut A k)).mpr
  have hu : Continuous (fun u : sphere (0 : V) 1 => A u.val) :=
    A.continuous.comp continuous_subtype_val
  exact (((InnerProductSpace.rankOne ℝ (E := E) (F := V)).flip.continuous.comp
     continuous_subtype_val).continuousOn).clm_comp
       ((continuousOn_gramComplementInverse hE k).comp hu.continuousOn (fun _ h => h))

/-- On a projective gap the actual source in the Hom-space model is the
tautological line tensored with the large right spectral space. Evaluation
of the pencil and its explicitly descended inverse are inverse on the two
large subspaces. -/
theorem projectiveComplement_inverse_maps {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    (k : Fin n) (A : V →L[ℝ] (E →L[ℝ] F)) (u : sphere (0 : V) 1)
    (hg : (A u.val).toLinearMap.singularValues k < (A u.val).toLinearMap.singularValues (k.val - 1)) :
    let x := Quotient.mk (antipodalSetoid V) u
    let P := gramSmallProjector k (A u.val)
    let Q := gramSmallProjector k (pencilAdjoint (A u.val))
    let D := (tensorLineProjector u.val (1 - P)).toLinearMap.range
    let C := Q.toLinearMap.rangeᗮ
    (∀ f ∈ D, projectivePencilMap A x f ∈ C ∧
      projectiveComplementInverse k A x (projectivePencilMap A x f) = f) ∧
    ∀ w ∈ C, projectiveComplementInverse k A x w ∈ D ∧
      projectivePencilMap A x (projectiveComplementInverse k A x w) = w := by
  let T := A u.val
  let P := gramSmallProjector k T
  let Q := gramSmallProjector k (pencilAdjoint T)
  have hP : IsIdempotentElem P.toLinearMap := congrArg ContinuousLinearMap.toLinearMap
    (gramSmallProjector_rank hE k T hg).1
  have horth := gramSmallProjector_orthogonal_range hE k T hg
  have hr : (1 - P).toLinearMap.range = P.toLinearMap.ker := (LinearMap.IsIdempotentElem.ker_eq_range_one_sub hP).symm
  obtain ⟨e,he⟩ := gramComplementEquiv hE hF k T hg
  constructor
  · intro f hf
    obtain ⟨v, hv⟩ := (tensorLineRangeEquiv u (1-P)).surjective ⟨f, hf⟩
    have hv' : tautologicalEmbed u.val v.val = f := congrArg Subtype.val hv
    have hker : v.val ∈ P.toLinearMap.ker := (SetLike.ext_iff.mp hr v.val).mp v.property
    have horthv : v.val ∈ P.toLinearMap.rangeᗮ := (SetLike.ext_iff.mp horth v.val).mpr hker
    rw [← hv', projectivePencilMap_tensor]
    refine ⟨?_, ?_⟩
    · have h := (e ⟨v.val,horthv⟩).property
      rw [he] at h
      exact h
    · change tautologicalEmbed u.val (gramComplementInverse k T (T v.val)) = _
      rw [gramComplementInverse_left hE k T hg v.val hker]
  · intro w hw
    obtain ⟨hv,hv'⟩ := gramComplementInverse_right hE hF k T hg w hw
    have h : gramComplementInverse k T w ∈ (1 - P).toLinearMap.range :=
      (SetLike.ext_iff.mp hr _).mpr ((SetLike.ext_iff.mp horth _).mp hv)
    refine ⟨(tensorLineRangeEquiv u (1-P) ⟨_,h⟩).property, ?_⟩
    change A u.val (tautologicalEmbed u.val (gramComplementInverse k T w) u.val) = w
    simpa only [tautologicalEmbed_unit] using hv'

#print axioms continuousOn_projectiveComplementInverse
#print axioms projectiveComplement_inverse_maps

end CriticalEmbedding.SignedPencils.P02
