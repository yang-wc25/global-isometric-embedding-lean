import CriticalEmbedding.SignedPencils.P02.TautologicalProjector

namespace CriticalEmbedding.SignedPencils.P02

open Set Metric Module

variable {V E F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The manuscript's homogeneous pencil as a continuous operator family on
the fixed Hom-space realization of the tautological domain. On a pure tensor
`u ⊗ v` it takes the value `A(u)v` for a unit line representative `u`. -/
noncomputable def projectivePencilMap (A : V →L[ℝ] (E →L[ℝ] F)) :
    ProjectiveTestPlane V → ((V →L[ℝ] E) →L[ℝ] F) :=
  Quotient.lift (fun u => (A u.val).comp (ContinuousLinearMap.apply ℝ E u.val)) (by
    rintro u v (rfl | rfl)
    · rfl
    · ext f
      change A (-v.val) (f (-v.val)) = _
      simp)

theorem continuous_projectivePencilMap (A : V →L[ℝ] (E →L[ℝ] F)) :
    Continuous (projectivePencilMap A) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr
    ((A.continuous.comp continuous_subtype_val).clm_comp
      ((ContinuousLinearMap.apply ℝ E).continuous.comp continuous_subtype_val))

theorem projectivePencilMap_tensor (A : V →L[ℝ] (E →L[ℝ] F)) (u : sphere (0 : V) 1) (v : E) :
    projectivePencilMap A (Quotient.mk _ u) (tautologicalEmbed u.val v) = A u.val v := by
  change A u.val (tautologicalEmbed u.val v u.val) = _
  rw [tautologicalEmbed_unit]

#print axioms continuous_projectivePencilMap
#print axioms projectivePencilMap_tensor

end CriticalEmbedding.SignedPencils.P02
