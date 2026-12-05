import CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle
import CriticalEmbedding.SignedPencils.P02.ProjectorCharts

/-! # Continuous isomorphisms and local charts on the images of projectors -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle

universe u v
variable {B : Type u} [TopologicalSpace B]

abbrev imageTotal (P : FiniteProjectorBundle.{u,v} B) :=
  {z : B × P.space // z.2 ∈ (P.projection z.1).range}

private def Iso.totalMap {P Q : FiniteProjectorBundle.{u,v} B} (f : Iso P Q)
    (z : P.imageTotal) : Q.imageTotal :=
  ⟨(z.val.1,f.forward z.val.1 z.val.2), (f.fiberEquiv z.val.1 ⟨z.val.2,z.property⟩).property⟩

private theorem Iso.continuous_totalMap {P Q : FiniteProjectorBundle.{u,v} B} (f : Iso P Q) :
    Continuous f.totalMap := by
  have hb : Continuous (fun z : P.imageTotal => z.val.1) := continuous_fst.comp continuous_subtype_val
  have hv : Continuous (fun z : P.imageTotal => z.val.2) := continuous_snd.comp continuous_subtype_val
  exact (hb.prodMk ((f.continuous_forward.comp hb).clm_apply hv)).subtype_mk _

/-- The linear equivalences on the image fibers vary continuously both ways
and preserve the base. -/
def Iso.totalHomeomorph {P Q : FiniteProjectorBundle.{u,v} B} (f : Iso P Q) :
    P.imageTotal ≃ₜ Q.imageTotal where
  toFun := f.totalMap
  invFun := f.symm.totalMap
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact congrArg Subtype.val ((f.fiberEquiv z.val.1).symm_apply_apply ⟨z.val.2,z.property⟩)
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact congrArg Subtype.val ((f.fiberEquiv z.val.1).apply_symm_apply ⟨z.val.2,z.property⟩)
  continuous_toFun := f.continuous_totalMap
  continuous_invFun := f.symm.continuous_totalMap

theorem image_local_chart (P : FiniteProjectorBundle.{u,v} B) (b : B) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ C D : U → P.space →L[ℂ] P.space, Continuous C ∧ Continuous D ∧
        (∀ y, C y * D y = 1 ∧ D y * C y = 1) ∧
        ∀ y : U, (P.projection b).range.map (C y).toLinearMap = (P.projection y.val).range := by
  let : CompleteSpace P.space := FiniteDimensional.complete ℂ P.space
  obtain ⟨U,hU,hb,C,D,hC,hD,hCD,_,hR⟩ :=
    projector_local_chart P.projection P.continuous_projection P.idempotent b
  exact ⟨U,hU,hb,C,D,hC,hD,hCD,hR⟩

end CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle

#print axioms CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle.Iso.totalHomeomorph
#print axioms CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle.image_local_chart
