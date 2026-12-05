import CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle
import CriticalEmbedding.SignedPencils.P02.ProjectiveGapCover
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # The complex sign line over the antipodal quotient of the complex sphere

The complexification of the real line represented by a unit vector is
realized by its complex span. Its matrix in the ambient complex space is
the rank-one Hermitian projection. A unit representative gives a frame,
and changing the representative negates this frame.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Metric Set InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

def complexTautologicalProjection : ProjectiveTestPlane H → H →L[ℂ] H :=
  Quotient.lift (fun z : sphere (0 : H) 1 => rankOne ℂ z.val z.val) (by
    rintro z w (rfl | rfl)
    · rfl
    · ext v
      simp [rankOne_apply])

theorem continuous_complexTautologicalProjection :
    Continuous (complexTautologicalProjection (H := H)) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  apply continuous_clm_apply.mpr
  intro v
  change Continuous (fun z : sphere (0 : H) 1 => inner ℂ z.val v • z.val)
  exact (continuous_subtype_val.inner continuous_const).smul continuous_subtype_val

omit [FiniteDimensional ℂ H] in
theorem complexTautologicalProjection_idempotent (x : ProjectiveTestPlane H) :
    IsIdempotentElem (complexTautologicalProjection x) := by
  induction x using Quotient.inductionOn with | _ z =>
    apply ContinuousLinearMap.ext
    intro v
    change inner ℂ z.val (inner ℂ z.val v • z.val) • z.val = inner ℂ z.val v • z.val
    simp [inner_smul_right]

def complexTautologicalLine (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : FiniteProjectorBundle (ProjectiveTestPlane H) where
  space := H
  projection := complexTautologicalProjection
  continuous_projection := continuous_complexTautologicalProjection
  idempotent := complexTautologicalProjection_idempotent

/-- The actual fiber frame of the complex sign line over a chosen representative. -/
def tautologicalSphereFrame (z : sphere (0 : H) 1) :
    ℂ ≃ₗ[ℂ] (complexTautologicalProjection (Quotient.mk (antipodalSetoid H) z)).range where
  toFun c := ⟨c • z.val, ⟨c • z.val, by
    change inner ℂ z.val (c • z.val) • z.val = c • z.val
    simp [inner_smul_right]⟩⟩
  invFun w := inner ℂ z.val (w : H)
  left_inv c := by simp [inner_smul_right]
  right_inv w := by
    apply Subtype.ext
    obtain ⟨v,hv⟩ := w.property
    change inner ℂ z.val v • z.val = (w : H) at hv
    change inner ℂ z.val (w : H) • z.val = (w : H)
    rw [← hv]
    simp [inner_smul_right]
  map_add' c d := Subtype.ext (add_smul c d z.val)
  map_smul' c d := Subtype.ext (smul_smul c d z.val).symm

omit [FiniteDimensional ℂ H] in
theorem tautologicalSphereFrame_neg (z : sphere (0 : H) 1) (c : ℂ) :
    (tautologicalSphereFrame (-z) c : H) = -(tautologicalSphereFrame z c : H) := by
  change c • (-z.val) = -(c • z.val)
  exact smul_neg c _

omit [FiniteDimensional ℂ H] in
theorem continuous_tautologicalSphereFrame :
    Continuous (fun z : sphere (0 : H) 1 × ℂ => (tautologicalSphereFrame z.1 z.2 : H)) :=
  continuous_snd.smul (continuous_subtype_val.comp continuous_fst)

omit [FiniteDimensional ℂ H] in
theorem continuous_tautologicalSphereFrame_inverse :
    Continuous (fun z : sphere (0 : H) 1 × H => inner ℂ z.1.val z.2) :=
  (continuous_subtype_val.comp continuous_fst).inner continuous_snd

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.complexTautologicalLine
#print axioms CriticalEmbedding.SignedPencils.P02.tautologicalSphereFrame
#print axioms CriticalEmbedding.SignedPencils.P02.tautologicalSphereFrame_neg
#print axioms CriticalEmbedding.SignedPencils.P02.continuous_tautologicalSphereFrame
#print axioms CriticalEmbedding.SignedPencils.P02.continuous_tautologicalSphereFrame_inverse
