import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Projection

/-! # Isomorphism classes of continuous finite-dimensional complex projections

An isomorphism consists of continuous rectangular operators between the two
ambient trivial bundles. They are supported on the given projections and
are two-sided inverses on their ranges.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

universe u v

structure FiniteProjectorBundle (B : Type u) [TopologicalSpace B] where
  space : Type v
  [normedGroup : NormedAddCommGroup space]
  [normedModule : NormedSpace ℂ space]
  [finiteDimensional : FiniteDimensional ℂ space]
  projection : B → space →L[ℂ] space
  continuous_projection : Continuous projection
  idempotent : ∀ b, IsIdempotentElem (projection b)

attribute [instance] FiniteProjectorBundle.normedGroup FiniteProjectorBundle.normedModule
  FiniteProjectorBundle.finiteDimensional

namespace FiniteProjectorBundle

variable {B : Type u} [TopologicalSpace B]

structure Iso (P Q : FiniteProjectorBundle.{u,v} B) where
  forward : B → P.space →L[ℂ] Q.space
  backward : B → Q.space →L[ℂ] P.space
  continuous_forward : Continuous forward
  continuous_backward : Continuous backward
  left_inv : ∀ b, (backward b).comp (forward b) = P.projection b
  right_inv : ∀ b, (forward b).comp (backward b) = Q.projection b
  source_support : ∀ b, (forward b).comp (P.projection b) = forward b
  target_support : ∀ b, (backward b).comp (Q.projection b) = backward b

namespace Iso

variable {P Q R : FiniteProjectorBundle.{u,v} B}

def refl (P : FiniteProjectorBundle.{u,v} B) : Iso P P where
  forward := P.projection
  backward := P.projection
  continuous_forward := P.continuous_projection
  continuous_backward := P.continuous_projection
  left_inv := P.idempotent
  right_inv := P.idempotent
  source_support := P.idempotent
  target_support := P.idempotent

def symm (f : Iso P Q) : Iso Q P where
  forward := f.backward
  backward := f.forward
  continuous_forward := f.continuous_backward
  continuous_backward := f.continuous_forward
  left_inv := f.right_inv
  right_inv := f.left_inv
  source_support := f.target_support
  target_support := f.source_support

theorem projection_forward (f : Iso P Q) (b : B) :
    (Q.projection b).comp (f.forward b) = f.forward b := by
  rw [← f.right_inv b, ContinuousLinearMap.comp_assoc, f.left_inv, f.source_support]

def trans (f : Iso P Q) (g : Iso Q R) : Iso P R where
  forward b := (g.forward b).comp (f.forward b)
  backward b := (f.backward b).comp (g.backward b)
  continuous_forward := g.continuous_forward.clm_comp f.continuous_forward
  continuous_backward := f.continuous_backward.clm_comp g.continuous_backward
  left_inv b := by
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (g.backward b),
      g.left_inv, f.projection_forward, f.left_inv]
  right_inv b := by
    rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (f.forward b),
      f.right_inv, ← ContinuousLinearMap.comp_assoc, g.source_support, g.right_inv]
  source_support b := by rw [ContinuousLinearMap.comp_assoc, f.source_support]
  target_support b := by rw [ContinuousLinearMap.comp_assoc, g.target_support]

private theorem projection_of_range (P : FiniteProjectorBundle.{u,v} B) (b : B)
    (x : (P.projection b).range) : P.projection b x = x := by
  obtain ⟨w, hw⟩ := x.property
  change P.projection b w = (x : P.space) at hw
  rw [← hw]
  exact DFunLike.congr_fun (P.idempotent b) w

/-- Restriction gives a genuine linear equivalence of the two image fibers. -/
def fiberEquiv (f : Iso P Q) (b : B) : (P.projection b).range ≃ₗ[ℂ] (Q.projection b).range where
  toFun x := ⟨f.forward b x, ⟨f.forward b x, DFunLike.congr_fun (f.projection_forward b) x.val⟩⟩
  invFun x := ⟨f.backward b x, ⟨f.backward b x, DFunLike.congr_fun (f.symm.projection_forward b) x.val⟩⟩
  left_inv x := Subtype.ext ((DFunLike.congr_fun (f.left_inv b) x.val).trans
    (projection_of_range P b x))
  right_inv x := Subtype.ext ((DFunLike.congr_fun (f.right_inv b) x.val).trans
    (projection_of_range Q b x))
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

end Iso

instance : Setoid (FiniteProjectorBundle.{u,v} B) where
  r P Q := Nonempty (Iso P Q)
  iseqv := ⟨fun P => ⟨Iso.refl P⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

abbrev IsoClass (B : Type u) [TopologicalSpace B] := Quotient (inferInstance : Setoid (FiniteProjectorBundle.{u,v} B))

end FiniteProjectorBundle
end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle.Iso.trans
#print axioms CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle.Iso.fiberEquiv
