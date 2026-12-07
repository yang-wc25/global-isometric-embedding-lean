import CriticalEmbedding.SignedPencils.P02.ProjectorGrothendieck
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Tensor products of the actual finite projection bundles

The ambient tensor product is realized in a finite coordinate space, with
the basis tensor product as its explicit linear equivalence. This gives a
norm without requiring an inner product on the original ambient spaces.
The projection and every tensor isomorphism are obtained from the actual
operators on the two factors.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

universe u v

open scoped TensorProduct

section TensorModel

variable (E F : Type v) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F]

abbrev TensorCoordinates :=
  ULift.{v} ((Fin (Module.finrank ℂ E) × Fin (Module.finrank ℂ F)) → ℂ)

/-- The coordinate model is the tensor product of the two actual finite
bases, followed by the universe lift. No inner product is changed. -/
def tensorModelEquiv : (E ⊗[ℂ] F) ≃ₗ[ℂ] TensorCoordinates E F :=
  ((Module.finBasis ℂ E).tensorProduct (Module.finBasis ℂ F)).equivFun.trans
    (ULift.moduleEquiv : TensorCoordinates E F ≃ₗ[ℂ] _).symm

variable {E F}
    {G H Z : Type v}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- To compare bounded maps on the tensor coordinate model it suffices to
compare them on the actual pure tensors. -/
theorem tensorModel_ext {S T : TensorCoordinates E F →L[ℂ] Z}
    (h : ∀ x y, S (tensorModelEquiv E F (x ⊗ₜ[ℂ] y)) =
      T (tensorModelEquiv E F (x ⊗ₜ[ℂ] y))) : S = T := by
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨t, rfl⟩ := (tensorModelEquiv E F).surjective z
  induction t with
  | tmul x y => exact h x y
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

def tensorOperator (S : E →L[ℂ] G) (T : F →L[ℂ] H) :
    TensorCoordinates E F →L[ℂ] TensorCoordinates G H :=
  ((tensorModelEquiv G H).toLinearMap.comp
    ((TensorProduct.map S.toLinearMap T.toLinearMap).comp
      (tensorModelEquiv E F).symm.toLinearMap)).toContinuousLinearMap

@[simp] theorem tensorOperator_tmul (S : E →L[ℂ] G) (T : F →L[ℂ] H)
    (x : E) (y : F) :
    tensorOperator S T (tensorModelEquiv E F (x ⊗ₜ[ℂ] y)) =
      tensorModelEquiv G H (S x ⊗ₜ[ℂ] T y) := by
  simp [tensorOperator]

theorem tensorOperator_add_left (S₁ S₂ : E →L[ℂ] G) (T : F →L[ℂ] H) :
    tensorOperator (S₁ + S₂) T = tensorOperator S₁ T + tensorOperator S₂ T := by
  apply tensorModel_ext
  intro x y
  simp [TensorProduct.add_tmul]

theorem tensorOperator_smul_left (a : ℂ) (S : E →L[ℂ] G) (T : F →L[ℂ] H) :
    tensorOperator (a • S) T = a • tensorOperator S T := by
  apply tensorModel_ext
  intro x y
  simp only [tensorOperator_tmul, ContinuousLinearMap.smul_apply,
    ← TensorProduct.smul_tmul', map_smul]

theorem tensorOperator_add_right (S : E →L[ℂ] G) (T₁ T₂ : F →L[ℂ] H) :
    tensorOperator S (T₁ + T₂) = tensorOperator S T₁ + tensorOperator S T₂ := by
  apply tensorModel_ext
  intro x y
  simp [TensorProduct.tmul_add]

theorem tensorOperator_smul_right (a : ℂ) (S : E →L[ℂ] G) (T : F →L[ℂ] H) :
    tensorOperator S (a • T) = a • tensorOperator S T := by
  apply tensorModel_ext
  intro x y
  simp

def tensorOperatorBilinear :
    (E →L[ℂ] G) →ₗ[ℂ] (F →L[ℂ] H) →ₗ[ℂ]
      (TensorCoordinates E F →L[ℂ] TensorCoordinates G H) :=
  LinearMap.mk₂ ℂ tensorOperator tensorOperator_add_left
    tensorOperator_smul_left tensorOperator_add_right tensorOperator_smul_right

private theorem finiteComplexBilinear_continuous
    {A D U : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    (L : A →ₗ[ℂ] D →ₗ[ℂ] U) :
    Continuous (fun z : A × D => L z.1 z.2) := by
  letI : IsModuleTopology ℂ A := isModuleTopologyOfFiniteDimensional
  letI : IsModuleTopology ℂ D := isModuleTopologyOfFiniteDimensional
  letI : IsModuleTopology ℂ U := isModuleTopologyOfFiniteDimensional
  exact IsModuleTopology.continuous_bilinear_of_finite_left L

set_option maxHeartbeats 800000 in
theorem continuous_tensorOperator {B : Type*} [TopologicalSpace B]
    {S : B → E →L[ℂ] G} {T : B → F →L[ℂ] H}
    (hS : Continuous S) (hT : Continuous T) :
    Continuous (fun b => tensorOperator (S b) (T b)) := by
  let pair (b : B) : (E →L[ℂ] G) × (F →L[ℂ] H) := (S b,T b)
  let L := tensorOperatorBilinear (E := E) (F := F) (G := G) (H := H)
  let f (z : (E →L[ℂ] G) × (F →L[ℂ] H)) := L z.1 z.2
  have hpair : Continuous pair := hS.prodMk hT
  have hf : Continuous f := by
    dsimp only [f]
    exact finiteComplexBilinear_continuous
      (A := E →L[ℂ] G) (D := F →L[ℂ] H)
      (U := TensorCoordinates E F →L[ℂ] TensorCoordinates G H) L
  change Continuous (f ∘ pair)
  exact hf.comp (f := pair) hpair

@[simp] theorem tensorOperator_id :
    tensorOperator (1 : E →L[ℂ] E) (1 : F →L[ℂ] F) = 1 := by
  apply tensorModel_ext
  intro x y
  simp

variable {E' F' : Type v}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']

/-- Composition is respected on the actual tensor operators. -/
theorem tensorOperator_comp (S : G →L[ℂ] E') (T : H →L[ℂ] F')
    (S' : E →L[ℂ] G) (T' : F →L[ℂ] H) :
    (tensorOperator S T).comp (tensorOperator S' T') =
      tensorOperator (S.comp S') (T.comp T') := by
  apply tensorModel_ext
  intro x y
  simp

end TensorModel

namespace FiniteProjectorBundle

variable {B : Type u} [TopologicalSpace B]

/-- The tensor bundle has the actual tensor projection, in the specified
finite coordinate model. -/
def tensor (P Q : FiniteProjectorBundle.{u,v} B) : FiniteProjectorBundle.{u,v} B where
  space := TensorCoordinates P.space Q.space
  projection b := tensorOperator (P.projection b) (Q.projection b)
  continuous_projection := continuous_tensorOperator P.continuous_projection Q.continuous_projection
  idempotent b := by
    change (tensorOperator (P.projection b) (Q.projection b)).comp
      (tensorOperator (P.projection b) (Q.projection b)) = _
    rw [tensorOperator_comp]
    have hp : (P.projection b).comp (P.projection b) = P.projection b := P.idempotent b
    have hq : (Q.projection b).comp (Q.projection b) = Q.projection b := Q.idempotent b
    rw [hp, hq]

namespace Iso

variable {P Q P' Q' : FiniteProjectorBundle.{u,v} B}

/-- Tensor the two actual isomorphisms and their supported inverses. -/
def tensor (f : Iso P Q) (g : Iso P' Q') : Iso (P.tensor P') (Q.tensor Q') where
  forward b := tensorOperator (f.forward b) (g.forward b)
  backward b := tensorOperator (f.backward b) (g.backward b)
  continuous_forward := continuous_tensorOperator f.continuous_forward g.continuous_forward
  continuous_backward := continuous_tensorOperator f.continuous_backward g.continuous_backward
  left_inv b := by
    change (tensorOperator (f.backward b) (g.backward b)).comp
      (tensorOperator (f.forward b) (g.forward b)) = _
    rw [tensorOperator_comp, f.left_inv, g.left_inv]
    rfl
  right_inv b := by
    change (tensorOperator (f.forward b) (g.forward b)).comp
      (tensorOperator (f.backward b) (g.backward b)) = _
    rw [tensorOperator_comp, f.right_inv, g.right_inv]
    rfl
  source_support b := by
    change (tensorOperator (f.forward b) (g.forward b)).comp
      (tensorOperator (P.projection b) (P'.projection b)) = _
    rw [tensorOperator_comp, f.source_support, g.source_support]
  target_support b := by
    change (tensorOperator (f.backward b) (g.backward b)).comp
      (tensorOperator (Q.projection b) (Q'.projection b)) = _
    rw [tensorOperator_comp, f.target_support, g.target_support]

end Iso

/-- Multiplication on actual bundle classes is well-defined by the tensor
isomorphism just constructed. -/
def tensorClass : IsoClass.{u,v} B → IsoClass.{u,v} B → IsoClass.{u,v} B :=
  Quotient.map₂ tensor (fun _ _ ⟨f⟩ _ _ ⟨g⟩ => ⟨f.tensor g⟩)

theorem tensorClass_classOf (P Q : FiniteProjectorBundle.{u,v} B) :
    tensorClass (classOf P) (classOf Q) = classOf (P.tensor Q) := rfl

end FiniteProjectorBundle
end CriticalEmbedding.SignedPencils.P02
