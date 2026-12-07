import CriticalEmbedding.SignedPencils.P02.ProjectorTensor
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Tensor identities for finite projection bundles

The symmetry, unit and distributivity maps are the usual tensor maps on
the underlying finite vector spaces. They intertwine the given projections,
so they provide actual bundle isomorphisms before taking classes.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

universe u v

open scoped TensorProduct

section Product

variable (E F G : Type v) [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]

private def tensorProdRightForward :
    E ⊗[ℂ] (F × G) →ₗ[ℂ] (E ⊗[ℂ] F) × (E ⊗[ℂ] G) :=
  (TensorProduct.map LinearMap.id (LinearMap.fst ℂ F G)).prod
    (TensorProduct.map LinearMap.id (LinearMap.snd ℂ F G))

private def tensorProdRightBackward :
    (E ⊗[ℂ] F) × (E ⊗[ℂ] G) →ₗ[ℂ] E ⊗[ℂ] (F × G) :=
  (TensorProduct.map LinearMap.id (LinearMap.inl ℂ F G)).coprod
    (TensorProduct.map LinearMap.id (LinearMap.inr ℂ F G))

def tensorProductRightSum :
    E ⊗[ℂ] (F × G) ≃ₗ[ℂ] (E ⊗[ℂ] F) × (E ⊗[ℂ] G) where
  __ := tensorProdRightForward E F G
  invFun := tensorProdRightBackward E F G
  left_inv z := by
    induction z with
    | tmul x y =>
      rcases y with ⟨y₁, y₂⟩
      simp only [tensorProdRightForward, tensorProdRightBackward,
        LinearMap.prod_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.coprod_apply,
        LinearMap.inl_apply, LinearMap.inr_apply]
      rw [← TensorProduct.tmul_add]
      rfl
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  right_inv z := by
    rcases z with ⟨x,y⟩
    have hl (x : E ⊗[ℂ] F) :
        tensorProdRightForward E F G
          (TensorProduct.map LinearMap.id (LinearMap.inl ℂ F G) x) = (x,0) := by
      induction x with
      | tmul x y => simp [tensorProdRightForward]
      | add x y hx hy => simpa only [map_add, Prod.mk_add_mk, add_zero] using
          congrArg₂ (· + ·) hx hy
    have hr (y : E ⊗[ℂ] G) :
        tensorProdRightForward E F G
          (TensorProduct.map LinearMap.id (LinearMap.inr ℂ F G) y) = (0,y) := by
      induction y with
      | tmul x y => simp [tensorProdRightForward]
      | add x y hx hy => simpa only [map_add, Prod.mk_add_mk, add_zero] using
          congrArg₂ (· + ·) hx hy
    change tensorProdRightForward E F G
      (TensorProduct.map LinearMap.id (LinearMap.inl ℂ F G) x +
        TensorProduct.map LinearMap.id (LinearMap.inr ℂ F G) y) = (x,y)
    rw [map_add, hl, hr]
    simp

@[simp] theorem tensorProductRightSum_tmul (x : E) (y : F) (z : G) :
    tensorProductRightSum E F G (x ⊗ₜ[ℂ] (y,z)) = (x ⊗ₜ[ℂ] y, x ⊗ₜ[ℂ] z) := rfl

end Product

namespace FiniteProjectorBundle

variable {B : Type u} [TopologicalSpace B]

namespace Iso

variable {P Q R : FiniteProjectorBundle.{u,v} B}

/-- An underlying tensor equivalence which intertwines the given operators
descends to an actual isomorphism of their projection bundles. -/
def ofTensorEquiv (e : (P.space ⊗[ℂ] Q.space) ≃ₗ[ℂ] R.space)
    (h : ∀ b x y, e (P.projection b x ⊗ₜ[ℂ] Q.projection b y) =
      R.projection b (e (x ⊗ₜ[ℂ] y))) : Iso (P.tensor Q) R :=
  Iso.ofAmbientEquiv (((tensorModelEquiv P.space Q.space).symm.trans e).toContinuousLinearEquiv)
    (by
      intro b z
      obtain ⟨t, rfl⟩ := (tensorModelEquiv P.space Q.space).surjective z
      induction t with
      | tmul x y =>
        change e ((tensorModelEquiv P.space Q.space).symm
          (tensorOperator (P.projection b) (Q.projection b)
            (tensorModelEquiv P.space Q.space (x ⊗ₜ[ℂ] y)))) =
          R.projection b (e ((tensorModelEquiv P.space Q.space).symm
            (tensorModelEquiv P.space Q.space (x ⊗ₜ[ℂ] y))))
        rw [tensorOperator_tmul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
        exact h b x y
      | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy)

end Iso

def tensorCommIso (P Q : FiniteProjectorBundle.{u,v} B) :
    Iso (P.tensor Q) (Q.tensor P) :=
  Iso.ofTensorEquiv
    ((TensorProduct.comm ℂ P.space Q.space).trans (tensorModelEquiv Q.space P.space))
    (by intro b x y; simp [tensor])

def tensorAssocIso (P Q R : FiniteProjectorBundle.{u,v} B) :
    Iso ((P.tensor Q).tensor R) (P.tensor (Q.tensor R)) := by
  let e :=
    (TensorProduct.congr (tensorModelEquiv P.space Q.space).symm
      (LinearEquiv.refl ℂ R.space)).trans
    ((TensorProduct.assoc ℂ P.space Q.space R.space).trans
    ((TensorProduct.congr (LinearEquiv.refl ℂ P.space)
      (tensorModelEquiv Q.space R.space)).trans
      (tensorModelEquiv P.space (Q.tensor R).space)))
  apply Iso.ofTensorEquiv e
  intro b z r
  obtain ⟨t, rfl⟩ := (tensorModelEquiv P.space Q.space).surjective z
  induction t with
  | tmul p q => simp [e, tensor]
  | add x y hx hy => simpa only [map_add, TensorProduct.add_tmul] using
      congrArg₂ (· + ·) hx hy

def tensorUnit : FiniteProjectorBundle.{u,v} B := trivial (ULift.{v} ℂ)

def tensorUnitLeftIso (P : FiniteProjectorBundle.{u,v} B) :
    Iso (tensorUnit.tensor P) P :=
  Iso.ofTensorEquiv
    ((TensorProduct.congr (ULift.moduleEquiv : ULift.{v} ℂ ≃ₗ[ℂ] ℂ)
      (LinearEquiv.refl ℂ P.space)).trans (TensorProduct.lid ℂ P.space))
    (by intro b x y; simp [tensorUnit, trivial])

def tensorUnitRightIso (P : FiniteProjectorBundle.{u,v} B) :
    Iso (P.tensor tensorUnit) P :=
  (tensorCommIso P tensorUnit).trans (tensorUnitLeftIso P)

def tensorAddRightIso (P Q R : FiniteProjectorBundle.{u,v} B) :
    Iso (P.tensor (Q.directSum R)) ((P.tensor Q).directSum (P.tensor R)) :=
  Iso.ofTensorEquiv
    ((tensorProductRightSum P.space Q.space R.space).trans
      ((tensorModelEquiv P.space Q.space).prodCongr (tensorModelEquiv P.space R.space)))
    (by
      intro b x y
      rcases y with ⟨y,z⟩
      simp [tensor, directSum])

def tensorAddLeftIso (P Q R : FiniteProjectorBundle.{u,v} B) :
    Iso ((P.directSum Q).tensor R) ((P.tensor R).directSum (Q.tensor R)) :=
  ((tensorCommIso (P.directSum Q) R).trans (tensorAddRightIso R P Q)).trans
    ((tensorCommIso R P).directSum (tensorCommIso R Q))

/-- Tensoring a zero image gives a zero image, even when the ambient
coordinate spaces are not definitionally the same. -/
def tensorZeroRightIso (P : FiniteProjectorBundle.{u,v} B) :
    Iso (P.tensor zeroBundle) zeroBundle where
  forward _ := 0
  backward _ := 0
  continuous_forward := continuous_const
  continuous_backward := continuous_const
  left_inv b := by
    change (0 : (P.tensor zeroBundle).space →L[ℂ] _) =
      tensorOperator (P.projection b) (zeroBundle.projection b)
    symm
    apply tensorModel_ext
    intro x y
    have hy : y = 0 := Subsingleton.elim _ _
    simp [hy]
  right_inv _ := by ext x; exact Subsingleton.elim _ _
  source_support _ := by ext x; simp
  target_support _ := by ext x; simp

theorem tensorClass_comm (a b : IsoClass.{u,v} B) : tensorClass a b = tensorClass b a := by
  induction a using Quotient.inductionOn with | _ P =>
  induction b using Quotient.inductionOn with | _ Q =>
  exact Quotient.sound ⟨tensorCommIso P Q⟩

theorem tensorClass_assoc (a b c : IsoClass.{u,v} B) :
    tensorClass (tensorClass a b) c = tensorClass a (tensorClass b c) := by
  induction a using Quotient.inductionOn with | _ P =>
  induction b using Quotient.inductionOn with | _ Q =>
  induction c using Quotient.inductionOn with | _ R =>
  exact Quotient.sound ⟨tensorAssocIso P Q R⟩

theorem tensorClass_add_right (a b c : IsoClass.{u,v} B) :
    tensorClass a (b + c) = tensorClass a b + tensorClass a c := by
  induction a using Quotient.inductionOn with | _ P =>
  induction b using Quotient.inductionOn with | _ Q =>
  induction c using Quotient.inductionOn with | _ R =>
  exact Quotient.sound ⟨tensorAddRightIso P Q R⟩

theorem tensorClass_add_left (a b c : IsoClass.{u,v} B) :
    tensorClass (a + b) c = tensorClass a c + tensorClass b c := by
  rw [tensorClass_comm (a + b), tensorClass_add_right, tensorClass_comm c a,
    tensorClass_comm c b]

@[simp] theorem tensorClass_zero_right (a : IsoClass.{u,v} B) :
    tensorClass a 0 = 0 := by
  induction a using Quotient.inductionOn with | _ P =>
  exact Quotient.sound ⟨tensorZeroRightIso P⟩

@[simp] theorem tensorClass_zero_left (a : IsoClass.{u,v} B) :
    tensorClass 0 a = 0 := by rw [tensorClass_comm, tensorClass_zero_right]

@[simp] theorem tensorClass_unit_left (a : IsoClass.{u,v} B) :
    tensorClass (classOf tensorUnit) a = a := by
  induction a using Quotient.inductionOn with | _ P =>
  exact Quotient.sound ⟨tensorUnitLeftIso P⟩

@[simp] theorem tensorClass_unit_right (a : IsoClass.{u,v} B) :
    tensorClass a (classOf tensorUnit) = a := by
  rw [tensorClass_comm, tensorClass_unit_left]

end FiniteProjectorBundle
end CriticalEmbedding.SignedPencils.P02
