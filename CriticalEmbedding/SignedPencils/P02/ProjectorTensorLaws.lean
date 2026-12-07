import CriticalEmbedding.SignedPencils.P02.ProjectorTensor
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Prod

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

def tensorProductRightSum :
    E ⊗[ℂ] (F × G) ≃ₗ[ℂ] (E ⊗[ℂ] F) × (E ⊗[ℂ] G) :=
  TensorProduct.prodRight ℂ ℂ E F G

@[simp] theorem tensorProductRightSum_tmul (x : E) (y : F) (z : G) :
    tensorProductRightSum E F G (x ⊗ₜ[ℂ] (y,z)) = (x ⊗ₜ[ℂ] y, x ⊗ₜ[ℂ] z) := rfl

end Product

namespace FiniteProjectorBundle

variable {B : Type u} [TopologicalSpace B]

set_option maxRecDepth 4096

namespace Iso

variable {P Q R : FiniteProjectorBundle.{u,v} B}

/-- An underlying tensor equivalence which intertwines the given operators
descends to an actual isomorphism of their projection bundles. -/
def ofTensorEquiv (e : (P.space ⊗[ℂ] Q.space) ≃ₗ[ℂ] R.space)
    (h : ∀ b x y, e (P.projection b x ⊗ₜ[ℂ] Q.projection b y) =
      R.projection b (e (x ⊗ₜ[ℂ] y))) : Iso (P.tensor Q) R :=
  by
    let C := tensorModelEquiv P.space Q.space
    let A := (C.symm.trans e).toContinuousLinearEquiv
    have ha (w : P.space ⊗[ℂ] Q.space) : A (C w) = e w :=
      congrArg e (C.symm_apply_apply w)
    apply Iso.ofAmbientEquiv A
    intro b z
    have hcomp : A.toContinuousLinearMap.comp (tensorOperator (P.projection b) (Q.projection b)) =
        (R.projection b).comp A.toContinuousLinearMap := by
      apply tensorModel_ext (E := P.space) (F := Q.space)
      intro x y
      simp only [ContinuousLinearMap.comp_apply, tensorOperator_tmul]
      change A (C (P.projection b x ⊗ₜ[ℂ] Q.projection b y)) =
        R.projection b (A (C (x ⊗ₜ[ℂ] y)))
      rw [ha, ha]
      exact h b x y
    exact DFunLike.congr_fun hcomp z

end Iso

def tensorCommIso (P Q : FiniteProjectorBundle.{u,v} B) :
    Iso (P.tensor Q) (Q.tensor P) :=
  Iso.ofTensorEquiv
    ((TensorProduct.comm ℂ P.space Q.space).trans (tensorModelEquiv Q.space P.space))
    (by
      intro b x y
      exact (tensorOperator_tmul (Q.projection b) (P.projection b) y x).symm)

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
  have he (p : P.space) (q : Q.space) (w : R.space) :
      e (tensorModelEquiv _ _ (p ⊗ₜ[ℂ] q) ⊗ₜ[ℂ] w) =
        tensorModelEquiv P.space (Q.tensor R).space
          (p ⊗ₜ[ℂ] tensorModelEquiv Q.space R.space (q ⊗ₜ[ℂ] w)) := by
    simp only [e, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.symm_apply_apply, TensorProduct.assoc_tmul, LinearEquiv.refl_apply] <;> rfl
  have inner (q : Q.space) (w : R.space) :
      (Q.tensor R).projection b (tensorModelEquiv Q.space R.space (q ⊗ₜ[ℂ] w)) =
        tensorModelEquiv Q.space R.space (Q.projection b q ⊗ₜ[ℂ] R.projection b w) :=
    tensorOperator_tmul (Q.projection b) (R.projection b) q w
  have outer (p : P.space) (v : (Q.tensor R).space) :
      (P.tensor (Q.tensor R)).projection b (tensorModelEquiv P.space (Q.tensor R).space (p ⊗ₜ[ℂ] v)) =
        tensorModelEquiv P.space (Q.tensor R).space (P.projection b p ⊗ₜ[ℂ] (Q.tensor R).projection b v) :=
    tensorOperator_tmul (P.projection b) ((Q.tensor R).projection b) p v
  change e (tensorOperator (P.projection b) (Q.projection b) (tensorModelEquiv _ _ t) ⊗ₜ[ℂ]
      R.projection b r) =
    (P.tensor (Q.tensor R)).projection b (e (tensorModelEquiv _ _ t ⊗ₜ[ℂ] r))
  induction t using TensorProduct.inductionOn with
  | tmul p q =>
    simp only [tensorOperator_tmul, he]
    let v := tensorModelEquiv Q.space R.space (q ⊗ₜ[ℂ] r)
    let lift := fun w : (Q.tensor R).space =>
      tensorModelEquiv P.space (Q.tensor R).space (P.projection b p ⊗ₜ[ℂ] w)
    exact (congrArg lift (inner q r).symm).trans (outer p v).symm
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, hx, hy]
    all_goals exact (map_add ((P.tensor (Q.tensor R)).projection b) _ _).symm

def tensorUnit : FiniteProjectorBundle.{u,v} B := trivial (ULift.{v} ℂ)

def tensorUnitLeftIso (P : FiniteProjectorBundle.{u,v} B) :
    Iso (tensorUnit.tensor P) P :=
  Iso.ofTensorEquiv
    ((TensorProduct.congr (ULift.moduleEquiv : ULift.{v} ℂ ≃ₗ[ℂ] ℂ)
      (LinearEquiv.refl ℂ P.space)).trans (TensorProduct.lid ℂ P.space))
    (by
      intro b x y
      change (ULift.down (x : ULift.{v} ℂ)) • ((P.projection b) y) =
        (P.projection b) ((ULift.down (x : ULift.{v} ℂ)) • y)
      rw [map_smul])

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
      exact Prod.ext
        (tensorOperator_tmul (P.projection b) (Q.projection b) x y).symm
        (tensorOperator_tmul (P.projection b) (R.projection b) x z).symm)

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
    have hy : y = 0 := @Subsingleton.elim (ULift.{v} (Fin 0 → ℂ)) inferInstance _ _
    simp only [tensorOperator_tmul, hy, map_zero, TensorProduct.tmul_zero, zero_apply] <;> rfl
  right_inv _ := by
    apply ContinuousLinearMap.ext
    intro x
    exact @Subsingleton.elim (ULift.{v} (Fin 0 → ℂ)) inferInstance _ _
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
