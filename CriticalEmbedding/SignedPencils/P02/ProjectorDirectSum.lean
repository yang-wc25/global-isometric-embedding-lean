import CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-! # The additive monoid of isomorphism classes of finite complex projection bundles -/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle

universe u v
variable {B : Type u} [TopologicalSpace B]

def directSum (P Q : FiniteProjectorBundle.{u,v} B) : FiniteProjectorBundle.{u,v} B where
  space := P.space × Q.space
  projection b := (P.projection b).prodMap (Q.projection b)
  continuous_projection := continuous_clm_apply.mpr fun x =>
    (P.continuous_projection.clm_apply (continuous_const (y := x.1))).prodMk
      (Q.continuous_projection.clm_apply (continuous_const (y := x.2)))
  idempotent b := by
    apply ContinuousLinearMap.ext
    intro x
    exact Prod.ext (DFunLike.congr_fun (P.idempotent b) x.1)
      (DFunLike.congr_fun (Q.idempotent b) x.2)

def trivial (W : Type v) [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] :
    FiniteProjectorBundle.{u,v} B where
  space := W
  projection _ := 1
  continuous_projection := continuous_const
  idempotent _ := one_mul _

def zeroBundle : FiniteProjectorBundle.{u,v} B := trivial (ULift.{v} (Fin 0 → ℂ))

namespace Iso

variable {P Q P' Q' : FiniteProjectorBundle.{u,v} B}

def directSum (f : Iso P Q) (g : Iso P' Q') :
    Iso (P.directSum P') (Q.directSum Q') where
  forward b := (f.forward b).prodMap (g.forward b)
  backward b := (f.backward b).prodMap (g.backward b)
  continuous_forward := continuous_clm_apply.mpr fun x =>
    (f.continuous_forward.clm_apply (continuous_const (y := x.1))).prodMk
      (g.continuous_forward.clm_apply (continuous_const (y := x.2)))
  continuous_backward := continuous_clm_apply.mpr fun x =>
    (f.continuous_backward.clm_apply (continuous_const (y := x.1))).prodMk
      (g.continuous_backward.clm_apply (continuous_const (y := x.2)))
  left_inv b := ContinuousLinearMap.ext fun x =>
    Prod.ext (DFunLike.congr_fun (f.left_inv b) x.1)
      (DFunLike.congr_fun (g.left_inv b) x.2)
  right_inv b := ContinuousLinearMap.ext fun x =>
    Prod.ext (DFunLike.congr_fun (f.right_inv b) x.1)
      (DFunLike.congr_fun (g.right_inv b) x.2)
  source_support b := ContinuousLinearMap.ext fun x =>
    Prod.ext (DFunLike.congr_fun (f.source_support b) x.1)
      (DFunLike.congr_fun (g.source_support b) x.2)
  target_support b := ContinuousLinearMap.ext fun x =>
    Prod.ext (DFunLike.congr_fun (f.target_support b) x.1)
      (DFunLike.congr_fun (g.target_support b) x.2)

/-- A constant ambient change of variables intertwining the projections
restricts to an isomorphism of their bundles. -/
def ofAmbientEquiv (e : P.space ≃L[ℂ] Q.space)
    (h : ∀ b x, e (P.projection b x) = Q.projection b (e x)) : Iso P Q where
  forward b := e.toContinuousLinearMap.comp (P.projection b)
  backward b := e.symm.toContinuousLinearMap.comp (Q.projection b)
  continuous_forward := continuous_const.clm_comp P.continuous_projection
  continuous_backward := continuous_const.clm_comp Q.continuous_projection
  left_inv b := by
    ext x
    change e.symm (Q.projection b (e (P.projection b x))) = P.projection b x
    rw [← h, e.symm_apply_apply]
    exact DFunLike.congr_fun (P.idempotent b) x
  right_inv b := by
    ext x
    change e (P.projection b (e.symm (Q.projection b x))) = Q.projection b x
    rw [h, e.apply_symm_apply]
    exact DFunLike.congr_fun (Q.idempotent b) x
  source_support b := by
    ext x
    exact congrArg e (DFunLike.congr_fun (P.idempotent b) x)
  target_support b := by
    ext x
    exact congrArg e.symm (DFunLike.congr_fun (Q.idempotent b) x)

end Iso

def classOf (P : FiniteProjectorBundle.{u,v} B) : IsoClass.{u,v} B := Quotient.mk' P

instance : Add (IsoClass.{u,v} B) := ⟨Quotient.map₂ directSum fun _ _ ⟨f⟩ _ _ ⟨g⟩ => ⟨f.directSum g⟩⟩

instance : Zero (IsoClass.{u,v} B) := ⟨classOf zeroBundle⟩

instance : AddCommMonoid (IsoClass.{u,v} B) where
  nsmul := nsmulRec
  add_zero := by
    intro x
    induction x using Quotient.inductionOn with | _ P =>
    exact Quotient.sound ⟨Iso.ofAmbientEquiv
      (ContinuousLinearEquiv.prodUnique ℂ P.space (ULift.{v} (Fin 0 → ℂ))) (fun _ _ => rfl)⟩
  zero_add := by
    intro x
    induction x using Quotient.inductionOn with | _ P =>
    exact Quotient.sound ⟨Iso.ofAmbientEquiv
      (ContinuousLinearEquiv.uniqueProd ℂ P.space (ULift.{v} (Fin 0 → ℂ))) (fun _ _ => rfl)⟩
  add_comm := by
    intro x y
    induction x using Quotient.inductionOn with | _ P =>
    induction y using Quotient.inductionOn with | _ Q =>
    exact Quotient.sound ⟨Iso.ofAmbientEquiv (ContinuousLinearEquiv.prodComm ℂ P.space Q.space)
      (fun _ _ => rfl)⟩
  add_assoc := by
    intro x y z
    induction x using Quotient.inductionOn with | _ P =>
    induction y using Quotient.inductionOn with | _ Q =>
    induction z using Quotient.inductionOn with | _ R =>
    exact Quotient.sound ⟨Iso.ofAmbientEquiv (ContinuousLinearEquiv.prodAssoc ℂ P.space Q.space R.space)
      (fun _ _ => rfl)⟩

theorem classOf_add (P Q : FiniteProjectorBundle.{u,v} B) :
    classOf P + classOf Q = classOf (P.directSum Q) := rfl

theorem classOf_eq_iff (P Q : FiniteProjectorBundle.{u,v} B) :
    classOf P = classOf Q ↔ Nonempty (Iso P Q) := Quotient.eq

end CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle

#print axioms CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle.classOf_add
#print axioms CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle.classOf_eq_iff
