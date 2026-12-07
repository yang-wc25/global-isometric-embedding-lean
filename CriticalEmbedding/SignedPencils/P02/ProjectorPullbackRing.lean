import CriticalEmbedding.SignedPencils.P02.ProjectorKRing
import CriticalEmbedding.SignedPencils.P02.BundleClosedExtension

/-!
# Pullback on the actual bundle K-ring

The pullback homomorphism is induced by composition of the actual projection
and isomorphism fields. It preserves the tensor multiplication constructed
on those same fields. This supplies the restriction maps used in the finite
closed-cover induction.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle

universe u v w z

variable {B : Type u} [TopologicalSpace B]
    {X : Type w} [TopologicalSpace X] {Z : Type z} [TopologicalSpace Z]

def classPullback (f : X → B) (hf : Continuous f) :
    IsoClass.{u,v} B →+ IsoClass.{w,v} X where
  toFun := Quotient.map (fun P => P.pullback f hf)
    (fun _ _ ⟨e⟩ => ⟨e.pullback f hf⟩)
  map_zero' := rfl
  map_add' a b := by
    induction a using Quotient.inductionOn with | _ P =>
    induction b using Quotient.inductionOn with | _ Q =>
    rfl

@[simp] theorem classPullback_classOf (f : X → B) (hf : Continuous f)
    (P : FiniteProjectorBundle.{u,v} B) :
    classPullback f hf (classOf P) = classOf (P.pullback f hf) := rfl

def kPullbackAdd (f : X → B) (hf : Continuous f) : KZero.{u,v} B →+ KZero.{w,v} X :=
  Algebra.GrothendieckAddGroup.lift
    (Algebra.GrothendieckAddGroup.of.comp (classPullback f hf))

@[simp] theorem kPullbackAdd_kClass (f : X → B) (hf : Continuous f)
    (P : FiniteProjectorBundle.{u,v} B) :
    kPullbackAdd f hf (kClass P) = kClass (P.pullback f hf) :=
  kLift_of _ (classOf P)

private theorem kPullbackAdd_mul (f : X → B) (hf : Continuous f)
    (x y : KZero.{u,v} B) :
    kPullbackAdd f hf (x*y) = kPullbackAdd f hf x * kPullbackAdd f hf y := by
  refine kZero_induction (P := fun w => kPullbackAdd f hf (w*y)=kPullbackAdd f hf w*kPullbackAdd f hf y)
    (fun a => ?_) (fun x₁ x₂ hx₁ hx₂ => ?_) x
  · induction a using Quotient.inductionOn with | _ P =>
    refine kZero_induction (P := fun w => kPullbackAdd f hf (kClass P*w)=kPullbackAdd f hf (kClass P)*kPullbackAdd f hf w)
      (fun b => ?_) (fun y₁ y₂ hy₁ hy₂ => ?_) y
    · induction b using Quotient.inductionOn with | _ Q =>
      change kPullbackAdd f hf (kClass P * kClass Q) =
        kPullbackAdd f hf (kClass P) * kPullbackAdd f hf (kClass Q)
      rw [← kClass_tensor, kPullbackAdd_kClass, kPullbackAdd_kClass,
        kPullbackAdd_kClass, ← kClass_tensor]
      rfl
    · simp only [mul_sub, map_sub, hy₁, hy₂]
  · simp only [sub_mul, map_sub, hx₁, hx₂]

/-- Restriction of actual bundles defines the usual unital K-ring map. -/
def kPullback (f : X → B) (hf : Continuous f) : KZero.{u,v} B →+* KZero.{w,v} X where
  __ := kPullbackAdd f hf
  map_one' := by
    change kPullbackAdd f hf (kClass (trivial (ULift.{v} ℂ))) = 1
    rw [kPullbackAdd_kClass, pullback_trivial, kClass_trivial_unit]
  map_mul' := kPullbackAdd_mul f hf

@[simp] theorem kPullback_kClass (f : X → B) (hf : Continuous f)
    (P : FiniteProjectorBundle.{u,v} B) :
    kPullback f hf (kClass P) = kClass (P.pullback f hf) := kPullbackAdd_kClass f hf P

def kRestrict (Y : Set B) : KZero.{u,v} B →+* KZero.{u,v} Y :=
  kPullback Subtype.val continuous_subtype_val

@[simp] theorem kRestrict_kClass (Y : Set B) (P : FiniteProjectorBundle.{u,v} B) :
    kRestrict Y (kClass P) = kClass (P.restrictTo Y) :=
  kPullback_kClass _ _ P

theorem kPullback_id : kPullback (id : B → B) continuous_id = RingHom.id (KZero.{u,v} B) := by
  apply RingHom.coe_addMonoidHom_injective
  apply kZero_hom_ext
  intro a
  induction a using Quotient.inductionOn with | _ P =>
  change kPullback id continuous_id (kClass P) = kClass P
  rw [kPullback_kClass]
  rfl

theorem kPullback_comp (f : X → B) (hf : Continuous f) (g : Z → X) (hg : Continuous g) :
    kPullback (f ∘ g) (hf.comp hg) = (kPullback g hg).comp (kPullback f hf) := by
  apply RingHom.coe_addMonoidHom_injective
  apply kZero_hom_ext
  intro a
  induction a using Quotient.inductionOn with | _ P =>
  change kPullback (f ∘ g) (hf.comp hg) (kClass P) =
    kPullback g hg (kPullback f hf (kClass P))
  rw [kPullback_kClass, kPullback_kClass, kPullback_kClass]
  rfl

/-- Every virtual bundle class is a difference of two actual projection
bundles, with no enlargement of the fiber universe. -/
theorem kZero_exists_bundle_difference (x : KZero.{u,v} B) :
    ∃ P Q : FiniteProjectorBundle.{u,v} B, x = kClass P - kClass Q := by
  obtain ⟨a,b,h⟩ := kZero_exists_difference x
  obtain ⟨P,hP⟩ := Quotient.exists_rep a
  obtain ⟨Q,hQ⟩ := Quotient.exists_rep b
  refine ⟨P,Q,?_⟩
  change classOf P=a at hP
  change classOf Q=b at hQ
  change x=Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b at h
  unfold kClass
  rwa [hP,hQ]

end CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle
