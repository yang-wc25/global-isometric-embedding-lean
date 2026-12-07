import CriticalEmbedding.SignedPencils.P02.ProjectorTensorLaws

/-!
# The ring of actual finite projection bundle classes

Multiplication is the unique biadditive extension of the actual tensor
product. The construction retains the additive Grothendieck group already
used in the stable trivialization theorem. Its unit is the actual trivial
complex line. In particular the ring laws introduce no geometric hypotheses.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle

universe u v w

variable {B : Type u} [TopologicalSpace B]

private abbrev includeClass : IsoClass.{u,v} B →+ KZero.{u,v} B :=
  Algebra.GrothendieckAddGroup.of

section UniversalProperty

variable {G : Type w} [AddCommGroup G]

/-- The universal extension agrees with its original homomorphism on every
actual bundle class. -/
theorem kLift_of (f : IsoClass.{u,v} B →+ G) (a : IsoClass.{u,v} B) :
    Algebra.GrothendieckAddGroup.lift f (includeClass a) = f a :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply f) a

/-- Additive maps out of these bundle classes are determined on actual
bundles, before formal differences are taken. -/
theorem kZero_hom_ext {f g : KZero.{u,v} B →+ G}
    (h : ∀ a, f (includeClass a) = g (includeClass a)) : f = g := by
  apply Algebra.GrothendieckAddGroup.lift.symm.injective
  change f.comp includeClass = g.comp includeClass
  ext a
  exact h a

end UniversalProperty

theorem kZero_exists_difference (x : KZero.{u,v} B) :
    ∃ a b : IsoClass.{u,v} B, x = includeClass a - includeClass b := by
  have hid : Algebra.GrothendieckAddGroup.lift includeClass =
      AddMonoidHom.id (KZero.{u,v} B) := by
    apply kZero_hom_ext
    intro a
    exact kLift_of includeClass a
  have h := Algebra.GrothendieckAddGroup.lift_apply includeClass x
  rw [hid] at h
  exact ⟨_, _, h⟩

/-- Induction by actual bundle classes and subtraction. -/
theorem kZero_induction {P : KZero.{u,v} B → Prop}
    (hclass : ∀ a, P (includeClass a))
    (hsub : ∀ x y, P x → P y → P (x-y)) (x : KZero.{u,v} B) : P x := by
  obtain ⟨a,b,rfl⟩ := kZero_exists_difference x
  exact hsub _ _ (hclass a) (hclass b)

private def tensorClassHom (a : IsoClass.{u,v} B) :
    IsoClass.{u,v} B →+ KZero.{u,v} B where
  toFun b := includeClass (tensorClass a b)
  map_zero' := by simp
  map_add' b c := by rw [tensorClass_add_right, map_add]

private def tensorLeftHom : IsoClass.{u,v} B →+ (KZero.{u,v} B →+ KZero.{u,v} B) where
  toFun a := Algebra.GrothendieckAddGroup.lift (tensorClassHom a)
  map_zero' := by
    apply kZero_hom_ext
    intro b
    rw [kLift_of]
    simp [tensorClassHom]
  map_add' a b := by
    apply kZero_hom_ext
    intro c
    simp only [AddMonoidHom.add_apply, kLift_of]
    change includeClass (tensorClass (a+b) c) =
      includeClass (tensorClass a c) + includeClass (tensorClass b c)
    rw [tensorClass_add_left, map_add]

/-- The two applications of the group completion universal property give
the actual tensor product on virtual bundle classes. -/
def kMulHom : KZero.{u,v} B →+ (KZero.{u,v} B →+ KZero.{u,v} B) :=
  Algebra.GrothendieckAddGroup.lift tensorLeftHom

def kMul (x y : KZero.{u,v} B) : KZero.{u,v} B := kMulHom x y

@[simp] theorem kMul_of (a b : IsoClass.{u,v} B) :
    kMul (includeClass a) (includeClass b) = includeClass (tensorClass a b) := by
  change Algebra.GrothendieckAddGroup.lift tensorLeftHom
    (includeClass a) (includeClass b) = _
  rw [kLift_of]
  change Algebra.GrothendieckAddGroup.lift (tensorClassHom a) (includeClass b) = _
  rw [kLift_of]
  rfl

theorem kMul_add_left (x y z : KZero.{u,v} B) :
    kMul (x+y) z = kMul x z + kMul y z := by
  change kMulHom (x+y) z = _
  rw [map_add]
  rfl

theorem kMul_add_right (x y z : KZero.{u,v} B) :
    kMul x (y+z) = kMul x y + kMul x z := map_add (kMulHom x) y z

theorem kMul_sub_left (x y z : KZero.{u,v} B) :
    kMul (x-y) z = kMul x z - kMul y z := by
  change kMulHom (x-y) z = _
  rw [map_sub]
  rfl

theorem kMul_sub_right (x y z : KZero.{u,v} B) :
    kMul x (y-z) = kMul x y - kMul x z := map_sub (kMulHom x) y z

theorem kMul_comm (x y : KZero.{u,v} B) : kMul x y = kMul y x := by
  refine kZero_induction (P := fun w => kMul w y = kMul y w) (fun a => ?_) (fun x₁ x₂ hx₁ hx₂ => ?_) x
  · refine kZero_induction (P := fun w => kMul (includeClass a) w = kMul w (includeClass a)) (fun b => ?_) (fun y₁ y₂ hy₁ hy₂ => ?_) y
    · simp only [kMul_of, tensorClass_comm]
    · simp only [kMul_sub_left, kMul_sub_right, hy₁, hy₂]
  · simp only [kMul_sub_left, kMul_sub_right, hx₁, hx₂]

theorem kMul_assoc (x y z : KZero.{u,v} B) :
    kMul (kMul x y) z = kMul x (kMul y z) := by
  refine kZero_induction (P := fun w => kMul (kMul w y) z = kMul w (kMul y z)) (fun a => ?_) (fun x₁ x₂ hx₁ hx₂ => ?_) x
  · refine kZero_induction (P := fun w => kMul (kMul (includeClass a) w) z = kMul (includeClass a) (kMul w z)) (fun b => ?_) (fun y₁ y₂ hy₁ hy₂ => ?_) y
    · refine kZero_induction (P := fun w => kMul (kMul (includeClass a) (includeClass b)) w =
        kMul (includeClass a) (kMul (includeClass b) w)) (fun c => ?_) (fun z₁ z₂ hz₁ hz₂ => ?_) z
      · simp only [kMul_of, tensorClass_assoc]
      · simp only [kMul_sub_right, hz₁, hz₂]
    · simp only [kMul_sub_left, kMul_sub_right, hy₁, hy₂]
  · simp only [kMul_sub_left, hx₁, hx₂]

theorem kMul_unit_left (x : KZero.{u,v} B) :
    kMul (includeClass (classOf tensorUnit)) x = x := by
  refine kZero_induction (P := fun w => kMul (includeClass (classOf tensorUnit)) w = w)
    (fun a => ?_) (fun x y hx hy => ?_) x
  · simp only [kMul_of, tensorClass_unit_left]
  · simp only [kMul_sub_right, hx, hy]

/-- The ring instance preserves the original additive Grothendieck group;
all multiplicative laws are inherited from proved actual tensor isomorphisms. -/
instance : CommRing (KZero.{u,v} B) :=
  { (inferInstance : AddCommGroup (KZero.{u,v} B)) with
    mul := kMul
    one := includeClass (classOf tensorUnit)
    mul_assoc := kMul_assoc
    mul_comm := kMul_comm
    one_mul := kMul_unit_left
    mul_one x := (kMul_comm _ _).trans (kMul_unit_left x)
    left_distrib := kMul_add_right
    right_distrib := kMul_add_left
    zero_mul x := by
      change kMulHom 0 x = 0
      rw [map_zero]
      rfl
    mul_zero x := map_zero (kMulHom x) }

@[simp] theorem kClass_tensor (P Q : FiniteProjectorBundle.{u,v} B) :
    kClass (P.tensor Q) = kClass P * kClass Q :=
  (kMul_of (classOf P) (classOf Q)).symm

@[simp] theorem kClass_trivial_unit :
    kClass (trivial (ULift.{v} ℂ) : FiniteProjectorBundle.{u,v} B) = 1 := rfl

@[simp] theorem kClass_zeroBundle :
    kClass (zeroBundle : FiniteProjectorBundle.{u,v} B) = 0 :=
  map_zero includeClass

theorem kClass_iso {P Q : FiniteProjectorBundle.{u,v} B} (f : Iso P Q) :
    kClass P = kClass Q :=
  congrArg includeClass (Quotient.sound ⟨f⟩)

@[simp] theorem kClass_trivial_complex :
    kClass (trivial ℂ : FiniteProjectorBundle.{u,0} B) = 1 := by
  have e : Iso (trivial (ULift.{0} ℂ) : FiniteProjectorBundle.{u,0} B)
      (trivial ℂ) := Iso.ofAmbientEquiv (ULift.moduleEquiv : ULift.{0} ℂ ≃ₗ[ℂ] ℂ).toContinuousLinearEquiv
        (fun _ _ => rfl)
  rw [← kClass_iso e, kClass_trivial_unit]

end CriticalEmbedding.SignedPencils.P02.FiniteProjectorBundle
