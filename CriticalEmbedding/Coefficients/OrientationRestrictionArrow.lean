import CriticalEmbedding.Coefficients.OrientationTotalPullback
import CriticalEmbedding.Coefficients.SignedChainComplex

/-! Restricting an integral generator cover along a map of bases that
induces isomorphisms on the actual local groups. The continuous map of
total spaces realizes exactly those homomorphisms on generators. -/

noncomputable section
set_option autoImplicit false
namespace CriticalEmbedding.Coefficients.IntegralOrientationCover.Atlas

open Set Filter
open scoped Classical Topology

variable {X B I : Type*} [TopologicalSpace X] [TopologicalSpace B]
  {L : X → Type*} [∀ x,AddCommGroup (L x)] {N : B → Type*} [∀ x,AddCommGroup (N x)]
  (T : Atlas (ι := I) L) (f : B → X) (cf : Continuous f) (g : ∀ x,N x ≃+ L (f x))

def restricted : Atlas (ι := I) N where
  domain i := f ⁻¹' T.domain i
  opens i := (T.opens i).preimage cf
  atPoint b := T.atPoint (f b)
  contains b := T.contains _
  read i b := (g b).trans (T.read i (f b))
  overlap := by
    intro i j x hx
    obtain ⟨U,op,center,stable⟩ := T.overlap i j (f x) hx
    refine ⟨f ⁻¹' U,op.preimage cf,center,?_⟩
    intro y hy hdom
    apply AddEquiv.ext
    intro z
    change T.read j (f y) (g y ((g y).symm ((T.read i (f y)).symm z)))=
      T.read j (f x) (g x ((g x).symm ((T.read i (f x)).symm z)))
    rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
    exact congrArg (fun e : ℤ ≃+ ℤ => e z) (stable (f y) hy hdom)

local notation "U" => restricted T f cf g
local notation "R" => T.pulled f cf

theorem restricted_compatible : Compatible U R g := by
  intro x
  let i := T.atPoint (f x)
  refine ⟨i,i,T.contains _,T.contains _,?_⟩
  have ident (y : B) : comparisonRead U R g i i y=AddEquiv.refl ℤ := by
    apply AddEquiv.ext
    intro z
    change T.read i (f y) (g y ((g y).symm ((T.read i (f y)).symm z)))=z
    rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  exact Eventually.of_forall (fun y => (ident y).trans (ident x).symm)

def restrictedEquiv : (U).Total ≃ₜ PullbackTotal T f :=
  (comparisonHomeomorph U R g (restricted_compatible T f cf g)).trans (pullbackHomeomorph T f cf)

def restrictionLift : C((U).Total,T.Total) :=
  ⟨fun u => (restrictedEquiv T f cf g u).val.2,
    (continuous_snd.comp continuous_subtype_val).comp (restrictedEquiv T f cf g).continuous⟩

theorem restriction_base (a : (U).Total) : T.proj (restrictionLift T f cf g a)=f ((U).proj a) := rfl

theorem restrictedEquiv_base (a : (U).Total) : (restrictedEquiv T f cf g a).val.1=(U).proj a := rfl

theorem restriction_primitive (a : (U).Total) :
    (T.primitive (restrictionLift T f cf g a)).val=g ((U).proj a) ((U).primitive a).val :=
  comparison_sheet U R g a

theorem restrictedEquiv_deck (a : (U).Total) :
    restrictedEquiv T f cf g ((U).deck a)=pullbackNeg T f (restrictedEquiv T f cf g a) := by
  change pullbackHomeomorph T f cf (comparison U R g ((U).deck a))=_
  rw [comparison_deck]
  rfl

theorem restriction_deck (a : (U).Total) : restrictionLift T f cf g ((U).deck a)=T.deck (restrictionLift T f cf g a) :=
  congrArg (fun b : PullbackTotal T f => b.val.2) (restrictedEquiv_deck T f cf g a)

section Reindex

variable {Y : Type*} [TopologicalSpace Y] (r : B → X) (s : Y → X)
  (d : B ≃ₜ Y) (same : ∀ a,r a=s (d a))

/-- A homeomorphism of two incidence bases over exactly the same mark
preserves the orientation-cover coordinate unchanged. -/
def reindexBase : PullbackTotal T r ≃ₜ PullbackTotal T s where
  toFun a := ⟨(d a.val.1,a.val.2),(same _).symm.trans a.property⟩
  invFun a := ⟨(d.symm a.val.1,a.val.2),((same _).trans (congrArg s (d.apply_symm_apply _))).trans a.property⟩
  left_inv a := Subtype.ext (Prod.ext (d.symm_apply_apply _) rfl)
  right_inv a := Subtype.ext (Prod.ext (d.apply_symm_apply _) rfl)
  continuous_toFun := ((d.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((d.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _

theorem reindex_deck (a : PullbackTotal T r) :
    reindexBase T r s d same (pullbackNeg T r a)=pullbackNeg T s (reindexBase T r s d same a) := rfl

end Reindex

section Pullback

variable {Y A : Type*} [TopologicalSpace Y] [TopologicalSpace A] {G : Y → Type*} [∀ y,AddCommGroup (G y)]
  (P : Atlas (ι := A) G) (μ : X → Y)
  (e : PullbackTotal P μ ≃ₜ T.Total) (proj : ∀ a,T.proj (e a)=a.val.1)
  (deck : ∀ a,e (pullbackNeg P μ a)=T.deck (e a))

local notation "SM" => PullbackTotal P (μ ∘ f)
local notation "LG" => PullbackTotal P μ

def markInclusion : C(SM,LG) :=
  ⟨fun a => ⟨(f a.val.1,a.val.2),a.property⟩,
    (((cf.comp (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

private def composeTo (a : SM) : PullbackTotal T f :=
  ⟨(a.val.1,e (markInclusion f cf P μ a)),(proj (markInclusion f cf P μ a)).symm⟩

private def composeFrom (a : PullbackTotal T f) : SM :=
  let v := e.symm a.val.2
  let base : v.val.1=f a.val.1 :=
    (proj v).symm.trans ((congrArg T.proj (e.apply_symm_apply a.val.2)).trans a.property.symm)
  ⟨(a.val.1,v.val.2),(congrArg μ base.symm).trans v.property⟩

local notation "toP" => composeTo T f cf P μ e proj
local notation "fromP" => composeFrom T f P μ e proj

private theorem compose_left (a : SM) : fromP (toP a)=a :=
  Subtype.ext (Prod.ext rfl (congrArg (fun v : LG => v.val.2) (e.symm_apply_apply (markInclusion f cf P μ a))))

private theorem compose_right (a : PullbackTotal T f) : toP (fromP a)=a := by
  have base : f a.val.1=(e.symm a.val.2).val.1 :=
    a.property.trans ((congrArg T.proj (e.apply_symm_apply a.val.2)).symm.trans (proj (e.symm a.val.2)))
  have inv : markInclusion f cf P μ (fromP a)=e.symm a.val.2 := Subtype.ext (Prod.ext base rfl)
  exact Subtype.ext (Prod.ext rfl ((congrArg e inv).trans (e.apply_symm_apply a.val.2)))

/-- Reassociation of the two actual fiber products. Both directions
preserve the original orientation point. -/
def composePullback : SM ≃ₜ PullbackTotal T f :=
  { toFun := toP
    invFun := fromP
    left_inv := compose_left T f cf P μ e proj
    right_inv := compose_right T f cf P μ e proj
    continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
      (e.continuous.comp (markInclusion f cf P μ).continuous)).subtype_mk _
    continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).comp (e.symm.continuous.comp
        (continuous_snd.comp continuous_subtype_val)))).subtype_mk _ }

def littleEquiv : SM ≃ₜ (U).Total :=
  (composePullback T f cf P μ e proj).trans (restrictedEquiv T f cf g).symm

theorem little_square (a : SM) :
    restrictionLift T f cf g (littleEquiv T f cf g P μ e proj a)=e (markInclusion f cf P μ a) :=
  congrArg (fun v : PullbackTotal T f => v.val.2) ((restrictedEquiv T f cf g).apply_symm_apply _)

include deck in
theorem little_deck (a : SM) :
    littleEquiv T f cf g P μ e proj (pullbackNeg P (μ ∘ f) a)=(U).deck (littleEquiv T f cf g P μ e proj a) := by
  apply (restrictedEquiv T f cf g).injective
  rw [restrictedEquiv_deck]
  change restrictedEquiv T f cf g ((restrictedEquiv T f cf g).symm _) =
    pullbackNeg T f (restrictedEquiv T f cf g ((restrictedEquiv T f cf g).symm _))
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
  exact Subtype.ext (Prod.ext rfl (deck (markInclusion f cf P μ a)))

end Pullback

end CriticalEmbedding.Coefficients.IntegralOrientationCover.Atlas
