import CriticalEmbedding.Coefficients.OrientationRestrictionArrow
import CriticalEmbedding.Coefficients.SignedSubspaceChains

/-! A marked rectangle on a discriminant is a literal subspace of the
original pullback cover. Both directions of the homeomorphism preserve
the actual lifted orientation point. Under a slice the local cover map
is the restriction of the original global map. -/

noncomputable section
set_option autoImplicit false
namespace CriticalEmbedding.Coefficients.MarkedSliceProduct

open CategoryTheory Set IntegralOrientationCover
open scoped Classical Topology

variable {B I : Type} [TopologicalSpace B] {L : B → Type} [∀ b,AddCommGroup (L b)]
  (S : Atlas (ι := I) L) (i : I)
  {X Y : TopCat.{0}} (μ : C(X,B)) (ν : C(Y,B)) (h : X ⟶ Y) (eq : ∀ x,μ x=ν (h x))

abbrev Domain := TopCat.of {w : Atlas.PullbackTotal S μ // μ w.val.1∈S.domain i}

def base : Domain S i μ ⟶ X := TopCat.ofHom
  ⟨fun w => w.val.val.1,continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)⟩

def flipAt : Domain S i μ ⟶ Domain S i μ := TopCat.ofHom
  ⟨fun w => ⟨Atlas.pullbackNeg S μ w.val,w.property⟩,
    (((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
      (S.continuous_deck.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))).subtype_mk _).subtype_mk _⟩

theorem twice : flipAt S i μ ≫ flipAt S i μ=𝟙 _ :=
  TopCat.ext fun w => Subtype.ext (Atlas.pullback_deck_square S μ w.val)

theorem free (w : Domain S i μ) : flipAt S i μ w≠w :=
  fun hw => S.deck_free w.val.val.2 (congrArg (fun z : Domain S i μ => z.val.val.2) hw)

def sign : C(Domain S i μ,Sheet) := by
  let t := S.core.localTriv i
  let v : C(Domain S i μ,S.Total) := ⟨fun w => w.val.val.2,
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  have inside (w : Domain S i μ) : v w∈t.source := by
    apply t.mem_source.mpr
    change S.proj w.val.val.2∈S.domain i
    rw [← w.val.property]
    exact w.property
  exact ⟨fun w => (t (v w)).2,continuous_snd.comp (t.continuousOn.comp_continuous v.continuous inside)⟩

theorem anti (w : Domain S i μ) : sign S i μ (flipAt S i μ w)=flip (sign S i μ w) :=
  S.chart_deck i w.val.val.2

def lift : Domain S i μ ⟶ Domain S i ν := TopCat.ofHom
  ⟨fun w => ⟨⟨(h w.val.val.1,w.val.val.2),(eq _).symm.trans w.val.property⟩,(eq _) ▸ w.property⟩,
    ((((h.hom.continuous.comp (base S i μ).hom.continuous).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _)).subtype_mk _⟩

theorem lifted_deck : flipAt S i μ ≫ lift S i μ ν h eq=lift S i μ ν h eq ≫ flipAt S i ν := rfl

theorem lifted_sign (w : Domain S i μ) : sign S i ν (lift S i μ ν h eq w)=sign S i μ w := rfl


end CriticalEmbedding.Coefficients.MarkedSliceProduct

namespace CriticalEmbedding.Coefficients.MarkedRectangleRestrictions

open Set Function CategoryTheory IntegralOrientationCover MarkedSliceProduct SignedSingular
open scoped Classical Topology

variable {B I : Type} [TopologicalSpace B] {L : B → Type} [∀ b,AddCommGroup (L b)]
  (S : Atlas (ι := I) L) (i : I) {D A : Type} [TopologicalSpace D] [TopologicalSpace A]
  (U : Set D) (e : A ≃ₜ U) (μ : C(D,B)) (m : C(A,B)) (eq : ∀ a,m a=μ (e a).val)

def markedSet : Set (Atlas.PullbackTotal S μ) := {p | p.val.1∈U ∧ μ p.val.1∈S.domain i}
local notation "Dom" => Domain (X := TopCat.of A) S i m
local notation "Rng" => markedSet S i U μ

def fullFlip : TopCat.of (Atlas.PullbackTotal S μ) ⟶ TopCat.of (Atlas.PullbackTotal S μ) :=
  TopCat.ofHom ⟨Atlas.pullbackNeg S μ,
    (continuous_fst.comp continuous_subtype_val |>.prodMk (S.continuous_deck.comp
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

theorem fullFlip_squared (p : Atlas.PullbackTotal S μ) : fullFlip S μ (fullFlip S μ p)=p :=
  Atlas.pullback_deck_square S μ p

theorem fullFlip_free (p : Atlas.PullbackTotal S μ) : fullFlip S μ p≠p := fun h =>
  S.deck_free p.val.2 (congrArg (fun q : Atlas.PullbackTotal S μ => q.val.2) h)

theorem invariant : SignedExcision.Invariant (fullFlip S μ) Rng := fun _ => Iff.rfl

def inCover (z : Dom) : Atlas.PullbackTotal S μ :=
  ⟨((e z.val.val.1).val,z.val.val.2),(eq _).symm.trans z.val.property⟩

theorem continuous_inCover : Continuous (inCover S i U e μ m eq) := by
  let h : C(Dom,A) := (base (X := TopCat.of A) S i m).hom
  have left : Continuous (fun z : Dom => (e (h z)).val) :=
    continuous_subtype_val.comp (e.continuous.comp h.continuous)
  exact (left.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _

private def fromFull (w : Rng) : Dom := by
  let t : U := ⟨w.val.val.1,w.property.1⟩
  let q := e.symm t
  have read : m q=μ w.val.val.1 := (eq q).trans
    (congrArg (fun v : U => μ v.val) (e.apply_symm_apply t))
  exact ⟨⟨(q,w.val.val.2),read.trans w.val.property⟩,(congrArg (fun a : B => a ∈ S.domain i) read).mpr w.property.2⟩

def toFull : Dom ≃ₜ Rng where
  toFun z := ⟨inCover S i U e μ m eq z,(e z.val.val.1).property,(congrArg (fun a : B => a ∈ S.domain i) (eq z.val.val.1)).mp z.property⟩
  invFun := fromFull S i U e μ m eq
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext (e.symm_apply_apply _) rfl))
  right_inv w := by
    let t : U := ⟨w.val.val.1, w.property.1⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change (e (e.symm t)).val = t.val
      exact congrArg (fun u : U => u.val) (e.apply_symm_apply t)
    · rfl
  continuous_toFun := (continuous_inCover S i U e μ m eq).subtype_mk _
  continuous_invFun := by
    let u : C(Rng,U) := ⟨fun w => ⟨w.val.val.1,w.property.1⟩,
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
    have cq : Continuous (fun w : Rng => e.symm (u w)) := e.symm.continuous.comp u.continuous
    exact ((cq.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _).subtype_mk _

local notation "E" => toFull S i U e μ m eq
local notation "deck₀" => SignedSubspaceChains.deck (fullFlip S μ) Rng (invariant S i U μ)

theorem same_orientation (w : Dom) : (E w).val.val.2=w.val.val.2 := rfl

theorem deck_square (w : Dom) : E (flipAt (X := TopCat.of A) S i m w)=deck₀ (E w) := rfl

def globalSign : C(Rng,Sheet) :=
  (sign (X := TopCat.of A) S i m).comp ⟨(E).symm,(E).symm.continuous⟩

theorem reads_sign (w : Dom) : globalSign S i U e μ m eq (E w)=sign (X := TopCat.of A) S i m w :=
  congrArg (sign (X := TopCat.of A) S i m) ((E).symm_apply_apply w)

section Bad

variable {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] (A₀ : Set Z) (B₀ : Set W)
  (U₀ : Set Z) (V₀ : Set W) (b : U₀ ≃ₜ V₀) («matches» : ∀ z : U₀,z.val∈A₀ ↔ (b z).val∈B₀)

/-- Interchange the two subtype restrictions after applying the
actual parameter homeomorphism on a rectangle. -/
def badCoordinates : {z : U₀ // z.val∉A₀} ≃ₜ {w : (B₀ᶜ : Set W) // w.val∈V₀} where
  toFun z := ⟨⟨(b z.val).val,fun good => z.property ((«matches» z.val).mpr good)⟩,(b z.val).property⟩
  invFun w := by
    let v : V₀ := ⟨w.val.val,w.property⟩
    refine ⟨b.symm v, ?_⟩
    intro ha
    have hb := («matches» (b.symm v)).mp ha
    rw [b.apply_symm_apply] at hb
    exact w.val.property hb
  left_inv z := Subtype.ext (b.symm_apply_apply z.val)
  right_inv w := Subtype.ext (Subtype.ext (congrArg (fun z : V₀ => z.val) (b.apply_symm_apply ⟨w.val.val,w.property⟩)))
  continuous_toFun := (((continuous_subtype_val.comp b.continuous).comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := by
    let v : C({w : (B₀ᶜ : Set W) // w.val∈V₀},V₀) :=
      ⟨fun w => ⟨w.val.val,w.property⟩,(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    exact (b.symm.continuous.comp v.continuous).subtype_mk _

end Bad

section Map

variable {D' A' : Type} [TopologicalSpace D'] [TopologicalSpace A']
  (V : Set D') (l : A' ≃ₜ V) (ν : C(D',B)) (n : C(A',B)) (nl : ∀ v,n v=ν (l v).val)
  (j : C(D,D')) (overMark : ∀ v,μ v=ν (j v)) (h : C(A,A'))
  (overPatch : ∀ v,j (e v).val=(l (h v)).val)

include eq nl overMark overPatch in
private theorem root_same (a : A) : m a=n (h a) :=
  (eq a).trans ((overMark _).trans ((congrArg ν (overPatch a)).trans (nl _).symm))

local notation "loc" => lift (X := TopCat.of A) (Y := TopCat.of A') S i m n (TopCat.ofHom h) (root_same U e μ m eq V l ν n nl j overMark h overPatch)

def globalLift : C(Atlas.PullbackTotal S μ,Atlas.PullbackTotal S ν) :=
  ⟨fun w => ⟨(j w.val.1,w.val.2),(overMark _).symm.trans w.property⟩,
    ((j.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

local notation "Φ" => globalLift S μ ν j overMark

theorem globalLift_deck (w : Atlas.PullbackTotal S μ) : Φ (fullFlip S μ w)=fullFlip S ν (Φ w) := rfl

include e l h overPatch in
theorem into (w : Rng) : Φ w.val∈markedSet S i V ν := by
  let v : U := ⟨w.val.val.1,w.property.1⟩
  have back : (e (e.symm v)).val=w.val.val.1 := congrArg Subtype.val (e.apply_symm_apply v)
  have val : j w.val.val.1=(l (h (e.symm v))).val := (congrArg j back).symm.trans (overPatch _)
  exact ⟨(congrArg (fun y : D' => y ∈ V) val).mpr (l (h (e.symm v))).property,
    (congrArg (fun y : B => y ∈ S.domain i) (overMark w.val.val.1)).mp w.property.2⟩

def onRestriction : C(Rng,markedSet S i V ν) :=
  ⟨fun w => ⟨Φ w.val,into S i U e μ V l ν j overMark h overPatch w⟩,
    ((Φ).continuous.comp continuous_subtype_val).subtype_mk _⟩

local notation "ψ" => onRestriction S i U e μ V l ν j overMark h overPatch

theorem global_square (w : Dom) :
    ψ (E w)=toFull S i V l ν n nl (loc w) := by
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (overPatch w.val.val.1) rfl

end Map
end CriticalEmbedding.Coefficients.MarkedRectangleRestrictions

