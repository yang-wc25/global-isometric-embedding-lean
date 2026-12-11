import CriticalEmbedding.Coefficients.NormalThomCoverCone
import CriticalEmbedding.Coefficients.NormalGermChainCarriers
import CriticalEmbedding.Coefficients.OrientationTotalPullback

/-! The two local Thom operators on different base spaces, evaluated
on their true marked covers. Along a slice the map of marked lifts
retains the cover point. Every face filling takes place in the one
prescribed target normal rectangle. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace CriticalEmbedding.Coefficients.MarkedSliceProduct

open CategoryTheory Set Function Filter SignedSingular NormalChains IntegralOrientationCover
  OriginalNormalProductComparison NormalGermChainCarriers SignedNormalChainComparison
  NormalHomologyCostalk ResidualHomologyPatch CostalkMapGerms LocalRelativeHomology
  FlagStarRows.ClosedIncidence SingularSubdivision.Realization
open scoped Classical Topology

variable {B I : Type} [TopologicalSpace B] {L : B → Type} [∀ b,AddCommGroup (L b)]
  (S : Atlas (ι := I) L) (i : I)
  {X Y : TopCat.{0}} (μ : C(X,B)) (ν : C(Y,B)) (h : X ⟶ Y) (eq : ∀ x,μ x=ν (h x))

abbrev Domain := TopCat.of {w : Atlas.PullbackTotal S μ // μ w.val.1∈S.domain i}

def base : Domain S i μ ⟶ X := TopCat.ofHom
  ⟨fun w => w.val.val.1,continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)⟩

def flipAt : Domain S i μ ⟶ Domain S i μ := TopCat.ofHom
  ⟨fun w => ⟨Atlas.pullbackNeg S μ w.val,w.property⟩,by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_fst.comp' (continuous_subtype_val.comp' continuous_subtype_val)).prodMk
      (S.continuous_deck.comp' (continuous_snd.comp' (continuous_subtype_val.comp' continuous_subtype_val)))⟩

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
  ⟨fun w => ⟨⟨(h w.val.val.1,w.val.val.2),(eq _).symm.trans w.val.property⟩,
    (show ν (h w.val.val.1) ∈ S.domain i from (eq w.val.val.1) ▸ w.property)⟩,by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (h.hom.continuous.comp' (base S i μ).hom.continuous).prodMk
      (continuous_snd.comp' (continuous_subtype_val.comp' continuous_subtype_val))⟩

theorem lifted_deck : flipAt S i μ ≫ lift S i μ ν h eq=lift S i μ ν h eq ≫ flipAt S i ν := rfl

theorem lifted_sign (w : Domain S i μ) : sign S i ν (lift S i μ ν h eq w)=sign S i μ w := rfl

section Rectangles

variable {P Q E F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {A : P → E} {D : Q → F} {a : P} {b : Q} {O : Set P} {O' : Set Q}
  (H : ResidualCoordinates A a O) (J : ResidualCoordinates D b O') {U : Set P} {V : Set Q}
  (good : ∀ x∈H.chart.source,x∈U ↔ (H.chart x).2≠0)
  (other : ∀ x∈J.chart.source,x∈V ↔ (J.chart x).2≠0)
  (f : Germ U V a b) (target : RadiusPair J) (N : Neighborhood a)

local notation "src" => carrier H J f target N
local notation "srcBox" => (neighborhood H src).val
local notation "tarBox" => (neighborhood J target).val
local notation "Ds" => TopCat.of {v : srcBox // v.val∉U}
local notation "Dt" => TopCat.of {v : tarBox // v.val∉V}

variable (reflects : ∀ x∈(neighborhood H (carrier H J f target N)).val,x∉U → f.f x∉V)

def locusArrow : Ds ⟶ Dt := by
  let g := f.subsetMap (fun _ h => (carrier_bounds H J f target N h).2.1)
    (show MapsTo f.f srcBox tarBox from fun _ h => (carrier_bounds H J f target N h).2.2)
  exact TopCat.ofHom ⟨fun x => ⟨g x.val,reflects x.val.val x.val.property x.property⟩,
    (g.continuous.comp continuous_subtype_val).subtype_mk
      (fun x : Ds => reflects x.val.val x.val.property x.property)⟩

variable (mark : C(TopCat.of {v : (neighborhood J target).val // v.val∉V},B)) (c : ℕ) (pos : 0<c)
  (dim : Module.finrank ℝ E=c) (dim' : Module.finrank ℝ F=c)

local notation "fD" => locusArrow H J f target N reflects
local notation "srcM" => mark.comp (fD).hom
local notation "srcτ" => flipAt S i srcM
local notation "tarτ" => flipAt S i mark
local notation "Φ" => lift S i srcM mark fD (fun _ => rfl)
local notation "cΦ" => lifted_deck S i srcM mark fD (fun _ => rfl)

def tangentProjection (j : RadiusPair J) :
    TopCat.of {v : (neighborhood J j).val // v.val∉V} ⟶ TopCat.of (Base (F := D) (a := b) j.s) :=
  let e := productCoordinates J j.s j.r j.box
  TopCat.ofHom ⟨fun x => (e x.val).1, continuous_fst.comp (e.continuous.comp continuous_subtype_val)⟩

local notation "π₁" => base S i srcM ≫ tangentProjection (V := U) H src
local notation "π₂" => base S i mark ≫ tangentProjection (V := V) J target
local notation:max "sOp" ξ:arg => fromClass H good srcτ (sign S i srcM) (anti S i srcM) c pos dim src π₁ (fun _ => rfl) ξ
local notation:max "tOp" ξ:arg => fromClass J other tarτ (sign S i mark) (anti S i mark) c pos dim' target π₂ (fun _ => rfl) ξ

/-- The horizontal map is a genuine map of the two domains of signed
simplices. In each degree the two orders of applying the Thom product
are chain-homotopic in the chosen target rectangle. -/
def compare_arrows (ξ : costalk U a c) :
    Comparison (move (actualMap H J f target N) (sOp ξ)) (NormalThomCoverCone.pull Φ cΦ (tOp (f.push c ξ))) := by
  apply on_rectangle J V other c pos dim' target.s target.r target.hs target.hr target.box
    (twice S i srcM) (free S i srcM)
  intro σ
  apply congrArg (fullIso J V other target.s target.r target.hs target.hr target.box c).hom
  rw [move_vertex,NormalThomCoverCone.pull_vertex,vertex,vertex,map_zsmul,actualMap_on_class]
  unfold LocalSignedNormalProduct.weight
  rw [post_map]
  rfl

def compare_chosen_arrows (ξ : costalk U a c) (ζ : costalk V b c) (same : f.push c ξ=ζ) :
    Comparison (move (actualMap H J f target N) (sOp ξ)) (NormalThomCoverCone.pull Φ cΦ (tOp ζ)) := by
  subst ζ
  exact compare_arrows S i H J good other f target N reflects mark c pos dim dim' ξ

end Rectangles

section Ambient

open NormalCycleTruncation
variable {X Y : TopCat.{0}} {τ : X ⟶ X} {υ : Y ⟶ Y} {c : ℕ} {P Q R T : TopPair.{0}}
  (Φ : X ⟶ Y) (equiv : τ ≫ Φ=Φ ≫ υ) (j : P ⟶ Q) (s : P ⟶ R) (l : Q ⟶ T)
  (F : R ⟶ T) (square : j ≫ l=s ≫ F) (A : Operator τ c P) (D : Operator υ c Q)

/-- The comparison is a homotopy on the relative chain complex of
the original ambient pair, with its original morphism. -/
def ambient_square (H : Comparison (move j A) (NormalThomCoverCone.pull Φ equiv D)) :
    _root_.Homotopy ((chainMap A ≫ pairMap s) ≫ pairMap F)
      (SignedChainComplex.mapComplex τ υ Φ equiv ≫ (chainMap D ≫ pairMap l)) := by
  have left : chainMap (move l (move j A))=(chainMap A ≫ pairMap s) ≫ pairMap F := by
    rw [move_chainMap,move_chainMap,Category.assoc,← pairMap_comp,square,pairMap_comp,Category.assoc]
  have right : chainMap (move l (NormalThomCoverCone.pull Φ equiv D))=
      SignedChainComplex.mapComplex τ υ Φ equiv ≫ (chainMap D ≫ pairMap l) := by
    rw [move_chainMap,NormalThomCoverCone.pull_chainMap,Category.assoc]
  rw [← left,← right]
  exact chainHomotopy (NormalThomCoverCone.pushComparison l H)

end Ambient

end CriticalEmbedding.Coefficients.MarkedSliceProduct
