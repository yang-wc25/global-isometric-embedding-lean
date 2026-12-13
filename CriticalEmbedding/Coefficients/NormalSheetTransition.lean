import CriticalEmbedding.Coefficients.NormalGermChainCarriers
import CriticalEmbedding.Coefficients.SignedNormalSimplexChains
import CriticalEmbedding.Coefficients.OrientationCoverNaturality

/-! Signed chains on the actual common domain of two orientation
charts. The sign is computed from the transition of their integral
readings at the center. On the resulting open domain the original
primitive, evaluated in either chart, gives exactly the same marked
element with its chosen weight. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

namespace CriticalEmbedding.Coefficients.NormalSheetTransition

open Set Function Filter CategoryTheory
open IntegralOrientationCover SignedNormalCharts NormalHomologyCostalk CostalkMapGerms
open ResidualHomologyPatch LocalRelativeHomology OriginalNormalProductComparison
open SignedNormalChainComparison NormalGermChainCarriers FlagStarRows.ClosedIncidence
open scoped Classical Topology

variable {B : Type} [TopologicalSpace B] {I : Type} {L : B → Type} [∀ b,AddCommGroup (L b)]
  (A : Atlas (ι := I) L) (i j : I) (b : B) (onBoth : b∈A.domain i∩A.domain j)

/-- The open set selected by the coordinate transition at the prescribed
base point; both mark charts are defined throughout it. -/
def window : Set B := (A.overlap i j b onBoth).choose ∩ (A.domain i∩A.domain j)

theorem window_open : IsOpen (window A i j b onBoth) :=
  (A.overlap i j b onBoth).choose_spec.1.inter ((A.opens i).inter (A.opens j))

theorem window_center : b∈window A i j b onBoth := ⟨(A.overlap i j b onBoth).choose_spec.2.1,onBoth⟩

theorem stable (t : B) (inside : t∈window A i j b onBoth) :
    (A.read i t).symm.trans (A.read j t)=(A.read i b).symm.trans (A.read j b) :=
  (A.overlap i j b onBoth).choose_spec.2.2 t inside.1 inside.2

variable {C : TopCat.{0}} (mark : C(C,B))
local notation "W" => window A i j b onBoth

abbrev BaseOn := TopCat.of (mark ⁻¹' W)

def marked : C(BaseOn A i j b onBoth mark,B) :=
  mark.comp ⟨Subtype.val,continuous_subtype_val⟩

local notation "K" => BaseOn A i j b onBoth mark
local notation "μ" => marked A i j b onBoth mark

def atlas := A.pulled μ (μ).continuous

local notation "T" => atlas A i j b onBoth mark
local notation "Dom" => Sheets T i
local notation "τ" => deck T i

def baseMap : Dom ⟶ C := TopCat.ofHom
  ⟨fun v => ((base T i v).val : K).val,
    continuous_subtype_val.comp (continuous_subtype_val.comp (base T i).hom.continuous)⟩

theorem square : τ ≫ τ=𝟙 Dom := by
  apply TopCat.ext
  intro v
  exact Subtype.ext ((T).deck_square v.val)

theorem free (v : Dom) : τ v≠v := fun e => (T).deck_free v.val (congrArg Subtype.val e)

theorem fixes (v : Dom) : baseMap A i j b onBoth mark (τ v)=baseMap A i j b onBoth mark v := rfl

def inOther : Dom ⟶ Sheets T j := TopCat.ofHom
  ⟨fun v => ⟨v.val,((T).proj v.val).property.2.2⟩,continuous_subtype_val.subtype_mk _⟩

def leftSheet : C(Dom,Sheet) := sign T i
def rightSheet : C(Dom,Sheet) := (sign T j).comp (inOther A i j b onBoth mark).hom

theorem right_anti (v : Dom) : rightSheet A i j b onBoth mark (τ v)=flip (rightSheet A i j b onBoth mark v) :=
  flip_chart T j (inOther A i j b onBoth mark v)

/-- The generators at the center may be opposite. Their two sheet
readings recover the very same element of its orientation lattice. -/
theorem signed_generator (v : Dom) :
    (leftSheet A i j b onBoth mark v).val • (A.read i b).symm 1=
      (rightSheet A i j b onBoth mark v).val • (A.read j b).symm 1 := by
  let t := μ ((T).proj v.val)
  let z := ((T).primitive v.val).val
  let e := (A.read i b).symm.trans (A.read j b)
  have near : t∈W := ((T).proj v.val).property
  have ri : (leftSheet A i j b onBoth mark v).val=A.read i t z := primitive_sheet T i v
  have rj : (rightSheet A i j b onBoth mark v).val=A.read j t z :=
    primitive_sheet T j (inOther A i j b onBoth mark v)
  apply (A.read j b).injective
  simp only [map_zsmul,AddEquiv.apply_symm_apply,zsmul_eq_mul,mul_one]
  rw [ri,rj]
  change (A.read i t z)*e 1=A.read j t z
  rw [← integer_automorphism e]
  change ((A.read i b).symm.trans (A.read j b)) (A.read i t z)=A.read j t z
  rw [← stable A i j b onBoth t near]
  exact congrArg (A.read j t) ((A.read i t).symm_apply_apply z)

section Original

variable {P Q Y Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {F : P → Y} {G : Q → Z} {p : P} {q : Q} {O : Set P} {O' : Set Q}
  (H : ResidualCoordinates F p O) (J : ResidualCoordinates G q O') {U : Set P} {V : Set Q}
  (good : ∀ v∈H.chart.source,v∈U ↔ (H.chart v).2≠0)
  (other : ∀ v∈J.chart.source,v∈V ↔ (J.chart v).2≠0) (f : Germ U V p q)
  (c : ℕ) (pos : 0<c) (dY : Module.finrank ℝ Y=c) (dZ : Module.finrank ℝ Z=c)
  (target : RadiusPair J) (N : Neighborhood p)

local notation "src" => carrier H J f target N
local notation "sourceBox" => (neighborhood H src).val
local notation "targetBox" => (neighborhood J target).val
local notation "Disc" => TopCat.of {v : sourceBox // v.val∉U}

private def baseCoordinate {X Y Z W₀ : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W₀] (e : X ≃ₜ Y × Z) (g : C(W₀,X)) :
    C(W₀,Y) := ⟨fun x => (e (g x)).1,continuous_fst.comp (e.continuous.comp g.continuous)⟩

def sourceBase : Disc ⟶ TopCat.of (Base (F := F) (a := p) (src).s) :=
  TopCat.ofHom (baseCoordinate (productCoordinates H (src).s (src).r (src).box)
    ⟨Subtype.val,continuous_subtype_val⟩)

def targetBase : Disc ⟶ TopCat.of (Base (F := G) (a := q) target.s) := by
  let into : MapsTo f.f sourceBox targetBox := fun _ h => (carrier_bounds H J f target N h).2.2
  let v := f.subsetMap (fun _ h => (carrier_bounds H J f target N h).2.1) into
  exact TopCat.ofHom (baseCoordinate (productCoordinates J target.s target.r target.box)
    (v.comp ⟨Subtype.val,continuous_subtype_val⟩))

variable (μ₀ : C(TopCat.of {v : (neighborhood H (carrier H J f target N)).val // v.val∉U},B))
  (ξ : L b ≃+ costalk U p c) (ξ' : L b ≃+ costalk V q c)

local notation "sheets" => atlas A i j b onBoth μ₀
local notation "d₀" => deck sheets i
local notation "χ₀" => leftSheet A i j b onBoth μ₀
local notation "ψ₀" => rightSheet A i j b onBoth μ₀
local notation "rootMap" => baseMap A i j b onBoth μ₀
local notation "π" => rootMap ≫ sourceBase H J f target N
local notation "π'" => rootMap ≫ targetBase H J f target N
local notation "πfix" => (fun y : Sheets sheets i => congrArg (sourceBase H J f target N) (fixes A i j b onBoth μ₀ y))
local notation "πfix'" => (fun y : Sheets sheets i => congrArg (targetBase H J f target N) (fixes A i j b onBoth μ₀ y))

private theorem generator_push (naturality : ∀ w,f.push c (ξ w)=ξ' w) (v : Sheets sheets i) :
    (χ₀ v).val • f.push c (ξ ((A.read i b).symm 1)) =
      (ψ₀ v).val • ξ' ((A.read j b).symm 1) := by
  rw [naturality]
  have h := congrArg ξ' (signed_generator A i j b onBoth μ₀ v)
  simpa only [map_zsmul] using h

/-- Actual pullback sheets and original discriminant coordinates replace
all freely supplied source cover, sign and base readings. The only
chart equality used is the one on the named costalk class itself. -/
def originalComparison (naturality : ∀ w,f.push c (ξ w)=ξ' w) :
    Comparison (move (actualMap H J f target N)
      (fromClass H good d₀ χ₀ (flip_chart sheets i) c pos dY src π πfix (ξ ((A.read i b).symm 1))))
      (fromClass J other d₀ ψ₀ (right_anti A i j b onBoth μ₀) c pos dZ target π' πfix' (ξ' ((A.read j b).symm 1))) :=
  NormalGermChainCarriers.compare H J good other f d₀ (square A i j b onBoth μ₀) (free A i j b onBoth μ₀)
    χ₀ ψ₀ (flip_chart sheets i) (right_anti A i j b onBoth μ₀) c pos dY dZ target N π π' πfix πfix'
    (ξ ((A.read i b).symm 1)) (ξ' ((A.read j b).symm 1))
    (generator_push A i j b onBoth H J f c target N μ₀ ξ ξ' naturality)

end Original

#print axioms signed_generator
#print axioms CriticalEmbedding.Coefficients.NormalSheetTransition.originalComparison

end CriticalEmbedding.Coefficients.NormalSheetTransition
