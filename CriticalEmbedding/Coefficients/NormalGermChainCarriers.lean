import CriticalEmbedding.Coefficients.OriginalNormalProductComparison
import CriticalEmbedding.Coefficients.TransverseResidualCostalk
import CriticalEmbedding.Coefficients.NormalCostalkEvaluation

/-! A change of ambient parameter space has a signed chain comparison
on every requested target rectangle. The source rectangle is selected
inside its actual preimage before choosing the source of a simplex.
The chosen model uses the image of the same original costalk class.
Opposite choices of local orientation give the opposite model class
and opposite sheet weight. -/

noncomputable section
set_option autoImplicit false

namespace CriticalEmbedding.Coefficients.NormalGermChainCarriers

open Set Function Filter CategoryTheory
open SingularChainComparison SingularSubdivision.Realization SignedSingular
open IntegralOrientationCover LocalRelativeHomology NormalProductPatches NormalChains
open FlagStarRows.ClosedIncidence ResidualHomologyPatch ResidualPatchOrientation
open NormalHomologyCostalk CostalkMapGerms SignedNormalChainComparison
open OriginalNormalProductComparison
open scoped Classical Topology

variable {P Q Y Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {F : P → Y} {F' : Q → Z} {a : P} {b : Q} {O : Set P} {O' : Set Q}
  (H : ResidualCoordinates F a O) (J : ResidualCoordinates F' b O') {U : Set P} {V : Set Q}
  (good : ∀ p∈H.chart.source,p∈U ↔ (H.chart p).2≠0)
  (other : ∀ p∈J.chart.source,p∈V ↔ (J.chart p).2≠0)
  (f : Germ U V a b)

/-- Recenter on the actual zero locus inside a specified smaller
parameter domain. Its residual and good subset remain literal. -/
structure Centered (F : P → Y) (p : P) (U O : Set P) where
  coord : ResidualCoordinates F p O
  good : ∀ q∈coord.chart.source,q∈U ↔ (coord.chart q).2≠0

def centeredIn (d : Set P) (op : IsOpen d) (sub : d⊆H.chart.source)
    (p : DiscriminantCostalkTransport.Locus H) (inside : p.val∈d) : Centered F p.val U d := by
  let A := (NormalCostalkEvaluation.recenter H p d op sub inside).some
  refine ⟨A,?_⟩
  intro q hq
  rw [A.normal_coordinate,← H.normal_coordinate]
  exact good q (sub (A.source_le hq))

def carrier (j : RadiusPair J) (N : Neighborhood a) : RadiusPair H :=
  (fit H ⟨N.val∩(f.pre (neighborhood J j)).val,inter_mem N.property (f.pre (neighborhood J j)).property⟩).val

theorem carrier_bounds (j : RadiusPair J) (N : Neighborhood a) :
    (neighborhood H (carrier H J f j N)).val⊆N.val∩(f.pre (neighborhood J j)).val :=
  (fit H ⟨N.val∩(f.pre (neighborhood J j)).val,inter_mem N.property (f.pre (neighborhood J j)).property⟩).property

local notation "src" => carrier H J f
local notation:max "dom₀" i:arg => TopCat.of (Base (F := F) (a := a) (RadiusPair.s (i : RadiusPair H)))
local notation:max "tgt₀" j:arg => TopCat.of (Base (F := F') (a := b) (RadiusPair.s (j : RadiusPair J)))

def actualMap (j : RadiusPair J) (N : Neighborhood a) :
    originalPair H U (src j N).s (src j N).r ⟶ originalPair J V j.s j.r :=
  f.pairMap (fun _ h => (carrier_bounds H J f j N h).2.1) (fun _ h => (carrier_bounds H J f j N h).2.2)

theorem actualMap_on_class (j : RadiusPair J) (N : Neighborhood a) (k : ℕ) (ξ : costalk U a k) :
    (integral k).map (actualMap H J f j N) (ξ.val (neighborhood H (src j N)))=
      (f.push k ξ).val (neighborhood J j) :=
  (f.inTarget_on k ξ (neighborhood J j) (neighborhood H (src j N))
    (fun _ h => (carrier_bounds H J f j N h).2.1) (fun _ h => (carrier_bounds H J f j N h).2.2)).symm

variable {X : TopCat.{0}} (τ : X ⟶ X) (sq : τ ≫ τ=𝟙 X) (free : ∀ x : X,τ x≠x)
  (χ ψ : C(X,Sheet)) (anti : ∀ x,χ (τ x)=flip (χ x)) (anti' : ∀ x,ψ (τ x)=flip (ψ x))
  (c : ℕ) (pos : 0<c) (dim : Module.finrank ℝ Y=c) (dim' : Module.finrank ℝ Z=c)

def fromClass (i : RadiusPair H) («π» : X ⟶ dom₀ i) (fix : ∀ x,«π» (τ x)=«π» x) (ξ : costalk U a c) :
    Operator τ c (originalPair H U i.s i.r) :=
  original H U good τ «π» χ fix anti c pos dim (costalkIso H U good c ξ) i.hr i.box

theorem vertex (i : RadiusPair H) («π» : X ⟶ dom₀ i) (fix : ∀ x,«π» (τ x)=«π» x) (ξ : costalk U a c)
    (σ : Simplex X 0) :
    classOf _ c (atVertex (fromClass H good τ χ anti c pos dim i «π» fix ξ) σ)=
      LocalSignedNormalProduct.weight χ σ • ξ.val (neighborhood H i) := by
  let e := model H U good i c
  have inject : Injective e.hom := (ModuleCat.mono_iff_injective _).mp inferInstance
  apply inject
  have eval : e.hom (ξ.val (neighborhood H i))=costalkIso H U good c ξ :=
    (costalkIso_read H U good i c ξ).symm
  rw [map_zsmul,eval]
  change (fullIso H U good i.s i.r i.hs i.hr i.box c).hom _=_
  rw [fullIso_hom]
  exact read_vertex H U good τ «π» χ fix anti c pos dim (costalkIso H U good c ξ) i.hr i.box σ

/-- The signed comparison applies on the same rectangle to every
simplex, with all its faces, and to arbitrary integer sums. The source
and target may have different parameter dimensions. -/
def compare (j : RadiusPair J) (N : Neighborhood a)
    («π» : X ⟶ dom₀ (src j N)) (π' : X ⟶ tgt₀ j)
    (fix : ∀ x,«π» (τ x)=«π» x) (fix' : ∀ x,π' (τ x)=π' x)
    (ξ : costalk U a c) (ξ' : costalk V b c)
    (sheets : ∀ x : X,(χ x).val • f.push c ξ=(ψ x).val • ξ') :
    Comparison (move (actualMap H J f j N)
      (fromClass H good τ χ anti c pos dim (src j N) «π» fix ξ))
      (fromClass J other τ ψ anti' c pos dim' j π' fix' ξ') := by
  apply on_rectangle J V other c pos dim' j.s j.r j.hs j.hr j.box sq free
  intro σ
  apply congrArg (fullIso J V other j.s j.r j.hs j.hr j.box c).hom
  rw [move_vertex, vertex, vertex]
  let x := TopCat.toSSetObjEquiv X _ σ (.single (0 : Fin 1))
  let g := ((integral c).map (actualMap H J f j N)).hom.toAddMonoidHom
  refine (map_zsmul g (LocalSignedNormalProduct.weight χ σ)
    (ξ.val (neighborhood H (src j N)))).trans ?_
  exact (congrArg (fun v ↦ LocalSignedNormalProduct.weight χ σ • v)
    (actualMap_on_class H J f j N c ξ)).trans
      (congrArg (fun u : costalk V b c => u.val (neighborhood J j)) (sheets x))

/-- In a shared sheet coordinate, all differences of parameter charts
have already been absorbed by the genuine map of pairs on costalks. -/
def compare_push (j : RadiusPair J) (N : Neighborhood a)
    («π» : X ⟶ dom₀ (src j N)) (π' : X ⟶ tgt₀ j)
    (fix : ∀ x,«π» (τ x)=«π» x) (fix' : ∀ x,π' (τ x)=π' x) (ξ : costalk U a c) :
    Comparison (move (actualMap H J f j N)
      (fromClass H good τ χ anti c pos dim (src j N) «π» fix ξ))
      (fromClass J other τ χ anti c pos dim' j π' fix' (f.push c ξ)) :=
  compare H J good other f τ sq free χ χ anti anti c pos dim dim' j N «π» π' fix fix' ξ (f.push c ξ) (fun _ => rfl)

def oppositeSheet : C(X,Sheet) := ⟨fun x => flip (χ x),
  (show Continuous flip from continuous_of_discreteTopology).comp χ.continuous⟩

include anti in
theorem opposite_anti (x : X) : oppositeSheet χ (τ x)=flip (oppositeSheet χ x) :=
  congrArg IntegralOrientationCover.flip (anti x)

def compare_opposite (j : RadiusPair J) (N : Neighborhood a)
    («π» : X ⟶ dom₀ (src j N)) (π' : X ⟶ tgt₀ j)
    (fix : ∀ x,«π» (τ x)=«π» x) (fix' : ∀ x,π' (τ x)=π' x) (ξ : costalk U a c) :
    Comparison (move (actualMap H J f j N)
      (fromClass H good τ χ anti c pos dim (src j N) «π» fix ξ))
      (fromClass J other τ (oppositeSheet χ) (opposite_anti τ χ anti) c pos dim' j π' fix' (-(f.push c ξ))) := by
  apply compare H J good other f τ sq free χ (oppositeSheet χ) anti (opposite_anti τ χ anti) c pos dim dim'
  intro x
  change (χ x).val • f.push c ξ=(-(χ x).val) • (-(f.push c ξ))
  simp only [neg_smul,smul_neg,neg_neg]

#print axioms actualMap_on_class
#print axioms compare_push
#print axioms compare_opposite

end CriticalEmbedding.Coefficients.NormalGermChainCarriers
