import CriticalEmbedding.Coefficients.EnergyMarkedChainOverlap
import CriticalEmbedding.Coefficients.NormalSheetTransition
import CriticalEmbedding.Coefficients.NativeMarkOrientationCover

/-! Original signed transition on the actual orientation cover over
retained full-energy parameters. Both base readings are obtained by
projecting the original residual coordinates. The changes in the two
sheet readings and in the two positive normal classes cancel. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open Set Function Filter Manifold Module
open scoped Topology Classical ContDiff
open Bundle GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct Bundle BigOperators InnerProductSpace

open Stress NativeStress AngularPolynomial HeldHomotopy ProbeRetraction FrozenNormal EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.FundedGraph Incidence.PhysicalRegister Incidence.MasterGroup
  Incidence.OldClassification Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8192

section GermBoxes

open NormalGermChainCarriers ResidualHomologyPatch NormalHomologyCostalk
  FlagStarRows.ClosedIncidence

variable {P Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : P → Y} {a : P} {U O : Set P}

private def boxAtFailure {D₀ : Set P} {p : P} (H : ResidualCoordinates F p D₀)
    (good : ∀ q∈H.chart.source,q∈U ↔ (H.chart q).2≠0)
    (op : IsOpen O) (sub : O ⊆ H.chart.source) (ha : a ∈ O) (bad : a ∉ U) :
    Centered F a U O := by
  have zero : (H.chart a).2 = 0 := by
    by_contra ne
    exact bad ((good a (sub ha)).mpr ne)
  exact centeredIn H good O op sub ⟨a,sub ha,zero⟩ ha

variable {B W : Type} [TopologicalSpace B] [TopologicalSpace W]
  (S : Centered F a U O) (r : RadiusPair S.coord)

/-- The two subtype projections forget the failure and then the rectangle. -/
private abbrev boxFailures := {v : (neighborhood S.coord r).val // v.val ∉ U}

private def readFailureBox (read : W → B) (record : P → W)
    (cr : Continuous read) (cm : ContinuousOn record O) : C(boxFailures S r,B) where
  toFun v := read (record v.val.val)
  continuous_toFun := cr.comp (cm.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val)
    (fun v => S.coord.source_le v.val.property.1))

private def boxFailureCenter (bad : a ∉ U) : boxFailures S r :=
  ⟨⟨a,mem_of_mem_nhds (neighborhood S.coord r).property⟩,bad⟩

private theorem readFailureBox_hit {I : Type} (read : W → B) (record : P → W)
    (cr : Continuous read) (cm : ContinuousOn record O)
    (hit : P → B → Prop)
    (records : ∀ p ∈ O, ∀ t, hit p t → read (record p) = t)
    (v : boxFailures S r) (test : I → Prop) (bad : ¬ ∀ i, test i)
    (failure : (∃ t, hit v.val.val t) ↔ ∃ i, ¬ test i) :
    hit v.val.val (readFailureBox S r read record cr cm v) := by
  obtain ⟨t,ht⟩ := failure.mpr (not_forall.mp bad)
  exact Eq.mpr (congrArg (hit v.val.val) (records v.val.val (S.coord.source_le v.val.property.1) t ht)) ht

private theorem readFailureBox_center (read : W → B) (record : P → W)
    (cr : Continuous read) (cm : ContinuousOn record O) (bad : a ∉ U)
    (t : B) (eq : read (record a) = t) :
    readFailureBox S r read record cr cm (boxFailureCenter S r bad) = t := eq

private theorem preimage_at_record {X : Type} [TopologicalSpace X]
    (record : C(X,B)) (x : X) (t : B) (region : Set B)
    (eq : record x = t) (member : t ∈ region) : x ∈ record ⁻¹' region :=
  show record x ∈ region from eq.symm ▸ member

end GermBoxes

section GermSheet

open CategoryTheory IntegralOrientationCover SignedNormalCharts NormalHomologyCostalk CostalkMapGerms
open ResidualHomologyPatch LocalRelativeHomology OriginalNormalProductComparison
open SignedNormalChainComparison NormalGermChainCarriers FlagStarRows.ClosedIncidence
open NormalSheetTransition

variable {B : Type} [TopologicalSpace B] {I : Type} {L : B → Type} [∀ b,AddCommGroup (L b)]
  (A : IntegralOrientationCover.Atlas (ι := I) L) (i j : I) (b : B) (onBoth : b∈A.domain i∩A.domain j)

variable {P Q Y Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {F : P → Y} {G : Q → Z} {p : P} {q : Q} {O : Set P} {O' : Set Q}
  (H : ResidualCoordinates F p O) (J : ResidualCoordinates G q O') {U : Set P} {V : Set Q}
  (good : ∀ v∈H.chart.source,v∈U ↔ (H.chart v).2≠0)
  (other : ∀ v∈J.chart.source,v∈V ↔ (J.chart v).2≠0) (f : CostalkMapGerms.Germ U V p q)
  (c : ℕ) (pos : 0<c) (dY : Module.finrank ℝ Y=c) (dZ : Module.finrank ℝ Z=c)
  (target : RadiusPair J) (N : Neighborhood p)

local notation "src" => carrier H J f target N

variable (μ₀ : C(TopCat.of {v : (neighborhood H (carrier H J f target N)).val // v.val∉U},B))
  (ξ : L b ≃+ costalk U p c) (ξ' : L b ≃+ costalk V q c)

local notation "sheets" => NormalSheetTransition.atlas A i j b onBoth μ₀
local notation "d₀" => deck sheets i
local notation "χ₀" => NormalSheetTransition.leftSheet A i j b onBoth μ₀
local notation "ψ₀" => NormalSheetTransition.rightSheet A i j b onBoth μ₀
local notation "rootMap" => NormalSheetTransition.baseMap A i j b onBoth μ₀
local notation "π" => rootMap ≫ sourceBase H J f target N
local notation "π'" => rootMap ≫ targetBase H J f target N
local notation "πfix" => (fun y : Sheets sheets i => congrArg (sourceBase H J f target N) (fixes A i j b onBoth μ₀ y))
local notation "πfix'" => (fun y : Sheets sheets i => congrArg (targetBase H J f target N) (fixes A i j b onBoth μ₀ y))

/-- The result type keeps both projections of the actual pullback cover.
Its parameters are residual charts, before selecting a material model. -/
private abbrev sheetComparisonType :=
    Comparison (move (actualMap H J f target N)
      (fromClass H good d₀ χ₀ (flip_chart sheets i) c pos dY src π πfix (ξ ((A.read i b).symm 1))))
      (fromClass J other d₀ ψ₀ (right_anti A i j b onBoth μ₀) c pos dZ target π' πfix' (ξ' ((A.read j b).symm 1)))

private def compareOnSheet (naturality : ∀ w,f.push c (ξ w)=ξ' w) :
    sheetComparisonType A i j b onBoth H J good other f c pos dY dZ target N μ₀ ξ ξ' :=
  NormalSheetTransition.originalComparison A i j b onBoth H J good other f
    c pos dY dZ target N μ₀ ξ ξ' naturality

end GermSheet

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := s)
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,Subtype.val s) : Host))
local notation "Row" => frameOptionalRow «D» raw z sf ds b x
local notation "Read" => originalNominatedRead «D» raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "Dir" => originalNominatedDirection (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
variable (a₁ a₂ : EnergySphereProduct (V := EnergyColumnSpace (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) R)
  (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
    (solvedScalarFamily (CoupledQuint.measuring pos «D».name
      (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
      (paidSiteColor (n := n))) ds (fun (point : M) (i : Fin («D».beforePulse+1)) =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i point) ε))
local notation "P₁" => (EnergyTangentProduct (Subtype.val a₁) × Pol)
local notation "φ" => polynomialChartChange (Z := Pol) R a₁ a₂
local notation "dom" => polynomialOverlap (Z := Pol) R a₁ a₂
local notation "A₀" => (SparseIntegerCharacters.oldRows z)
open CostalkMapGerms NormalHomologyCostalk DiscriminantCostalkTransport ResidualMarkedGerm
open MarkedSplittingChange ResidualMarkedSplitting

local notation "compAt" => fullEnergyCompression (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "AtHit" => fullEnergyMarkedRoot (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation:max "good" a:arg => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compAt (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation:max "patch" a:arg u:arg => EnergyOrientationPatch (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u
local notation:max "ch" a:arg u:arg => EnergyOrientationPatch.normChart (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u
local notation:max "mat" a:arg u:arg => EnergyOrientationPatch.held_basis (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u hf hs
local notation:max "coef" a:arg u:arg => EnergyOrientationPatch.coefficient (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u hf hs
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))


open CategoryTheory NormalGermChainCarriers IntegralOrientationCover ResidualHomologyPatch
open SignedNormalChainComparison OriginalNormalProductComparison

local notation "changeG" => energyCostalkChange (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R hR a₁ a₂
private theorem marked_operator_codimension (n : ℕ) : 0<n+1-n/20 := by omega

namespace EnergyOrientationPatch

variable (a : EnergySphereProduct (V := EnergyColumnSpace (normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)) R)
  (u : J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ]
    normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x) (H : patch a u)
local notation "Par" => (EnergyTangentProduct (Subtype.val a) × Pol)

def atParameter (p : Par) (inH : p∈H.domain) (bad : p∉good a) :
    Centered H.germ.residual p (good a) H.domain :=
  boxAtFailure H.coord H.good H.opens H.inside inH bad

local notation "atP" => atParameter (f:=f) (lo:=lo) (hi:=hi) (code:=code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u H

def markOnBox (p : Par) (inH : p∈H.domain) (bad : p∉good a) (i : RadiusPair (atP p inH bad).coord) :
    C({v : (neighborhood (atP p inH bad).coord i).val // v.val∉good a},Mk) :=
  readFailureBox (atP p inH bad) i (chartMark A₀ H.basis H.idx.pivot) H.germ.mark
    (chartMark_continuous A₀ H.basis H.idx.pivot) H.mark_smooth.continuousOn

/-- Each mark in the source cover is a root for the original matrix
there. The local section is defined on the full original zero locus. -/
theorem markOnBox_hit (p : Par) (inH : p∈H.domain) (bad : p∉good a) (i : RadiusPair (atP p inH bad).coord)
    (v : {v : (neighborhood (atP p inH bad).coord i).val // v.val∉good a}) :
    AtHit (energyHemisphereFamily R a.val v.val.val.1) v.val.val.2
      (markOnBox (f:=f) (lo:=lo) (hi:=hi) (code:=code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u H p inH bad i v) :=
  readFailureBox_hit (atP p inH bad) i (chartMark A₀ H.basis H.idx.pivot) H.germ.mark
    (chartMark_continuous A₀ H.basis H.idx.pivot) H.mark_smooth.continuousOn
    (fun q t => AtHit (energyHemisphereFamily R a.val q.1) q.2 t) H.records v
    (fun α : Angles => Surjective (compAt (energyHemisphereFamily R a.val v.val.val.1) v.val.val.2 α))
    v.property
    (fullEnergy_failure_iff (f:=f) (lo:=lo) (hi:=hi) (code:=code) «D» raw z m ρ sf θ d ds δ C ε x s c H.basis
      (energyHemisphereFamily R a.val v.val.val.1) v.val.val.2)

def centerInBox (p : Par) (inH : p∈H.domain) (bad : p∉good a) (i : RadiusPair (atP p inH bad).coord) :
    {v : (neighborhood (atP p inH bad).coord i).val // v.val∉good a} :=
  boxFailureCenter (atP p inH bad) i bad

theorem markOnBox_center (p : Par) (inH : p∈H.domain) (bad : p∉good a) (i : RadiusPair (atP p inH bad).coord)
    (μ : Mk) (hit : AtHit (energyHemisphereFamily R a.val p.1) p.2 μ) :
    markOnBox (f:=f) (lo:=lo) (hi:=hi) (code:=code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u H p inH bad i
      (centerInBox (f:=f) (lo:=lo) (hi:=hi) (code:=code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u H p inH bad i)=μ :=
  readFailureBox_center (atP p inH bad) i (chartMark A₀ H.basis H.idx.pivot) H.germ.mark
    (chartMark_continuous A₀ H.basis H.idx.pivot) H.mark_smooth.continuousOn bad μ (H.records p inH μ hit)

end EnergyOrientationPatch

open NormalSheetTransition SignedNormalCharts

include hR hf hs in
private theorem marked_energy_failures (u₁ u₂ : Pol) (H : patch a₁ u₁) (J₀ : patch a₂ u₂)
    (p : P₁) (hp : p∈dom) (h₁ : p∈H.domain) (h₂ : φ p∈J₀.domain)
    (μ : Mk) (hit : AtHit (energyHemisphereFamily R a₁.val p.1) p.2 μ) :
    p∉good a₁ ∧ φ p∉good a₂ := by
  obtain ⟨bad,bad',_⟩ := energy_patch_costalk_change (f:=f) (lo:=lo) (hi:=hi) (code:=code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR a₁ a₂
    hf hs u₁ u₂ H J₀ p hp h₁ h₂ μ hit
  exact ⟨bad,bad'⟩

variable (u₁ u₂ : J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ]
    normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
  (H : patch a₁ u₁) (J₀ : patch a₂ u₂) (p : P₁) (hp : p∈dom)
  (h₁ : p∈H.domain) (h₂ : φ p∈J₀.domain) (μ : Mk) (hit : AtHit (energyHemisphereFamily R a₁.val p.1) p.2 μ)

local notation "compatible" => energy_patch_costalk_change (f:=f) (lo:=lo) (hi:=hi) (code:=code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR a₁ a₂
  hf hs u₁ u₂ H J₀ p hp h₁ h₂ μ hit
local notation "failed" => marked_energy_failures (f:=f) (lo:=lo) (hi:=hi) (code:=code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR a₁ a₂
  hf hs u₁ u₂ H J₀ p hp h₁ h₂ μ hit
local notation "bad₁" => And.left failed
local notation "bad₂" => And.right failed
local notation "hit₂" => hemisphere_hit (f:=f) (lo:=lo) (hi:=hi) (code:=code) «D» raw z m ρ sf θ d ds δ C ε x s c R hR a₁ a₂ p hp μ hit
local notation "S" => EnergyOrientationPatch.atParameter (f:=f) (lo:=lo) (hi:=hi) (code:=code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a₁ u₁ H p h₁ bad₁
local notation "T" => EnergyOrientationPatch.atParameter (f:=f) (lo:=lo) (hi:=hi) (code:=code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a₂ u₂ J₀ (φ p) h₂ bad₂
local notation "φ₀" => changeG p hp

variable (target : RadiusPair (T).coord) (N : Neighborhood p)
local notation "idx" => carrier (NormalGermChainCarriers.Centered.coord S)
  (NormalGermChainCarriers.Centered.coord T) φ₀ target N
local notation "μ₀" => EnergyOrientationPatch.markOnBox (f:=f) (lo:=lo) (hi:=hi) (code:=code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a₁ u₁ H p h₁ bad₁ idx
local notation "ctr" => EnergyOrientationPatch.centerInBox (f:=f) (lo:=lo) (hi:=hi) (code:=code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a₁ u₁ H p h₁ bad₁ idx
local notation "ξ₁" => coef a₁ u₁ H p h₁ μ hit bad₁
local notation "ξ₂" => coef a₂ u₂ J₀ (φ p) h₂ μ hit₂ bad₂

variable (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (hn : 100≤n) (inj : Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
  (frames : NativeOptionalFramesOn (I:=𝓘(ℝ,CriticalEmbedding.E n)) (n:=n) (M:=M) (pos:=pos) (Nmin:=Nmin) (code:=code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε η)
local notation "orient" => NativeOptionalFramesOn.mark_orientation_atlas (f:=f) x «D» raw z m ρ sf θ d ds b metric
  lo hi ε δ C code s hn inj η frames hf hs

variable (i j : Mk) (inside : μ∈(orient).domain i∩(orient).domain j)

/-- Local chain homotopy of the two positively read products. Its
domain is the actual double cover pulled back by the physical root map.
Both transitions act before passing to homology. -/
def energy_marked_sheet_comparison :=
  compareOnSheet orient i j μ inside (S).coord (T).coord (S).good (T).good φ₀
    cDim (marked_operator_codimension n) H.dim J₀.dim target N μ₀ ξ₁ ξ₂ (compatible).choose_spec.choose_spec

/-- The open sign domain used by the chain comparison contains the
specified original parameter, including when the two readings have
opposite signs there. -/
theorem energy_sheet_domain_center : ctr ∈ μ₀ ⁻¹' window orient i j μ inside :=
  preimage_at_record μ₀ ctr μ (window orient i j μ inside)
    (EnergyOrientationPatch.markOnBox_center (f:=f) (lo:=lo) (hi:=hi) (code:=code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a₁ u₁
      H p h₁ bad₁ idx μ hit)
    (window_center orient i j μ inside)

#print axioms EnergyOrientationPatch.markOnBox_hit
#print axioms energy_marked_sheet_comparison
#print axioms energy_sheet_domain_center

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
