import CriticalEmbedding.Coefficients.NestedLinkedVertices
import CriticalEmbedding.Coefficients.NativeMatchedCalibration
import CriticalEmbedding.Coefficients.NativeLinkedRoomLabels
import CriticalEmbedding.Coefficients.NativeRetainedResolutionNodes
import CriticalEmbedding.Coefficients.FullEnergyNormalOperators

/-! Compare the two signed normal operators on the actual linked cover.
The small component supplies the domain on the orientation sheet. The full
component supplies the parameter region. In particular, the second reading
takes place on the full region even when the matched region is smaller. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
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

section AbstractLinkedCalibration
open CategoryTheory CategoryTheory.Limits NestedNormalFlags NormalChains LocalRelativeHomology
  SignedSubspaceChains SignedNormalChainComparison OriginalNormalProductComparison
  NormalThomCoverCone CostalkFlagProducts MatchedNormalCarriers MatchedRoomEntryTransport
  NestedEvaluationVertices

private def linkedCalibrationOf {d₀ : ReadingSquare}
    (hSmall : d₀.readA)
    {L W : Type} {hL : Preorder L} {hW : Preorder W}
    {B : W →o Carrier d₀.υ d₀.Q}
    {nb : ∀ w (y : (B w).val.1), (B w).val.2 ∈ 𝓝 (d₀.q y.val)}
    {right : ∀ w, Operator (SignedSubspaceChains.deck d₀.υ (B w).val.1 (B w).property) d₀.k (region d₀.υ d₀.H (B w))}
    (rightReads : Calibrated d₀.υ d₀.H d₀.q d₀.k d₀.v B nb right)
    (r : L →o d₀.labels) (s : L →o W)
    (sends : ∀ l, MapsTo d₀.φ (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l)).val.1 (B (s l)).val.1)
    (lands : ∀ l, MapsTo d₀.f (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l)).val.2 (B (s l)).val.2)
    (changeRoom : ∀ j (V : Set d₀.Q) (h : MapsTo d₀.f (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.2 V)
        (x : (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.1) (hx : V ∈ 𝓝 (d₀.q (d₀.φ x.val))),
      (integral d₀.k).map (NormalSlicePatches.onPatch (X := d₀.P) (Y := d₀.Q) (G := d₀.G) (H := d₀.H)
          (U := (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.2) (V := V) d₀.f.hom d₀.pres h)
          (CostalkFlagProducts.value d₀.G d₀.p d₀.k d₀.u x.val
            (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms j).val.2 (d₀.nearA j x)) =
        CostalkFlagProducts.value d₀.H d₀.q d₀.k d₀.v (d₀.φ x.val) V hx)
    (off : ∀ w (j : ℕ), d₀.k < j → IsZero (NormalChains.Group (region d₀.υ d₀.H (B w)) j)) :
    @LinkedCalibration L d₀.labels W hL _ hW := by
  letI := hL
  letI := hW
  exact LinkedCalibration.mk d₀.X d₀.Y d₀.P d₀.Q d₀.τ d₀.υ d₀.G d₀.H
    (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms) B r s d₀.φ d₀.f d₀.pres d₀.equiv
    sends lands d₀.involA d₀.freeA d₀.k d₀.p d₀.q d₀.u d₀.v d₀.nearA nb
    d₀.packetA.val right hSmall rightReads changeRoom off

end AbstractLinkedCalibration

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)

section StressFiberNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))
private abbrev linkedOperatorModelNorm : NormedAddCommGroup (SymmetricSquare E₀) :=
  squareNorm (U := E₀)
private abbrev linkedOperatorModelSpace : NormedSpace ℝ (SymmetricSquare E₀) := inferInstance
private abbrev linkedOperatorModelFinite : FiniteDimensional ℝ (SymmetricSquare E₀) := inferInstance
end StressFiberNorms

attribute [local instance] linkedOperatorModelNorm linkedOperatorModelSpace linkedOperatorModelFinite
attribute [local instance] oldNorm oldSpace oldFinite

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J]
  (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "except" => exceptionalOriginalSet (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => rectangleAmbientGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)

open IntegralOrientationCover
local notation "cDim" => (n+1-n/20)

variable (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞
    (solvedScalarFamily (CoupledQuint.measuring pos «D».name
      (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
      (paidSiteColor (n := n))) ds (fun (point : M) (i : Fin («D».beforePulse+1)) =>
        restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i point) ε))
  (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (hn : 100≤n) (inj : Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
  (frames : NativeOptionalFramesOn (I := 𝓘(ℝ,CriticalEmbedding.E n)) (n := n) (M := M)
    (pos := pos) (Nmin := Nmin) (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε η)

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code)
  x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs

open FlagStarRows.ClosedIncidence DiscriminantCostalkTransport NormalGermChainCarriers
  ResidualHomologyPatch SignedNormalChainComparison OriginalNormalProductComparison
open CategoryTheory MarkedSliceProduct
local notation "smallBad" => ({v : Sphere | (Subtype.val v,(0 : Pol))∈except} : Set Sphere)
local notation "retainedZeroSet" => ((smallBad)ᶜ : Set Sphere)
local notation "smallG" => rectangleZeroGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "smallGood" => ((Subtype.val : ↥retainedZeroSet → Sphere) ⁻¹' smallG)
open MarkedRectangleRestrictions MatchedNormalCarriers NormalSlicePatches
  CategoryTheory.Limits NormalHomologyDegrees LocalRelativeHomology NormalChains
local notation "inclP" => rectangleZeroInclusion (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "inclD" => calibrationInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "μ" => calibrationMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames
local notation "ν" => ContinuousMap.comp μ inclD
local notation "φ" => TopCat.ofHom (globalLift full ν μ inclD (fun _ => rfl))
local notation "τ" => fullFlip full ν
local notation "υ" => fullFlip full μ

namespace MatchedEnergyRoom

set_option linter.unusedSectionVars false
attribute [local irreducible]
  exceptionalOriginalSet fullEnergyCompression energyColumnEquiv
  originalIntegerHeld originalMaskedOptional originalFourierResidual
  angularPolynomialValue solvedScalarFamily
  Module.finrank LinearMap.range Function.Surjective LinearEquiv.symm
open NestedEvaluationVertices
attribute [local instance 2200] operatorTangentNS operatorProductNS operatorTangentFinite operatorProductFinite
attribute [local instance 2300] operatorColumnInner
attribute [local irreducible] normalEnergyProduct normalEnergyRectangle

local notation "F" => rooms (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

open SignedSubspaceChains SignedSingular NestedNormalFlags CostalkFlagProducts NormalThomCoverCone
  SignedNormalChainComparison OriginalNormalProductComparison SingularSubdivision.Realization

local notation "smallN" => smallNodes τ υ φ inclP F
local notation "X₁" => (Atlas.PullbackTotal full ν)
local notation "X₂" => (Atlas.PullbackTotal full μ)
local notation "π₁" => calibrationSmallFoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "π₂" => calibrationLargeFoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

variable (P₀ : calibrationPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
open NestedCarrierResolution
local notation "JJ" => FullEnergyRoomIndex (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "fullN" => normalRoomCarrier (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "L" => FullLink (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "getM" => toMatched (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "getF" => toFullRoom (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
variable (S : FullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
local notation "prim₁" => smallEnergyPrimitive (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "prim₂" => fullEnergyPrimitive (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "ent₁" => calibratedSmall (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

local notation "off₂" => fullRoom_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀

local notation "comm₂" => (show τ ≫ φ=φ ≫ υ from TopCat.ext fun _ => rfl)
local notation "pres" => (show MapsTo inclP smallGood trueGood from fun _ h => h)

local notation "send₂" => evaluationSends (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "land₁" => evaluationLands (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
open NestedFlagTransport SignedNormalTotalHomotopy

local notation "JM" => MatchedNormalCarriers.Index τ υ φ inclP F
local notation "ne₁" => small_sheet_near (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

include S in
/-- Specialize the calibrated pair once. The target label of a link can be
strictly larger than the original matched room. -/
def linkedCalibration : LinkedCalibration L JM JJ :=
  linkedCalibrationOf
    (small_reads (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S)
    (fullRoom_calibrated (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S)
    getM getF send₂ land₁
    (value_square_into (n:=n) (M:=M) (pos:=pos) (Nmin:=Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S)
    off₂

attribute [local irreducible] linkedCalibration
  MatchedRoomEntryTransport.ReadingSquare.packetA
  MatchedRoomEntryTransport.ReadingSquare.systemA

local notation "coupled" => linkedCalibration (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

include S in
def linkedSmallPull := (coupled).smallPull
include S in
def linkedLargePull := (coupled).fullPull

section LinkedStatements

variable {LinkLabel SmallLabel FullLabel : Type} [Preorder LinkLabel] [Preorder SmallLabel] [Preorder FullLabel]
  (cal : LinkedCalibration LinkLabel SmallLabel FullLabel)

private abbrev valueOnEveryLink : Prop :=
  ∀ (l : LinkLabel) (u : (cal.nodes l).val.1),
    (integral cal.c).map
      (parameterArrow cal.τ cal.G cal.nodes cal.τ cal.U
        cal.A cal.r cal.inc cal.good cal.lands l)
      (cal.readSmall l u) =
      cal.readFull l ⟨cal.φ u.val,cal.sends l u.property⟩

private abbrev classOnEveryLink : Prop :=
  ∀ (l : LinkLabel) (σ : Simplex (TopCat.of (cal.nodes l).val.1) 0),
    classOf _ cal.c (atVertex (cal.smallPull l) σ) =
      classOf _ cal.c (atVertex (cal.fullPull l) σ)

private theorem readEveryLink : valueOnEveryLink cal := cal.value_square
private theorem compareEveryLink : classOnEveryLink cal := cal.vertex_read

end LinkedStatements

/-- Evaluate the small value on the actual full neighborhood of its link. -/
theorem linked_value_square : valueOnEveryLink (coupled) := readEveryLink (coupled)

/-- Read the two actual transported operators on each singular vertex. -/
theorem linked_vertex_read : classOnEveryLink (coupled) := compareEveryLink (coupled)

include S in
/-- Extend the signed vertex comparison using the free involution and
vanishing on the actual full room. -/
def linkedVertex := (coupled).vertex

end MatchedEnergyRoom
#print axioms MatchedEnergyRoom.linkedCalibration
#print axioms MatchedEnergyRoom.linked_value_square
#print axioms MatchedEnergyRoom.linked_vertex_read
#print axioms MatchedEnergyRoom.linkedVertex
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
