import CriticalEmbedding.Coefficients.NativeMatchedSmallRead
import CriticalEmbedding.Coefficients.MatchedRoomEntryConstruction

noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace CriticalEmbedding.Coefficients.MatchedRoomEntryTransport

open Set Filter CategoryTheory CategoryTheory.Limits
open NormalHomologyCostalk LocalRelativeHomology SignedSubspaceChains NestedNormalFlags
  CostalkFlagProducts MatchedNormalCarriers MatchedRoomComparisons
  SignedNormalChainComparison OriginalNormalProductComparison NormalThomCoverCone
  SingularSubdivision.Realization
open scoped Topology Classical

/-- The two room systems and their class square. All entries are constructed
from an actual signed primitive, not from a supplied comparison. -/
structure ReadingSquare where
  X : TopCat.{0}
  Y : TopCat.{0}
  P : TopCat.{0}
  Q : TopCat.{0}
  J : Type*
  τ : X ⟶ X
  υ : Y ⟶ Y
  φ : X ⟶ Y
  f : P ⟶ Q
  rooms : J → Rooms τ υ φ f
  G : Set P
  H : Set Q
  pres : MapsTo f G H
  p : X ⟶ P
  q : Y ⟶ Q
  k : ℕ
  u : (x : X) → costalk G (p x) k
  v : (y : Y) → costalk H (q y) k
  nearA : ∀ (i : MatchedNormalCarriers.Index τ υ φ f rooms)
    (w : (smallNodes τ υ φ f rooms i).val.1), (smallNodes τ υ φ f rooms i).val.2 ∈ 𝓝 (p w.val)
  nearB : ∀ (i : MatchedNormalCarriers.Index τ υ φ f rooms)
    (w : (largeNodes τ υ φ f rooms i).val.1), (largeNodes τ υ φ f rooms i).val.2 ∈ 𝓝 (q w.val)
  numA : ∀ i, NormalChains.Group (region τ G (smallNodes τ υ φ f rooms i)) k ≃+ ℤ
  numB : ∀ i, NormalChains.Group (region υ H (largeNodes τ υ φ f rooms i)) k ≃+ ℤ
  fixedA : ∀ (i : MatchedNormalCarriers.Index τ υ φ f rooms)
    (x : (smallNodes τ υ φ f rooms i).val.1), ∀ᶠ z in 𝓝 x,
      roomValue τ G p k u (smallNodes τ υ φ f rooms) nearA i z =
      roomValue τ G p k u (smallNodes τ υ φ f rooms) nearA i x
  fixedB : ∀ (i : MatchedNormalCarriers.Index τ υ φ f rooms)
    (y : (largeNodes τ υ φ f rooms i).val.1), ∀ᶠ z in 𝓝 y,
      roomValue υ H q k v (largeNodes τ υ φ f rooms) nearB i z =
      roomValue υ H q k v (largeNodes τ υ φ f rooms) nearB i y
  footA : ∀ x, p (τ x) = p x
  footB : ∀ y, q (υ y) = q y
  antiA : ∀ x, Eq.ndrec (motive := fun t => ↥(costalk G t k)) (u (τ x)) (footA x) = -u x
  antiB : ∀ y, Eq.ndrec (motive := fun t => ↥(costalk H t k)) (v (υ y)) (footB y) = -v y
  square : ∀ (i : MatchedNormalCarriers.Index τ υ φ f rooms)
    (x : (smallNodes τ υ φ f rooms i).val.1),
      (integral k).map (enterSmall τ υ φ f rooms G H pres i)
        (roomValue τ G p k u (smallNodes τ υ φ f rooms) nearA i x) =
      roomValue υ H q k v (largeNodes τ υ φ f rooms) nearB i (enterLarge τ υ φ f rooms i x)
  equiv : τ ≫ φ = φ ≫ υ
  involA : ∀ x, τ (τ x) = x
  freeA : ∀ x, τ x ≠ x
  involB : ∀ y, υ (υ y) = y
  freeB : ∀ y, υ y ≠ y
  offA : ∀ i (j : ℕ), k < j → IsZero (NormalChains.Group (region τ G (smallNodes τ υ φ f rooms i)) j)
  offB : ∀ i (j : ℕ), k < j → IsZero (NormalChains.Group (region υ H (largeNodes τ υ φ f rooms i)) j)

namespace ReadingSquare
variable (d : ReadingSquare)
local notation "nodesA" => smallNodes d.τ d.υ d.φ d.f d.rooms
local notation "nodesB" => largeNodes d.τ d.υ d.φ d.f d.rooms

abbrev labels := MatchedNormalCarriers.Index d.τ d.υ d.φ d.f d.rooms
abbrev vertices := Flag (MatchedNormalCarriers.Index d.τ d.υ d.φ d.f d.rooms) 0

def packetA := MatchedRoomEntryConstruction.assemble (X:=d.X) (P:=d.P) d.τ d.G d.p d.k d.u
    nodesA d.nearA d.numA d.fixedA d.footA d.antiA
def packetB := MatchedRoomEntryConstruction.assemble (X:=d.Y) (P:=d.Q) d.υ d.H d.q d.k d.v
    nodesB d.nearB d.numB d.fixedB d.footB d.antiB

abbrev readA : Prop := Calibrated d.τ d.G d.p d.k d.u nodesA d.nearA d.packetA.val
abbrev readB : Prop := Calibrated d.υ d.H d.q d.k d.v nodesB d.nearB d.packetB.val

def atVertexPair := compareAtRoom (X:=d.X) (Y:=d.Y) (P:=d.P) (Q:=d.Q)
  d.τ d.υ d.φ d.f d.rooms d.G d.H d.pres d.p d.q d.k d.u d.v d.nearA d.nearB
  d.square d.equiv d.packetA.val d.packetB.val d.packetA.property d.packetB.property
  d.involA d.freeA d.offB

private abbrev borderA := CostalkFlagProducts.edge (X:=d.X) (P:=d.P)
  d.τ d.G d.p d.k d.u nodesA d.nearA d.packetA.val d.packetA.property d.involA d.freeA d.offA
private abbrev borderB := CostalkFlagProducts.edge (X:=d.Y) (P:=d.Q)
  d.υ d.H d.q d.k d.v nodesB d.nearB d.packetB.val d.packetB.property d.involB d.freeB d.offB

def systemA := NestedFlagTransport.elected (X:=d.X) (M:=d.P) (c:=d.k)
    d.τ d.G nodesA d.involA d.freeA d.packetA.val d.borderA d.offA
def systemB := NestedFlagTransport.elected (X:=d.Y) (M:=d.Q) (c:=d.k)
    d.υ d.H nodesB d.involB d.freeB d.packetB.val d.borderB d.offB

def allFaces := MatchedNormalCarriers.mixed (X:=d.X) (Y:=d.Y) (M:=d.P) (P:=d.Q) (c:=d.k)
    d.τ d.υ d.φ d.f d.rooms d.G d.H d.pres d.equiv d.packetA.val d.packetB.val d.systemA d.systemB
    (NestedFlagTransport.elected_vertex (X:=d.X) (M:=d.P) (c:=d.k) d.τ d.G nodesA
      d.involA d.freeA d.packetA.val d.borderA d.offA)
    (NestedFlagTransport.elected_vertex (X:=d.Y) (M:=d.Q) (c:=d.k) d.υ d.H nodesB
      d.involB d.freeB d.packetB.val d.borderB d.offB)
    d.involA d.freeA d.offB d.atVertexPair

theorem firstFace (v : Flag (MatchedNormalCarriers.Index d.τ d.υ d.φ d.f d.rooms) 0) (j : ℕ) :
    (d.allFaces 0).hom j (d.k+j+1) rfl v = ModuleCat.ofHom ((d.atVertexPair (v 0)).hom j) := rfl

end ReadingSquare
end CriticalEmbedding.Coefficients.MatchedRoomEntryTransport
end

/-! The same matched entries determine the flag systems and the mixed
higher homotopies. No new primitive is chosen on a face. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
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

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)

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
private abbrev calibrationModelNorm : NormedAddCommGroup (SymmetricSquare E₀) :=
  squareNorm (U := E₀)
private abbrev calibrationModelSpace : NormedSpace ℝ (SymmetricSquare E₀) := inferInstance
private abbrev calibrationModelFinite : FiniteDimensional ℝ (SymmetricSquare E₀) := inferInstance
end StressFiberNorms

attribute [local instance] calibrationModelNorm calibrationModelSpace calibrationModelFinite
attribute [local instance] oldNorm oldSpace oldFinite

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

open MovingEquationChange MarkedDerivativeNaturality MarkedNormalFrameReading
open IncidenceOrientation hiding pull
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "except" => exceptionalOriginalSet (f := f) (lo := lo) (hi := hi) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => rectangleAmbientGood (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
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

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs

open FlagStarRows.ClosedIncidence DiscriminantCostalkTransport NormalGermChainCarriers
  ResidualHomologyPatch SignedNormalChainComparison OriginalNormalProductComparison
open CategoryTheory MarkedSliceProduct
local notation "smallBad" => ({v : Sphere | (Subtype.val v,(0 : Pol))∈except} : Set Sphere)
local notation "retainedZeroSet" => ((smallBad)ᶜ : Set Sphere)
local notation "smallG" => rectangleZeroGood (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "smallGood" => ((Subtype.val : ↥retainedZeroSet → Sphere) ⁻¹' smallG)
open MarkedRectangleRestrictions MatchedNormalCarriers NormalSlicePatches
  CategoryTheory.Limits NormalHomologyDegrees LocalRelativeHomology NormalChains
local notation "inclP" => rectangleZeroInclusion (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "inclD" => calibrationInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "μ" => calibrationMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames
local notation "ν" => ContinuousMap.comp μ inclD
local notation "φ" => TopCat.ofHom (globalLift full ν μ inclD (fun _ => rfl))
local notation "τ" => fullFlip full ν
local notation "υ" => fullFlip full μ

namespace MatchedEnergyRoom
set_option backward.isDefEq.respectTransparency true
attribute [local instance 2200] operatorTangentNS operatorProductNS operatorTangentFinite operatorProductFinite
attribute [local instance 2300] operatorColumnInner
-- Skip the expensive unused-section diagnostic on these dependent physical types.
set_option linter.unusedSectionVars false

local notation "F" => rooms (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "Idx" => MatchedNormalCarriers.Index τ υ φ inclP F

open SignedSubspaceChains SignedSingular NestedNormalFlags CostalkFlagProducts NormalThomCoverCone
  SignedNormalChainComparison OriginalNormalProductComparison SingularSubdivision.Realization

local notation "smallN" => smallNodes τ υ φ inclP F
local notation "largeN" => largeNodes τ υ φ inclP F
local notation "X₁" => (Atlas.PullbackTotal full ν)
local notation "X₂" => (Atlas.PullbackTotal full μ)

local notation "π₁" => calibrationSmallFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "π₂" => calibrationLargeFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
variable (P₀ : calibrationPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
  (S : FullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)

local notation "prim₂" => calibrationLargeClass (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

local notation "pres" => ((fun _ h => h) : MapsTo inclP smallGood trueGood)
local notation "prim₁" => smallEnergyPrimitive (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S

local notation "ne₁" => small_sheet_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "ne₂" => large_sheet_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "negativeSmall" => smallPrimitive_flip (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "e₁" => smallNumber (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "fixedSmall" => small_read_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "negativeLarge" => fullPrimitive_flip (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "fixedLarge" => large_read_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S

local notation "e₂" => largeNumber (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "valueAt" => value_square (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "above₁" => small_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "above₂" => original_room_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "round₁" => fullFlip_squared full ν
local notation "free₁" => fullFlip_free full ν
local notation "round₂" => fullFlip_squared full μ
local notation "free₂" => fullFlip_free full μ

include S in
private abbrev installedReadingSquare : MatchedRoomEntryTransport.ReadingSquare :=
  MatchedRoomEntryTransport.ReadingSquare.mk (TopCat.of X₁) (TopCat.of X₂) (TopCat.of ↥retainedZeroSet)
    (TopCat.of remaining) _ τ υ φ inclP F smallGood trueGood pres π₁ π₂ cDim prim₁ prim₂ ne₁ ne₂
    e₁ e₂ fixedSmall fixedLarge (fun _ => rfl) (fun _ => rfl) negativeSmall negativeLarge valueAt
    (TopCat.ext fun _ => rfl) round₁ free₁ round₂ free₂ above₁ above₂

local notation "matchedWire" => installedReadingSquare (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

include S in
def calibratedSmall (i : (matchedWire).labels) := (matchedWire).packetA.val i
include S in
def calibratedLarge (i : (matchedWire).labels) := (matchedWire).packetB.val i

theorem small_reads : (matchedWire).readA := (matchedWire).packetA.property
theorem large_reads : (matchedWire).readB := (matchedWire).packetB.property

include S in
def vertex_homotopy (i : (matchedWire).labels) := (matchedWire).atVertexPair i
include S in
def calibratedSmallSystem := (matchedWire).systemA
include S in
def calibratedLargeSystem := (matchedWire).systemB
include S in
def calibratedMixed := (matchedWire).allFaces

theorem calibratedMixed_at_zero (v : (matchedWire).vertices) (k : ℕ) :
    ((matchedWire).allFaces 0).hom k (cDim+k+1) rfl v =
      ModuleCat.ofHom (((matchedWire).atVertexPair (v 0)).hom k) :=
  (matchedWire).firstFace v k

end MatchedEnergyRoom

#print axioms MatchedEnergyRoom.fullPrimitive_flip
#print axioms MatchedEnergyRoom.smallPrimitive_flip
#print axioms MatchedEnergyRoom.small_sheet_near
#print axioms MatchedEnergyRoom.large_sheet_near
#print axioms MatchedEnergyRoom.value_square_into
#print axioms MatchedEnergyRoom.value_square
#print axioms MatchedEnergyRoom.large_read_near
#print axioms MatchedEnergyRoom.small_read_near
#print axioms MatchedEnergyRoom.calibratedSmall
#print axioms MatchedEnergyRoom.calibratedLarge
#print axioms MatchedEnergyRoom.small_reads
#print axioms MatchedEnergyRoom.large_reads
#print axioms MatchedEnergyRoom.vertex_homotopy
#print axioms MatchedEnergyRoom.calibratedSmallSystem
#print axioms MatchedEnergyRoom.calibratedLargeSystem
#print axioms MatchedEnergyRoom.calibratedMixed
#print axioms MatchedEnergyRoom.calibratedMixed_at_zero

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
