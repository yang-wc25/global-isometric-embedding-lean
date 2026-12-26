import CriticalEmbedding.Coefficients.NestedDirectThomSquare
import CriticalEmbedding.Coefficients.FullEnergyNormalOperators
import CriticalEmbedding.Coefficients.FullEnergyRelativeAugmentation
import CriticalEmbedding.Coefficients.ElectedThomTotalComparison

/-! Bundle the calibrated full-energy room family and its total Thom
isomorphism inside the pure `FullEnergyNormalOperators` world, with zero
reference to the small `ReadingSquare`. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
set_option profiler true
set_option profiler.threshold 500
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

section AbstractLargeTotal
open CategoryTheory CategoryTheory.Limits HomologicalComplex NestedNormalFlags
  SignedNormalChainComparison CostalkFlagProducts NestedEvaluationVertices

private theorem largeTotalOfPackage {Y₂ Q₂ : TopCat.{0}} [T2Space Q₂]
    {υ₂ : Y₂ ⟶ Y₂} {H₂ : Set Q₂} {q₂ : Y₂ ⟶ Q₂} {c : ℕ}
    {v₂ : (y : Y₂) → NormalHomologyCostalk.costalk H₂ (q₂ y) c}
    {W : Type} {hW : Preorder W}
    {B : @OrderHom W (Carrier υ₂ Q₂) hW _}
    {nb : ∀ w (y : (B w).val.1), (B w).val.2 ∈ 𝓝 (q₂ y.val)}
    {Eb : ∀ w, Operator (SignedSubspaceChains.deck υ₂ (B w).val.1 (B w).property) c (region υ₂ H₂ (B w))}
    (rightReads : Calibrated υ₂ H₂ q₂ c v₂ B nb Eb)
    (involB : ∀ y, υ₂ (υ₂ y) = y) (freeB : ∀ y, υ₂ y ≠ y)
    (edgeB : ∀ i j (h : @LE.le W hW.toLE i j),
      Comparison (upperEdge υ₂ H₂ B Eb h) (lowerEdge υ₂ H₂ B Eb h))
    (offB : ∀ w (k : ℕ), c < k →
      IsZero (NormalChains.Group (region υ₂ H₂ (B w)) k))
    (E_alt : ∀ w, Operator (SignedSubspaceChains.deck υ₂ (B w).val.1 (B w).property) c (region υ₂ H₂ (B w)))
    (hE : Eb = E_alt)
    (iso : ∀ w j, IsIso (homologyMap (NormalCycleTruncation.chainMap (E_alt w)) j))
    (openGood : IsOpen H₂)
    (lower : letI := hW; RelativeCarrierResolution.BadLower (M := Q₂) H₂ (NestedThomTargetLifts.rooms υ₂ B))
    (fills : letI := hW; RelativeCarrierResolution.FillsBelow (M := Q₂) H₂ (NestedThomTargetLifts.rooms υ₂ B) c)
    (k : ℕ) :
    IsIso (homologyMap (LargeSidePackage.ofCalibrated rightReads involB freeB edgeB offB).thomMap k) := by
  letI := hW
  subst hE
  exact NestedThomTargetLifts.elected_evaluation_isIso (M := Q₂) (c := c) υ₂ H₂ B
    involB freeB Eb edgeB offB iso openGood lower fills k

end AbstractLargeTotal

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
private abbrev largePkgModelNorm : NormedAddCommGroup (SymmetricSquare E₀) :=
  squareNorm (U := E₀)
private abbrev largePkgModelSpace : NormedSpace ℝ (SymmetricSquare E₀) := inferInstance
private abbrev largePkgModelFinite : FiniteDimensional ℝ (SymmetricSquare E₀) := inferInstance
end StressFiberNorms

attribute [local instance] largePkgModelNorm largePkgModelSpace largePkgModelFinite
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
local notation "remaining₂" => remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R

open IntegralOrientationCover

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

open FlagStarRows.ClosedIncidence DiscriminantCostalkTransport NormalGermChainCarriers
  ResidualHomologyPatch SignedNormalChainComparison OriginalNormalProductComparison
open CategoryTheory MarkedSliceProduct MarkedRectangleRestrictions NormalSlicePatches
  CategoryTheory.Limits NormalHomologyDegrees LocalRelativeHomology NormalChains
local notation "full₂" => normalRoomAtlas (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s b hf hs metric hn inj η frames
local notation "μ₂" => normalRoomChosenMark (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames

namespace MatchedEnergyRoom

set_option linter.unusedSectionVars false
open NestedEvaluationVertices
attribute [local instance 2200] operatorTangentNS operatorProductNS operatorTangentFinite operatorProductFinite
attribute [local instance 2300] operatorColumnInner
attribute [local irreducible] normalEnergyProduct normalEnergyRectangle
  exceptionalOriginalSet fullEnergyCompression energyColumnEquiv
  originalIntegerHeld originalMaskedOptional originalFourierResidual
  angularPolynomialValue solvedScalarFamily
  Module.finrank LinearMap.range Function.Surjective LinearEquiv.symm

variable (P₀ : normalRoomPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
variable (S : FullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)

local notation "cal₂" => fullRoom_calibrated (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "ent₂" => fullRoomOperator (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "rs₂" => fullRoom_edges (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "off₂" => fullRoom_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀

include S in
/-- Packaged full-room Thom family on `FullEnergyNormalOperators`'s native
ambient space. -/
def linkedLargePackage : LargeSidePackage :=
  LargeSidePackage.ofCalibrated cal₂ (fullFlip_squared full₂ μ₂) (fullFlip_free full₂ μ₂) rs₂ off₂

/-- The large total Thom evaluation is an isomorphism in every degree. -/
theorem linkedLargePackage_thomMap_isIso (k : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (linkedLargePackage (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
        hR hf hs metric hn inj η frames P₀ S).thomMap k) := by
  letI : T2Space (TopCat.of remaining₂) := inferInstanceAs (T2Space ↥remaining₂)
  exact largeTotalOfPackage cal₂ (fullFlip_squared full₂ μ₂) (fullFlip_free full₂ μ₂)
    rs₂ off₂ ent₂ (funext fun _ => rfl)
    (fun i j => fullRoomOperator_chain_isIso (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S i j)
    (fullEnergyRelative_open (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames)
    (fullEnergyRelative_lower (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
    (fullRoom_fills_below (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀) k

end MatchedEnergyRoom
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
