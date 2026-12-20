import CriticalEmbedding.Coefficients.NativeLinkedSmallPackage
import CriticalEmbedding.Coefficients.NativeLinkedSmallEdges
import CriticalEmbedding.Coefficients.NativeLinkedRelativeAugmentation
import CriticalEmbedding.Coefficients.NativeLinkedRoomHomology
import CriticalEmbedding.Coefficients.NativeRetainedPairPresentation
import CriticalEmbedding.Coefficients.ElectedThomTotalComparison

/-! Small total Thom evaluation isomorphism packaged directly on
`linkedSmallPackage.thomMap`, mirroring `NativeLinkedLargePackage` with
zero `FullEnergyNormalOperators` imports. -/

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

section AbstractSmallTotal
open CategoryTheory CategoryTheory.Limits HomologicalComplex NestedNormalFlags
  SignedNormalChainComparison MatchedNormalCarriers MatchedRoomEntryTransport
  NestedEvaluationVertices

private theorem smallTotalOfPackage {d₀ : ReadingSquare} [T2Space d₀.P]
    (readsA : d₀.readA) {L : Type} {hL : Preorder L}
    (r : @OrderHom L d₀.labels hL _)
    (offA : ∀ l (k : ℕ), d₀.k < k →
      IsZero (NormalChains.Group (region d₀.τ d₀.G (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l))) k))
    (R_rooms : @OrderHom L (Set d₀.P) hL _)
    (hR_rooms : ∀ l, (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l)).val.2 = R_rooms l)
    (E_alt : ∀ l : L, Operator (SignedSubspaceChains.deck d₀.τ
      (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l)).val.1
      (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l)).property)
      d₀.k (region d₀.τ d₀.G (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l))))
    (hE : (fun l => d₀.packetA.val (r l)) = E_alt)
    (iso : ∀ l j, IsIso (homologyMap (NormalCycleTruncation.chainMap (E_alt l)) j))
    (closed : IsClosed d₀.Gᶜ)
    (lower : letI := hL; RelativeCarrierResolution.BadLower (M := d₀.P) d₀.G R_rooms)
    (below : ∀ l j, j < d₀.k →
      IsZero (NormalChains.Group (region d₀.τ d₀.G (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l))) j))
    (k : ℕ) :
    IsIso (homologyMap (SmallSidePackage.ofReadingSquare readsA r offA).thomMap k) := by
  letI := hL
  have hR_eq : NestedThomTargetLifts.rooms d₀.τ ((smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms).comp r) = R_rooms :=
    DFunLike.ext _ _ hR_rooms
  subst hR_eq
  have iso' : ∀ l j, IsIso (homologyMap (NormalCycleTruncation.chainMap (d₀.packetA.val (r l))) j) := by
    intro l j
    have hEl : d₀.packetA.val (r l) = E_alt l := congrFun hE l
    rw [hEl]
    exact iso l j
  exact NestedThomTargetLifts.elected_evaluation_isIso (M := d₀.P) (c := d₀.k)
    d₀.τ d₀.G ((smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms).comp r)
    d₀.involA d₀.freeA (fun l => d₀.packetA.val (r l))
    (CostalkFlagProducts.edge d₀.τ d₀.G d₀.p d₀.k d₀.u
      ((smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms).comp r)
      (fun l => d₀.nearA (r l)) (fun l => d₀.packetA.val (r l))
      (fun l => readsA (r l)) d₀.involA d₀.freeA offA)
    offA iso'
    (by simpa only [compl_compl] using closed.isOpen_compl) lower
    (RelativeCarrierResolution.fillsBelow_of_localGroups (M := d₀.P) d₀.G
      (NestedThomTargetLifts.rooms d₀.τ ((smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms).comp r)) d₀.k below) k

end AbstractSmallTotal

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
private abbrev smallTotModelNorm : NormedAddCommGroup (SymmetricSquare E₀) :=
  squareNorm (U := E₀)
private abbrev smallTotModelSpace : NormedSpace ℝ (SymmetricSquare E₀) := inferInstance
private abbrev smallTotModelFinite : FiniteDimensional ℝ (SymmetricSquare E₀) := inferInstance
end StressFiberNorms

attribute [local instance] smallTotModelNorm smallTotModelSpace smallTotModelFinite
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
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk IntegralOrientationCover
local notation "except" => exceptionalOriginalSet (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "smallBad" => ({v : Sphere | (Subtype.val v,(0 : Pol))∈except} : Set Sphere)
local notation "retainedZeroSet" => ((smallBad)ᶜ : Set Sphere)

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

open CategoryTheory

namespace MatchedEnergyRoom

set_option linter.unusedSectionVars false
open NestedEvaluationVertices
attribute [local instance 2200] operatorTangentNS operatorProductNS operatorTangentFinite operatorProductFinite
attribute [local instance 2300] operatorColumnInner
attribute [local irreducible]
  MatchedRoomEntryTransport.ReadingSquare.packetA
  MatchedRoomEntryTransport.ReadingSquare.systemA
  discriminantMark
  NativeOptionalFramesOn.mark_orientation_atlas
  fullEnergyPrimitive
  exceptionalOriginalSet fullEnergyCompression energyColumnEquiv
  originalIntegerHeld originalMaskedOptional originalFourierResidual
  angularPolynomialValue solvedScalarFamily
  Module.finrank LinearMap.range Function.Surjective LinearEquiv.symm

variable (P₀ : calibrationPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
local notation "L" => FullLink (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "getM" => toMatched (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
variable (S : FullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
local notation "offS" => (fun l : L => small_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames (getM l))
local notation "readsS" => small_reads (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

/-- The small total Thom evaluation is an isomorphism in every degree. -/
theorem linkedSmallPackage_thomMap_isIso (k : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (linkedSmallPackage (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
        hR hf hs metric hn inj η frames P₀ S).thomMap k) := by
  letI : T2Space Sphere := inferInstance
  letI : T2Space ↥retainedZeroSet := inferInstance
  letI : T2Space (TopCat.of ↥retainedZeroSet) := inferInstanceAs (T2Space ↥retainedZeroSet)
  exact smallTotalOfPackage readsS getM offS
    (smallParameterRooms (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
    (fun _ => rfl)
    (fun l => calibratedSmall (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S (getM l))
    (funext fun _ => rfl)
    (fun l j => linked_small_room_chain_isIso (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S l j)
    (retained_discriminants_closed (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      metric inj η frames hR hf hs).1
    (linked_target_lower (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
    (linked_small_room_off_below (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀) k

end MatchedEnergyRoom
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
