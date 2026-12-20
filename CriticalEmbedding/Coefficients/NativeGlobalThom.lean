import CriticalEmbedding.Coefficients.NativeRetainedPairPresentation
import CriticalEmbedding.Coefficients.NativeSubcriticalThom
import CriticalEmbedding.Coefficients.NativeLinkedRetainedComparison
import CriticalEmbedding.Coefficients.NativeLinkedRelativeAugmentation
import CriticalEmbedding.Coefficients.NativeLinkedRoomHomology
import CriticalEmbedding.Coefficients.FullEnergyRelativeAugmentation
import CriticalEmbedding.Coefficients.ElectedThomTotalComparison
import CriticalEmbedding.Coefficients.NativeGoodPathHurewicz

/-! The same geometric normal classes give the two total Thom
isomorphisms. The full-room orientation and the linked small rooms are
selected from the original retained energy data. Their actual square
therefore proves the original pair comparison, including all degrees
needed for the path-space contraction. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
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
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

section
open CategoryTheory CategoryTheory.Limits HomologicalComplex NestedCarrierResolution NestedNormalFlags
open SignedNormalChainComparison NormalProductHomology SignedSubspaceChains IntegralHomologyComparison
open MatchedNormalCarriers MatchedRoomEntryTransport NestedEvaluationVertices
open scoped Classical BigOperators

/-- Local groups and the actual lower room basis give the small total isomorphism. -/
private theorem smallEvaluationOfLocalGroups {X M : TopCat.{0}} [T2Space M]
    (τ : X ⟶ X) (G : Set M) {I : Type} [Preorder I] (N : I →o Carrier τ M) {c : ℕ}
    (sq : ∀ x,τ (τ x)=x) (fr : ∀ x,τ x≠x)
    (entry : ∀ i : I,Operator (deck τ (N i).val.1 (N i).property) c (region τ G (N i)))
    (edge : ∀ (i j : I) (ij : i≤j),Comparison (upperEdge τ G N entry ij) (lowerEdge τ G N entry ij))
    (off : ∀ i : I, ∀ k : ℕ,c<k → IsZero (NormalChains.Group (region τ G (N i)) k))
    (iso : ∀ i : I, ∀ k : ℕ,IsIso (homologyMap (NormalCycleTruncation.chainMap (entry i)) k))
    (closed : IsClosed Gᶜ) (lower : RelativeCarrierResolution.BadLower (M := M) G (NestedThomTargetLifts.rooms τ N))
    (below : ∀ i : I, ∀ k : ℕ,k<c → IsZero (NormalChains.Group (region τ G (N i)) k)) (n : ℕ) :
    IsIso (homologyMap (NestedThomEvaluation.chainMap τ G N sq fr entry edge off) n) :=
  NestedThomTargetLifts.elected_evaluation_isIso (M := M) (c := c) τ G N sq fr entry edge off iso
    (by simpa only [compl_compl] using closed.isOpen_compl) lower
    (RelativeCarrierResolution.fillsBelow_of_localGroups (M := M) G (NestedThomTargetLifts.rooms τ N) c below) n

/-- Specialize the small total Thom isomorphism directly from a
`ReadingSquare` so `packetA` and `linkNodes` are never unfolded. -/
private theorem smallTotalOfReadingSquare {d₀ : ReadingSquare} [T2Space d₀.P]
    (readsA : d₀.readA) {L : Type} {hL : Preorder L}
    (r : @OrderHom L d₀.labels hL _)
    (A : @OrderHom L (Carrier d₀.τ d₀.P) hL _)
    (hA : (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms).comp r = A)
    (R_rooms : @OrderHom L (Set d₀.P) hL _)
    (hR_rooms : letI := hL; NestedThomTargetLifts.rooms d₀.τ A = R_rooms)
    (offA : ∀ l (k : ℕ), d₀.k < k →
      IsZero (NormalChains.Group (region d₀.τ d₀.G (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l))) k))
    (iso : ∀ l j, IsIso (homologyMap (NormalCycleTruncation.chainMap (d₀.packetA.val (r l))) j))
    (closed : IsClosed d₀.Gᶜ)
    (lower : letI := hL; RelativeCarrierResolution.BadLower (M := d₀.P) d₀.G R_rooms)
    (below : ∀ l j, j < d₀.k →
      IsZero (NormalChains.Group (region d₀.τ d₀.G (smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms (r l))) j))
    (k : ℕ) :
    IsIso (homologyMap (smallThomMapOfReadingSquare readsA r offA) k) := by
  letI := hL
  subst hR_rooms
  subst hA
  exact smallEvaluationOfLocalGroups d₀.τ d₀.G ((smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms).comp r)
    d₀.involA d₀.freeA (fun l => d₀.packetA.val (r l))
    (CostalkFlagProducts.edge d₀.τ d₀.G d₀.p d₀.k d₀.u
      ((smallNodes d₀.τ d₀.υ d₀.φ d₀.f d₀.rooms).comp r)
      (fun l => d₀.nearA (r l)) (fun l => d₀.packetA.val (r l))
      (fun l => readsA (r l)) d₀.involA d₀.freeA offA)
    offA iso closed lower below k

/-- Specialize the large total Thom isomorphism directly from the
calibrated large family without touching any `ReadingSquare`. -/
private theorem largeTotalOfCalibrated {Y₂ Q₂ : TopCat.{0}} [T2Space Q₂]
    {υ₂ : Y₂ ⟶ Y₂} {H₂ : Set Q₂} {q₂ : Y₂ ⟶ Q₂} {c : ℕ} {v₂ : (y : Y₂) → NormalHomologyCostalk.costalk H₂ (q₂ y) c}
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
    IsIso (homologyMap (largeThomMapOfCalibrated rightReads involB freeB edgeB offB) k) := by
  letI := hW
  subst hE
  exact NestedThomTargetLifts.elected_evaluation_isIso (M := Q₂) (c := c) υ₂ H₂ B
    involB freeB Eb edgeB offB iso openGood lower fills k

end

/-- Join the subcritical degrees to the shifted range without rewriting geometric data. -/
private theorem combineShiftedThom {n : ℕ} {P Q : ℕ → Prop}
    (initial : ∀ j, j < n+1-n/20 → P j) (transfer : ∀ j, Q j → P j)
    (shifted : ∀ t, t ≤ n/20+1 → Q (n+1-n/20+t)) (k : ℕ) (high : k ≤ n+2) : P k := by
  by_cases low : k < n+1-n/20
  · exact initial k low
  · apply transfer k
    have divBound : n/20 ≤ n := Nat.div_le_self n 20
    have restore : n+1-n/20+(k-(n+1-n/20)) = k :=
      Nat.add_sub_of_le (Nat.le_of_not_lt low)
    exact Eq.mp (congrArg Q restore) (shifted (k-(n+1-n/20)) (by omega))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n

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
private abbrev globalThomModelNorm : NormedAddCommGroup (SymmetricSquare E₀) :=
  squareNorm (U := E₀)
private abbrev globalThomModelSpace : NormedSpace ℝ (SymmetricSquare E₀) := inferInstance
private abbrev globalThomModelFinite : FiniteDimensional ℝ (SymmetricSquare E₀) := inferInstance
end StressFiberNorms

attribute [local instance] globalThomModelNorm globalThomModelSpace globalThomModelFinite
attribute [local instance] oldNorm oldSpace oldFinite

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J]
  (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "except" => exceptionalOriginalSet (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => prescribedEnergyGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "linkedGood" => rectangleAmbientGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' linkedGood)
open IntegralOrientationCover ResidualOrientationCover
local notation "Disc" => ((trueGood)ᶜ : Set remaining)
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
local notation "inclD" => calibrationInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "μ" => calibrationMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames
local notation "ν" => ContinuousMap.comp μ inclD
local notation "τ" => fullFlip full ν
local notation "υ" => fullFlip full μ

attribute [local irreducible]
  exceptionalOriginalSet fullEnergyCompression energyColumnEquiv
  originalIntegerHeld originalMaskedOptional originalFourierResidual
  angularPolynomialValue solvedScalarFamily
  Module.finrank LinearMap.range Function.Surjective LinearEquiv.symm

namespace GlobalThom
set_option linter.unusedSectionVars false
attribute [local irreducible] normalEnergyProduct normalEnergyRectangle
  MatchedRoomEntryTransport.ReadingSquare.packetA
  MatchedRoomEntryTransport.ReadingSquare.systemA
open MatchedEnergyRoom NestedEvaluationVertices

open SignedSubspaceChains SignedSingular NestedNormalFlags CostalkFlagProducts NormalThomCoverCone
  SignedNormalChainComparison OriginalNormalProductComparison SingularSubdivision.Realization
variable (P₀ : calibrationPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
open NestedCarrierResolution
local notation "JJ" => FullEnergyRoomIndex (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "fullN" => normalRoomCarrier (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "L" => FullLink (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "getM" => toMatched (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
variable (S : FullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
local notation "ent₂" => fullRoomOperator (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "rs₂" => fullRoom_edges (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "off₂" => fullRoom_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "ls" => linkNodes (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "offS" => (fun l : L => small_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames (getM l))
local notation "readsS" => small_reads (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
open NestedFlagTransport SignedNormalTotalHomotopy ColorCarrier.RelativeDisks

local notation "cal₂" => fullRoom_calibrated (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "μ₂" => normalRoomChosenMark (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames
local notation "full₂" => normalRoomAtlas (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s b hf hs metric hn inj η frames
local notation "smMap" => smallThomMapOfReadingSquare readsS getM offS
local notation "lgMap" => largeThomMapOfCalibrated cal₂ (fullFlip_squared full₂ μ₂) (fullFlip_free full₂ μ₂) rs₂ off₂

/-- The small total map uses the same calibrated entries on every linked
rectangle and the original open good subset of the retained sphere. -/
theorem small_total_isIso (k : ℕ) : IsIso (HomologicalComplex.homologyMap smMap k) := by
  letI : T2Space Sphere := inferInstance
  letI : T2Space ↥retainedZeroSet := inferInstance
  letI : T2Space (TopCat.of ↥retainedZeroSet) := inferInstanceAs (T2Space ↥retainedZeroSet)
  exact smallTotalOfReadingSquare readsS getM ls (OrderHom.ext fun _ => rfl)
    (smallParameterRooms (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
    (OrderHom.ext fun _ => rfl) offS
    (fun l j => linked_small_room_chain_isIso (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S l j)
    (retained_discriminants_closed (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      metric inj η frames hR hf hs).1
    (linked_target_lower (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
    (linked_small_room_off_below (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀) k

/-- The large total map includes every retained polynomial center. Its
local normal product is the very operator used by the linked square. -/
theorem large_total_isIso (k : ℕ) : IsIso (HomologicalComplex.homologyMap lgMap k) := by
  letI : T2Space (TopCat.of (remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)) :=
    inferInstanceAs (T2Space ↥(remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R))
  exact largeTotalOfCalibrated cal₂ (fullFlip_squared full₂ μ₂) (fullFlip_free full₂ μ₂)
    rs₂ off₂ ent₂ (funext fun _ => rfl)
    (fun i j => fullRoomOperator_chain_isIso (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S i j)
    (fullEnergyRelative_open (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames)
    (fullEnergyRelative_lower (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
    (fullRoom_fills_below (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀) k

end GlobalThom

open HomologicalComplex ColorCarrier ColorCarrier.RelativeDisks

/-- The original retained subset-pair arrow in exactly the shifted
range consumed by the native good-pair sequence. No local product,
comparison map or orientation choice is an additional input. -/
theorem original_retained_shifted_thom
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (k : ℕ) (bound : k≤n/20+1) :
    IsIso ((LocalRelativeHomology.integral (cDim+k)).map (retainedSubsetPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)) := by
  obtain ⟨P₀,⟨S⟩⟩ := exists_fullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R
    hR hf hsol metric hn inj κ frames
  exact MatchedEnergyRoom.retained_from_total_evaluations (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R
    hR hf hsol metric hn inj κ frames P₀ S k bound
    (GlobalThom.small_total_isIso (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hsol metric hn inj κ frames P₀ S k)
    (GlobalThom.large_total_isIso (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hsol metric hn inj κ frames P₀ S k)

/-- In every required native degree the same zero-polynomial pair map
is an integral homology isomorphism. The lower degrees use the original
subcritical vanishing and the others use the proved Thom comparison. -/
theorem original_native_good_pair_isIso
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (k : ℕ) (low : 2≤k) (high : k≤n+2) :
    IsIso ((LocalRelativeHomology.integral k).map (nativeGoodPairArrow (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)) := by
  refine combineShiftedThom (n := n)
    (P := fun j => IsIso ((LocalRelativeHomology.integral j).map
      (nativeGoodPairArrow (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)))
    (Q := fun j => IsIso ((LocalRelativeHomology.integral j).map
      (retainedSubsetPairArrow (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R))) ?_
    (native_good_pair_of_retained_subset (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R)
    (original_retained_shifted_thom (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj κ frames hR hf hsol) k high
  intro j hj
  exact (native_subcritical_relative (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj κ frames hR hf hsol j hj).2.2

local notation "ZeroGood" => ({v : ambientGood | Prod.snd (Subtype.val v)=0})

/-- The original good zero slice has the required relative disk
contractions, and every endpoint has the same path-fiber sphere range. -/
theorem original_good_path_spheres
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols) :
    RelativeDiskContractions (n+1) ZeroGood ∧
      ∀ endpoint : ambientGood,SphereNullhomotopies (n+1) (PathFiber ZeroGood endpoint) := by
  exact original_good_path_spheres_of_comparison (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj κ frames hR hf hsol
    (original_native_good_pair_isIso (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj κ frames hR hf hsol)

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
