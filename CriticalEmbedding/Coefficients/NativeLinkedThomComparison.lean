import CriticalEmbedding.Coefficients.NativeLinkedEvaluation
import CriticalEmbedding.Coefficients.NativeLinkedRoomHomology
import CriticalEmbedding.Coefficients.NativeLinkedRelativeAugmentation
import CriticalEmbedding.Coefficients.RelativeVerticalTruncation
import CriticalEmbedding.Coefficients.RetainedMarkArrow
import CriticalEmbedding.Coefficients.NativeDeletedMarkComparison
import CriticalEmbedding.Coefficients.RetainedThomHomology

/-! The original Thom comparison uses the saturated small rectangles and
the full all-polynomial rectangles. Both augmentations begin with the
same marked chains and the comparison is the true retained inclusion. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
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
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J]
  (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := s)
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)
local notation "Mk" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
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

local notation "Disc" => ((trueGood)ᶜ : Set remaining)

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
local notation "smallDisc" => ((smallGood)ᶜ : Set ↥retainedZeroSet)
open MarkedRectangleRestrictions MatchedNormalCarriers NormalSlicePatches
  CategoryTheory.Limits NormalHomologyDegrees LocalRelativeHomology NormalChains
local notation "inclP" => rectangleZeroInclusion (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "inclD" => calibrationInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) f finrank_euclideanSpace_fin x inj)
local notation "μ" => calibrationMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames
local notation "ν" => ContinuousMap.comp μ inclD
local notation "φ" => TopCat.ofHom (globalLift full ν μ inclD (fun _ => rfl))
local notation "τ" => fullFlip full ν
local notation "υ" => fullFlip full μ

namespace MatchedEnergyRoom

open NestedEvaluationVertices RetainedThomHomology

local notation "Z" => MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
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

local notation "πD" => (TopCat.ofHom (⟨fun w : X₁ => Prod.fst (Subtype.val w),
  continuous_fst.comp continuous_subtype_val⟩ : C(X₁,smallDisc)))
local notation "feet" => footprint (f := f) (lo := lo) (hi := hi) (code := code)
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
local notation "ent₂" => fullRoomOperator (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "sys₁" => calibratedSmallSystem (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "rs₂" => fullRoom_edges (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "off₂" => fullRoom_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "sys₂" => NestedFlagTransport.elected υ trueGood fullN
  (fullFlip_squared full μ) (fullFlip_free full μ) ent₂ rs₂ off₂

local notation "ls" => linkNodes (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "roomS" => smallParameterRooms (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "N" => comparisonNodes (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "neS" => small_sheet_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "footS" => (fun l : L => neS (getM l))
local notation "entryS" => (fun l : L => ent₁ (getM l))
local notation "roundS" => fullFlip_squared full ν
local notation "freeS" => fullFlip_free full ν
local notation "offS" => (fun l : L => small_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames (getM l))
open NestedFlagTransport SignedNormalTotalHomotopy ColorCarrier.RelativeDisks

theorem linked_small_room_off_below (l : L) (k : ℕ) (below : k<cDim) :
    IsZero (NormalChains.Group (region τ smallGood (ls l)) k) :=
  IsZero.of_iso (NormalHomologyDegrees.original_off (show Z from getM l).physical.germ.read.toLinearMap.ker cDim
    (Nat.sub_pos_of_lt (Nat.lt_succ_of_le (Nat.div_le_self n 20)))
    (show Z from getM l).physical.dimension k below.ne)
    (smallRoomRead (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames (getM l) k)

def smallCutIso (k : ℕ) := RelativeCarrierResolution.cutHomologyIso (M := TopCat.of ↥retainedZeroSet) smallGood roomS cDim
  (RelativeCarrierResolution.fillsBelow_of_localGroups (M := TopCat.of ↥retainedZeroSet) smallGood roomS cDim
    (linked_small_room_off_below (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)) k

def linkedSmallEdges (i j : L) (ij : i≤j) :
    Comparison (upperEdge τ smallGood ls entryS ij) (lowerEdge τ smallGood ls entryS ij) :=
  CostalkFlagProducts.edge τ smallGood π₁ cDim prim₁ ls footS entryS
    (fun l => small_reads (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S (getM l))
    roundS freeS offS i j ij

local notation "edges" => linkedSmallEdges (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "sysS" => elected τ smallGood ls roundS freeS entryS edges offS
local notation "id₁" => (𝟙 (TopCat.of X₁))
local notation "id₂" => (𝟙 (TopCat.of remaining))
local notation "idL" => (OrderHom.id : L →o L)
local notation "comm₁" => (show τ ≫ id₁=id₁ ≫ τ from TopCat.ext fun _ => rfl)
local notation "comm₂" => (show τ ≫ φ=φ ≫ υ from TopCat.ext fun _ => rfl)
local notation "pres" => (show MapsTo inclP smallGood trueGood from fun _ h => h)
local notation "pres₂" => (show MapsTo id₂ trueGood trueGood from fun _ h => h)
local notation "send₁" => (fun (l : L) => (show MapsTo id₁ (Prod.fst (Subtype.val (N l))) (Prod.fst (Subtype.val (ls l))) from fun _ h => h))
local notation "send₂" => evaluationSends (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "land₁" => evaluationLands (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "land₂" => (fun (l : L) => (show MapsTo id₂ (Prod.snd (Subtype.val (fullN (getF l)))) (Prod.snd (Subtype.val (N l))) from fun _ h => h))
local notation "v₁" => onCover τ N τ ls idL id₁ send₁
local notation "v₂" => onCover τ N υ fullN getF φ send₂
local notation "p₁" => parameterArrow τ trueGood N τ smallGood ls idL inclP pres land₁
local notation "p₂" => parameterArrow τ trueGood N υ trueGood fullN getF id₂ pres₂ land₂
local notation "lv" => onCover_deck τ N τ ls idL id₁ comm₁ send₁
local notation "rv" => onCover_deck τ N υ fullN getF φ comm₂ send₂
local notation "va" => (fun (i : L) => NormalThomCoverCone.pull (v₁ i) (lv i) (move (p₁ i) (entryS i)))
local notation "vb" => (fun (i : L) => NormalThomCoverCone.pull (v₂ i) (rv i) (move (p₂ i) (ent₂ (getF i))))
local notation "As" => along τ trueGood N τ smallGood ls idL id₁ comm₁ inclP pres send₁ land₁ sysS
local notation "Al" => along τ trueGood N υ trueGood fullN getF φ comm₂ id₂ pres₂ send₂ land₂ sys₂
local notation "tS" => NestedResolutionMaps.totalMap τ τ N ls idL id₁ send₁ comm₁
local notation "tL" => NestedResolutionMaps.totalMap τ υ N fullN getF φ send₂ comm₂
local notation "smMap" => NestedThomEvaluation.chainMap τ smallGood ls roundS freeS entryS edges offS
local notation "lgMap" => NestedThomEvaluation.chainMap υ trueGood fullN (fullFlip_squared full μ) (fullFlip_free full μ)
  ent₂ rs₂ off₂
local notation "slicePair" => retainedSubsetPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "pushP" => NormalCycleTruncation.pairMap (c := cDim) slicePair

def saturated_chain_homotopy : _root_.Homotopy (tS ≫ smMap ≫ pushP) (tL ≫ lgMap) := by
  let H₀ := homotopy_from_vertices τ trueGood N As Al roundS freeS (fun l => off₂ (getF l)) va vb
    (evaluationAlongZero τ trueGood N τ smallGood ls idL id₁ comm₁ inclP pres send₁ land₁
      sysS entryS (NestedFlagTransport.elected_vertex τ smallGood ls roundS freeS entryS edges offS))
    (evaluationAlongZero τ trueGood N υ trueGood fullN getF φ comm₂ id₂ pres₂ send₂ land₂
      sys₂ ent₂ (NestedFlagTransport.elected_vertex υ trueGood fullN (fullFlip_squared full μ)
        (fullFlip_free full μ) ent₂ rs₂ off₂))
    (fun i => linkedVertex (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S i)
  have smallSquare := NestedEvaluationNaturality.chain_square τ trueGood τ smallGood N ls idL id₁ comm₁ inclP pres send₁ land₁ sysS
  have largeSquare := NestedEvaluationNaturality.chain_square τ trueGood υ trueGood N fullN getF φ comm₂ id₂ pres₂ send₂ land₂ sys₂
  have ident : NestedEvaluationNaturality.ambientPair trueGood trueGood id₂ pres₂=𝟙 (TopPair.ofSubset (X := TopCat.of remaining) trueGood) := by
    refine evaluationPairEq _ _ ?_
    exact TopCat.ext fun _ => rfl
  exact saturatedTransport H₀ smallSquare largeSquare
    (SignedNormalTotals.elected_map τ smallGood ls roundS freeS entryS edges offS)
    (SignedNormalTotals.elected_map υ trueGood fullN (fullFlip_squared full μ)
      (fullFlip_free full μ) ent₂ rs₂ off₂)
    (actual_pair (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R) ident

theorem mixed_resolution_augmentation (k : ℕ) : IsIso (HomologicalComplex.homologyMap (augmentation τ N) k) := by
  letI : T2Space Sphere := inferInstance
  letI : T2Space ↥retainedZeroSet := inferInstance
  letI : T2Space ↥smallDisc := inferInstance
  exact AmbientBasis.ambient_augmentation_of_lower
    (X := TopCat.of X₁) (B := TopCat.of ↥smallDisc) (M := TopCat.of remaining) (I := L)
    τ πD (fun _ => rfl) (fun w : L => feet (getM w)) N
    (fun _ => rfl) (linked_finite_lower (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀) k

theorem small_resolution_isIso (k : ℕ) : IsIso (HomologicalComplex.homologyMap tS k) := by
  have srcIso := mixed_resolution_augmentation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ k
  have dstIso := link_augmentation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ k
  have eq := NestedResolutionMaps.augmentation_square τ τ N ls idL id₁ send₁ comm₁
  exact resolutionIsoOfSquare k eq srcIso dstIso
    (resolutionIsoAtIdentity k (SignedChainComplex.mapComplex_id τ comm₁))

theorem marked_inclusion_isIso (k : ℕ) (bound : k≤n/20+1) :
    IsIso (HomologicalComplex.homologyMap (SignedChainComplex.mapComplex τ υ φ comm₂) k) := by
  let T₀ := full
  let «π» : C(T₀.Total,Mk) := ⟨T₀.proj,T₀.isCoveringMap.continuous⟩
  let flip₀ : C(T₀.Total,T₀.Total) := ⟨T₀.deck,T₀.continuous_deck⟩
  let overBase : ∀ o,«π» (flip₀ o)=«π» o := fun _ => rfl
  let d₀ := smallPullbackDeck (E := Nrm x) (V := Old x)
    (SparseIntegerCharacters.oldRows z) K Rows c R «π» flip₀ overBase
  let e₀ := pullbackDeck (E := Nrm x) (V := Old x)
    (SparseIntegerCharacters.oldRows z) K Rows c R «π» flip₀ overBase
  let inclusion := TopCat.ofHom (pullbackSmallEquiv (E := Nrm x) (V := Old x)
    (SparseIntegerCharacters.oldRows z) K Rows c R «π»).toFun
  let dom := MarkedPullback (E := Nrm x) (V := Old x)
    (SparseIntegerCharacters.oldRows z) K Rows c R «π»
  let little₀ := {t : dom // PullbackSmall (E := Nrm x) (V := Old x)
    (SparseIntegerCharacters.oldRows z) K Rows c R «π» t}
  let A : Set little₀ := {t | (t.val.val.1.val.2.1,t.val.val.1.val.2.2)∉except}
  let B : Set dom := {t | (t.val.1.val.2.1,t.val.1.val.2.2)∉except}
  let iA : SignedExcision.Invariant d₀ A := fun _ => Iff.rfl
  let iB : SignedExcision.Invariant e₀ B := fun _ => Iff.rfl
  let keep : MapsTo inclusion A B := fun _ h => h
  let inclEquiv := pullbackDeck_forward (E := Nrm x) (V := Old x)
    (SparseIntegerCharacters.oldRows z) K Rows c R «π» flip₀ overBase
  have fee : k+1 < n+6-cDim := marked_degree_room (n := n) bound
  exact transferOnRetained (R := T₀.Total) d₀ e₀ inclusion inclEquiv A B iA iB keep τ υ φ comm₂
    (fun t : A => t.val.val.val.2) (fun t : B => t.val.val.2)
    (fun u : X₁ => u.val.2) (fun v : X₂ => v.val.2) k
    (original_retained_orientation_homology
      (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj η frames hR hf hs k fee)
    (retained_mark_arrow_square
      (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric η frames T₀ canonical)

theorem large_resolution_isIso (k : ℕ) (bound : k≤n/20+1) :
    IsIso (HomologicalComplex.homologyMap tL k) := by
  have srcIso := mixed_resolution_augmentation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ k
  have dstIso : IsIso (HomologicalComplex.homologyMap (augmentation υ fullN) k) :=
    fullEnergyRoom_augmentation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ k
  have mapIso₀ := marked_inclusion_isIso (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames k bound
  have eq := NestedResolutionMaps.augmentation_square τ υ N fullN getF φ send₂ comm₂
  exact resolutionIsoOfSquare k eq srcIso dstIso mapIso₀

/-- Only the two total evaluations of the elected geometric normal products
remain in this original comparison. All transport maps and their degree
range are determined by the original retained energy data. -/
theorem retained_from_total_evaluations (k : ℕ) (bound : k≤n/20+1)
    (smallIso : IsIso (HomologicalComplex.homologyMap smMap k)) (largeIso : IsIso (HomologicalComplex.homologyMap lgMap k)) :
    IsIso ((LocalRelativeHomology.integral (cDim+k)).map slicePair) := by
  have hsMap := small_resolution_isIso (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ k
  have hlMap := large_resolution_isIso (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ k bound
  exact retainedOfHomotopy slicePair cDim k tS smMap tL lgMap hsMap smallIso hlMap largeIso
    (saturated_chain_homotopy (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S)

end MatchedEnergyRoom
#print axioms MatchedEnergyRoom.saturated_chain_homotopy
#print axioms MatchedEnergyRoom.marked_inclusion_isIso
#print axioms MatchedEnergyRoom.retained_from_total_evaluations
#print axioms MatchedEnergyRoom.linked_small_room_off_below
#print axioms MatchedEnergyRoom.smallCutIso
#print axioms MatchedEnergyRoom.linkedSmallEdges
#print axioms MatchedEnergyRoom.mixed_resolution_augmentation
#print axioms MatchedEnergyRoom.small_resolution_isIso
#print axioms MatchedEnergyRoom.large_resolution_isIso
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
