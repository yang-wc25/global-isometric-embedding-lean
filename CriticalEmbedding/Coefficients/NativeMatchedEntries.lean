import CriticalEmbedding.Coefficients.NativeMatchedSheets

/-! Read a fixed costalk class in every admissible target neighborhood.
Pull local constancy back through the same isomorphism of rooms to obtain
signed operators and a comparison on each matched rectangle. -/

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

open MatchedRoomComparisons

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

private theorem calibrationLargeStable :
    CostalkFlagProducts.StableRead (X := TopCat.of X₂) (P := TopCat.of remaining)
    trueGood π₂ cDim prim₂ :=
  fullEnergyPrimitive_stable (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

local notation "stable₂" => calibrationLargeStable (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "pres" => ((fun _ h => h) : MapsTo inclP smallGood trueGood)
local notation "prim₁" => smallEnergyPrimitive (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S

local notation "negativeLarge" => fullPrimitive_flip (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S

local notation "negativeSmall" => smallPrimitive_flip (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S

local notation "ne₁" => small_sheet_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "ne₂" => large_sheet_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation:max "v₁" i:max => (fun w : ↥((smallN (i : Idx)).val.1 : Set X₁) => CostalkFlagProducts.value (X := TopCat.of X₁) (P := TopCat.of ↥retainedZeroSet)
    smallGood π₁ cDim prim₁ (Subtype.val w)
    (Prod.snd (Subtype.val (smallN (i : Idx)))) (ne₁ i w))
local notation:max "v₂" i:max => (fun w : ↥((largeN (i : Idx)).val.1 : Set X₂) => CostalkFlagProducts.value (X := TopCat.of X₂) (P := TopCat.of remaining)
    trueGood π₂ cDim prim₂ (Subtype.val w)
    (Prod.snd (Subtype.val (largeN (i : Idx)))) (ne₂ i w))
local notation "inc" => enterSmall τ υ φ inclP F smallGood trueGood pres
local notation "lifted" => enterLarge τ υ φ inclP F
local notation "commutes" => enter_commutes τ υ φ inclP F (TopCat.ext fun _ => rfl)

local notation "calibrationPushAt" => calibrationPush (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

-- The linked full room can be strictly larger than the matched target.
-- Keep only the two conditions on that room used by the original germ.
theorem value_square_into (i : Idx) (W : Set remaining)
    (land : MapsTo inclP (smallN i).val.2 W)
    (w : (smallN i).val.1) (nW : W ∈ 𝓝 (π₂ (φ w.val))) :
    (integral cDim).map (NormalSlicePatches.onPatch (inclP).hom pres land) (v₁ i w) =
      CostalkFlagProducts.value (X := TopCat.of X₂) (P := TopCat.of remaining)
        trueGood π₂ cDim prim₂ (φ w.val) W nW := by
  exact CostalkFlagProducts.image_value
    (X := TopCat.of X₁) (P := TopCat.of ↥retainedZeroSet)
    (Y := TopCat.of X₂) (M := TopCat.of remaining)
    smallGood π₁ cDim prim₁ trueGood π₂ prim₂
    φ inclP (fun _ => rfl) pres calibrationPushAt (smallN i).val.2 W land
    w.val (ne₁ i w) nW

theorem value_square (i : Idx) (w : (smallN i).val.1) :
    (integral cDim).map (inc i) (v₁ i w)=v₂ i (lifted i w) :=
  value_square_into (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
    i (largeN i).val.2 (F i).parameter_maps w (ne₂ i (lifted i w))

theorem large_read_near (i : Idx) (w : (largeN i).val.1) : ∀ᶠ u in 𝓝 w,v₂ i u=v₂ i w :=
  CostalkFlagProducts.locally_in_room (X := TopCat.of X₂) (P := TopCat.of remaining)
    trueGood π₂ cDim prim₂ stable₂
    (⟨Subtype.val,continuous_subtype_val⟩ : C((largeN i).val.1,X₂))
    (largeN i).val.2 (ne₂ i) w

local notation "valueAt" => value_square (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "fixedLarge" => large_read_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S

theorem small_read_near (i : Idx) (w : (smallN i).val.1) : ∀ᶠ u in 𝓝 w,v₁ i u=v₁ i w :=
  locallyFromRoomSquare (X := TopCat.of (smallN i).val.1) (Y := TopCat.of (largeN i).val.1)
    (P := region τ smallGood (smallN i)) (Q := region υ trueGood (largeN i))
    cDim (inc i) (lifted i) (v₁ i) (v₂ i) (valueAt i)
    (inclusion_isIso (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames i cDim) (fixedLarge i) w

local notation "e₁" => smallNumber (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "e₂" => largeNumber (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation:max "d₁" i:max => SignedSubspaceChains.deck τ (Prod.fst (Subtype.val (smallN (i : Idx)))) (Subtype.property (smallN (i : Idx)))
local notation:max "d₂" i:max => SignedSubspaceChains.deck υ (Prod.fst (Subtype.val (largeN (i : Idx)))) (Subtype.property (largeN (i : Idx)))

local notation "fixedSmall" => small_read_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "oddSmall" => (fun (i : Idx) (w : ↥((smallN i).val.1 : Set X₁)) =>
  negativeAtRoom (G := smallGood) («p» := π₁ (Subtype.val w)) (k := cDim)
    (negativeSmall (Subtype.val w)) ⟨Prod.snd (Subtype.val (smallN i)),ne₁ i w⟩)
local notation "oddLarge" => (fun (i : Idx) (w : ↥((largeN i).val.1 : Set X₂)) =>
  negativeAtRoom (G := trueGood) («p» := π₂ (Subtype.val w)) (k := cDim)
    (negativeLarge (Subtype.val w)) ⟨Prod.snd (Subtype.val (largeN i)),ne₂ i w⟩)

include S in
def calibratedSmall (i : Idx) : Operator (d₁ i) cDim (region τ smallGood (smallN i)) :=
  roomEntry (X := TopCat.of X₁) (P := TopCat.of ↥retainedZeroSet) (I := Idx)
    τ smallGood π₁ cDim prim₁ smallN ne₁ e₁ fixedSmall oddSmall i

include S in
def calibratedLarge (i : Idx) : Operator (d₂ i) cDim (region υ trueGood (largeN i)) :=
  roomEntry (X := TopCat.of X₂) (P := TopCat.of remaining) (I := Idx)
    υ trueGood π₂ cDim prim₂ largeN ne₂ e₂ fixedLarge oddLarge i

local notation "ent₁" => calibratedSmall (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "ent₂" => calibratedLarge (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S

theorem small_reads : Calibrated (X := TopCat.of X₁) (P := TopCat.of ↥retainedZeroSet) (I := Idx)
    τ smallGood π₁ cDim prim₁ smallN ne₁ ent₁ := by
  exact roomEntriesRead (X := TopCat.of X₁) (P := TopCat.of ↥retainedZeroSet) (I := Idx)
    τ smallGood π₁ cDim prim₁ smallN ne₁ e₁ fixedSmall oddSmall

theorem large_reads : Calibrated (X := TopCat.of X₂) (P := TopCat.of remaining) (I := Idx)
    υ trueGood π₂ cDim prim₂ largeN ne₂ ent₂ := by
  exact roomEntriesRead (X := TopCat.of X₂) (P := TopCat.of remaining) (I := Idx)
    υ trueGood π₂ cDim prim₂ largeN ne₂ e₂ fixedLarge oddLarge

local notation "above₁" => small_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "above₂" => original_room_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "vs" => small_reads (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "vl" => large_reads (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "round₁" => fullFlip_squared full ν
local notation "free₁" => fullFlip_free full ν
local notation "round₂" => fullFlip_squared full μ
local notation "free₂" => fullFlip_free full μ

def vertex_homotopy (i : Idx) : Comparison (move (c := cDim) (inc i) (ent₁ i))
    (NormalThomCoverCone.pull (c := cDim) (lifted i) (commutes i) (ent₂ i)) := by
  exact compareRoomEntries (X := TopCat.of (smallN i).val.1) (Y := TopCat.of (largeN i).val.1)
    (P := region τ smallGood (smallN i)) (Q := region υ trueGood (largeN i))
    («τ» := d₁ i) («υ» := d₂ i) (k := cDim) (inc i) (lifted i) (commutes i) (ent₁ i) (ent₂ i) (v₁ i) (v₂ i)
    (vs i) (vl i) (valueAt i)
    (fun w => Subtype.ext (round₁ w.val))
    (fun w eq => free₁ w.val (congrArg Subtype.val eq)) (above₂ i)

end MatchedEnergyRoom

#print axioms MatchedEnergyRoom.value_square_into
#print axioms MatchedEnergyRoom.value_square
#print axioms MatchedEnergyRoom.large_read_near
#print axioms MatchedEnergyRoom.small_read_near
#print axioms MatchedEnergyRoom.calibratedSmall
#print axioms MatchedEnergyRoom.calibratedLarge
#print axioms MatchedEnergyRoom.small_reads
#print axioms MatchedEnergyRoom.large_reads
#print axioms MatchedEnergyRoom.vertex_homotopy

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
