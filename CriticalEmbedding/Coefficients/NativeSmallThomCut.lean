import CriticalEmbedding.Coefficients.NativeLinkedRelativeAugmentation
import CriticalEmbedding.Coefficients.NativeMatchedSlicePrimitives
import CriticalEmbedding.Coefficients.RelativeTruncatedAugmentation

/-! The truncated augmentation of the retained zero-polynomial slice.
The local groups below the normal degree vanish.  The augmentation
on untruncated linked rooms in degree c+k therefore supplies the
augmentation on the actual cut in degree k. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 225000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

section Cut

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open LocalRelativeHomology SingularChainComparison RelativeCarrierResolution

private theorem normalRoomBelow (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (c : ℕ) (pos : 0 < c) (dim : Module.finrank ℝ Y = c)
    (k : ℕ) (below : k < c) {A : ModuleCat.{0} ℤ}
    (e : A ≅ (integral k).obj (normalPair Y)) : IsZero A :=
  IsZero.of_iso (NormalHomologyDegrees.original_off Y c pos dim k below.ne) e

-- Cancel the target cycle-truncation isomorphism in the original
-- augmentation square. Only the single unshifted degree is used.
private theorem cutFromAugmentation {M : TopCat.{0}} (G : Set M)
    {I : Type} [Preorder I] (N : I →o Set M) (c k : ℕ)
    (source : (cutTotal G N c).homology k ≅ (total G N).homology (c+k))
    (square : homologyMap (RelativeTruncatedAugmentation.chainMap G N c) k ≫
        (NormalCycleTruncation.homologyIso (TopPair.ofSubset G) c k).hom =
      source.hom ≫ homologyMap (RelativeTruncatedAugmentation.direct G N) (c+k) ≫
        (relativeHomologyIso (TopPair.ofSubset G) (c+k)).hom)
    (aug : IsIso (homologyMap (nativeAugmentation G N) (c+k))) :
    IsIso (homologyMap (RelativeTruncatedAugmentation.chainMap G N c) k) := by
  letI := aug
  letI : IsIso (homologyMap (RelativeTruncatedAugmentation.direct G N) (c+k)) := by
    unfold RelativeTruncatedAugmentation.direct
    rw [homologyMap_comp]
    infer_instance
  let e := NormalCycleTruncation.homologyIso (TopPair.ofSubset G) c k
  have read : homologyMap (RelativeTruncatedAugmentation.chainMap G N c) k =
      source.hom ≫ homologyMap (RelativeTruncatedAugmentation.direct G N) (c+k) ≫
        (relativeHomologyIso (TopPair.ofSubset G) (c+k)).hom ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    simp only [Category.assoc, e.inv_hom_id, Category.comp_id]
    exact square
  rw [read]
  infer_instance

end Cut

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
-- Some maps use the explicit symmetric square, others its bundle fiber.
-- Keep the model instances without registering square topology for every type.
private abbrev operatorModelNorm : NormedAddCommGroup (SymmetricSquare E₀) :=
  squareNorm (U := E₀)
private abbrev operatorModelSpace : NormedSpace ℝ (SymmetricSquare E₀) :=
  inferInstance
private abbrev operatorModelFinite : FiniteDimensional ℝ (SymmetricSquare E₀) :=
  inferInstance
end StressFiberNorms
attribute [local instance] operatorModelNorm operatorModelSpace operatorModelFinite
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

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "except" => exceptionalOriginalSet (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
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

namespace MatchedEnergyRoom

open NestedNormalFlags

variable (P₀ : calibrationPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
local notation "L" => FullLink (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "getM" => toMatched (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "ls" => linkNodes (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "roomS" => smallParameterRooms (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀

/-- The group is computed on the original normal pair of the matched
chart. The same chart dimension works for every linked refinement. -/
theorem linked_small_room_off_below (l : L) (k : ℕ) (below : k < cDim) :
    IsZero (NormalChains.Group (region τ smallGood (ls l)) k) := by
  let T : MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames := getM l
  let H := MatchedEnergyRoom.physical T
  exact normalRoomBelow H.germ.read.toLinearMap.ker cDim
    (Nat.sub_pos_of_lt (Nat.lt_succ_of_le (Nat.div_le_self n 20)))
    H.dimension k below
    (smallRoomRead (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T k)

local notation "fills" => RelativeCarrierResolution.fillsBelow_of_localGroups
  (M := TopCat.of ↥retainedZeroSet) (I := L) smallGood roomS cDim
  (linked_small_room_off_below (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)

def smallCutIso (k : ℕ) := RelativeCarrierResolution.cutHomologyIso
  (M := TopCat.of ↥retainedZeroSet) (I := L) smallGood roomS cDim fills k

/-- On the saturated small rectangles, the truncated target map is an
isomorphism even in degree zero, where the first group consists of cycles. -/
theorem linked_cut_augmentation (k : ℕ) :
    IsIso (HomologicalComplex.homologyMap (RelativeTruncatedAugmentation.chainMap
      (M := TopCat.of ↥retainedZeroSet) (I := L) smallGood roomS cDim) k) :=
  cutFromAugmentation (M := TopCat.of ↥retainedZeroSet) (I := L) smallGood roomS cDim k
    (smallCutIso (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ k)
    (RelativeTruncatedAugmentation.homology_square
      (M := TopCat.of ↥retainedZeroSet) (I := L) smallGood roomS cDim fills k)
    (linked_target_augmentation (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ (cDim+k))

#print axioms linked_small_room_off_below
#print axioms smallCutIso
#print axioms linked_cut_augmentation
end MatchedEnergyRoom
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
