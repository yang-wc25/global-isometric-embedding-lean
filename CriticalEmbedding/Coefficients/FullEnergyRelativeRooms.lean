import CriticalEmbedding.Coefficients.FullEnergyRoomOperators
import CriticalEmbedding.Coefficients.RelativeTruncatedAugmentation

/-! The source and target augmentations use exactly the same
all-polynomial energy boxes. The good set is open by closedness of the
original compact-mark discriminant. Lower boxes are required only at
a retained loss. The two augmentations therefore apply to the very
operators that represent the local integral normal class. -/


noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1900000
set_option maxErrors 20
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 225000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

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
local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := s)

local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "remaining" => remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "ambientGood" => normalRoomAmbientGood (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => (normalRoomRestriction (X := Sphere × Pol) remaining ambientGood)
open IntegralOrientationCover ResidualOrientationCover
local notation "Disc" => normalRoomDomain (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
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
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MarkedRectangleRestrictions NormalSlicePatches NestedCarrierResolution
variable (H : normalRoomPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R)
local notation "Idx" => FullEnergyRoomIndex (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
local notation "normalRooms" => normalRoomSets (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
local notation "carrier" => normalRoomCarrier (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
open IntegralOrientationCover IncidenceOrientation NormalDisk NormalHomologyDegrees
open ResidualHomologyPatch NormalHomologyCostalk DiscriminantCostalkTransport SignedNormalChainComparison
open SingularChainComparison LocalRelativeHomology OriginalNormalProductComparison SignedSubspaceChains
open SingularSubdivision.Realization NestedNormalFlags NormalCostalkEvaluation SignedSingular NormalChains
private theorem relativeOpenOfClosed {X : Type*} [TopologicalSpace X] (U : Set X)
    (closed : IsClosed (Uᶜ : Set X)) : IsOpen U := by
  simpa only [compl_compl] using closed.isOpen_compl


private theorem relativeRoomsLower {X : Type} [TopologicalSpace X] {I : Type} [Preorder I]
    (G : Set X) (room : I →o Set X) (order : ∀ i j,room i⊆room j → i≤j)
    (inner : ∀ i (t : ↥(Gᶜ : Set X)),t.val∈room i → room i∈𝓝 t.val)
    (basis : ∀ t : ↥(Gᶜ : Set X),∀ V ∈ 𝓝 t.val,∃ i,t.val∈interior (room i) ∧ room i⊆V) :
    RelativeCarrierResolution.BadLower (M := TopCat.of X) G room :=
  AmbientBasis.finiteLower_of_inclusions
    (X := TopCat.of ↥(Gᶜ : Set X)) (B := TopCat.of X)
    (TopCat.ofHom (⟨Subtype.val,continuous_subtype_val⟩ : C(↥(Gᶜ : Set X),X)))
    room order (fun i t hit => mem_interior_iff_mem_nhds.mpr (inner i t hit)) basis

/-- The room named by the signed operator, as a subset of the original
retained sphere and polynomial parameter space. -/
def fullEnergyRelativeRooms : Idx →o Set remaining :=
  ⟨normalRooms, fun _ _ h => h⟩

local notation "Ω" => fullEnergyRelativeRooms (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H

include hR hf hs inj frames in
theorem fullEnergyRelative_open : IsOpen trueGood := by
  have closed : IsClosed ((trueGood)ᶜ : Set remaining) :=
    (retained_discriminants_closed (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R metric inj η frames hR hf hs).2
  exact relativeOpenOfClosed (X := remaining) trueGood closed


theorem fullEnergyRelative_lower :
    RelativeCarrierResolution.BadLower (M := TopCat.of remaining) trueGood Ω :=
  relativeRoomsLower (X := ↥remaining) (I := Idx) trueGood Ω (fun _ _ h => h)
    (normalRoomNear (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H)
    (normalRoomBasis (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H)

/-- This is the integral relative chain augmentation of the original
pair with every retained polynomial center allowed. -/
theorem fullEnergyRelative_augmentation (k : ℕ) :
    IsIso (homologyMap (RelativeCarrierResolution.nativeAugmentation (M := TopCat.of remaining) trueGood Ω) k) :=
  RelativeCarrierResolution.native_augmentation_isIso (M := TopCat.of remaining) trueGood Ω
    (fullEnergyRelative_open (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames)
    (fullEnergyRelative_lower (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H) k

theorem fullRoom_fills_below : RelativeCarrierResolution.FillsBelow (M := TopCat.of remaining) trueGood Ω cDim := by
  apply RelativeCarrierResolution.fillsBelow_of_localGroups (M := TopCat.of remaining) trueGood Ω cDim
  intro i k hk
  exact fullRoom_off_degree (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H i k hk.ne

/-- The actual retained polynomial family has the truncated target
required by the normal class of its codimension. -/
theorem fullEnergy_cut_augmentation (k : ℕ) :
    IsIso (homologyMap (RelativeTruncatedAugmentation.chainMap (M := TopCat.of remaining) trueGood Ω cDim) k) :=
  RelativeTruncatedAugmentation.chainMap_isIso (M := TopCat.of remaining) trueGood Ω cDim
    (fullRoom_fills_below (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H)
    (fullEnergyRelative_open (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames)
    (fullEnergyRelative_lower (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H) k

#print axioms fullEnergyRelativeRooms
#print axioms fullEnergyRelative_open
#print axioms fullEnergyRelative_lower
#print axioms fullEnergyRelative_augmentation
#print axioms fullRoom_fills_below
#print axioms fullEnergy_cut_augmentation

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
