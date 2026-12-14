import CriticalEmbedding.Coefficients.NativeMatchedTransfer
import CriticalEmbedding.Coefficients.NativeMatchedSlicePush
import CriticalEmbedding.Coefficients.MatchedRoomComparisons

/-! The sign of the full primitive and its unique inverse along the slice.
Each parameter neighborhood is checked on its actual marked lift. -/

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
local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := s)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

open MovingEquationChange MarkedDerivativeNaturality MarkedNormalFrameReading
open IncidenceOrientation hiding pull
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mk" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "compression" => fullEnergyCompression (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation:max "good" a:max => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "except" => exceptionalOriginalSet (f := f) (lo := lo) (hi := hi) (code := code) (P := Pol) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => rectangleAmbientGood (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)
local notation:max "hemi" a:max => OpenPartialHomeomorph.prod (energyProductHemisphere R hR a) (OpenPartialHomeomorph.refl Pol)

open IntegralOrientationCover
local notation "Disc" => ((trueGood)ᶜ : Set remaining)
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))
local notation "Orientation" => markOrientation (E := Nrm x) (V := Old x) (SparseIntegerCharacters.oldRows z) K (Fin mDim) (Fin cDim)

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
local notation "smallDisc" => ((smallGood)ᶜ : Set ↥retainedZeroSet)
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

variable (T : MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames)
local notation "H" => T.physical
local notation "a" => T.center.val.val
local notation "eL" => hemi a
local notation "j₀" => T.boxes.target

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

local notation "sliceAt" => energySliceGerm (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "sliceB" => sliceBijective (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "prim₁" => smallEnergyPrimitive (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S

theorem fullPrimitive_flip (w : X₂) : prim₂ (υ w)= -prim₂ w := by
  exact calibrationSign (B := ↥Disc) (X := Mk) (I := Mk)
    (L := fun v : Mk => ↥(Orientation v))
    (gL := fun v => AddSubgroup.toAddCommGroup (Orientation v))
    (N := fun t : ↥Disc => ↥(costalk trueGood t.val cDim))
    (gN := fun t => AddSubgroup.toAddCommGroup (costalk trueGood t.val cDim))
    full μ S.coefficient w

local notation "negativeLarge" => fullPrimitive_flip (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S

theorem smallPrimitive_flip (w : X₁) : prim₁ (τ w)= -prim₁ w := by
  exact germNegative (sliceAt (π₁ w)) cDim (sliceB w) (prim₂ (φ (τ w))) (prim₂ (φ w)) (negativeLarge (φ w))

theorem small_sheet_near (w : (smallN T).val.1) : (smallN T).val.2∈𝓝 (π₁ w.val) :=
  (regions_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T
    w.val.val.1 w.property).1

theorem large_sheet_near (w : (largeN T).val.1) : (largeN T).val.2∈𝓝 (π₂ w.val) := by
  exact calibrationNear (H).big (good a) (H).target_good j₀ eL remaining ambientGood T.boxes.keepLarge
    (fun y hy => ⟨fun h => ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R ((eL) y).1 ((eL) y).2 (T.boxes.keepLarge hy)).1,h⟩,And.right⟩)
    w.val.val.1.val w.val.val.1.property w.property.1

end MatchedEnergyRoom

#print axioms MatchedEnergyRoom.fullPrimitive_flip
#print axioms MatchedEnergyRoom.smallPrimitive_flip
#print axioms MatchedEnergyRoom.small_sheet_near
#print axioms MatchedEnergyRoom.large_sheet_near

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
