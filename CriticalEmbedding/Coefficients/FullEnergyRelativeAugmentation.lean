import CriticalEmbedding.Coefficients.FullEnergyRoomHomology
import CriticalEmbedding.Coefficients.RelativeTruncatedAugmentation

/-! The source and target augmentations use exactly the same
all-polynomial energy boxes. The good set is open by closedness of the
original compact-mark discriminant. Lower boxes are required only at
a retained loss. The two augmentations therefore apply to the very
operators that represent the local integral normal class. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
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

private def relativeRestriction {X : Type*} (W U : Set X) : Set ↥W :=
  (Subtype.val : ↥W → X) ⁻¹' U

private theorem relativeOpenOfClosed {X : Type*} [TopologicalSpace X] (U : Set X)
    (closed : IsClosed (Uᶜ : Set X)) : IsOpen U := by
  simpa only [compl_compl] using closed.isOpen_compl

section RelativeBoxes
open CategoryTheory NestedCarrierResolution NormalHomologyCostalk NormalSlicePatches ResidualHomologyPatch
open CriticalEmbedding.Coefficients.FlagStarRows.ClosedIncidence

private theorem relativeResidualNonzero {Y : Type} [Zero Y] {u v : Y} (e : u = v) :
    u ≠ 0 ↔ v ≠ 0 := by rw [e]

private theorem relativeBoxLower
  {B : Type} [TopologicalSpace B] (W : Set B) («G» : Set W)
  {J : Type} {P Z : J → Type}
  [∀ i,NormedAddCommGroup (P i)] [∀ i,NormedSpace ℝ (P i)] [∀ i,FiniteDimensional ℝ (P i)]
  [∀ i,NormedAddCommGroup (Z i)] [∀ i,NormedSpace ℝ (Z i)] [∀ i,FiniteDimensional ℝ (Z i)]
  (e : (i : J) → OpenPartialHomeomorph (P i) B) {a : (i : J) → P i}
  {res : (i : J) → P i → Z i} {env : (i : J) → Set (P i)}
  (C : ∀ i,ResidualCoordinates (res i) (a i) (env i)) («guard» : (i : J) → Set (P i))
  (base : J → W) (src : ∀ i,a i∈(e i).source) (center : ∀ i,(e i) (a i)=(base i).val)
  (op : IsOpen W) (localGuard : ∀ i,«guard» i∈𝓝 (a i))
  (residual : ∀ i,∀ᶠ p in 𝓝 (a i),∀ h : (e i) p∈W,((⟨(e i) p,h⟩ : W)∈«G» ↔ res i p≠0))
  (onto : ∀ x : ((«G»ᶜ) : Set W), ∃ j,base j=x.val) :
  RelativeCarrierResolution.BadLower (M := TopCat.of W) «G»
    (⟨RealizedAtlas.room W «G» e C «guard»,RealizedAtlas.room_mono W «G» e C «guard»⟩ :
      RealizedAtlas.BoxIndex W «G» e C «guard» →o Set W) := by
  let «π» : TopCat.of («G»ᶜ : Set W) ⟶ TopCat.of W :=
    TopCat.ofHom (⟨Subtype.val,continuous_subtype_val⟩ : C(TopCat.of («G»ᶜ : Set W),TopCat.of W))
  have sign (i : J) : ∀ᶠ p in 𝓝 (a i),∀ h : (e i) p∈W,
      ((⟨(e i) p,h⟩ : W)∈«G» ↔ ((C i).chart p).2≠0) :=
    (residual i).mono fun p hp h =>
      (hp h).trans (relativeResidualNonzero ((C i).normal_coordinate p).symm)
  refine AmbientBasis.finiteLower_of_inclusions
    (X := TopCat.of («G»ᶜ : Set W)) (B := TopCat.of W)
    (I := RealizedAtlas.BoxIndex W «G» e C «guard»)
    «π» (RealizedAtlas.room W «G» e C «guard»)
    (fun _ _ h => h)
    (fun i t ht => RealizedAtlas.open_core W «G» e C «guard» i (q := t.val) ht t.property) ?_
  intro t U hU
  obtain ⟨j,hj⟩ := onto t
  have center_eq : base j = «π» t := hj
  obtain ⟨i,_,hi,small⟩ := RealizedAtlas.box_in_neighborhood W «G» e C «guard»
    base src center op localGuard sign j U (center_eq.symm ▸ hU)
  exact ⟨i,center_eq ▸ hi,small⟩

open CategoryTheory.Limits LocalRelativeHomology NormalHomologyDegrees

private theorem relativeBoxFills
  {B : Type} [TopologicalSpace B] (W : Set B) («G» : Set W)
  {J : Type} {P Z : J → Type}
  [∀ i,NormedAddCommGroup (P i)] [∀ i,NormedSpace ℝ (P i)] [∀ i,FiniteDimensional ℝ (P i)]
  [∀ i,NormedAddCommGroup (Z i)] [∀ i,NormedSpace ℝ (Z i)] [∀ i,FiniteDimensional ℝ (Z i)]
  (e : (i : J) → OpenPartialHomeomorph (P i) B) {a : (i : J) → P i}
  {res : (i : J) → P i → Z i} {env : (i : J) → Set (P i)}
  (C : ∀ i,ResidualCoordinates (res i) (a i) (env i)) («guard» : (i : J) → Set (P i))
  (c : ℕ) (hc : 0<c) (dim : ∀ j, Module.finrank ℝ (Z j)=c) :
  RelativeCarrierResolution.FillsBelow (M := TopCat.of W) «G»
    (⟨RealizedAtlas.room W «G» e C «guard»,RealizedAtlas.room_mono W «G» e C «guard»⟩ :
      RealizedAtlas.BoxIndex W «G» e C «guard» →o Set W) c := by
  let rooms : RealizedAtlas.BoxIndex W «G» e C «guard» →o Set W :=
    ⟨RealizedAtlas.room W «G» e C «guard»,RealizedAtlas.room_mono W «G» e C «guard»⟩
  refine RelativeCarrierResolution.fillsBelow_of_localGroups (M := TopCat.of W) «G» rooms c ?_
  intro i k hk
  have zero := NormalHomologyDegrees.original_off (Z i.index) c hc (dim i.index) k hk.ne
  have disk := NormalHomologyCostalk.model (C i.index) {p | ((C i.index).chart p).2 ≠ 0}
    (fun _ _ => Iff.rfl) i.radii k
  exact IsZero.of_iso (IsZero.of_iso zero disk)
    ((LocalRelativeHomology.integral k).mapIso
      (RealizedAtlas.realizedPairIso W «G» e C «guard» i).symm)

end RelativeBoxes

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
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "K" => physicalHeldKernelAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (x := x) («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds)
  (lo := lo) (hi := hi) (ε := ε) (δ := δ) (C := C) (code := code) (pulse := s)
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Row" => frameOptionalRow «D» raw z sf ds b x
local notation "Read" => originalNominatedRead «D» raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "Dir" => originalNominatedDirection (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "A₀" => (SparseIntegerCharacters.oldRows z)
local notation "compression" => fullEnergyCompression (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
local notation:max "good" a:max => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "except" => exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) (P := Pol)
  «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
private abbrev relativeAmbientGood : Set (Sphere × Pol) :=
  {p | (∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (p.1.val i)).range) ∧
    ∀ angle : Torus (n/20),Surjective (compression p.1.val p.2 angle)}

local notation "ambientGood" => relativeAmbientGood (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => (relativeRestriction (X := Sphere × Pol) remaining ambientGood)
local notation:max "hemi" a:max => OpenPartialHomeomorph.prod (energyProductHemisphere R hR a) (OpenPartialHomeomorph.refl Pol)
local notation "atMark" => fullEnergyMarkedRoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c

open IntegralOrientationCover ResidualOrientationCover
local notation "Disc" => ((trueGood)ᶜ : Set remaining)
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))
local notation "Orientation" => markOrientation (E := Nrm x) (V := Old x) (SparseIntegerCharacters.oldRows z) K (Fin mDim) (Fin cDim)
local notation:max "Tangent" a:max => (EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol)
local notation:max "Patch" a:max u:max => EnergyOrientationPatch (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R a u
local notation:max "normalChart" a:max u:max H:max => EnergyOrientationPatch.normChart (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R a u H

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

include hR hf hs frames in
private def relativeFullMark (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) : C(Disc,Mk) :=
  ⟨discriminantMark (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis,
    mark_continuous (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis
      (energyMarkGraph_closed (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R metric η frames hR hf hs basis)⟩

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MarkedRectangleRestrictions NormalSlicePatches NestedCarrierResolution

local notation "At" => (fun t : Disc => Prod.fst (Subtype.val (Subtype.val t)))
local notation "PolAt" => (fun t : Disc => Prod.snd (Subtype.val (Subtype.val t)))
private abbrev relativeTangentNS {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v) := inferInstance

private abbrev relativeProductNS {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v × W) := inferInstance

attribute [local instance 2200] relativeTangentNS relativeProductNS

local notation "ModelAt" => (fun t : Disc => EnergyTangentProduct (Subtype.val (At t)) × Pol)
local notation "chartAtMark" => (fun t : Disc => hemi (At t))
local notation "origin" => (fun t : Disc => ((0,PolAt t) : ModelAt t))
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) (n := n) f finrank_euclideanSpace_fin x inj)
local notation "μ" => relativeFullMark (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric η frames canonical
local notation "Lift" => Atlas.PullbackTotal full μ
local notation "deckFull" => fullFlip full μ
private abbrev relativeRoomFoot : TopCat.of Lift ⟶ TopCat.of remaining :=
  fullEnergyCarrierFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "foot" => relativeRoomFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

private theorem relativeRoomFoot_deck (w : Lift) : foot (deckFull w) = foot w := rfl

local notation "footDeck" => relativeRoomFoot_deck (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

variable (H : (t : (
    let fiberSpace := normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x
    let rowSpace := J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ] fiberSpace
    let sphereSpace := EnergySphereProduct (V := EnergyColumnSpace fiberSpace) R
    let excluded := exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) (P := rowSpace) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ rowSpace)
    let visible := ({w : sphereSpace × rowSpace | (Subtype.val (Prod.fst w),Prod.snd w)∉excluded} : Set (sphereSpace × rowSpace))
    let ambientSet := relativeAmbientGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
    ((relativeRestriction (X := sphereSpace × rowSpace) visible ambientSet)ᶜ : Set visible))) → EnergyOrientationPatch (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R (Prod.fst (Subtype.val (Subtype.val t)))
    (Prod.snd (Subtype.val (Subtype.val t))))

private abbrev relativeRoomGuard (t : Disc) : Set (ModelAt t) :=
  fullEnergyRoomGuard (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H t

local notation "guardAt" => relativeRoomGuard (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
local notation "coordAt" => (fun t : Disc => EnergyOrientationPatch.coord (H t))
local notation "keptOpen" => (show IsOpen remaining from
  isOpen_remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj η frames hR hf hs)

local notation "Idx" => FullEnergyRoomIndex (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
open NestedNormalFlags in
private abbrev relativeRoomCarrier : Idx →o Carrier deckFull (TopCat.of remaining) :=
  RealizedAtlas.carrierNodes (B := Sphere × Pol) (J := Disc) (P := ModelAt)
      (Z := fun t : Disc => ↥((H t).germ.read.toLinearMap.ker))
      (a := origin) (res := fun t : Disc => (H t).germ.residual)
      (env := fun t : Disc => (H t).environment) remaining trueGood chartAtMark coordAt guardAt deckFull foot footDeck

local notation "carrier" => relativeRoomCarrier (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H


/-- The room named by the signed operator, as a subset of the original
retained sphere and polynomial parameter space. -/
def fullEnergyRelativeRooms : Idx →o Set remaining :=
  ⟨fun i => (carrier i).val.2, fun _ _ h => ((carrier).monotone h).2⟩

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

-- Pass only the residual test to the family of boxes. Its equivalence
-- with the chart test at each center is the normal coordinate identity.
private theorem relativeResidualNear (t : Disc) :
    ∀ᶠ p in 𝓝 (origin t),∀ h : (chartAtMark t) p∈remaining,
      ((⟨(chartAtMark t) p,h⟩ : remaining)∈trueGood ↔ (H t).germ.residual p≠0) := by
  have near := fullEnergyRoom_sign (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR H t
  exact near.mono fun p hp h =>
    (hp h).trans (relativeResidualNonzero ((H t).coord.normal_coordinate p))

theorem fullEnergyRelative_lower : RelativeCarrierResolution.BadLower (M := TopCat.of remaining) trueGood Ω := by
  have src (q : Disc) : origin q ∈ (chartAtMark q).source :=
    ⟨mem_univ _,mem_univ _⟩
  have ctr (q : Disc) : chartAtMark q (origin q) = q.val.val :=
    Prod.ext (energyChart_center R hR (At q)) rfl
  exact relativeBoxLower (B := Sphere × Pol) (J := Disc) (P := ModelAt)
    (Z := fun t : Disc => ↥((H t).germ.read.toLinearMap.ker))
    (a := origin) (res := fun t : Disc => (H t).germ.residual)
    (env := fun t : Disc => (H t).environment) remaining trueGood chartAtMark coordAt guardAt
      (fun q : Disc => q.val) src ctr keptOpen
      (fullEnergyRoomGuard_near (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
        «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H)
      (relativeResidualNear (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
        «D» raw z m ρ sf θ d ds δ C ε x s c b R hR H) (fun t => ⟨t,rfl⟩)

/-- This is the integral relative chain augmentation of the original
pair with every retained polynomial center allowed. -/
theorem fullEnergyRelative_augmentation (k : ℕ) :
    IsIso (homologyMap (RelativeCarrierResolution.nativeAugmentation (M := TopCat.of remaining) trueGood Ω) k) := by
  letI : T2Space (TopCat.of remaining) := inferInstanceAs (T2Space ↥remaining)
  exact RelativeCarrierResolution.native_augmentation_isIso (M := TopCat.of remaining) trueGood Ω
    (fullEnergyRelative_open (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames)
    (fullEnergyRelative_lower (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H) k

/-- Changing from the signed resolution to its original orientation
cover and from the relative resolution to the actual subset pair keeps
the same elected local group map in each rectangle. -/
theorem fullEnergyRoom_homology_data
    (S : FullRoomOrientation (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H)
    (k : ℕ) :
    IsIso (homologyMap (augmentation deckFull carrier) k) ∧
    IsIso (homologyMap (RelativeCarrierResolution.nativeAugmentation (M := TopCat.of remaining) trueGood Ω) k) ∧
    ∀ i : Idx,IsIso (homologyMap (NormalCycleTruncation.chainMap
      (fullRoomOperator (f := f) (lo := lo) (hi := hi) (code := code)
        «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i)) k) :=
  ⟨fullEnergyRoom_augmentation (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H k,
   fullEnergyRelative_augmentation (f := f) (lo := lo) (hi := hi) (code := code)
     «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H k,
   fun i => fullRoomOperator_chain_isIso (f := f) (lo := lo) (hi := hi) (code := code)
     «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i k⟩

theorem fullRoom_fills_below : RelativeCarrierResolution.FillsBelow (M := TopCat.of remaining) trueGood Ω cDim := by
  -- The relative room is the second component of the signed carrier.
  -- Use its off-degree vanishing before applying column normalization.
  have off := fullRoom_off_degree (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
  exact RelativeCarrierResolution.fillsBelow_of_localGroups (M := TopCat.of remaining) (I := Idx)
    trueGood Ω cDim (fun i k hk => off i k hk.ne)

/-- The actual retained polynomial family has the truncated target
required by the normal class of its codimension. -/
theorem fullEnergy_cut_augmentation (k : ℕ) :
    IsIso (homologyMap (RelativeTruncatedAugmentation.chainMap (M := TopCat.of remaining) trueGood Ω cDim) k) := by
  letI : T2Space (TopCat.of remaining) := inferInstanceAs (T2Space ↥remaining)
  exact RelativeTruncatedAugmentation.chainMap_isIso (M := TopCat.of remaining) trueGood Ω cDim
    (fullRoom_fills_below (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H)
    (fullEnergyRelative_open (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames)
    (fullEnergyRelative_lower (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H) k

#print axioms relativeRoomFoot
#print axioms relativeRoomFoot_deck
#print axioms relativeRoomCarrier
#print axioms relativeRestriction
#print axioms relativeOpenOfClosed
#print axioms relativeResidualNonzero
#print axioms relativeResidualNear
#print axioms relativeBoxLower
#print axioms relativeBoxFills
#print axioms relativeAmbientGood
#print axioms relativeFullMark
#print axioms fullEnergyRelativeRooms
#print axioms fullEnergyRelative_open
#print axioms fullEnergyRelative_lower
#print axioms fullEnergyRelative_augmentation
#print axioms fullEnergyRoom_homology_data
#print axioms fullRoom_fills_below
#print axioms fullEnergy_cut_augmentation

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
