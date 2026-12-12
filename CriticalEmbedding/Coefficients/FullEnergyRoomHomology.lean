import CriticalEmbedding.Coefficients.FullEnergyNormalOperators
import CriticalEmbedding.Coefficients.SplitRoomHomology

/-! Homology of the actual signed product over each retained energy rectangle. -/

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

private def roomRestriction {X : Type*} (W U : Set X) : Set ↥W :=
  (Subtype.val : ↥W → X) ⁻¹' U

section MoveToRoom
open CategoryTheory CategoryTheory.Limits
open SignedSingular SingularSubdivision SingularSubdivision.Realization SingularChainComparison NormalChains
open IntegralHomologyComparison SignedNormalChainComparison NormalProductHomology
open NormalProductPatches LocalRelativeHomology NormalDisk ResidualHomologyPatch ResidualPatchOrientation
open OriginalNormalProductComparison IntegralOrientationCover

private theorem roomMoveIso {X : TopCat.{0}} {τ : X ⟶ X} {c : ℕ} {P Q : TopPair.{0}}
    (E : P ≅ Q) (A : Operator τ c P) (k : ℕ) (h : IsIso (induced A k)) :
    IsIso (induced (move E.hom A) k) := by
  letI := h
  rw [OriginalRectangleThom.induced_move E.hom A k]
  infer_instance

open FlagStarRows.ClosedIncidence NormalHomologyCostalk

private theorem splitRoomMoveIso {X : TopCat.{0}} (τ : X ⟶ X)
    {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F : V → Y} {a : V} {N : Set V} (H : ResidualCoordinates F a N) (U : Set V)
    (good : ∀ v ∈ H.chart.source, v ∈ U ↔ (H.chart v).2 ≠ 0) (radii : RadiusPair H)
    (p : X ⟶ TopCat.of (Base (F := F) (a := a) radii.s)) (χ : C(X,Sheet))
    (same : ∀ x, p (τ x) = p x) (opp : ∀ x, χ (τ x) = IntegralOrientationCover.flip (χ x))
    (c : ℕ) (pos : 0 < c) (dim : Module.finrank ℝ Y = c) (b : Module.Basis (Fin c) ℝ Y)
    (e : X ≃ₜ (TopCat.of (Base (F := F) (a := a) radii.s)) × Sheet)
    (reads : ∀ x, e x = (p x,χ x)) {Q : TopPair.{0}}
    (E : originalPair H U radii.s radii.r ≅ Q) (k : ℕ) :
    IsIso (induced (move E.hom (original H U good τ p χ same opp c pos dim
      ((SignedNormalCharts.normalRead Y pos b).symm 1) radii.hr radii.box)) k) := by
  exact roomMoveIso E _ k (SplitRoomHomology.split_rectangle_isIso τ H U good
    radii.hs radii.hr radii.box p χ same opp c pos b e reads k)

private def baseFromRealizedBad {P B T : Type} [TopologicalSpace P]
    [TopologicalSpace B] [TopologicalSpace T] (e : OpenPartialHomeomorph P B)
    (W : Set B) (G : Set W) (U A : Set P) (src : A ⊆ e.source) (keep : MapsTo e A W)
    (compat : ∀ p∈A, ∀ h : e p∈W, ((⟨e p,h⟩ : W)∈G ↔ p∈U))
    (zeroChart : {p : A // p.val∉U} ≃ₜ T) :
    {t : (Gᶜ : Set W) // t.val ∈ NormalSlicePatches.realized e W A} ≃ₜ T :=
  (MarkedRectangleRestrictions.badCoordinates U G A (NormalSlicePatches.realized e W A)
    (NormalSlicePatches.realizeChart e W A src keep)
    (fun u => (compat u.val u.property (keep u.property)).symm)).symm.trans zeroChart

private theorem roomSheetPair {B Z F T : Type} [TopologicalSpace B] [TopologicalSpace Z]
    [TopologicalSpace F] [TopologicalSpace T] {p : Z → B}
    (e : Bundle.Trivialization F p) {U : Set B} (h : U ⊆ e.baseSet)
    (f : U ≃ₜ T) (q : ↥(p ⁻¹' U)) (t : U) (he : p q.val = t.val) :
    ((e.preimageHomeomorph h).trans (f.prodCongr (Homeomorph.refl F))) q =
      (f t,(e q.val).2) := by
  change (f (e.preimageHomeomorph h q).1,(e.preimageHomeomorph h q).2) = _
  rw [e.preimageHomeomorph_apply]
  exact Prod.ext (congrArg (fun z : U => f z) (Subtype.ext he)) rfl

end MoveToRoom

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
private abbrev roomAmbientGood : Set (Sphere × Pol) :=
  {p | (∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (p.1.val i)).range) ∧
    ∀ angle : Torus (n/20),Surjective (compression p.1.val p.2 angle)}

local notation "ambientGood" => roomAmbientGood (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => (roomRestriction (X := Sphere × Pol) remaining ambientGood)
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
private def roomFullMark (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) : C(Disc,Mk) :=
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
private abbrev homologyTangentNS {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v) := inferInstance

private abbrev homologyProductNS {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v × W) := inferInstance

attribute [local instance 2200] homologyTangentNS homologyProductNS

local notation "ModelAt" => (fun t : Disc => EnergyTangentProduct (Subtype.val (At t)) × Pol)
local notation "chartAtMark" => (fun t : Disc => hemi (At t))
local notation "origin" => (fun t : Disc => ((0,PolAt t) : ModelAt t))
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) (n := n) f finrank_euclideanSpace_fin x inj)
local notation "μ" => roomFullMark (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric η frames canonical
local notation "Lift" => Atlas.PullbackTotal full μ
local notation "deckFull" => fullFlip full μ
private abbrev homologyRoomFoot : TopCat.of Lift ⟶ TopCat.of remaining :=
  fullEnergyCarrierFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "foot" => homologyRoomFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

private theorem homologyRoomFoot_deck (w : Lift) : foot (deckFull w) = foot w := rfl

local notation "footDeck" => homologyRoomFoot_deck (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

variable (H : (t : (
    let fiberSpace := normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x
    let rowSpace := J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ] fiberSpace
    let sphereSpace := EnergySphereProduct (V := EnergyColumnSpace fiberSpace) R
    let excluded := exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) (P := rowSpace) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ rowSpace)
    let visible := ({w : sphereSpace × rowSpace | (Subtype.val (Prod.fst w),Prod.snd w)∉excluded} : Set (sphereSpace × rowSpace))
    let ambientSet := roomAmbientGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
    ((roomRestriction (X := sphereSpace × rowSpace) visible ambientSet)ᶜ : Set visible))) → EnergyOrientationPatch (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R (Prod.fst (Subtype.val (Subtype.val t)))
    (Prod.snd (Subtype.val (Subtype.val t))))

private abbrev homologyRoomGuard (t : Disc) : Set (ModelAt t) :=
  fullEnergyRoomGuard (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H t

local notation "guardAt" => homologyRoomGuard (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
local notation "coordAt" => (fun t : Disc => EnergyOrientationPatch.coord (H t))
local notation "keptOpen" => (show IsOpen remaining from
  isOpen_remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj η frames hR hf hs)

local notation "Idx" => FullEnergyRoomIndex (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
open NestedNormalFlags in
private abbrev homologyRoomCarrier : Idx →o Carrier deckFull (TopCat.of remaining) :=
  RealizedAtlas.carrierNodes (B := Sphere × Pol) (J := Disc) (P := ModelAt)
      (Z := fun t : Disc => ↥((H t).germ.read.toLinearMap.ker))
      (a := origin) (res := fun t : Disc => (H t).germ.residual)
      (env := fun t : Disc => (H t).environment) remaining trueGood chartAtMark coordAt guardAt deckFull foot footDeck

local notation "carrier" => homologyRoomCarrier (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H

open IntegralOrientationCover IncidenceOrientation NormalDisk NormalHomologyDegrees
open ResidualHomologyPatch NormalHomologyCostalk DiscriminantCostalkTransport SignedNormalChainComparison
open SingularChainComparison LocalRelativeHomology OriginalNormalProductComparison SignedSubspaceChains
open SingularSubdivision.Realization NestedNormalFlags NormalCostalkEvaluation SignedSingular

local notation:max "NChart" j:max => normalChart (At j) (PolAt j) (H j)
local notation:max "place" i:max t:max => OpenPartialHomeomorph.symm (chartAtMark (i : Disc)) (Subtype.val (Subtype.val (t : Disc)))
local notation:max "rc" j:max t:max ht:max => retainedChart (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R hR (At j)
  (place j t) (Subtype.val (t : Disc)) (OpenPartialHomeomorph.right_inv (chartAtMark j) ht) keptOpen cDim
local notation:max "inside" i:max => RealizedAtlas.room (B := Sphere × Pol) (J := Disc) (P := ModelAt)
    (Z := fun t : Disc => ↥((H t).germ.read.toLinearMap.ker))
    (a := origin) (res := fun t : Disc => (H t).germ.residual)
    (env := fun t : Disc => (H t).environment) remaining trueGood chartAtMark coordAt guardAt i
local notation:max "nearZ" i:max t:max h:max => mem_interior_iff_mem_nhds.mp
    (RealizedAtlas.open_core (B := Sphere × Pol) (J := Disc) (P := ModelAt)
    (Z := fun t : Disc => ↥((H t).germ.read.toLinearMap.ker))
    (a := origin) (res := fun t : Disc => (H t).germ.residual)
    (env := fun t : Disc => (H t).environment) remaining trueGood chartAtMark coordAt guardAt i h (Subtype.property (t : Disc)))
local notation "orient" => (fun t : Disc => Orientation ((μ) t))

variable (S : FullRoomOrientation (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H)
local notation:max "X₀" i:max => TopCat.of (Prod.fst (Subtype.val (carrier i)))
local notation:max "π₀" i:max => (fun w : X₀ i => Prod.fst (Subtype.val (Subtype.val w)))
local notation:max "τ₀" i:max => SignedSubspaceChains.deck deckFull (Prod.fst (Subtype.val (carrier i))) (Subtype.property (carrier i))

local notation "χ" => fullRoomSheet (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S

variable (i : FullEnergyRoomIndex (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H)
local notation "j₀" => i.index
local notation "E₀'" => chartAtMark j₀
local notation "H₀'" => EnergyOrientationPatch.coord (H j₀)
local notation "U₀" => good (At j₀)
local notation "V₀" => inside i
local notation "A₀'" => Subtype.val (NormalHomologyCostalk.neighborhood H₀' i.radii)

local notation "base₀" => fullRoomTangent (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i
local notation "negχ" => fullRoomSheet_deck (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S i

local notation "entry" => fullRoomOperator (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S

local notation "baseDisc" => {t : Disc // Subtype.val t∈V₀}
local notation "tan" => (Base (F := (H j₀).germ.residual) (a := origin j₀) i.radii.s)
local notation "chart" => realizeChart E₀' remaining A₀' i.source i.keep

private theorem actual_matches (p : ModelAt j₀) (hp : p∈A₀') (h : E₀' p∈remaining) :
    E₀' p∈ambientGood ↔ p∈U₀ :=
  (i.good p hp h).trans ((H j₀).good _ hp.1).symm

local notation "match₀" => actual_matches (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i

def fullRoomBaseChart : baseDisc ≃ₜ tan := by
  exact baseFromRealizedBad (B := Sphere × Pol) E₀' remaining trueGood U₀ A₀' i.source i.keep match₀
    (SplitRoomHomology.zeroBase H₀' U₀ (H j₀).good i.radii)

local notation "baseChart" => fullRoomBaseChart (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i

private theorem contained (t : Disc) (ht : t.val∈V₀) : t∈S.atlas.domain j₀ :=
  S.domain j₀ t ht.1 (i.guard_inside ht.2).1

local notation "pre" => SplitRoomHomology.restrictedCover S.cover (fun w : Lift => Prod.fst (Subtype.val w))
  S.atlas.proj S.project {t : Disc | Subtype.val t∈V₀}
local notation "coordSheet" => Bundle.Trivialization.preimageHomeomorph (S.atlas.core.localTriv j₀) (s := {t : Disc | Subtype.val t∈V₀})
  (contained (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i)

include S in
def fullRoomCoordinates : X₀ i ≃ₜ tan × Sheet :=
  (pre).trans ((coordSheet).trans ((baseChart).prodCongr (Homeomorph.refl Sheet)))

local notation "roomChart" => fullRoomCoordinates (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S i

theorem fullRoomCoordinates_read (w : X₀ i) : roomChart w=(base₀ w,χ i w) := by
  exact roomSheetPair (S.atlas.core.localTriv j₀) (U := {t : Disc | Subtype.val t∈V₀})
    (contained (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i)
    baseChart (pre w) ⟨w.val.val.1,w.property⟩ (S.project w.val)

private theorem homology_codim_positive (d : ℕ) : 0 < d+1-d/20 := by omega

theorem fullRoomOperator_homology_isIso (k : ℕ) : IsIso (NormalProductHomology.induced (entry i) k) := by
  let b₀ : Module.Basis (Fin cDim) ℝ (H j₀).germ.read.ker := (NChart j₀).basis
  have positive : 0<cDim := homology_codim_positive n
  let E : originalPair H₀' U₀ i.radii.s i.radii.r ≅ neighborhoodPair trueGood V₀ :=
    RealizedRoomReadings.rectangleIso H₀' U₀ E₀' remaining trueGood i.radii i.source i.keep match₀
  exact splitRoomMoveIso (τ₀ i) H₀' U₀ (H j₀).good i.radii base₀ (χ i) (fun _ => rfl)
    negχ cDim positive (H j₀).dim b₀ roomChart
    (fullRoomCoordinates_read (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i) E k

theorem fullRoomOperator_chain_isIso (k : ℕ) :
    IsIso (homologyMap (NormalCycleTruncation.chainMap (entry i)) k) :=
  NormalCycleTruncation.chainMap_isIso (entry i) k
    (fullRoomOperator_homology_isIso (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i k)

#print axioms homologyRoomFoot
#print axioms homologyRoomFoot_deck
#print axioms homologyRoomCarrier
#print axioms roomRestriction
#print axioms roomMoveIso
#print axioms splitRoomMoveIso
#print axioms baseFromRealizedBad
#print axioms roomAmbientGood
#print axioms roomFullMark
#print axioms fullRoomBaseChart
#print axioms fullRoomCoordinates
#print axioms fullRoomCoordinates_read
#print axioms fullRoomOperator_homology_isIso
#print axioms fullRoomOperator_chain_isIso

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

