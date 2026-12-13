import CriticalEmbedding.Coefficients.NativeMatchedRefinements
import CriticalEmbedding.Coefficients.NativeMatchedRoomIso
import CriticalEmbedding.Coefficients.FullEnergyNormalOperators
import CriticalEmbedding.Coefficients.CostalkVertexOperators
import CriticalEmbedding.Coefficients.NativeEnergySliceCostalk

/-! The zero-polynomial slice carries the unique original costalk class
whose image is the full parameter orientation of the same sheet. These
classes calibrate both sides of every matched rectangle, point by point. -/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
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

section AbstractCalibration

open CategoryTheory CategoryTheory.Limits NormalHomologyCostalk LocalRelativeHomology
  SignedSubspaceChains SignedSingular NestedNormalFlags CostalkFlagProducts
  SignedNormalChainComparison OriginalNormalProductComparison NormalThomCoverCone
  SingularSubdivision.Realization

private theorem negativeCoefficient {I : Type*} (L : I → Type*) [grp : ∀ i,AddCommGroup (L i)]
    {A : Type*} [AddCommGroup A] {i j : I} (h : i = j) (e : L j ≃+ A) (x y : L i)
    (eq : x = -y) :
    e (Eq.ndrec (motive := L) x h) = -e (Eq.ndrec (motive := L) y h) := by
  cases h
  exact (congrArg e eq).trans (map_neg e y)

section CalibrationCover

open IntegralOrientationCover

-- Prove the sign before specializing the mark and its costalk subgroup.
private theorem calibrationSign {B X I : Type*} [TopologicalSpace X] [TopologicalSpace B]
    {L : X → Type*} [gL : ∀ x, AddCommGroup (L x)]
    {N : B → Type*} [gN : ∀ t, AddCommGroup (N t)]
    (T : Atlas (ι := I) L) (p : B → X) (ξ : ∀ t, L (p t) ≃+ N t)
    (w : Atlas.PullbackTotal T p) :
    let read : (u : Atlas.PullbackTotal T p) → N u.val.1 := fun u =>
      ξ u.val.1 (Eq.ndrec (motive := L) (T.primitive u.val.2).val u.property.symm)
    read (Atlas.pullbackNeg T p w) = -read w :=
  negativeCoefficient L w.property.symm (ξ w.val.1)
    (T.primitive (T.deck w.val.2)).val (T.primitive w.val.2).val (T.deck_primitive w.val.2)

open FlagStarRows.ClosedIncidence NormalSlicePatches

private theorem calibrationNear {P Y X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [TopologicalSpace X]
    {K₁ : P → Y} {v : P} {O : Set P} (coord : ResidualCoordinates K₁ v O)
    (A : Set P) (punctured : ∀ u∈coord.chart.source,u∈A ↔ (coord.chart u).2≠0) (i : RadiusPair coord)
    (e : OpenPartialHomeomorph P X) (W G : Set X) (kept : MapsTo e (neighborhood coord i).val W)
    (matchGood : ∀ u∈(neighborhood coord i).val,u∈A ↔ e u∈G)
    (w : W) (bad : w.val∉G) (here : w∈realized e W (neighborhood coord i).val) :
    realized e W (neighborhood coord i).val∈𝓝 w :=
  RealizedRoomReadings.near_rectangle coord A punctured e W
    ((Subtype.val : W → X) ⁻¹' G) i kept (fun u hu _ => (matchGood u hu).symm) w here bad

end CalibrationCover

private theorem negativeOfImages {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (x y : A) (z w : B) (first : e x = z) (second : e y = w)
    (opposite : z = -w) : x = -y := by
  apply e.injective
  rw [map_neg,first,second,opposite]

private theorem negativeAtRoom {P : Type} [TopologicalSpace P] {G : Set P} {p : P} {k : ℕ}
    {x y : costalk G p k} (h : x = -y) (U : Neighborhood p) : x.val U = -y.val U :=
  congrArg (fun t : costalk G p k => t.val U) h

private theorem injectiveRoomMap {P Q : TopPair.{0}} (k : ℕ) (f : P ⟶ Q)
    (iso : IsIso ((integral k).map f)) : Injective ((integral k).map f) := by
  letI : IsIso ((integral k).map f) := iso
  exact (ModuleCat.mono_iff_injective ((integral k).map f)).mp inferInstance

section Entries

variable {X P : TopCat.{0}} (τ : X ⟶ X) (G : Set P) (proj : X ⟶ P) (k : ℕ)
  (primitive : (x : X) → costalk G (proj x) k) {I : Type*} [Preorder I]
  (N : I →o Carrier τ P) (inside : ∀ i (x : (N i).val.1),(N i).val.2 ∈ 𝓝 (proj x.val))

local notation:max "readAt" i:arg => (fun x : ↥((N i).val.1 : Set X) =>
  CostalkFlagProducts.value G proj k primitive (Subtype.val x) (Prod.snd (Subtype.val (N i))) (inside i x))
local notation:max "flipAtRoom" i:arg =>
  SignedSubspaceChains.deck τ (Prod.fst (Subtype.val (N i))) (Subtype.property (N i))

variable (number : ∀ i, NormalChains.Group (region τ G (N i)) k ≃+ ℤ)
  (fixed : ∀ i (x : (N i).val.1),∀ᶠ y in 𝓝 x,
    CostalkFlagProducts.value G proj k primitive y.val (N i).val.2 (inside i y) =
    CostalkFlagProducts.value G proj k primitive x.val (N i).val.2 (inside i x))
  (opposite : ∀ i (x : (N i).val.1),
    CostalkFlagProducts.value G proj k primitive (τ x.val) (N i).val.2
      (inside i (SignedSubspaceChains.deck τ (N i).val.1 (N i).property x)) =
    -CostalkFlagProducts.value G proj k primitive x.val (N i).val.2 (inside i x))

include fixed opposite in
private def roomEntry (i : I) : Operator (flipAtRoom i) k (region τ G (N i)) :=
  CostalkVertexOperators.fromValues (P := region τ G (N i)) (c := k)
    (flipAtRoom i) (number i) (readAt i)
    (CostalkVertexOperators.continuous_number (P := region τ G (N i)) (c := k)
      (X := TopCat.of (N i).val.1) (readAt i) (fixed i) (number i)) (opposite i)

private theorem roomEntriesRead :
    Calibrated τ G proj k primitive N inside (roomEntry τ G proj k primitive N inside number fixed opposite) :=
  fun i σ => CostalkVertexOperators.fromValues_read (P := region τ G (N i)) (c := k)
    (flipAtRoom i) (number i) (readAt i)
    (CostalkVertexOperators.continuous_number (P := region τ G (N i)) (c := k)
      (X := TopCat.of (N i).val.1) (readAt i) (fixed i) (number i)) (opposite i) σ

end Entries

private def compareRoomEntries {X Y : TopCat.{0}} {P Q : TopPair.{0}} {k : ℕ}
    {τ : X ⟶ X} {υ : Y ⟶ Y} (f : P ⟶ Q) (g : X ⟶ Y) (comm : τ ≫ g = g ≫ υ)
    (A : Operator τ k P) (B : Operator υ k Q)
    (v : X → NormalChains.Group P k) (w : Y → NormalChains.Group Q k)
    (left : ∀ σ : Simplex X 0, NormalChains.classOf P k (atVertex A σ) = v (vertexPoint σ))
    (right : ∀ σ : Simplex Y 0, NormalChains.classOf Q k (atVertex B σ) = w (vertexPoint σ))
    (matchesAt : ∀ x, (integral k).map f (v x) = w (g x))
    (square : ∀ x, τ (τ x) = x) (free : ∀ x, τ x ≠ x)
    (off : ∀ j : ℕ, k < j → IsZero (NormalChains.Group Q j)) :
    Comparison (move f A) (NormalThomCoverCone.pull g comm B) := by
  refine of_classes (move f A) (NormalThomCoverCone.pull g comm B)
    (TopCat.ext square) free ?_ (fun j => off (k+j+1) (by omega))
  intro σ
  rw [move_vertex,pull_vertex,left,right]
  have postEq : vertexPoint (post g σ) = g (vertexPoint σ) := by
    simp only [vertexPoint,post_map] <;> rfl
  exact (matchesAt (vertexPoint σ)).trans (congrArg w postEq.symm)

end AbstractCalibration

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


local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Mark" => (Ang × Nrm x)


open MovingEquationChange MarkedDerivativeNaturality MarkedNormalFrameReading
open IncidenceOrientation hiding pull
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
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
local notation "atMark" => fullEnergyMarkedRoot (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c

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
local notation "fDisc" => retainedDiscriminantInclusion (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
private abbrev calibrationInclusion : C(smallDisc,Disc) :=
  ⟨fDisc,Continuous.subtype_mk (Continuous.subtype_mk
  (Continuous.prodMk (Continuous.comp continuous_subtype_val continuous_subtype_val) continuous_const) _) _⟩
local notation "inclD" => calibrationInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation:max "Charts" q:max => EnergySliceProductCharts (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R q
local notation:max "Real" q:max B:max U:max V:max => EnergySliceProductCharts.Realization (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε
  x s c b R hR q B U V

local notation "Z" => MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) f finrank_euclideanSpace_fin x inj)
private abbrev calibrationMark : C(Disc,Mk) :=
  EnergySliceProductCharts.fullMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric η frames canonical
local notation "μ" => calibrationMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames
local notation "ν" => ContinuousMap.comp μ inclD
local notation "φ" => TopCat.ofHom (globalLift full ν μ inclD (fun _ => rfl))
local notation "τ" => fullFlip full ν
local notation "υ" => fullFlip full μ

namespace MatchedEnergyRoom

variable (T : MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames)
local notation "p" => T.center
local notation "H" => T.physical
local notation "a" => T.center.val.val
local notation "eS" => energyProductHemisphere R hR a
local notation "eL" => hemi a
local notation "j₀" => T.boxes.target
local notation "N₀" => T.boxes.sourceBound
local notation "f₀" => EnergySliceProductCharts.inclusionGerm (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R p
local notation "src" => carrier T.physical.small T.physical.big f₀ j₀ N₀
local notation "Bs" => Subtype.val (neighborhood T.physical.small src)
local notation "Bl" => Subtype.val (neighborhood T.physical.big j₀)
local notation "rS" => realized eS (retainedZeroSet) Bs
local notation "rL" => realized eL remaining Bl
local notation "locS" => ((Subtype.val : smallDisc → ↥retainedZeroSet) ⁻¹' rS)
local notation "locL" => ((Subtype.val : Disc → remaining) ⁻¹' rL)
local notation "sS" => markedSet full T.markChart locS ν
local notation "sL" => markedSet full T.markChart locL μ
local notation "maps" => EnergySliceProductCharts.maps_rooms (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR
  p H T.first T.second T.boxes

local notation "F" => rooms (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "Idx" => MatchedNormalCarriers.Index τ υ φ inclP F


open SignedSubspaceChains SignedSingular NestedNormalFlags CostalkFlagProducts NormalThomCoverCone
  SignedNormalChainComparison OriginalNormalProductComparison SingularSubdivision.Realization

local notation "smallN" => smallNodes τ υ φ inclP F
local notation "largeN" => largeNodes τ υ φ inclP F
local notation "X₁" => (Atlas.PullbackTotal full ν)
local notation "X₂" => (Atlas.PullbackTotal full μ)

private abbrev calibrationSmallFoot : TopCat.of X₁ ⟶ TopCat.of ↥retainedZeroSet :=
  TopCat.ofHom ⟨fun w : X₁ => w.val.1.val,
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)⟩

private abbrev calibrationLargeFoot : TopCat.of X₂ ⟶ TopCat.of remaining :=
  fullEnergyCarrierFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "π₁" => calibrationSmallFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "π₂" => calibrationLargeFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation:max "Patch" t:max => EnergyOrientationPatch (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  (Prod.fst (Subtype.val (Subtype.val (t : Disc)))) (Prod.snd (Subtype.val (Subtype.val (t : Disc))))
private abbrev calibrationPatches : Type _ := (t : Disc) → Patch t

variable (P₀ : calibrationPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
  (S : FullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)

include S in
private abbrev calibrationLargeClass (w : X₂) : costalk trueGood (π₂ w) cDim :=
  fullEnergyPrimitive (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S w

local notation "prim₂" => calibrationLargeClass (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

private theorem calibrationLargeStable :
    CostalkFlagProducts.StableRead trueGood π₂ cDim prim₂ :=
  fullEnergyPrimitive_stable (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

local notation "stable₂" => calibrationLargeStable (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "sliceAt" => energySliceGerm (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "pres" => ((fun _ h => h) : MapsTo inclP smallGood trueGood)

def sliceOrientation (w : X₁) :
    costalk smallGood (π₁ w) cDim ≃+ costalk trueGood (π₂ (φ w)) cDim := by
  let push : costalk smallGood (π₁ w) cDim →+ costalk trueGood (π₂ (φ w)) cDim :=
    (sliceAt (π₁ w)).push cDim
  have bij : Bijective push :=
    retained_energy_slice_bijective (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj η frames
      hR hf hs w.val.1.val w.val.1.property cDim
  exact AddEquiv.ofBijective push bij

local notation "slice" => sliceOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

include S in
def smallEnergyPrimitive (w : X₁) : costalk smallGood (π₁ w) cDim :=
  (slice w).symm (prim₂ (φ w))

local notation "prim₁" => smallEnergyPrimitive (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S

theorem slice_pushes (w : X₁) : (sliceAt (π₁ w)).push cDim (prim₁ w)=prim₂ (φ w) := by
  change (slice w) ((slice w).symm (prim₂ (φ w))) = prim₂ (φ w)
  exact (slice w).apply_symm_apply _

local notation "pushesAt" => slice_pushes (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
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
  exact negativeOfImages (slice w) (prim₁ (τ w)) (prim₁ w) (prim₂ (φ (τ w))) (prim₂ (φ w))
    (pushesAt (τ w)) (pushesAt w) (negativeLarge (φ w))

local notation "negativeSmall" => smallPrimitive_flip (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S

theorem small_sheet_near (w : (smallN T).val.1) : (smallN T).val.2∈𝓝 (π₁ w.val) :=
  (regions_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T
    w.val.val.1 w.property).1

theorem large_sheet_near (w : (largeN T).val.1) : (largeN T).val.2∈𝓝 (π₂ w.val) := by
  exact calibrationNear (H).big (good a) (H).target_good j₀ eL remaining ambientGood T.boxes.keepLarge
    (fun y hy => ⟨fun h => ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R ((eL) y).1 ((eL) y).2 (T.boxes.keepLarge hy)).1,h⟩,And.right⟩)
    w.val.val.1.val w.val.val.1.property w.property.1

local notation "ne₁" => small_sheet_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "ne₂" => large_sheet_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation:max "v₁" i:max => (fun w : ↥((smallN (i : Idx)).val.1 : Set X₁) => CostalkFlagProducts.value smallGood π₁ cDim prim₁ (Subtype.val w)
  (Prod.snd (Subtype.val (smallN (i : Idx)))) (ne₁ i w))
local notation:max "v₂" i:max => (fun w : ↥((largeN (i : Idx)).val.1 : Set X₂) => CostalkFlagProducts.value trueGood π₂ cDim prim₂ (Subtype.val w)
  (Prod.snd (Subtype.val (largeN (i : Idx)))) (ne₂ i w))
local notation "inc" => enterSmall τ υ φ inclP F smallGood trueGood pres
local notation "lifted" => enterLarge τ υ φ inclP F
local notation "commutes" => enter_commutes τ υ φ inclP F (TopCat.ext fun _ => rfl)

private theorem calibrationPush (w : X₁) :
    (CostalkFlagProducts.physicalGerm smallGood π₁ trueGood π₂ φ inclP (fun _ => rfl) pres w).push
      cDim (prim₁ w) = prim₂ (φ w) :=
  pushesAt w

local notation "calibrationPushAt" => calibrationPush (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S

theorem value_square (i : Idx) (w : (smallN i).val.1) :
    (integral cDim).map (inc i) (v₁ i w)=v₂ i (lifted i w) := by
  exact CostalkFlagProducts.image_value smallGood π₁ cDim prim₁ trueGood π₂ prim₂
    φ inclP (fun _ => rfl) pres calibrationPushAt (smallN i).val.2 (largeN i).val.2 (F i).parameter_maps
    w.val (ne₁ i w) (ne₂ i (lifted i w))

theorem large_read_near (i : Idx) (w : (largeN i).val.1) : ∀ᶠ u in 𝓝 w,v₂ i u=v₂ i w :=
  CostalkFlagProducts.locally_in_room trueGood π₂ cDim prim₂ stable₂
    (⟨Subtype.val,continuous_subtype_val⟩ : C((largeN i).val.1,X₂))
    (largeN i).val.2 (ne₂ i) w

theorem small_read_near (i : Idx) (w : (smallN i).val.1) : ∀ᶠ u in 𝓝 w,v₁ i u=v₁ i w := by
  exact CostalkFlagProducts.source_locally smallGood π₁ cDim prim₁ trueGood π₂ prim₂
    φ inclP (fun _ => rfl) pres calibrationPushAt (smallN i).val.2 (largeN i).val.2 (F i).parameter_maps
    stable₂ (injectiveRoomMap cDim (inc i)
      (inclusion_isIso (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
        hR hf hs metric hn inj η frames i cDim))
    (⟨Subtype.val,continuous_subtype_val⟩ : C((smallN i).val.1,X₁)) (ne₁ i)
    (fun u => ne₂ i (lifted i u)) w

local notation "e₁" => smallNumber (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "e₂" => largeNumber (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation:max "d₁" i:max => SignedSubspaceChains.deck τ (Prod.fst (Subtype.val (smallN (i : Idx)))) (Subtype.property (smallN (i : Idx)))
local notation:max "d₂" i:max => SignedSubspaceChains.deck υ (Prod.fst (Subtype.val (largeN (i : Idx)))) (Subtype.property (largeN (i : Idx)))

local notation "fixedSmall" => small_read_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "fixedLarge" => large_read_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "oddSmall" => (fun (i : Idx) (w : ↥((smallN i).val.1 : Set X₁)) =>
  negativeAtRoom (G := smallGood) («p» := π₁ (Subtype.val w)) (k := cDim)
    (negativeSmall (Subtype.val w)) ⟨Prod.snd (Subtype.val (smallN i)),ne₁ i w⟩)
local notation "oddLarge" => (fun (i : Idx) (w : ↥((largeN i).val.1 : Set X₂)) =>
  negativeAtRoom (G := trueGood) («p» := π₂ (Subtype.val w)) (k := cDim)
    (negativeLarge (Subtype.val w)) ⟨Prod.snd (Subtype.val (largeN i)),ne₂ i w⟩)

include S in
def calibratedSmall (i : Idx) : Operator (d₁ i) cDim (region τ smallGood (smallN i)) :=
  roomEntry τ smallGood π₁ cDim prim₁ smallN ne₁ e₁ fixedSmall oddSmall i

include S in
def calibratedLarge (i : Idx) : Operator (d₂ i) cDim (region υ trueGood (largeN i)) :=
  roomEntry υ trueGood π₂ cDim prim₂ largeN ne₂ e₂ fixedLarge oddLarge i

local notation "ent₁" => calibratedSmall (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "ent₂" => calibratedLarge (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S

theorem small_reads : Calibrated τ smallGood π₁ cDim prim₁ smallN ne₁ ent₁ := by
  exact roomEntriesRead τ smallGood π₁ cDim prim₁ smallN ne₁ e₁ fixedSmall oddSmall

theorem large_reads : Calibrated υ trueGood π₂ cDim prim₂ largeN ne₂ ent₂ := by
  exact roomEntriesRead υ trueGood π₂ cDim prim₂ largeN ne₂ e₂ fixedLarge oddLarge

local notation "above₁" => small_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "above₂" => original_room_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "vs" => small_reads (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "vl" => large_reads (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "round₁" => fullFlip_squared full ν
local notation "free₁" => fullFlip_free full ν
local notation "round₂" => fullFlip_squared full μ
local notation "free₂" => fullFlip_free full μ
local notation "valueAt" => value_square (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S

def vertex_homotopy (i : Idx) : Comparison (move (inc i) (ent₁ i)) (NormalThomCoverCone.pull (lifted i) (commutes i) (ent₂ i)) := by
  exact compareRoomEntries (inc i) (lifted i) (commutes i) (ent₁ i) (ent₂ i) (v₁ i) (v₂ i)
    (vs i) (vl i) (valueAt i)
    (fun w => Subtype.ext (round₁ w.val))
    (fun w eq => free₁ w.val (congrArg Subtype.val eq)) (above₂ i)

local notation "edge₁" => CostalkFlagProducts.edge τ smallGood π₁ cDim prim₁ smallN ne₁ ent₁ vs round₁ free₁ above₁
local notation "edge₂" => CostalkFlagProducts.edge υ trueGood π₂ cDim prim₂ largeN ne₂ ent₂ vl round₂ free₂ above₂

include S in
def calibratedSmallSystem : NestedFlagHomotopies.System τ smallGood smallN cDim :=
  NestedFlagTransport.elected τ smallGood smallN round₁ free₁ ent₁ edge₁ above₁

include S in
def calibratedLargeSystem : NestedFlagHomotopies.System υ trueGood largeN cDim :=
  NestedFlagTransport.elected υ trueGood largeN round₂ free₂ ent₂ edge₂ above₂

local notation "sys₁" => calibratedSmallSystem (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "sys₂" => calibratedLargeSystem (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "vert" => vertex_homotopy (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "smallStart" => NestedFlagTransport.elected_vertex τ smallGood smallN round₁ free₁ ent₁ edge₁ above₁
local notation "largeStart" => NestedFlagTransport.elected_vertex υ trueGood largeN round₂ free₂ ent₂ edge₂ above₂
local notation "allflags" => MatchedNormalCarriers.mixed τ υ φ inclP F smallGood trueGood pres
  (TopCat.ext fun _ => rfl) ent₁ ent₂ sys₁ sys₂ smallStart largeStart
  round₁ free₁ above₂ vert

include S in
/-- The same physical classes give all higher homotopies. Every face uses
the previously constructed homotopy in its included final room. -/
def calibratedMixed := allflags

theorem calibratedMixed_at_zero (v : Flag Idx 0) (k : ℕ) :
    (allflags 0).hom k (cDim+k+1) rfl v=ModuleCat.ofHom ((vert (v 0)).hom k) :=
  MatchedNormalCarriers.mixed_zero τ υ φ inclP F smallGood trueGood pres
    (TopCat.ext fun _ => rfl) ent₁ ent₂ sys₁ sys₂ smallStart largeStart round₁ free₁ above₂ vert v k

end MatchedEnergyRoom
#print axioms MatchedEnergyRoom.sliceOrientation
#print axioms MatchedEnergyRoom.smallEnergyPrimitive
#print axioms MatchedEnergyRoom.slice_pushes
#print axioms MatchedEnergyRoom.fullPrimitive_flip
#print axioms MatchedEnergyRoom.smallPrimitive_flip
#print axioms MatchedEnergyRoom.small_sheet_near
#print axioms MatchedEnergyRoom.large_sheet_near
#print axioms MatchedEnergyRoom.value_square
#print axioms MatchedEnergyRoom.large_read_near
#print axioms MatchedEnergyRoom.small_read_near
#print axioms MatchedEnergyRoom.calibratedSmall
#print axioms MatchedEnergyRoom.calibratedLarge
#print axioms MatchedEnergyRoom.small_reads
#print axioms MatchedEnergyRoom.large_reads
#print axioms MatchedEnergyRoom.vertex_homotopy
#print axioms MatchedEnergyRoom.calibratedSmallSystem
#print axioms MatchedEnergyRoom.calibratedLargeSystem
#print axioms MatchedEnergyRoom.calibratedMixed
#print axioms MatchedEnergyRoom.calibratedMixed_at_zero
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
