import CriticalEmbedding.Coefficients.FullEnergyNormalOperators
import CriticalEmbedding.Coefficients.SplitRoomHomology

/-! Homology of the actual signed product over each retained energy rectangle. -/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 48000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.SplitRoomHomology
open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Function
open IntegralOrientationCover NormalHomologyCostalk FlagStarRows.ClosedIncidence
open NormalProductHomology NormalCycleTruncation NormalThomCoverCone
open SignedNormalChainComparison SignedSingular SingularSubdivision.Realization
open LocalRelativeHomology SingularChainComparison OriginalNormalProductComparison
open ResidualHomologyPatch ResidualPatchOrientation
open scoped Topology Classical Simplicial
section
variable {X Y B T : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [TopologicalSpace T]
  (e : X ≃ₜ Y) (p : X → B) (q : Y → B) (projects : ∀ x,q (e x)=p x)
  (V : Set B) (a : Bundle.Trivialization Sheet q) (sub : V ⊆ a.baseSet)
  (h : V ≃ₜ T)

/-- Lift the base coordinate chart through the same trivialization as the sheet. -/
private def liftedBaseChart : {x : X // p x ∈ V} ≃ₜ T × Sheet :=
  (restrictedCover e p q projects V).trans
    ((a.preimageHomeomorph sub).trans (h.prodCongr (Homeomorph.refl Sheet)))

private theorem liftedBaseChart_read (w : {x : X // p x ∈ V}) :
    liftedBaseChart e p q projects V a sub h w =
      (h ⟨p w.val,w.property⟩,(a (e w.val)).2) := by
  let u := restrictedCover e p q projects V w
  change (h (a.preimageHomeomorph sub u).1,(a.preimageHomeomorph sub u).2) = _
  rw [a.preimageHomeomorph_apply]
  refine Prod.ext (congrArg h (Subtype.ext ?_)) rfl
  exact projects w.val

end

private theorem induced_moved_iso {X : TopCat.{0}} {τ : X ⟶ X} {c : ℕ} {P Q : TopPair.{0}}
    (j : P ≅ Q) (A : Operator τ c P) (k : ℕ) (h : IsIso (induced A k)) :
    IsIso (induced (move j.hom A) k) := by
  letI := h
  rw [OriginalRectangleThom.induced_move j.hom A k]
  infer_instance


variable {X : TopCat.{0}} (τ : X ⟶ X)
  {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : V → Y} {a : V} {N : Set V} (H : ResidualCoordinates F a N) (U : Set V)
  (good : ∀ v∈H.chart.source,v∈U ↔ (H.chart v).2≠0)
  {s r : ℝ} (hs : 0<s) (hr : 0<r) (box : Box H s r)
local notation "B₀" => TopCat.of (Base (F := F) (a := a) s)
local notation "R₀" => originalPair H U s r

variable (p : X ⟶ TopCat.of (Base (F := F) (a := a) s)) (χ : C(X,Sheet)) (same : ∀ x,p (τ x)=p x)
  (opposite : ∀ x,χ (τ x)=flip (χ x)) (c : ℕ) (pos : 0<c) (b : Module.Basis (Fin c) ℝ Y)
include hs in
private theorem split_moved_isIso {Q : TopPair.{0}} (j : R₀ ≅ Q) (e : X ≃ₜ B₀ × Sheet)
    (reads : ∀ x,e x=(p x,χ x)) (k : ℕ) :
    IsIso (induced (move j.hom (original H U good τ p χ same opposite c pos
      (by simpa using Module.finrank_eq_card_basis b)
      ((SignedNormalCharts.normalRead Y pos b).symm 1) hr box)) k) :=
  induced_moved_iso j _ k
    (split_rectangle_isIso τ H U good hs hr box p χ same opposite c pos b e reads k)


end CriticalEmbedding.Coefficients.SplitRoomHomology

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

private def normalRoomRestriction {X : Type*} (W U : Set X) : Set ↥W :=
  (Subtype.val : ↥W → X) ⁻¹' U

section RoomCoordinates
open CategoryTheory IntegralOrientationCover NormalHomologyCostalk
open NormalSlicePatches ResidualHomologyPatch FlagStarRows.ClosedIncidence
-- Read off the chart and all its instances from the chosen rectangle.
section IndexedRooms
open NestedCarrierResolution
variable {B : Type} [TopologicalSpace B] {W : Set B} {«G» : Set W}
    {J : Type} {P Z : J → Type}
    [∀ i,NormedAddCommGroup (P i)] [∀ i,NormedSpace ℝ (P i)] [∀ i,FiniteDimensional ℝ (P i)]
    [∀ i,NormedAddCommGroup (Z i)] [∀ i,NormedSpace ℝ (Z i)] [∀ i,FiniteDimensional ℝ (Z i)]
    {e : (i : J) → OpenPartialHomeomorph (P i) B} {a : (i : J) → P i}
    {res : (i : J) → P i → Z i} {env : (i : J) → Set (P i)}
    {coords : ∀ i,ResidualCoordinates (res i) (a i) (env i)} {«guard» : (i : J) → Set (P i)}

private abbrev normalSetAtIndex
    (i : RealizedAtlas.BoxIndex W «G» e coords «guard») : Set W :=
  RealizedAtlas.room W «G» e coords «guard» i

end IndexedRooms
private abbrev operatorProductChart {I V : Type} [Fintype I]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (R : I → ℝ) (hR : ∀ i, 0 < R i) (a : EnergySphereProduct (V := V) R)
    (W : Type) [topW : TopologicalSpace W] :
    OpenPartialHomeomorph (EnergyTangentProduct a.val × W) (EnergySphereProduct (V := V) R × W) :=
  (energyProductHemisphere R hR a).prod (OpenPartialHomeomorph.refl W)

private abbrev operatorTangentNS {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v) := inferInstance

private abbrev operatorProductNS {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v × W) := inferInstance

-- Resolve finite dimensionality with an arbitrary inner product space.
-- The product component W need not expose its polynomial coordinates.
private abbrev operatorTangentFinite {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (v : ι → V) :
    FiniteDimensional ℝ (EnergyTangentProduct v) := inferInstance

private abbrev operatorProductFinite {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (v : ι → V) :
    FiniteDimensional ℝ (EnergyTangentProduct v × W) := inferInstance

end RoomCoordinates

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
local notation "Mk" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "compression" => fullEnergyCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
private abbrev operatorChartGood (a : Sphere) : Set (EnergyTangentProduct a.val × Pol) :=
  {p | ∀ α : Angles,Surjective (compression (energyHemisphereFamily R a.val p.1) p.2 α)}

local notation:max "good" a:max => operatorChartGood
  (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R a
local notation "remaining" => remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
private abbrev normalRoomAmbientGood : Set (Sphere × Pol) :=
  {p | (∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (p.1.val i)).range) ∧
    ∀ angle : Torus (n/20),Surjective (compression p.1.val p.2 angle)}

local notation "ambientGood" => normalRoomAmbientGood (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => (normalRoomRestriction (X := Sphere × Pol) remaining ambientGood)
local notation:max "hemi" a:max => operatorProductChart (topW := Pi.topologicalSpace) R hR a Pol

open IntegralOrientationCover ResidualOrientationCover
private abbrev normalRoomDomain : Set remaining := (trueGood)ᶜ
local notation "Disc" => normalRoomDomain (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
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
private def normalRoomFullMark (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) : C(Disc,Mk) :=
  ⟨discriminantMark (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis,
    mark_continuous (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis
      (energyMarkGraph_closed (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R metric η frames hR hf hs basis)⟩

-- Fix the ambient orientation atlas before forming its pullback.
private abbrev normalRoomAtlas :
    @Atlas Mk Mk (inferInstanceAs (TopologicalSpace Mk))
      (fun m₀ : Mk => Orientation m₀)
      (fun m₀ : Mk => AddSubgroup.toAddCommGroup (Orientation m₀)) :=
  NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos)
    (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code)
    x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs

local notation "full" => normalRoomAtlas (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s b hf hs metric hn inj η frames
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MarkedRectangleRestrictions NormalSlicePatches NestedCarrierResolution

local notation "At" => (fun t : Disc => Prod.fst (Subtype.val (Subtype.val t)))
local notation "PolAt" => (fun t : Disc => Prod.snd (Subtype.val (Subtype.val t)))
attribute [local instance 2200] operatorTangentNS operatorProductNS operatorTangentFinite operatorProductFinite
local notation "ModelAt" => (fun t : Disc => EnergyTangentProduct (Subtype.val (At t)) × Pol)
local notation "chartAtMark" => (fun t : Disc => hemi (At t))
local notation "origin" => (fun t : Disc => ((0,PolAt t) : ModelAt t))
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) (n := n) f finrank_euclideanSpace_fin x inj)
private abbrev normalRoomChosenMark : C(Disc,Mk) :=
  normalRoomFullMark (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R
    hR hf hs metric η frames canonical

local notation "μ" => normalRoomChosenMark (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames

private abbrev normalRoomLift : Type := Atlas.PullbackTotal full μ
local notation "Lift" => normalRoomLift (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

private abbrev normalRoomDeck : TopCat.of Lift ⟶ TopCat.of Lift := fullFlip full μ
local notation "deckFull" => normalRoomDeck (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

private abbrev normalRoomFoot : TopCat.of Lift ⟶ TopCat.of remaining :=
  fullEnergyCarrierFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "foot" => normalRoomFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

private theorem normalRoomFoot_deck (w : Lift) : foot (deckFull w) = foot w := rfl

private abbrev normalRoomPatches : Type _ := (t : Disc) → Patch (At t) (PolAt t)

variable (H : normalRoomPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R)

local notation "Idx" => FullEnergyRoomIndex (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H

private abbrev normalRoomSets : Idx → Set remaining :=
  fun i => normalSetAtIndex i

local notation "normalRooms" => normalRoomSets (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
local notation:max "inside" i:max => normalRooms i

-- RealizedAtlas.carrierNodes uses exactly these preimages with this order.
-- Construct them from the rooms without extracting the diagram from homology.
private abbrev normalRoomCarrier :
    Idx →o NestedNormalFlags.Carrier deckFull (TopCat.of remaining) :=
  AmbientBasis.nodes (X := TopCat.of Lift) (B := TopCat.of remaining) (I := Idx)
    deckFull foot
    (normalRoomFoot_deck (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames)
    normalRooms (fun _ _ h => h)

local notation "carrier" => normalRoomCarrier (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H

open IntegralOrientationCover IncidenceOrientation NormalDisk NormalHomologyDegrees
open ResidualHomologyPatch NormalHomologyCostalk DiscriminantCostalkTransport SignedNormalChainComparison
open SingularChainComparison LocalRelativeHomology OriginalNormalProductComparison SignedSubspaceChains
open SingularSubdivision.Realization NestedNormalFlags NormalCostalkEvaluation SignedSingular NormalChains

local notation:max "NChart" j:max => normalChart (At j) (PolAt j) (H j)
variable (S : FullRoomOrientation (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H)
local notation:max "liftedRoom" i:max => (Set.preimage foot (inside i))
local notation:max "X₀" i:max => TopCat.of (liftedRoom i)
local notation:max "τ₀" i:max => SignedSubspaceChains.deck deckFull (liftedRoom i) (Subtype.property (carrier i))
local notation "χ" => fullRoomSheet (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S
variable (i : FullEnergyRoomIndex (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H)
local notation "j₀" => i.index
local notation "E₀'" => chartAtMark j₀
local notation "H₀'" => EnergyOrientationPatch.coord (H j₀)
local notation "U₀" => good (At j₀)
local notation "V₀" => inside i
local notation "A₀'" => Subtype.val (NormalHomologyCostalk.neighborhood H₀' i.radii)

private theorem models_match (p : ModelAt j₀) (hp : p∈A₀') (h : E₀' p∈remaining) :
    E₀' p∈ambientGood ↔ p∈U₀ :=
  (i.good p hp h).trans ((H j₀).good _ hp.1).symm

local notation "match₀" => models_match (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i

private abbrev normalRectangleIso :=
  RealizedRoomReadings.rectangleIso H₀' U₀ E₀' remaining trueGood i.radii
    i.source i.keep match₀

local notation "actualIso" => normalRectangleIso (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i
local notation "base₀" => fullRoomTangent (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i
local notation "negχ" => fullRoomSheet_deck (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S i
local notation "entry" => fullRoomOperator (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H S

local notation "baseDisc" => {t : Disc // Subtype.val t∈V₀}
local notation "tan" => (ResidualHomologyPatch.Base (F := RegularProjectionGerm.residual (EnergyOrientationPatch.germ (H j₀))) (a := origin j₀) i.radii.s)
local notation "chart" => realizeChart E₀' remaining A₀' i.source i.keep

def fullRoomBaseChart : baseDisc ≃ₜ tan := by
  let toRoom : {p : A₀' // p.val∉U₀} ≃ₜ baseDisc :=
    badCoordinates U₀ trueGood A₀' V₀ chart (fun u =>
      (match₀ u.val u.property (i.keep u.property)).symm)
  exact toRoom.symm.trans (SplitRoomHomology.zeroBase H₀' U₀ (H j₀).good i.radii)

local notation "baseChart" => fullRoomBaseChart (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i

local notation "roomWindow" => ({t : Disc | t.val ∈ V₀} : Set Disc)
local notation "roomProjection" => (fun w : Lift => w.val.1)

private theorem contained :
    roomWindow ⊆ (S.atlas.core.localTriv j₀).baseSet := by
  intro t ht
  exact S.domain j₀ t ht.1 (i.guard_inside ht.2).1

local notation "roomSub" => contained (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i

include S in
def fullRoomCoordinates : X₀ i ≃ₜ tan × Sheet :=
  SplitRoomHomology.liftedBaseChart
    (X := Lift) (Y := S.atlas.Total) (B := ↥Disc) (T := tan)
    S.cover roomProjection S.atlas.proj S.project
    roomWindow (S.atlas.core.localTriv j₀) roomSub baseChart

local notation "roomChart" => fullRoomCoordinates (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i

theorem fullRoomCoordinates_read (w : X₀ i) : roomChart w=(base₀ w,χ i w) :=
  SplitRoomHomology.liftedBaseChart_read
    (X := Lift) (Y := S.atlas.Total) (B := ↥Disc) (T := tan)
    S.cover roomProjection S.atlas.proj S.project
    roomWindow (S.atlas.core.localTriv j₀) roomSub baseChart w

theorem fullRoomOperator_homology_isIso (k : ℕ) : IsIso (NormalProductHomology.induced (entry i) k) :=
  SplitRoomHomology.split_moved_isIso
    (X := X₀ i) (Q := neighborhoodPair trueGood V₀)
    (V := ModelAt j₀) (Y := ↥((H j₀).germ.read.toLinearMap.ker))
    (F := (H j₀).germ.residual) (a := origin j₀) (N := (H j₀).environment)
    (τ₀ i) H₀' U₀ (H j₀).good i.radii.hs i.radii.hr i.radii.box
    base₀ (χ i) (fun _ => rfl) negχ cDim
    (Nat.sub_pos_of_lt (Nat.lt_succ_of_le (Nat.div_le_self n 20))) (NChart j₀).basis
    actualIso roomChart
    (fullRoomCoordinates_read (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i) k

theorem fullRoomOperator_chain_isIso (k : ℕ) :
    IsIso (homologyMap (NormalCycleTruncation.chainMap (entry i)) k) :=
  NormalCycleTruncation.chainMap_isIso (entry i) k
    (fullRoomOperator_homology_isIso (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H S i k)

#print axioms fullRoomBaseChart
#print axioms fullRoomCoordinates
#print axioms fullRoomCoordinates_read
#print axioms fullRoomOperator_homology_isIso
#print axioms fullRoomOperator_chain_isIso
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
