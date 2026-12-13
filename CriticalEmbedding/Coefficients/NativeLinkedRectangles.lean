import CriticalEmbedding.Coefficients.NativeMatchedCalibration

/-! A common flag label contains a pair of zero/full rectangles and a
rectangle of the full all-polynomial diagram. The small zero stratum of
every label lies entirely inside one marked chart, and the full side
maps to its chosen all-polynomial rectangle. The joint order admits
simultaneous lower bounds through each original sheet point. -/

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

private theorem interiorsNearPoint {Y J : Type*} [TopologicalSpace Y] [Finite J]
    (y : Y) (V : J → Set Y) (atV : ∀ j, V j ∈ 𝓝 y) :
    (⋂ j, interior (V j)) ∈ 𝓝 y :=
  (isOpen_iInter_of_finite fun j : J => (isOpen_interior : IsOpen (interior (V j)))).mem_nhds
    (mem_iInter.mpr fun j => mem_interior_iff_mem_nhds.mpr (atV j))

section AbstractLinked

open CategoryTheory NormalHomologyCostalk

private theorem linkedNeighborhood {X : Type*} [TopologicalSpace X] {W : Set X} (w : W)
    (V : Set W) (h : V∈𝓝 w) : ∃ A ∈ 𝓝 w.val,(Subtype.val : W → X) ⁻¹' A⊆V :=
  (mem_nhds_induced (Subtype.val : W → X) w V).mp h

-- A full rectangle bounds the large member of its own pair. To refine a
-- finite family we put the new full rectangle inside every old large member.
private theorem linkedLower {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {W : Set X} {E : TopCat.{0}} {I : Type} [Preorder I]
    (proj : E ⟶ TopCat.of W) (j : W → Y)
    (foot : I → Set W) (small : I → Set X) (large box : I → Set Y)
    (smallAt : ∀ i v, v ∈ foot i → v.val ∈ small i)
    (regions : ∀ i v, v ∈ foot i → small i ∈ 𝓝 v.val ∧ large i ∈ 𝓝 (j v))
    (inner : ∀ i v, v ∈ foot i → v ∈ interior (foot i))
    (refineAt : ∀ w : E, ∀ N : Neighborhood (proj w).val, ∀ M : Neighborhood (j (proj w)),
      ∃ i, proj w ∈ foot i ∧ small i ⊆ N.val ∧ box i ⊆ M.val)
    (order : ∀ i k, small i ⊆ small k → box i ⊆ large k → i ≤ k) :
    NestedCarrierResolution.AmbientBasis.FiniteLower proj foot := by
  classical
  intro labels w U hU hits
  let v : W := proj w
  have old (l : ↥labels) : small l.val ∈ 𝓝 v.val ∧ large l.val ∈ 𝓝 (j v) :=
    regions l.val v (hits _ l.property)
  obtain ⟨A,nA,boundA⟩ := linkedNeighborhood v U hU
  let N : Neighborhood v.val :=
    ⟨A ∩ ⋂ l : ↥labels, interior (small l.val),
      inter_mem nA (interiorsNearPoint v.val (fun l : ↥labels => small l.val) (fun l => (old l).1))⟩
  let M : Neighborhood (j v) :=
    ⟨⋂ l : ↥labels, interior (large l.val),
      interiorsNearPoint (j v) (fun l : ↥labels => large l.val) (fun l => (old l).2)⟩
  obtain ⟨i,inside,inS,inB⟩ := refineAt w N M
  refine ⟨i,inner i v inside,?_,?_⟩
  · intro t ht
    exact @boundA t (inS (smallAt i t ht)).1
  · intro k hk
    let l : ↥labels := ⟨k,hk⟩
    exact order i k (fun _ h => interior_subset (mem_iInter.mp (inS h).2 l))
      (fun _ h => interior_subset (mem_iInter.mp (inB h) l))

private theorem linkedWindow {A B I : Type} (window : I → Set B) (addr : A → I)
    {s t : A} (eq : s = t) {y : B} (hy : y ∈ window (addr s)) :
    y ∈ window (addr t) := by
  cases eq
  exact hy

open IntegralOrientationCover MarkedRectangleRestrictions MatchedNormalCarriers

variable {B I : Type} [TopologicalSpace B] {L : B → Type} [∀ b, AddCommGroup (L b)]
  (S : Atlas (ι := I) L)

private abbrev linkedSheet {D₁ : Type} [TopologicalSpace D₁] (m : C(D₁,B)) :
    TopCat.of (Atlas.PullbackTotal S m) ⟶ TopCat.of D₁ :=
  TopCat.ofHom (⟨fun w : Atlas.PullbackTotal S m => w.val.1,
    continuous_fst.comp continuous_subtype_val⟩ : C(Atlas.PullbackTotal S m,D₁))

private theorem linkedSeparated {D₁ : Type} [TopologicalSpace D₁] (U : Set D₁) (D₂ : Set U)
    (sep : T2Space D₁) : T2Space ↥D₂ := by
  letI : T2Space D₁ := sep
  infer_instance

private theorem linkedMarkedIso {D₁ : Type} [TopologicalSpace D₁] (mark : C(D₁,B))
    {P : TopCat.{0}} {K : Type} [Preorder K] (sep : T2Space D₁) (foot : K → Set D₁)
    (nodes : K →o NestedNormalFlags.Carrier (fullFlip S mark) P)
    (read : ∀ i, (nodes i).val.1 = linkedSheet S mark ⁻¹' foot i)
    (lower : NestedCarrierResolution.AmbientBasis.FiniteLower (linkedSheet S mark) foot)
    (k : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (NestedCarrierResolution.augmentation (fullFlip S mark) nodes) k) := by
  letI : T2Space D₁ := sep
  exact NestedCarrierResolution.AmbientBasis.ambient_augmentation_of_lower
    (fullFlip S mark) (linkedSheet S mark) (fun _ => rfl) foot nodes read lower k

end AbstractLinked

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


open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "compression" => fullEnergyCompression (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "good" a:max => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "except" => exceptionalOriginalSet (f := f) (lo := lo) (hi := hi) (code := code) (P := Pol)
  «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => rectangleAmbientGood (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)
local notation "hemi" a:max => OpenPartialHomeomorph.prod (energyProductHemisphere R hR a) (OpenPartialHomeomorph.refl Pol)
local notation "atMark" => fullEnergyMarkedRoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c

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
local notation "smallG" => rectangleZeroGood (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "smallGood" => ((Subtype.val : ↥retainedZeroSet → Sphere) ⁻¹' smallG)
local notation "smallDisc" => ((smallGood)ᶜ : Set ↥retainedZeroSet)
open MarkedRectangleRestrictions MatchedNormalCarriers NormalSlicePatches
  CategoryTheory.Limits NormalHomologyDegrees LocalRelativeHomology NormalChains
local notation "inclP" => rectangleZeroInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "fDisc" => retainedDiscriminantInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
private abbrev linkedInclusion : C(smallDisc,Disc) :=
  ⟨fDisc,Continuous.subtype_mk (Continuous.subtype_mk
  (Continuous.prodMk (Continuous.comp continuous_subtype_val continuous_subtype_val) continuous_const) _) _⟩
local notation "inclD" => linkedInclusion (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "Charts" q:max => EnergySliceProductCharts (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R q
local notation "Real" q:max B:max U:max V:max => EnergySliceProductCharts.Realization (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε
  x s c b R hR q B U V

local notation "Z" => MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) f finrank_euclideanSpace_fin x inj)
private abbrev linkedMark : C(Disc,Mk) :=
  EnergySliceProductCharts.fullMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric η frames canonical
local notation "μ" => linkedMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric inj η frames
local notation "ν" => ContinuousMap.comp μ inclD
local notation "φ" => TopCat.ofHom (globalLift full ν μ inclD (fun _ => rfl))
local notation "τ" => fullFlip full ν
local notation "υ" => fullFlip full μ

namespace MatchedEnergyRoom

local notation "F" => rooms (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "Idx" => MatchedNormalCarriers.Index τ υ φ inclP F


open SignedSubspaceChains SignedSingular NestedNormalFlags CostalkFlagProducts NormalThomCoverCone
  SignedNormalChainComparison OriginalNormalProductComparison SingularSubdivision.Realization

local notation "smallN" => smallNodes τ υ φ inclP F
local notation "largeN" => largeNodes τ υ φ inclP F
local notation "X₁" => (Atlas.PullbackTotal full ν)
local notation "X₂" => (Atlas.PullbackTotal full μ)
local notation "π₁" => (TopCat.ofHom (⟨fun w : X₁ => Subtype.val (Prod.fst (Subtype.val w)),
  continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)⟩ : C(X₁,↥retainedZeroSet)))
local notation "π₂" => fullEnergyCarrierFoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "Patch" t:max => EnergyOrientationPatch (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  (Prod.fst (Subtype.val (Subtype.val (t : Disc)))) (Prod.snd (Subtype.val (Subtype.val (t : Disc))))

private abbrev linkedPatches : Type _ := (t : Disc) → Patch t

variable (P₀ : linkedPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R)
open NestedCarrierResolution
local notation "atE" t:max => Prod.fst (Subtype.val (Subtype.val (t : Disc)))
local notation "linkModelAt" => (fun t : Disc => EnergyTangentProduct (Subtype.val (atE t)) × Pol)
local notation "linkOrigin" => (fun t : Disc => ((0,Prod.snd (Subtype.val (Subtype.val t))) : linkModelAt t))
local notation "chartE" => (fun t : Disc => hemi (atE t))
local notation "coords" => (fun t : Disc => EnergyOrientationPatch.coord (P₀ t))
local notation "guards" => fullEnergyRoomGuard (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "JJ" => FullEnergyRoomIndex (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "fullRoom" => RealizedAtlas.room (J := Disc) (P := linkModelAt)
    («Z» := fun t : Disc => ↥((P₀ t).germ.read.toLinearMap.ker))
    (a := linkOrigin) (res := fun t : Disc => (P₀ t).germ.residual)
    (env := fun t : Disc => (P₀ t).environment) remaining trueGood chartE coords guards
local notation "fullN" => RealizedAtlas.carrierNodes (J := Disc) (P := linkModelAt)
    («Z» := fun t : Disc => ↥((P₀ t).germ.read.toLinearMap.ker))
    (a := linkOrigin) (res := fun t : Disc => (P₀ t).germ.residual)
    (env := fun t : Disc => (P₀ t).environment) remaining trueGood chartE coords guards υ π₂ (fun _ => rfl)
local notation "πD" => linkedSheet full ν
local notation "feet" => footprint (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames


/-- Both projections of the labels are monotone. Saturation is required
on the actual full zero locus of the matched rectangle. -/
def FullLink := {p : Idx × JJ // (F p.1).large.val.2⊆fullRoom p.2 ∧
    ∀ t : Disc,t.val∈(F p.1).large.val.2 → μ t∈(full).domain (show Z from p.1).markChart}

local notation "L" => FullLink (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
instance : Preorder L := by
  unfold FullLink
  infer_instance

def toMatched : L →o Idx := ⟨fun w => w.val.1,fun _ _ le => le.1⟩
def toFullRoom : L →o JJ := ⟨fun w => w.val.2,fun _ _ le => le.2⟩

local notation "getM" => toMatched (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "getF" => toFullRoom (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀

theorem full_sheet_inside (l : L) : (F (getM l)).large.val.1⊆(fullN (getF l)).val.1 := by
  intro sheet h
  change π₂ sheet∈fullRoom (getF l)
  exact l.property.1 (show π₂ sheet∈(F (getM l)).large.val.2 from h.1)

theorem small_saturated (l : L) (t : smallDisc) (inside : t.val∈(F (getM l)).small.val.2) :
    ν t∈(full).domain (show Z from (getM l)).markChart := by
  have large : (fDisc t).val∈(F (getM l)).large.val.2 :=
    (F (getM l)).parameter_maps inside
  exact l.property.2 (fDisc t) large

private theorem linkedFullBox (t : Disc) (U : Neighborhood t.val) :
    ∃ j : JJ, t.val ∈ interior (fullRoom j) ∧ fullRoom j ⊆ U.val ∧
      ∀ point : Disc, point.val ∈ fullRoom j →
        μ point ∈ (full).domain ((full).atPoint (μ t)) := by
  have kept : IsOpen remaining :=
    isOpen_remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj η frames hR hf hs
  have linkSrc (q : Disc) : linkOrigin q ∈ (chartE q).source :=
    ⟨mem_univ _,mem_univ _⟩
  have linkCtr (q : Disc) : chartE q (linkOrigin q) = q.val.val :=
    Prod.ext (energyChart_center R hR (atE q)) rfl
  obtain ⟨j,center,openJ,subJ⟩ := RealizedAtlas.box_in_neighborhood (B := Sphere × Pol) (J := Disc) (P := linkModelAt)
    («Z» := fun t : Disc => ↥((P₀ t).germ.read.toLinearMap.ker))
    (a := linkOrigin) (res := fun t : Disc => (P₀ t).germ.residual)
    (env := fun t : Disc => (P₀ t).environment) remaining trueGood chartE coords guards
    (fun q : Disc => q.val) linkSrc linkCtr kept
    (fullEnergyRoomGuard_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
    (fullEnergyRoom_sign (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR P₀)
    t U.val U.property
  refine ⟨j,openJ,subJ,?_⟩
  intro point hpoint
  exact linkedWindow (A := ↥Disc) (B := Mk) (I := Mk) (full).domain
    (fun q : Disc => (full).atPoint (μ q)) center
    (fullEnergyRoom_mark (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ j point hpoint)

/-- One saturated label refines the two prescribed ambient neighborhoods.
The small bound holds on the entire parameter room, including regular points. -/
theorem linkedRefine (w : X₁) (sg : Neighborhood w.val.1.val)
    (U : Neighborhood (inclP w.val.1.val)) :
    ∃ l : L, w.val.1 ∈ feet (getM l) ∧ (F (getM l)).small.val.2 ⊆ sg.val ∧
      fullRoom (getF l) ⊆ U.val := by
  let v : smallDisc := w.val.1
  let t : Disc := fDisc v
  obtain ⟨j,openJ,subJ,marked⟩ := linkedFullBox (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ t U
  let lg : Neighborhood (inclP v.val) := ⟨fullRoom j,mem_interior_iff_mem_nhds.mp openJ⟩
  let i : Idx := atRoot (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames v sg lg
  have atW := supports_at_center (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
    hR hf hs metric hn inj η frames i w rfl
  have largeBound : (F i).large.val.2⊆fullRoom j := atW.2.2.2
  have mark : (show Z from i).physical.mark=(μ) t :=
    (center_mark (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames i).symm
  have address : (show Z from i).markChart=(full).atPoint ((μ) t) :=
    congrArg (full).atPoint mark
  have sat (point : Disc) (hpoint : point.val ∈ (F i).large.val.2) :
      μ point ∈ (full).domain (show Z from i).markChart := by
    rw [address]
    exact marked point (largeBound hpoint)
  let link : L := ⟨(i,j),largeBound,sat⟩
  have lifted : w ∈ (F i).small.val.1 := mem_of_mem_nhds atW.1
  have vin : v ∈ feet i := lifted
  exact ⟨link,vin,atW.2.2.1,subJ⟩

-- Saturation already holds throughout the old large room, so it also
-- holds for both sheets over the new one. No extra mark cut is needed.
private theorem linkedOrder (l k : L)
    (incS : (F (getM l)).small.val.2 ⊆ (F (getM k)).small.val.2)
    (incJ : fullRoom (getF l) ⊆ (F (getM k)).large.val.2) : l ≤ k := by
  have incL : (F (getM l)).large.val.2 ⊆ (F (getM k)).large.val.2 :=
    l.property.1.trans incJ
  refine ⟨?_,incJ.trans k.property.1⟩
  change (F (getM l)).small ≤ (F (getM k)).small ∧ (F (getM l)).large ≤ (F (getM k)).large
  exact ⟨⟨fun y hy => ⟨incS hy.1,small_saturated (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ k y.val.1 (incS hy.1)⟩,incS⟩,
    ⟨fun y hy => ⟨incL hy.1,k.property.2 y.val.1 (incL hy.1)⟩,incL⟩⟩

theorem linked_finite_lower : AmbientBasis.FiniteLower πD (fun w : L => feet (getM w)) := by
  exact linkedLower (X := ↥retainedZeroSet) (Y := ↥remaining) (W := smallDisc) (I := L)
    πD (fun v : smallDisc => inclP v.val) (fun l : L => feet (getM l))
    (fun l : L => (F (getM l)).small.val.2) (fun l : L => (F (getM l)).large.val.2)
    (fun l : L => fullRoom (getF l)) (fun _ _ h => h.1)
    (fun l => regions_near (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames (getM l))
    (fun l => foot_interior (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames (getM l))
    (linkedRefine (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
    (linkedOrder (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)

def linkNodes : L →o Carrier τ (TopCat.of ↥retainedZeroSet) := (smallN).comp getM

local notation "ls" => linkNodes (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀

theorem link_augmentation (k : ℕ) : IsIso (HomologicalComplex.homologyMap (augmentation τ ls) k) :=
  linkedMarkedIso (D₁ := ↥smallDisc) (P := TopCat.of ↥retainedZeroSet) («K» := L) full ν
    (linkedSeparated retainedZeroSet smallDisc (inferInstanceAs (T2Space Sphere)))
    (fun l : L => feet (getM l)) ls (fun _ => rfl)
    (linked_finite_lower (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀) k

end MatchedEnergyRoom
#print axioms MatchedEnergyRoom.FullLink
#print axioms MatchedEnergyRoom.toMatched
#print axioms MatchedEnergyRoom.toFullRoom
#print axioms MatchedEnergyRoom.full_sheet_inside
#print axioms MatchedEnergyRoom.small_saturated
#print axioms MatchedEnergyRoom.linkedRefine
#print axioms MatchedEnergyRoom.linkNodes
#print axioms MatchedEnergyRoom.linked_finite_lower
#print axioms MatchedEnergyRoom.link_augmentation
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
