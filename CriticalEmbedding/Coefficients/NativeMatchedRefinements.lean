import CriticalEmbedding.Coefficients.NativeMatchedFlagCarriers
import CriticalEmbedding.Coefficients.CarrierBasisAugmentation

/-! Finite common refinements in the true pair of parameter diagrams.
At a retained root the normal coordinate vanishes, so the original
closed normal disk contains an open ambient neighborhood. The mark
charts are open on the discriminant and lift to ambient neighborhoods.
These two facts pay all four old inclusions at once. -/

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

section AbstractRefinement

open CategoryTheory FlagStarRows.ClosedIncidence NormalHomologyCostalk NormalSlicePatches

private theorem inside_open_box {P Y X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [TopologicalSpace X]
    {K₁ : P → Y} {v : P} {O : Set P} (coord : ResidualCoordinates K₁ v O)
    (A : Set P) (punctured : ∀ u∈coord.chart.source,u∈A ↔ (coord.chart u).2≠0) (i : RadiusPair coord)
    (e : OpenPartialHomeomorph P X) (W G : Set X)
    (matchGood : ∀ u∈(neighborhood coord i).val,u∈A ↔ e u∈G)
    (w : W) (bad : w.val∉G) (here : w∈realized e W (neighborhood coord i).val) :
    realized e W (neighborhood coord i).val∈𝓝 w := by
  let u : P := e.symm w.val
  have inside : u∈(neighborhood coord i).val := here.2
  have chartPoint : e u=w.val := e.right_inv here.1
  have outside : e u∉G := by rwa [chartPoint]
  have zero : (coord.chart u).2=0 := by
    by_contra h
    exact outside ((matchGood u inside).mp ((punctured u inside.1).mpr h))
  have center : w∈realized e W (openPatch coord i) := by
    refine ⟨here.1,inside.1,inside.2.1,?_⟩
    change (coord.chart u).2∈Metric.ball (0:Y) i.r
    rw [zero]
    exact Metric.mem_ball_self i.hr
  exact mem_of_superset ((realized_open e W _ (openPatch_open coord i)).mem_nhds center)
    (fun _ h => ⟨h.1,openPatch_subset coord i h.2⟩)

private theorem lift_neighborhood {X : Type*} [TopologicalSpace X] {W : Set X} (w : W)
    (V : Set W) (h : V∈𝓝 w) : ∃ A ∈ 𝓝 w.val,(Subtype.val : W → X) ⁻¹' A⊆V :=
  (mem_nhds_induced (Subtype.val : W → X) w V).mp h

private theorem interiorOfTwoTests {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : X → Y) (m : X → Z) (cp : Continuous p) (cm : Continuous m)
    (A : Set Y) (D₀ : Set Z) (op : IsOpen D₀) (x : X)
    (nearA : A ∈ 𝓝 (p x)) (inside : m x ∈ D₀) :
    x ∈ interior {t | p t ∈ A ∧ m t ∈ D₀} :=
  mem_interior_iff_mem_nhds.mpr (inter_mem (cp.continuousAt nearA)
    (cm.continuousAt (op.mem_nhds inside)))

private theorem pairedFiniteLower {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {W : Set X} {V : Set Y} {E : TopCat.{0}} {I : Type} [Preorder I]
    (proj : E ⟶ TopCat.of W) (j : W → V)
    (foot : I → Set W) (small : I → Set X) (large : I → Set Y) (marks : I → Set V)
    (opened : ∀ i, IsOpen (marks i))
    (markAt : ∀ i v, v ∈ foot i → j v ∈ marks i)
    (smallAt : ∀ i v, v ∈ foot i → v.val ∈ small i)
    (regions : ∀ i v, v ∈ foot i → small i ∈ 𝓝 v.val ∧ large i ∈ 𝓝 (j v).val)
    (inner : ∀ i v, v ∈ foot i → v ∈ interior (foot i))
    (refineAt : ∀ w : E, ∀ N : Neighborhood (proj w).val, ∀ M : Neighborhood (j (proj w)).val,
      ∃ i, proj w ∈ foot i ∧ small i ⊆ N.val ∧ large i ⊆ M.val)
    (order : ∀ i k, small i ⊆ small k → large i ⊆ large k →
      (∀ t : V, t.val ∈ large i → t ∈ marks k) → i ≤ k) :
    NestedCarrierResolution.AmbientBasis.FiniteLower proj foot := by
  classical
  intro labels w U hU hits
  let v : W := proj w
  have old (l : ↥labels) : small l.val ∈ 𝓝 v.val ∧ large l.val ∈ 𝓝 (j v).val :=
    regions l.val v (hits _ l.property)
  let marker : Set V := ⋂ l : ↥labels, marks l.val
  have nearMarker : marker ∈ 𝓝 (j v) :=
    (isOpen_iInter_of_finite fun l : ↥labels => opened l.val).mem_nhds
      (mem_iInter.mpr fun l => markAt _ v (hits _ l.property))
  obtain ⟨sm,hsm,smIn⟩ := lift_neighborhood v U hU
  obtain ⟨lg,hlg,lgIn⟩ := lift_neighborhood (j v) marker nearMarker
  let N : Neighborhood v.val :=
    ⟨sm ∩ ⋂ l : ↥labels, interior (small l.val),
      inter_mem hsm ((isOpen_iInter_of_finite fun l : ↥labels =>
        (isOpen_interior : IsOpen (interior (small l.val)))).mem_nhds
          (mem_iInter.mpr fun l => mem_interior_iff_mem_nhds.mpr (old l).1))⟩
  let M : Neighborhood (j v).val :=
    ⟨lg ∩ ⋂ l : ↥labels, interior (large l.val),
      inter_mem hlg ((isOpen_iInter_of_finite fun l : ↥labels =>
        (isOpen_interior : IsOpen (interior (large l.val)))).mem_nhds
          (mem_iInter.mpr fun l => mem_interior_iff_mem_nhds.mpr (old l).2))⟩
  obtain ⟨i,inside,inS,inL⟩ := refineAt w N M
  refine ⟨i,inner i v inside,?_,?_⟩
  · intro t ht
    exact @smIn t (inS (smallAt i t ht)).1
  · intro k hk
    let l : ↥labels := ⟨k,hk⟩
    apply order i k
    · exact fun _ hy => interior_subset (mem_iInter.mp (inS hy).2 l)
    · exact fun _ hy => interior_subset (mem_iInter.mp (inL hy).2 l)
    · intro t ht
      have allMarks : t ∈ marker := @lgIn t (inL ht).1
      exact mem_iInter.mp allMarks l

end AbstractRefinement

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
local notation "inclD" => (⟨fDisc,by exact Continuous.subtype_mk (Continuous.subtype_mk
  (Continuous.prodMk (Continuous.comp continuous_subtype_val continuous_subtype_val) continuous_const) _) _⟩ : C(smallDisc,Disc))
local notation "Charts" q:max => EnergySliceProductCharts (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R q
local notation "Real" q:max B:max U:max V:max => EnergySliceProductCharts.Realization (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε
  x s c b R hR q B U V

local notation "Z" => MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
local notation "μ" => EnergySliceProductCharts.fullMark (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric η frames canonical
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
local notation "f₀" => EnergySliceProductCharts.inclusionGerm (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R p
local notation "src" => carrier T.physical.small T.physical.big f₀ j₀ N₀
local notation "Bs" => Subtype.val (neighborhood T.physical.small src)
local notation "Bl" => Subtype.val (neighborhood T.physical.big j₀)
local notation "rS" => realized eS (retainedZeroSet) Bs
local notation "rL" => realized eL remaining Bl
local notation "locS" => ((Subtype.val : smallDisc → ↥retainedZeroSet) ⁻¹' rS)
local notation "locL" => ((Subtype.val : Disc → remaining) ⁻¹' rL)
local notation "sS" => markedSet full T.markChart locS ν
local notation "sL" => markedSet full T.markChart locL μ
local notation "maps" => EnergySliceProductCharts.maps_rooms (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR
  p H T.first T.second T.boxes

local notation "F" => rooms (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "Idx" => MatchedNormalCarriers.Index τ υ φ inclP F


local notation "Γ" => MatchedNormalCarriers.mixedNodes τ υ φ inclP F
local notation "sheetPoint" => (TopCat.ofHom (⟨fun w : Atlas.PullbackTotal full ν => Prod.fst (Subtype.val w),
  continuous_fst.comp continuous_subtype_val⟩ : C(Atlas.PullbackTotal full ν,smallDisc)))

def footprint : Set smallDisc := {w | w.val∈rS ∧ ν w∈(full).domain T.markChart}
local notation "feet" => footprint (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

theorem exact_foot (i : Idx) : (Γ i).val.1=sheetPoint ⁻¹' feet i := rfl

theorem regions_near (v : smallDisc) (inside : v∈feet T) :
    (F T).small.val.2∈𝓝 v.val ∧ (F T).large.val.2∈𝓝 (inclP v.val) := by
  let zeroGood : Set (EnergyTangentProduct (a).val) :=
    {u | ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (a).val u) (0 : Pol) α)}
  have gs : ∀ y∈Bs,y∈zeroGood ↔ (eS) y∈smallG := fun y hy =>
    ⟨fun h => ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
      ((eS) y) 0 (T.boxes.keepSmall hy)).1,h⟩,And.right⟩
  have gl : ∀ y∈Bl,y∈good a ↔ (eL) y∈ambientGood := fun y hy =>
    ⟨fun h => ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
      ((eL) y).1 ((eL) y).2 (T.boxes.keepLarge hy)).1,h⟩,And.right⟩
  have sourceRoom : v.val∈rS := inside.1
  have targetRoom : inclP v.val∈rL := maps sourceRoom
  have targetBad : (inclP v.val).val∉ambientGood := v.property
  exact ⟨inside_open_box (H).small zeroGood (H).source_good src eS retainedZeroSet smallG gs
      v.val v.property sourceRoom,
    inside_open_box (H).big (good a) (H).target_good j₀ eL remaining ambientGood gl
      (inclP v.val) targetBad targetRoom⟩

local notation "regions" => regions_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

theorem foot_interior (v : smallDisc) (inside : v∈feet T) : v∈interior (feet T) := by
  exact interiorOfTwoTests (Subtype.val : smallDisc → ↥retainedZeroSet) ν
    continuous_subtype_val (ν).continuous rS ((full).domain T.markChart) ((full).opens T.markChart)
    v (regions T v inside).1 inside.2

/-- Each finite family of labels containing the current small
discriminant point has a common lower bound in the full paired order.
The new small footprint is also contained in the prescribed open germ. -/
theorem finite_lower : NestedCarrierResolution.AmbientBasis.FiniteLower sheetPoint (fun i : Idx => feet i) := by
  refine pairedFiniteLower (W := smallDisc) (V := Disc) (I := Idx) sheetPoint fDisc
    (fun i => feet i) (fun i => (F i).small.val.2) (fun i => (F i).large.val.2)
    (fun i => (μ) ⁻¹' (full).domain (show Z from i).markChart)
    (fun i => ((full).opens (show Z from i).markChart).preimage (μ).continuous)
    (fun _ _ h => h.2) (fun _ _ h => h.1) (fun i => regions i)
    (fun i => foot_interior (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames i) ?_ ?_
  · intro w N M₀
    obtain ⟨i,here,_,small,large⟩ := MatchedEnergyRoom.cofinal (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames w N M₀
    exact ⟨i,(show w ∈ (F i).small.val.1 from mem_of_mem_nhds here),small,large⟩
  · intro i j aS aL mk
    change (F i).small ≤ (F j).small ∧ (F i).large ≤ (F j).large
    exact ⟨⟨fun y hy => ⟨aS hy.1,mk (fDisc y.val.1) ((F i).parameter_maps hy.1)⟩,aS⟩,
      ⟨fun y hy => ⟨aL hy.1,mk y.val.1 hy.1⟩,aL⟩⟩

theorem matched_augmentation_isIso (j : ℕ) :
    IsIso (HomologicalComplex.homologyMap (NestedCarrierResolution.augmentation τ Γ) j) :=
  NestedCarrierResolution.AmbientBasis.ambient_augmentation_of_lower τ sheetPoint (fun _ => rfl)
    (fun i : Idx => feet i) Γ (exact_foot (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames)
    (finite_lower (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames) j

end MatchedEnergyRoom
#print axioms MatchedEnergyRoom.finite_lower
#print axioms MatchedEnergyRoom.matched_augmentation_isIso
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
