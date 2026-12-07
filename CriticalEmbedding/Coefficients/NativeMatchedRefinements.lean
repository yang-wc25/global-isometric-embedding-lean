import CriticalEmbedding.Coefficients.NativeMatchedFlagCarriers
import CriticalEmbedding.Coefficients.CarrierBasisAugmentation

/-! Finite common refinements in the true pair of parameter diagrams.
At a retained root the normal coordinate vanishes, so the original
closed normal disk contains an open ambient neighborhood. The mark
charts are open on the discriminant and lift to ambient neighborhoods.
These two facts pay all four old inclusions at once. -/

noncomputable section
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

variable (D : NativeInventory I₀ M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → Amb} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Freq →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "K" => (fun a : Angles => (Hold (x,a,s)).ker)
local notation "Rows" => (fun _ : Angles => originalMaskedOptional D raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → Old x →L[ℝ] Nrm x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ E₀)


local notation "yAt" => (fun (v : Ang) => (extChartAt I₀ x x,v,s.val : Host))
local notation "Mark" => (Ang × Nrm x)


open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) z.oldRows
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "compression" => fullEnergyCompression D raw z m ρ sf θ d ds δ C code ε x s c
local notation "good" a => {p : EnergyTangentProduct (a : Sphere).val × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (a : Sphere).val p.1) p.2 α)}
local notation "except" => exceptionalOriginalSet D raw z m ρ sf θ d ds δ C code ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (q.1.val,q.2)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => prescribedEnergyGood D raw z m ρ sf θ d ds δ C code ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)
local notation "hemi" a => (energyProductHemisphere R hR a).prod (OpenPartialHomeomorph.refl Pol)
local notation "atMark" => fullEnergyMarkedRoot D raw z m ρ sf θ d ds δ C code ε x s c

open IntegralOrientationCover ResidualOrientationCover
local notation "Disc" => ((trueGood)ᶜ : Set remaining)
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))
local notation "Orientation" => markOrientation z.oldRows K (Fin mDim) (Fin cDim)

variable (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
  (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
  (hn : 100≤n) (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (η : ℝ)
  (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε η)

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas x D raw z m ρ sf θ d ds b metric
  lo hi ε δ C code s hn inj η frames hf hs

open FlagStarRows.ClosedIncidence DiscriminantCostalkTransport NormalGermChainCarriers
  ResidualHomologyPatch SignedNormalChainComparison OriginalNormalProductComparison
open CategoryTheory MarkedSliceProduct
local notation "smallBad" => ({v : Sphere | (v.val,(0 : Pol))∈except} : Set Sphere)
local notation "smallG" => prescribedSmallGood D raw z m ρ sf θ d ds δ C code ε x s c R
local notation "smallGood" => ((Subtype.val : smallBadᶜ → Sphere) ⁻¹' smallG)
local notation "smallDisc" => ((smallGood)ᶜ : Set smallBadᶜ)
open MarkedRectangleRestrictions MatchedNormalCarriers NormalSlicePatches
  CategoryTheory.Limits NormalHomologyDegrees LocalRelativeHomology NormalChains
local notation "inclP" => deletedAmbientInclusion D raw z m ρ sf θ d ds δ C code ε x s c R
local notation "fDisc" => retainedDiscriminantInclusion D raw z m ρ sf θ d ds δ C code ε x s c R
local notation "inclD" => (⟨fDisc,by exact ((((continuous_subtype_val.comp continuous_subtype_val).prodMk
  continuous_const).subtype_mk _).subtype_mk _)⟩ : C(smallDisc,Disc))
local notation "Charts" q => EnergySliceProductCharts D raw z m ρ sf θ d ds δ C code ε x s c b R q
local notation "Real" q B U V => EnergySliceProductCharts.Realization D raw z m ρ sf θ d ds δ C code ε
  x s c b R hR q B U V

local notation "Z" => MatchedEnergyRoom D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
local notation "μ" => EnergySliceProductCharts.fullMark D raw z m ρ sf θ d ds δ C code ε x s c b R
  hR hf hs metric η frames canonical
local notation "ν" => (μ).comp inclD
local notation "φ" => TopCat.ofHom (globalLift full ν μ inclD (fun _ => rfl))
local notation "τ" => fullFlip full ν
local notation "υ" => fullFlip full μ

namespace MatchedEnergyRoom

variable (T : Z)
local notation "p" => T.center
local notation "H" => T.physical
local notation "a" => T.center.val.val
local notation "eS" => energyProductHemisphere R hR a
local notation "eL" => hemi a
local notation "j₀" => T.boxes.target
local notation "N₀" => T.boxes.sourceBound
local notation "f₀" => EnergySliceProductCharts.inclusionGerm D raw z m ρ sf θ d ds δ C code ε x s c R p
local notation "src" => carrier (H).small (H).big f₀ j₀ N₀
local notation "Bs" => (neighborhood (H).small src).val
local notation "Bl" => (neighborhood (H).big j₀).val
local notation "rS" => realized eS (smallBadᶜ) Bs
local notation "rL" => realized eL remaining Bl
local notation "locS" => ((Subtype.val : smallDisc → (smallBadᶜ)) ⁻¹' rS)
local notation "locL" => ((Subtype.val : Disc → remaining) ⁻¹' rL)
local notation "sS" => markedSet full T.markChart locS ν
local notation "sL" => markedSet full T.markChart locL μ
local notation "maps" => EnergySliceProductCharts.maps_rooms D raw z m ρ sf θ d ds δ C code ε x s c b R hR
  p H T.first T.second T.boxes

local notation "F" => rooms D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames

local notation "Idx" => MatchedNormalCarriers.Index τ υ φ inclP F
local notation "Γ" => MatchedNormalCarriers.mixedNodes τ υ φ inclP F
local notation "π" => (TopCat.ofHom ⟨fun w : Atlas.PullbackTotal full ν => w.val.1,
  continuous_fst.comp continuous_subtype_val⟩ : TopCat.of (Atlas.PullbackTotal full ν) ⟶ TopCat.of smallDisc)

def footprint : Set smallDisc := {w | w.val∈rS ∧ ν w∈(full).domain T.markChart}
local notation "feet" => footprint D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames

theorem exact_foot (i : Idx) : (Γ i).val.1=π ⁻¹' feet i := rfl

private theorem inside_open_box {P Y X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [TopologicalSpace X]
    {K₁ : P → Y} {v : P} {O : Set P} (J : ResidualCoordinates K₁ v O)
    (A : Set P) (punctured : ∀ u∈J.chart.source,u∈A ↔ (J.chart u).2≠0) (i : RadiusPair J)
    (e : OpenPartialHomeomorph P X) (W G : Set X)
    (matchGood : ∀ u∈(neighborhood J i).val,u∈A ↔ e u∈G)
    (w : W) (bad : w.val∉G) (here : w∈realized e W (neighborhood J i).val) :
    realized e W (neighborhood J i).val∈𝓝 w := by
  let u := e.symm w.val
  have inside : u∈(neighborhood J i).val := here.2
  have zero : (J.chart u).2=0 := by
    by_contra h
    exact bad ((e.right_inv here.1) ▸ (matchGood u inside).mp ((punctured u inside.1).mpr h))
  have center : w∈realized e W (openPatch J i) := by
    refine ⟨here.1,inside.1,inside.2.1,?_⟩
    change (J.chart u).2∈Metric.ball (0:Y) i.r
    rw [zero]
    exact Metric.mem_ball_self i.hr
  exact mem_of_superset ((realized_open e W _ (openPatch_open J i)).mem_nhds center)
    (fun _ h => ⟨h.1,openPatch_subset J i h.2⟩)

theorem regions_near (v : smallDisc) (inside : v∈feet T) :
    (F T).small.val.2∈𝓝 v.val ∧ (F T).large.val.2∈𝓝 (inclP v.val) := by
  let A := (fun u : EnergyTangentProduct (a).val =>
    ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (a).val u) 0 α))
  have gs : ∀ y∈Bs,y∈{v | A v} ↔ (eS) y∈smallG := fun y hy =>
    ⟨fun h => ⟨(not_exceptional_energy D raw z m ρ sf θ d ds δ C code ε x s c R
      ((eS) y) 0 (T.boxes.keepSmall hy)).1,h⟩,And.right⟩
  have gl : ∀ y∈Bl,y∈good a ↔ (eL) y∈ambientGood := fun y hy =>
    ⟨fun h => ⟨(not_exceptional_energy D raw z m ρ sf θ d ds δ C code ε x s c R
      ((eL) y).1 ((eL) y).2 (T.boxes.keepLarge hy)).1,h⟩,And.right⟩
  exact ⟨inside_open_box (H).small {v | A v} (H).source_good src eS _ _ gs v.val v.property inside.1,
    inside_open_box (H).big _ (H).target_good j₀ eL _ _ gl (inclP v.val) v.property (maps inside.1)⟩

local notation "regions" => regions_near D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames

theorem foot_interior (v : smallDisc) (inside : v∈feet T) : v∈interior (feet T) :=
  mem_interior_iff_mem_nhds.mpr (inter_mem
    (continuous_subtype_val.continuousAt (regions T v inside).1)
    ((ν).continuous.continuousAt (((full).opens T.markChart).mem_nhds inside.2)))

private theorem lift_neighborhood {X : Type} [TopologicalSpace X] {W : Set X} (w : W)
    (V : Set W) (h : V∈𝓝 w) : ∃ A ∈ 𝓝 w.val,(Subtype.val : W → X) ⁻¹' A⊆V :=
  (mem_nhds_induced (Subtype.val : W → X) w V).mp h

/-- Each finite family of labels containing the current small
discriminant point has a common lower bound in the full paired order.
The new small footprint is also contained in the prescribed open germ. -/
theorem finite_lower : NestedCarrierResolution.AmbientBasis.FiniteLower π (fun i : Idx => feet i) := by
  classical
  intro J w U near hits
  let v : smallDisc := w.val.1
  have oldS (t : ↥J) := (regions t.val v (hits t.val t.property)).1
  have oldL (t : ↥J) := (regions t.val v (hits t.val t.property)).2
  let marker : Set Disc := ⋂ t : ↥J,(μ) ⁻¹' (full).domain t.val.markChart
  have markerNear : marker∈𝓝 (fDisc v) :=
    (isOpen_iInter_of_finite fun t : ↥J => ((full).opens t.val.markChart).preimage (μ).continuous).mem_nhds
      (mem_iInter.mpr fun t => (hits t.val t.property).2)
  obtain ⟨sm,hsm,smIn⟩ := lift_neighborhood v U near
  obtain ⟨lg,hlg,lgIn⟩ := lift_neighborhood (fDisc v) marker markerNear
  let smallCut : Neighborhood v.val := ⟨sm∩⋂ t : ↥J,interior (F t.val).small.val.2,
    inter_mem hsm ((isOpen_iInter_of_finite fun _ : ↥J => isOpen_interior).mem_nhds
      (mem_iInter.mpr fun t => mem_interior_iff_mem_nhds.mpr (oldS t)))⟩
  let largeCut : Neighborhood (inclP v.val) := ⟨lg∩⋂ t : ↥J,interior (F t.val).large.val.2,
    inter_mem hlg ((isOpen_iInter_of_finite fun _ : ↥J => isOpen_interior).mem_nhds
      (mem_iInter.mpr fun t => mem_interior_iff_mem_nhds.mpr (oldL t)))⟩
  let i : Z := atRoot D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames v smallCut largeCut
  have data := supports_at_center D raw z m ρ sf θ d ds δ C code ε x s c b R hR
    hf hs metric hn inj η frames i w rfl
  have inside : v∈feet i := mem_of_mem_nhds data.1
  refine ⟨i,foot_interior D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames i v inside,
    fun t ht => smIn ((data.2.2.1 ht.1).1),?_⟩
  intro j hj
  let l : ↥J := ⟨j,hj⟩
  have aS : (F i).small.val.2⊆(F j).small.val.2 :=
    fun _ hy => interior_subset (mem_iInter.mp (data.2.2.1 hy).2 l)
  have aL : (F i).large.val.2⊆(F j).large.val.2 :=
    fun _ hy => interior_subset (mem_iInter.mp (data.2.2.2 hy).2 l)
  have mk (t : Disc) (ht : t.val∈(F i).large.val.2) : μ t∈(full).domain j.markChart :=
    mem_iInter.mp (lgIn (show t.val∈lg from (data.2.2.2 ht).1)) l
  change (F i).small≤(F j).small ∧ (F i).large≤(F j).large
  exact ⟨⟨fun y hy => ⟨aS hy.1,mk (fDisc y.val.1) ((F i).parameter_maps hy.1)⟩,aS⟩,
    ⟨fun y hy => ⟨aL hy.1,mk y.val.1 hy.1⟩,aL⟩⟩

theorem matched_augmentation_isIso (j : ℕ) :
    IsIso (HomologicalComplex.homologyMap (NestedCarrierResolution.augmentation τ Γ) j) :=
  NestedCarrierResolution.AmbientBasis.ambient_augmentation_of_lower τ π (fun _ => rfl)
    (fun i : Idx => feet i) Γ (exact_foot D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames)
    (finite_lower D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames) j

end MatchedEnergyRoom
#print axioms MatchedEnergyRoom.finite_lower
#print axioms MatchedEnergyRoom.matched_augmentation_isIso
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
