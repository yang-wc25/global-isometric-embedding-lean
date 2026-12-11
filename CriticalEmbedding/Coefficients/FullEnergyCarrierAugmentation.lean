import CriticalEmbedding.Coefficients.RealizedCarrierAtlas
import CriticalEmbedding.Coefficients.RetainedEnergyGeneratorCover
import CriticalEmbedding.Coefficients.NativeMatchedRectangles
import CriticalEmbedding.Coefficients.MarkedRectangleRestrictions

/-!
# Signed augmentation on the entire retained large energy discriminant

The labels include every polynomial center over the original product
of energy spheres. Each realized closed box stays in its own hemisphere
and its own marked sheet chart. No common ambient vector space is
chosen for two different energy centers.
-/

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

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi) {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "K" => (fun a : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,a,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) D raw z sf ds x)

local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Host" => HeldChartMark E₀ (n/20)
local notation "Y₀" => StressCoordinateModel n
local notation "Fr" => (Fin (2*n-1) → Host → Y₀)
local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore I₀ M) x →L[ℝ] normalSpace (I := I₀) f x)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Row" => frameOptionalRow D raw z sf ds b x
local notation "Read" => originalNominatedRead D raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c
local notation "Dir" => originalNominatedDirection (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) z.oldRows
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "A₀" => z.oldRows
local notation "compression" => fullEnergyCompression (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c
local notation "good" a => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "except" => exceptionalOriginalSet (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => prescribedEnergyGood (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)
local notation "hemi" a => OpenPartialHomeomorph.prod (energyProductHemisphere R hR a) (OpenPartialHomeomorph.refl Pol)
local notation "atMark" => fullEnergyMarkedRoot (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c

open IntegralOrientationCover ResidualOrientationCover
local notation "Disc" => ((trueGood)ᶜ : Set remaining)
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))
local notation "Orientation" => markOrientation z.oldRows K (Fin mDim) (Fin cDim)
local notation "Tangent" a => (EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol)
local notation "Patch" a:max u:max => EnergyOrientationPatch (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R a u
local notation "normalChart" a:max u:max H:max => EnergyOrientationPatch.normChart (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R a u H

variable (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞
    (solvedScalarFamily (CoupledQuint.measuring pos D.name
      (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
      (paidSiteColor (n := n))) ds (fun (point : M) (i : Fin (D.beforePulse+1)) =>
        restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw i point) ε))
  (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (hn : 100≤n) (inj : Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
  (frames : NativeOptionalFramesOn (I := 𝓘(ℝ,CriticalEmbedding.E n)) (n := n) (M := M)
    (pos := pos) (Nmin := Nmin) (code := code) D raw z sf ds b m ρ θ d metric lo hi δ C ε η)

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code)
  x D raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MarkedRectangleRestrictions NormalSlicePatches NestedCarrierResolution

local notation "At" => (fun t : Disc => Prod.fst (Subtype.val (Subtype.val t)))
local notation "PolAt" => (fun t : Disc => Prod.snd (Subtype.val (Subtype.val t)))
local notation "ModelAt" => (fun t : Disc => EnergyTangentProduct (Subtype.val (At t)) × Pol)
local notation "chartAtMark" => (fun t : Disc => hemi (At t))
local notation "origin" => (fun t : Disc => ((0,PolAt t) : ModelAt t))
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
local notation "μ" => EnergySliceProductCharts.fullMark (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric η frames canonical
local notation "Lift" => Atlas.PullbackTotal full μ
local notation "deckFull" => fullFlip full μ
local notation "address" t => Atlas.atPoint full ((μ) t)
local notation "markWindow" t:max => Atlas.domain full (address t)

def fullEnergyCarrierFoot : TopCat.of Lift ⟶ TopCat.of remaining :=
  TopCat.ofHom ⟨fun w => w.val.1.val,continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)⟩

local notation "foot" => fullEnergyCarrierFoot (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

variable (H : (t : (
    let fiberSpace := normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x
    let rowSpace := J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ] fiberSpace
    let sphereSpace := EnergySphereProduct (V := EnergyColumnSpace fiberSpace) R
    let excluded := exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ rowSpace)
    let visible := ({w : sphereSpace × rowSpace | (Subtype.val (Prod.fst w),Prod.snd w)∉excluded} : Set (sphereSpace × rowSpace))
    let ambientSet := prescribedEnergyGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) D raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ rowSpace)
    (((Subtype.val : visible → sphereSpace × rowSpace) ⁻¹' ambientSet)ᶜ : Set visible))) → EnergyOrientationPatch (f := f) (lo := lo) (hi := hi) (code := code)
    D raw z m ρ sf θ d ds δ C ε x s c b R (Prod.fst (Subtype.val (Subtype.val t)))
    (Prod.snd (Subtype.val (Subtype.val t))))

def fullEnergyRoomGuard (t : Disc) : Set (ModelAt t) :=
  (H t).domain ∩ {p | ∀ hr : (chartAtMark t) p∈remaining,∀ loss : (⟨(chartAtMark t) p,hr⟩ : remaining)∉trueGood,
    (μ) ⟨⟨(chartAtMark t) p,hr⟩,loss⟩∈markWindow t}

local notation "guardAt" => fullEnergyRoomGuard (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
local notation "coordAt" => (fun t : Disc => EnergyOrientationPatch.coord (H t))
local notation "keptOpen" => IsClosed.isOpen_compl (isClosed_energyExceptional (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R metric
  hn inj η frames hR hf hs)

theorem fullEnergyRoomGuard_near (t : Disc) : guardAt t∈𝓝 (origin t) := by
  have src : origin t∈(chartAtMark t).source := ⟨mem_univ _,mem_univ _⟩
  have cen : (chartAtMark t) (origin t)=t.val.val := Prod.ext (energyChart_center R hR (At t)) rfl
  have openMark : IsOpen ((μ) ⁻¹' markWindow t) := ((full).opens _).preimage (μ).continuous
  have nb : (μ) ⁻¹' markWindow t∈𝓝 t := openMark.mem_nhds ((full).contains _)
  obtain ⟨A,near,small⟩ := (mem_nhds_induced (Subtype.val : Disc → remaining) t _).mp nb
  have pulled := coordinate_neighborhood (chartAtMark t) remaining src cen
    ((keptOpen).mem_nhds t.val.property) (⟨A,near⟩ : NormalHomologyCostalk.Neighborhood t.val)
  refine inter_mem ((H t).opens.mem_nhds (H t).contains) ?_
  filter_upwards [pulled] with p hp
  intro hr loss
  exact small (hp.2.2 hr)

theorem fullEnergyRoom_sign (t : Disc) :
    ∀ᶠ p in 𝓝 (origin t),∀ h : (chartAtMark t) p∈remaining,
      ((⟨(chartAtMark t) p,h⟩ : remaining)∈trueGood ↔ ((H t).coord.chart p).2≠0) := by
  filter_upwards [(H t).opens.mem_nhds (H t).contains] with p hp
  intro keep
  have rank := (not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code)
    D raw z m ρ sf θ d ds δ C ε x s c R
    ((chartAtMark t) p).1 ((chartAtMark t) p).2 keep).1
  have goodPhysical : (⟨(chartAtMark t) p,keep⟩ : remaining)∈trueGood ↔ p∈good (At t) :=
    ⟨And.right,fun onto => ⟨rank,onto⟩⟩
  exact goodPhysical.trans ((H t).good p ((H t).inside hp))

abbrev FullEnergyRoomIndex := RealizedAtlas.BoxIndex remaining trueGood chartAtMark coordAt guardAt

local notation "Idx" => FullEnergyRoomIndex (f := f) (lo := lo) (hi := hi) (code := code)
  D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
local notation "carrier" => RealizedAtlas.carrierNodes remaining trueGood chartAtMark coordAt guardAt deckFull foot (fun _ => rfl)

/-- The local matrix and local marked generator supplied by the actual
energy coefficient can therefore be used on every lifted loss point in
its rectangle. -/
theorem fullEnergyRoom_mark (i : Idx) (t : Disc) (inRoom : t.val∈RealizedAtlas.room remaining trueGood chartAtMark coordAt guardAt i) :
    (μ) t∈markWindow i.index := by
  let e := chartAtMark i.index
  let p := e.symm t.val.val
  have hp : p∈(NormalHomologyCostalk.neighborhood (H i.index).coord i.radii).val := inRoom.2
  have eq : e p=t.val.val := e.right_inv inRoom.1
  have keep : e p∈remaining := eq.symm ▸ t.val.property
  have samePoint : (⟨e p,keep⟩ : remaining)=t.val := Subtype.ext eq
  have loss : (⟨e p,keep⟩ : remaining)∉trueGood := samePoint.symm ▸ t.property
  have h := (i.guard_inside hp).2 keep loss
  exact (Subtype.ext samePoint : (⟨⟨e p,keep⟩,loss⟩ : Disc)=t) ▸ h

theorem fullEnergyRoom_augmentation (n₀ : ℕ) :
    IsIso (homologyMap (augmentation deckFull carrier) n₀) := by
  apply RealizedAtlas.augmentation_isIso remaining trueGood chartAtMark coordAt guardAt
    (fun t : Disc => t.val) (fun _ => ⟨mem_univ _,mem_univ _⟩)
    (fun t => Prod.ext (energyChart_center R hR (At t)) rfl) keptOpen
    (fullEnergyRoomGuard_near (f := f) (lo := lo) (hi := hi) (code := code)
      D raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H)
    (fullEnergyRoom_sign (f := f) (lo := lo) (hi := hi) (code := code)
      D raw z m ρ sf θ d ds δ C ε x s c b R hR H)
    deckFull foot (fun _ => rfl) (fun w => ⟨w.val.1,rfl⟩) (fun w => w.val.1.property)

#print axioms fullEnergyCarrierFoot
#print axioms fullEnergyRoomGuard
#print axioms fullEnergyRoomGuard_near
#print axioms fullEnergyRoom_sign
#print axioms FullEnergyRoomIndex
#print axioms fullEnergyRoom_mark
#print axioms fullEnergyRoom_augmentation

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
