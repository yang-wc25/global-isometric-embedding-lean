import CriticalEmbedding.Coefficients.NativeMatchedCalibration

/-! A common flag label contains a pair of zero/full rectangles and a
rectangle of the full all-polynomial diagram. The small zero stratum of
every label lies entirely inside one marked chart, and the full side
maps to its chosen all-polynomial rectangle. The joint order admits
simultaneous lower bounds through each original sheet point. -/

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


open SignedSubspaceChains SignedSingular NestedNormalFlags CostalkFlagProducts NormalThomCoverCone
  SignedNormalChainComparison OriginalNormalProductComparison SingularSubdivision.Realization

local notation "smallN" => smallNodes τ υ φ inclP F
local notation "largeN" => largeNodes τ υ φ inclP F
local notation "X₁" => (Atlas.PullbackTotal full ν)
local notation "X₂" => (Atlas.PullbackTotal full μ)
local notation "π₁" => (TopCat.ofHom (⟨fun w : X₁ => w.val.1.val,
  continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)⟩ : C(X₁,smallBadᶜ)))
local notation "π₂" => fullEnergyCarrierFoot D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames
local notation "Patch" t => EnergyOrientationPatch D raw z m ρ sf θ d ds δ C code ε x s c b R
  (t : Disc).val.val.1 (t : Disc).val.val.2

variable (P₀ : (t : Disc) → Patch t)
open NestedCarrierResolution
local notation "atE" t => (t : Disc).val.val.1
local notation "chartE" => (fun t : Disc => hemi (atE t))
local notation "coords" => (fun t : Disc => (P₀ t).coord)
local notation "guards" => fullEnergyRoomGuard D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "JJ" => FullEnergyRoomIndex D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "fullRoom" => RealizedAtlas.room remaining trueGood chartE coords guards
local notation "fullN" => RealizedAtlas.carrierNodes remaining trueGood chartE coords guards υ π₂ (fun _ => rfl)
local notation "πD" => (TopCat.ofHom (⟨fun w : X₁ => w.val.1,continuous_fst.comp continuous_subtype_val⟩ : C(X₁,smallDisc)))
local notation "feet" => footprint D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames

/-- Both projections of the labels are monotone. Saturation is required
on the actual full zero locus of the matched rectangle. -/
def FullLink := {p : Idx × JJ // (F p.1).large.val.2⊆fullRoom p.2 ∧
    ∀ t : Disc,t.val∈(F p.1).large.val.2 → μ t∈(full).domain p.1.markChart}

local notation "L" => FullLink D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀
instance : Preorder L := inferInstanceAs (Preorder {p : Idx×JJ // _})

def toMatched : L →o Idx := ⟨fun w => w.val.1,fun _ _ le => le.1⟩
def toFullRoom : L →o JJ := ⟨fun w => w.val.2,fun _ _ le => le.2⟩

local notation "getM" => toMatched D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀
local notation "getF" => toFullRoom D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀

theorem full_sheet_inside (l : L) : (F (getM l)).large.val.1⊆(fullN (getF l)).val.1 :=
  fun _ h => l.property.1 h.1

theorem small_saturated (l : L) (t : smallDisc) (inside : t.val∈(F (getM l)).small.val.2) :
    ν t∈(full).domain (getM l).markChart :=
  l.property.2 (fDisc t) ((F (getM l)).parameter_maps inside)

private theorem neighborhood_above {Y : Type} [TopologicalSpace Y] {A : Set Y} (u : A) {V : Set A}
    (near : V∈𝓝 u) : ∃ B∈𝓝 u.val,(Subtype.val : A → Y) ⁻¹' B⊆V :=
  (mem_nhds_induced (Subtype.val : A → Y) u _).mp near

theorem linked_finite_lower : AmbientBasis.FiniteLower πD (fun w : L => feet (getM w)) := by
  classical
  intro J w U near hit
  let v : smallDisc := w.val.1
  let t : Disc := fDisc v
  let i₀ (j : ↥J) := getM j.val
  let j₀' (j : ↥J) := getF j.val
  have smOld (j : ↥J) : (F (i₀ j)).small.val.2∈𝓝 v.val :=
    (regions_near D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames
      (i₀ j) v (hit j.val j.property)).1
  have lgOld (j : ↥J) : (F (i₀ j)).large.val.2∈𝓝 t.val :=
    (regions_near D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames
      (i₀ j) v (hit j.val j.property)).2
  let ℓ := ⋂ j : ↥J,interior (F (i₀ j)).large.val.2
  have nℓ : ℓ∈𝓝 t.val := (isOpen_iInter_of_finite fun _ : ↥J => isOpen_interior).mem_nhds
    (mem_iInter.mpr fun j => mem_interior_iff_mem_nhds.mpr (lgOld j))
  let cuts := ⋂ j : ↥J,(μ) ⁻¹' (full).domain (i₀ j).markChart
  have ncut : cuts∈𝓝 t := (isOpen_iInter_of_finite fun j : ↥J => ((full).opens _).preimage (μ).continuous).mem_nhds
    (mem_iInter.mpr fun j => (hit j.val j.property).2)
  obtain ⟨B,nB,boundB⟩ := neighborhood_above t ncut
  let kept := (isClosed_energyExceptional D raw z m ρ sf θ d ds δ C code ε x s c R metric
    hn inj η frames hR hf hs).isOpen_compl
  obtain ⟨j,center,openJ,subJ⟩ := RealizedAtlas.box_in_neighborhood remaining trueGood chartE coords guards
    (fun t : Disc => t.val) (fun _ => ⟨mem_univ _,mem_univ _⟩)
    (fun t => Prod.ext (energyChart_center R hR (atE t)) rfl) kept
    (fullEnergyRoomGuard_near D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀)
    (fullEnergyRoom_sign D raw z m ρ sf θ d ds δ C code ε x s c b R hR P₀)
    t (B∩ℓ) (inter_mem nB nℓ)
  obtain ⟨A,nA,boundA⟩ := neighborhood_above v near
  let sg : Neighborhood v.val := ⟨A∩⋂ h : ↥J,interior (F (i₀ h)).small.val.2,inter_mem nA
    ((isOpen_iInter_of_finite fun _ : ↥J => isOpen_interior).mem_nhds
      (mem_iInter.mpr fun h => mem_interior_iff_mem_nhds.mpr (smOld h)))⟩
  let lg : Neighborhood (inclP v.val) := ⟨fullRoom j,mem_interior_iff_mem_nhds.mp openJ⟩
  let i : Idx := atRoot D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames v sg lg
  have atW := supports_at_center D raw z m ρ sf θ d ds δ C code ε x s c b R
    hR hf hs metric hn inj η frames i w rfl
  have largeBound : (F i).large.val.2⊆fullRoom j := atW.2.2.2
  have mark : i.physical.mark=(μ) t :=
    (center_mark D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames i).symm
  have address : i.markChart=(full).atPoint ((μ) t) :=
    congrArg (full).atPoint mark
  let link : L := ⟨(i,j),largeBound,fun z hz => by
    have orig := fullEnergyRoom_mark D raw z m ρ sf θ d ds δ C code ε x s c b R
      hR hf hs metric hn inj η frames P₀ j z (largeBound hz)
    rw [address]
    simpa only [center] using orig⟩
  have vin : v∈feet i := mem_of_mem_nhds atW.1
  refine ⟨link,foot_interior D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames
    i v vin,fun a ha => boundA ((atW.2.2.1 ha.1).1),?_⟩
  intro k hk
  let z₀ : ↥J := ⟨k,hk⟩
  have incS : (F i).small.val.2⊆(F (i₀ z₀)).small.val.2 :=
    fun _ h => interior_subset (mem_iInter.mp (atW.2.2.1 h).2 z₀)
  have incJ : fullRoom j⊆(F (i₀ z₀)).large.val.2 :=
    fun _ h => interior_subset (mem_iInter.mp (subJ h).2 z₀)
  have incL := largeBound.trans incJ
  have markers (q : Disc) (hq : q.val∈(F i).large.val.2) : μ q∈(full).domain (i₀ z₀).markChart :=
    mem_iInter.mp (boundB (subJ (largeBound hq)).1) z₀
  refine ⟨?_,incJ.trans k.property.1⟩
  change (F i).small≤(F (i₀ z₀)).small ∧ (F i).large≤(F (i₀ z₀)).large
  exact ⟨⟨fun y hy => ⟨incS hy.1,markers (fDisc y.val.1) ((F i).parameter_maps hy.1)⟩,incS⟩,
    ⟨fun y hy => ⟨incL hy.1,markers y.val.1 hy.1⟩,incL⟩⟩

def linkNodes : L →o Carrier τ (TopCat.of (smallBadᶜ)) := (smallN).comp getM

local notation "ls" => linkNodes D raw z m ρ sf θ d ds δ C code ε x s c b R hR hf hs metric hn inj η frames P₀

theorem link_augmentation (k : ℕ) : IsIso (HomologicalComplex.homologyMap (augmentation τ ls) k) :=
  AmbientBasis.ambient_augmentation_of_lower τ πD (fun _ => rfl) (fun w : L => feet (getM w)) ls
    (fun _ => rfl) (linked_finite_lower D raw z m ρ sf θ d ds δ C code ε x s c b R
      hR hf hs metric hn inj η frames P₀) k

end MatchedEnergyRoom
#print axioms MatchedEnergyRoom.linked_finite_lower
#print axioms MatchedEnergyRoom.link_augmentation
end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
