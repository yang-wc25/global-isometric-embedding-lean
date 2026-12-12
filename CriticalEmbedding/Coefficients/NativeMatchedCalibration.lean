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
local notation "compression" => fullEnergyCompression (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "good" a:max => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "except" => exceptionalOriginalSet (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => rectangleAmbientGood (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)
local notation "hemi" a:max => OpenPartialHomeomorph.prod (energyProductHemisphere R hR a) (OpenPartialHomeomorph.refl Pol)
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
local notation "inclD" => (⟨fDisc,by exact Continuous.subtype_mk (Continuous.subtype_mk
  (Continuous.prodMk (Continuous.comp continuous_subtype_val continuous_subtype_val) continuous_const) _) _⟩ : C(smallDisc,Disc))
local notation "Charts" q:max => EnergySliceProductCharts (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R q
local notation "Real" q:max B:max U:max V:max => EnergySliceProductCharts.Realization (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε
  x s c b R hR q B U V

local notation "Z" => MatchedEnergyRoom (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
local notation "μ" => EnergySliceProductCharts.fullMark (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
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
local notation "π₁" => (TopCat.ofHom (⟨fun w : X₁ => Subtype.val (Prod.fst (Subtype.val w)),
  continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)⟩ : C(X₁,↥retainedZeroSet)))
local notation "π₂" => fullEnergyCarrierFoot (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "Patch" t:max => EnergyOrientationPatch (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  (Prod.fst (Subtype.val (Subtype.val (t : Disc)))) (Prod.snd (Subtype.val (Subtype.val (t : Disc))))
variable (P₀ : (t : (
    let fiberSpace := normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x
    let rowSpace := J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ] fiberSpace
    let sphereSpace := EnergySphereProduct (V := EnergyColumnSpace fiberSpace) R
    let excluded := exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ rowSpace)
    let visible := ({w : sphereSpace × rowSpace | (Subtype.val (Prod.fst w),Prod.snd w)∉excluded} : Set (sphereSpace × rowSpace))
    let ambientSet := rectangleAmbientGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
    (((Subtype.val : visible → sphereSpace × rowSpace) ⁻¹' ambientSet)ᶜ : Set visible))) → EnergyOrientationPatch (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R (Prod.fst (Subtype.val (Subtype.val t)))
    (Prod.snd (Subtype.val (Subtype.val t))))
  (S : FullRoomOrientation (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀)
local notation "prim₂" => fullEnergyPrimitive (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "stable₂" => fullEnergyPrimitive_stable (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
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

private theorem transported_negative {I : Type*} (L : I → Type*) [∀ i,AddCommGroup (L i)] {i j : I}
    (e : i=j) (v w : L i) (h : v= -w) : (e ▸ v : L j)= -(e ▸ w : L j) := by
  subst j
  exact h

theorem fullPrimitive_flip (w : X₂) : prim₂ (υ w)= -prim₂ w := by
  change S.coefficient w.val.1 _= -(S.coefficient w.val.1 _)
  rw [←map_neg]
  apply congrArg (S.coefficient w.val.1)
  exact transported_negative Orientation w.property.symm _ _ ((full).deck_primitive w.val.2)

theorem smallPrimitive_flip (w : X₁) : prim₁ (τ w)= -prim₁ w := by
  let e := slice w
  apply e.injective
  change (sliceAt (π₁ w)).push cDim (prim₁ (τ w))=e (-prim₁ w)
  rw [map_neg]
  have L := slice_pushes (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S (τ w)
  have R' := slice_pushes (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S w
  exact L.trans ((fullPrimitive_flip (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
    hR hf hs metric hn inj η frames P₀ S (φ w)).trans (congrArg Neg.neg R'.symm))

theorem small_sheet_near (w : (smallN T).val.1) : (smallN T).val.2∈𝓝 (π₁ w.val) :=
  (regions_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames T
    w.val.val.1 w.property).1

theorem large_sheet_near (w : (largeN T).val.1) : (largeN T).val.2∈𝓝 (π₂ w.val) := by
  let g := fun (u : EnergyTangentProduct (a).val × Pol) (hu : u∈Bl) (_ : (eL) u∈remaining) =>
    (show (eL) u∈ambientGood ↔ u∈good a from
      ⟨And.right,fun gu => ⟨(not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
        ((eL) u).1 ((eL) u).2 (T.boxes.keepLarge hu)).1,gu⟩⟩)
  exact RealizedRoomReadings.near_rectangle (H).big (good a) (H).target_good eL remaining trueGood
    j₀ T.boxes.keepLarge g w.val.val.1.val w.property.1 w.val.val.1.property

local notation "ne₁" => small_sheet_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "ne₂" => large_sheet_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "v₁" i:max => (fun w : (Prod.fst (Subtype.val (smallN (i : Idx)))) => value smallGood π₁ cDim prim₁ (Subtype.val w)
  (Prod.snd (Subtype.val (smallN (i : Idx)))) (ne₁ i w))
local notation "v₂" i:max => (fun w : (Prod.fst (Subtype.val (largeN (i : Idx)))) => value trueGood π₂ cDim prim₂ (Subtype.val w)
  (Prod.snd (Subtype.val (largeN (i : Idx)))) (ne₂ i w))
local notation "inc" => enterSmall τ υ φ inclP F smallGood trueGood pres
local notation "lifted" => enterLarge τ υ φ inclP F
local notation "commutes" => enter_commutes τ υ φ inclP F (TopCat.ext fun _ => rfl)

theorem value_square (i : Idx) (w : (smallN i).val.1) :
    (integral cDim).map (inc i) (v₁ i w)=v₂ i (lifted i w) := by
  let g := sliceAt (π₁ w.val)
  let sourceBox : Neighborhood (π₁ w.val) := ⟨(smallN i).val.2,ne₁ i w⟩
  let targetBox : Neighborhood (π₂ (φ w.val)) := ⟨(largeN i).val.2,ne₂ i (lifted i w)⟩
  have read := g.inTarget_on cDim (prim₁ w.val) targetBox sourceBox
    (subset_univ _) (F i).parameter_maps
  have pushed := congrArg
    (fun u : costalk trueGood (π₂ (φ w.val)) cDim => u.val targetBox)
    (slice_pushes (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S w.val)
  exact read.symm.trans pushed

theorem large_read_near (i : Idx) (w : (largeN i).val.1) : ∀ᶠ u in 𝓝 w,v₂ i u=v₂ i w :=
  locally_in_room trueGood π₂ cDim prim₂ stable₂ ⟨Subtype.val,continuous_subtype_val⟩
    (largeN i).val.2 (ne₂ i) w

theorem small_read_near (i : Idx) (w : (smallN i).val.1) : ∀ᶠ u in 𝓝 w,v₁ i u=v₁ i w := by
  haveI : IsIso ((integral cDim).map (inc i)) := inclusion_isIso (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames i cDim
  have inject := (ModuleCat.mono_iff_injective ((integral cDim).map (inc i))).mp inferInstance
  have target : ∀ᶠ u in 𝓝 w, v₂ i (lifted i u)=v₂ i (lifted i w) :=
    (lifted i).hom.continuous.continuousAt.tendsto
    (large_read_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S i (lifted i w))
  filter_upwards [target] with u hu
  apply inject
  exact (value_square (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
    P₀ S i u).trans (hu.trans (value_square (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S i w).symm)

local notation "e₁" => smallNumber (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "e₂" => largeNumber (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "d₁" i:max => deck τ (Prod.fst (Subtype.val (smallN (i : Idx)))) (Subtype.property (smallN (i : Idx)))
local notation "d₂" i:max => deck υ (Prod.fst (Subtype.val (largeN (i : Idx)))) (Subtype.property (largeN (i : Idx)))

include S in
def calibratedSmall (i : Idx) : Operator (d₁ i) cDim (region τ smallGood (smallN i)) :=
  CostalkVertexOperators.fromValues (d₁ i) (e₁ i) (v₁ i)
    (CostalkVertexOperators.continuous_number (v₁ i) (small_read_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S i) (e₁ i))
    (fun w => congrArg (fun g : costalk smallGood (π₁ w.val) cDim => g.val
      ⟨(smallN i).val.2,ne₁ i w⟩) (smallPrimitive_flip (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
        hR hf hs metric hn inj η frames P₀ S w.val))

include S in
def calibratedLarge (i : Idx) : Operator (d₂ i) cDim (region υ trueGood (largeN i)) :=
  CostalkVertexOperators.fromValues (d₂ i) (e₂ i) (v₂ i)
    (CostalkVertexOperators.continuous_number (v₂ i) (large_read_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S i) (e₂ i))
    (fun w => congrArg (fun g : costalk trueGood (π₂ w.val) cDim => g.val
      ⟨(largeN i).val.2,ne₂ i w⟩) (fullPrimitive_flip (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
        hR hf hs metric hn inj η frames P₀ S w.val))

local notation "ent₁" => calibratedSmall (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S
local notation "ent₂" => calibratedLarge (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames P₀ S

theorem small_reads : Calibrated τ smallGood π₁ cDim prim₁ smallN ne₁ ent₁ := by
  intro i σ
  exact CostalkVertexOperators.fromValues_read (d₁ i) (e₁ i) (v₁ i)
    (CostalkVertexOperators.continuous_number (v₁ i) (small_read_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S i) (e₁ i))
    (fun w => congrArg (fun g : costalk smallGood (π₁ w.val) cDim =>
      g.val ⟨(smallN i).val.2,ne₁ i w⟩) (smallPrimitive_flip (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S w.val)) σ

theorem large_reads : Calibrated υ trueGood π₂ cDim prim₂ largeN ne₂ ent₂ := by
  intro i σ
  exact CostalkVertexOperators.fromValues_read (d₂ i) (e₂ i) (v₂ i)
    (CostalkVertexOperators.continuous_number (v₂ i) (large_read_near (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S i) (e₂ i))
    (fun w => congrArg (fun g : costalk trueGood (π₂ w.val) cDim =>
      g.val ⟨(largeN i).val.2,ne₂ i w⟩) (fullPrimitive_flip (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S w.val)) σ

def vertex_homotopy (i : Idx) : Comparison (move (inc i) (ent₁ i)) (pull (lifted i) (commutes i) (ent₂ i)) := by
  apply of_classes _ _ (TopCat.ext fun w => Subtype.ext (fullFlip_squared full ν w.val))
    (fun w eq => fullFlip_free full ν w.val (congrArg Subtype.val eq))
  · intro σ
    rw [move_vertex,pull_vertex]
    have sourceRead := small_reads (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S i σ
    have targetRead := large_reads (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S i (post (lifted i) σ)
    have postEq : vertexPoint (post (lifted i) σ)=lifted i (vertexPoint σ) := by
      simp only [vertexPoint,post_map] <;> rfl
    have square := value_square (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames P₀ S i (vertexPoint σ)
    exact (congrArg ((integral cDim).map (inc i)) sourceRead).trans
      (square.trans ((congrArg (v₂ i) postEq.symm).trans targetRead.symm))
  · exact fun k => original_room_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      hR hf hs metric hn inj η frames i _ (by omega)


local notation "above₁" => small_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "above₂" => original_room_off (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation "vs" => small_reads (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "vl" => large_reads (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames P₀ S
local notation "round₁" => fullFlip_squared full ν
local notation "free₁" => fullFlip_free full ν
local notation "round₂" => fullFlip_squared full μ
local notation "free₂" => fullFlip_free full μ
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
local notation "allflags" => MatchedNormalCarriers.mixed τ υ φ inclP F smallGood trueGood pres
  (TopCat.ext fun _ => rfl) ent₁ ent₂ sys₁ sys₂ (fun _ _ => rfl) (fun _ _ => rfl)
  round₁ free₁ above₂ vert

include S in
/-- The same physical classes give all higher homotopies. Every face uses
the previously constructed homotopy in its included final room. -/
def calibratedMixed := allflags

theorem calibratedMixed_at_zero (v : Flag Idx 0) (k : ℕ) :
    (allflags 0).hom k (cDim+k+1) rfl v=ModuleCat.ofHom ((vert (v 0)).hom k) := rfl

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
