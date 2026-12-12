import CriticalEmbedding.Coefficients.RetainedEnergyGeneratorCover
import CriticalEmbedding.Coefficients.RealizedRoomReadings
import CriticalEmbedding.Coefficients.OriginalRectangleThom
import CriticalEmbedding.Coefficients.NestedNormalFlagFiltration
import CriticalEmbedding.Coefficients.CostalkFlagProducts
import CriticalEmbedding.Coefficients.RealizedCarrierAtlas
import CriticalEmbedding.Coefficients.NativeEnergyDiscriminant
import CriticalEmbedding.Coefficients.EnergyOrientationPatches
import CriticalEmbedding.Coefficients.NativeMarkOrientationCover
import CriticalEmbedding.Coefficients.MarkedRectangleRestrictions

/-!
# Signed augmentation on the entire retained large energy discriminant

The labels include every polynomial center over the original product
of energy spheres. Each realized closed box stays in its own hemisphere
and its own marked sheet chart. No common ambient vector space is
chosen for two different energy centers.
-/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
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

private def carrierRestriction {X : Type*} (W U : Set X) : Set ↥W :=
  (Subtype.val : ↥W → X) ⁻¹' U

-- Lift the open mark window through both subspaces, then through the chart.
private theorem carrierGuardNear {P X Y : Type*}
    [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph P X) (W ambient : Set X)
    (t : ((carrierRestriction W ambient)ᶜ : Set W)) (a : P) (U : Set P)
    (mark : C(((carrierRestriction W ambient)ᶜ : Set W),Y)) (window : Set Y)
    (src : a ∈ e.source) (center : e a = t.val.val) (room : U ∈ 𝓝 a)
    (op : IsOpen window) (atMark₀ : mark t ∈ window) :
    U ∩ {p | ∀ hr : e p ∈ W, ∀ loss : (⟨e p,hr⟩ : W) ∉ carrierRestriction W ambient,
      mark ⟨⟨e p,hr⟩,loss⟩ ∈ window} ∈ 𝓝 a := by
  have nb : mark ⁻¹' window ∈ 𝓝 t :=
    (op.preimage mark.continuous).mem_nhds atMark₀
  obtain ⟨A,hA,insideA⟩ := (mem_nhds_induced (Subtype.val : ↥((carrierRestriction W ambient)ᶜ : Set W) → W) t _).mp nb
  obtain ⟨B,hB,insideB⟩ := (mem_nhds_induced (Subtype.val : W → X) t.val A).mp hA
  have into : Tendsto e (𝓝 a) (𝓝 t.val.val) := center ▸ (e.continuousAt src).tendsto
  refine inter_mem room ?_
  filter_upwards [into hB] with p hp
  intro hr loss
  exact @insideA ⟨⟨e p,hr⟩,loss⟩ (@insideB ⟨e p,hr⟩ hp)

-- On the retained set the rank condition is automatic. Only the local
-- test on the coordinate domain enters the punctured-slice criterion.
private theorem carrierRoomSignNear {P X : Type*} [TopologicalSpace P]
    (e : P → X) (W : Set X) (a : P) (U V : Set P)
    (rankAt : X → Prop) (test : P → Prop) (room : U ∈ 𝓝 a)
    (rankOK : ∀ y ∈ W, rankAt y) (localTest : ∀ p ∈ U, p ∈ V ↔ test p) :
    ∀ᶠ p in 𝓝 a, e p ∈ W → (rankAt (e p) ∧ p ∈ V ↔ test p) := by
  filter_upwards [room] with p hp
  intro keep
  exact Iff.trans (show rankAt (e p) ∧ p ∈ V ↔ p ∈ V from
    ⟨And.right,fun hv => ⟨rankOK (e p) keep,hv⟩⟩) (localTest p hp)

-- Transport the ambient point before supplying the two membership proofs.
private theorem carrierRoomMark {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (e : OpenPartialHomeomorph P X) (W ambient : Set X)
    (t : ((carrierRestriction W ambient)ᶜ : Set W)) (U V : Set P)
    (mark : ((carrierRestriction W ambient)ᶜ : Set W) → Y) (window : Set Y)
    (room : t.val.val ∈ e.target ∧ e.symm t.val.val ∈ U)
    (inside : U ⊆ V ∩ {p | ∀ hr : e p ∈ W, ∀ loss : (⟨e p,hr⟩ : W) ∉ carrierRestriction W ambient,
      mark ⟨⟨e p,hr⟩,loss⟩ ∈ window}) :
    mark t ∈ window := by
  let allowed : Set X := {x | ∀ hr : x ∈ W, ∀ loss : (⟨x,hr⟩ : W) ∉ carrierRestriction W ambient,
    mark ⟨⟨x,hr⟩,loss⟩ ∈ window}
  have h : e (e.symm t.val.val) ∈ allowed := (inside room.2).2
  rw [e.right_inv room.1] at h
  exact h t.val.property t.property

section CarrierAtlas
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
open IntegralOrientationCover ResidualOrientationCover
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MarkedRectangleRestrictions NormalSlicePatches NestedCarrierResolution

section CarrierProjection

variable {X Y I : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {L : Y → Type} [∀ y, AddCommGroup (L y)]
  (loss₀ : Set X) (S : Atlas (ι := I) L) (mark₀ : C(loss₀,Y))

private def carrierCoverProjection : TopCat.of (Atlas.PullbackTotal S mark₀) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨fun w : Atlas.PullbackTotal S mark₀ => w.val.1.val,
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)⟩

local notation "proj₀" => carrierCoverProjection loss₀ S mark₀

private theorem carrierCoverData :
    (∀ w : Atlas.PullbackTotal S mark₀, proj₀ (fullFlip S mark₀ w) = proj₀ w) ∧
    (∀ w : Atlas.PullbackTotal S mark₀, ∃ t : loss₀, t.val = proj₀ w) ∧
    (∀ w : Atlas.PullbackTotal S mark₀, proj₀ w ∈ loss₀) :=
  ⟨fun _ => rfl,fun w => ⟨w.val.1,rfl⟩,fun w => w.val.1.property⟩

end CarrierProjection

private theorem carrierResidualTest {Z : Type} [Zero Z] {x y : Z} (eq : x = y) :
    x ≠ 0 ↔ y ≠ 0 := by rw [eq]

-- These local tests need only the topology on each parameter space and
-- zero in each residual fiber. The derivative kernel enters later.
private structure CarrierRoomTests {B : Type} [TopologicalSpace B]
    (W : Set B) («G» : Set W) {J : Type} {P Z : J → Type}
    [∀ i,TopologicalSpace (P i)] [∀ i,Zero (Z i)]
    (e : (i : J) → OpenPartialHomeomorph (P i) B)
    (a : (i : J) → P i) (res : (i : J) → P i → Z i)
    («guard» : (i : J) → Set (P i)) (centers : J → W) : Prop where
  separated : T2Space B
  src : ∀ i,a i∈(e i).source
  ctr : ∀ i,(e i) (a i)=(centers i).val
  opened : IsOpen W
  localGuard : ∀ i,«guard» i∈𝓝 (a i)
  residual : ∀ i,∀ᶠ p in 𝓝 (a i),∀ h : (e i) p∈W,
    ((⟨(e i) p,h⟩ : W)∈«G» ↔ res i p≠0)

-- Return the nodes and the comparison on exactly those nodes together.
-- No equality of two separately elaborated indexed diagrams is needed.
private abbrev carrierBoxIso {X Y : TopCat.{0}} {I : Type} [Preorder I]
    (τ : X ⟶ X) (nodes : I →o NestedNormalFlags.Carrier τ Y) (k : ℕ) : Prop :=
  IsIso (homologyMap (augmentation τ nodes) k)

private structure CertifiedCarrierBoxes {X Y : TopCat.{0}} {I : Type} [Preorder I]
    (τ : X ⟶ X) where
  nodes : I →o NestedNormalFlags.Carrier τ Y
  valid : ∀ k, carrierBoxIso (X := X) (Y := Y) (I := I) τ nodes k

open FlagStarRows.ClosedIncidence in
private abbrev carrierLiftedBoxes {B : Type} [TopologicalSpace B]
    (W : Set B) («G» : Set W) {J : Type} {P Z : J → Type}
    [∀ i,NormedAddCommGroup (P i)] [∀ i,NormedSpace ℝ (P i)] [∀ i,FiniteDimensional ℝ (P i)]
    [∀ i,NormedAddCommGroup (Z i)] [∀ i,NormedSpace ℝ (Z i)] [∀ i,FiniteDimensional ℝ (Z i)]
    (e : (i : J) → OpenPartialHomeomorph (P i) B) {a : (i : J) → P i}
    {res : (i : J) → P i → Z i} {env : (i : J) → Set (P i)}
    (coords : ∀ i,ResidualCoordinates (res i) (a i) (env i)) («guard» : (i : J) → Set (P i))
    (centers : J → W) (tests : CarrierRoomTests (J := J) (P := P) (Z := Z) W «G» e a res «guard» centers)
    {X : TopCat.{0}} (τ : X ⟶ X) (projMap : X ⟶ TopCat.of W)
    (facts : (∀ w,projMap (τ w)=projMap w) ∧ (∀ w,∃ j,centers j=projMap w) ∧
      (∀ w,projMap w∉«G»)) :
    CertifiedCarrierBoxes (I := RealizedAtlas.BoxIndex W «G» e coords «guard») (Y := TopCat.of W) τ where
  nodes := RealizedAtlas.carrierNodes W «G» e coords «guard» τ projMap facts.1
  valid := by
    letI : T2Space B := tests.separated
    intro k
    refine RealizedAtlas.augmentation_isIso W «G» e coords «guard» centers tests.src tests.ctr
      tests.opened tests.localGuard ?_ τ projMap facts.1 facts.2.1 facts.2.2 k
    intro i
    exact (tests.residual i).mono fun p hp h =>
      (hp h).trans (carrierResidualTest ((coords i).normal_coordinate p).symm)

end CarrierAtlas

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
local notation "Hold" => originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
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
local notation "compression" => fullEnergyCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
local notation:max "good" a:max => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "except" => exceptionalOriginalSet (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) (P := Pol)
  «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
private abbrev carrierAmbientGood : Set (Sphere × Pol) :=
  {p | (∀ i,3≤Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (p.1.val i)).range) ∧
    ∀ angle : Torus (n/20),Surjective (compression p.1.val p.2 angle)}

local notation "ambientGood" => carrierAmbientGood (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => (carrierRestriction (X := Sphere × Pol) remaining ambientGood)
local notation:max "hemi" a:max => OpenPartialHomeomorph.prod (energyProductHemisphere R hR a) (OpenPartialHomeomorph.refl Pol)
local notation "atMark" => fullEnergyMarkedRoot (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c

open IntegralOrientationCover ResidualOrientationCover
local notation "Disc" => ((trueGood)ᶜ : Set remaining)
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))
local notation "Orientation" => markOrientation (E := Nrm x) (V := Old x) (SparseIntegerCharacters.oldRows z) K (Fin mDim) (Fin cDim)
local notation:max "Tangent" a:max => (EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol)
local notation:max "Patch" a:max u:max => EnergyOrientationPatch (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R a u
local notation:max "normalChart" a:max u:max H:max => EnergyOrientationPatch.normChart (f := f) (lo := lo) (hi := hi) (code := code)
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
private def carrierFullMark (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) : C(Disc,Mk) :=
  ⟨discriminantMark (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis,
    mark_continuous (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis
      (energyMarkGraph_closed (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R metric η frames hR hf hs basis)⟩

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code)
  x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MarkedRectangleRestrictions NormalSlicePatches NestedCarrierResolution

local notation "At" => (fun t : Disc => Prod.fst (Subtype.val (Subtype.val t)))
local notation "PolAt" => (fun t : Disc => Prod.snd (Subtype.val (Subtype.val t)))
private abbrev carrierTangentNS {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v) := inferInstance

private abbrev carrierProductNS {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v × W) := inferInstance

attribute [local instance 2200] carrierTangentNS carrierProductNS

local notation "ModelAt" => (fun t : Disc => EnergyTangentProduct (Subtype.val (At t)) × Pol)
local notation "chartAtMark" => (fun t : Disc => hemi (At t))
local notation "origin" => (fun t : Disc => ((0,PolAt t) : ModelAt t))
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
local notation "μ" => carrierFullMark (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric η frames canonical
local notation "Lift" => Atlas.PullbackTotal full μ
private abbrev carrierEnergyDeck : TopCat.of Lift ⟶ TopCat.of Lift :=
  fullFlip full μ

local notation "deckFull" => carrierEnergyDeck (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
local notation:max "address" t:max => Atlas.atPoint full ((μ) t)
local notation:max "markWindow" t:max => Atlas.domain full (address t)

def fullEnergyCarrierFoot : TopCat.of Lift ⟶ TopCat.of remaining :=
  carrierCoverProjection (Y := Mk) (I := Mk) Disc full μ

local notation "footFacts" => carrierCoverData (Y := Mk) (I := Mk) Disc full μ

local notation "foot" => fullEnergyCarrierFoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

variable (H : (t : (
    let fiberSpace := normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x
    let rowSpace := J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ] fiberSpace
    let sphereSpace := EnergySphereProduct (V := EnergyColumnSpace fiberSpace) R
    let excluded := exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) (P := rowSpace) «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ rowSpace)
    let visible := ({w : sphereSpace × rowSpace | (Subtype.val (Prod.fst w),Prod.snd w)∉excluded} : Set (sphereSpace × rowSpace))
    let ambientSet := carrierAmbientGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
    ((carrierRestriction (X := sphereSpace × rowSpace) visible ambientSet)ᶜ : Set visible))) → EnergyOrientationPatch (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R (Prod.fst (Subtype.val (Subtype.val t)))
    (Prod.snd (Subtype.val (Subtype.val t))))

def fullEnergyRoomGuard (t : Disc) : Set (ModelAt t) :=
  (H t).domain ∩ {p | ∀ hr : (chartAtMark t) p∈remaining,∀ loss : (⟨(chartAtMark t) p,hr⟩ : remaining)∉trueGood,
    (μ) ⟨⟨(chartAtMark t) p,hr⟩,loss⟩∈markWindow t}

local notation "guardAt" => fullEnergyRoomGuard (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
local notation "coordAt" => (fun t : Disc => EnergyOrientationPatch.coord (H t))
local notation "keptOpen" => (show IsOpen remaining from
  isOpen_remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj η frames hR hf hs)

theorem fullEnergyRoomGuard_near (t : Disc) : guardAt t∈𝓝 (origin t) := by
  exact carrierGuardNear (P := ModelAt t) (X := Sphere × Pol) (Y := Mk)
    (chartAtMark t) remaining ambientGood t (origin t) (H t).domain
    (μ) (markWindow t) ⟨mem_univ _,mem_univ _⟩
    (Prod.ext (energyChart_center R hR (At t)) rfl)
    ((H t).opens.mem_nhds (H t).contains)
    ((full).opens (address t)) ((full).contains ((μ) t))

theorem fullEnergyRoom_sign (t : Disc) :
    ∀ᶠ p in 𝓝 (origin t),∀ h : (chartAtMark t) p∈remaining,
      ((⟨(chartAtMark t) p,h⟩ : remaining)∈trueGood ↔ ((H t).coord.chart p).2≠0) := by
  exact carrierRoomSignNear (chartAtMark t) remaining (origin t) (H t).domain (good (At t))
    (fun y : Sphere × Pol => allFourRankThree y.1.val)
    (fun p => ((H t).coord.chart p).2 ≠ 0)
    ((H t).opens.mem_nhds (H t).contains)
    (fun y keep => (not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R y.1 y.2 keep).1)
    (fun p hp => (H t).good p ((H t).inside hp))

abbrev FullEnergyRoomIndex := RealizedAtlas.BoxIndex (B := Sphere × Pol) (J := Disc) (P := ModelAt)
    (Z := fun t : Disc => ↥((H t).germ.read.toLinearMap.ker))
    (a := origin) (res := fun t : Disc => (H t).germ.residual)
    (env := fun t : Disc => (H t).environment) remaining trueGood chartAtMark coordAt guardAt

local notation "Idx" => FullEnergyRoomIndex (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
/-- The local matrix and local marked generator supplied by the actual
energy coefficient can therefore be used on every lifted loss point in
its rectangle. -/
theorem fullEnergyRoom_mark (i : Idx) (t : Disc) (inRoom : t.val∈RealizedAtlas.room (B := Sphere × Pol) (J := Disc) (P := ModelAt)
    (Z := fun t : Disc => ↥((H t).germ.read.toLinearMap.ker))
    (a := origin) (res := fun t : Disc => (H t).germ.residual)
    (env := fun t : Disc => (H t).environment) remaining trueGood chartAtMark coordAt guardAt i) :
    (μ) t∈markWindow i.index := by
  exact carrierRoomMark (P := ModelAt i.index) (X := Sphere × Pol) (Y := Mk)
    (chartAtMark i.index) remaining ambientGood t
    (NormalHomologyCostalk.neighborhood (H i.index).coord i.radii).val
    (H i.index).domain (μ) (markWindow i.index) inRoom i.guard_inside

private theorem carrierEnergySource (q : Disc) :
    origin q ∈ (chartAtMark q).source :=
  ⟨mem_univ _,mem_univ _⟩

private theorem carrierEnergyCenter (q : Disc) :
    chartAtMark q (origin q) = q.val.val :=
  Prod.ext (energyChart_center R hR (At q)) rfl

include hR hf hs hn inj frames in
private theorem carrierEnergyOpen : IsOpen remaining :=
  keptOpen

private theorem carrierEnergySeparated : T2Space (Sphere × Pol) :=
  inferInstance

-- Give the projection data the exact morphism occurring in carrierNodes.
private theorem carrierEnergyFootFacts :
    (∀ w : Lift, foot (deckFull w) = foot w) ∧
    (∀ w : Lift, ∃ t : Disc, t.val = foot w) ∧
    (∀ w : Lift, foot w ∉ trueGood) :=
  footFacts

-- Extract the normal coordinate at a single point while working on the
-- actual product chart. The comparison theorem only sees the residual.
private theorem carrierEnergyResidualSign (t : Disc) :
    ∀ᶠ p in 𝓝 (origin t),∀ h : (chartAtMark t) p∈remaining,
      ((⟨(chartAtMark t) p,h⟩ : remaining)∈trueGood ↔ (H t).germ.residual p≠0) := by
  have near := fullEnergyRoom_sign (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR H t
  exact near.mono fun p hp h =>
    (hp h).trans (carrierResidualTest ((H t).coord.normal_coordinate p))

private theorem carrierEnergyTests :
    CarrierRoomTests (B := Sphere × Pol) (J := Disc) (P := ModelAt)
      (Z := fun t : Disc => ↥((H t).germ.read.toLinearMap.ker))
      remaining trueGood chartAtMark origin (fun t : Disc => (H t).germ.residual)
      guardAt (fun t : Disc => t.val) := {
    separated := carrierEnergySeparated (J := J) (f := f) x R
    src := carrierEnergySource (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R hR
    ctr := carrierEnergyCenter (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R hR
    opened := carrierEnergyOpen (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames
    localGuard := fullEnergyRoomGuard_near (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
    residual := carrierEnergyResidualSign (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR H }

private abbrev carrierEnergyBoxes :=
  carrierLiftedBoxes (B := Sphere × Pol) (J := Disc) (P := ModelAt) (X := TopCat.of Lift)
    (Z := fun t : Disc => ↥((H t).germ.read.toLinearMap.ker))
    (a := origin) (res := fun t : Disc => (H t).germ.residual)
    (env := fun t : Disc => (H t).environment) remaining trueGood chartAtMark coordAt guardAt
    (fun t : Disc => t.val)
    (carrierEnergyTests (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H)
    deckFull foot (carrierEnergyFootFacts (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames)

local notation "energyBoxes" => carrierEnergyBoxes (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H

private abbrev carrierEnergyNodes := (energyBoxes).nodes

local notation "carrier" => carrierEnergyNodes (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H

private theorem carrierEnergyIso (n₀ : ℕ) :
    carrierBoxIso deckFull carrier n₀ :=
  (energyBoxes).valid n₀

theorem fullEnergyRoom_augmentation (n₀ : ℕ) :
    IsIso (homologyMap (augmentation deckFull carrier) n₀) :=
  carrierEnergyIso (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H n₀

#print axioms carrierEnergyDeck
#print axioms carrierResidualTest
#print axioms carrierEnergyResidualSign
#print axioms carrierEnergyTests
#print axioms carrierEnergyBoxes
#print axioms carrierEnergyNodes
#print axioms carrierEnergyIso
#print axioms carrierBoxIso
#print axioms carrierEnergySource
#print axioms carrierEnergyCenter
#print axioms carrierEnergyOpen
#print axioms carrierEnergySeparated
#print axioms carrierEnergyFootFacts
#print axioms carrierRestriction
#print axioms carrierGuardNear
#print axioms carrierRoomSignNear
#print axioms carrierRoomMark
#print axioms carrierAmbientGood
#print axioms carrierFullMark
#print axioms carrierCoverProjection
#print axioms carrierCoverData
#print axioms carrierLiftedBoxes
#print axioms fullEnergyCarrierFoot
#print axioms fullEnergyRoomGuard
#print axioms fullEnergyRoomGuard_near
#print axioms fullEnergyRoom_sign
#print axioms FullEnergyRoomIndex
#print axioms fullEnergyRoom_mark
#print axioms fullEnergyRoom_augmentation

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
end


/-! Signed normal chains on the original retained energy rectangles.
The chart at each vertex reads the primitive on the actual lifted
sheet over that vertex throughout the rectangle. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 260000
set_option maxErrors 4
set_option Elab.async false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 48000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.RealizedRoomReadings

open CategoryTheory CategoryTheory.Limits Set Filter Function
open FlagStarRows.ClosedIncidence LocalRelativeHomology SingularChainComparison
open NormalSlicePatches ResidualHomologyPatch NormalHomologyCostalk DiscriminantCostalkTransport
open CostalkMapGerms ResidualSliceCostalk
open scoped Classical Topology

variable {P Y B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [TopologicalSpace B]
  {F : P → Y} {a : P} {O : Set P}
  (H : ResidualCoordinates F a O) (U : Set P)
  (good : ∀ p ∈ H.chart.source, p ∈ U ↔ (H.chart p).2 ≠ 0)
  (e : OpenPartialHomeomorph P B) (W : Set B) (i : RadiusPair H)

/-- A homology class with a prescribed residual reading has the same
value under the additive equivalence of the full normal patch. -/
private theorem fullIso_of_read (k : ℕ)
    (x : (integral k).obj (originalPair H U i.s i.r))
    {y : (integral k).obj (normalPair Y)}
    (h : (integral k).map (ResidualHomologyPatch.read H U good i.s i.r) x = y) :
    NormalOrientationClass.underlyingGroup
      (fullIso H U good i.s i.r i.hs i.hr i.box k) x = y := by
  exact (congrArg (fun f : (integral k).obj (originalPair H U i.s i.r) ⟶
      (integral k).obj (normalPair Y) => f x)
    (ResidualHomologyPatch.fullIso_hom H U good i.s i.r i.hs i.hr i.box k)).trans h

#print axioms fullIso_of_read

/-- The value of a costalk on a realized rectangle can be read by pulling
its ambient germ back to the normal chart. Both readings use the same
normal-disk isomorphism, including its sign. -/
private theorem rectangle_numeric
    (src : (NormalHomologyCostalk.neighborhood H i).val ⊆ e.source)
    (kept : MapsTo e (NormalHomologyCostalk.neighborhood H i).val W)
    (q : W) (hq : q ∈ realized e W (NormalHomologyCostalk.neighborhood H i).val)
    (ambient : Set B) (physical : Germ U ambient (e.symm q.val) q.val)
    (acts : physical.f = e)
    (agrees : ∀ p ∈ (NormalHomologyCostalk.neighborhood H i).val,
      ∀ _ : e p ∈ W, e p ∈ ambient ↔ p ∈ U)
    (loss : q.val ∉ ambient) (op : IsOpen W) (k : ℕ) (bij : Bijective (physical.push k))
    (number : (integral k).obj (normalPair Y) ≃+ ℤ)
    (v : costalk (Subtype.val ⁻¹' ambient) q k) :
    let G : Set W := Subtype.val ⁻¹' ambient
    let box := rectangleIso H U e W G i src kept agrees
    let disk := fullIso H U good i.s i.r i.hs i.hr i.box k
    let L := NormalOrientationClass.underlyingGroup ((integral k).mapIso box.symm ≪≫ disk)
    let near := near_rectangle H U good e W G i kept agrees q hq loss
    let atZero := zeroPoint H U good e W G i kept agrees q hq loss
    let E := AddEquiv.ofBijective (physical.push k) bij
    (L.trans number) (v.val ⟨_,near⟩) =
      ((trivialization H U good atZero k).trans number)
        (E.symm ((retainedInclusion W ambient q).push k v)) := by
  intro G box disk L near atZero E
  let back := inward H U good e W G i kept agrees q hq loss
  let T := trivialization H U good atZero k
  have invertible := inward_bijective H U good e W i kept q hq ambient physical acts
    agrees loss op k bij
  have eval₀ : L.symm (T (back.push k v)) = v.val ⟨_,near⟩ :=
    evaluationIso_apply H U good e W G i src kept agrees q hq loss k invertible v
  have maps : E (back.push k v) = (retainedInclusion W ambient q).push k v :=
    to_ambient H U good e W i kept q hq ambient physical acts agrees loss k v
  have recover := (congrArg L eval₀.symm).trans (L.apply_symm_apply _)
  have inverse := (E.symm_apply_apply (back.push k v)).symm.trans (congrArg E.symm maps)
  exact congrArg number (recover.trans (congrArg T inverse))

#print axioms rectangle_numeric
end CriticalEmbedding.Coefficients.RealizedRoomReadings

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

-- The coordinate isomorphisms identify a vertex class by its signed reading.
private theorem normalVertexByReading {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (place₀ : A ≃+ B) (disk₀ : A ≃+ C) (number : C ≃+ ℤ)
    (x : A) (u v : B) (j : ℤ)
    (placed : u = place₀ x) (read₀ : disk₀ x = j • (number.symm 1))
    (signed : j = number (disk₀ (place₀.symm v))) : u = v := by
  apply place₀.symm.injective
  apply disk₀.injective
  apply number.injective
  rw [placed,place₀.symm_apply_apply,read₀,map_zsmul,AddEquiv.apply_symm_apply,zsmul_eq_mul,mul_one]
  exact signed

section RoomCoordinates
open CategoryTheory IntegralOrientationCover NormalHomologyCostalk
open NormalSlicePatches ResidualHomologyPatch FlagStarRows.ClosedIncidence

-- Transport the chosen generator in the abstract atlas fiber. Its
-- orientation subgroup is fixed only when the room is instantiated.
private abbrev normalPullbackPrimitive {B X I : Type*}
    [TopologicalSpace X] [TopologicalSpace B]
    {L : X → Type*} [gL : ∀ x, AddCommGroup (L x)]
    (T : Atlas (ι := I) L) (p : B → X) (w : Atlas.PullbackTotal T p) : L (p w.val.1) :=
  Eq.ndrec (motive := L) (T.primitive w.val.2).val w.property.symm

-- Restrict the actual cover chart to the lifted room.
private def normalSheetOn {X B I : Type} [TopologicalSpace X] [TopologicalSpace B]
    {L : B → Type} [∀ t,AddCommGroup (L t)] (T : Atlas (ι := I) L) (e : X ≃ₜ T.Total)
    (p : X → B) (project : ∀ x,T.proj (e x)=p x) (j : I) (A : Set X)
    (inside : ∀ w : A,p w.val∈T.domain j) : C(A,Sheet) := by
  let tr := T.core.localTriv j
  have cont : Continuous (fun w : A => e w.val) := e.continuous.comp continuous_subtype_val
  have lands (w : A) : e w.val ∈ tr.source := by
    apply tr.mem_source.mpr
    change T.proj (e w.val) ∈ T.domain j
    rw [project]
    exact inside w
  exact ⟨fun w => (tr (e w.val)).2,continuous_snd.comp
    (tr.continuousOn.comp_continuous cont lands)⟩

-- First return from the ambient chart to the rectangle, then project onto its base.
private def normalBaseOn {X : TopCat.{0}} {B P Y : Type} [TopologicalSpace B]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F : P → Y} {a : P} {O : Set P} (H : ResidualCoordinates F a O)
    (i : RadiusPair H) (e : OpenPartialHomeomorph P B) (W : Set B)
    (p : X ⟶ TopCat.of W) (A : Set X)
    (inside : ∀ w : A,p w.val∈realized e W (neighborhood H i).val) :
    TopCat.of A ⟶ TopCat.of (Base (F := F) (a := a) i.s) := by
  have onBase : Continuous (fun w : A => p w.val) :=
    p.hom.continuous.comp continuous_subtype_val
  have inAmbient : Continuous (fun w : A => (p w.val).val) :=
    continuous_subtype_val.comp onBase
  have point : Continuous (fun w : A => e.symm (p w.val).val) :=
    e.symm.continuousOn.comp_continuous inAmbient (fun w => (inside w).1)
  have coords : Continuous (fun w : A => H.chart (e.symm (p w.val).val)) :=
    H.chart.continuousOn.comp_continuous point (fun w => (inside w).2.1)
  exact TopCat.ofHom ⟨fun w : A => ⟨(H.chart (e.symm (p w.val).val)).1,
    (inside w).2.2.1⟩,coords.fst.subtype_mk _⟩

private theorem normalResidualNonzero {Y : Type} [Zero Y] {u v : Y} (e : u = v) :
    u ≠ 0 ↔ v ≠ 0 := by rw [e]

-- Specialize the box comparison to a center, forgetting the extra
-- index equality before transporting the neighborhood to a sheet.
open NestedCarrierResolution in
private theorem normalResidualBox
    {B : Type} [TopologicalSpace B] (W : Set B) («G» : Set W)
    {J : Type} {P Z : J → Type}
    [∀ i,NormedAddCommGroup (P i)] [∀ i,NormedSpace ℝ (P i)] [∀ i,FiniteDimensional ℝ (P i)]
    [∀ i,NormedAddCommGroup (Z i)] [∀ i,NormedSpace ℝ (Z i)] [∀ i,FiniteDimensional ℝ (Z i)]
    (e : (i : J) → OpenPartialHomeomorph (P i) B) {a : (i : J) → P i}
    {res : (i : J) → P i → Z i} {env : (i : J) → Set (P i)}
    (coords : ∀ i,ResidualCoordinates (res i) (a i) (env i)) («guard» : (i : J) → Set (P i))
    (base : J → W) (src : ∀ i,a i∈(e i).source) (center : ∀ i,(e i) (a i)=(base i).val)
    (op : IsOpen W) (localGuard : ∀ i,«guard» i∈𝓝 (a i))
    (residual : ∀ i,∀ᶠ p in 𝓝 (a i),∀ h : (e i) p∈W,((⟨(e i) p,h⟩ : W)∈«G» ↔ res i p≠0))
    (j : J) (U : Set W) (near : U∈𝓝 (base j)) :
    ∃ i : RealizedAtlas.BoxIndex W «G» e coords «guard»,
      base j∈interior (RealizedAtlas.room W «G» e coords «guard» i) ∧
      RealizedAtlas.room W «G» e coords «guard» i⊆U := by
  have sign (i : J) : ∀ᶠ p in 𝓝 (a i),∀ h : (e i) p∈W,
      ((⟨(e i) p,h⟩ : W)∈«G» ↔ ((coords i).chart p).2≠0) :=
    (residual i).mono fun p hp h =>
      (hp h).trans (normalResidualNonzero ((coords i).normal_coordinate p).symm)
  obtain ⟨i,_,hit,small⟩ := RealizedAtlas.box_in_neighborhood W «G» e coords «guard»
    base src center op localGuard sign j U near
  exact ⟨i,hit,small⟩

-- Infer the entire atlas from the chosen box. The open-core calculation
-- only uses its membership and the failure of the good predicate.
open NestedCarrierResolution in
private theorem normalNearFromIndex
    {B : Type} [TopologicalSpace B] {W : Set B} {«G» : Set W}
    {J : Type} {P Z : J → Type}
    [∀ i,NormedAddCommGroup (P i)] [∀ i,NormedSpace ℝ (P i)] [∀ i,FiniteDimensional ℝ (P i)]
    [∀ i,NormedAddCommGroup (Z i)] [∀ i,NormedSpace ℝ (Z i)] [∀ i,FiniteDimensional ℝ (Z i)]
    {e : (i : J) → OpenPartialHomeomorph (P i) B} {a : (i : J) → P i}
    {res : (i : J) → P i → Z i} {env : (i : J) → Set (P i)}
    {coords : ∀ i,ResidualCoordinates (res i) (a i) (env i)} {«guard» : (i : J) → Set (P i)}
    (i : RealizedAtlas.BoxIndex W «G» e coords «guard») (q : W)
    (hit : q ∈ RealizedAtlas.room W «G» e coords «guard» i) (bad : q ∉ «G») :
    RealizedAtlas.room W «G» e coords «guard» i ∈ 𝓝 q :=
  mem_interior_iff_mem_nhds.mp (RealizedAtlas.open_core W «G» e coords «guard» i hit bad)

private theorem normalStability {X P : TopCat.{0}} (U : Set P) (p : X ⟶ P) (k : ℕ)
    (ν : (x : X) → costalk U (p x) k) {I : Type} (box : I → Set P)
    (sheet : I → Set X) (covers : ∀ i, p ⁻¹' box i ⊆ sheet i)
    (nearby : ∀ i (w : sheet i),box i∈𝓝 (p w.val))
    (signs : ∀ i,C(sheet i,Sheet)) (number : ∀ i,localGroup U (box i) k ≃+ ℤ)
    (reads : ∀ i (w : sheet i),number i ((ν w.val).val ⟨box i,nearby i w⟩)=(signs i w).val)
    (basis : ∀ x W,W∈𝓝 (p x) → ∃ i,p x∈interior (box i) ∧ box i⊆W) :
    CostalkFlagProducts.StableRead U p k ν := by
  refine CostalkFlagProducts.stable_from_boxes U p k ν box sheet nearby ?_ ?_
  · intro x W hW
    obtain ⟨i,hi,small⟩ := basis x W hW
    have h : p ⁻¹' box i ∈ 𝓝 x :=
      p.hom.continuous.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hi)
    exact ⟨i,mem_interior_iff_mem_nhds.mpr (mem_of_superset h (covers i)),small⟩
  · intro i w
    have single : ({signs i w} : Set Sheet)∈𝓝 (signs i w) := (isOpen_discrete _).mem_nhds rfl
    filter_upwards [(signs i).continuous.continuousAt.preimage_mem_nhds single] with y hy
    have eq : signs i y=signs i w := hy
    exact (number i).injective ((reads i y).trans ((congrArg Subtype.val eq).trans (reads i w).symm))

private abbrev normalBasisAt {X I : Type} [TopologicalSpace X]
    (rooms : I → Set X) (p : X) (U : Set X) : Prop :=
  ∃ i, p ∈ interior (rooms i) ∧ rooms i ⊆ U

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

section
attribute [local instance 2200] operatorTangentNS operatorProductNS operatorTangentFinite operatorProductFinite

-- Resolve the finite Pi and product normed spaces while the column space
-- and the polynomial coefficients are still arbitrary.
private abbrev operatorNormedReading {I J V F Q Y : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (a : I → V) {G : Set (EnergyTangentProduct a × (J → F))}
    {c : EnergyTangentProduct a × (J → F)} {k : ℕ}
    (H : ResidualOrientationCover.Chart Q Y G c k) (pos : 0 < k)
    (p : EnergyTangentProduct a × (J → F))
    (inside : p ∈ H.coordinates.chart.source) (outside : p ∉ G) :
    NormalHomologyCostalk.costalk G p k ≃+ ℤ :=
  H.reading pos p inside outside
end

-- Recover the same nodes used in the augmentation, before specializing to any degree.
open NestedCarrierResolution HomologicalComplex in
private abbrev normalNodesOfIso {X Y : TopCat.{0}} {I : Type} [Preorder I]
    {τ : X ⟶ X} {nodes : I →o NestedNormalFlags.Carrier τ Y}
    (_ : IsIso (homologyMap (augmentation τ nodes) 0)) := nodes

private abbrev normalSetsOfNodes {X Y : TopCat.{0}} {I : Type} [Preorder I]
    {τ : X ⟶ X} (nodes : I →o NestedNormalFlags.Carrier τ Y) : I → Set Y :=
  fun i => (nodes i).val.2

private abbrev roomChartDomain {B Y : Type} [TopologicalSpace Y]
    {P : B → Type} [topP : ∀ i, TopologicalSpace (P i)]
    (q : B → Y) (E : (i : B) → OpenPartialHomeomorph (P i) Y)
    (U : (i : B) → Set (P i)) (domains : B → Set B) : Prop :=
  ∀ i t : B, q t ∈ (E i).target → (E i).symm (q t) ∈ U i → t ∈ domains i

private abbrev roomChartRead {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {P : B → Type} [topP : ∀ i, TopologicalSpace (P i)]
    {N : B → Type} [gN : ∀ t, AddCommGroup (N t)]
    {Local : (i : B) → P i → Type} [gLocal : ∀ i p, AddCommGroup (Local i p)]
    (T : Atlas (ι := B) N)
    (q : B → Y) (E : (i : B) → OpenPartialHomeomorph (P i) Y)
    (U : (i : B) → Set (P i)) (Bad : (i : B) → P i → Prop)
    (read : ∀ i p, p ∈ U i → Bad i p → Local i p ≃+ ℤ)
    (lift₀ : ∀ i p t, E i p = q t → Local i p ≃+ N t) : Prop :=
  ∀ i t : B,
    let p := (E i).symm (q t)
    ∀ (ht : q t ∈ (E i).target) (hp : p ∈ U i) (bad : Bad i p) (v : N t),
      T.read i t v = read i p hp bad ((lift₀ i p t ((E i).right_inv ht)).symm v)

private abbrev roomChartTopology {I V : Type} [Fintype I]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : I → V) (W : Type) [topW : TopologicalSpace W] :
    TopologicalSpace (EnergyTangentProduct a × W) :=
  @instTopologicalSpaceProd (EnergyTangentProduct a) W Pi.topologicalSpace topW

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
private local instance orientation_relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance orientation_squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

private local instance orientation_oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare E₀))
private local instance orientation_oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare E₀))
private local instance orientation_oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E₀))
-- Some maps use the explicit symmetric square, others its bundle fiber.
-- Keep the model instances without registering square topology for every type.
private abbrev operatorModelNorm : NormedAddCommGroup (SymmetricSquare E₀) :=
  orientation_squareNorm (U := E₀)
private abbrev operatorModelSpace : NormedSpace ℝ (SymmetricSquare E₀) :=
  inferInstance
private abbrev operatorModelFinite : FiniteDimensional ℝ (SymmetricSquare E₀) :=
  inferInstance
end StressFiberNorms
attribute [local instance] operatorModelNorm operatorModelSpace operatorModelFinite
attribute [local instance] orientation_oldNorm orientation_oldSpace orientation_oldFinite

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

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code)
  x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MarkedRectangleRestrictions NormalSlicePatches NestedCarrierResolution

local notation "At" => (fun t : Disc => Prod.fst (Subtype.val (Subtype.val t)))
local notation "PolAt" => (fun t : Disc => Prod.snd (Subtype.val (Subtype.val t)))
attribute [local instance 2200] operatorTangentNS operatorProductNS operatorTangentFinite operatorProductFinite

section
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

-- Only the chosen normal chart uses the normed-space reading.
private abbrev operatorPatchReading (a : Sphere) (u : Pol) (H : Patch a u)
    (p : Tangent a) (hp : p ∈ H.domain) (bad : p ∉ good a) :
    costalk (good a) p cDim ≃+ ℤ :=
  operatorNormedReading (I := OldLine n) (J := J) (V := EnergyColumnSpace (Nrm x))
    (F := Old x →L[ℝ] Nrm x) (Q := FC) (Y := Mod) a.val
    (G := good a) (c := (0,u)) (k := cDim) (normalChart a u H)
    (Nat.sub_pos_of_lt (Nat.lt_succ_of_le (Nat.div_le_self n 20))) p (H.inside hp) bad
end

local notation:max "patchRead" a:max u:max H:max =>
  operatorPatchReading (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u H

local notation "ModelAt" => (fun t : Disc => EnergyTangentProduct (Subtype.val (At t)) × Pol)
local notation "chartAtMark" => (fun t : Disc => hemi (At t))
local notation "origin" => (fun t : Disc => ((0,PolAt t) : ModelAt t))
local notation "canonical" => Module.finBasisOfFinrankEq ℝ (Nrm x)
  (referenceHorizontalNormal_finrank (I := I₀) (n := n) f finrank_euclideanSpace_fin x inj)
local notation "μ" => normalRoomFullMark (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric η frames canonical
private abbrev normalRoomLift := Atlas.PullbackTotal full μ
local notation "Lift" => normalRoomLift (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames

local notation "roomPrimitive" => normalPullbackPrimitive
  (B := ↥(Disc)) (X := Mk) (I := Mk)
  (L := fun m₀ : Mk => ↥(Orientation m₀))
  (gL := fun m₀ => AddSubgroup.toAddCommGroup (Orientation m₀)) full μ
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

private abbrev normalRoomPatches := (t : Disc) → Patch (At t) (PolAt t)

variable (H : normalRoomPatches (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R)

private abbrev normalRoomGuard (t : Disc) : Set (ModelAt t) :=
  fullEnergyRoomGuard (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H t

local notation "guardAt" => normalRoomGuard (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
local notation "coordAt" => (fun t : Disc => EnergyOrientationPatch.coord (H t))
local notation "keptOpen" => (show IsOpen remaining from
  isOpen_remainingEnergyParameters (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj η frames hR hf hs)

local notation "Idx" => FullEnergyRoomIndex (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H

private abbrev normalRoomCarrier :=
  normalNodesOfIso
    (fullEnergyRoom_augmentation (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H 0)

local notation "carrier" => normalRoomCarrier (n := n) (M := M) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H

open IntegralOrientationCover IncidenceOrientation NormalDisk NormalHomologyDegrees
open ResidualHomologyPatch NormalHomologyCostalk DiscriminantCostalkTransport SignedNormalChainComparison
open SingularChainComparison LocalRelativeHomology OriginalNormalProductComparison SignedSubspaceChains
open SingularSubdivision.Realization NestedNormalFlags NormalCostalkEvaluation SignedSingular NormalChains

local notation:max "NChart" j:max => normalChart (At j) (PolAt j) (H j)
local notation:max "place" i:max t:max => OpenPartialHomeomorph.symm (chartAtMark (i : Disc)) (Subtype.val (Subtype.val (t : Disc)))
private abbrev normalRoomSets := normalSetsOfNodes carrier

local notation "normalRooms" => normalRoomSets (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H
local notation:max "inside" i:max => normalRooms i

private theorem normalRoomNear (i : Idx) (t : Disc) (hit : t.val ∈ inside i) :
    inside i ∈ 𝓝 t.val :=
  normalNearFromIndex i t.val hit t.property

local notation:max "nearZ" i:max t:max h:max => normalRoomNear (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames H i t h

local notation "orient" => (fun t : Disc => Orientation ((μ) t))

private theorem normalRoomResidualNear (t : Disc) :
    ∀ᶠ p in 𝓝 (origin t),∀ h : (chartAtMark t) p∈remaining,
      ((⟨(chartAtMark t) p,h⟩ : remaining)∈trueGood ↔ (H t).germ.residual p≠0) := by
  have near := fullEnergyRoom_sign (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR H t
  exact near.mono fun p hp h =>
    (hp h).trans (normalResidualNonzero ((H t).coord.normal_coordinate p))

private theorem normalRoomBasis (t : Disc) (V : Set remaining) (hV : V∈𝓝 t.val) :
    normalBasisAt (X := ↥remaining) normalRooms t.val V := by
  have src (q : Disc) : origin q ∈ (chartAtMark q).source :=
    ⟨mem_univ _,mem_univ _⟩
  have ctr (q : Disc) : chartAtMark q (origin q) = q.val.val :=
    Prod.ext (energyChart_center R hR (At q)) rfl
  exact normalResidualBox (B := Sphere × Pol) (J := Disc) (P := ModelAt)
    (Z := fun t : Disc => ↥((H t).germ.read.toLinearMap.ker))
    (a := origin) (res := fun t : Disc => (H t).germ.residual)
    (env := fun t : Disc => (H t).environment) remaining trueGood chartAtMark coordAt guardAt
    (fun q : Disc => q.val) src ctr keptOpen
    (fullEnergyRoomGuard_near (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR hf hs metric hn inj η frames H)
    (normalRoomResidualNear (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R hR H) t V hV

local notation "roomTop" => (fun i : Disc =>
  roomChartTopology (topW := Pi.topologicalSpace) (Subtype.val (At i)) Pol)

private abbrev normalRoomReadLaw (op : IsOpen remaining)
    (T : Atlas (ι := Disc) (fun t : Disc => costalk trueGood t.val cDim)) : Prop :=
  roomChartRead (B := ↥Disc) (Y := Sphere × Pol) (P := ModelAt) (topP := roomTop)
    (N := fun t : Disc => ↥(costalk trueGood t.val cDim))
    (Local := fun (i : Disc) (p : ModelAt i) => ↥(costalk (good (At i)) p cDim))
    (gN := fun t => AddSubgroup.toAddCommGroup (costalk trueGood t.val cDim))
    (gLocal := fun i p => AddSubgroup.toAddCommGroup (costalk (good (At i)) p cDim))
    T (fun t : Disc => t.val.val) chartAtMark (fun i => (H i).domain)
    (fun i p => p ∉ good (At i)) (fun i => patchRead (At i) (PolAt i) (H i))
    (fun i p t eq => retainedChart (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c R hR (At i) p t.val eq op cDim)

/-- All entries are supplied together by the original regular-energy
generator cover. The last coordinate identity is imposed at each
point of the chart domain. -/
structure FullRoomOrientation where
  atlas : Atlas (ι := Disc) (fun t : Disc => costalk trueGood t.val cDim)
  coefficient : ∀ t : Disc,orient t ≃+ costalk trueGood t.val cDim
  cover : Lift ≃ₜ atlas.Total
  project : ∀ w : Lift,atlas.proj (cover w)=w.val.1
  minus : ∀ w : Lift,cover (deckFull w)=atlas.deck (cover w)
  primitive : ∀ w : Lift,
    (⟨atlas.proj (cover w),(atlas.primitive (cover w)).val⟩ : Σ t : Disc,costalk trueGood t.val cDim)=
      ⟨w.val.1,coefficient w.val.1 (roomPrimitive w)⟩
  domain : roomChartDomain (B := ↥Disc) (Y := Sphere × Pol) (P := ModelAt)
    (topP := roomTop) (fun t : Disc => t.val.val) chartAtMark (fun i => (H i).domain) atlas.domain
  read : normalRoomReadLaw (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c b R hR H keptOpen atlas

local notation:max "Orients" L:max => FullRoomOrientation (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
  hR hf hs metric hn inj η frames L

theorem exists_fullRoomOrientation : ∃ L : (t : Disc) → Patch (At t) (PolAt t),Nonempty (Orients L) := by
  obtain ⟨L,T,ξ,E,_,project,minus,primitive,rows⟩ := retained_energy_generator_cover
    (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε
    x s c b R hR hf hs metric hn inj η frames
  refine ⟨L,⟨{
    atlas := T
    coefficient := ξ
    cover := E
    project := project
    minus := minus
    primitive := primitive
    domain := fun j t ht hp => (rows j t ht hp).1
    read := fun j t ht hp bad v => (rows j t ht hp).2.2 bad v
  }⟩⟩

#print axioms normalRoomRestriction
#print axioms normalResidualNonzero
#print axioms normalResidualBox
#print axioms normalRoomResidualNear
#print axioms normalRoomBasis
#print axioms normalVertexByReading
#print axioms normalPullbackPrimitive
#print axioms normalSheetOn
#print axioms normalBaseOn
#print axioms normalStability
#print axioms normalRoomAmbientGood
#print axioms normalRoomFullMark
#print axioms normalRoomLift
#print axioms normalRoomDeck
#print axioms normalRoomPatches
#print axioms normalRoomFoot
#print axioms normalRoomFoot_deck
#print axioms normalRoomGuard
#print axioms normalRoomCarrier
#print axioms FullRoomOrientation
#print axioms exists_fullRoomOrientation

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
