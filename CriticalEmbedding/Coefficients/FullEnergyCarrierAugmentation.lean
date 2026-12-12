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
