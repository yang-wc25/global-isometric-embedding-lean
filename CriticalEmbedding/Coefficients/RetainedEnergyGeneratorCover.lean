import CriticalEmbedding.Coefficients.RetainedParameterCostalk
import CriticalEmbedding.Coefficients.EnergyOrientationContinuity
import CriticalEmbedding.Coefficients.OrientationChartRefinement
import CriticalEmbedding.Coefficients.NativeEnergyDiscriminant
import CriticalEmbedding.Coefficients.NativeMarkOrientationCover

/-! Integral normal generators throughout the original retained energy
sphere product. Each normal coordinate is transported along the actual
sphere chart and the open inclusion of the exceptional complement. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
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

section
open IntegralOrientationCover

private theorem retainedChartNeighborhood {X Y B : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
    (q : B → Y) (cq : Continuous q) (e : OpenPartialHomeomorph X Y)
    (U : Set X) (op : IsOpen U) (i : B) (a : X)
    (src : a ∈ e.source) (center : e a = q i) (mem : a ∈ U) :
    let V := {t : B | q t ∈ e.target ∧ e.symm (q t) ∈ U}
    IsOpen V ∧ (∀ t ∈ V, ContinuousAt (fun u => e.symm (q u)) t) ∧ i ∈ V := by
  intro V
  have back : e.symm (q i) = a := (congrArg e.symm center).symm.trans (e.left_inv src)
  exact ⟨(e.symm.continuousOn.isOpen_inter_preimage e.open_target op).preimage cq,
    fun t ht => ContinuousAt.comp (f := q) (g := ⇑e.symm) (x := t)
      (e.symm.continuousAt ht.1) cq.continuousAt,
    center ▸ e.map_source src, back.symm ▸ mem⟩

-- A reading on a neighborhood can be tested on the corresponding open subspace.
private theorem retainedSignOnOpen {X Y : Type*} [TopologicalSpace X]
    {V : Set X} {x : X} (op : IsOpen V) (hx : x ∈ V)
    (read : X → Y) (localRead : V → Y)
    (agree : ∀ v : V, read v.val = localRead v)
    (same : ∀ᶠ v in 𝓝 (⟨x,hx⟩ : V), localRead v = localRead ⟨x,hx⟩) :
    ∀ᶠ y in 𝓝 x, read y = read x := by
  have near : {v : V | localRead v = localRead ⟨x,hx⟩} ∈ 𝓝 (⟨x,hx⟩ : V) := same
  obtain ⟨U,hU,inside⟩ :=
    (mem_nhds_induced (Subtype.val : V → X) (⟨x,hx⟩ : V) _).mp near
  have base : U ∈ 𝓝 x := hU
  filter_upwards [op.mem_nhds hx,base] with y hy hu
  have fixed : localRead ⟨y,hy⟩ = localRead ⟨x,hx⟩ := @inside ⟨y,hy⟩ hu
  exact (agree ⟨y,hy⟩).trans (fixed.trans (agree ⟨x,hx⟩).symm)

-- Pull back the original primitive along the equality of base points.
-- The target family and the reading need no group structure.
private theorem retainedGeneratorReading {X B I : Type*}
    [TopologicalSpace X] [TopologicalSpace B]
    {L : X → Type*} [∀ x, AddCommGroup (L x)]
    (S : Atlas (ι := I) L) (μ : B → X) (cm : Continuous μ)
    (N : B → Type*) (g : Atlas.PullbackTotal S μ → Σ t : B, N t)
    (read : ∀ t : B, L (μ t) → N t)
    (generator : ∀ a : Atlas.PullbackTotal S μ,
      g a = ⟨a.val.1,read a.val.1
        ((S.pulled μ cm).primitive (Atlas.baseChangeInverse S μ cm a)).val⟩) :
    ∀ a : Atlas.PullbackTotal S μ,
      g a = ⟨a.val.1,read a.val.1 (a.property.symm ▸ (S.primitive a.val.2).val)⟩ := by
  intro a
  rcases a with ⟨⟨t,⟨v,sheet⟩⟩,eq⟩
  change μ t=v at eq
  subst v
  exact generator ⟨(t,⟨μ t,sheet⟩),rfl⟩

-- Transport the comparison across a change of chart before applying extensionality.
private theorem retainedChartOverlap {Y W U T : Type*} [Add W] [Add U] [Add T]
    {P : Prop} (src : W ≃+ U) (lift₀ : U ≃+ T)
    {p q : Y} (eq : p = q)
    (dom atPoint marked bad : Y → Prop)
    (path : ∀ v : Y, dom v → atPoint v → marked v → bad v → W ≃+ T)
    (hq : dom q) (cq : atPoint q) (mq : marked q) (bq : bad q)
    (compat : ∀ (hv : dom p) (here : atPoint p) (hitv : marked p),
      ∃ (_h : P) (bv : bad p), ∀ w, lift₀ (src w) = path p hv here hitv bv w) :
    path q hq cq mq bq = src.trans lift₀ := by
  subst q
  obtain ⟨_,_,same⟩ := compat hq cq mq
  exact AddEquiv.ext (fun w => (same w).symm)

private theorem retainedReadingCancel {W U T Z : Type*} [Add W] [Add U] [Add T] [Add Z]
    (f : W ≃+ T) (r : W ≃+ U) (a : U ≃+ T) (c : U ≃+ Z) (g : T ≃+ Z)
    (hf : f = r.trans a) (hg : g = a.symm.trans c) :
    f.trans g = r.trans c := by
  rw [hf,hg]
  exact AddEquiv.ext (fun w => congrArg (fun u => c u) (a.symm_apply_apply (r w)))

-- Assemble the chart readings once, before specializing to polynomial costalks.
-- Only the readings on their open domains enter the overlap and sheet proofs.
private theorem retainedAtlasOfReadings {X B I : Type*}
    [TopologicalSpace X] [TopologicalSpace B]
    {L : X → Type*} [∀ x, AddCommGroup (L x)]
    {N : B → Type*} [∀ t, AddCommGroup (N t)]
    (S : Atlas (ι := I) L) (μ : B → X) (cm : Continuous μ)
    (V : B → Set B) (opens : ∀ i, IsOpen (V i)) (centers : ∀ i, i ∈ V i)
    (ξ : ∀ t, L (μ t) ≃+ N t)
    (read : ∀ i t, t ∈ V i → N t ≃+ ℤ)
    (chart : ∀ i t, t ∈ V i → L (μ t) ≃+ ℤ)
    (agree : ∀ i t (h : t ∈ V i), (ξ t).trans (read i t h) = chart i t h)
    (stable : ∀ j i t, μ t ∈ S.domain j → ∀ ht : t ∈ V i,
      let localRead := fun v : V i => (S.read j (μ v.val)).symm.trans (chart i v.val v.property)
      ∀ᶠ v in 𝓝 (⟨t,ht⟩ : V i), localRead v = localRead ⟨t,ht⟩) :
    ∃ (T : Atlas (ι := B) N) (e : Atlas.PullbackTotal S μ ≃ₜ T.Total),
      IsCoveringMap T.proj ∧ (∀ a, T.proj (e a) = a.val.1) ∧
      (∀ a, e (Atlas.pullbackNeg S μ a) = T.deck (e a)) ∧
      (∀ a, (⟨T.proj (e a),(T.primitive (e a)).val⟩ : Σ t : B, N t) =
        ⟨a.val.1,ξ a.val.1 (a.property.symm ▸ (S.primitive a.val.2).val)⟩) ∧
      ∀ i t (h : t ∈ V i), t ∈ T.domain i ∧ T.read i t = read i t h := by
  let r (i t : B) : N t ≃+ ℤ :=
    if h : t ∈ V i then read i t h else (ξ t).symm.trans (S.read (S.atPoint (μ t)) (μ t))
  have onDomain (i t : B) (h : t ∈ V i) : r i t = read i t h := dif_pos h
  have signs (j : I) (i t : B) (hj : μ t ∈ S.domain j) (ht : t ∈ V i) :
      ∀ᶠ u in 𝓝 t, Atlas.readIn S μ ξ r j i u = Atlas.readIn S μ ξ r j i t := by
    refine retainedSignOnOpen (opens i) ht (Atlas.readIn S μ ξ r j i)
      (fun v : V i => (S.read j (μ v.val)).symm.trans (chart i v.val v.property))
      ?_ (stable j i t hj ht)
    intro v
    exact congrArg (fun a : L (μ v.val) ≃+ ℤ => (S.read j (μ v.val)).symm.trans a)
      ((congrArg (fun q : N v.val ≃+ ℤ => (ξ v.val).trans q)
        (onDomain i v.val v.property)).trans (agree i v.val v.property))
  let T : Atlas (ι := B) N := Atlas.refined S μ ξ V opens id centers r signs
  obtain ⟨e,project,deck,primitive⟩ := Atlas.realized_refinement S μ cm ξ V opens id centers r signs
  refine ⟨T,e,T.isCoveringMap,project,deck,?_,fun i t h => ⟨h,onDomain i t h⟩⟩
  exact retainedGeneratorReading S μ cm N
    (fun a => ⟨T.proj (e a),(T.primitive (e a)).val⟩)
    (fun t w => ξ t w) primitive

end

private def generatorRestriction {X : Type*} (W U : Set X) : Set ↥W :=
  (Subtype.val : ↥W → X) ⁻¹' U

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}

local notation "E₀" => CriticalEmbedding.E n
local notation "I₀" => 𝓘(ℝ,E₀)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I₀ M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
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


local notation "AngleLift" => (fun (v : Ang) i => (v i : Real.Angle))
local notation "yAt" => (fun (v : Ang) => ((extChartAt I₀ x x,v,s.val) : Host))
local notation "Row" => frameOptionalRow «D» raw z sf ds b x
local notation "Read" => originalNominatedRead «D» raw z sf ds x s b
local notation "Offset" => originalNominatedOffset x s c b
local notation "HostCoeffs" => FourColumnFamily n (Nrm x)
local notation "Mark" => (Ang × Nrm x)
local notation "FullMark" => (Mark × Pol)

local notation "Model" => ProjectorModel n (n-1)
local notation "Root" => originalNominatedRoot (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "Dir" => originalNominatedDirection (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c

open MovingEquationChange MarkedDerivativeNaturality IncidenceOrientation MarkedNormalFrameReading
variable (R : OldLine n → ℝ) (hR : ∀ i,0<R i)
local notation "Sphere" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Mod" => ProjectorModel n (n-1)
local notation "Mk" => ProjectiveMark (E := Nrm x) (SparseIntegerCharacters.oldRows z)
open NormalHomologyCostalk CostalkMapGerms ResidualSliceCostalk
local notation "A₀" => (SparseIntegerCharacters.oldRows z)
local notation "compression" => fullEnergyCompression (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
local notation:max "good" a:max => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "except" => exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) (P := Pol)
  «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
private abbrev generatorAmbientGood : Set (Sphere × Pol) :=
  {q | (∀ i, 3 ≤ Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (q.1.val i)).range) ∧
    ∀ angle : Torus (n/20), Surjective (compression q.1.val q.2 angle)}

local notation "ambientGood" => generatorAmbientGood (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R
local notation "trueGood" => (generatorRestriction (X := Sphere × Pol) remaining ambientGood)
local notation:max "hemi" a:max => OpenPartialHomeomorph.prod (energyProductHemisphere R hR a) (OpenPartialHomeomorph.refl Pol)
local notation "atMark" => fullEnergyMarkedRoot (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c

open IntegralOrientationCover ResidualOrientationCover
local notation "Disc" => ((trueGood)ᶜ : Set remaining)
local notation "cDim" => (n+1-n/20)
local notation "mDim" => (n/20+(n-1-1))
local notation "Orientation" => markOrientation (E := Nrm x) (V := Old x) (SparseIntegerCharacters.oldRows z) K (Fin mDim) (Fin cDim)
local notation:max "Tangent" a:max => (EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol)
local notation:max "Patch" a:max u:max => EnergyOrientationPatch (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R a u
local notation:max "normalChart" a:max u:max H:max => EnergyOrientationPatch.normChart (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c b R a u H

variable (hf : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (solvedScalarFamily (CoupledQuint.measuring pos «D».name (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))) ds (fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
  (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (hn : 100≤n) (inj : Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
  (frames : NativeOptionalFramesOn (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε η)

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code)
  x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs
local notation:max "coordinate" a:max u:max H:max => EnergyOrientationPatch.coefficient (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u hf hs H
local notation:max "ambient" a:max p:max q:max eq:max op:max => retainedChart (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R hR a p q eq op cDim
local notation "qAt" => (fun t : Disc => Subtype.val (Subtype.val t))
local notation "centerAt" => (fun t : Disc => Prod.fst (Subtype.val (Subtype.val t)))
local notation "polAt" => (fun t : Disc => Prod.snd (Subtype.val (Subtype.val t)))
local notation:max "markAt" basis:max => discriminantMark (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis

private abbrev coverTangentNS {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v) := inferInstance

private abbrev coverProductNS {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (v : ι → V) :
    NormedSpace ℝ (EnergyTangentProduct v × W) := inferInstance

attribute [local instance 2200] coverTangentNS coverProductNS

private theorem retainedDegreePos (l : ℕ) : 0 < l+1-l/20 :=
  Nat.sub_pos_of_lt (Nat.lt_succ_of_le (Nat.div_le_self l 20))

private theorem retainedSize (l : ℕ) (h : 100 ≤ l) :
    (l/20+(l-1-1))+(l+1-l/20) = 2*l-1 := by omega

/-- A coordinate-free statement of the true change of normal generator
chart. The retained mark is chosen by the original discriminant graph. -/
theorem retained_energy_generator_cover :
    let basis : Module.Basis (Fin (n-1)) ℝ (Nrm x) := Module.finBasisOfFinrankEq ℝ (Nrm x)
      (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
    let μ : Disc → Mk := markAt basis
    let S : @Atlas Mk Mk _ (fun m₀ : Mk => Orientation m₀) (fun m₀ : Mk => AddSubgroup.toAddCommGroup (Orientation m₀)) := full
    let op : IsOpen remaining := isOpen_remainingEnergyParameters
      (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R metric hn inj η frames hR hf hs
    ∃ (patch : ∀ t : Disc,Patch (centerAt t) (polAt t))
      (T : Atlas (ι := Disc) (fun t : Disc => costalk trueGood t.val cDim))
      (ξ : ∀ t : Disc,Orientation (μ t) ≃+ costalk trueGood t.val cDim)
      (e : Atlas.PullbackTotal S μ ≃ₜ T.Total),
      IsCoveringMap T.proj ∧ (∀ a : Atlas.PullbackTotal S μ,T.proj (e a)=a.val.1) ∧
      (∀ a : Atlas.PullbackTotal S μ,e (Atlas.pullbackNeg S μ a)=T.deck (e a)) ∧
      (∀ a : Atlas.PullbackTotal S μ,(⟨T.proj (e a),(T.primitive (e a)).val⟩ : Σ t : Disc,costalk trueGood t.val cDim)=
        ⟨a.val.1,ξ a.val.1 (a.property.symm ▸ (S.primitive a.val.2).val)⟩) ∧
      ∀ i t : Disc,
        let E := hemi (centerAt i)
        let p := E.symm (qAt t)
        ∀ (ht : qAt t∈E.target) (hp : p∈(patch i).domain),
        t∈T.domain i ∧
        (∀ (hit : atMark (energyHemisphereFamily R (centerAt i).val p.1) p.2 (μ t))
          (bad : p∉good (centerAt i)) w,
          ξ t w=ambient (centerAt i) p t.val (E.right_inv ht) op
            (coordinate (centerAt i) (polAt i) (patch i) p hp (μ t) hit bad w)) ∧
        ∀ (bad : p∉good (centerAt i)) v,
          T.read i t v=(normalChart (centerAt i) (polAt i) (patch i)).reading (retainedDegreePos n)
            p ((patch i).inside hp) bad ((ambient (centerAt i) p t.val (E.right_inv ht) op).symm v) := by
  intro basis μ S op
  let Fm (v : Mk) : HeldFrameAt (E := Nrm x) (V := Old x) (SparseIntegerCharacters.oldRows z) K v (2*n-1) :=
    (NativeOptionalFramesOn.held_mark_frame (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (f := f) (lo := lo) (hi := hi) (code := code) x «D» raw z m ρ sf θ d ds b metric
      ε δ C s inj η frames hf hs v).some
  have closed : IsClosed {q : (Sphere × Pol) × Mk | atMark q.1.1.val q.1.2 q.2} :=
    energyMarkGraph_closed (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R metric η frames hR hf hs basis
  have cm : Continuous μ := mark_continuous (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis closed
  have root (t : Disc) : atMark (centerAt t).val (polAt t) (μ t) :=
    mark_is_root (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis t
  let patch (i : Disc) : Patch (centerAt i) (polAt i) :=
    (energy_orientation_patches (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR (centerAt i) (polAt i)
      hf hs metric hn inj η frames i.val.property (μ i) (root i)).some
  let E (i : Disc) : OpenPartialHomeomorph (Tangent (centerAt i)) (Sphere × Pol) := hemi (centerAt i)
  let p (i t : Disc) : Tangent (centerAt i) := (E i).symm (qAt t)
  let V (i : Disc) := {t : Disc | qAt t∈(E i).target ∧ p i t∈(patch i).domain}
  have qcont : Continuous qAt := continuous_subtype_val.comp continuous_subtype_val
  let origin (i : Disc) : Tangent (centerAt i) := (0,polAt i)
  have src (i : Disc) : origin i ∈ (E i).source := ⟨mem_univ _,mem_univ _⟩
  have center (i : Disc) : E i (origin i) = qAt i :=
    Prod.ext (energyChart_center R hR (centerAt i)) rfl
  have neighborhoods (i : Disc) := retainedChartNeighborhood
    (X := Tangent (centerAt i)) (Y := Sphere × Pol) (B := ↥(Disc)) qAt qcont (E i)
    (patch i).domain (patch i).opens i (origin i) (src i) (center i) (patch i).contains
  have opens (i : Disc) : IsOpen (V i) := (neighborhoods i).1
  have pc (i t : Disc) (ht : t∈V i) : ContinuousAt (p i) t := (neighborhoods i).2.1 t ht
  have centers (i : Disc) : i∈V i := (neighborhoods i).2.2
  have point (i t : Disc) (h : t∈V i) : E i (p i t)=qAt t := (E i).right_inv h.1
  have hit (i t : Disc) (h : t∈V i) :
      atMark (energyHemisphereFamily R (centerAt i).val (p i t).1) (p i t).2 (μ t) := by
    have same := congrArg (fun q : Sphere × Pol => atMark q.1.val q.2 (μ t)) (point i t h)
    exact same.mpr (root t)
  have bad (i t : Disc) (h : t∈V i) : p i t∉good (centerAt i) := by
    obtain ⟨a,ha⟩ := (fullEnergy_failure_iff (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c basis
      (energyHemisphereFamily R (centerAt i).val (p i t).1) (p i t).2).mp ⟨μ t,hit i t h⟩
    exact fun all => ha (all a)
  let res (i t : Disc) (h : t∈V i) : Orientation (μ t) ≃+ costalk (good (centerAt i)) (p i t) cDim :=
    coordinate (centerAt i) (polAt i) (patch i) (p i t) h.2 (μ t) (hit i t h) (bad i t h)
  let A (i t : Disc) (h : t∈V i) : costalk (good (centerAt i)) (p i t) cDim ≃+ costalk trueGood t.val cDim :=
    ambient (centerAt i) (p i t) t.val (point i t h) op
  let ξ (t : Disc) : Orientation (μ t) ≃+ costalk trueGood t.val cDim :=
    (res t t (centers t)).trans (A t t (centers t))
  have local_ξ (i t : Disc) (h : t∈V i) : ξ t=(res i t h).trans (A i t h) := by
    let φ := polynomialChartChange (Z := Pol) R (centerAt i) (centerAt t)
    have dom : p i t∈polynomialOverlap (Z := Pol) R (centerAt i) (centerAt t) := by
      change (E i (p i t)).1∈(energyProductHemisphere R hR (centerAt t)).target
      rw [point i t h]
      exact (centers t).1.1
    have eφ : φ (p i t)=p t t :=
      congrArg (E t).symm (point i t h)
    exact retainedChartOverlap (Y := Tangent (centerAt t))
      (W := ↥(Orientation (μ t))) (U := costalk (good (centerAt i)) (p i t) cDim)
      (T := costalk trueGood t.val cDim) (P := p i t ∉ good (centerAt i)) (res i t h) (A i t h) eφ
      (fun v => v ∈ (patch t).domain) (fun v => E t v = qAt t)
      (fun v => atMark (energyHemisphereFamily R (centerAt t).val v.1) v.2 (μ t))
      (fun v => v ∉ good (centerAt t))
      (fun v hv here hitv badv =>
        (coordinate (centerAt t) (polAt t) (patch t) v hv (μ t) hitv badv).trans
          (ambient (centerAt t) v t.val here op))
      (centers t).2 (point t t (centers t)) (hit t t (centers t)) (bad t t (centers t))
      (fun hv here _ => retained_marked_coefficient_same (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR
        t.val op (centerAt i) (centerAt t) hf hs (polAt i) (polAt t) (patch i) (patch t) (p i t) dom h.2 hv
        (point i t h) here (μ t) (hit i t h))
  let cr (i t : Disc) (h : t∈V i) : costalk (good (centerAt i)) (p i t) cDim ≃+ ℤ :=
    (normalChart (centerAt i) (polAt i) (patch i)).reading (retainedDegreePos n)
      (p i t) ((patch i).inside h.2) (bad i t h)
  have stable (j : Mk) (i t : Disc) (markDom : μ t∈S.domain j) (ht : t∈V i) :
      let localRead := fun v : V i => (S.read j (μ v.val)).symm.trans
        ((res i v.val v.property).trans (cr i v.val v.property))
      ∀ᶠ v in 𝓝 (⟨t,ht⟩ : V i), localRead v = localRead ⟨t,ht⟩ := by
    let t' : V i := ⟨t,ht⟩
    let basePoint : V i → Disc := Subtype.val
    have ap : ContinuousAt (fun v : V i => p i (basePoint v)) t' :=
      ContinuousAt.comp (f := basePoint) (g := p i) (x := t') (pc i t ht) continuous_subtype_val.continuousAt
    exact EnergyOrientationPatch.sign_locally_constant (X := ↥(V i))
      (M := M) (n := n) (pos := pos) (Nmin := Nmin) (f := f) (lo := lo) (hi := hi) (code := code)
      «D» raw z m ρ sf θ d ds δ C ε x s c b R
      (centerAt i) (polAt i) hf hs (patch i) (fun v : V i => p i (basePoint v)) t'
      (fun v => v.property.2) (fun v => bad i (basePoint v) v.property) ap (fun v => μ (basePoint v))
      (fun v => hit i (basePoint v) v.property) basis Fm (retainedSize n hn) j markDom
  obtain ⟨T,e,cover,project,minus,primitive,rows⟩ := retainedAtlasOfReadings
    (X := Mk) (I := Mk) (B := ↥(Disc))
    (L := fun m₀ : Mk => Orientation m₀) (N := fun t : Disc => costalk trueGood t.val cDim)
    S μ cm V opens centers ξ
    (fun i t h => (A i t h).symm.trans (cr i t h))
    (fun i t h => (res i t h).trans (cr i t h))
    (fun i t h => retainedReadingCancel (ξ t) (res i t h) (A i t h) (cr i t h)
      ((A i t h).symm.trans (cr i t h)) (local_ξ i t h) rfl) stable
  refine ⟨patch,T,ξ,e,cover,project,minus,primitive,?_⟩
  intro i t actualChart actualPoint tar hp
  let h : t∈V i := ⟨tar,hp⟩
  have row := rows i t h
  refine ⟨row.1,fun _ _ w => congrArg (fun F : Orientation (μ t) ≃+ costalk trueGood t.val cDim => F w) (local_ξ i t h),?_⟩
  intro badAtPoint v
  exact congrArg (fun read : costalk trueGood t.val cDim ≃+ ℤ => read v) row.2

#print axioms retainedChartNeighborhood
#print axioms retainedSignOnOpen
#print axioms generatorRestriction
#print axioms generatorAmbientGood
#print axioms retainedDegreePos
#print axioms retainedSize
#print axioms retainedGeneratorReading
#print axioms retainedChartOverlap
#print axioms retainedReadingCancel
#print axioms retainedAtlasOfReadings
#print axioms retained_energy_generator_cover



end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

