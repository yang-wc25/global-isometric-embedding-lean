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
set_option maxRecDepth 4096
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
local notation "compression" => fullEnergyCompression (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c
local notation:max "good" a:max => {p : EnergyTangentProduct (Subtype.val (a : Sphere)) × Pol |
  ∀ α : Angles,Surjective (compression (energyHemisphereFamily R (Subtype.val (a : Sphere)) (Prod.fst p)) (Prod.snd p) α)}
local notation "except" => exceptionalOriginalSet (f := f) (lo := lo) (hi := hi) (code := code)
  «D» raw z m ρ sf θ d ds δ C ε x s c R (ContinuousLinearMap.id ℝ Pol)
local notation "remaining" => ({q : Sphere×Pol | (Subtype.val (Prod.fst q),Prod.snd q)∉except} : Set (Sphere×Pol))
local notation "ambientGood" => ({q : Sphere × Pol |
  (∀ i, 3 ≤ Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (q.1.val i)).range) ∧
  ∀ angle : Torus (n/20), Surjective (compression q.1.val ((ContinuousLinearMap.id ℝ Pol) q.2) angle)} : Set (Sphere × Pol))
local notation "trueGood" => ((Subtype.val : remaining → Sphere×Pol) ⁻¹' ambientGood)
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
  (hs : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (solvedScalarFamily (CoupledQuint.measuring pos «D».name (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))) ds (fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε))
  (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (hn : 100≤n) (inj : Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)) (η : ℝ)
  (frames : NativeOptionalFramesOn (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε η)

local notation "full" => NativeOptionalFramesOn.mark_orientation_atlas (M := M) (n := n) (pos := pos)
  (Nmin := Nmin) (lo := lo) (hi := hi) (f := f) (code := code)
  x «D» raw z m ρ sf θ d ds b metric ε δ C s hn inj η frames hf hs
local notation:max "coordinate" a:max u:max H:max => EnergyOrientationPatch.coefficient (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a u hf hs H
local notation:max "ambient" a:max p:max q:max eq:max op:max => retainedChart (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R hR a p q eq op cDim
local notation "qAt" => (fun t : Disc => Subtype.val (Subtype.val t))
local notation "centerAt" => (fun t : Disc => Prod.fst (Subtype.val (Subtype.val t)))
local notation "polAt" => (fun t : Disc => Prod.snd (Subtype.val (Subtype.val t)))
local notation:max "markAt" basis:max => discriminantMark (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis

private theorem retainedDegreePos (l : ℕ) : 0 < l+1-l/20 := by omega

private theorem retainedSize (l : ℕ) (h : 100 ≤ l) :
    (l/20+(l-1-1))+(l+1-l/20) = 2*l-1 := by omega

/-- A coordinate-free statement of the true change of normal generator
chart. The retained mark is chosen by the original discriminant graph. -/
theorem retained_energy_generator_cover :
    let basis : Module.Basis (Fin (n-1)) ℝ (Nrm x) := Module.finBasisOfFinrankEq ℝ (Nrm x)
      (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
    let μ : Disc → Mk := markAt basis
    let S : @Atlas Mk Mk _ Orientation (fun m₀ : Mk => AddSubgroup.toAddCommGroup (Orientation m₀)) := full
    let op : IsOpen remaining := (isClosed_energyExceptional (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R metric
      hn inj η frames hR hf hs).isOpen_compl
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
    energyMarkGraph_closed (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R metric η frames hR hf hs basis
  have cm : Continuous μ := mark_continuous (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis closed
  have root (t : Disc) : atMark (centerAt t).val (polAt t) (μ t) :=
    mark_is_root (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis t
  let patch (i : Disc) : Patch (centerAt i) (polAt i) :=
    (energy_orientation_patches (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR (centerAt i) (polAt i)
      hf hs metric hn inj η frames i.val.property (μ i) (root i)).some
  let E (i : Disc) : OpenPartialHomeomorph (Tangent (centerAt i)) (Sphere × Pol) := hemi (centerAt i)
  let p (i t : Disc) : Tangent (centerAt i) := (E i).symm (qAt t)
  let V (i : Disc) := {t : Disc | qAt t∈(E i).target ∧ p i t∈(patch i).domain}
  have qcont : Continuous qAt := continuous_subtype_val.comp continuous_subtype_val
  have opens (i : Disc) : IsOpen (V i) :=
    ((E i).symm.continuousOn.isOpen_inter_preimage (E i).open_target (patch i).opens).preimage qcont
  have pc (i t : Disc) (ht : t∈V i) : ContinuousAt (p i) t :=
    ContinuousAt.comp (f := qAt) (g := ⇑(E i).symm) (x := t) ((E i).symm.continuousAt ht.1) qcont.continuousAt
  have centers (i : Disc) : i∈V i := by
    let p₀ : Tangent (centerAt i) := (0,polAt i)
    have eq : E i p₀=qAt i := Prod.ext (energyChart_center R hR _) rfl
    have mem : p₀∈(E i).source := ⟨mem_univ _,mem_univ _⟩
    refine ⟨eq ▸ (E i).map_source mem,?_⟩
    have inv : p i i=p₀ := (congrArg (E i).symm eq).symm.trans ((E i).left_inv mem)
    rw [inv]
    exact (patch i).contains
  have point (i t : Disc) (h : t∈V i) : E i (p i t)=qAt t := (E i).right_inv h.1
  have hit (i t : Disc) (h : t∈V i) :
      atMark (energyHemisphereFamily R (centerAt i).val (p i t).1) (p i t).2 (μ t) := by
    have same := congrArg (fun q : Sphere × Pol => atMark q.1.val q.2 (μ t)) (point i t h)
    exact same.mpr (root t)
  have bad (i t : Disc) (h : t∈V i) : p i t∉good (centerAt i) := by
    obtain ⟨a,ha⟩ := (fullEnergy_failure_iff (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c basis _ _).mp ⟨μ t,hit i t h⟩
    exact fun all => ha (all a)
  let res (i t : Disc) (h : t∈V i) : Orientation (μ t) ≃+ costalk (good (centerAt i)) (p i t) cDim :=
    coordinate (centerAt i) (polAt i) (patch i) (p i t) h.2 (μ t) (hit i t h) (bad i t h)
  let A (i t : Disc) (h : t∈V i) : costalk (good (centerAt i)) (p i t) cDim ≃+ costalk trueGood t.val cDim :=
    ambient (centerAt i) (p i t) t.val (point i t h) op
  let ξ (t : Disc) : Orientation (μ t) ≃+ costalk trueGood t.val cDim :=
    (res t t (centers t)).trans (A t t (centers t))
  have local_ξ (i t : Disc) (h : t∈V i) : ξ t=(res i t h).trans (A i t h) := by
    let φ := polynomialChartChange (Z := Pol) R (centerAt i) (centerAt t)
    have dom : p i t∈polynomialOverlap R (centerAt i) (centerAt t) := by
      change (E i (p i t)).1∈(energyProductHemisphere R hR (centerAt t)).target
      rw [point i t h]
      exact (centers t).1.1
    have eφ : φ (p i t)=p t t :=
      congrArg (E t).symm (point i t h)
    have transfer (v : Tangent (centerAt t)) (ev : φ (p i t)=v) (hv : v∈(patch t).domain)
        (here : E t v=qAt t)
        (hitv : atMark (energyHemisphereFamily R (centerAt t).val v.1) v.2 (μ t))
        (badv : v∉good (centerAt t)) (w : Orientation (μ t)) :
        ambient (centerAt t) v t.val here op
          (coordinate (centerAt t) (polAt t) (patch t) v hv (μ t) hitv badv w)=
        A i t h (res i t h w) := by
      subst v
      obtain ⟨_,_,agrees⟩ := retained_marked_coefficient_same (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R hR
        t.val op (centerAt i) (centerAt t) hf hs (polAt i) (polAt t) (patch i) (patch t) (p i t) dom h.2 hv
        (point i t h) here (μ t) (hit i t h)
      exact (agrees w).symm
    exact AddEquiv.ext (transfer (p t t) eφ (centers t).2 (point t t (centers t))
      (hit t t (centers t)) (bad t t (centers t)))
  let cr (i t : Disc) (h : t∈V i) : costalk (good (centerAt i)) (p i t) cDim ≃+ ℤ :=
    (normalChart (centerAt i) (polAt i) (patch i)).reading (retainedDegreePos n)
      (p i t) ((patch i).inside h.2) (bad i t h)
  let r (i t : Disc) : costalk trueGood t.val cDim ≃+ ℤ :=
    if h : t∈V i then (A i t h).symm.trans (cr i t h)
    else (ξ t).symm.trans (S.read (S.atPoint (μ t)) (μ t))
  have onRead (i t : Disc) (h : t∈V i) : (ξ t).trans (r i t)=(res i t h).trans (cr i t h) := by
    rw [local_ξ i t h,show r i t=(A i t h).symm.trans (cr i t h) from dif_pos h]
    apply AddEquiv.ext
    intro a
    exact congrArg (cr i t h) ((A i t h).symm_apply_apply _)
  have signs (j : Mk) (i t : Disc) (markDom : μ t∈S.domain j) (ht : t∈V i) :
      ∀ᶠ u in 𝓝 t,Atlas.readIn S μ ξ r j i u=Atlas.readIn S μ ξ r j i t := by
    let t' : V i := ⟨t,ht⟩
    let basePoint : V i → Disc := Subtype.val
    have ap : ContinuousAt (fun v : V i => p i (basePoint v)) t' :=
      ContinuousAt.comp (f := basePoint) (g := p i) (x := t') (pc i t ht) continuous_subtype_val.continuousAt
    have same := EnergyOrientationPatch.sign_locally_constant (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
      (centerAt i) (polAt i) hf hs (patch i) (fun v : V i => p i (basePoint v)) t'
      (fun v => v.property.2) (fun v => bad i (basePoint v) v.property) ap (fun v => μ (basePoint v))
      (fun v => hit i (basePoint v) v.property) basis Fm (retainedSize n hn) j markDom
    have baseNeighborhood : Filter.map basePoint (𝓝 t') = 𝓝 t :=
      map_nhds_subtype_coe_eq_nhds ht ((opens i).mem_nhds ht)
    rw [← baseNeighborhood]
    change ∀ᶠ v : V i in 𝓝 t',Atlas.readIn S μ ξ r j i (basePoint v)=Atlas.readIn S μ ξ r j i t
    filter_upwards [same] with v hv
    unfold Atlas.readIn
    rw [onRead i (basePoint v) v.property,onRead i t ht]
    exact hv
  let T : Atlas (ι := Disc) (fun t : Disc => costalk trueGood t.val cDim) := Atlas.refined S μ ξ V opens id centers r signs
  obtain ⟨e,proj,deck,generator⟩ := Atlas.realized_refinement S μ cm ξ V opens id centers r signs
  refine ⟨patch,T,ξ,e,T.isCoveringMap,proj,deck,?_,?_⟩
  · intro a
    rcases a with ⟨⟨t,⟨v,sheet⟩⟩,eq⟩
    change μ t=v at eq
    subst v
    exact generator ⟨(t,⟨μ t,sheet⟩),rfl⟩
  · intro i t actualChart actualPoint tar hp
    let h : t∈V i := ⟨tar,hp⟩
    refine ⟨h,fun _ _ w => congrArg (fun F : Orientation (μ t) ≃+ costalk trueGood t.val cDim => F w) (local_ξ i t h),?_⟩
    intro badAtPoint v
    have onChart : r i t = (A i t h).symm.trans (cr i t h) := dif_pos h
    exact congrArg (fun read : costalk trueGood t.val cDim ≃+ ℤ => read v) onChart

#print axioms retained_energy_generator_cover



end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

