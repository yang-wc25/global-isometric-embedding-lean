import CriticalEmbedding.Coefficients.FullEnergyRegularLocus
import CriticalEmbedding.Coefficients.NativeEquatorialFibers

/-! Identification of the retained physical discriminants with the
nonpolar incidences used by the signed homology comparison. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Set Function Filter Module Manifold Stress Incidence Incidence.OldRows ClosedIncidence
open scoped ContDiff Topology BigOperators Classical InnerProductSpace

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
  (ε : ℝ) {lo hi : ℝ} {f : M → ReferenceAmbient n} (x : M) (s : Icc lo hi)
  {J : Type} [Fintype J] (c : J → Frequency (n/20) →₀ ℂ)

local notation "Nrm" => normalSpace (I := I₀) f
local notation "Hold" => originalIntegerHeld (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "K" => (fun α : Torus (n/20) => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (x,α,s))))
local notation "Rows" => (fun _ : Torus (n/20) => originalMaskedOptional (I := I₀) «D» raw z sf ds x)

local notation "Pol" => (J → VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M) x →L[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos «D».name
  (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

variable (R : OldLine n → ℝ)
local notation "SphereFam" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Marks" => ProjectiveMark (E := Nrm x) z.oldRows
local notation "EnergyInc" => NonpolarIncidence (E := Nrm x) z.oldRows K Rows c R
local notation "SmallInc" => {y : EnergyInc // Prod.snd (Prod.snd (Subtype.val y))=0}
local notation "Bad" => exceptionalOriginalSet (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R

local notation "IdP" => (ContinuousLinearMap.id ℝ Pol)

local notation "SmallBad" => ({a : SphereFam | (Subtype.val a,(0:Pol))∈Bad IdP})
local notation "LargeBad" => ({p : SphereFam×Pol | (Subtype.val (Prod.fst p),Prod.snd p)∈Bad IdP})

local notation "Compression" => fullEnergyCompression (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c
local notation "SmallG" => ({a : SphereFam |
  (∀ i, 3 ≤ Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (a.val i)).range) ∧
  ∀ angle : Torus (n/20), Surjective (Compression a.val (0 : Pol) angle)} : Set SphereFam)
local notation "LargeG" => ({q : SphereFam × Pol |
  (∀ i, 3 ≤ Module.finrank ℝ ((energyColumnEquiv (V := Nrm x)).symm (q.1.val i)).range) ∧
  ∀ angle : Torus (n/20), Surjective (Compression q.1.val (IdP q.2) angle)} : Set (SphereFam × Pol))
local notation "ZeroG" => ({v : LargeG | Prod.snd (Subtype.val v)=0})

local notation "SmG" => ((Subtype.val : ↥((SmallBad)ᶜ : Set SphereFam) → SphereFam) ⁻¹' SmallG)
local notation "LgG" => ((Subtype.val : ↥((LargeBad)ᶜ : Set (SphereFam × Pol)) → SphereFam×Pol) ⁻¹' LargeG)
local notation "AtMark" => fullEnergyMarkedRoot (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c

local notation "BigJ" => ({y : EnergyInc | Prod.snd (Subtype.val y)∉Bad IdP})
local notation "SmallJ" => ({y : SmallInc | Prod.snd (Subtype.val (Subtype.val y))∉Bad IdP})
local notation "BigΔ" => ((LgG)ᶜ : Set ↥((LargeBad)ᶜ : Set (SphereFam × Pol)))
local notation "SmallΔ" => ((SmG)ᶜ : Set ↥((SmallBad)ᶜ : Set SphereFam))

private theorem section_full (B : FourColumnFamily n (Nrm x)) (u : Pol) (μ : Marks) (Q : Old x) :
    sectionValue z.oldRows Rows c μ.val.1 B u Q =
      originalFourierResidual (I := I₀) (M := M) (n := n) «D» raw z sf ds x (fun i => (energyColumnEquiv (V := Nrm x)).symm (B i)) μ.val.1 Q+
        angularPolynomialValue c u μ.val.1 Q := by
  let T : OldLine n → FourEnergy →ₗ[ℝ] Nrm x := fun i => (energyColumnEquiv (V := Nrm x)).symm (B i)
  have restore : (fun i => fourEnergyColumns (T i))=B := funext fun i => (energyColumnEquiv (V := Nrm x)).apply_symm_apply _
  have eq := original_sectionValue (f := f) «D» raw z sf ds x c μ.val.1 T u Q
  rwa [restore] at eq

private theorem nonpolar_iff_root (p : ↥((LargeBad)ᶜ : Set (SphereFam × Pol))) (μ : Marks) :
    admissible z.oldRows K Rows c R (μ,p.val.1.val,p.val.2) ↔ AtMark p.val.1.val p.val.2 μ := by
  have rank := (not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R p.val.1 p.val.2 p.property).1
  have reading (Q : Old x) := congrArg (fun v : Nrm x => μ.val.2.1 v)
    (section_full (f := f) «D» raw z sf ds x c p.val.1.val p.val.2 μ Q)
  constructor
  · intro adm Q hQ
    exact (reading Q).symm.trans (adm.2 Q hQ)
  · intro hit
    refine ⟨?_,?_⟩
    · intro i
      refine ⟨p.val.1.property i,?_⟩
      obtain ⟨⟨w,l⟩,eq⟩ := μ.property
      let T := (energyColumnEquiv (V := Nrm x)).symm (p.val.1.val i)
      have col : fourEnergyColumns T = p.val.1.val i := (energyColumnEquiv (V := Nrm x)).apply_symm_apply _
      have hAxis : μ.val.2.2 i = physicalAxis (l:Nrm x) (integerEnergyValue z.oldRows w i) :=
        congrArg (fun v : ProjectorData n (Nrm x) => v.2.2 i) eq.symm
      rw [hAxis]
      simpa only [col] using
        nonpolar_of_rank (l:Nrm x) (left_ne_zero l) (integerEnergyValue z.oldRows w i) T (rank i)
    · intro Q hQ
      exact (reading Q).trans (hit Q hQ)

private theorem in_discriminant_iff (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (p : ↥((LargeBad)ᶜ : Set (SphereFam × Pol))) :
    p∈BigΔ ↔ ∃ μ : Marks,AtMark p.val.1.val p.val.2 μ := by
  have rank := (not_exceptional_energy (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R p.val.1 p.val.2 p.property).1
  rw [fullEnergy_failure_iff (f := f) (lo := lo) (hi := hi) (code := code)
    «D» raw z m ρ sf θ d ds δ C ε x s c basis p.val.1.val p.val.2]
  change ¬(allFourRankThree p.val.1.val ∧ ∀ ang,Surjective (Compression p.val.1.val p.val.2 ang)) ↔ _
  classical
  constructor
  · intro missing
    exact not_forall.mp (fun all => missing ⟨rank,all⟩)
  · rintro ⟨ang,fail⟩ good
    exact fail (good.2 ang)

/-- Closedness in the whole energy parameter space and compact projective
mark space, including on the deleted exceptional set. -/
theorem energyMarkGraph_closed
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (κ : ℝ) (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) :
    IsClosed {q : (SphereFam×Pol)×Marks | AtMark q.1.1.val q.1.2 q.2} := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  rintro ⟨⟨a,u⟩,μ⟩ miss
  let e := energyProductHemisphere R hR a
  have zero : e 0=a := energyChart_center R hR a
  have origin : (0 : EnergyTangentProduct a.val)∈e.source := mem_univ _
  have here : a∈e.target := by simpa only [zero] using e.map_source origin
  have back : e.symm a=0 := (congrArg e.symm zero).symm.trans (e.left_inv origin)
  let pull (q : (SphereFam×Pol)×Marks) : (EnergyTangentProduct a.val×Pol)×Marks :=
    ((e.symm q.1.1,q.1.2),q.2)
  have foot : Continuous (fun q : (SphereFam×Pol)×Marks => q.1.1) :=
    continuous_fst.comp continuous_fst
  have poly : Continuous (fun q : (SphereFam×Pol)×Marks => q.1.2) :=
    continuous_snd.comp continuous_fst
  have chartAt : ContinuousAt (fun q : (SphereFam×Pol)×Marks => e.symm q.1.1) ((a,u),μ) :=
    ContinuousAt.comp (f := fun q : (SphereFam×Pol)×Marks => q.1.1)
      (g := fun a' : SphereFam => e.symm a') (x := ((a,u),μ)) (e.symm.continuousAt here) foot.continuousAt
  have cp : ContinuousAt pull ((a,u),μ) :=
    (chartAt.prodMk poly.continuousAt).prodMk continuous_snd.continuousAt
  have ce : pull ((a,u),μ)=((0,u),μ) := by simp only [pull,back]
  have closed := fullEnergyRootGraph_closed (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R a basis metric κ frames hR hf hsol
  change ¬ AtMark a.val u μ at miss
  have notHit : ((0,u),μ)∉fullEnergyRootGraph (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R a := by
    simpa only [fullEnergyRootGraph,mem_setOf_eq,energyHemisphere_zero R hR] using miss
  have inv : Tendsto pull (𝓝 ((a,u),μ)) (𝓝 ((0,u),μ)) := by simpa only [ce] using cp.tendsto
  have inside : ∀ᶠ q : (SphereFam×Pol)×Marks in 𝓝 ((a,u),μ), q.1.1∈e.target :=
    foot.continuousAt (e.open_target.mem_nhds here)
  filter_upwards [inv (closed.isOpen_compl.mem_nhds notHit),inside] with q hq chart
  have eq : energyHemisphereFamily R a.val (e.symm q.1.1)=q.1.1.val := congrArg Subtype.val (e.right_inv chart)
  change ¬ AtMark (energyHemisphereFamily R a.val (e.symm q.1.1)) q.1.2 q.2 at hq
  rwa [eq] at hq

def discriminantMark (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (p : BigΔ) : Marks :=
  ((in_discriminant_iff (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis p.val).mp p.property).choose

theorem mark_is_root (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (p : BigΔ) :
    AtMark p.val.val.1.val p.val.val.2 (discriminantMark (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis p) :=
  ((in_discriminant_iff (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis p.val).mp p.property).choose_spec

theorem mark_unique (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (p : BigΔ) (μ : Marks)
    (root : AtMark p.val.val.1.val p.val.val.2 μ) :
    μ=discriminantMark (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis p :=
  fullEnergy_root_singleton (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R p.val.val.1 basis p.val.val.2
    p.val.property _ (mark_is_root (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis p) μ root

theorem mark_continuous (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x))
    (closed : IsClosed {q : (SphereFam×Pol)×Marks | AtMark q.1.1.val q.1.2 q.2}) :
    Continuous (discriminantMark (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis) := by
  let graph : Set (BigΔ × Marks) := {p | AtMark p.1.val.val.1.val p.1.val.val.2 p.2}
  have params : Continuous (fun p : BigΔ => p.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have forget : Continuous (fun z : BigΔ × Marks => (z.1.val.val,z.2)) :=
    (params.comp continuous_fst).prodMk continuous_snd
  have closedGraph : IsClosed graph := closed.preimage forget
  rw [continuous_iff_isClosed]
  intro Z hZ
  have eq : discriminantMark (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis ⁻¹' Z =
      Prod.fst '' (graph ∩ Prod.snd ⁻¹' Z) := by
    ext p
    constructor
    · intro hp
      exact ⟨(p,_),⟨mark_is_root (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis p,hp⟩,rfl⟩
    · rintro ⟨⟨p',μ⟩,⟨hit,hz⟩,heq⟩
      change p'=p at heq
      subst p
      have hμ := mark_unique (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis p' μ hit
      exact (congrArg (fun t : Marks => t ∈ Z) hμ).mp hz
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (closedGraph.inter (hZ.preimage continuous_snd))

private theorem closed_retained_projection {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (U : Set X) (D₀ : Set U) (P : X → Y → Prop)
    (hc : IsClosed {q : X × Y | P q.1 q.2})
    (test : ∀ p : U, p ∈ D₀ ↔ ∃ y, P p.val y) : IsClosed D₀ := by
  have e : D₀ = (Subtype.val : U → X) ⁻¹' (Prod.fst '' {q : X × Y | P q.1 q.2}) := by
    apply Set.ext
    intro p
    refine (test p).trans ?_
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨(p.val,y),hy,rfl⟩
    · rintro ⟨⟨x₀,y⟩,hy,hx⟩
      change x₀ = p.val at hx
      subst x₀
      exact ⟨y,hy⟩
  rw [e]
  exact (isClosedMap_fst_of_compactSpace _ hc).preimage continuous_subtype_val

private theorem closed_retained_section {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S G : Set (X × Y)) (u : Y)
    (h : IsClosed {p : {p : X × Y // p ∉ S} | p.val ∉ G}) :
    IsClosed {x : {x : X // (x,u) ∉ S} | (x.val,u) ∉ G} := by
  let ι₀ (x₀ : {x : X // (x,u) ∉ S}) : {p : X × Y // p ∉ S} := ⟨(x₀.val,u),x₀.property⟩
  have cont : Continuous ι₀ := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  exact h.preimage cont

private def graphProjection
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (S : X → Prop) (A : Z × X × Y → Prop) (B : Set (X × Y))
    (Δ : Set {p : {a : X // S a} × Y // (p.1.val,p.2) ∉ B})
    (P : {p : {a : X // S a} × Y // (p.1.val,p.2) ∉ B} → Z → Prop)
    (hS : ∀ a : {u // A u}, S a.val.2.1)
    (test : ∀ p : {p : {a : X // S a} × Y // (p.1.val,p.2) ∉ B}, p ∈ Δ ↔ ∃ z, P p z)
    (relation : ∀ (p : {p : {a : X // S a} × Y // (p.1.val,p.2) ∉ B}) z, A (z,p.val.1.val,p.val.2) ↔ P p z)
    (mark : Δ → Z) (chosen : ∀ p : Δ, P p.val (mark p))
    (uniqueMark : ∀ (p : Δ) z, P p.val z → z = mark p)
    (cm : Continuous mark) :
    {a : {u // A u} // a.val.2 ∉ B} ≃ₜ Δ := by
  let pr (a : {a : {u // A u} // a.val.2 ∉ B}) :
      {p : {a : X // S a} × Y // (p.1.val,p.2) ∉ B} :=
    ⟨(⟨a.val.val.2.1,hS a.val⟩,a.val.val.2.2),a.property⟩
  have cpr : Continuous pr := by
    have cp : Continuous (fun a : {a : {u // A u} // a.val.2 ∉ B} => a.val.val.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (((continuous_fst.comp cp).subtype_mk _).prodMk (continuous_snd.comp cp)).subtype_mk _
  have recorded (a : {a : {u // A u} // a.val.2 ∉ B}) : P (pr a) a.val.val.1 :=
    (relation (pr a) a.val.val.1).mp a.val.property
  let forward (a : {a : {u // A u} // a.val.2 ∉ B}) : Δ :=
    ⟨pr a,(test (pr a)).mpr ⟨a.val.val.1,recorded a⟩⟩
  let back (p : Δ) : {a : {u // A u} // a.val.2 ∉ B} :=
    ⟨⟨(mark p,p.val.val.1.val,p.val.val.2),(relation p.val (mark p)).mpr (chosen p)⟩,p.val.property⟩
  refine ⟨⟨forward,back,?_,?_⟩,cpr.subtype_mk _,?_⟩
  · intro a
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    exact (uniqueMark (forward a) a.val.val.1 (recorded a)).symm
  · intro p
    rfl
  · have cp : Continuous (fun p : Δ => p.val.val) := continuous_subtype_val.comp continuous_subtype_val
    exact ((cm.prodMk ((continuous_subtype_val.comp (continuous_fst.comp cp)).prodMk
      (continuous_snd.comp cp))).subtype_mk _).subtype_mk _

private theorem outside_zero_section {X Y : Type*} [Zero Y]
    (S : Set (X × Y)) (q : X × Y) (h : q.2 = 0) (hq : q ∉ S) : (q.1,(0 : Y)) ∉ S := by
  rw [show (q.1,(0 : Y)) = q from Prod.ext rfl h.symm]
  exact hq

/-- The exceptional complement carries both discriminants as closed
subspaces. Their closedness uses compact projective marks on the
whole sphere product before passing to the retained parameters. -/
theorem retained_discriminants_closed
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols) :
    IsClosed SmallΔ ∧ IsClosed BigΔ := by
  let basis : Module.Basis (Fin (n-1)) ℝ (Nrm x) := Module.finBasisOfFinrankEq ℝ (Nrm x)
    (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
  have large : IsClosed BigΔ :=
    closed_retained_projection (Y := Marks) ((LargeBad)ᶜ : Set (SphereFam × Pol)) BigΔ
      (fun p μ => AtMark p.1.val p.2 μ)
      (energyMarkGraph_closed (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
        metric κ frames hR hf hsol basis)
      (in_discriminant_iff (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis)
  exact ⟨closed_retained_section LargeBad LargeG (0 : Pol) large,large⟩

/-- The original projection identifies the retained nonpolar incidence
with the entire discriminant, using the same energy and polynomial. -/
def retainedEnergyDiscriminantEquiv
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (κ : ℝ) (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) : BigJ ≃ₜ BigΔ := by
  exact graphProjection (X := FourColumnFamily n (Nrm x)) (Y := Pol) (Z := Marks)
    (fun v => ∀ i, ‖v i‖ = R i) (admissible z.oldRows K Rows c R) (Bad IdP) BigΔ
    (fun p μ => AtMark p.val.1.val p.val.2 μ) (fun a i => (a.property.1 i).1)
    (in_discriminant_iff (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis)
    (nonpolar_iff_root (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R)
    (discriminantMark (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis)
    (mark_is_root (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis)
    (mark_unique (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis)
    (mark_continuous (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R basis
      (energyMarkGraph_closed (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R metric κ frames hR hf hsol basis))

/-- The same retained mark with its zero-polynomial constraint forgotten. -/
def retainedIncidenceInclusion (p : SmallJ) : BigJ := ⟨p.val.val,p.property⟩

/-- Inclusion on the actual discriminants. -/
def retainedDiscriminantInclusion (p : SmallΔ) : BigΔ := ⟨⟨(p.val.val,0),p.val.property⟩,p.property⟩

private def smallJReorder : SmallJ ≃ₜ {y : BigJ // y.val.val.2.2=0} where
  toFun p := ⟨⟨p.val.val,p.property⟩,p.val.property⟩
  invFun p := ⟨⟨p.val.val,p.property⟩,p.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

private def reorderZeroSection {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Zero Y]
    (S G : Set (X × Y)) :
    {x : {a : X // (a,(0 : Y)) ∉ S} // (x.val,(0 : Y)) ∉ G} ≃ₜ
      {p : {b : {q : X × Y // q ∉ S} // b.val ∉ G} // p.val.val.2 = 0} where
  toFun x := ⟨⟨⟨(x.val.val,0),x.val.property⟩,x.property⟩,rfl⟩
  invFun p :=
    ⟨⟨p.val.val.val.1,outside_zero_section S p.val.val.val p.property p.val.val.property⟩,
      outside_zero_section G p.val.val.val p.property p.val.property⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl p.property.symm)))
  continuous_toFun := ((((continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_fst.comp (continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _).subtype_mk _

private def smallΔReorder : SmallΔ ≃ₜ {p : BigΔ // p.val.val.2=0} :=
  reorderZeroSection (X := SphereFam) (Y := Pol) LargeBad LargeG

private def restrictHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (S : Set X) (T : Set Y) (eq : ∀ x,x∈S ↔ e x∈T) : S ≃ₜ T where
  toFun x := ⟨e x.val,(eq _).mp x.property⟩
  invFun y := ⟨e.symm y.val,(eq _).mpr (by simpa only [e.apply_symm_apply] using y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Both discriminants are represented by their actual retained nonpolar
incidences. The horizontal comparison commutes before taking homology,
with no change of coefficient, polynomial, or projective mark. -/
theorem retained_discriminant_square
    (metric : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (κ : ℝ) (frames : NativeOptionalFramesOn (I := I₀) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) «D» raw z sf ds b m ρ θ d metric lo hi δ C ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sols)
    (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) :
    ∃ (e : SmallJ ≃ₜ SmallΔ) (large : BigJ ≃ₜ BigΔ),
      (∀ y,(large y).val.val=incidenceEnergyParameter (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R y.val) ∧
      (∀ y,(e y).val.val.val=y.val.val.val.2.1) ∧
      ∀ y,large (retainedIncidenceInclusion (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R y)=
        retainedDiscriminantInclusion (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R (e y) := by
  let largeEquiv := retainedEnergyDiscriminantEquiv (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c b R
    metric κ frames hR hf hsol basis
  have slice (y : BigJ) : y.val.val.2.2=0 ↔ (largeEquiv y).val.val.2=0 := Iff.rfl
  let f₀ := restrictHomeomorph largeEquiv {y : BigJ | y.val.val.2.2=0} {p : BigΔ | p.val.val.2=0} slice
  let e := ((smallJReorder (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R).trans f₀).trans
    (smallΔReorder (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε x s c R).symm
  refine ⟨e,largeEquiv,fun _ => rfl,fun _ => rfl,?_⟩
  intro y
  exact Subtype.ext (Subtype.ext (Prod.ext rfl y.val.property))

#print axioms energyMarkGraph_closed
#print axioms discriminantMark
#print axioms mark_is_root
#print axioms mark_unique
#print axioms mark_continuous
#print axioms retained_discriminants_closed
#print axioms retainedEnergyDiscriminantEquiv
#print axioms retainedIncidenceInclusion
#print axioms retainedDiscriminantInclusion
#print axioms retained_discriminant_square

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

