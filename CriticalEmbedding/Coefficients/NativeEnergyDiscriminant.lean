import CriticalEmbedding.Coefficients.NativeEnergySliceCostalk

/-! Identification of the retained physical discriminants with the
nonpolar incidences used by the signed homology comparison. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open CategoryTheory CategoryTheory.Limits HomologicalComplex ColorCarrier ColorCarrier.RelativeDisks
  ColorCarrier.SingularCone SingularChainComparison SupportedSingular SingularSubdivision.Realization
open Function Set Filter Module Manifold Stress Incidence Incidence.OldRows ClosedIncidence
open ColorCarrier.SingularCone SingularSubdivision
open NormalHomologyCostalk LocalRelativeHomology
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

local notation "Pol" => (J → Old x →L[ℝ] Nrm x)
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε

variable (b : Module.Basis (Fin n) ℝ E₀)

variable (R : OldLine n → ℝ)
local notation "SphereFam" => EnergySphereProduct (V := EnergyColumnSpace (Nrm x)) R
local notation "Marks" => ProjectiveMark (E := Nrm x) z.oldRows
local notation "EnergyInc" => NonpolarIncidence (E := Nrm x) z.oldRows K Rows c R
local notation "SmallInc" => {y : EnergyInc // y.val.2.2=0}
local notation "Bad" => exceptionalOriginalSet D raw z m ρ sf θ d ds δ C code ε x s c R

local notation "IdP" => (ContinuousLinearMap.id ℝ Pol)

local notation "SmallBad" => ({a : SphereFam | (a.val,(0:Pol))∈Bad IdP})
local notation "LargeBad" => ({p : SphereFam×Pol | (p.1.val,p.2)∈Bad IdP})


local notation "SmallG" => prescribedSmallGood D raw z m ρ sf θ d ds δ C code ε x s c R
local notation "LargeG" => prescribedEnergyGood D raw z m ρ sf θ d ds δ C code ε x s c R IdP
local notation "ZeroG" => ({v : LargeG | v.val.2=0})

local notation "SmG" => ((Subtype.val : SmallBadᶜ → SphereFam) ⁻¹' SmallG)
local notation "LgG" => ((Subtype.val : LargeBadᶜ → SphereFam×Pol) ⁻¹' LargeG)
local notation "smallToBig" => deletedAmbientInclusion D raw z m ρ sf θ d ds δ C code ε x s c R
local notation "AtMark" => fullEnergyMarkedRoot D raw z m ρ sf θ d ds δ C code ε x s c
local notation "Compression" => fullEnergyCompression D raw z m ρ sf θ d ds δ C code ε x s c

local notation "BigJ" => ({y : EnergyInc | (y.val.2.1,y.val.2.2)∉Bad IdP})
local notation "SmallJ" => ({y : SmallInc | (y.val.val.2.1,y.val.val.2.2)∉Bad IdP})
local notation "BigΔ" => (LgGᶜ)
local notation "SmallΔ" => (SmGᶜ)

private theorem section_full (B : FourColumnFamily n (Nrm x)) (u : Pol) (μ : Marks) (Q : Old x) :
    sectionValue z.oldRows Rows c μ.val.1 B u Q =
      originalFourierResidual D raw z sf ds x (fun i => (energyColumnEquiv (V := Nrm x)).symm (B i)) μ.val.1 Q+
        angularPolynomialValue c u μ.val.1 Q := by
  let T i := (energyColumnEquiv (V := Nrm x)).symm (B i)
  have restore : (fun i => fourEnergyColumns (T i))=B := funext fun i => (energyColumnEquiv (V := Nrm x)).apply_symm_apply _
  have eq := original_sectionValue D raw z sf ds x c μ.val.1 T u Q
  rwa [restore] at eq

private theorem nonpolar_iff_root (p : LargeBadᶜ) (μ : Marks) :
    admissible z.oldRows K Rows c R (μ,p.val.1.val,p.val.2) ↔ AtMark p.val.1.val p.val.2 μ := by
  have rank := (not_exceptional_energy D raw z m ρ sf θ d ds δ C code ε x s c R p.val.1 p.val.2 p.property).1
  constructor
  · intro adm Q hQ
    rw [← section_full D raw z sf ds x c]
    exact adm.2 Q hQ
  · intro hit
    refine ⟨?_,?_⟩
    · intro i
      refine ⟨p.val.1.property i,?_⟩
      obtain ⟨⟨w,l⟩,eq⟩ := μ.property
      let T := (energyColumnEquiv (V := Nrm x)).symm (p.val.1.val i)
      have col : fourEnergyColumns T = p.val.1.val i := (energyColumnEquiv (V := Nrm x)).apply_symm_apply _
      have axis : μ.val.2.2 i = physicalAxis (l:Nrm x) (integerEnergyValue z.oldRows w i) :=
        congrArg (fun v : ProjectorData n (Nrm x) => v.2.2 i) eq.symm
      rw [axis]
      exact col ▸ nonpolar_of_rank (l:Nrm x) (left_ne_zero l) _ T (rank i)
    · intro Q hQ
      rw [section_full D raw z sf ds x c]
      exact hit Q hQ

private theorem in_discriminant_iff (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (p : LargeBadᶜ) :
    p∈BigΔ ↔ ∃ μ : Marks,AtMark p.val.1.val p.val.2 μ := by
  have rank := (not_exceptional_energy D raw z m ρ sf θ d ds δ C code ε x s c R p.val.1 p.val.2 p.property).1
  rw [fullEnergy_failure_iff D raw z m ρ sf θ d ds δ C code ε x s c basis]
  change ¬(allFourRankThree p.val.1.val ∧ ∀ ang,Surjective (Compression p.val.1.val p.val.2 ang)) ↔ _
  classical
  simp only [rank,true_and,not_forall]

/-- Closedness in the whole energy parameter space and compact projective
mark space, including on the deleted exceptional set. -/
theorem energyMarkGraph_closed
    (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (κ : ℝ) (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) :
    IsClosed {q : (SphereFam×Pol)×Marks | AtMark q.1.1.val q.1.2 q.2} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  rintro ⟨⟨a,u⟩,μ⟩ miss
  let e := energyProductHemisphere R hR a
  have zero : e 0=a := energyChart_center R hR a
  have here : a∈e.target := zero ▸ e.map_source (show (0:EnergyTangentProduct a.val)∈e.source from mem_univ _)
  have back : e.symm a=0 := by rw [←zero]; exact e.left_inv (mem_univ _)
  let pull (q : (SphereFam×Pol)×Marks) := ((e.symm q.1.1,q.1.2),q.2)
  have cp : ContinuousAt pull ((a,u),μ) :=
    (((e.symm.continuousAt here).comp (continuous_fst.comp continuous_fst).continuousAt).prodMk
      (continuous_snd.comp continuous_fst).continuousAt).prodMk continuous_snd.continuousAt
  have ce : pull ((a,u),μ)=((0,u),μ) := by simp only [pull,back]
  have closed := fullEnergyRootGraph_closed D raw z m ρ sf θ d ds δ C code ε x s c b R a basis metric κ frames hR hf hsol
  have notHit : ((0,u),μ)∉fullEnergyRootGraph D raw z m ρ sf θ d ds δ C code ε x s c R a := by
    simpa only [fullEnergyRootGraph,mem_setOf_eq,energyHemisphere_zero R hR] using miss
  have inv : Tendsto pull (𝓝 ((a,u),μ)) (𝓝 ((0,u),μ)) := ce ▸ cp.tendsto
  filter_upwards [inv (closed.isOpen_compl.mem_nhds notHit),
    (continuous_fst.comp continuous_fst).continuousAt (e.open_target.mem_nhds here)] with q hq chart
  have eq : energyHemisphereFamily R a.val (e.symm q.1.1)=q.1.1.val := congrArg Subtype.val (e.right_inv chart)
  change ¬ AtMark (energyHemisphereFamily R a.val (e.symm q.1.1)) q.1.2 q.2 at hq
  exact eq ▸ hq

private def discriminantMark (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (p : BigΔ) : Marks :=
  ((in_discriminant_iff D raw z m ρ sf θ d ds δ C code ε x s c R basis p.val).mp p.property).choose

private theorem mark_is_root (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (p : BigΔ) :
    AtMark p.val.val.1.val p.val.val.2 (discriminantMark D raw z m ρ sf θ d ds δ C code ε x s c R basis p) :=
  ((in_discriminant_iff D raw z m ρ sf θ d ds δ C code ε x s c R basis p.val).mp p.property).choose_spec

private theorem mark_unique (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) (p : BigΔ) (μ : Marks)
    (root : AtMark p.val.val.1.val p.val.val.2 μ) :
    μ=discriminantMark D raw z m ρ sf θ d ds δ C code ε x s c R basis p :=
  fullEnergy_root_singleton D raw z m ρ sf θ d ds δ C code ε x s c R p.val.val.1 basis p.val.val.2
    p.val.property _ (mark_is_root D raw z m ρ sf θ d ds δ C code ε x s c R basis p) μ root

private theorem mark_continuous (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x))
    (closed : IsClosed {q : (SphereFam×Pol)×Marks | AtMark q.1.1.val q.1.2 q.2}) :
    Continuous (discriminantMark D raw z m ρ sf θ d ds δ C code ε x s c R basis) := by
  let graph : Set (BigΔ × Marks) := {p | AtMark p.1.val.val.1.val p.1.val.val.2 p.2}
  have closedGraph : IsClosed graph := closed.preimage
    ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  rw [continuous_iff_isClosed]
  intro Z hZ
  have eq : discriminantMark D raw z m ρ sf θ d ds δ C code ε x s c R basis ⁻¹' Z =
      Prod.fst '' (graph ∩ Prod.snd ⁻¹' Z) := by
    ext p
    constructor
    · intro hp
      exact ⟨(p,_),⟨mark_is_root D raw z m ρ sf θ d ds δ C code ε x s c R basis p,hp⟩,rfl⟩
    · rintro ⟨⟨p',μ⟩,⟨hit,hz⟩,rfl⟩
      exact mark_unique D raw z m ρ sf θ d ds δ C code ε x s c R basis p' μ hit ▸ hz
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ (closedGraph.inter (hZ.preimage continuous_snd))

/-- The exceptional complement carries both discriminants as closed
subspaces. Their closedness uses compact projective marks on the
whole sphere product before passing to the retained parameters. -/
theorem retained_discriminants_closed
    (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (inj : Injective (mfderiv I₀ 𝓘(ℝ,Amb) f x)) (κ : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols) :
    IsClosed SmallΔ ∧ IsClosed BigΔ := by
  let basis := Module.finBasisOfFinrankEq ℝ (Nrm x)
    (referenceHorizontalNormal_finrank (I := I₀) f (by simp [CriticalEmbedding.E]) x inj)
  let graph : Set (LargeBadᶜ × Marks) := {p | AtMark p.1.val.1.val p.1.val.2 p.2}
  have closed : IsClosed graph :=
    (energyMarkGraph_closed D raw z m ρ sf θ d ds δ C code ε x s c b R metric κ frames hR hf hsol basis).preimage
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have eq : BigΔ=Prod.fst '' graph := by
    ext p
    rw [in_discriminant_iff D raw z m ρ sf θ d ds δ C code ε x s c R basis]
    constructor
    · rintro ⟨μ,root⟩
      exact ⟨(p,μ),root,rfl⟩
    · rintro ⟨⟨p,μ⟩,root,rfl⟩
      exact ⟨μ,root⟩
  have large : IsClosed BigΔ := eq.symm ▸ (isClosedMap_fst_of_compactSpace _ closed)
  exact ⟨large.preimage smallToBig.hom.continuous,large⟩

/-- The original projection identifies the retained nonpolar incidence
with the entire discriminant, using the same energy and polynomial. -/
def retainedEnergyDiscriminantEquiv
    (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (κ : ℝ) (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) : BigJ ≃ₜ BigΔ := by
  let pr (p : BigJ) : LargeBadᶜ := ⟨incidenceEnergyParameter D raw z m ρ sf θ d ds δ C code ε x s c R p.val,p.property⟩
  have cpr : Continuous pr := ((incidenceEnergyParameter_continuous D raw z m ρ sf θ d ds δ C code ε x s c R).comp
    continuous_subtype_val).subtype_mk _
  let forward (p : BigJ) : BigΔ := ⟨pr p,(in_discriminant_iff D raw z m ρ sf θ d ds δ C code ε x s c R basis _).mpr
    ⟨p.val.val.1,(nonpolar_iff_root D raw z m ρ sf θ d ds δ C code ε x s c R _ _).mp p.val.property⟩⟩
  let μ := discriminantMark D raw z m ρ sf θ d ds δ C code ε x s c R basis
  have mu := mark_is_root D raw z m ρ sf θ d ds δ C code ε x s c R basis
  let back (p : BigΔ) : BigJ :=
    ⟨⟨(μ p,p.val.val.1.val,p.val.val.2),(nonpolar_iff_root D raw z m ρ sf θ d ds δ C code ε x s c R _ _).mpr (mu p)⟩,p.val.property⟩
  have cm := mark_continuous D raw z m ρ sf θ d ds δ C code ε x s c R basis
    (energyMarkGraph_closed D raw z m ρ sf θ d ds δ C code ε x s c b R metric κ frames hR hf hsol basis)
  refine ⟨⟨forward,back,?_,?_⟩,cpr.subtype_mk _,?_⟩
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext _ rfl
    exact (mark_unique D raw z m ρ sf θ d ds δ C code ε x s c R basis (forward p) p.val.val.1
      ((nonpolar_iff_root D raw z m ρ sf θ d ds δ C code ε x s c R _ _).mp p.val.property)).symm
  · intro p
    rfl
  · let cp : Continuous (fun p : BigΔ => p.val.val) := continuous_subtype_val.comp continuous_subtype_val
    exact ((cm.prodMk ((continuous_subtype_val.comp (continuous_fst.comp cp)).prodMk
      (continuous_snd.comp cp))).subtype_mk _).subtype_mk _

/-- The same retained mark with its zero-polynomial constraint forgotten. -/
def retainedIncidenceInclusion (p : SmallJ) : BigJ := ⟨p.val.val,p.property⟩

/-- Inclusion on the actual discriminants. -/
def retainedDiscriminantInclusion (p : SmallΔ) : BigΔ := ⟨smallToBig p.val,p.property⟩

private def smallJReorder : SmallJ ≃ₜ {y : BigJ // y.val.val.2.2=0} where
  toFun p := ⟨⟨p.val.val,p.property⟩,p.val.property⟩
  invFun p := ⟨⟨p.val.val,p.property⟩,p.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

private def smallΔReorder : SmallΔ ≃ₜ {p : BigΔ // p.val.val.2=0} where
  toFun p := ⟨retainedDiscriminantInclusion D raw z m ρ sf θ d ds δ C code ε x s c R p,rfl⟩
  invFun p := by
    have keep := p.val.val.property
    have miss := p.val.property
    change (p.val.val.val.1.val,p.val.val.val.2)∉Bad IdP at keep
    change p.val.val.val∉LargeG at miss
    have eq : (p.val.val.val.1,(0:Pol))=p.val.val.val := Prod.ext rfl p.property.symm
    refine ⟨⟨p.val.val.val.1,?_⟩,?_⟩
    · rw [p.property] at keep
      exact keep
    · exact fun hg => miss (eq ▸ (show (p.val.val.val.1,(0:Pol))∈LargeG from hg))
  left_inv _ := rfl
  right_inv p := Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl p.property.symm)))
  continuous_toFun := ((((continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const).subtype_mk _).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_fst.comp (continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _).subtype_mk _

private def restrictHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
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
    (metric : ContMDiffRiemannianMetric I₀ ∞ E₀ (TangentSpace I₀ : M → Type _))
    (κ : ℝ) (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (hR : ∀ i,0<R i) (hf : ∀ i,ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsol : ContMDiff I₀ 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ Sols)
    (basis : Module.Basis (Fin (n-1)) ℝ (Nrm x)) :
    ∃ (e : SmallJ ≃ₜ SmallΔ) (f : BigJ ≃ₜ BigΔ),
      (∀ y,(f y).val.val=incidenceEnergyParameter D raw z m ρ sf θ d ds δ C code ε x s c R y.val) ∧
      (∀ y,(e y).val.val.val=y.val.val.val.2.1) ∧
      ∀ y,f (retainedIncidenceInclusion D raw z m ρ sf θ d ds δ C code ε x s c R y)=
        retainedDiscriminantInclusion D raw z m ρ sf θ d ds δ C code ε x s c R (e y) := by
  let f := retainedEnergyDiscriminantEquiv D raw z m ρ sf θ d ds δ C code ε x s c b R
    metric κ frames hR hf hsol basis
  let f₀ := restrictHomeomorph f {y : BigJ | y.val.val.2.2=0} {p : BigΔ | p.val.val.2=0} (fun _ => Iff.rfl)
  let e := ((smallJReorder D raw z m ρ sf θ d ds δ C code ε x s c R).trans f₀).trans
    (smallΔReorder D raw z m ρ sf θ d ds δ C code ε x s c R).symm
  refine ⟨e,f,fun _ => rfl,fun _ => rfl,?_⟩
  intro y
  exact Subtype.ext (Subtype.ext (Prod.ext rfl y.val.property))

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
