import CriticalEmbedding.Coefficients.NativePhysicalKernelCharts
import CriticalEmbedding.Coefficients.NativeMaterialMarkSections
import CriticalEmbedding.Stress.ReferenceNormalSprayPhysicalElection

/-! # Countable moving kernel charts on the original material slab

The phase and pulse charts belong to the same physical raw ball. Their
kernel coordinate represents the original Fourier kernel, and the other
coordinate is the projected angular velocity of each original label.
The Euclidean raw chart retains both readings and their joint submersion
for the marked cubic and Schur incidence theorems. -/

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private theorem mapKernelOfCompression {A B C : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] (e : A ≃ₗ[ℝ] B)
    (L : A →ₗ[ℝ] C) (R : B →ₗ[ℝ] C) (read : ∀ w, L w = R (e w)) :
    L.ker.map e.toLinearMap = R.ker := by
  ext t
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (read w).symm.trans hw
  · intro ht
    refine ⟨e.symm t,?_,e.apply_symm_apply t⟩
    change L (e.symm t) = 0
    rw [read,e.apply_symm_apply]
    exact ht

private theorem rawParameterSubmersion {A B X V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : A ≃L[ℝ] B) (U : Set (B × X)) (F : B × X → V)
    (opened : IsOpen U) (smooth : ContDiffOn ℝ ∞ F U)
    (subm : ∀ p ∈ U,
      let G := fun q => F (q,p.2)
      HasFDerivAt G (fderiv ℝ G p.1) p.1 ∧ Surjective (fderiv ℝ G p.1)) :
    let pick : A × X → B × X := fun p => (e p.1,p.2)
    IsOpen (pick ⁻¹' U) ∧ ContDiffOn ℝ ∞ (F ∘ pick) (pick ⁻¹' U) ∧
      ∀ p ∈ pick ⁻¹' U, Surjective (fderiv ℝ (fun q => F (e q,p.2)) p.1) := by
  intro pick
  have sm : ContDiff ℝ ∞ pick := (e.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨opened.preimage sm.continuous,smooth.comp sm.contDiffOn (fun _ h => h),?_⟩
  intro p hp
  have native := subm (pick p) hp
  let G := fun q : B => F (q,p.2)
  change Surjective (fderiv ℝ (G ∘ e) p.1)
  have hd : fderiv ℝ (G ∘ e) p.1 = (fderiv ℝ G (e p.1)).comp e.toContinuousLinearMap :=
    (native.1.comp p.1 e.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [hd]
  exact native.2.comp e.surjective

private theorem columnRank {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : X →L[ℝ] V) (N : Submodule ℝ V) (mem : ∀ x,A x∈N) :
    Module.finrank ℝ A.toLinearMap.range=Module.finrank ℝ (A.codRestrict N mem).toLinearMap.range := by
  have eq : A.toLinearMap=N.subtype.comp (A.codRestrict N mem).toLinearMap := rfl
  rw [eq,LinearMap.range_comp,Submodule.finrank_map_subtype_eq]

private theorem coverAfterMap {I X Y Z : Type*} (f : Y → Z) (onto : Surjective f)
    (U : I → Set X) (μ : I → X → Y) (cover : ∀ y,∃ i,∃ x∈U i,μ i x=y) :
    ∀ z,∃ i,∃ x∈U i,f (μ i x)=z := by
  intro z
  obtain ⟨y,hy⟩ := onto z
  obtain ⟨i,x,hx,h⟩ := cover y
  exact ⟨i,x,hx,(congrArg f h).trans hy⟩

private theorem collectPatches {I : Type} {Y X P : Type*}
    (index : Countable I) (domain : P → Set Y) (support : P → Set X)
    (U : I → Set X) (patch : I → Set Y) {V : Set X} {W : Set Y}
    (cover : (⋃ i,patch i)=W) (inside : ∀ i,U i⊆V)
    (make : ∀ i,∃ p,domain p=patch i ∧ support p=U i) :
    ∃ (L : Type) (_ : Countable L) (chart : L → P),
      (⋃ i,domain (chart i))=W ∧ ∀ i,support (chart i)⊆V := by
  choose saved src supp using make
  refine ⟨I,index,saved,?_,?_⟩
  · simpa only [src] using cover
  · intro i
    rw [supp]
    exact inside i

private theorem mapThroughCoordinates {X V W : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : X ≃ₗ[ℝ] V) (f : V ≃ₗ[ℝ] W)
    {A : Submodule ℝ X} {B : Submodule ℝ V} {C : Submodule ℝ W}
    (first : A.map e.toLinearMap=B) (second : B.map f.toLinearMap=C) :
    A.map (e.trans f).toLinearMap=C := by
  rw [← second, ← first]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨e x,⟨x,hx,rfl⟩,rfl⟩
  · rintro ⟨v,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,rfl⟩

private theorem pushOntoAlong {X Y Z : Type*} (e : X → Y) (F : X → Z) (G : Y → Z)
    (onto : Surjective F) (read : ∀ x,F x=G (e x)) : Surjective G := by
  intro z
  obtain ⟨x,hx⟩ := onto z
  exact ⟨e x,(read x).symm.trans hx⟩

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "SF" => SymmetricSquare Model
local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

private def liftedPulse (t : ℝ) : Pulse := ⟨(1+Real.sin t)/2,by constructor <;> linarith [Real.neg_one_le_sin t,Real.sin_le_one t]⟩

private def materialChartMark (b : ((M×Angles)×M)) (x : ChartSpace) : UnitMark :=
    (((chartAt Model b.1.1).symm x.1,liftedPulse x.2.1),(chartAt (Fin (n/20) → EuclideanSpace ℝ (Fin 1)) b.1.2).symm x.2.2)

private def materialChartBase (b : ((M×Angles)×M)) : Set ChartSpace :=
    (chartAt Model b.1.1).target ×ˢ (univ ×ˢ (chartAt (Fin (n/20) → EuclideanSpace ℝ (Fin 1)) b.1.2).target)

private def materialChartDomain (b : ((M×Angles)×M)) : Set ChartSpace := materialChartBase (n := n) b ∩
      (fun x => (materialChartMark (n := n) b x).1.1) ⁻¹' (trivializationAt SF (fun x : M => Old x) b.2).baseSet

private theorem materialChartControl (c : (M×Angles)×M) :
    IsOpen (materialChartDomain (n := n) c) ∧ ContMDiffOn 𝓘(ℝ,ChartSpace) MarkModel ∞
      (materialChartMark (n := n) c) (materialChartDomain (n := n) c) := by
  have timeSm : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 1) ∞ liftedPulse := by
    have sm : ContDiff ℝ ∞ (fun t : ℝ => (1+Real.sin t)/2) := by fun_prop
    exact contMDiff_iff_comp_subtypeVal_Icc.mpr
      ⟨sm.continuous.subtype_mk (fun t => (liftedPulse t).property),sm.contMDiff⟩
  let TI := 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
  letI : IsManifold (𝓡 1) ∞ Real.Angle := NewBatch05.realAngle_isManifold ∞
  letI : IsManifold TI ∞ Angles := free_finite_product_isManifold
    (fun _ : Fin (n/20) => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin (n/20) => Real.Angle) ∞
  have hm : ContMDiffOn 𝓘(ℝ,ChartSpace) IM ∞ (fun x : ChartSpace => (materialChartMark (n := n) c x).1.1) (materialChartBase (n := n) c) :=
    (contMDiffOn_chart_symm (I := IM) (x := c.1.1)).comp contDiff_fst.contDiffOn.contMDiffOn (fun _ h => h.1)
  have ht : ContMDiffOn 𝓘(ℝ,ChartSpace) (𝓡∂ 1) ∞ (fun x : ChartSpace => (materialChartMark (n := n) c x).1.2) (materialChartBase (n := n) c) :=
    timeSm.comp_contMDiffOn (contDiff_fst.comp contDiff_snd).contDiffOn.contMDiffOn
  have ha : ContMDiffOn 𝓘(ℝ,ChartSpace) TI ∞ (fun x : ChartSpace => (materialChartMark (n := n) c x).2) (materialChartBase (n := n) c) :=
    (contMDiffOn_chart_symm (I := TI) (x := c.1.2)).comp
      (contDiff_snd.comp contDiff_snd).contDiffOn.contMDiffOn (fun _ h => h.2.2)
  have op : IsOpen (materialChartBase (n := n) c) := (chartAt Model c.1.1).open_target.prod
    (isOpen_univ.prod (chartAt (Fin (n/20) → EuclideanSpace ℝ (Fin 1)) c.1.2).open_target)
  exact ⟨hm.continuousOn.isOpen_inter_preimage op (trivializationAt SF (fun x : M => Old x) c.2).open_baseSet,
    ((hm.prodMk ht).prodMk ha).mono inter_subset_left⟩

private theorem localSectionAtMaterialMark (c : (M×Angles)×M)
    (x : ChartSpace) (hx : x ∈ materialChartDomain (n := n) c) :
    LocalMarkSectionAt (materialChartMark (n := n) c) x :=
  inverse_charts_pulse_section (chartAt Model c.1.1)
    (chartAt (Fin (n/20) → EuclideanSpace ℝ (Fin 1)) c.1.2) x hx.1.1 hx.1.2.2

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε':max => UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) b «D» raw z sf ds seed m ρ θ d δ C ε'

open CategoryTheory
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

open MeasureTheory

local notation "Time" ord:arg y:arg =>
  ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd (y : UnitSlow)))) : M×ℝ)
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))

/-- The original coefficient field is defined at the actual pulse time.
Repeated preimages of a pulse endpoint evaluate at the same table. -/
def materialSpray (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) (q : Raw) (y : Slo) (i : Label) :=
    referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : Slo → M)
      (fun l (s : Slo) => radius (ℓ l) (s.1,s.2.val)) (fun _ _ => (1:ℝ))
      (fun l (s : Slo) => energyColumnOperator (B (s.1,s.2.val) (ℓ l))) q y i

local notation "Ωold" => materialSpray (f := f)

theorem materialSpray_pullback (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (q : Raw) (y : UnitSlow) (i : Label) :
    Ωold radius B q (spraySlow ord y) i = (Ωat B radius ord) q y i := rfl

def materialVelocity (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (q : Raw) (k : Marks) (l : OldLine n) : Amb :=
  Ωold radius B q (k.1,k.2.2) ((sprayLabel n).symm l)
    (accelerationEnergyCoordinates (fourHarmonicVelocity (markedIntegerAngle (z.oldRows l) k.2.1)))

def materialCompression (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) (q : Raw) (k : Marks) :
    (Hold k).ker →L[ℝ] Nrm k.1 :=
  wk (fun i => columnCoordinates (Ωold radius B q (k.1,k.2.2) ((sprayLabel n).symm i))) k

local notation "Vel" => materialVelocity z (f := f)
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))

def materialGraphRead (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (μ : ChartSpace → UnitMark) (center : Raw × ChartSpace) (W : Submodule ℝ StressModel)
    (op : Raw × ChartSpace → W →L[ℝ] Nrm (μ center.2).1.1) (epi : Surjective (op center))
    (p : Raw × ChartSpace) :=
  (supportedRankKernelGraph (op center) epi (op p),fun i : Label =>
    (Nrm (μ center.2).1.1).orthogonalProjectionOnto
      (Vel radius B p.1 (sprayMark ord (μ p.2)) (ℓ i)))

local notation "Graph" => materialGraphRead z (f := f)

section ChartConditions

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private abbrev invertibleChartBlock (A : X →L[ℝ] Y) (hA : Surjective A) (T : X →L[ℝ] Y) : Prop :=
  (supportedKernelRightBlock (supportedRankKernelChartOperator A hA T)).IsInvertible

private abbrev chartKernelImage {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (A : X →L[ℝ] Y) (hA : Surjective A) (T : X →L[ℝ] Y)
    (e : X ≃ₗ[ℝ] Z) (K : Submodule ℝ Z) : Prop :=
  (supportedKernelParametrization A hA T).range.map e.toLinearMap = K

private abbrev chartGraphDimension (A : X →L[ℝ] Y) : ℕ :=
  Module.finrank ℝ (A.ker →L[ℝ] A.kerᗮ)

private abbrev smoothChartRead {A V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : A → V) (U : Set A) : Prop := ContDiffOn ℝ ∞ F U

private abbrev chartReadSubmersion {A T V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : A × T → V) (U : Set (A × T)) : Prop :=
  ∀ p∈U,
    let sliceRead := fun q => F (q,p.2)
    HasFDerivAt sliceRead (fderiv ℝ sliceRead p.1) p.1 ∧ Surjective (fderiv ℝ sliceRead p.1)

private abbrev chartSourceSpace {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Submodule ℝ V} (_ : I → W →L[ℝ] V) := W

private abbrev chartFunction {A V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : A → V} {U : Set A} (_ : ContDiffOn ℝ ∞ F U) := F

/-- Repackage the chart test before specializing either space to a physical fiber.
The nonlinear invertibility condition is only inspected at the abstract operator. -/
private theorem usePatchConditions {I : Type*} [NormedAddCommGroup I] [NormedSpace ℝ I]
    {T : I → X →L[ℝ] Y} {U V : Set I} {c : I} {onto : Surjective (T c)}
    {A₅ A₆ A₇ P : Prop}
    (h : ContDiffOn ℝ ∞ T U ∧ IsOpen V ∧ c ∈ V ∧
      (∀ p ∈ V, (supportedKernelRightBlock (supportedRankKernelChartOperator (T c) onto (T p))).IsInvertible) ∧
      A₅ ∧ A₆ ∧ A₇)
    (make : ContDiffOn ℝ ∞ T U → IsOpen V → c ∈ V →
      (∀ p ∈ V, invertibleChartBlock (T c) onto (T p)) → A₅ → A₆ → A₇ → P) : P :=
  make h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2

private theorem transportReadCondition {α : Type*} {x y : α} (e : x = y)
    (P : α → Prop) (h : P y) : P x := e.symm ▸ h

end ChartConditions

set_option maxHeartbeats 580000 in
/-- One actual moving chart. Its transported kernel is the original residual
kernel. Both the normalized and original pulse values may lie at endpoints. -/
structure MaterialKernelPatch (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (μ : ChartSpace → UnitMark) where
  domain : Submodule ℝ StressModel
  center : Raw × ChartSpace
  support : Set ChartSpace
  source : Set (Raw × ChartSpace)
  mem_source : center∈source
  open_source : IsOpen source
  open_support : IsOpen support
  within_support : ∀ p∈source,p.2∈support
  anchor : M
  anchor_model : SF ≃L[ℝ] StressModel
  anchor_mem : ∀ x∈support,(μ x).1.1∈(trivializationAt SF (fun y : M => Old y) anchor).baseSet
  mark_smooth : ContMDiffOn 𝓘(ℝ,ChartSpace) MarkModel ∞ μ support
  mark_section : ∀ x∈support,LocalMarkSectionAt μ x
  ambient : (x : ChartSpace) → x∈support → Old (μ x).1.1 ≃L[ℝ] StressModel
  ambient_eq : ∀ x (hx : x∈support) Q,ambient x hx Q=anchor_model
    ((trivializationAt SF (fun y : M => Old y) anchor).continuousLinearEquivAt ℝ (μ x).1.1 (anchor_mem x hx) Q)
  inclusion : ChartSpace → domain →L[ℝ] StressModel
  inclusion_smooth : ContDiffOn ℝ ∞ inclusion support
  heldCoord : (x : ChartSpace) → x∈support → domain ≃ₗ[ℝ] Pressed ord (μ x)
  inclusion_eq : ∀ x (hx : x∈support) w,ambient x hx (heldCoord x hx w).val=inclusion x w
  compression : Raw × ChartSpace → domain →L[ℝ] Nrm (μ center.2).1.1
  center_onto : Surjective (compression center)
  compression_smooth : ContDiffOn ℝ ∞ compression (univ ×ˢ support)
  pivot : ∀ p∈source, invertibleChartBlock (compression center) center_onto (compression p)
  kernel_eq : ∀ p (hp : p∈source), chartKernelImage (compression center) center_onto
    (compression p) (heldCoord p.2 (within_support p hp)) (MC radius B p.1 (sprayMark ord (μ p.2))).ker
  dim : chartGraphDimension (compression center) = n*(n-1)
  smooth : smoothChartRead (Graph ord radius B μ center domain compression center_onto) source
  submersive : chartReadSubmersion (Graph ord radius B μ center domain compression center_onto) source

local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

-- Checking the physical witnesses against a constructor literal repeatedly
-- unfolds the operator in the proof fields. Construct once with variables.
set_option maxHeartbeats 700000 in
private theorem assembleKernelPatch (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (μ : ChartSpace → UnitMark)
    (domain : Submodule ℝ StressModel)
    (center : Raw × ChartSpace)
    (support : Set ChartSpace)
    (source : Set (Raw × ChartSpace))
    (mem_source : center∈source)
    (open_source : IsOpen source)
    (open_support : IsOpen support)
    (within_support : ∀ p∈source,p.2∈support)
    (anchor : M)
    (anchor_model : SF ≃L[ℝ] StressModel)
    (anchor_mem : ∀ x∈support,(μ x).1.1∈(trivializationAt SF (fun y : M => Old y) anchor).baseSet)
    (mark_smooth : ContMDiffOn 𝓘(ℝ,ChartSpace) MarkModel ∞ μ support)
    (mark_section : ∀ x∈support,LocalMarkSectionAt μ x)
    (ambient : (x : ChartSpace) → x∈support → Old (μ x).1.1 ≃L[ℝ] StressModel)
    (ambient_eq : ∀ x (hx : x∈support) Q,ambient x hx Q=anchor_model
      ((trivializationAt SF (fun y : M => Old y) anchor).continuousLinearEquivAt ℝ (μ x).1.1 (anchor_mem x hx) Q))
    (inclusion : ChartSpace → domain →L[ℝ] StressModel)
    (inclusion_smooth : ContDiffOn ℝ ∞ inclusion support)
    (heldCoord : (x : ChartSpace) → x∈support → domain ≃ₗ[ℝ] Pressed ord (μ x))
    (inclusion_eq : ∀ x (hx : x∈support) w,ambient x hx (heldCoord x hx w).val=inclusion x w)
    (compression : Raw × ChartSpace → domain →L[ℝ] Nrm (μ center.2).1.1)
    (center_onto : Surjective (compression center))
    (compression_smooth : ContDiffOn ℝ ∞ compression (univ ×ˢ support))
    (pivot : ∀ p∈source, invertibleChartBlock (compression center) center_onto (compression p))
    (kernel_eq : ∀ p (hp : p∈source), chartKernelImage (compression center) center_onto
      (compression p) (heldCoord p.2 (within_support p hp)) (MC radius B p.1 (sprayMark ord (μ p.2))).ker)
    (dim : chartGraphDimension (compression center) = n*(n-1))
    (smooth : smoothChartRead (Graph ord radius B μ center domain compression center_onto) source)
    (submersive : chartReadSubmersion (Graph ord radius B μ center domain compression center_onto) source)
    : ∃ P : Patch ord radius B μ, P.source = source ∧ P.support = support := by
  exact ⟨{
    domain := domain
    center := center
    support := support
    source := source
    mem_source := mem_source
    open_source := open_source
    open_support := open_support
    within_support := within_support
    anchor := anchor
    anchor_model := anchor_model
    anchor_mem := anchor_mem
    mark_smooth := mark_smooth
    mark_section := mark_section
    ambient := ambient
    ambient_eq := ambient_eq
    inclusion := inclusion
    inclusion_smooth := inclusion_smooth
    heldCoord := heldCoord
    inclusion_eq := inclusion_eq
    compression := compression
    center_onto := center_onto
    compression_smooth := compression_smooth
    pivot := pivot
    kernel_eq := kernel_eq
    dim := dim
    smooth := smooth
    submersive := submersive
  }, rfl, rfl⟩

private def angleRow (v : UnitMark) (i : Label) := markedIntegerAngle (z.oldRows (ℓ i)) v.2
private def phaseZero (_ : Label) (a : Real.Angle) := accelerationEnergyCoordinates (fourHarmonicColumn a)
private def phaseOne (_ : Label) (a : Real.Angle) := accelerationEnergyCoordinates (fourHarmonicVelocity a)

-- Keep the graph fixed while changing the velocity before projection.
private theorem pairProjectedRead {I L X Y Z : Type*} (graph : I → X) (proj : Y → Z)
    (u v : I → L → Y) (eq : ∀ p i, u p i = v p i) :
    (fun p => (graph p, fun i => proj (u p i))) = (fun p => (graph p, fun i => proj (v p i))) :=
  congrArg (fun a : I → L → Y => fun p => (graph p, fun i => proj (a p i)))
    (funext fun p => funext (eq p))

private theorem materialVelocity_pullback (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (q : Raw) (v : UnitMark) (i : Label) :
    Vel radius B q (sprayMark ord v) (ℓ i) =
      (Ωat B radius ord) q v.1 i (phaseOne i (angleRow z v i)) := by
  simp only [materialVelocity,Equiv.symm_apply_apply] <;> rfl

private theorem graphRead_pullback (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ)
    (B : M×ℝ → Arr) (μ : ChartSpace → UnitMark) (center : Raw × ChartSpace)
    (W : Submodule ℝ StressModel) (op : Raw × ChartSpace → W →L[ℝ] Nrm (μ center.2).1.1)
    (epi : Surjective (op center)) :
    Graph ord radius B μ center W op epi = fun p =>
      (supportedRankKernelGraph (op center) epi (op p),fun i : Label =>
        (Nrm (μ center.2).1.1).orthogonalProjectionOnto
          ((Ωat B radius ord) p.1 (μ p.2).1 i (phaseOne i (angleRow z (μ p.2) i)))) :=
  pairProjectedRead (fun p => supportedRankKernelGraph (op center) epi (op p))
    (fun w : Amb => (Nrm (μ center.2).1.1).orthogonalProjectionOnto w)
    (fun p i => Vel radius B p.1 (sprayMark ord (μ p.2)) (ℓ i))
    (fun p i => (Ωat B radius ord) p.1 (μ p.2).1 i (phaseOne i (angleRow z (μ p.2) i)))
    (fun p => materialVelocity_pullback z (f := f) ord radius B p.1 (μ p.2))

private def originalHeldEquiv (ord : lo≤hi) (v : UnitMark) :
    (Held ord v).ker ≃ₗ[ℝ] Pressed ord v :=
  LinearEquiv.ofEq _ _ (sprayHeld_ker «D» raw z m ρ θ d ds ε δ C code ord v)

local notation "castHeld" => originalHeldEquiv «D» raw z m ρ θ d ds ε δ C code

private theorem materialCompressionRead (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (norm : ∀ q y i t,(Ωat B radius ord) q y i t∈Nrm y.1) (q : Raw) (v : UnitMark) (w : (Held ord v).ker) :
    let familyAt := fun (y : UnitSlow) i => (((Ωat B radius ord) q y i).codRestrict (Nrm y.1) (norm q y i)).toLinearMap
    let H := fun (u : UnitMark) => (Held ord u).toLinearMap
    let row := fun (u : UnitMark) i => (Row u i).toLinearMap
    Stress.Phase1.compression («V» := fun y : UnitSlow => Old y.1) (E := fun y : UnitSlow => Nrm y.1)
      Prod.fst H row familyAt (angleRow z) (phaseZero (n := n)) v w =
        MC radius B q (sprayMark ord v) (castHeld ord v w) := by
  intro A H row
  let T := Stress.Phase1.compression («V» := fun y : UnitSlow => Old y.1) (E := fun y : UnitSlow => Nrm y.1)
    Prod.fst H row A (angleRow z) (phaseZero (n := n)) v
  change T w=_
  rw [show T w=∑ i : Label,row v i w.val • A v.1 i (phaseZero i (angleRow z v i)) from
    Stress.Phase1.compression_apply _ _ _ _ _ _ _ _]
  have h := spray_compression_eq (f := f) «D» raw z m ρ sf θ d ds ε δ C code
    ord v ((Ωat B radius ord) q v.1) (norm q v.1) w
  simp only [Finset.sum_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply] at h
  exact h

/-- The signed kernel used by the physical atlas transports to the original
material weak kernel at the very same raw coefficient table. -/
theorem material_signed_kernel (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (norm : ∀ q y i t,(Ωat B radius ord) q y i t∈Nrm y.1) (q : Raw) (v : UnitMark) :
    let familyAt := fun (y : UnitSlow) i => (((Ωat B radius ord) q y i).codRestrict (Nrm y.1) (norm q y i)).toLinearMap
    let H := fun (u : UnitMark) => (Held ord u).toLinearMap
    let row := fun (u : UnitMark) i => (Row u i).toLinearMap
    (Stress.Phase1.signedKernel («V» := fun y : UnitSlow => Old y.1) (E := fun y : UnitSlow => Nrm y.1)
      Prod.fst H row familyAt (angleRow z) (phaseZero (n := n)) v).map (castHeld ord v).toLinearMap =
        (MC radius B q (sprayMark ord v)).ker := by
  intro A H row
  let T := Stress.Phase1.compression («V» := fun y : UnitSlow => Old y.1) (E := fun y : UnitSlow => Nrm y.1)
    Prod.fst H row A (angleRow z) (phaseZero (n := n)) v
  exact mapKernelOfCompression (castHeld ord v) T (MC radius B q (sprayMark ord v)).toLinearMap
    (materialCompressionRead «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B norm q v)

/-- A common ball and a finite material atlas with countably many kernel
patches per chart. Both original and normalized mark spaces are covered. -/
def NativeMovingKernelAtlas (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) : Prop :=
  ∃ a : ℝ,0<a ∧
    (∀ q∈Metric.ball (0:Raw) a,∀ k : Marks,
      (∀ i,3≤Module.finrank ℝ (Ωold radius B q (k.1,k.2.2) i).toLinearMap.range) ∧
      Surjective (MC radius B q k)) ∧
    ∃ atlas : Finset ((M×Angles)×M),∃ (U : (↥atlas) → Set ChartSpace)
    (μ : (↥atlas) → ChartSpace → UnitMark),
    (∀ b : ↥atlas,IsOpen (U b) ∧ ContMDiffOn 𝓘(ℝ,ChartSpace) MarkModel ∞ (μ b) (U b)) ∧
    (∀ v : UnitMark,∃ b : ↥atlas,∃ x∈U b,μ b x=v) ∧
    (∀ k : Marks,∃ b : ↥atlas,∃ x∈U b,sprayMark ord (μ b x)=k) ∧
    ∀ b : ↥atlas,∃ (L : Type) (_ : Countable L) (charts : L → Patch ord radius B (μ b)),
      (⋃ i,(charts i).source)=Metric.ball (0:Raw) a ×ˢ U b ∧ ∀ i,(charts i).support ⊆ U b

set_option maxHeartbeats 1600000 in
/-- Construct the finite atlas from the elected original field. This uses the
physical mark theorem on the closed slab. Its countable charts retain the
change of coordinates into the moving material held kernel. -/
theorem moving_atlas_of_elected_field (ord : lo≤hi) (hn : 2≤n)
    (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) (V : Set (M×ℝ))
    (slab : (univ:Set M) ×ˢ Icc lo hi ⊆ V) (smooth : ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V)
    (normal : ∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y)
    (rank : ∀ y : Slo,allFourRankThree (B (y.1,y.2.val)))
    (epi : ∀ k : Marks,Surjective (wk (B (k.1,k.2.2.val)) k))
    (hR : ∀ i (y : Slo),0<radius i (y.1,y.2.val)) (rad : ∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ Sol)
    (hheld : ∀ k : Marks,Surjective (Hold k)) {κ : ℝ} (hκ : 0<κ)
    (floor : OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε κ) :
    NativeMovingKernelAtlas «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B := by
  let A := Coeffs B ord
  let r := Rads radius ord
  have inV (y : UnitSlow) : Time ord y∈V := slab ⟨mem_univ _,(sprayPulse lo hi ord y.2).property⟩
  have hB : ContMDiff UnitModel 𝓘(ℝ,Arr) ∞ (fun y : UnitSlow => B (Time ord y)) :=
    smooth.comp_contMDiff (spraySlow_smooth (M := M) ord) inV
  have hA (i) : ContMDiff UnitModel 𝓘(ℝ,FourEnergy →L[ℝ] Amb) ∞ (A i) :=
    (energyColumnOperator (V := Amb)).contDiff.contMDiff.comp ((contMDiff_pi_module_iff.mp hB) (ℓ i))
  have hN (y : UnitSlow) (i : Label) (t : FourEnergy) : A i y t∈Nrm y.1 :=
    (normal _ (inV y) _).1 t
  have hE (y : UnitSlow) (i : Label) : seedColumnEnergy (A i y)=r i y ^ 2 := by
    have eq := energyColumn_norm_sq ((A i y).toLinearMap)
    change ‖columnCoordinates (A i y)‖^2=seedColumnEnergy (A i y) at eq
    rw [show columnCoordinates (A i y)=B (Time ord y) (ℓ i) from coordinates_operator _,(normal _ (inV y) _).2] at eq
    exact eq.symm
  have hRank (v : UnitMark) (i : Label) :
      3≤Module.finrank ℝ ((A i v.1).codRestrict (Nrm v.1.1) (hN v.1 i)).toLinearMap.range := by
    rw [←columnRank (A i v.1) (Nrm v.1.1) (hN v.1 i)]
    exact rank (spraySlow ord v.1) (ℓ i)
  have hC (v : UnitMark) : Surjective ((∑ i : Label,((Row v i).comp (Held ord v).ker.subtypeL).smulRight
      ((A i v.1).codRestrict (Nrm v.1.1) (hN v.1 i) (sprayTwoReads z v i 0))) :
        (Held ord v).ker →L[ℝ] Nrm v.1.1) := by
    as_aux_lemma =>
      have transfer := (spray_compression_surjective_iff (f := f) «D» raw z m ρ sf θ d ds ε δ C code
        ord v (fun i => A i v.1) (hN v.1)).mpr
      have old : (fun l => columnCoordinates (A ((sprayLabel n).symm l) v.1))=B (Time ord v.1) := by
        funext l
        simp only [A,Equiv.apply_symm_apply,coordinates_operator]
      have seedOnto : Surjective (wk (fun l => columnCoordinates (A ((sprayLabel n).symm l) v.1))
          (sprayMark ord v)) := by
        rw [old]
        exact epi (sprayMark ord v)
      simpa only [Surjective, Finset.sum_apply, ContinuousLinearMap.sum_apply] using transfer seedOnto
  obtain ⟨hs,hr⟩ := spray_physical_rows_smooth «D» raw z m ρ sf θ d ds ε δ C code ord hf hflag hsite hinner hsol
  have result := referenceNormalSprayGlobalFamily_physical_bad_projection_null_and_election
    (n := n) (M := M) hn (n/20) f href imm r (fun _ _ => (1:ℝ)) A
    (fun i y => hR (ℓ i) (spraySlow ord y)) (fun i => (rad (ℓ i)).comp (spraySlow_smooth (M := M) ord))
    (fun _ => contMDiff_const) hA hN hE (angleRow z) (phaseZero (n := n)) (phaseOne (n := n))
    (fun i => sprayTwoReads_smooth z i 0) (fun i => sprayTwoReads_smooth z i 1) (sprayTwoReads_independent z)
    (fun _ _ => rfl) hRank (Held ord) Row hs hr (sprayHeld_surjective «D» raw z m ρ θ d ds ε δ C code ord hheld)
    (fun v => spray_held_kernel_detects «D» raw z m ρ sf θ d ds ε δ C code g ord hκ floor v) hC
  obtain ⟨allNormal,_,_,_,a,ha,all,atlas,cover,covered,geom,_⟩ := result
  let μ := materialChartMark (n := n) (M := M)
  let O := materialChartDomain (n := n) (M := M)
  have μSm := materialChartControl (n := n) (M := M)
  let I₀ : SF ≃L[ℝ] StressModel := (Module.finBasis ℝ SF).equivFun.toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ SF) => ℝ)).symm
  have coveredMark (v : UnitMark) : ∃ b : ↥atlas,∃ x∈O b.val,μ b.val x=v := by
    obtain ⟨b,hb,x,hx,eq⟩ := cover v
    exact ⟨⟨b,hb⟩,x,hx,eq⟩
  refine ⟨a,ha,?_,atlas,fun b => O b.val,fun b => μ b.val,fun b => μSm b.val,coveredMark,?_,?_⟩
  · intro q hq k
    as_aux_lemma =>
      obtain ⟨v,rfl⟩ := sprayMark_onto (M := M) (n := n) ord k
      obtain ⟨rankAt,onto,_,_⟩ := all q hq v
      constructor
      · intro i
        change 3≤Module.finrank ℝ ((Ωat B radius ord) q v.1 i).toLinearMap.range
        rw [columnRank ((Ωat B radius ord) q v.1 i) (Nrm v.1.1) (allNormal q v.1 i)]
        exact rankAt i
      · exact pushOntoAlong (castHeld ord v) _ (MC radius B q (sprayMark ord v)) onto
          (materialCompressionRead «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B allNormal q v)
  · exact coverAfterMap (sprayMark ord) (sprayMark_onto (M := M) (n := n) ord)
      (fun b : ↥atlas => O b.val) (fun b => μ b.val) coveredMark
  · intro b
    as_aux_lemma =>
      obtain ⟨c,hc,patch,hu,U,hU,J,eW,eS,frames,hB₀,hDU,regular,hdim,_⟩ := geom b
      as_aux_lemma =>
        let foot (x : ChartSpace) := μ b.val x
        let anchorKernel (i : c) : Submodule ℝ StressModel := chartSourceSpace (J i)
        let op (i : c) : Raw × ChartSpace → anchorKernel i →L[ℝ] Nrm (foot i.val.val.2).1.1 :=
          chartFunction (regular i).1
        have onto (i : c) : Surjective (op i i.val.val) := hB₀ i
        let read (i : c) := chartFunction (regular i).2.2.2.2.1
        have readEq (i : c) : Graph ord radius B foot i.val.val (anchorKernel i) (op i) (onto i)=read i := by
          as_aux_lemma =>
            exact graphRead_pullback z (f := f) ord radius B foot i.val.val (anchorKernel i) (op i) (onto i)
        have make (i : c) : ∃ P : Patch ord radius B foot,P.source=patch i ∧ P.support=U i := by
          as_aux_lemma =>
            refine usePatchConditions (X := ↥(anchorKernel i)) (Y := ↥(Nrm (foot i.val.val.2).1.1))
              (I := Raw × ChartSpace) (T := op i) (V := patch i) (U := univ ×ˢ U i)
              (c := i.val.val) (onto := onto i) (regular i) ?_
            intro opSmooth hopen hcenter hpivot hsmooth hder hker
            refine assembleKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)
              ord radius B foot (anchorKernel i) i.val.val (U i) (patch i)
              hcenter hopen (frames i).1 (fun p hp => (hDU i hp).2)
              b.val.2 I₀ (fun _ hx => (hU i hx).2) (((μSm b.val).2).mono (hU i))
              (fun x hx => localSectionAtMaterialMark (n := n) b.val x (hU i hx))
              (fun x hx => ((trivializationAt SF (fun t : M => Old t) b.val.2).continuousLinearEquivAt
                ℝ (foot x).1.1 (hU i hx).2).trans I₀)
              (fun _ _ _ => rfl) (J i) (frames i).2.2.1
              (fun x hx => (eW i x hx).toLinearEquiv.trans (castHeld ord (foot x)))
              (frames i).2.2.2.1 (op i) (onto i) opSmooth hpivot ?_ (hdim i) ?_ ?_
            · intro p hp
              as_aux_lemma =>
                exact mapThroughCoordinates (eW i p.2 (hDU i hp).2).toLinearEquiv (castHeld ord (foot p.2))
                  (hker p hp) (material_signed_kernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)
                    ord radius B allNormal p.1 (foot p.2))
            · exact transportReadCondition (readEq i) (fun F => smoothChartRead F (patch i)) hsmooth
            · exact transportReadCondition (readEq i) (fun F => chartReadSubmersion F (patch i)) hder
        exact collectPatches hc.to_subtype (fun p : Patch ord radius B foot => p.source)
          (fun p => p.support) U patch hu hU make

local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

def materialRawDecode : Parameter ≃L[ℝ] Raw :=
  (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv.symm

theorem materialChartSpace_finrank : Module.finrank ℝ ChartSpace=n+1+n/20 := by
  simp [CriticalEmbedding.E,Module.finrank_prod,Module.finrank_pi_fintype,Nat.add_assoc]

section RawCoordinates

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

/-- Move a physical closed-slab mark through the coordinates that
were actually elected, including a chosen lift of either pulse end. -/
theorem MaterialKernelPatch.original_mark_section (x : ChartSpace) (hx : x∈P.support) :
    LocalMarkSectionAt (fun y => sprayMark ord (μ y)) x :=
  (original_pulse_mark_section ord (μ x)).comp (P.mark_section x hx)

def MaterialKernelPatch.rawSource : Set (Parameter×ChartSpace) :=
  (fun p => (materialRawDecode (n := n) p.1,p.2)) ⁻¹' P.source

def MaterialKernelPatch.rawRead (p : Parameter×ChartSpace) :=
  Graph ord radius B μ P.center P.domain P.compression P.center_onto (materialRawDecode (n := n) p.1,p.2)

/-- Input for the local cubic and Schur elections. Only the raw rotations
are varied in the onto statement. The point of the material chart stays
fixed through that derivative. -/
theorem MaterialKernelPatch.raw_submersion :
    IsOpen P.rawSource ∧ ContDiffOn ℝ ∞ P.rawRead P.rawSource ∧
    ∀ p∈P.rawSource,Surjective (fderiv ℝ (fun q => P.rawRead (q,p.2)) p.1) := by
  exact rawParameterSubmersion (materialRawDecode (n := n)) P.source
    (Graph ord radius B μ P.center P.domain P.compression P.center_onto)
    P.open_source P.smooth P.submersive

end RawCoordinates

/-- Elect the original slow field and its finite moving atlas together.
The absolute coupling bound precedes the choice of independent radius
functions. A single exact held window supplies its actual separation floor. -/
theorem elect_moving_kernel_atlas_from_original_comparison (ord : lo≤hi) (hn : 100≤n)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (win : NativeExactHeldWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ η : ℝ,0<η ∧ ∀ ε'∈Ioc 0 η,∃ E : Endp ε',
      ∀ radius : OldLine n → M×ℝ → ℝ,(∀ i,ContMDiff IS 𝓘(ℝ,ℝ) ∞ (radius i)) →
        (∀ i (y : Slo),0<radius i (y.1,y.2.val)) →
        (∀ (y : Slo) k,2≤k → k≤n+2 → IsIso ((LocalRelativeHomology.integral k).map
          (nativeGoodPairArrow (n := n) (M := M) (pos := pos) (Nmin := Nmin)
            (f := f) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ sf θ d ds δ C ε' y.1 y.2 E.fourier (fun i => radius i (y.1,y.2.val))))) →
        ∃ (V : Set (M×ℝ)) (B : M×ℝ → Arr),IsOpen V ∧ (univ : Set M) ×ˢ Icc lo hi ⊆ V ∧
          ContMDiffOn IS 𝓘(ℝ,Arr) ∞ B V ∧
          (∀ y∈V,∀ i,(∀ t,energyColumnOperator (B y i) t∈Nrm y.1) ∧ ‖B y i‖=radius i y) ∧
          NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε' δ C code (f := f) ord radius B ∧
          NativeMovingKernelAtlas «D» raw z m ρ sf θ d ds ε' δ C code (f := f) ord radius B := by
  obtain ⟨η,hη,select⟩ := elect_physical_spray_from_original_comparison (b := b) («D» := «D»)
    (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds)
    (δ := δ) (C := C) (code := code) (lo := lo) (hi := hi) (f := f) (seed := seed) (g := g)
    ord hn href imm hf hflag hsite hinner win
  obtain ⟨a,κ,ha,hκ,floor⟩ := NativeExactHeldWindow.original_optional_floor «D» raw z sf ds b m ρ θ d g lo hi δ C code win
  obtain ⟨_,_,a₀,_,ha₀,_,_,_,_,_,works,paid⟩ := win
  refine ⟨min η (min a a₀),lt_min hη (lt_min ha ha₀),?_⟩
  intro ε' he
  obtain ⟨E,atE⟩ := select ε' ⟨he.1,he.2.trans (min_le_left _ _)⟩
  have hbound : ε'≤min a a₀ := he.2.trans (min_le_right _ _)
  have hε : |ε'|≤a₀ := by rw [abs_of_pos he.1]; exact hbound.trans (min_le_right _ _)
  have hflo := floor ε' (by rw [abs_of_pos he.1]; exact hbound.trans (min_le_left _ _))
  have hpaid := paid ε' ⟨he.1,hbound.trans (min_le_right _ _)⟩
  refine ⟨E,?_⟩
  intro radius rad hr compare
  obtain ⟨V,B,_,op,slab,_,sm,norm,rank,solve,ball⟩ := atE radius rad hr compare
  refine ⟨V,B,op,slab,sm,norm,ball,?_⟩
  refine moving_atlas_of_elected_field «D» raw z m ρ sf θ d ds ε' δ C code g ord (by omega) radius B V
    slab sm norm rank ?_ hr rad href imm hf hflag hsite hinner (works ε' hε).1
    (fun v => (hpaid.2.2.2 v).1.1) hκ hflo
  intro v w
  obtain ⟨_,_,Q,_,hQ⟩ := solve v w
  exact ⟨Q,hQ⟩

#print axioms pairProjectedRead
#print axioms materialVelocity_pullback
#print axioms graphRead_pullback
#print axioms usePatchConditions
#print axioms transportReadCondition
#print axioms assembleKernelPatch
#print axioms material_signed_kernel
#print axioms moving_atlas_of_elected_field
#print axioms MaterialKernelPatch.raw_submersion
#print axioms elect_moving_kernel_atlas_from_original_comparison

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
