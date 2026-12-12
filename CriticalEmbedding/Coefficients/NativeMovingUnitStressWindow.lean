import CriticalEmbedding.Coefficients.NativeMovingStressMarks
import CriticalEmbedding.Coefficients.NativeCompactStressMarks
import CriticalEmbedding.Coefficients.Continuation.FiniteAvailability

/-! Compactness of all original unit stresses on one closed raw
parameter ball, and persistence there of a finite cover selected at
the central parameter. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle


open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private theorem compact_unit_window_of_section {T L Y V : Type*}
    [MetricSpace T] [ProperSpace T] [TopologicalSpace L] [TopologicalSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U : Set T} (openU : IsOpen U) (center : T) (hc : center∈U)
    (place : T → L) (foot : Y → L) (hs : LocalMarkSectionAt place center)
    (chart : U × V → Y) (cc : Continuous chart) (F : Y → ℝ) (cf : Continuous F)
    (rows : ∀ t : U,(∀ v,v≠0 → 0<F (chart (t,v))) ∧
      ∀ v (r : ℝ),F (chart (t,r • v))=r*r*F (chart (t,v)))
    (decode : ∀ t : U,∀ y,place t.val=foot y → ∃ v,chart (t,v)=y) :
    ∃ (O : Set L) (S : Set Y),IsOpen O ∧ place center∈O ∧ IsCompact S ∧
      S⊆{y | F y=1} ∧ ∀ y∈{y | F y=1},foot y∈O → y∈S := by
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp (openU.mem_nhds hc)
  let J := Metric.closedBall center (r/2)
  letI : CompactSpace J := (isCompact_closedBall center (r/2)).compactSpace
  have adm (t : J) : t.val∈U := inside (Metric.closedBall_subset_ball (half_lt_self hr) t.property)
  let fromJ (t : J) : U := ⟨t.val,adm t⟩
  let π (w : J × V) := chart (fromJ w.1,w.2)
  have co : Continuous π := cc.comp
    (((continuous_subtype_val.subtype_mk adm).comp continuous_fst).prodMk continuous_snd)
  let E (w : J × V) := F (π w)
  have compact : IsCompact {w | E w=1} :=
    compact_energy_shell E (cf.comp co) (fun t => (rows (fromJ t)).1) (fun t => (rows (fromJ t)).2)
  have image := hs.image_mem_nhds (Metric.closedBall_mem_nhds center (half_pos hr))
  obtain ⟨O,sub,openO,present⟩ := mem_nhds_iff.mp image
  refine ⟨O,π '' {w | E w=1},openO,present,compact.image co,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact hw
  · intro y hy hO
    obtain ⟨t,ht,hit⟩ := sub hO
    let t' : J := ⟨t,ht⟩
    obtain ⟨v,eq⟩ := decode (fromJ t') y hit
    refine ⟨(t',v),?_,eq⟩
    change F (chart (fromJ t',v))=1
    rw [eq]
    exact hy

private theorem compact_over_parameter_ball {T X Y : Type*} [MetricSpace T] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] (p : Y → T) (cont : Continuous p) (foot : Y → X)
    (K : Set Y) (q : T) (window : ∀ x : X,∃ (O : Set (T×X)) (S : Set Y),IsOpen O ∧ (q,x)∈O ∧
      IsCompact S ∧ S⊆K ∧ ∀ y∈K,(p y,foot y)∈O → y∈S) :
    ∃ r : ℝ,0<r ∧ IsCompact (K∩p ⁻¹' Metric.closedBall q r) := by
  classical
  choose O S openO center compactS inK cover using window
  let atQ (x : X) := (fun x' : X => (q,x')) ⁻¹' O x
  obtain ⟨s,finiteCover⟩ := isCompact_univ.elim_finite_subcover atQ
    (fun x => (openO x).preimage (continuous_const.prodMk continuous_id))
    (fun x _ => mem_iUnion.mpr ⟨x,center x⟩)
  let valid := ⋃ i : s,O i.val
  have ov : IsOpen valid := isOpen_iUnion fun i : s => openO i.val
  have atBase (_ : Unit) (x : X) (_ : x∈(univ:Set X)) : (q,x)∈valid := by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (finiteCover (mem_univ x))
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩
  obtain ⟨r,hr,ball⟩ := compactChartParameterNeighborhood univ isCompact_univ (fun _ : Unit => valid) (fun _ => ov) q atBase
  let bound := ⋃ i : s,S i.val
  have compact : IsCompact bound := isCompact_iUnion fun i : s => compactS i.val
  have eq : K∩p ⁻¹' Metric.closedBall q r=bound∩p ⁻¹' Metric.closedBall q r := by
    ext y
    constructor
    · rintro ⟨member,hp⟩
      obtain ⟨i,h⟩ := mem_iUnion.mp (ball () (show (p y,foot y)∈Metric.closedBall q r ×ˢ (univ:Set X) from ⟨hp,mem_univ _⟩))
      exact ⟨mem_iUnion.mpr ⟨i,cover i.val y member h⟩,hp⟩
    · rintro ⟨h,hp⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨inK i.val hi,hp⟩
  refine ⟨r,hr,?_⟩
  rw [eq]
  exact compact.inter_right (Metric.isClosed_closedBall.preimage cont)

private theorem smaller_ball_for_open_shell {T Y : Type*} [MetricSpace T] [TopologicalSpace Y]
    (p : Y → T) (cont : Continuous p) (K : Set Y) (q : T) (r : ℝ) (hr : 0<r)
    (compact : IsCompact (K∩p ⁻¹' Metric.closedBall q r)) (V : Set Y) (openV : IsOpen V)
    (contains : ∀ y∈K,p y=q → y∈V) :
    ∃ s : ℝ,0<s ∧ s≤r ∧ K∩p ⁻¹' Metric.closedBall q s⊆V := by
  let bad := p '' ((K∩p ⁻¹' Metric.closedBall q r)∩Vᶜ)
  have closed : IsClosed bad := ((compact.inter_right openV.isClosed_compl).image cont).isClosed
  have out : q∉bad := by
    rintro ⟨y,⟨h,absent⟩,eq⟩
    exact absent (contains y h.1 eq)
  obtain ⟨a,ha,hb⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds out)
  let s := min r (a/2)
  refine ⟨s,lt_min hr (half_pos ha),min_le_left _ _,?_⟩
  rintro y ⟨hy,hp⟩
  by_contra outside
  have old := Metric.closedBall_subset_closedBall (min_le_left r (a/2)) hp
  have good := hb (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right r (a/2)) (half_lt_self ha)) hp)
  exact good ⟨y,⟨⟨hy,old⟩,outside⟩,rfl⟩

section FiniteWindow

private theorem finite_window_of_compact_near {T Y J : Type*}
    [MetricSpace T] [TopologicalSpace Y] (p : Y → T) (cp : Continuous p)
    (K : Set Y) (q : T) (hK : ∃ d : ℝ,0<d ∧ IsCompact (K∩p ⁻¹' Metric.closedBall q d))
    (V : J → Set Y) (openV : ∀ i,IsOpen (V i)) (cover : ∀ y∈K,p y=q → ∃ i,y∈V i) :
    ∃ (s : Finset J) (r : ℝ),0<r ∧ ∀ y∈K,p y∈Metric.closedBall q r → ∃ i∈s,y∈V i := by
  classical
  obtain ⟨distance,hd,compact⟩ := hK
  let S := (K∩p ⁻¹' Metric.closedBall q distance)∩p ⁻¹' ({q}:Set T)
  have compactS : IsCompact S := compact.inter_right (isClosed_singleton.preimage cp)
  obtain ⟨s,win⟩ := compactS.elim_finite_subcover V openV (fun y hy => mem_iUnion.mpr (cover y hy.1.1 hy.2))
  let W := ⋃ i∈s,V i
  have openW : IsOpen W := isOpen_iUnion fun i => isOpen_iUnion fun _ => openV i
  have center (y : Y) (hk : y∈K) (eq : p y=q) : y∈W := by
    have hb : p y∈Metric.closedBall q distance := by rw [eq]; exact Metric.mem_closedBall_self hd.le
    exact win ⟨⟨hk,hb⟩,eq⟩
  obtain ⟨r,hr,_,small⟩ := smaller_ball_for_open_shell p cp K q distance hd compact W openW center
  exact ⟨s,r,hr,fun y hy hq => mem_iUnion₂.mp (small ⟨hy,hq⟩)⟩

end FiniteWindow

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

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

set_option quotPrecheck false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation:max "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation:max "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation:max "Pressed" ord:arg v:arg => (Hold (sprayMark ord v)).ker
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)

/-- This unit condition uses the prescribed stress metric at the actual
base of the moving tensor. -/
def movingUnitStressMarks (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) :
    Set (MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) (lo := lo) (hi := hi) radius B) :=
  {y | stressMetricForm g y.val.2.1.proj y.val.2.1.snd y.val.2.1.snd=1}

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Velocities" P:arg => (Label → Nrm (μ (P).center.2).1.1)
local notation:max "Point" P:arg => (ChartSpace×Velocities P)
local notation:max "BaseOp" P:arg => ((P).compression (P).center)
local notation:max "ModelKer" P:arg => (BaseOp P).ker
local notation:max "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation:max "Forms" b:arg P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)

private local instance compactMovingFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation:max "Kmark" s:arg => sprayMark ord (μ (s).1)
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Table" => (Fin 2 → Fin 96 → Fin 96 → ℝ)

local notation:max "Admitted" q:arg => {x : ChartSpace // (q,x)∈P.rawSource}
local notation:max "Physical" q:arg => OriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) (lo := lo) (hi := hi) radius B q
local notation:max "MarkOf" y:arg => ((y).val.1.proj,(y).val.2)
local notation:max "NativeAt" x:arg => sprayMark ord (μ x)
local notation:max "Coords" q:arg a:arg ha:arg imm:arg => CubicKernelCoordinates (AtCompression q a ha imm).ker

local notation "Moving" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "Foot" y:arg => ((y).val.1,((y).val.2.1.proj,(y).val.2.2))
local notation:max "Place" t:arg => ((t).1,NativeAt (t).2)


private theorem MaterialKernelPatch.moving_unit_tensor_coordinates (q : Parameter) (a : ChartSpace)
    (ha : (q,a)∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) (t : P.rawSource) :
    let energy (v : Coords q a ha imm) := (fun y : Moving =>
      stressMetricForm g y.val.2.1.proj y.val.2.1.snd y.val.2.1.snd) (P.movingStressMarkMap b q a ha imm (t,v))
    (∀ v,v≠0 → 0<energy v) ∧ ∀ v (r : ℝ),energy (r • v)=r*r*energy v := by
  intro energy
  let h := t.property
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  let e := P.varyingStressEquiv b q a ha t.val.1 t.val.2 h imm
  let native := P.nativeStressAtMark b t.val.1 t.val.2 h imm
  let L := enc.symm.trans (e.trans native)
  have form (v : Coords q a ha imm) : energy v=stressMetricCLM g (NativeAt t.val.2).1 (L v).val (L v).val := rfl
  constructor
  · intro v hv
    rw [form]
    apply stressMetricForm_pos
    intro hzero
    apply hv
    apply L.injective
    rw [map_zero]
    exact Subtype.ext hzero
  · intro v r
    rw [form,form,map_smul]
    change stressMetricCLM g (NativeAt t.val.2).1 (r • (L v).val) (r • (L v).val)=_
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring

/-- One compact subset of the moving shell contains every original unit
stress above a neighborhood of the selected pair of rotation and mark. -/
theorem MaterialKernelPatch.compact_moving_unit_window (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) :
    let K := movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) g (lo := lo) (hi := hi) radius B
    ∃ (O : Set (Parameter×Marks)) (S : Set Moving),IsOpen O ∧ (q,NativeAt a)∈O ∧ IsCompact S ∧ S⊆K ∧
      ∀ y∈K,Foot y∈O → y∈S := by
  intro K
  have si : LocalMarkSectionAt (id : Parameter → Parameter) q :=
    ⟨id,continuousAt_id,rfl,Filter.Eventually.of_forall fun _ => rfl⟩
  have sm := P.original_mark_section a (P.within_support (materialRawDecode (n := n) q,a) ha)
  let energy (y : Moving) := stressMetricForm g y.val.2.1.proj y.val.2.1.snd y.val.2.1.snd
  have ec : Continuous energy := (originalStressEnergy_continuous g).comp
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  exact compact_unit_window_of_section P.raw_submersion.1 (q,a) ha
    (fun t : Parameter×ChartSpace => Place t) (fun y : Moving => Foot y) (si.prod sm)
    (P.movingStressMarkMap b q a ha imm) (P.movingStressMarkMap_continuous b q a ha imm)
    energy ec (P.moving_unit_tensor_coordinates b g q a ha imm)
    (fun t y hit => ⟨_,P.movingStressMarkMap_decode b q a ha imm t y hit⟩)

end MaterialPatchProofs

local notation:max "MovingAt" r:arg field:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) r field

/-- All nearby physical unit stresses lie in one compact original total
space. The moving fibers need not be identified across different marks. -/
theorem movingUnitStressMarks_compact_near
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter)
    (elected : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q) :
    let K := movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) g (lo := lo) (hi := hi) radius B
    ∃ r : ℝ,0<r ∧ IsCompact (K ∩ (fun y => y.val.1) ⁻¹' Metric.closedBall q r) := by
  intro K
  obtain ⟨centers,U,μ,L,count,chart,_,covers,_⟩ := elected
  let p (y : MovingAt radius B) := y.val.1
  let foot (y : MovingAt radius B) : Marks := (y.val.2.1.proj,y.val.2.2)
  apply compact_over_parameter_ball p (continuous_fst.comp continuous_subtype_val) foot K q
  intro k
  obtain ⟨j,a,_,i,hit,ha⟩ := covers k
  exact hit ▸ (chart j i).compact_moving_unit_window b g q a ha imm

/-- An open family covering the successively chosen central unit
stresses has a finite subfamily covering every unit stress of every
rotation on a single smaller closed ball. -/
theorem movingUnitStressMarks_finite_window
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter)
    (elected : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord radius B imm q) {J : Type*}
    (V : J → Set (MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) (lo := lo) (hi := hi) radius B))
    (openV : ∀ i,IsOpen (V i)) :
    let K := movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f) g (lo := lo) (hi := hi) radius B
    (∀ y∈K,y.val.1=q → ∃ i,y∈V i) → ∃ (s : Finset J) (r : ℝ),0<r ∧
      ∀ y∈K,y.val.1∈Metric.closedBall q r → ∃ i∈s,y∈V i := by
  intro K cover
  exact finite_window_of_compact_near (fun y : MovingAt radius B => y.val.1)
    (continuous_fst.comp continuous_subtype_val) K q
    (movingUnitStressMarks_compact_near b «D» raw z m ρ sf θ d ds ε δ C code g ord radius B imm q elected)
    V openV cover

#print axioms MaterialKernelPatch.compact_moving_unit_window
#print axioms movingUnitStressMarks_compact_near
#print axioms movingUnitStressMarks_finite_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
