import CriticalEmbedding.Coefficients.NativeMarkedStressSections

/-! Compactness of the prescribed unit stresses in the original marked
kernel. The chart shell is bounded using the true metric of its
physical tensor. Local lifts cover both closed pulse endpoints. -/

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

variable (b : Module.Basis (Fin n) ℝ Model) (D : NativeInventory IM M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe D.atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe D raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection D raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars D raw z m ρ θ ds ε
local notation "Read" => ambientRead D raw z sf ds
local notation "Endp" ε' => UniformEndpoint b D raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => IM.prod (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver D.name
local notation "Sol" => terminalSolvedScalars D raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z D.name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => UnitModel.prod 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => IM.prod 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld D raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow D raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak D raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord v => (Hold (sprayMark ord v)).ker
local notation "Patch" => MaterialKernelPatch D raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n (D.beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry D raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor D raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)

/-- The unit is measured by the prescribed metric on the original stress fiber. -/
def materialUnitStressMarks (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) (q : Parameter) :
    Set (OriginalStressMarks D raw z m ρ sf θ d ds ε δ C code (f := f)
      (lo := lo) (hi := hi) radius B q) :=
  {y | stressMetricForm g y.val.1.proj y.val.1.snd y.val.1.snd=1}

private theorem originalStressEnergy_continuous :
    Continuous (fun v : TotalSpace SF (fun x : M => Old x) => stressMetricForm g v.proj v.snd v.snd) := by
  apply continuous_iff_continuousAt.mpr
  intro v₀
  let T := trivializationAt SF (fun x : M => Old x) v₀.proj
  have hp := FiberBundle.continuous_proj SF (fun x : M => Old x)
  have h₀ : v₀∈T.source := T.mem_source.mpr (mem_baseSet_trivializationAt SF _ v₀.proj)
  have hcoord := (T.continuousOn.continuousAt (T.open_source.mem_nhds h₀)).snd
  have hf := (contMDiff_stressMetricCLM g).continuous.continuousAt (x := v₀.proj)
  rw [continuousAt_hom_bundle] at hf
  have calcEnergy := ((hf.2.comp hp.continuousAt).clm_apply hcoord).clm_apply hcoord
  apply calcEnergy.congr_of_eventuallyEq
  filter_upwards [T.open_source.mem_nhds h₀] with v hv
  have base := T.mem_source.mp hv
  let p := (T v).2
  have back : T.symmL ℝ v.proj p=v.snd := by
    rw [Trivialization.symmL_apply _ base]
    exact (T.continuousLinearEquivAt ℝ v.proj base).symm_apply_apply v.snd
  have read := (inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : M => ℝ)
    (ϕ := stressMetricCLM g v.proj) (v := p) (w := p) base base (mem_univ v.proj)).symm
  have read' : stressMetricCLM g v.proj (T.symmL ℝ v.proj p) (T.symmL ℝ v.proj p)=_ := by
    simpa only [T,Trivialization.symmL_apply _ base,Trivial.fiberBundle_trivializationAt',
      Trivial.linearMapAt_trivialization,LinearMap.id_coe,id_eq] using read
  rw [back] at read'
  exact read'

/-- A compact base bounds the unit shell of a continuous field of positive
quadratic forms, including a zero-dimensional model fiber. -/
private theorem compact_energy_shell {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (E : X×V → ℝ) (co : Continuous E)
    (positive : ∀ x v,v≠0 → 0<E (x,v))
    (scale : ∀ x (v : V) (r : ℝ),E (x,r • v)=r*r*E (x,v)) :
    IsCompact {w | E w=1} := by
  let S := (univ : Set X) ×ˢ Metric.sphere (0:V) 1
  have compact : IsCompact S := isCompact_univ.prod (isCompact_sphere _ _)
  have floor : ∃ c : ℝ,0<c ∧ ∀ w∈S,c≤E w := by
    by_cases live : S.Nonempty
    · obtain ⟨w,hw,low⟩ := compact.exists_isMinOn live co.continuousOn
      have one : ‖w.2‖=1 := mem_sphere_zero_iff_norm.mp hw.2
      have nz : w.2≠0 := fun h => by rw [h,norm_zero] at one; norm_num at one
      exact ⟨E w,positive w.1 w.2 nz,fun _ h => low h⟩
    · exact ⟨1,zero_lt_one,fun w hw => (live ⟨w,hw⟩).elim⟩
  obtain ⟨c,hc,lower⟩ := floor
  apply (isCompact_univ.prod (isCompact_closedBall (0:V) (1+c⁻¹))).of_isClosed_subset
    (isClosed_eq co continuous_const)
  rintro ⟨x,v⟩ hv
  change E (x,v)=1 at hv
  refine ⟨mem_univ _,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  by_cases small : ‖v‖≤1
  · linarith [inv_pos.mpr hc]
  have hn : 0<‖v‖ := by linarith
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖=1 := by
    rw [show ‖u‖=‖‖v‖⁻¹‖*‖v‖ from norm_smul _ _,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have back : ‖v‖ • u=v := by simp only [u,smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  have estimate := lower (x,u) ⟨mem_univ _,mem_sphere_zero_iff_norm.mpr hu⟩
  have h := scale x u ‖v‖
  rw [back,hv] at h
  have sq : c*‖v‖≤1 := by
    have larger := mul_le_mul_of_nonneg_left estimate (mul_nonneg hn.le hn.le)
    have monotone := mul_le_mul_of_nonneg_left (show ‖v‖≤‖v‖*‖v‖ by nlinarith) hc.le
    nlinarith only [h,larger,monotone]
  have single : ‖v‖≤1/c := (le_div_iff₀ hc).mpr (by rwa [mul_comm])
  rw [one_div] at single
  linarith

/-- A compact collection of fibers is assembled in the topology of
the original total space using only compact subsets of the unit shell. -/
private theorem compact_of_fiber_windows {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] (foot : Y → X) (K : Set Y)
    (charts : ∀ x,∃ (O : Set X) (S : Set Y),IsOpen O ∧ x∈O ∧ IsCompact S ∧ S⊆K ∧
      ∀ y∈K,foot y∈O → y∈S) : IsCompact K := by
  classical
  choose O S openO here compactS inside covered using charts
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover O openO (fun x _ => mem_iUnion.mpr ⟨x,here x⟩)
  have eq : K=⋃ i : t,S i.val := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hit,hy'⟩ := mem_iUnion₂.mp (ht (mem_univ (foot y)))
      exact mem_iUnion.mpr ⟨⟨i,hit⟩,covered i y hy hy'⟩
    · intro hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact inside i.val hi
  rw [eq]
  exact isCompact_iUnion fun i : t => compactS i.val

section Patch
variable {D raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr} {μ : ChartSpace → UnitMark}
variable (P : Patch ord radius B μ)
local notation "Velocities" P => (Label → Nrm (μ P.center.2).1.1)
local notation "Point" P => (ChartSpace×Velocities P)
local notation "BaseOp" P => (P.compression P.center)
local notation "ModelKer" P:arg => (BaseOp P).ker
local notation "Split" P => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" b:arg P:arg s:arg => materialCubicHeld (P.cubicOperator b s)

private local instance compactStressFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "Kmark" s:arg => sprayMark ord (μ s.1)
local notation "MC" => materialCompression D raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel D raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Table" => (Fin 2 → Fin 96 → Fin 96 → ℝ)

local notation "Admitted" q:arg => {x : ChartSpace // (q,x)∈P.rawSource}
local notation "Physical" q:arg => OriginalStressMarks D raw z m ρ sf θ d ds ε δ C code (f := f) (lo := lo) (hi := hi) radius B q
local notation "MarkOf" y:arg => (y.val.1.proj,y.val.2)
local notation "NativeAt" x:arg => sprayMark ord (μ x)
local notation "Coords" q:arg a:arg ha:arg imm:arg => CubicKernelCoordinates (AtCompression q a ha imm).ker

/-- Forward continuity is in the topology of the original tensor bundle.
The stress value is read in the fixed trivialization of this patch. -/
theorem MaterialKernelPatch.originalStressMarkMap_continuous (q : Parameter) (a : ChartSpace)
    (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    Continuous (P.originalStressMarkMap b q a ha imm) := by
  let X := Admitted q × Coords q a ha imm
  let π := P.originalStressMarkMap b q a ha imm
  let T := trivializationAt SF (fun x : M => Old x) P.anchor
  let x (w : X) := w.1.val
  have xs : Continuous x := continuous_subtype_val.comp continuous_fst
  have atSupport (w : X) : x w∈P.support :=
    P.within_support (materialRawDecode q,x w) w.1.property
  have cs : Continuous (fun w : X => μ (x w)) :=
    P.mark_smooth.continuousOn.comp_continuous xs atSupport
  have markC : Continuous (fun w : X => NativeAt (x w)) := by
    have pulse : Continuous (sprayPulse lo hi ord) := by
      apply Continuous.subtype_mk
      exact continuous_const.add (continuous_const.mul continuous_subtype_val)
    exact cs.fst.fst.prodMk (cs.snd.prodMk (pulse.comp cs.fst.snd))
  let tensor (w : X) := (π w).val.1
  have coord : Continuous (fun w : X => P.originalStressChart b q a ha imm (x w) w.2) :=
    ((P.originalStressChart_smooth b q a ha imm).continuousOn.comp_continuous xs
      (fun w => w.1.property)).clm_apply continuous_snd
  have expressed (w : X) : T (tensor w)=((NativeAt (x w)).1,
      P.anchor_model.symm (P.originalStressChart b q a ha imm (x w) w.2)) := by
    have ht := P.anchor_mem (x w) (atSupport w)
    have inSource : tensor w∈T.source := T.mem_source.mpr ht
    refine Prod.ext (T.coe_fst inSource) ?_
    apply P.anchor_model.injective
    rw [P.anchor_model.apply_symm_apply]
    have field := P.originalStressChart_realizes b q a ha imm (x w) w.1.property w.2
    change P.ambient (x w) (atSupport w) (tensor w).snd=_ at field
    exact (P.ambient_eq (x w) (atSupport w) (tensor w).snd).symm.trans field
  have tc : Continuous tensor := by
    apply continuous_iff_continuousAt.mpr
    intro w
    have near : tensor ⁻¹' T.source∈𝓝 w :=
      Filter.Eventually.of_forall fun u => T.mem_source.mpr (P.anchor_mem (x u) (atSupport u))
    apply (T.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left near).mpr
    have sc := markC.fst.prodMk (P.anchor_model.symm.continuous.comp coord)
    exact sc.continuousAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => expressed u)
  exact (tc.prodMk markC.snd).subtype_mk _

private theorem MaterialKernelPatch.unit_tensor_coordinates (q : Parameter) (a : ChartSpace)
    (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (x : Admitted q) :
    let energy (v : Coords q a ha imm) := (fun y : Physical q =>
      stressMetricForm g y.val.1.proj y.val.1.snd y.val.1.snd) (P.originalStressMarkMap b q a ha imm (x,v))
    (∀ v,v≠0 → 0<energy v) ∧ ∀ v (r : ℝ),energy (r • v)=r*r*energy v := by
  intro energy
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  let e := P.stress_between_marks b q a ha x.val x.property imm
  let native := P.nativeStressAtMark b q x.val x.property imm
  let L := enc.symm.trans (e.trans native)
  have formula (v : Coords q a ha imm) :
      energy v=stressMetricCLM g (NativeAt x.val).1 (L v).val (L v).val := rfl
  constructor
  · intro v hv
    rw [formula]
    apply stressMetricForm_pos
    intro h
    apply hv
    apply L.injective
    rw [map_zero]
    exact Subtype.ext h
  · intro v r
    rw [formula,formula,map_smul]
    change stressMetricCLM g (NativeAt x.val).1 (r • (L v).val) (r • (L v).val)=_
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring

/-- Choose one compact piece of the original unit shell above a base
neighborhood of this mark. It contains every unit stress over that
neighborhood, including physical kernels of dimension zero. -/
theorem MaterialKernelPatch.compact_unit_stress_window (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    let K := materialUnitStressMarks D raw z m ρ sf θ d ds ε δ C code (f := f) g
      (lo := lo) (hi := hi) radius B q
    ∃ (O : Set Marks) (S : Set (Physical q)),IsOpen O ∧ NativeAt a∈O ∧ IsCompact S ∧ S⊆K ∧
      ∀ y∈K,MarkOf y∈O → y∈S := by
  intro K
  let U := {x : ChartSpace | (q,x)∈P.rawSource}
  have op : IsOpen U := P.raw_submersion.1.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨r,hr,inU⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds ha)
  let J := Metric.closedBall a (r/2)
  have cJ : IsCompact J := isCompact_closedBall _ _
  letI : CompactSpace J := cJ.compactSpace
  have adm (x : J) : x.val∈U := by
    apply inU
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp x.property) (half_lt_self hr))
  let asAdmitted (x : J) : Admitted q := ⟨x.val,adm x⟩
  let V := Coords q a ha imm
  let chart (w : J×V) := P.originalStressMarkMap b q a ha imm (asAdmitted w.1,w.2)
  have sc : Continuous chart := (P.originalStressMarkMap_continuous b q a ha imm).comp
    (((continuous_subtype_val.subtype_mk adm).comp continuous_fst).prodMk continuous_snd)
  let E (w : J×V) := stressMetricForm g (chart w).val.1.proj (chart w).val.1.snd (chart w).val.1.snd
  have eC : Continuous E := (originalStressEnergy_continuous g).comp
    (continuous_fst.comp (continuous_subtype_val.comp sc))
  have good (x : J) := P.unit_tensor_coordinates b g q a ha imm (asAdmitted x)
  have compact : IsCompact {w : J×V | E w=1} := compact_energy_shell E eC
    (fun x => (good x).1) (fun x => (good x).2)
  have nb := (P.original_mark_section a (P.within_support (materialRawDecode q,a) ha)).image_mem_nhds
    (Metric.ball_mem_nhds a (half_pos hr))
  obtain ⟨O,hit,openO,center⟩ := mem_nhds_iff.mp nb
  refine ⟨O,chart '' {w | E w=1},openO,center,compact.image sc,?_,?_⟩
  · rintro y ⟨w,h,rfl⟩
    exact h
  · intro y hy present
    obtain ⟨x,hx,eq⟩ := hit present
    let j : J := ⟨x,Metric.ball_subset_closedBall hx⟩
    let w : J×V := (j,P.originalStressRecovery b q a ha imm x (P.originalStressAnchor y.val.1))
    have toOriginal : chart w=y := P.originalStressMarkMap_decode b q a ha imm (asAdmitted j) y eq
    refine ⟨w,?_,toOriginal⟩
    change chart w∈K
    exact toOriginal ▸ hy

end Patch

/-- The actual prescribed unit stresses, on all material, angular and
closed pulse marks, form a compact subset for the same elected parameter. -/
theorem materialUnitStressMarks_isCompact
    (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (q : Parameter)
    (elected : OriginalRegularSignedGroupRotation b D raw z m ρ sf θ d ds ε δ C code ord radius B imm q) :
    IsCompact (materialUnitStressMarks D raw z m ρ sf θ d ds ε δ C code (f := f) g
      (lo := lo) (hi := hi) radius B q) := by
  obtain ⟨centers,U,μ,L,count,chart,_,cover,_⟩ := elected
  let foot (y : OriginalStressMarks D raw z m ρ sf θ d ds ε δ C code (f := f)
      (lo := lo) (hi := hi) radius B q) : Marks := (y.val.1.proj,y.val.2)
  apply compact_of_fiber_windows foot
  intro k
  obtain ⟨j,a,_,i,hit,ha⟩ := cover k
  exact hit ▸ (chart j i).compact_unit_stress_window b g q a ha imm

#print axioms MaterialKernelPatch.originalStressMarkMap_continuous
#print axioms MaterialKernelPatch.compact_unit_stress_window
#print axioms materialUnitStressMarks_isCompact

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
