import CriticalEmbedding.Coefficients.NativeOriginalStressFrame

/-! Passage to open neighborhoods in the original space of physical
marked stresses. This space is the actual stress total space with
the torus and closed-pulse variables and the kernel condition. -/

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

/-- The topology comes from the original stress bundle and the two
physical mark factors. The tensor retains its own base point. -/
abbrev OriginalStressMarks (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) (q : Parameter) :=
  {v : TotalSpace SF (fun x : M => Old x) × Angles × Icc lo hi //
    v.1.snd ∈ materialAmbientKernel D raw z m ρ sf θ d ds ε δ C code (f := f) radius B (materialRawDecode q)
      (v.1.proj,v.2)}

private theorem local_section_on_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : X → Y) {U : Set X} (openU : IsOpen U) (x : U) (sectionAt : LocalMarkSectionAt p x.val) :
    LocalMarkSectionAt (fun v : U => p v.val) x := by
  obtain ⟨l,cl,lx,back⟩ := sectionAt
  let g (y : Y) : U := if h : l y∈U then ⟨l y,h⟩ else x
  have cv : Tendsto l (𝓝 (p x.val)) (𝓝 x.val) := lx ▸ cl
  have stays : ∀ᶠ y in 𝓝 (p x.val),l y∈U := cv (openU.mem_nhds x.property)
  have eg : (fun y => (g y).val)=ᶠ[𝓝 (p x.val)] l := stays.mono fun y h => by simp only [g,dif_pos h]
  have cs : ContinuousAt (fun y => (g y).val) (p x.val) := (continuousAt_congr eg).2 cl
  refine ⟨g,cs.subtype_mk _,?_,?_⟩
  · apply Subtype.ext
    have hy : l (p x.val)∈U := lx.symm ▸ x.property
    simpa only [g,dif_pos hy] using lx
  · filter_upwards [eg,back] with y h1 h2
    exact (congrArg p h1).trans h2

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

private local instance totalFrameFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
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

/-- Send the numerical stress to its actual tensor in the original
kernel. A single admissible mark domain accommodates all coefficients. -/
def MaterialKernelPatch.originalStressMarkMap (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    (Admitted q × Coords q a ha imm) → Physical q := fun w =>
  let x := w.1.val
  let h := w.1.property
  let k := NativeAt x
  let e := P.stress_between_marks b q a ha x h imm
  let native := P.nativeStressAtMark b q x h imm
  let σ := native (e ((cubicKernelCoordinatesEquiv _).symm w.2))
  ⟨(TotalSpace.mk' SF (E := fun x : M => Old x) k.1 σ.val,k.2),σ.property⟩

def MaterialKernelPatch.originalStressAnchor (v : TotalSpace SF (fun x : M => Old x)) : StressModel :=
  P.anchor_model ((trivializationAt SF (fun x : M => Old x) P.anchor) v).2

private theorem MaterialKernelPatch.originalStressAnchor_apply
    (x : ChartSpace) (hx : x∈P.support) (v : Old (μ x).1.1) :
    P.originalStressAnchor (TotalSpace.mk' SF (E := fun x : M => Old x) (μ x).1.1 v)=P.ambient x hx v :=
  (P.ambient_eq x hx v).symm

private theorem MaterialKernelPatch.originalStressAnchor_continuousAt
    (v : TotalSpace SF (fun x : M => Old x))
    (h : v.proj∈(trivializationAt SF (fun x : M => Old x) P.anchor).baseSet) :
    ContinuousAt P.originalStressAnchor v := by
  let t := trivializationAt SF (fun x : M => Old x) P.anchor
  have here : v∈t.source := t.mem_source.mpr h
  exact P.anchor_model.continuousAt.comp (t.continuousOn.continuousAt (t.open_source.mem_nhds here)).snd

theorem MaterialKernelPatch.originalStressMarkMap_decode
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (x : Admitted q) (y : Physical q) (mark : NativeAt x.val=MarkOf y) :
    P.originalStressMarkMap b q a ha imm
      (x,P.originalStressRecovery b q a ha imm x.val (P.originalStressAnchor y.val.1))=y := by
  rcases y with ⟨⟨⟨p,v⟩,θ',pulse⟩,hσ⟩
  have hp : (μ x.val).1.1=p := congrArg Prod.fst mark
  have hθ : (μ x.val).2=θ' := congrArg (fun z : PaidMark n M lo hi => z.2.1) mark
  have ht : sprayPulse lo hi ord (μ x.val).1.2=pulse := congrArg (fun z : PaidMark n M lo hi => z.2.2) mark
  subst p
  subst θ'
  subst pulse
  let hs := P.within_support (materialRawDecode q,x.val) x.property
  let Q : NativeKer radius B (materialRawDecode q) (NativeAt x.val) := ⟨v,hσ⟩
  let e := P.stress_between_marks b q a ha x.val x.property imm
  let native := P.nativeStressAtMark b q x.val x.property imm
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  have read := P.originalStressRecovery_read b q a ha imm x.val x.property Q
  have anchor := P.originalStressAnchor_apply x.val hs v
  have reading : P.originalStressRecovery b q a ha imm x.val
      (P.originalStressAnchor (TotalSpace.mk' SF (E := fun x : M => Old x) (μ x.val).1.1 v))=enc (e.symm (native.symm Q)) :=
    (congrArg (P.originalStressRecovery b q a ha imm x.val) anchor).trans read
  have tensor : native (e (enc.symm (P.originalStressRecovery b q a ha imm x.val
      (P.originalStressAnchor (TotalSpace.mk' SF (E := fun x : M => Old x) (μ x.val).1.1 v)))))=Q := by
    rw [reading,enc.symm_apply_apply,e.apply_symm_apply,native.apply_symm_apply]
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  exact congrArg (fun u : NativeKer radius B (materialRawDecode q) (NativeAt x.val) =>
    TotalSpace.mk' SF (E := fun x : M => Old x) (μ x.val).1.1 u.val) tensor

/-- Local section through the exact chosen stress, in the topology of
the original kernel-tensor total space. The inverse pulse lift can be
nonsmooth at a closed endpoint and is used only for continuity. -/
theorem MaterialKernelPatch.original_stress_mark_section
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (w : Admitted q × Coords q a ha imm) : LocalMarkSectionAt (P.originalStressMarkMap b q a ha imm) w := by
  let F := P.originalStressMarkMap b q a ha imm
  let y₀ := F w
  let foot := fun y : Physical q => MarkOf y
  have proj : Continuous (fun y : Physical q => y.val.1) := continuous_fst.comp continuous_subtype_val
  have footC : Continuous foot := ((FiberBundle.continuous_proj SF (fun x : M => Old x)).comp proj).prodMk
    (continuous_snd.comp continuous_subtype_val)
  have openU : IsOpen {x : ChartSpace | (q,x)∈P.rawSource} :=
    P.raw_submersion.1.preimage (continuous_const.prodMk continuous_id)
  have hs := P.within_support (materialRawDecode q,w.1.val) w.1.property
  have sectionAt := local_section_on_open (fun x => NativeAt x) openU w.1 (P.original_mark_section w.1.val hs)
  obtain ⟨lift,sl,center,back⟩ := sectionAt
  let atX (y : Physical q) : Admitted q := lift (foot y)
  let value (y : Physical q) := P.originalStressRecovery b q a ha imm (atX y).val (P.originalStressAnchor y.val.1)
  have sx : ContinuousAt atX y₀ := sl.comp footC.continuousAt
  have cur : atX y₀=w.1 := center
  have base : y₀.val.1.proj∈(trivializationAt SF (fun x : M => Old x) P.anchor).baseSet :=
    P.anchor_mem w.1.val hs
  have discrete : ContinuousAt (fun y : Physical q => P.originalStressAnchor y.val.1) y₀ :=
    (P.originalStressAnchor_continuousAt y₀.val.1 base).comp proj.continuousAt
  have smoothRecover := (P.originalStressRecovery_smooth b q a ha imm).contDiffAt
    (openU.mem_nhds (atX y₀).property)
  have sv : ContinuousAt value y₀ :=
    (smoothRecover.continuousAt.comp (continuous_subtype_val.continuousAt.comp sx)).clm_apply discrete
  refine ⟨fun y => (atX y,value y),sx.prodMk sv,Prod.ext cur ?_,?_⟩
  · let x := w.1.val
    let h := w.1.property
    let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
    let e := P.stress_between_marks b q a ha x h imm
    let native := P.nativeStressAtMark b q x h imm
    let Q := native (e (enc.symm w.2))
    change P.originalStressRecovery b q a ha imm (atX y₀).val (P.originalStressAnchor y₀.val.1)=w.2
    rw [cur]
    have anc : P.originalStressAnchor y₀.val.1=P.ambient x hs Q.val := P.originalStressAnchor_apply x hs Q.val
    rw [anc]
    have hread := P.originalStressRecovery_read b q a ha imm x h Q
    change P.originalStressRecovery b q a ha imm x (P.ambient x hs Q.val)=enc (e.symm (native.symm Q)) at hread
    exact hread.trans (by simp only [Q,native.symm_apply_apply,e.symm_apply_apply,enc.apply_symm_apply])
  · have on : ∀ᶠ y in 𝓝 y₀,NativeAt (atX y).val=foot y := footC.continuousAt.eventually back
    exact on.mono fun y hy => P.originalStressMarkMap_decode b q a ha imm (atX y) y hy

/-- An open set of the selected chart and stress coefficients therefore
contains a neighborhood of its image in the original physical space. -/
theorem MaterialKernelPatch.original_stress_open_image
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (w : Admitted q × Coords q a ha imm) (U : Set (ChartSpace × Coords q a ha imm))
    (op : IsOpen U) (hw : (w.1.val,w.2)∈U) :
    P.originalStressMarkMap b q a ha imm '' {v | (v.1.val,v.2)∈U} ∈𝓝 (P.originalStressMarkMap b q a ha imm w) := by
  apply (P.original_stress_mark_section b q a ha imm w).image_mem_nhds
  have proj : Continuous (fun v : Admitted q × Coords q a ha imm => (v.1.val,v.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact (op.preimage proj).mem_nhds hw

end Patch

#print axioms MaterialKernelPatch.original_stress_mark_section
#print axioms MaterialKernelPatch.original_stress_open_image

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
