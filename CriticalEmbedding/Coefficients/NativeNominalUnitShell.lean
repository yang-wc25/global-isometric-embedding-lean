import CriticalEmbedding.Coefficients.NativeNominalMaterialRows
import CriticalEmbedding.Coefficients.NativePreferredChartOverlap
import CriticalEmbedding.Coefficients.NativeMovingUnitStressWindow
import CriticalEmbedding.Coefficients.NativeCompactKernelRecovery

/-! The prescribed-unit stress shell in a preferred chart.
At fixed coordinates the shell is precisely the unit slice of the
physical kernel. Reordering the output or projecting through another
orthonormal frame preserves the same stress and the same energy. -/

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Stress NativeStress Continuation Incidence Incidence.OldRows Incidence.FundedInventory
  Incidence.FundedGraph Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.PhysicalRegister Incidence.FundedBaseline DenseFundedCharacters DenseRewrittenFunding Installation
  Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.FiniteInstallationFamily
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

open Module
open scoped Manifold

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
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
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε

variable (weight : Fin 4 → M → ℝ)
variable (Radii : OldLine n → M → ℝ) (baseField : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
local notation "materialRad" => (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1)
variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (materialPulseInterval 4).2.1.le (fun (i : OldLine n) (v : M×ℝ) => Radii i v.1) baseField)
  (parameter : Fin (finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] (ReferenceAmbient n))) → ℝ)
variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

local notation "Vel" => (Fin (n/20)→ℝ)
local notation "Host₀" => HeldChartMark Model (n/20)

variable (bounded : ∀ i x,|weight i x|≤1) (c : M)
  (j : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
local notation "chart₀" => extChartAt IM c
local notation "Angles" => AngularPolynomial.Torus (n/20)
local notation "ord₄" => (materialPulseInterval 4).2.1.le
local notation "C₀" => nominalPacketShape b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField spray parameter bounded c j
local notation:max "pulseMark" x:arg t:arg => weightPulseMark (fun i => weight i (x)) (fun i => bounded i (x)) (t)
local notation "MovingMark" => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code
  (f:=f) (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) materialRad baseField

local notation "TS₀" => TotalSpace (SymmetricSquare Model) (fun x : M => Old x)
local notation "Tr₀" => trivializationAt (SymmetricSquare Model) (fun x : M => Old x) c
local notation "Unit₀" g:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f:=f)
  (lo:=materialPulseLower 4) (hi:=materialPulseUpper 4) g materialRad baseField

/-- The chart coordinate of the actual tensor in the stress total space.
The chosen center determines the same primitive chart for all its fibers. -/
def nominalStressCoordinate (s : TS₀) : Fibre :=
  chartMaterialStressFrame j b c (NativeStress.coordinateEquiv b ((Tr₀ s).2))

theorem nominalStressCoordinate_at {x : M} (hx : x∈(chart₀).source) (Q : Old x) :
    nominalStressCoordinate b c j (TotalSpace.mk' (SymmetricSquare Model) x Q)=originalChartTensorEquiv j hx Q := by
  let e := NativeStress.coordinateEquiv b
  let T := (Tr₀).continuousLinearEquivAt ℝ x (spectral_stress_base hx)
  change chartMaterialStressFrame j b c (e (T Q))=_
  rw [←chartMaterialStressFrame_original j b hx]
  apply congrArg (originalChartTensorEquiv j hx)
  change T.symm (e.symm (e (T Q)))=Q
  rw [e.symm_apply_apply,T.symm_apply_apply]

theorem nominalStressCoordinate_continuousOn :
    ContinuousOn (nominalStressCoordinate b c j) (Tr₀).source :=
  (chartMaterialStressFrame j b c).toContinuousLinearEquiv.continuous.comp_continuousOn
    ((NativeStress.coordinateEquiv b).continuous.comp_continuousOn (Tr₀).continuousOn.snd)

private theorem compact_fixed_parameter {Y A : Type*} [TopologicalSpace Y] [MetricSpace A]
    {marks : Set Y} (parameterAt : Y → A) (cont : Continuous parameterAt)
    (p : A) {r : ℝ} (hr : 0 ≤ r)
    (paid : IsCompact (marks ∩ parameterAt ⁻¹' Metric.closedBall p r)) :
    IsCompact (marks ∩ parameterAt ⁻¹' {p}) := by
  have cl : IsClosed (parameterAt ⁻¹' {p}) := isClosed_singleton.preimage cont
  have cap : ({p} : Set A) ⊆ Metric.closedBall p r :=
    singleton_subset_iff.mpr (Metric.mem_closedBall_self hr)
  have eq : (marks ∩ parameterAt ⁻¹' Metric.closedBall p r) ∩ parameterAt ⁻¹' {p} =
      marks ∩ parameterAt ⁻¹' {p} := by
    exact Set.ext fun _ => ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,cap h.2⟩,h.2⟩⟩
  exact (congrArg (fun S : Set Y => IsCompact S) eq).mp (paid.inter_right cl)

/-- All marked unit tensors at the purchased rotation are compact. Both
signs use this identical shell. -/
theorem nominal_fixed_unit_shell_compact
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter) :
    IsCompact (Unit₀ g ∩ (fun y : MovingMark => y.val.1) ⁻¹' {parameter}) := by
  obtain ⟨r,hr,compact⟩ := movingUnitStressMarks_compact_near b «D» raw z m ρ sf θ d ds ε δ C code
    g ord₄ materialRad baseField imm parameter regular
  exact compact_fixed_parameter (marks:=Unit₀ g) (fun y : MovingMark => y.val.1)
    (continuous_fst.comp continuous_subtype_val) parameter hr.le compact

private theorem nominal_pulse_continuous (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) :
    Continuous (fun y : M×ℝ => pulseMark y.1 y.2) := by
  have inputs : Continuous (fun z : M×ℝ => ((fun i => weight i z.1),z.2)) :=
    (continuous_pi fun i => (smooth i).continuous.comp continuous_fst).prodMk continuous_snd
  apply Continuous.subtype_mk
  exact Real.continuous_sqrt.comp ((pulseWeightSquare_smooth 4).continuous.comp inputs)

/-- A point records the actual chart coordinate, bounded representatives
of its original torus and pulse phases, and the original unit tensor. -/
def nominalUnitChartCore
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) (materialCore : Set M) :
    Set (Host₀×Fibre) :=
  {z₁ | ∃ y : MovingMark, y∈Unit₀ g ∧ y.val.1=parameter ∧ y.val.2.1.proj∈materialCore ∧
    ∃ (a : Vel) (t : ℝ), a∈Metric.closedBall (0:Vel) Real.pi ∧ t∈Icc (-Real.pi) Real.pi ∧
      (fun i => (a i:Real.Angle))=y.val.2.2.1 ∧ pulseMark y.val.2.1.proj t=y.val.2.2.2 ∧
      ((chart₀ y.val.2.1.proj,a,t),nominalStressCoordinate b c j y.val.2.1)=z₁}

local notation:max "chartShell" g:arg core:arg => nominalUnitChartCore (f := f) b «D» raw z m ρ sf θ d ds ε δ C code
  weight Radii baseField parameter bounded c j (g) (core)

private theorem compact_phase_incidence {Y A M₀ V Φ₀ P U W : Type*}
    [TopologicalSpace Y] [TopologicalSpace M₀] [T2Space M₀]
    [TopologicalSpace V] [TopologicalSpace Φ₀] [T2Space Φ₀] [TopologicalSpace P] [T2Space P]
    [TopologicalSpace U] [TopologicalSpace W]
    (units : Set Y) (parameterAt : Y → A) (p : A)
    (paid : IsCompact (units ∩ parameterAt ⁻¹' {p}))
    (core : Set M₀) (kc : IsCompact core) (foot : Y → M₀) (cf : Continuous foot)
    (angle : Y → Φ₀) (ca : Continuous angle) (phase : Y → P) (cp : Continuous phase)
    (box : Set V) (cb : IsCompact box) (angles : V → Φ₀) (cangles : Continuous angles)
    (pulse : M₀ × ℝ → P) (cpulse : Continuous pulse) (coord : M₀ → U) (cc : ContinuousOn coord core)
    (stress : Y → W) (cs : ContinuousOn stress (foot ⁻¹' core)) :
    IsCompact {z₁ : (U × V × ℝ) × W | ∃ y : Y, y∈units ∧ parameterAt y=p ∧ foot y∈core ∧
      ∃ (a : V) (t : ℝ),a∈box ∧ t∈Icc (-Real.pi) Real.pi ∧
        angles a=angle y ∧ pulse (foot y,t)=phase y ∧ ((coord (foot y),a,t),stress y)=z₁} := by
  let phaseBox := (units ∩ parameterAt ⁻¹' {p}) ×ˢ (box ×ˢ Icc (-Real.pi) Real.pi)
  let F : Y×V×ℝ → M₀ := fun w => foot w.1
  let H := ((phaseBox ∩ F ⁻¹' core) ∩ {w | angles w.2.1 = angle w.1}) ∩
    {w : Y×V×ℝ | pulse (F w,w.2.2)=phase w.1}
  have cF : Continuous F := cf.comp continuous_fst
  have cD : IsCompact phaseBox := paid.prod (cb.prod isCompact_Icc)
  have cH : IsCompact H :=
    ((cD.inter_right (kc.isClosed.preimage cF)).inter_right
      (isClosed_eq (cangles.comp continuous_snd.fst) (ca.comp continuous_fst))).inter_right
      (isClosed_eq (cpulse.comp (cF.prodMk continuous_snd.snd)) (cp.comp continuous_fst))
  have chart : ContinuousOn (fun w : Y×V×ℝ => coord (F w)) H :=
    cc.comp cF.continuousOn (fun _ h => h.1.1.2)
  have read : ContinuousOn (fun w : Y×V×ℝ => stress w.1) H :=
    cs.comp continuous_fst.continuousOn (fun _ h => h.1.1.2)
  let output (w : Y×V×ℝ) := ((coord (F w),w.2),stress w.1)
  have image : IsCompact (output '' H) :=
    cH.image_of_continuousOn ((chart.prodMk continuous_snd.continuousOn).prodMk read)
  refine Eq.mp (congrArg (fun S : Set ((U×V×ℝ)×W) => IsCompact S) ?_) image
  ext z₁
  constructor
  · rintro ⟨⟨y,a,t⟩,⟨⟨⟨⟨hy,ha,ht⟩,footAt⟩,angleAt⟩,pulseAt⟩,rfl⟩
    exact ⟨y,hy.1,hy.2,footAt,a,t,ha,ht,angleAt,pulseAt,rfl⟩
  · rintro ⟨y,hy,hp,footAt,a,t,ha,ht,angleAt,pulseAt,rfl⟩
    exact ⟨(y,a,t),⟨⟨⟨⟨⟨hy,hp⟩,ha,ht⟩,footAt⟩,angleAt⟩,pulseAt⟩,rfl⟩

/-- The charted shell is the continuous image of the closed incidence
conditions on the compact physical unit shell and the two closed phase
domains, also at the endpoints of the pulse. -/
theorem nominalUnitChartCore_compact_of_fixed_shell
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (shell : IsCompact (Unit₀ g ∩ (fun y : MovingMark => y.val.1) ⁻¹' {parameter}))
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (materialCore : Set M)
    (compactCore : IsCompact materialCore) (inside : materialCore⊆(chart₀).source) :
    IsCompact (chartShell g materialCore) := by
  let tensor (y : MovingMark) := y.val.2.1
  let foot (y : MovingMark) := (tensor y).proj
  have cv : Continuous (fun y : MovingMark => y.val) := continuous_subtype_val
  have ct : Continuous tensor := cv.snd.fst
  have cf : Continuous foot :=
    (FiberBundle.continuous_proj (SymmetricSquare Model) (fun x : M => Old x)).comp ct
  have cs : ContinuousOn (fun y => nominalStressCoordinate b c j (tensor y)) (foot ⁻¹' materialCore) :=
    (nominalStressCoordinate_continuousOn b c j).comp ct.continuousOn
      (fun _ hw => (Tr₀).mem_source.mpr (spectral_stress_base (inside hw)))
  have ca : Continuous (fun a : Vel => (fun i => (a i : Real.Angle))) :=
    continuous_pi fun i => by fun_prop
  exact compact_phase_incidence (Unit₀ g) (fun y : MovingMark => y.val.1) parameter shell
    materialCore compactCore foot cf (fun y => y.val.2.2.1) cv.snd.snd.fst
    (fun y => y.val.2.2.2) cv.snd.snd.snd
    (Metric.closedBall (0:Vel) Real.pi) (isCompact_closedBall _ _)
    (fun a : Vel => fun i => (a i:Real.Angle)) ca (fun y => pulseMark y.1 y.2)
    (nominal_pulse_continuous weight bounded smooth) (chart₀) ((continuousOn_extChartAt (I:=IM) c).mono inside)
    (fun y => nominalStressCoordinate b c j (tensor y)) cs

/-- Use the original rotation's compact stress window when a chart
cover has not yet been selected. -/
theorem nominalUnitChartCore_compact
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : OriginalRegularSignedGroupRotation b «D» raw z m ρ sf θ d ds ε δ C code ord₄
      materialRad baseField imm parameter)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (materialCore : Set M)
    (compactCore : IsCompact materialCore) (inside : materialCore⊆(chart₀).source) :
    IsCompact (chartShell g materialCore) := by
  exact nominalUnitChartCore_compact_of_fixed_shell (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code
    weight Radii baseField parameter bounded c j g
    (nominal_fixed_unit_shell_compact b «D» raw z m ρ sf θ d ds ε δ C code
      Radii baseField parameter g imm regular)
    smooth materialCore compactCore inside

theorem nominalUnitChartCore_in_target
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) {materialCore : Set M}
    (inside : materialCore⊆(chart₀).source) :
    ∀ w∈chartShell g materialCore,w.1.1∈(chart₀).target := by
  rintro _ ⟨y,_,_,foot,a,t,_,_,_,_,rfl⟩
  exact (chart₀).map_source (inside foot)

private def nominalChartTensor (p : Model×Fibre) : TS₀ :=
  (Tr₀).toOpenPartialHomeomorph.symm ((chart₀).symm p.1,
    (NativeStress.coordinateEquiv b).symm ((chartMaterialStressFrame j b c).symm p.2))

private theorem nominalChartTensor_original (x : M) (hx : x∈(chart₀).source) (v : Fibre) :
    nominalChartTensor b c j (chart₀ x,v)=
      TotalSpace.mk' (SymmetricSquare Model) x ((originalChartTensorEquiv j hx).symm v) := by
  let Q := (originalChartTensorEquiv j hx).symm v
  let s : TS₀ := TotalSpace.mk' (SymmetricSquare Model) x Q
  let M₁ := chartMaterialStressFrame j b c
  let M₂ := NativeStress.coordinateEquiv b
  have src : s∈(Tr₀).source := (Tr₀).mem_source.mpr (spectral_stress_base hx)
  have second : (Tr₀ s).2=M₂.symm (M₁.symm v) := by
    apply M₂.injective
    apply M₁.injective
    change nominalStressCoordinate b c j s=M₁ (M₂ (M₂.symm (M₁.symm v)))
    rw [M₂.apply_symm_apply,M₁.apply_symm_apply]
    exact (nominalStressCoordinate_at b c j hx Q).trans ((originalChartTensorEquiv j hx).apply_symm_apply v)
  have rep : (x,M₂.symm (M₁.symm v))=Tr₀ s := Prod.ext ((Tr₀).coe_fst src).symm second.symm
  change (Tr₀).toOpenPartialHomeomorph.symm ((chart₀).symm (chart₀ x),M₂.symm (M₁.symm v))=s
  rw [(chart₀).left_inv hx,rep]
  exact (Tr₀).left_inv src

/-- The prescribed quadratic form in the numerical stress chart.
This depends on the material coordinate even for a constant numerical
tensor, and may differ from the norm on the P04 stress model. -/
def nominalChartEnergy
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) (p : Model×Fibre) : ℝ :=
  let s := nominalChartTensor b c j p
  stressMetricForm g s.proj s.snd s.snd

theorem nominalChartEnergy_original
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (x : M) (hx : x∈(chart₀).source) (v : Fibre) :
    nominalChartEnergy b c j g (chart₀ x,v)=
      stressMetricForm g x ((originalChartTensorEquiv j hx).symm v) ((originalChartTensorEquiv j hx).symm v) := by
  unfold nominalChartEnergy
  rw [nominalChartTensor_original b c j x hx v]

theorem nominalChartEnergy_continuousOn
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) :
    ContinuousOn (nominalChartEnergy b c j g) ((chart₀).target ×ˢ (univ:Set Fibre)) := by
  let T := (Tr₀).toOpenPartialHomeomorph
  let F := (chartMaterialStressFrame j b c).symm.toContinuousLinearEquiv
  let E := (NativeStress.coordinateEquiv b).symm
  let X := (chart₀).target ×ˢ (univ:Set Fibre)
  let α (w : Model×Fibre) := ((chart₀).symm w.1,E (F w.2))
  have ca : ContinuousOn α X :=
    ((continuousOn_extChartAt_symm (I:=IM) c).comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
      ((E.continuous.comp (F.continuous.comp continuous_snd)).continuousOn)
  have src (w : Model×Fibre) (hw : w∈X) : α w∈T.target :=
    (Tr₀).mem_target.mpr (spectral_stress_base ((chart₀).map_target hw.1))
  have ct : ContinuousOn (nominalChartTensor b c j) X := T.symm.continuousOn.comp ca src
  exact (originalStressEnergy_continuous g).comp_continuousOn ct

theorem nominalChartEnergy_quadratic
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) {y : Model}
    (hy : y∈(chart₀).target) (v : Fibre) :
    (v≠0 → 0<nominalChartEnergy b c j g (y,v)) ∧
      ∀ r : ℝ,nominalChartEnergy b c j g (y,r • v)=r*r*nominalChartEnergy b c j g (y,v) := by
  let x := (chart₀).symm y
  have hx : x∈(chart₀).source := (chart₀).map_target hy
  have atPoint (u : Fibre) : nominalChartEnergy b c j g (y,u)=
      stressMetricForm g x ((originalChartTensorEquiv j hx).symm u) ((originalChartTensorEquiv j hx).symm u) := by
    simpa only [x,(chart₀).right_inv hy] using nominalChartEnergy_original b c j g x hx u
  rw [atPoint]
  constructor
  · intro hv
    apply stressMetricForm_pos
    exact fun hz => hv ((originalChartTensorEquiv j hx).symm.injective (hz.trans (map_zero _).symm))
  · intro r
    rw [atPoint,map_smul]
    change stressMetricCLM g x (r • _) (r • _)=r*r*stressMetricCLM g x _ _
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring

/-- On the compact parameter space, a continuous family of linear equations
cuts a closed subset out of the unit energy shell. Rank is immaterial. -/
private theorem compact_unit_null_rows {U V W : Type*} [TopologicalSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (K : Set U) (compact : IsCompact K)
    (energy : U × V → ℝ) (continuous : ContinuousOn energy (K ×ˢ Set.univ))
    (positive : ∀ x∈K,∀ v : V,v≠0 → 0<energy (x,v))
    (quadratic : ∀ x∈K,∀ (v : V) (r : ℝ),energy (x,r • v)=r*r*energy (x,v))
    (row : U → V →L[ℝ] W) (continuousRow : ContinuousOn row K) :
    IsCompact {w : U × V | w.1∈K ∧ energy w=1 ∧ row w.1 w.2=0} := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let embed : K × V → U × V := fun w => (w.1.val,w.2)
  have proj : Continuous (fun w : K × V => w.1.val) := continuous_subtype_val.comp continuous_fst
  have ce : Continuous embed := proj.prodMk continuous_snd
  have shell := compact_energy_shell (energy ∘ embed)
    (continuous.comp_continuous ce (fun w => ⟨w.1.property,mem_univ _⟩))
    (fun x => positive x.val x.property) (fun x => quadratic x.val x.property)
  have ev : Continuous (fun w : K × V => row w.1.val w.2) :=
    (continuousRow.comp_continuous proj (fun w => w.1.property)).clm_apply continuous_snd
  have same : embed '' ({w : K × V | (energy ∘ embed) w=1} ∩ {w | row w.1.val w.2=0}) =
      {w : U × V | w.1∈K ∧ energy w=1 ∧ row w.1 w.2=0} := by
    ext w
    constructor
    · rintro ⟨z,⟨unit,null⟩,rfl⟩
      exact ⟨z.1.property,unit,null⟩
    · rintro ⟨base,unit,null⟩
      exact ⟨(⟨w.1,base⟩,w.2),⟨unit,null⟩,rfl⟩
  rw [←same]
  exact (shell.inter_right (isClosed_eq ev (continuous_const (y:=(0:W))))).image ce

private theorem zero_joint_read_iff {X Y A B : Type*}
    [Zero X] [Zero Y] [Zero A] [Zero B]
    (e : X → A) (i : Y → B) (ie : Injective e) (ii : Injective i)
    (ze : e 0=0) (zi : i 0=0) {x : X} {y : Y} {z : A × B} (value : z=(e x,i y)) :
    z=0 ↔ x=0 ∧ y=0 := by
  constructor
  · intro null
    have pair := value.symm.trans null
    exact ⟨ie ((congrArg Prod.fst pair).trans ze.symm),ii ((congrArg Prod.snd pair).trans zi.symm)⟩
  · rintro ⟨rfl,rfl⟩
    exact value.trans (congrArg₂ Prod.mk ze zi)

private theorem nominal_packet_zero (x : M) (hx : x∈(chart₀).source) (a : Vel) (t : ℝ)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) (v : Fibre) :
    C₀ (chart₀ x,a,t) v=0 ↔
      (originalChartTensorEquiv j hx).symm v∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code
        (f:=f) materialRad baseField (materialRawDecode parameter)
        (x,(fun i => (a i:Real.Angle)),pulseMark x t) := by
  let φ : Angles := fun i => (a i:Real.Angle)
  let mark := (x,φ,pulseMark x t)
  let G := originalIntegerHeld (I:=IM) «D» raw z m ρ θ d ds δ C code ε mark
  let column := SliceCoordinates.electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code ord₄
    materialRad baseField spray (materialRawDecode parameter)
    (fun u => freePacketTime weight bounded (u,t))
  let R := originalFourierResidual (I:=IM) «D» raw z sf ds x (fun k => (column k x).toLinearMap) φ
  let T := (originalChartTensorEquiv j hx).symm v
  let e := (EuclideanSpace.equiv (Fin («D».beforePulse+1)) ℝ).symm
  have formula : C₀ (chart₀ x,a,t) v=(e (G T),(R T).val) :=
    nominalPacketShape_original b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
      baseField spray parameter bounded c j x hx hf solved a t v
  have zero : C₀ (chart₀ x,a,t) v=0 ↔ G T=0 ∧ R T=0 :=
    zero_joint_read_iff e (fun q : Nrm x => q.val) e.injective Subtype.val_injective
      (map_zero e) rfl formula
  have kernel : G.ker ⊓ R.ker=materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code
      (f:=f) materialRad baseField (materialRawDecode parameter) mark :=
    electedSlice_ambient_kernel «D» raw z m ρ sf θ d ds ε δ C code materialRad baseField
      (materialPulseInterval 4).2.1 spray (materialRawDecode parameter) (fun u => pulseMark u t) x φ
  exact zero.trans (iff_of_eq (congrArg (fun K : Submodule ℝ (Old x) => T∈K) kernel))

private theorem nominal_shell_test
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (core : Set M) (inside : core⊆(chart₀).source)
    (x : M) (hx : x∈core) (a : Vel) (t : ℝ)
    (ha : a∈Metric.closedBall (0:Vel) Real.pi) (ht : t∈Icc (-Real.pi) Real.pi)
    (v : Fibre) {test : Prop}
    (kernel : test ↔ (originalChartTensorEquiv j (inside hx)).symm v∈
      materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) materialRad baseField
        (materialRawDecode parameter) (x,(fun i => (a i:Real.Angle)),pulseMark x t)) :
    ((chart₀ x,a,t),v)∈chartShell g core ↔ nominalChartEnergy b c j g (chart₀ x,v)=1 ∧ test := by
  let T := originalChartTensorEquiv j (inside hx)
  constructor
  · rintro ⟨y,unit,fixed,foot,a',t',_,_,angle,phase,same⟩
    rcases y with ⟨⟨p,⟨x',Q⟩,φ,τ⟩,physical⟩
    change x'∈core at foot
    change p=parameter at fixed
    change (fun i => (a' i:Real.Angle))=φ at angle
    change pulseMark x' t'=τ at phase
    change ((chart₀ x',a',t'),nominalStressCoordinate b c j
      (TotalSpace.mk' (SymmetricSquare Model) x' Q))=((chart₀ x,a,t),v) at same
    have material : x'=x := (chart₀).injOn (inside foot) (inside hx)
      (congrArg (fun w : Host₀×Fibre => w.1.1) same)
    have angles : a'=a := congrArg (fun w : Host₀×Fibre => w.1.2.1) same
    have phases : t'=t := congrArg (fun w : Host₀×Fibre => w.1.2.2) same
    subst p x' a' t' φ τ
    have coordinate : T Q=v :=
      (nominalStressCoordinate_at b c j (inside hx) Q).symm.trans (congrArg Prod.snd same)
    have pull : (originalChartTensorEquiv j (inside hx)).symm v=Q :=
      (congrArg T.symm coordinate.symm).trans (T.symm_apply_apply Q)
    constructor
    · rw [nominalChartEnergy_original b c j g x (inside hx) v,pull]
      exact unit
    · apply kernel.mpr
      rw [pull]
      exact physical
  · rintro ⟨unit,null⟩
    let s : TS₀ := TotalSpace.mk' (SymmetricSquare Model) x (T.symm v)
    let y : MovingMark := ⟨(parameter,s,(fun i => (a i:Real.Angle)),pulseMark x t),kernel.mp null⟩
    have yu : y∈Unit₀ g := (nominalChartEnergy_original b c j g x (inside hx) v).symm.trans unit
    refine ⟨y,yu,rfl,hx,a,t,ha,ht,rfl,rfl,?_⟩
    exact Prod.ext rfl ((nominalStressCoordinate_at b c j (inside hx) (T.symm v)).trans
      (T.apply_symm_apply v))

include spray in
/-- For an arbitrary fixed parameter the physical unit shell is compact
in a preferred chart. No choice of a regular point or a covering menu is
needed. Both the metric and the kernel are those at the original point. -/
theorem nominalUnitChartCore_compact_of_packet
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (core : Set M) (compact : IsCompact core) (inside : core⊆(chart₀).source)
    (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol) :
    IsCompact (chartShell g core) := by
  let K : Set Host₀ := (chart₀ '' core) ×ˢ (Metric.closedBall (0:Vel) Real.pi ×ˢ Icc (-Real.pi) Real.pi)
  have kc : IsCompact K :=
    (compact.image_of_continuousOn ((continuousOn_extChartAt (I:=IM) c).mono inside)).prod
      ((isCompact_closedBall _ _).prod isCompact_Icc)
  have valid (w : Host₀) (hw : w∈K) : w.1∈(chart₀).target := by
    obtain ⟨x,hx,eq⟩ := hw.1
    exact eq ▸ (chart₀).map_source (inside hx)
  let energy := fun pair : Host₀ × Fibre => nominalChartEnergy b c j g (pair.1.1,pair.2)
  have ec : ContinuousOn energy (K ×ˢ Set.univ) :=
    (nominalChartEnergy_continuousOn b c j g).comp
      ((continuous_fst.fst.prodMk continuous_snd).continuousOn)
      (fun pair hp => ⟨valid pair.1 hp.1,mem_univ _⟩)
  have paid := nominalPacket_smooth b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
    spray parameter bounded c j smooth hf hd hsf hds solved
  have bound := compact_unit_null_rows K kc energy ec
    (fun w hw v => (nominalChartEnergy_quadratic b c j g (valid w hw) v).1)
    (fun w hw v => (nominalChartEnergy_quadratic b c j g (valid w hw) v).2)
    C₀ (paid.1.continuousOn.mono (fun w hw => ⟨valid w hw,mem_univ _⟩))
  have eq : chartShell g core =
      {pair : Host₀ × Fibre | pair.1∈K ∧ energy pair=1 ∧ C₀ pair.1 pair.2=0} := by
    ext point
    have test (x : M) (hx : x∈core) (a : Vel) (t : ℝ)
        (ha : a∈Metric.closedBall (0:Vel) Real.pi) (ht : t∈Icc (-Real.pi) Real.pi) (v : Fibre) :
        ((chart₀ x,a,t),v)∈chartShell g core ↔
          nominalChartEnergy b c j g (chart₀ x,v)=1 ∧ C₀ (chart₀ x,a,t) v=0 :=
      nominal_shell_test (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
        baseField parameter bounded c j g core inside x hx a t ha ht v
        (nominal_packet_zero b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
          baseField spray parameter bounded c j x (inside hx) a t hf solved v)
    constructor
    · intro hz
      obtain ⟨y,unit,fixed,foot,a,t,ha,ht,angle,phase,rfl⟩ := hz
      refine ⟨⟨⟨_,foot,rfl⟩,ha,ht⟩,?_⟩
      exact (test _ foot a t ha ht _).mp ⟨y,unit,fixed,foot,a,t,ha,ht,angle,phase,rfl⟩
    · rcases point with ⟨⟨u,a,t⟩,v⟩
      rintro ⟨⟨⟨x,hx,rfl⟩,ha,ht⟩,unit,null⟩
      exact (test x hx a t ha ht v).mpr ⟨unit,null⟩
  rw [eq]
  exact bound

/-- On a prescribed coordinate, angle and phase, the chart shell is *exactly*
the prescribed-unit fiber of the complete physical row kernel.  The equality
holds for any later ordering and orthonormal frame of this same output. -/
theorem nominalUnitChartCore_at_iff
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (core : Set M) (inside : core⊆(chart₀).source)
    (x : M) (hx : x∈core) (a : Vel) (t : ℝ)
    (ha : a∈Metric.closedBall (0:Vel) Real.pi) (ht : t∈Icc (-Real.pi) Real.pi)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x) (v : Fibre) :
    ((chart₀ x,a,t),v)∈chartShell g core ↔
      nominalChartEnergy b c j g (chart₀ x,v)=1 ∧
      (completeObservationMap labels (Nrm x) frame).comp (C₀ (chart₀ x,a,t)) v=0 := by
  have kernel := nominalPacketShape_named_kernel b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField spray parameter bounded c j x (inside hx) a t hf solved labels frame v
  exact nominal_shell_test (f:=f) b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField parameter bounded c j g core inside x hx a t ha ht v kernel

/-- Project one and the same charted stress in every output frame, including
at the unreduced pulse time on the other side of the principal cut. -/
theorem nominalUnitChartCore_unwrapped_rows
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (core : Set M) (inside : core⊆(chart₀).source)
    (x : M) (hx : x∈core) (a : Vel) (t : ℝ)
    (ha : a∈Metric.closedBall (0:Vel) Real.pi)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    (v : Fibre) (mem : ((chart₀ x,a,nominalPulseRepresentative t),v)∈chartShell g core)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x) :
    nominalChartEnergy b c j g (chart₀ x,v)=1 ∧
      (completeObservationMap labels (Nrm x) frame).comp (C₀ (chart₀ x,a,t)) v=0 := by
  obtain ⟨unit,null⟩ := (nominalUnitChartCore_at_iff b «D» raw z m ρ sf θ d ds ε δ C code weight
    Radii baseField spray parameter bounded c j g core inside x hx a (nominalPulseRepresentative t)
    ha (nominalPulseRepresentative_mem t) hf solved labels frame v).mp mem
  have same : C₀ (chart₀ x,a,nominalPulseRepresentative t)=C₀ (chart₀ x,a,t) := congrArg Prod.fst
    (nominalPacket_on_closed_representative b «D» raw z m ρ sf θ d ds ε δ C code weight Radii baseField
      spray parameter bounded c j (chart₀ x) a t)
  rw [same] at null
  exact ⟨unit,null⟩

/-- Replace the reference stress at a core point by *any* unit vector
of the same nominal kernel. The chart, rotation, angle and pulse
coordinates stay fixed under this operation. -/
theorem nominalUnitChartCore_replace_stress
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (materialCore : Set M) (inside : materialCore⊆(chart₀).source)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    (w : Host₀×Fibre) (hw : w∈chartShell g materialCore) (v : Fibre)
    (unit : nominalChartEnergy b c j g (w.1.1,v)=1)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm ((chart₀).symm w.1.1))
    (null : (completeObservationMap labels _ frame).comp (C₀ w.1) v=0) :
    (w.1,v)∈chartShell g materialCore := by
  obtain ⟨y,_,_,inCore,a,t,ha,ht,haEq,htEq,rfl⟩ := hw
  let x := y.val.2.1.proj
  let hx := inside inCore
  have frameAt (u : M) (eq : u=x) (fr : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm u)
      (hn : (completeObservationMap labels _ fr).comp (C₀ (chart₀ x,a,t)) v=0) :
      ((chart₀ x,a,t),v)∈chartShell g materialCore := by
    subst u
    exact (nominalUnitChartCore_at_iff b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
      baseField spray parameter bounded c j g materialCore inside x inCore a t ha ht
      hf solved labels fr v).mpr ⟨unit,hn⟩
  exact frameAt _ ((chart₀).left_inv hx) frame null

private theorem nominal_kernel_unit_of_dimension
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (x : M) (hx : x∈(chart₀).source) {h : ℕ} (A : Fibre→L[ℝ] CriticalEmbedding.E h)
    (dim : finrank ℝ (CriticalEmbedding.E h)<finrank ℝ Fibre) :
    ∃ u∈A.ker,nominalChartEnergy b c j g (chart₀ x,u)=1 := by
  have nonzero : A.ker≠⊥ := by
    intro zero
    have injective : Injective A := LinearMap.ker_eq_bot.mp zero
    exact dim.not_ge (LinearMap.finrank_le_finrank_of_injective (f:=A.toLinearMap) injective)
  obtain ⟨v,hv,nz⟩ := A.ker.ne_bot_iff.mp nonzero
  let energy (q : Model×Fibre) := nominalChartEnergy b c j g q
  let u := energyUnitRadial energy (chart₀ x) v
  have quadratic := nominalChartEnergy_quadratic b c j g ((chart₀).map_source hx) v
  have unit := energyUnitRadial_one energy (chart₀ x) v (quadratic.1 nz) quadratic.2
  have ku : u∈A.ker := A.ker.smul_mem _ hv
  exact ⟨u,ku,unit⟩

include spray in
/-- Rank-nullity supplies the first marked unit stress at a free physical
base. It is needed only to enter the compact source. The stress used in
a subsequent recovery is selected from the actual perturbed kernel. -/
theorem nominalUnitChartCore_has_fiber
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (core : Set M) (inside : core⊆(chart₀).source) (x : M) (hx : x∈core) (a : Vel) (t : ℝ)
    (ha : a∈Metric.closedBall (0:Vel) Real.pi) (ht : t∈Icc (-Real.pi) Real.pi)
    (hf : ∀ l,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1)→ℝ) ∞ Sol)
    {h l : ℕ} (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin l))
    (frame : CriticalEmbedding.E l ≃ₗᵢ[ℝ] Nrm x)
    (dim : finrank ℝ (CriticalEmbedding.E h)<finrank ℝ Fibre) :
    ∃ v : Fibre,((chart₀ x,a,t),v)∈chartShell g core := by
  let p : Host₀ := (chart₀ x,a,t)
  let A := (completeObservationMap labels (Nrm x) frame).comp (C₀ p)
  obtain ⟨u,ku,unit⟩ := nominal_kernel_unit_of_dimension b c j g x (inside hx) A dim
  exact ⟨u,(nominalUnitChartCore_at_iff b «D» raw z m ρ sf θ d ds ε δ C code weight Radii
    baseField spray parameter bounded c j g core inside x hx a t ha ht
    hf solved labels frame u).mpr ⟨unit,ku⟩⟩

include b j in
/-- The native row count and the actual material tangent chart determine
the full-shape rank identity. A terminal material point suffices, including
when the ambient source manifold is allowed to be empty. -/
theorem nominalNativeOutputDimension (x : M) {h : ℕ}
    (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))) :
    finrank ℝ Fibre=finrank ℝ (CriticalEmbedding.E h)+finrank ℝ Model := by
  let hx := mem_extChartAt_source (I:=IM) x
  let eqv : Fibre ≃ₗ[ℝ] (Fin ((n+1).choose 2) → ℝ) :=
    (originalChartTensorEquiv j hx).symm.trans (originalStressCoordinates b hx)
  have rank : finrank ℝ Fibre=(n+1).choose 2 := eqv.finrank_eq.trans (by simp)
  have rows := Fintype.card_congr labels
  simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_unit] at rows
  have count := «D».heldCount
  have next (k : ℕ) : (k+1).choose 2=k.choose 2+k := by
    rw [show 2=1+1 by decide,Nat.choose_succ_succ]
    simp [add_comm]
  have arithmetic (k m h' : ℕ) (positive : 0<k)
      (held : m+1=(k-1).choose 2) (row : h'=m+(1+((2*k-1)-k))) :
      (k+1).choose 2=h'+k := by
    cases k with
    | zero => omega
    | succ t =>
      have s₀ := next t
      have s₁ := next (t+1)
      simp only [Nat.succ_sub_one] at held
      omega
  have nn : finrank ℝ Model=n := by simpa using b.equivFun.finrank_eq
  simpa only [nn,finrank_euclideanSpace_fin] using rank.trans (arithmetic n «D».beforePulse h pos count rows)

include b in
/-- The measured row has a prescribed-unit kernel vector even before it
is known to be surjective. The actual row count fixes the dimension gap,
and the normalization is in the physical metric at the original point. -/
theorem nominal_actual_kernel_has_unit
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _))
    (x : M) (hx : x∈(chart₀).source) {h : ℕ}
    (labels : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
    (F : Fibre→L[ℝ] CriticalEmbedding.E h) :
    ∃ v∈F.ker,stressMetricForm g x ((originalChartTensorEquiv j hx).symm v)
      ((originalChartTensorEquiv j hx).symm v)=1 := by
  have dim := nominalNativeOutputDimension b «D» j x labels
  have dn : finrank ℝ Model=n := by simpa using b.equivFun.finrank_eq
  have fewer : finrank ℝ (CriticalEmbedding.E h)<finrank ℝ Fibre := by omega
  obtain ⟨v,null,unit⟩ := nominal_kernel_unit_of_dimension b c j g x hx F fewer
  exact ⟨v,null,(nominalChartEnergy_original b c j g x hx v).symm.trans unit⟩

#print axioms nominal_actual_kernel_has_unit
#print axioms nominalStressCoordinate
#print axioms nominalStressCoordinate_at
#print axioms nominalStressCoordinate_continuousOn
#print axioms nominal_fixed_unit_shell_compact
#print axioms nominalUnitChartCore
#print axioms nominalUnitChartCore_compact_of_fixed_shell
#print axioms nominalUnitChartCore_compact
#print axioms nominalUnitChartCore_in_target
#print axioms nominalChartEnergy
#print axioms nominalChartEnergy_original
#print axioms nominalChartEnergy_continuousOn
#print axioms nominalChartEnergy_quadratic
#print axioms nominalUnitChartCore_compact_of_packet
#print axioms nominalUnitChartCore_at_iff
#print axioms nominalUnitChartCore_unwrapped_rows
#print axioms nominalUnitChartCore_replace_stress
#print axioms nominalUnitChartCore_has_fiber
#print axioms nominalNativeOutputDimension

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
