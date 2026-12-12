import CriticalEmbedding.Coefficients.NativeMarkedStressSections
import CriticalEmbedding.Coefficients.NativeFixedValueDirectionField

/-! Original marked stress coordinates throughout the raw parameter
neighborhood. The base of each tensor, its kernel membership and the
parameter producing its compression are all part of the same point. -/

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

private theorem local_section_from_recovery {T V E Y L : Type*}
    [TopologicalSpace T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y] [TopologicalSpace L]
    (π : T × V → Y) (place : T → L) (foot : Y → L) (w : T × V)
    (spec : LocalMarkSectionAt place w.1) (co : Continuous foot)
    (hit : foot (π w)=place w.1)
    (R : T → E →L[ℝ] V) (cr : Continuous R) (A : Y → E) (ca : ContinuousAt A (π w))
    (read : R w.1 (A (π w))=w.2)
    (decode : ∀ t y,place t=foot y → π (t,R t (A y))=y) :
    LocalMarkSectionAt π w := by
  obtain ⟨lift,cl,center,back⟩ := spec
  rw [← hit] at cl center back
  let pick (y : Y) := lift (foot y)
  let value (y : Y) := R (pick y) (A y)
  have cm : ContinuousAt pick (π w) := cl.comp co.continuousAt
  have atCenter : pick (π w)=w.1 := center
  have cv : ContinuousAt value (π w) := (cr.continuousAt.comp cm).clm_apply ca
  refine ⟨fun y => (pick y,value y),cm.prodMk cv,Prod.ext atCenter ?_,?_⟩
  · change R (pick (π w)) (A (π w))=w.2
    rw [atCenter]
    exact read
  · have back' : ∀ᶠ y in 𝓝 (π w),place (pick y)=foot y := co.continuousAt.eventually back
    exact back'.mono fun y hy => decode (pick y) y hy

private theorem continuous_in_open_chart {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e : OpenPartialHomeomorph Y Z) (f : X → Y) (inside : ∀ x,f x∈e.source)
    (g : X → Z) (cg : Continuous g) (rep : ∀ x,e (f x)=g x) : Continuous f := by
  have eq : e ∘ f=g := funext rep
  apply continuous_iff_continuousAt.mpr
  intro x
  have pre : f ⁻¹' e.source∈𝓝 x := Filter.Eventually.of_forall inside
  apply (e.continuousAt_iff_continuousAt_comp_left pre).mpr
  rw [eq]
  exact cg.continuousAt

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

/-- Total marked space over rotations. The topology is induced from
the rotation, the genuine original stress bundle, and the physical
angular and closed pulse marks. -/
abbrev MovingOriginalStressMarks (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr) :=
  {w : Parameter × (TotalSpace SF (fun x : M => Old x) × Angles × Icc lo hi) //
    w.2.1.snd∈materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)
      radius B (materialRawDecode (n := n) w.1) (w.2.1.proj,w.2.2)}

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

private local instance movingMarkFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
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

/-- The central ordered coordinates are fixed while the original graph
and the original frame move with the raw parameter and material mark. -/
def MaterialKernelPatch.movingStressChart (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (t : Parameter×ChartSpace) :
    Coords q a ha imm →L[ℝ] StressModel :=
  let e₀ := P.augmentedKernelEquiv b (P.signedMarkInput q a) (P.signedMarkInput_in q a ha) imm
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  (P.kernelStressFrame t.1 t.2).comp (enc.symm.trans e₀.symm).toContinuousLinearEquiv.toContinuousLinearMap

theorem MaterialKernelPatch.movingStressChart_read (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (t : Parameter×ChartSpace) (ht : t∈P.rawSource)
    (v : Coords q a ha imm) :
    let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
    let e := P.varyingStressEquiv b q a ha t.1 t.2 ht imm
    let native := P.nativeStressAtMark b t.1 t.2 ht imm
    let hs := P.within_support (materialRawDecode (n := n) t.1,t.2) ht
    P.ambient t.2 hs (native (e (enc.symm v))).val=P.movingStressChart b q a ha imm t v :=
  P.kernelStressFrame_realizes b t.1 t.2 ht imm _

theorem MaterialKernelPatch.movingStressChart_smooth (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : ContDiffOn ℝ ∞ (P.movingStressChart b q a ha imm) P.rawSource := by
  have inc : ContDiffOn ℝ ∞ (fun t : Parameter×ChartSpace => P.inclusion t.2) P.rawSource :=
    P.inclusion_smooth.comp contDiffOn_snd (fun t ht => P.within_support (materialRawDecode (n := n) t.1,t.2) ht)
  have frames : ContDiffOn ℝ ∞ (fun t : Parameter×ChartSpace => P.kernelStressFrame t.1 t.2) P.rawSource :=
    inc.clm_comp (contDiffOn_const.clm_comp (contDiffOn_const.add (contDiffOn_const.clm_comp P.raw_submersion.2.1.fst)))
  exact frames.clm_comp contDiffOn_const

theorem MaterialKernelPatch.movingStressChart_injective (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (t : Parameter×ChartSpace) (ht : t∈P.rawSource) :
    Injective (P.movingStressChart b q a ha imm t) := by
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  let e := P.varyingStressEquiv b q a ha t.1 t.2 ht imm
  let native := P.nativeStressAtMark b t.1 t.2 ht imm
  let hs := P.within_support (materialRawDecode (n := n) t.1,t.2) ht
  intro v w eq
  apply enc.symm.injective
  apply e.injective
  apply native.injective
  apply Subtype.ext
  apply (P.ambient t.2 hs).injective
  exact (P.movingStressChart_read b q a ha imm t ht v).trans (eq.trans (P.movingStressChart_read b q a ha imm t ht w).symm)

def MaterialKernelPatch.movingStressRecovery (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (t : Parameter×ChartSpace) :
    StressModel →L[ℝ] Coords q a ha imm :=
  ProbeRetraction.retract (NativeNormalCoefficients.coordinatePairing StressModel) (P.movingStressChart b q a ha imm t)

theorem MaterialKernelPatch.movingStressRecovery_smooth (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : ContDiffOn ℝ ∞ (P.movingStressRecovery b q a ha imm) P.rawSource := by
  intro t ht
  exact (ProbeRetraction.retract_smoothAt _ NativeNormalCoefficients.coordinatePairing_pos _
    t ((P.movingStressChart_smooth b q a ha imm).contDiffAt (P.raw_submersion.1.mem_nhds ht))
    (P.movingStressChart_injective b q a ha imm t ht)).contDiffWithinAt

def MaterialKernelPatch.movingStressMarkMap (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : (P.rawSource × Coords q a ha imm) → Moving := fun w =>
  let t := w.1.val
  let e := P.varyingStressEquiv b q a ha t.1 t.2 w.1.property imm
  let native := P.nativeStressAtMark b t.1 t.2 w.1.property imm
  let Q := native (e ((cubicKernelCoordinatesEquiv _).symm w.2))
  let k := NativeAt t.2
  ⟨(t.1,(TotalSpace.mk' SF (E := fun x : M => Old x) k.1 Q.val,k.2)),Q.property⟩

/-- Read back the numerical coordinate of every tensor in an admitted
moving chart, and in particular that of the center itself. -/
theorem MaterialKernelPatch.movingStressMarkMap_recover (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (w : P.rawSource × Coords q a ha imm) :
    let y := P.movingStressMarkMap b q a ha imm w
    P.movingStressRecovery b q a ha imm w.1.val (P.originalStressAnchor y.val.2.1)=w.2 := by
  intro y
  let t := w.1.val
  let hs := P.within_support (materialRawDecode (n := n) t.1,t.2) w.1.property
  have eq : P.originalStressAnchor y.val.2.1=P.movingStressChart b q a ha imm t w.2 :=
    (P.originalStressAnchor_apply t.2 hs y.val.2.1.snd).trans (P.movingStressChart_read b q a ha imm t w.1.property w.2)
  rw [eq]
  exact ProbeRetraction.retract_left _ NativeNormalCoefficients.coordinatePairing_pos _
    (P.movingStressChart_injective b q a ha imm t w.1.property) w.2

/-- A base lift represents the whole original kernel above that base.
Both the tensor and its raw parameter agree, including at pulse endpoints. -/
theorem MaterialKernelPatch.movingStressMarkMap_decode (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (t : P.rawSource) (y : Moving) (hit : Place t.val=Foot y) :
    P.movingStressMarkMap b q a ha imm (t,P.movingStressRecovery b q a ha imm t.val (P.originalStressAnchor y.val.2.1))=y := by
  obtain ⟨⟨p,⟨⟨u,v⟩,ang,time⟩⟩,mem⟩ := y
  have ep : t.val.1=p := congrArg Prod.fst hit
  have eu : (μ t.val.2).1.1=u := congrArg (fun b : Parameter×Marks => b.2.1) hit
  have eang : (μ t.val.2).2=ang := congrArg (fun b : Parameter×Marks => b.2.2.1) hit
  have etime : sprayPulse lo hi ord (μ t.val.2).1.2=time := congrArg (fun b : Parameter×Marks => b.2.2.2) hit
  subst p
  subst u
  subst ang
  subst time
  let t' := t.val
  let k := NativeAt t'.2
  let Q : NativeKer radius B (materialRawDecode (n := n) t'.1) k := ⟨v,mem⟩
  let e := P.varyingStressEquiv b q a ha t'.1 t'.2 t.property imm
  let native := P.nativeStressAtMark b t'.1 t'.2 t.property imm
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  let v' := enc (e.symm (native.symm Q))
  have tensor : native (e (enc.symm v'))=Q := by simp only [v',enc.symm_apply_apply,e.apply_symm_apply,native.apply_symm_apply]
  let π := P.movingStressMarkMap b q a ha imm
  let target : Moving := ⟨(t'.1,(TotalSpace.mk' SF (E := fun u : M => Old u) k.1 v,k.2)),mem⟩
  have fwd : π (t,v')=target := by
    apply Subtype.ext
    exact congrArg (fun S : NativeKer radius B (materialRawDecode (n := n) t'.1) k =>
      (t'.1,(TotalSpace.mk' SF (E := fun u : M => Old u) k.1 S.val,k.2))) tensor
  have recovered := P.movingStressMarkMap_recover b q a ha imm (t,v')
  change P.movingStressRecovery b q a ha imm t.val (P.originalStressAnchor (π (t,v')).val.2.1)=v' at recovered
  rw [fwd] at recovered
  change π (t,P.movingStressRecovery b q a ha imm t.val (P.originalStressAnchor target.val.2.1))=target
  rw [recovered,fwd]

/-- A genuine continuous local right section, joint in the physical
mark, tensor, and original raw parameter. -/
theorem MaterialKernelPatch.moving_stress_mark_section (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (w : P.rawSource × Coords q a ha imm) :
    LocalMarkSectionAt (P.movingStressMarkMap b q a ha imm) w := by
  let π := P.movingStressMarkMap b q a ha imm
  let y₀ := π w
  let foot (y : Moving) := Foot y
  have pr : Continuous (fun y : Moving => y.val.2.1) := continuous_snd.fst.comp continuous_subtype_val
  have co : Continuous foot := (continuous_fst.comp continuous_subtype_val).prodMk
    (((FiberBundle.continuous_proj SF (fun x : M => Old x)).comp pr).prodMk
      (continuous_snd.snd.comp continuous_subtype_val))
  have identitySection : LocalMarkSectionAt (id : Parameter → Parameter) w.1.val.1 :=
    ⟨id,continuousAt_id,rfl,Filter.Eventually.of_forall fun _ => rfl⟩
  let hs := P.within_support (materialRawDecode (n := n) w.1.val.1,w.1.val.2) w.1.property
  have spec := identitySection.prod (P.original_mark_section w.1.val.2 hs)
  have sectionAt := local_section_on_open (fun t : Parameter×ChartSpace => Place t)
    P.raw_submersion.1 w.1 spec
  have ca : ContinuousAt (fun y : Moving => P.originalStressAnchor y.val.2.1) y₀ :=
    (P.originalStressAnchor_continuousAt y₀.val.2.1 (P.anchor_mem _ hs)).comp pr.continuousAt
  exact local_section_from_recovery π (fun t : P.rawSource => Place t.val) foot w sectionAt co rfl
    (fun t : P.rawSource => P.movingStressRecovery b q a ha imm t.val)
    ((P.movingStressRecovery_smooth b q a ha imm).continuousOn.comp_continuous
      continuous_subtype_val (fun t => t.property))
    (fun y : Moving => P.originalStressAnchor y.val.2.1) ca
    (P.movingStressMarkMap_recover b q a ha imm w) (P.movingStressMarkMap_decode b q a ha imm)

/-- Track each actual stress in the tensor bundle while moving the
raw parameter. No differentiability of a pulse inverse is needed. -/
theorem MaterialKernelPatch.movingStressMarkMap_continuous (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) : Continuous (P.movingStressMarkMap b q a ha imm) := by
  let X := P.rawSource × Coords q a ha imm
  let π := P.movingStressMarkMap b q a ha imm
  let t (w : X) := w.1.val
  let T := trivializationAt SF (fun x : M => Old x) P.anchor
  have ct : Continuous t := continuous_subtype_val.comp continuous_fst
  have supported (w : X) := P.within_support (materialRawDecode (n := n) (t w).1,(t w).2) w.1.property
  have cm : Continuous (fun w : X => μ (t w).2) := P.mark_smooth.continuousOn.comp_continuous ct.snd supported
  have pulse : Continuous (sprayPulse lo hi ord) := by
    apply Continuous.subtype_mk
    exact continuous_const.add (continuous_const.mul continuous_subtype_val)
  have marks : Continuous (fun w : X => NativeAt (t w).2) := cm.fst.fst.prodMk (cm.snd.prodMk (pulse.comp cm.fst.snd))
  have coords : Continuous (fun w : X => P.movingStressChart b q a ha imm (t w) w.2) :=
    ((P.movingStressChart_smooth b q a ha imm).continuousOn.comp_continuous ct (fun w => w.1.property)).clm_apply continuous_snd
  let tensor (w : X) := (π w).val.2.1
  have rep (w : X) : T (tensor w)=((NativeAt (t w).2).1,P.anchor_model.symm (P.movingStressChart b q a ha imm (t w) w.2)) := by
    have ht := P.anchor_mem (t w).2 (supported w)
    refine Prod.ext (T.coe_fst (T.mem_source.mpr ht)) ?_
    apply P.anchor_model.injective
    rw [P.anchor_model.apply_symm_apply]
    exact (P.ambient_eq _ (supported w) (tensor w).snd).symm.trans (P.movingStressChart_read b q a ha imm (t w) w.1.property w.2)
  have tc : Continuous tensor := continuous_in_open_chart T.toOpenPartialHomeomorph tensor
    (fun u => T.mem_source.mpr (P.anchor_mem (t u).2 (supported u)))
    (fun w : X => ((NativeAt (t w).2).1,P.anchor_model.symm (P.movingStressChart b q a ha imm (t w) w.2)))
    (marks.fst.prodMk (P.anchor_model.symm.continuous.comp coords)) rep
  exact (ct.fst.prodMk (tc.prodMk marks.snd)).subtype_mk _

end MaterialPatchProofs

#print axioms MaterialKernelPatch.movingStressMarkMap_decode
#print axioms MaterialKernelPatch.moving_stress_mark_section
#print axioms MaterialKernelPatch.movingStressMarkMap_continuous

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
