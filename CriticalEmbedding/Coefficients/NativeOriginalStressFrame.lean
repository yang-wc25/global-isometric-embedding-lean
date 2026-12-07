import CriticalEmbedding.Coefficients.NativeFullGroupNeighborhood
import CriticalEmbedding.Coefficients.NativeSmoothNormalCoefficients

/-! The coefficients of the continued stress are recovered in the
anchor trivialization of the original stress bundle. A free coefficient
vector and the original total-space stress determine each other at
every admitted mark of the elected patch. -/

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

private local instance originalFrameFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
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

/-- Polar readings determine the underlying original tensor and hence
the apparently chosen map to the physical kernel. -/
theorem MaterialKernelPatch.nativeStressAtMark_eq_tensor
    (q : Parameter) (x : ChartSpace) (hx : (q,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (Q : (AtCompression q x hx imm).ker) :
    let s := MarkAt q x
    let hs := P.within_support (materialRawDecode q,x) hx
    (P.nativeStressAtMark b q x hx imm Q).val=P.heldTensor b s hs Q.val := by
  intro s hs
  let p := (μ x).1.1
  let cot := P.cotangentReindex s hs
  have reads := (P.compression_pencil_reads b q s hx imm).choose_spec.1 Q
  apply HeldPencil.bilinear_injective (Stress.referenceNormalSprayStressQuadratic IM M p)
    (Stress.referenceNormalSprayStressQuadratic_spec (I := IM) (M := M) p).1
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := cot.surjective u
  obtain ⟨v,rfl⟩ := cot.surjective v
  exact (reads u v).symm.trans (P.heldTensor_read b s hs Q.val u v)

/-- The actual graph is evaluated in the fixed anchor of the original
bundle. The two summands insert the model kernel and its graph into
the domain of the elected held map. -/
def MaterialKernelPatch.kernelStressFrame (q : Parameter) (x : ChartSpace) : ModelKer P →L[ℝ] StressModel :=
  let i := ContinuousLinearMap.inl ℝ (ModelKer P) (ModelKer P)ᗮ
  let j := ContinuousLinearMap.inr ℝ (ModelKer P) (ModelKer P)ᗮ
  (P.inclusion x).comp ((Split P).toContinuousLinearMap.comp (i+j.comp (P.rawRead (q,x)).1))

theorem MaterialKernelPatch.kernelStressFrame_apply (q : Parameter) (x : ChartSpace) (v : ModelKer P) :
    P.kernelStressFrame q x v=P.inclusion x ((Split P) (v,(P.rawRead (q,x)).1 v)) := by
  apply congrArg (P.inclusion x)
  apply congrArg (Split P)
  exact Prod.ext (add_zero _) (zero_add _)

theorem MaterialKernelPatch.kernelStressFrame_realizes
    (q : Parameter) (x : ChartSpace) (hx : (q,x)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (t : ModelKer P) :
    let hs := P.within_support (materialRawDecode q,x) hx
    let e := P.augmentedKernelEquiv b (P.signedMarkInput q x) (P.signedMarkInput_in q x hx) imm
    P.ambient x hs (P.nativeStressAtMark b q x hx imm (e t)).val=P.kernelStressFrame q x t := by
  intro hs e
  let s := MarkAt q x
  rw [P.nativeStressAtMark_eq_tensor]
  change P.ambient x hs (P.heldCoord x hs ((P.formEquiv b s hs).symm (e t).val)).val=_
  rw [P.inclusion_eq,P.kernelStressFrame_apply]
  have expressed : (e t).val=P.formEquiv b s hs ((Split P) (t,(P.rawRead (q,x)).1 t)) := rfl
  rw [expressed,LinearEquiv.symm_apply_apply]

theorem MaterialKernelPatch.kernelStressFrame_smooth (q : Parameter) :
    ContDiffOn ℝ ∞ (P.kernelStressFrame q) {x | (q,x)∈P.rawSource} := by
  let U : Set ChartSpace := {x | (q,x)∈P.rawSource}
  have chart : ContDiffOn ℝ ∞ (fun x => P.rawRead (q,x)) U :=
    P.raw_submersion.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ h => h)
  have inc := P.inclusion_smooth.mono (show U⊆P.support from fun x h => P.within_support (materialRawDecode q,x) h)
  exact inc.clm_comp (contDiffOn_const.clm_comp (contDiffOn_const.add (contDiffOn_const.clm_comp chart.fst)))

/-- The same fixed coordinates used in a full signed-group
neighborhood, with values now in the anchor of the physical bundle. -/
def MaterialKernelPatch.originalStressChart (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (x : ChartSpace) :
    CubicKernelCoordinates (AtCompression q a ha imm).ker →L[ℝ] StressModel :=
  let e := P.augmentedKernelEquiv b (P.signedMarkInput q a) (P.signedMarkInput_in q a ha) imm
  let encode := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  (P.kernelStressFrame q x).comp (encode.symm.trans e.symm).toContinuousLinearEquiv.toContinuousLinearMap

theorem MaterialKernelPatch.originalStressChart_realizes
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (x : ChartSpace) (hx : (q,x)∈P.rawSource)
    (v : CubicKernelCoordinates (AtCompression q a ha imm).ker) :
    let encode := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
    let e := P.stress_between_marks b q a ha x hx imm
    let native := P.nativeStressAtMark b q x hx imm
    let hs := P.within_support (materialRawDecode q,x) hx
    P.ambient x hs (native (e (encode.symm v))).val=P.originalStressChart b q a ha imm x v :=
  P.kernelStressFrame_realizes b q x hx imm _

theorem MaterialKernelPatch.originalStressChart_injective
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (x : ChartSpace) (hx : (q,x)∈P.rawSource) :
    Injective (P.originalStressChart b q a ha imm x) := by
  let encode := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  let e := P.stress_between_marks b q a ha x hx imm
  let native := P.nativeStressAtMark b q x hx imm
  let hs := P.within_support (materialRawDecode q,x) hx
  intro v w eq
  apply encode.symm.injective
  apply e.injective
  apply native.injective
  apply Subtype.ext
  apply (P.ambient x hs).injective
  exact (P.originalStressChart_realizes b q a ha imm x hx v).trans
    (eq.trans (P.originalStressChart_realizes b q a ha imm x hx w).symm)

theorem MaterialKernelPatch.originalStressChart_smooth
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    ContDiffOn ℝ ∞ (P.originalStressChart b q a ha imm) {x | (q,x)∈P.rawSource} :=
  (P.kernelStressFrame_smooth q).clm_comp contDiffOn_const

/-- Recover the numerical stress from the actual anchor coordinate of
a physical tensor. The map is defined on the entire anchor space. -/
def MaterialKernelPatch.originalStressRecovery (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) (x : ChartSpace) :
    StressModel →L[ℝ] CubicKernelCoordinates (AtCompression q a ha imm).ker :=
  ProbeRetraction.retract (NativeNormalCoefficients.coordinatePairing StressModel) (P.originalStressChart b q a ha imm x)

theorem MaterialKernelPatch.originalStressRecovery_smooth
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    ContDiffOn ℝ ∞ (P.originalStressRecovery b q a ha imm) {x | (q,x)∈P.rawSource} := by
  have op : IsOpen {x | (q,x)∈P.rawSource} := P.raw_submersion.1.preimage (continuous_const.prodMk continuous_id)
  intro x hx
  exact (ProbeRetraction.retract_smoothAt _ NativeNormalCoefficients.coordinatePairing_pos
    (P.originalStressChart b q a ha imm) x ((P.originalStressChart_smooth b q a ha imm).contDiffAt (op.mem_nhds hx))
      (P.originalStressChart_injective b q a ha imm x hx)).contDiffWithinAt

theorem MaterialKernelPatch.originalStressRecovery_read
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (x : ChartSpace) (hx : (q,x)∈P.rawSource)
    (Q : NativeKer radius B (materialRawDecode q) (sprayMark ord (μ x))) :
    let e := P.stress_between_marks b q a ha x hx imm
    let native := P.nativeStressAtMark b q x hx imm
    let encode := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
    let hs := P.within_support (materialRawDecode q,x) hx
    P.originalStressRecovery b q a ha imm x (P.ambient x hs Q.val)=encode (e.symm (native.symm Q)) := by
  intro e native encode hs
  let v := encode (e.symm (native.symm Q))
  have atv := P.originalStressChart_realizes b q a ha imm x hx v
  have recover : native (e (encode.symm v))=Q := by
    dsimp only [v]
    rw [encode.symm_apply_apply,e.apply_symm_apply,native.apply_symm_apply]
  change P.ambient x hs (native (e (encode.symm v))).val=_ at atv
  rw [recover] at atv
  rw [atv]
  exact ProbeRetraction.retract_left _ NativeNormalCoefficients.coordinatePairing_pos _
    (P.originalStressChart_injective b q a ha imm x hx) v

end Patch

#print axioms MaterialKernelPatch.originalStressChart_realizes
#print axioms MaterialKernelPatch.originalStressRecovery_smooth
#print axioms MaterialKernelPatch.originalStressRecovery_read

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
