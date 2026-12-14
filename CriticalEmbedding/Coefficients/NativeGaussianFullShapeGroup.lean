import CriticalEmbedding.Coefficients.NativeGroupKernelSign
import CriticalEmbedding.Coefficients.NativeWeakOutputTransport
import CriticalEmbedding.Coefficients.NativeInstalledCubicRows
import CriticalEmbedding.Coefficients.NativeGaussianFullPencil
import CriticalEmbedding.Coefficients.NativeSchurCompressionTransfer
import CriticalEmbedding.Coefficients.NativeRightPairIndependence
import CriticalEmbedding.Coefficients.NativeGaussianCoreReadings
import CriticalEmbedding.Coefficients.NativeHeldTensorAgreement
import CriticalEmbedding.SignedPencils.P04.GlobalInstalledMarkElection

/-! A winning physical group in its elected room gives the true P04
shape, both right covectors, all left tensors, the full mixed normal
epimorphism and the prescribed stress sign in the terminal chart. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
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
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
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

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => IM.prod (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => UnitModel.prod 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => IM.prod 𝓘(ℝ,ℝ)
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


open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation:max "Moving" radius:arg B:arg => MovingOriginalStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation:max "UnitAt" radius:arg B:arg => movingUnitStressMarks «D» raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) g radius B
local notation:max "rawSiteₜ" P:arg p:arg a:arg => (a,((P).rawRead (p,a)).2)
local notation:max "Cmp" P:arg p:arg a:arg ha:arg imm:arg => (P).cubicCompression b p (rawSiteₜ P p a) ((P).within_support (materialRawDecode (n := n) p,a) ha) imm
local notation:max "Register" P:arg s:arg => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation:max "Forms" P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)
private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Names" => completeOutputOrder «D».beforePulse (n-1)
local notation:max "NB" imm:arg μ:arg => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation:max "TC" μ:arg => (fun x => originalGaussianTangent b (μ x).1.1)


section Program
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  materialPencilRead
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {«D» raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable {P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ}
variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x)} {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)}
  {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : Fin (finrank ℝ (CriticalEmbedding.E n →L[ℝ] ℝ))} {sign : ℝ}
  {F : RegularSignedGroupFamily (X := CriticalEmbedding.E n →L[ℝ] ℝ) (E := Fin (n-1) → ℝ) (J := Fin (4*n)) (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2))))
    (originalMaterialPivot pivot) (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}
local notation "Z" => ((Parameter×ChartSpace) × CubicKernelCoordinates (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker)
local notation "Groups" => Fin (n/(17*96))
local notation:max "Mark" w:arg => sprayMark ord (μ (w).1.2)
local notation:max "At" w:arg => rawSiteₜ P (w).1.1 (w).1.2
local notation:max "CmpAt" w:arg hx:arg => Cmp P (w).1.1 (w).1.2 hx imm
local notation:max "Target" L:arg => P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) (L).u (L).right (L).left


variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

variable {b} in
/-- The actual P04 structured rows of a complete chart jet, retaining
the previously elected pair and the normalization of every left tensor. -/
def MaterialKernelPatch.RawSignedProgram.terminalGroupTarget
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign)
      (plane := plane) (pivot := originalMaterialPivot (X := CriticalEmbedding.E n →L[ℝ] ℝ) pivot) F) (w : Z) (hw : w.1∈P.rawSource)
    (group : Groups) {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) {c : M} (chart : (μ w.1.2).1.1∈(extChartAt IM c).source)
    (jet : Model →L[ℝ] Fibre →L[ℝ] CriticalEmbedding.E h) : CubicStructuredTarget :=
  let p := w.1.1
  let x := w.1.2
  let hs := P.within_support (materialRawDecode (n := n) p,x) hw
  let change := (P.cotangentReindex (At w) hs).trans (originalChartCotangentEquiv chart)
  let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B (μ x) names frame p
  let shape := chartNamedShape j chart packet.toLinearMap
  let left := fun i => originalChartTensorEquiv j chart (P.gaussianLeftTensor b q a ha imm p x hw (L.left group w i))
  let table := fun i => fullShapeJetTableFor j metric coords (shape,jet) (change (L.u group w))
    (change (L.right group w i)) left
  physicalCubicTarget (columnsOfRealImag (table 0).1 (table 1).1)
    (columnsOfRealImag (table 0).2 (table 1).2)

variable {b} in
/-- Keep the elected angle, both right vectors, and the complete left basis in the installed equations. -/
theorem MaterialKernelPatch.RawSignedProgram.installed_rows_at_core_of_jet_distance
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign)
      (plane := plane) (pivot := originalMaterialPivot (X := CriticalEmbedding.E n →L[ℝ] ℝ) pivot) F)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (group : Groups) (v : Fin 96 → ℝ) (K : Set Z) (κ : ℝ) (core : L.gaussianCoreReadings g group v K κ)
    (sub : K⊆L.region) (w : Z) (within : w∈K) (hw : w.1∈P.rawSource)
    (gonto : Surjective (Hold (Mark w)))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) {c : M} (chart : (μ w.1.2).1.1∈(extChartAt IM c).source)
    (jet : Model →L[ℝ] Fibre →L[ℝ] CriticalEmbedding.E h)
    (distance : dist (L.terminalGroupTarget w hw group names frame j metric coords chart jet) (Target L w group)≤κ) :
    let p := w.1.1
    let x := w.1.2
    let e := P.varyingStressEquiv b q a ha p x hw imm
    let nat := P.nativeStressAtMark b p x hw imm
    let τ₁ := e ((cubicKernelCoordinatesEquiv (Cmp P q a ha imm).ker).symm w.2)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B (μ x) names frame p
    let change := (P.cotangentReindex (At w) (P.within_support (materialRawDecode (n := n) p,x) hw)).trans (originalChartCotangentEquiv chart)
    let actual := fun i => originalChartTensorEquiv j chart (P.gaussianLeftTensor b q a ha imm p x hw (L.left group w i))
    InstalledCubicRowsAt j metric coords (chartNamedShape j chart packet.toLinearMap) jet
      (originalChartTensorEquiv j chart (nat τ₁).val) sign (change (L.u group w)) (fun i => change (L.right group w i)) actual := by
  intro p x e nat τ₁ packet change₁ actual
  let C₁ := CmpAt w hw
  let W₁ := Forms P (At w)
  let hs := P.within_support (materialRawDecode (n := n) p,x) hw
  let cot := P.cotangentReindex (At w) hs
  let change := cot.trans (originalChartCotangentEquiv chart)
  let shape := chartNamedShape j chart packet.toLinearMap
  let u := L.u group w
  let right := L.right group w
  let enc := cubicKernelCoordinatesEquiv (Cmp P q a ha imm).ker
  let left (i : Fin 96) : C₁.ker := e (enc.symm (L.left group w i))
  let hreg := sub within
  have invoice := (core w within).choose_spec
  have price := invoice.1
  have normal := invoice.2.1
  have onto₁ : Surjective C₁ := invoice.2.2.2.2.2.choose
  have material := (L.physical w hreg).choose_spec.1
  have roots := P.marked_kernel_rows b q a ha p x hw imm w.2 sign plane
    (originalMaterialPivot (X:=CriticalEmbedding.E n →L[ℝ] ℝ) pivot)
    (fun j => L.u j w) (fun j => L.right j w) (fun j => L.left j w) material group
  have square₀ := RegularSignedGroupFamily.square_at_group (W := Forms P (rawSiteₜ P q a))
    (C := Cmp P q a ha imm) F group
  have square : finrank ℝ C₁.ker=finrank ℝ Cov := e.finrank_eq.symm.trans square₀
  have pencil :=
    P.gaussian_full_shape_pencil b width spray p x hw imm onto₁ gonto names frame j chart
  have surj := pencil.1
  let move := pencil.2.choose
  have carried := pencil.2.choose_spec.1
  have pair := pencil.2.choose_spec.2
  have same : (move τ₁).val=originalChartTensorEquiv j chart (nat τ₁).val :=
    (carried τ₁).trans (congrArg (originalChartTensorEquiv j chart)
      (P.heldTensor_eq_native_at_mark b (p,x) hw imm τ₁))
  have signed : 0<sign*kernelForm W₁ C₁ τ₁ u u :=
    P.signed_kernel_at b q a ha p x hw imm w.2 sign plane
      (originalMaterialPivot (X:=CriticalEmbedding.E n →L[ℝ] ℝ) pivot)
      (fun j => L.u j w) (fun j => L.right j w) (fun j => L.left j w) material group
  let T := plane⊓(originalMaterialPivot (X := CriticalEmbedding.E n →L[ℝ] ℝ) pivot).read.ker
  have sameChart : (originalChartCotangentEquiv (P.material_source x hs)).symm = cot := by
    apply LinearEquiv.ext
    intro a'
    apply ContinuousLinearMap.ext
    intro v'
    unfold cot MaterialKernelPatch.cotangentReindex
    rfl
  have samePair (a' c' : Cov) (Q : C₁.ker) :
      pencilAt W₁ C₁ a' c' Q = mixedStressCovector j (change a') (change c') (move Q).val := by
    exact (pair Q a' c').trans (congrArg
      (fun D₁ : Cov ≃ₗ[ℝ] _ => mixedStressCovector j
        ((originalChartCotangentEquiv chart) (D₁ a')) ((originalChartCotangentEquiv chart) (D₁ c'))
        (move Q).val) sameChart)
  have inputs :=
    original_mixed_group_geometry W₁ C₁ j shape change move samePair
      square T u normal roots.1 τ₁ sign signed right roots.2.1 (L.rightPair_independent w hreg group) left roots.2.2.2 roots.2.2.1
  have dim := inputs.1
  have sgn := inputs.2.1
  have right_null := inputs.2.2.1
  have left_null := inputs.2.2.2.1
  have ind_r := inputs.2.2.2.2.1
  have ind_l := inputs.2.2.2.2.2.1
  have norm := inputs.2.2.2.2.2.2
  rw [same] at sgn
  let left₁ (i : Fin 96) := (move (left i)).val
  have tensor_eq (i : Fin 96) : left₁ i=originalChartTensorEquiv j chart
      (P.gaussianLeftTensor b q a ha imm p x hw (L.left group w i)) :=
    (carried (left i)).trans (congrArg (originalChartTensorEquiv j chart)
      (P.gaussianLeftTensor_eq_heldTensor b q a ha imm p x hw (L.left group w i)).symm)
  have sameLeft : left₁=actual := funext tensor_eq
  have actual_null : ∀ i,actual i∈shape.ker ∧ ∀ v,mixedStressCovector j (change u) v (actual i)=0 := by
    rw [←sameLeft]
    exact left_null
  have actual_independent : LinearIndependent ℝ actual := by
    rw [←sameLeft]
    exact ind_l
  let table := fun i => fullShapeJetTableFor j metric coords (shape,jet) (change u) (change (right i)) actual
  let U := columnsOfRealImag (table 0).1 (table 1).1
  let A := columnsOfRealImag (table 0).2 (table 1).2
  have close : dist (physicalCubicTarget U A) (Target L w group)≤κ := distance
  have minor := (gaussianSuccessWindow_physical U A v).mp (price (Metric.mem_closedBall.mpr close))
  exact ⟨surj,dim,sgn,right_null,actual_null,ind_r,actual_independent,norm,minor.1,v,minor.2⟩

variable {b} in
/-- Membership in the previously purchased structured ball suffices on
the original room. The input distance is for the actual complete jet;
all the other clauses of installed success are derived here from the
one signed group, in its true metric and chart. -/
theorem MaterialKernelPatch.RawSignedProgram.installed_at_core_of_jet_distance
    (L : P.RawSignedProgram b q a ha imm (onto := onto) (τ := τ) (sign := sign)
      (plane := plane) (pivot := originalMaterialPivot (X := CriticalEmbedding.E n →L[ℝ] ℝ) pivot) F)
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (group : Groups) (v : Fin 96 → ℝ) (K : Set Z) (κ : ℝ) (core : L.gaussianCoreReadings g group v K κ)
    (sub : K⊆L.region) (w : Z) (within : w∈K) (hw : w.1∈P.rawSource)
    (gonto : Surjective (Hold (Mark w)))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) {c : M} (chart : (μ w.1.2).1.1∈(extChartAt IM c).source)
    (jet : Model →L[ℝ] Fibre →L[ℝ] CriticalEmbedding.E h)
    (distance : dist (L.terminalGroupTarget w hw group names frame j metric coords chart jet) (Target L w group)≤κ) :
    let p := w.1.1
    let x := w.1.2
    let e := P.varyingStressEquiv b q a ha p x hw imm
    let nat := P.nativeStressAtMark b p x hw imm
    let τ₁ := e ((cubicKernelCoordinatesEquiv (Cmp P q a ha imm).ker).symm w.2)
    let packet := gaussianValuePacket «D» raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B (μ x) names frame p
    InstalledCubicSuccess j metric coords (chartNamedShape j chart packet.toLinearMap) jet
      (originalChartTensorEquiv j chart (nat τ₁).val) sign := by
  intro p x e nat τ₁ packet
  let hs := P.within_support (materialRawDecode (n := n) p,x) hw
  let move := (P.cotangentReindex (At w) hs).trans (originalChartCotangentEquiv chart)
  let actual (i : Fin 96) := originalChartTensorEquiv j chart
    (P.gaussianLeftTensor b q a ha imm p x hw (L.left group w i))
  exact ⟨move (L.u group w),fun i => move (L.right group w i),actual,
    L.installed_rows_at_core_of_jet_distance (g := g) width spray group v K κ core sub w within hw gonto
      names frame j metric coords chart jet distance⟩


end Program

#print axioms MaterialKernelPatch.RawSignedProgram.terminalGroupTarget
#print axioms MaterialKernelPatch.RawSignedProgram.installed_rows_at_core_of_jet_distance
#print axioms MaterialKernelPatch.RawSignedProgram.installed_at_core_of_jet_distance

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
