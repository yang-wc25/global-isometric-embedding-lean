import CriticalEmbedding.Coefficients.NativeWeakOutputTransport
import CriticalEmbedding.Coefficients.NativeInstalledCubicRows
import CriticalEmbedding.Coefficients.NativeGaussianFullPencil
import CriticalEmbedding.Coefficients.NativeSchurCompressionTransfer
import CriticalEmbedding.Coefficients.NativeRightPairIndependence
import CriticalEmbedding.Coefficients.NativeGaussianBufferedRooms
import CriticalEmbedding.SignedPencils.P04.GlobalInstalledMarkElection

/-! A winning physical group in its elected room gives the true P04
shape, both right covectors, all left tensors, the full mixed normal
epimorphism and the prescribed stress sign in the terminal chart. -/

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


open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation "Moving" radius B => MovingOriginalStressMarks D raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) radius B
local notation "UnitAt" radius B => movingUnitStressMarks D raw z m ρ sf θ d ds ε δ C code (f := f)
  (lo := lo) (hi := hi) g radius B
local notation "S" P p a => (a,((P).rawRead (p,a)).2)
local notation "Cmp" P p a ha imm => (P).cubicCompression b p (S P p a) ((P).within_support (materialRawDecode p,a) ha) imm
local notation "Register" P s => Submodule.span ℝ (Set.range ((P).cubicBeta s))
local notation "Forms" P s => materialCubicHeld ((P).cubicOperator b s)
private local instance formGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation "Names" => completeOutputOrder D.beforePulse (n-1)
local notation "NB" imm μ => (fun x => originalGaussianBasis (f := f) imm (μ x).1.1)
local notation "TC" μ => (fun x => originalGaussianTangent b (μ x).1.1)


section Program
variable {D raw z m ρ sf θ d ds ε δ C code} {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr}
  {μ : ChartSpace → UnitMark} {P : Patch ord radius B μ} {q : Parameter} {a : ChartSpace} {ha : (q,a)∈P.rawSource}
  {imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)} {onto : Surjective (Cmp P q a ha imm)}
  {τ : (Cmp P q a ha imm).ker} {plane : Submodule ℝ Cov} {pivot : Fin (finrank ℝ Cov)} {sign : ℝ}
  {F : RegularSignedGroupFamily (Forms P (S P q a)) (Cmp P q a ha imm) onto τ sign plane (Register P (S P q a))
    (originalMaterialPivot pivot) (P.cubicBeta (S P q a)) (P.cubicMask (S P q a)) n}
local notation "Z" => ((Parameter×ChartSpace) × CubicKernelCoordinates (Cmp P q a ha imm).ker)
local notation "Groups" => Fin (n/(17*96))
local notation "Mark" w:arg => sprayMark ord (μ (w).1.2)
local notation "At" w:arg => S P (w).1.1 (w).1.2
local notation "CmpAt" w:arg hx:arg => Cmp P (w).1.1 (w).1.2 hx imm
local notation "Target" L:arg => P.continuedGaussianTarget b q a ha imm Names (NB imm μ) (TC μ) (L).u (L).right (L).left


variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

variable {b} in
/-- The actual P04 structured rows of a complete chart jet, retaining
the previously elected pair and the normalization of every left tensor. -/
def MaterialKernelPatch.RawSignedProgram.terminalGroupTarget
    (L : P.RawSignedProgram b q a ha imm F) (w : Z) (hw : w.1∈P.rawSource)
    (group : Groups) {h r : ℕ} (names : Fin h ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin r))
    (frame : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ w.1.2).1.1)
    (j : Fibre ≃ₗ[ℝ] SymmetricSquare Model) (metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre)
    (coords : Basis (Fin n) ℝ Model) {c : M} (chart : (μ w.1.2).1.1∈(extChartAt IM c).source)
    (jet : Model →L[ℝ] Fibre →L[ℝ] CriticalEmbedding.E h) : CubicStructuredTarget :=
  let p := w.1.1
  let x := w.1.2
  let hs := P.within_support (materialRawDecode p,x) hw
  let change := (P.cotangentReindex (At w) hs).trans (originalChartCotangentEquiv chart)
  let packet := gaussianValuePacket D raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B (μ x) names frame p
  let shape := chartNamedShape j chart packet.toLinearMap
  let left := fun i => originalChartTensorEquiv j chart (P.gaussianLeftTensor b q a ha imm p x hw (L.left group w i))
  let table := fun i => fullShapeJetTableFor j metric coords (shape,jet) (change (L.u group w))
    (change (L.right group w i)) left
  physicalCubicTarget (columnsOfRealImag (table 0).1 (table 1).1)
    (columnsOfRealImag (table 0).2 (table 1).2)

variable {b} in
/-- Keep the elected angle, both right vectors, and the complete left basis in the installed equations. -/
theorem MaterialKernelPatch.RawSignedProgram.installed_rows_at_core_of_jet_distance
    (L : P.RawSignedProgram b q a ha imm F)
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
    let change := (P.cotangentReindex (At w) (P.within_support (materialRawDecode p,x) hw)).trans (originalChartCotangentEquiv chart)
    let actual := fun i => originalChartTensorEquiv j chart (P.gaussianLeftTensor b q a ha imm p x hw (L.left group w i))
    InstalledCubicRowsAt j metric coords (chartNamedShape j chart packet.toLinearMap) jet
      (originalChartTensorEquiv j chart (nat τ₁).val) sign (change (L.u group w)) (fun i => change (L.right group w i)) actual := by
  intro p x e nat τ₁ packet change₁ actual
  let C₁ := CmpAt w hw
  let W₁ := Forms P (At w)
  let hs := P.within_support (materialRawDecode p,x) hw
  let cot := P.cotangentReindex (At w) hs
  let change := cot.trans (originalChartCotangentEquiv chart)
  let shape := chartNamedShape j chart packet.toLinearMap
  let u := L.u group w
  let right := L.right group w
  let enc := cubicKernelCoordinatesEquiv (Cmp P q a ha imm).ker
  let left (i : Fin 96) : C₁.ker := e (enc.symm (L.left group w i))
  let hreg := sub within
  obtain ⟨_,price,normal,_,_,_,onto₁,_,_⟩ := core w within
  have material := (L.physical w hreg).choose_spec.1
  obtain ⟨_,_,positive,rank,right_in,basis,basis_at⟩ := material.2.2 group
  have square₀ := RegularSignedGroupFamily.square_at_group (W := Forms P (S P q a))
    (C := Cmp P q a ha imm) F group
  have square : finrank ℝ C₁.ker=finrank ℝ Cov := e.finrank_eq.symm.trans square₀
  obtain ⟨surj,move,carried,pair⟩ :=
    P.gaussian_full_shape_pencil b width spray p x hw imm onto₁ gonto names frame j chart
  have rep (Q : C₁.ker) : (nat Q).val=P.heldTensor b (At w) hs Q.val := by
    apply original_polar_ext j chart
    intro v'
    obtain ⟨a',rfl⟩ := cot.surjective v'
    exact (material.2.1 Q a' a').symm.trans (P.heldTensor_read b (At w) hs Q.val a' a')
  have same : (move τ₁).val=originalChartTensorEquiv j chart (nat τ₁).val :=
    (carried τ₁).trans (congrArg (originalChartTensorEquiv j chart) (rep τ₁).symm)
  have signed : 0<sign*kernelForm W₁ C₁ τ₁ u u := by
    change 0<sign*pencilAt W₁ C₁ u u τ₁
    rw [material.2.1 τ₁ u u,HeldPencil.bilinear_diagonal]
    exact positive
  have li_left : LinearIndependent ℝ left := by
    have eqn : left=(leftAt W₁ C₁ u).subtype ∘ basis :=
      funext fun i => (basis_at i).symm
    rw [eqn]
    exact basis.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (leftAt W₁ C₁ u).subtype_injective)
  have left_in (i) : left i∈leftAt W₁ C₁ u := (basis_at i) ▸ (basis i).property
  let T := plane⊓(originalMaterialPivot pivot).read.ker
  obtain ⟨dim,sgn,right_null,left_null,ind_r,ind_l,norm⟩ :=
    original_mixed_group_geometry W₁ C₁ j shape change move (fun a' c' Q => pair Q a' c')
      square T u normal rank τ₁ sign signed right right_in (L.rightPair_independent w hreg group) left left_in li_left
  rw [same] at sgn
  let left₁ (i : Fin 96) := (move (left i)).val
  have tensor_eq (i : Fin 96) : left₁ i=originalChartTensorEquiv j chart
      (P.gaussianLeftTensor b q a ha imm p x hw (L.left group w i)) := carried (left i)
  let table := fun i => fullShapeJetTableFor j metric coords (shape,jet) (change u) (change (right i)) left₁
  let U := columnsOfRealImag (table 0).1 (table 1).1
  let A := columnsOfRealImag (table 0).2 (table 1).2
  have eqTarget : physicalCubicTarget U A = L.terminalGroupTarget w hw group names frame j metric coords chart jet := by
    have sameLeft := funext tensor_eq
    dsimp only [U,A,table]
    rw [sameLeft] <;> rfl
  have close : dist (physicalCubicTarget U A) (Target L w group)≤κ := by
    rw [eqTarget]
    exact distance
  have minor := (gaussianSuccessWindow_physical U A v).mp (price (Metric.mem_closedBall.mpr close))
  have concrete : InstalledCubicRowsAt j metric coords shape jet
      (originalChartTensorEquiv j chart (nat τ₁).val) sign (change u) (fun i => change (right i)) left₁ :=
    ⟨surj,dim,sgn,right_null,left_null,ind_r,ind_l,norm,minor.1,v,minor.2⟩
  exact (funext tensor_eq) ▸ concrete

variable {b} in
/-- Membership in the previously purchased structured ball suffices on
the original room. The input distance is for the actual complete jet;
all the other clauses of installed success are derived here from the
one signed group, in its true metric and chart. -/
theorem MaterialKernelPatch.RawSignedProgram.installed_at_core_of_jet_distance
    (L : P.RawSignedProgram b q a ha imm F)
    (width : lo<hi) (spray : NativePhysicalSprayAt D raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (group : Groups) (v : Fin 96 → ℝ) (K : Set Z) (κ : ℝ) (core : L.gaussianCoreReadings g group v K κ)
    (sub : K⊆L.region) (w : Z) (within : w∈K) (hw : w.1∈P.rawSource)
    (gonto : Surjective (Hold (Mark w)))
    {h r : ℕ} (names : Fin h ≃ Fin D.beforePulse ⊕ (Unit ⊕ Fin r))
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
    let packet := gaussianValuePacket D raw z m ρ sf θ d ds ε δ C code (ord := ord) radius B (μ x) names frame p
    InstalledCubicSuccess j metric coords (chartNamedShape j chart packet.toLinearMap) jet
      (originalChartTensorEquiv j chart (nat τ₁).val) sign := by
  intro p x e nat τ₁ packet
  exact ⟨_,_,_,L.installed_rows_at_core_of_jet_distance width spray group v K κ core sub w within hw gonto
    names frame j metric coords chart jet distance⟩


end Program
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
