import CriticalEmbedding.Coefficients.NativeGaussianCoreJets
import CriticalEmbedding.Coefficients.NativeRegularMaterialRank

/-! # Prices on elected Gaussian products before choosing the output frames

The product has a single physical lift at every point of the open program.
The two tangent bases cancel by contraction, and every normal frame gives
the same pencil reading on the lift. Equality on the open program transports
all ambient derivatives on its compact cores, including at their boundary.
No derivative is taken of a choice of frames.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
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

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n

section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
private local instance stressFiberNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
private local instance stressFiberFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end
attribute [local instance] oldNorm oldSpace oldFinite stressFiberNorm stressFiberSpace stressFiberFinite

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

local notation "Cov" => (Model →L[ℝ] ℝ)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

/-- A contraction reads one vector and one covector on the two selected
stress columns, irrespective of their common coordinate basis. -/
private theorem aligned_column_product {T V I : Type*} [Fintype I]
    [AddCommGroup V] [Module ℝ V] (frame : Module.Basis I ℝ V)
    (columns : Fin 96 → T) (vector : T → V) (covector : T → Module.Dual ℝ V)
    (i l : Fin 96) {x y : T} {value : ℝ} (hx : x=columns i) (hy : y=columns l)
    (read : covector y (vector x)=value) :
    ((positionColumns frame (fun k => vector (columns k))).transpose *
      covectorColumns frame (fun k => covector (columns k))) i l=value := by
  rw [position_covector_matrix]
  exact (congrArg₂ (fun u v => covector v (vector u)) hx.symm hy.symm).trans read

/-- Reassembly of the four products takes place in fixed matrix spaces.
Both pairs use the very same domain test, including its zero extension. -/
private theorem same_indicated_pair_reading {I : Type*} [Fintype I]
    {active : Prop} [Decidable active]
    (leftPair rightPair : active → (Fin 2 → Matrix I (Fin 96) ℝ) × (Fin 2 → Matrix I (Fin 96) ℝ))
    (entries : ∀ ν σ : Fin 2,∀ i l : Fin 96,
      (if h : active then (((leftPair h).1 ν).transpose * (leftPair h).2 σ) i l else 0) =
      (if h : active then (((rightPair h).1 ν).transpose * (rightPair h).2 σ) i l else 0)) :
    (if h : active then pairStructuredReading (leftPair h) else 0) =
    (if h : active then pairStructuredReading (rightPair h) else 0) := by
  by_cases ha : active
  · rw [dif_pos ha,dif_pos ha]
    have tables :
        (fun ν σ => ((leftPair ha).1 ν).transpose * (leftPair ha).2 σ) =
        (fun ν σ => ((rightPair ha).1 ν).transpose * (rightPair ha).2 σ) := by
      funext ν σ i l
      simpa only [dif_pos ha] using entries ν σ i l
    exact (pairStructuredReading_prod (leftPair ha).1 (leftPair ha).2).trans
      ((congrArg cubicStructuredReading tables).trans
        (pairStructuredReading_prod (rightPair ha).1 (rightPair ha).2).symm)
  · rw [dif_neg ha,dif_neg ha]

private theorem ambient_jet_price_of_eqOn {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set X} (opened : IsOpen U) {w : X} (hw : w∈U)
    {f g : X→Y} (same : EqOn f g U) (k : ℕ) {price : ℝ}
    (paid : ‖iteratedFDeriv ℝ k f w‖≤price) :
    ‖iteratedFDeriv ℝ k g w‖≤price := by
  rw [←((same.eventuallyEq_of_mem (opened.mem_nhds hw)).iteratedFDeriv ℝ k).eq_of_nhds]
  exact paid

/-- Use the open neighborhood for every order, and only then restrict to K. -/
private theorem product_and_target_jet_prices {X Y RowIndex₀ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U K : Set X} (opened : IsOpen U) (within : K⊆U)
    {products replacements : RowIndex₀ → X → ℝ} {target other : X → Y}
    (entries : ∀ i,EqOn (products i) (replacements i) U)
    (same : EqOn target other U) {order : ℕ} {price : ℝ}
    (paid : (∀ i k,k≤order → ∀ w∈K,‖iteratedFDeriv ℝ k (products i) w‖≤price) ∧
      (∀ k,k≤order → ∀ w∈K,‖iteratedFDeriv ℝ k target w‖≤price)) :
    (∀ i k,k≤order → ∀ w∈K,‖iteratedFDeriv ℝ k (replacements i) w‖≤price) ∧
      (∀ k,k≤order → ∀ w∈K,‖iteratedFDeriv ℝ k other w‖≤price) :=
  ⟨fun i k hk w hw => ambient_jet_price_of_eqOn opened (within hw)
    (entries i) k (paid.1 i k hk w hw),
   fun k hk w hw => ambient_jet_price_of_eqOn opened (within hw)
    same k (paid.2 k hk w hw)⟩

section ElectedProducts

-- Only the instantiations below carry the full physical signed program.
-- The section-variable linter would traverse it again at each use.
set_option linter.unusedSectionVars false

attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.movingStressMarkMap MaterialKernelPatch.originalStressMarkMap
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv materialPencilRead physicalFastCovector
  originalFourierResidual NativeNormalCoefficients.coefficients
  MaterialKernelPatch.gaussianLeftTensor MaterialKernelPatch.gaussianLeftPrimitive

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch (n:=n) (M:=M) (pos:=pos) (Nmin:=Nmin)
  (lo:=lo) (hi:=hi) «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)

local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b:=basisArg) (P:=patchData) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm

local notation "Gamma" => Fin (n/(17*96))

variable {q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)} {a : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))} {ha : (q,a)∈P.rawSource}
  {imm : ∀ y,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,(ReferenceAmbient n)) f y)} {onto : Surjective (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm)}
  {τ : (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm).ker} {sign : ℝ} {plane : Submodule ℝ (CriticalEmbedding.E n →L[ℝ] ℝ)} {pivot : CubicWitnessPivot (CriticalEmbedding.E n →L[ℝ] ℝ) ℝ}
  {F : RegularSignedGroupFamily (X:=CriticalEmbedding.E n →L[ℝ] ℝ) (E:=Fin (n-1) → ℝ) (J:=Fin (4*n))
      (materialCubicHeld (P.cubicOperator b (a,(P.rawRead (q,a)).2))) (P.cubicCompression b q (a,(P.rawRead (q,a)).2) (P.within_support (materialRawDecode (n := n) q,a) ha) imm) onto τ sign plane
    (Submodule.span ℝ (Set.range (P.cubicBeta (a,(P.rawRead (q,a)).2)))) pivot (P.cubicBeta (a,(P.rawRead (q,a)).2)) (P.cubicMask (a,(P.rawRead (q,a)).2)) n}
  (prog : P.RawSignedProgram b q a ha imm (onto:=onto) (τ:=τ) (plane:=plane) (pivot:=pivot) (sign:=sign) F)
  {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
  (basis : (x : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (μ x).1.1)
  (coords : (x : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))) → Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) (μ x).1.1))

local notation "Z" => ((Parameter×ChartSpace)×CubicKernelCoordinates (AtCompression q a ha imm).ker)
local notation:max "Pair" w:arg hx:arg j:arg => P.movingGaussianMatrices b q a ha imm names basis coords (w).1.1 (w).1.2 hx
  (prog.u j w) (prog.right j w) (prog.left j w)

variable {b P}
local notation "Entry" => Gamma × Fin 2 × Fin 2 × Fin 96 × Fin 96

/-- One solution of the actual joint packet gives the scalar contraction in
all output row orders, normal bases and tangent coordinates at this point. -/
theorem MaterialKernelPatch.RawSignedProgram.gaussianProduct_common_lift
    (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (w : Z) (hw : w∈prog.region) (j : Gamma) (ν σ : Fin 2) (i l : Fin 96) :
    let A := fun k => P.gaussianLeftPrimitive b q a ha imm w.1 (prog.left j w k)
    ∃ Q : Fin ((n+1).choose 2) → ℝ,
      P.gaussianJointPacket b w.1 Q=P.gaussianSpeedPacket b w.1 (A i) (A l) (prog.right j w ν) ∧
      ∀ {h' r' : ℕ} (labels : Fin h' ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r'))
        (normal : (x : ChartSpace) → CriticalEmbedding.E r' ≃ₗᵢ[ℝ]
          normalSpace (I:=IM) f (μ x).1.1)
        (tangent : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1)),
        prog.gaussianProduct labels normal tangent (j,ν,σ,i,l) w =
          materialPencilRead b Q (prog.u j w) (prog.right j w σ) := by
  intro A
  have cert := prog.physical w hw
  have hp : w.1∈P.rawSource := cert.choose
  have rows := cert.choose_spec.2.2.2.2
  have sur : Surjective (AtCompression w.1.1 w.1.2 hp imm) := rows.choose
  have member : prog.right j w σ ∈ SignedPencilScratch.rightAt
      (Forms b P (MarkAt w.1.1 w.1.2)) (AtCompression w.1.1 w.1.2 hp imm) (prog.u j w) :=
    rows.choose_spec.choose j σ
  let hs := P.within_support (materialRawDecode (n:=n) w.1.1,w.1.2) hp
  have held : Surjective (Hold (sprayMark ord (μ w.1.2))) :=
    P.held_onto_from_dimensions (b:=b) imm w.1.2 hs
  let speed := P.gaussianSpeedPacket b w.1 (A i) (A l) (prog.right j w ν)
  have lift : ∃ Q,P.gaussianJointPacket b w.1 Q=speed :=
    (P.gaussianJointPacket_image b width spray w.1 hp imm sur held speed).mpr
      (P.gaussianSpeedPacket_normal b w.1 (A i) (A l) (prog.right j w ν))
  let Q := lift.choose
  have hQ : P.gaussianJointPacket b w.1 Q=speed := lift.choose_spec
  refine ⟨Q,hQ,?_⟩
  let co := originalStressCoordinates b (P.material_source w.1.2 hs)
  let Y := fun k => P.gaussianLeftTensor b q a ha imm w.1.1 w.1.2 hp (prog.left j w k)
  have actual (k : Fin 96) : co.symm (A k)=Y k := by
    have line : A k=co (Y k) :=
      P.gaussianLeftPrimitive_original b q a ha imm w.1 hp (prog.left j w k)
    exact (congrArg co.symm line).trans (co.symm_apply_apply _)
  intro h' r' labels normal tangent
  have trueRead := P.gaussianSpeedPacket_lift_reads b width spray hf w.1 hp imm sur held
    labels (normal w.1.2) (prog.u j w) (prog.right j w σ) (prog.right j w ν) member (A i) (A l) Q hQ
  let v := μ w.1.2
  let cot := fun ξ : Cov =>
    ξ.comp (chart_tangent_equiv (P.material_source w.1.2 hs)).choose.toContinuousLinearMap
  let col := gaussianValueColumn (f:=f) ord radius B v w.1.1
  let R := originalFourierResidual «D» raw z sf ds v.1.1 (fun k => (col k).toLinearMap) v.2
  let e := NativeNormalCoefficients.coefficients
    (packetStratumRows labels (normal w.1.2) (Hold (sprayMark ord v)).toLinearMap R).toContinuousLinearMap
    (packetPolarRow v.1.1 (cot (prog.u j w)) (cot (prog.right j w σ))).toContinuousLinearMap
  let vector := fun X : Old v.1.1 => gaussianPolarTangent v.1.1 X (cot (prog.right j w ν))
  let covector := fun Y₀ : Old v.1.1 =>
    physicalFastCovector «D» raw z sf d ds δ C code v.1.1 Y₀ v.2 col labels (normal w.1.2) e
  unfold MaterialKernelPatch.RawSignedProgram.gaussianProduct
  refine Eq.trans (dif_pos hp) ?_
  exact aligned_column_product (tangent w.1.2) Y vector covector i l (actual i) (actual l) trueRead

/-- The scalar products agree on the open program, before restriction to a core. -/
theorem MaterialKernelPatch.RawSignedProgram.gaussianProduct_eqOn_frames
    {h' r' : ℕ} (labels : Fin h' ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r'))
    (normal : (x : ChartSpace) → CriticalEmbedding.E r' ≃ₗᵢ[ℝ] normalSpace (I:=IM) f (μ x).1.1)
    (tangent : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (entry : Entry) :
    EqOn (prog.gaussianProduct names basis coords entry)
      (prog.gaussianProduct labels normal tangent entry) prog.region := by
  intro w hw
  rcases entry with ⟨j,ν,σ,i,l⟩
  have lift := prog.gaussianProduct_common_lift width spray hf w hw j ν σ i l
  have reads := Exists.choose_spec lift
  exact (reads.2 names basis coords).trans (reads.2 labels normal tangent).symm

/-- Reassembly uses all four products with the same two physical columns. -/
theorem MaterialKernelPatch.RawSignedProgram.continuedGaussianTarget_eqOn_frames
    {h' r' : ℕ} (labels : Fin h' ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r'))
    (normal : (x : ChartSpace) → CriticalEmbedding.E r' ≃ₗᵢ[ℝ] normalSpace (I:=IM) f (μ x).1.1)
    (tangent : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) :
    EqOn (P.continuedGaussianTarget b q a ha imm names basis coords prog.u prog.right prog.left)
      (P.continuedGaussianTarget b q a ha imm labels normal tangent prog.u prog.right prog.left)
      prog.region := by
  intro w hw
  funext j
  exact same_indicated_pair_reading (I:=Fin n) (active:=w.1∈P.rawSource)
    (fun hp => Pair w hp j)
    (fun hp => P.movingGaussianMatrices b q a ha imm labels normal tangent w.1.1 w.1.2 hp
      (prog.u j w) (prog.right j w) (prog.left j w))
    (fun ν σ i l => prog.gaussianProduct_eqOn_frames names basis coords labels normal tangent
      width spray hf (j,ν,σ,i,l) hw)

/-- The identical price buys every later frame on the original core.
This assertion is about the contracted products and the structured target. -/
theorem MaterialKernelPatch.RawSignedProgram.gaussianJetBounds_in_frames
    {h' r' : ℕ} (labels : Fin h' ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r'))
    (normal : (x : ChartSpace) → CriticalEmbedding.E r' ≃ₗᵢ[ℝ] normalSpace (I:=IM) f (μ x).1.1)
    (tangent : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (width : lo<hi)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f:=f) ord radius B)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    {K : Set Z} (within : K⊆prog.region) {order : ℕ} {price : ℝ}
    (paid : prog.gaussianJetBounds names basis coords order K price) :
    prog.gaussianJetBounds labels normal tangent order K price := by
  exact product_and_target_jet_prices prog.opened within
    (products:=prog.gaussianProduct names basis coords)
    (replacements:=prog.gaussianProduct labels normal tangent)
    (prog.gaussianProduct_eqOn_frames names basis coords labels normal tangent width spray hf)
    (prog.continuedGaussianTarget_eqOn_frames names basis coords labels normal tangent width spray hf)
    (order:=order) (price:=price) paid

end ElectedProducts

#print axioms MaterialKernelPatch.RawSignedProgram.gaussianProduct_common_lift
#print axioms MaterialKernelPatch.RawSignedProgram.gaussianProduct_eqOn_frames
#print axioms MaterialKernelPatch.RawSignedProgram.continuedGaussianTarget_eqOn_frames
#print axioms MaterialKernelPatch.RawSignedProgram.gaussianJetBounds_in_frames

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
