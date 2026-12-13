import CriticalEmbedding.Coefficients.NativeMovingGaussianMatrices
import CriticalEmbedding.Coefficients.NativeGaussianNormalRows
import CriticalEmbedding.Coefficients.NativeRawSchurGroupContinuation
import CriticalEmbedding.Coefficients.NativeStructuredGaussianTarget
import CriticalEmbedding.Coefficients.NativeFixedValueGaussianSubmersion
import CriticalEmbedding.Coefficients.NativeOriginalCubicColumns

/-! Parameter surjectivity at a genuine continued signed-group center,
using the original complete packet and the original sphere variables. -/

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
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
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
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε

open CategoryTheory
open scoped Manifold

local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" b:arg P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm

open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation "Gamma" => Fin (n/(17*96))
local notation:max "Zmark" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)

set_option maxHeartbeats 1200000 in
/-- The intrinsic graph coordinate agrees with the signed frame transport. -/
theorem MaterialKernelPatch.gaussianLeftTensor_eq_heldTensor
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (v : CubicKernelCoordinates (AtCompression q a ha imm).ker) :
    P.gaussianLeftTensor b q a ha imm p x hx v =
      P.heldTensor b (MarkAt p x) (P.within_support (materialRawDecode (n := n) p,x) hx)
        (P.varyingStressEquiv b q a ha p x hx imm ((cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm v)).val := by
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  let e₀ := P.graphFrameEquiv b q a ha imm
  let K := e₀.symm (enc.symm v)
  let split := supportedRankKernelCoordinates (P.compression P.center)
  let read := P.formEquiv b (MarkAt q a) (P.within_support (materialRawDecode (n := n) q,a) ha)
  have lifted : read (split (K,(P.rawRead (q,a)).1 K))=(enc.symm v).val :=
    congrArg Subtype.val (e₀.apply_symm_apply (enc.symm v))
  have key : (split.symm (read.symm (enc.symm v).val)).1=K := by
    have h₁ := (congrArg read.symm lifted.symm).trans (read.symm_apply_apply _)
    exact congrArg Prod.fst ((congrArg split.symm h₁).trans (split.symm_apply_apply _))
  let hs := P.within_support (materialRawDecode (n := n) p,x) hx
  let current := P.formEquiv b (MarkAt p x) hs
  let pack (u : (P.compression P.center).ker) := split (u,(P.rawRead (p,x)).1 u)
  let evalHeld := fun t : P.domain => (P.heldCoord x hs t).val
  exact (congrArg (fun t => evalHeld (pack t)) key).trans
    (congrArg evalHeld (current.symm_apply_apply (pack K)).symm)



/-- The chart matrix field is totalized outside the elected open
source only to form its ordinary Fréchet derivative. -/
def MaterialKernelPatch.continuedGaussianTarget
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (coords : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (u : Gamma → Zmark (AtCompression q a ha imm) → Cov)
    (right : Gamma → Zmark (AtCompression q a ha imm) → Fin 2 → Cov)
    (left : Gamma → Zmark (AtCompression q a ha imm) → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (w : Zmark (AtCompression q a ha imm)) (i : Gamma) : CubicStructuredTarget :=
  if hx : w.1∈P.rawSource then pairStructuredReading
    (P.movingGaussianMatrices b q a ha imm names basis coords w.1.1 w.1.2 hx (u i w) (right i w) (left i w))
  else 0

private theorem center_observation_eq {X Y Z V W : Type*} [Zero W]
    {p : Prop} [Decidable p] (hp : p) (actual : p → V)
    (read : V → W) (assemble : X → Y → Z → V)
    {x x' : X} {y y' : Y} {z z' : Z}
    (hx : x=x') (hy : y=y') (hz : z=z')
    (full : actual hp = assemble x y z) :
    (if h : p then read (actual h) else 0) = read (assemble x' y' z') := by
  have active : (if h : p then read (actual h) else 0) = read (actual hp) :=
    dif_pos hp
  exact active.trans (congrArg read (full.trans
    (congr (congr (congrArg assemble hx) hy) hz)))

set_option maxHeartbeats 1000000 in
private theorem MaterialKernelPatch.gaussian_center_tensor
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (Q : (AtCompression q a ha imm).ker) :
    let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
    let s := MarkAt q a
    let hs := P.within_support (materialRawDecode (n := n) q,a) ha
    P.gaussianLeftTensor b q a ha imm q a ha (enc Q) = P.heldTensor b s hs Q.val := by
  intro enc s hs
  let move := P.varyingStressEquiv b q a ha q a ha imm
  have back : move (enc.symm (enc Q)) = Q :=
    (congrArg move (enc.symm_apply_apply Q)).trans (P.varyingStressEquiv_self b q a ha imm Q)
  exact (P.gaussianLeftTensor_eq_heldTensor b q a ha imm q a ha (enc Q)).trans
    (congrArg (fun w : (AtCompression q a ha imm).ker => P.heldTensor b s hs w.val) back)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem MaterialKernelPatch.gaussian_center_polar
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (onto : Surjective (AtCompression q a ha imm)) (gonto : Surjective (Hold (sprayMark ord (μ a))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (ξ η : Cov) (e : Fin h → ℝ) :
    let s := MarkAt q a
    let hs := P.within_support (materialRawDecode (n := n) q,a) ha
    let cot := P.cotangentReindex s hs
    let x := (μ a).1.1
    let A := materialMarkColumn (f := f) ord radius B (μ a)
    let rows := packetStratumRows names (basis a) (nativeOriginalHeldOperator (I:=IM)
      (M:=M) (n:=n) (pos:=pos) (Nmin:=Nmin) (lo:=lo) (hi:=hi) (code:=code)
      «D» raw z m ρ θ d ds δ C ε (sprayMark ord (μ a)))
      (originalFourierResidual «D» raw z sf ds x (fun l => (A q l).toLinearMap) (μ a).2)
    (∀ t, ∑ j, e j*rows t j=packetPolarRow (n := n) (M := M) x (cot ξ) (cot η) t) →
      P.gaussianNormalRead q a ha names (basis a) ξ η = e := by
  intro s hs cot x A rows polar
  exact P.gaussianNormalRead_unique b width spray q a ha imm onto gonto
    names (basis a) ξ η e polar

-- Work with one fixed coordinate triple before introducing the signed family.
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem MaterialKernelPatch.gaussian_center_reading
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (coords : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    {U : Set (Zmark (AtCompression q a ha imm))}
    (u : Gamma → Zmark (AtCompression q a ha imm) → Cov)
    (right : Gamma → Zmark (AtCompression q a ha imm) → Fin 2 → Cov)
    (left : Gamma → Zmark (AtCompression q a ha imm) → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (fixed : P.fixedValueGroupData U u right left)
    (p : Parameter) (hp : (p,a)∈P.rawSource)
    (same : ∀ j, materialPairRead z (f:=f) ord radius B (μ a) p j 0 =
      materialPairRead z (f:=f) ord radius B (μ a) q j 0)
    (t : CubicKernelCoordinates (AtCompression q a ha imm).ker) (i : Gamma)
    (tensorAt : Fin 96 → Old (μ a).1.1) (rgt : Fin 2 → Cov) (normalAt : Fin 2 → Fin h → ℝ) :
    let c₀ := ((q,a),t)
    let s := MarkAt q a
    let hs := P.within_support (materialRawDecode (n := n) q,a) ha
    let cot := P.cotangentReindex s hs
    let A := materialMarkColumn (f := f) ord radius B (μ a)
    let x := (μ a).1.1
    let pos := fun ν => positionColumns (coords a) (fun j =>
      originalStressTangent x (tensorAt j) (cot (rgt ν)))
    let fast := fun σ => covectorColumns (coords a) (fun j =>
      physicalFastCovector «D» raw z sf d ds δ C code x (tensorAt j) (μ a).2 (A p)
        names (basis a) (normalAt σ))
    (fun j => P.gaussianLeftTensor b q a ha imm q a ha (left i c₀ j)) = tensorAt →
    right i c₀ = rgt →
    (fun σ => P.gaussianNormalRead q a ha names (basis a) (u i c₀) (right i c₀ σ)) = normalAt →
    P.continuedGaussianTarget b q a ha imm names basis coords u right left ((p,a),t) i =
      physicalCubicTarget (columnsOfRealImag (pos 0) (pos 1)) (columnsOfRealImag (fast 0) (fast 1)) := by
  intro c₀ s hs cot A x pos fast tensor rightEq normal
  have full := P.movingGaussianMatrices_fixed b width spray q a ha imm names basis coords
    (U := U) u right left fixed p hp same t i
  let cp := ((p,a),t)
  let actual (h' : (p,a)∈P.rawSource) :=
    P.movingGaussianMatrices b q a ha imm names basis coords p a h'
      (u i cp) (right i cp) (left i cp)
  let assemble (T : Fin 96 → Old (μ a).1.1)
      (R : Fin 2 → Cov) (E' : Fin 2 → Fin h → ℝ) :=
    ((fun ν : Fin 2 => positionColumns (coords a)
       (fun j => gaussianPolarTangent (μ a).1.1 (T j) (cot (R ν)))),
     (fun σ : Fin 2 => covectorColumns (coords a) (fun j =>
       physicalFastCovector «D» raw z sf d ds δ C code (μ a).1.1
         (T j) (μ a).2 (gaussianValueColumn (f := f) ord radius B (μ a) p)
         names (basis a) (E' σ))))
  exact center_observation_eq hp actual pairStructuredReading assemble
    tensor rightEq normal full

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem MaterialKernelPatch.continuedGaussianTarget_raw_onto
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (regular : MaterialPairRegular z (f := f) ord radius B q)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (onto : Surjective (AtCompression q a ha imm)) (gonto : Surjective (Hold (sprayMark ord (μ a))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (coords : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    {τ : (AtCompression q a ha imm).ker} {sign : ℝ} {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
    (F : RegularSignedGroupFamily (Forms b P (MarkAt q a)) (AtCompression q a ha imm) onto τ sign plane
      (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n)
    {U : Set (Zmark (AtCompression q a ha imm))}
    (u : Gamma → Zmark (AtCompression q a ha imm) → Cov)
    (right : Gamma → Zmark (AtCompression q a ha imm) → Fin 2 → Cov)
    (left : Gamma → Zmark (AtCompression q a ha imm) → Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker)
    (fixed : P.fixedValueGroupData U u right left) :
    let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
    let center := ((q,a),enc τ)
    let target := P.continuedGaussianTarget b q a ha imm names basis coords u right left
    (∀ j,u j center=(F.mark j).u ∧ (∀ i,right j center i=((F.mark j).rightPair i).val) ∧
      ∀ i,left j center i=enc ((F.mark j).leftVector i)) →
    DifferentiableAt ℝ (fun p : Parameter => target ((p,a),enc τ)) q →
      Surjective (fderiv ℝ (fun p : Parameter => target ((p,a),enc τ)) q) := by
  intro enc center target init differentiable
  let s := MarkAt q a
  let hs := P.within_support (materialRawDecode (n := n) q,a) ha
  let Y := fun i j => P.heldTensor b s hs ((F.mark i).leftVector j).val
  let cot := P.cotangentReindex s hs
  refine Exists.elim (P.physical_cubic_structured_submersion b hf width imm q s hs regular spray
    onto gonto names (basis a) τ sign _ F.mark F.weak_independent (coords a)) ?_
  intro e data
  have «near» : ∀ᶠ p : Parameter in 𝓝 q,(p,a)∈P.rawSource :=
    (continuous_id.prodMk (continuous_const (y := a))).continuousAt (P.raw_submersion.1.mem_nhds ha)
  refine fixed_value_gaussian_surjective _ q data.2.2.1 data.2.2.2 _ differentiable ?_
  filter_upwards [«near»] with p hp
  intro fixedFirsts
  funext i
  refine P.gaussian_center_reading b width spray q a ha imm names basis coords (U:=U)
    u right left fixed p hp (fun j => congrFun fixedFirsts j) (enc τ) i (Y i)
    (fun ν => ((F.mark i).rightPair ν).val) (fun σ => e (i,σ))
    ?_ (funext (init i).2.1) ?_
  · funext j
    exact (congrArg (P.gaussianLeftTensor b q a ha imm q a ha) ((init i).2.2 j)).trans
      (P.gaussian_center_tensor b q a ha imm ((F.mark i).leftVector j))
  · funext σ
    exact (congrArg₂ (P.gaussianNormalRead q a ha names (basis a))
      (init i).1 ((init i).2.1 σ)).trans
        (P.gaussian_center_polar b width spray q a ha imm onto gonto names basis
          (F.mark i).u ((F.mark i).rightPair σ).val (e (i,σ)) (data.1 (i,σ)))

end MaterialPatchProofs

#print axioms MaterialKernelPatch.gaussianLeftTensor_eq_heldTensor
#print axioms MaterialKernelPatch.continuedGaussianTarget_raw_onto

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
