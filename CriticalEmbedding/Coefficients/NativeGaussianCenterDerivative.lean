import CriticalEmbedding.Coefficients.NativeMovingGaussianMatrices
import CriticalEmbedding.Coefficients.NativeRawSignedTables

/-! Parameter surjectivity at a genuine continued signed-group center,
using the original complete packet and the original sphere variables. -/

noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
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

variable (b : Module.Basis (Fin n) ℝ Model) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → Amb} (seed : UnitReferenceSeed (E := Model) f)
  (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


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
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))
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


section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → Arr} {μ : ChartSpace → UnitMark}
variable (P : Patch ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => (MaterialKernelPatch.compression P (MaterialKernelPatch.center P))
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation "Forms" b:arg P:arg s:arg => materialCubicHeld (MaterialKernelPatch.cubicOperator (b := b) (P := P) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode q,x) hx) imm
local notation "G" => Fin (n/(17*96))
local notation "NativeKer" => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f := f)




open SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped Matrix.Norms.Elementwise

local notation "Gamma" => Fin (n/(17*96))
local notation "Zmark" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (LinearMap.ker op))


/-- The chart matrix field is totalized outside the elected open
source only to form its ordinary Fréchet derivative. -/
def MaterialKernelPatch.continuedGaussianTarget
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (coords : (x : ChartSpace) → Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (u : Gamma → Zmark (AtCompression q a ha imm) → Cov)
    (right : Gamma → Zmark (AtCompression q a ha imm) → Fin 2 → Cov)
    (left : Gamma → Zmark (AtCompression q a ha imm) → Fin 96 → CubicKernelCoordinates (LinearMap.ker (AtCompression q a ha imm)))
    (w : Zmark (AtCompression q a ha imm)) (i : Gamma) : CubicStructuredTarget :=
  if hx : w.1∈P.rawSource then pairStructuredReading
    (P.movingGaussianMatrices b q a ha imm names basis coords w.1.1 w.1.2 hx (u i w) (right i w) (left i w))
  else 0

theorem MaterialKernelPatch.continuedGaussianTarget_raw_onto
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (regular : MaterialPairRegular z (f := f) ord radius B q)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (onto : Surjective (AtCompression q a ha imm)) (gonto : Surjective (Hold (sprayMark ord (μ a))))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (coords : (x : ChartSpace) → Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    {τ : (AtCompression q a ha imm).ker} {sign : ℝ} {plane : Submodule ℝ Cov} {pivot : CubicWitnessPivot Cov ℝ}
    (F : RegularSignedGroupFamily (Forms b P (MarkAt q a)) (AtCompression q a ha imm) onto τ sign plane
      (Reg (MarkAt q a)) pivot (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n)
    {U : Set (Zmark (AtCompression q a ha imm))}
    (u : Gamma → Zmark (AtCompression q a ha imm) → Cov)
    (right : Gamma → Zmark (AtCompression q a ha imm) → Fin 2 → Cov)
    (left : Gamma → Zmark (AtCompression q a ha imm) → Fin 96 → CubicKernelCoordinates (LinearMap.ker (AtCompression q a ha imm)))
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
  let hs := P.within_support (materialRawDecode q,a) ha
  let Y := fun i j => P.heldTensor b s hs ((F.mark i).leftVector j).val
  let cot := P.cotangentReindex s hs
  let pos := fun i ν c => originalStressTangent (μ a).1.1 (Y i c) (cot ((F.mark i).rightPair ν).val)
  let A := materialMarkColumn (f := f) ord radius B (μ a)
  let H := materialPairRead z (f := f) ord radius B (μ a)
  obtain ⟨e,polar,_,smooth,sub⟩ := P.physical_cubic_structured_submersion b hf width imm q s hs regular spray
    onto gonto names (basis a) τ sign _ F.mark F.weak_independent (coords a)
  let frozen (p : Parameter) (i : Gamma) := pairStructuredReading
    (fun ν => positionColumns (coords a) (pos i ν),
     fun σ => covectorColumns (coords a) (fun j => physicalFastCovector «D» raw z sf d ds δ C code
       (μ a).1.1 (Y i j) (μ a).2 (A p) names (basis a) (e (i,σ))))
  let obs (p : Parameter) := ((fun j : Label => H p j 0),frozen p)
  have «near» : ∀ᶠ p : Parameter in 𝓝 q,(p,a)∈P.rawSource :=
    (continuous_id.prodMk (continuous_const (y := a))).continuousAt (P.raw_submersion.1.mem_nhds ha)
  apply fixed_value_gaussian_surjective obs q smooth sub _ differentiable
  filter_upwards [«near»] with p hp
  intro fixedFirsts
  have eq (j : Label) : H p j 0=H q j 0 := congrFun fixedFirsts j
  funext i
  have full := P.movingGaussianMatrices_fixed b width spray q a ha imm names basis coords u right left fixed p hp eq (enc τ) i
  have tensor (j : Fin 96) : P.gaussianLeftTensor b q a ha imm q a ha (left i center j)=Y i j := by
    rw [(init i).2.2 j]
    change P.heldTensor b s hs (P.varyingStressEquiv b q a ha q a ha imm
      (enc.symm (enc ((F.mark i).leftVector j)))).val=_
    rw [enc.symm_apply_apply,P.varyingStressEquiv_self]
  have normal (σ : Fin 2) : P.gaussianNormalRead q a ha names (basis a) (u i center) (right i center σ)=e (i,σ) := by
    rw [(init i).1,(init i).2.1 σ]
    exact P.gaussianNormalRead_unique b width spray q a ha imm onto gonto names (basis a) _ _ _ (polar (i,σ))
  change P.continuedGaussianTarget b q a ha imm names basis coords u right left ((p,a),enc τ) i=frozen p i
  rw [MaterialKernelPatch.continuedGaussianTarget,dif_pos hp,full]
  simp only [tensor,normal,(init i).2.1,frozen,pos] <;> rfl

end MaterialPatchProofs
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
