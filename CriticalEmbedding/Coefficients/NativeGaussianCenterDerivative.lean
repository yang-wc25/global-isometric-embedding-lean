import CriticalEmbedding.Coefficients.NativeMovingGaussianMatrices
import CriticalEmbedding.Coefficients.NativeGaussianNormalRows
import CriticalEmbedding.Coefficients.NativeRawSchurGroupContinuation
import CriticalEmbedding.Coefficients.NativeStructuredGaussianTarget
import CriticalEmbedding.Coefficients.NativeFixedValueGaussianSubmersion
import CriticalEmbedding.Coefficients.NativePhysicalGaussianPhase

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

/-- The intrinsic graph coordinate agrees with the signed frame transport. -/
theorem MaterialKernelPatch.gaussianLeftTensor_eq_heldTensor
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (v : CubicKernelCoordinates (AtCompression q a ha imm).ker) :
    P.gaussianLeftTensor b q a ha imm p x hx v =
      P.heldTensor b (MarkAt p x) (P.within_support (materialRawDecode (n := n) p,x) hx)
        (P.varyingStressEquiv b q a ha p x hx imm ((cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm v)).val := by
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  let e₀ := P.augmentedKernelEquiv b (P.signedMarkInput q a) (P.signedMarkInput_in q a ha) imm
  let K := e₀.symm (enc.symm v)
  let split := supportedRankKernelCoordinates (P.compression P.center)
  let read := P.formEquiv b (MarkAt q a) (P.within_support (materialRawDecode (n := n) q,a) ha)
  have lifted : read (split (K,(P.rawRead (q,a)).1 K))=(enc.symm v).val :=
    congrArg Subtype.val (e₀.apply_symm_apply (enc.symm v))
  have key : (split.symm (read.symm (enc.symm v).val)).1=K := by
    rw [←lifted,read.symm_apply_apply,split.symm_apply_apply]
  let hs := P.within_support (materialRawDecode (n := n) p,x) hx
  let current := P.formEquiv b (MarkAt p x) hs
  let pack (u : (P.compression P.center).ker) := split (u,(P.rawRead (p,x)).1 u)
  change (P.heldCoord x hs (pack (split.symm (read.symm (enc.symm v).val)).1)).val =
    (P.heldCoord x hs (current.symm (current (pack K)))).val
  rw [key,current.symm_apply_apply]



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
  have full := P.movingGaussianMatrices_fixed b width spray q a ha imm names basis coords (U := U) u right left fixed p hp eq (enc τ) i
  have tensor (j : Fin 96) : P.gaussianLeftTensor b q a ha imm q a ha (left i center j)=Y i j := by
    rw [(init i).2.2 j,P.gaussianLeftTensor_eq_heldTensor]
    change P.heldTensor b s hs (P.varyingStressEquiv b q a ha q a ha imm
      (enc.symm (enc ((F.mark i).leftVector j)))).val=_
    rw [enc.symm_apply_apply,P.varyingStressEquiv_self]
  have normal (σ : Fin 2) : P.gaussianNormalRead q a ha names (basis a) (u i center) (right i center σ)=e (i,σ) := by
    rw [(init i).1,(init i).2.1 σ]
    exact P.gaussianNormalRead_unique b width spray q a ha imm onto gonto names (basis a) _ _ _ (polar (i,σ))
  change P.continuedGaussianTarget b q a ha imm names basis coords u right left ((p,a),enc τ) i=frozen p i
  rw [MaterialKernelPatch.continuedGaussianTarget,dif_pos hp,full]
  simp only [tensor]
  unfold frozen
  apply congrArg pairStructuredReading
  refine Prod.ext ?_ ?_
  · funext ν
    rw [(init i).2.1 ν] <;> rfl
  · funext σ
    exact congrArg (fun e' => covectorColumns (coords a) (fun j =>
      physicalFastCovector «D» raw z sf d ds δ C code (μ a).1.1
        (Y i j) (μ a).2 (A p) names (basis a) e')) (normal σ)

end MaterialPatchProofs

#print axioms MaterialKernelPatch.gaussianLeftTensor_eq_heldTensor
#print axioms MaterialKernelPatch.continuedGaussianTarget_raw_onto

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
