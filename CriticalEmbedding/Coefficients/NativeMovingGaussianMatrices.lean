import CriticalEmbedding.Coefficients.NativeGaussianSpeedPacket
import CriticalEmbedding.Coefficients.NativeGaussianNormalRows
import CriticalEmbedding.Coefficients.NativeRawSchurGroupContinuation
import CriticalEmbedding.Coefficients.NativePhysicalCubicCoordinates
import CriticalEmbedding.SignedPencils.P04.PhysicalCubicFailureCharts

/-! The physical cubic target of the continued signed frame. At the
elected mark it agrees on the entire zeroth-value fiber with the
submersive frozen observation. -/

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

open SignedPencils.P04 CriticalEmbedding.NewBatch06

def pairStructuredReading {I : Type*} [Fintype I]
    (pair : (Fin 2 → Matrix I (Fin 96) ℝ) × (Fin 2 → Matrix I (Fin 96) ℝ)) : CubicStructuredTarget :=
  physicalCubicTarget (columnsOfRealImag (pair.1 0) (pair.1 1)) (columnsOfRealImag (pair.2 0) (pair.2 1))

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

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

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

/-- The two position matrices and the two derivative matrices evaluate
the full normalized shape on the same two right lifts of this group. -/
def MaterialKernelPatch.movingGaussianMatrices
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ y,Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {h r : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
    (basis : (x : ChartSpace) → CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (coords : (x : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1))
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (u : Cov) (right : Fin 2 → Cov) (left : Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker) :
    (Fin 2 → Matrix (Fin n) (Fin 96) ℝ) × (Fin 2 → Matrix (Fin n) (Fin 96) ℝ) :=
  let v := μ x
  let Y := fun i => P.gaussianLeftTensor b q a ha imm p x hx (left i)
  let cot := P.cotangentReindex (MarkAt p x) (P.within_support (materialRawDecode (n := n) p,x) hx)
  let e := fun σ => P.gaussianNormalRead p x hx names (basis x) u (right σ)
  (fun ν => positionColumns (coords x) (fun j => originalStressTangent v.1.1 (Y j) (cot (right ν))),
   fun σ => covectorColumns (coords x) (fun j => physicalFastCovector «D» raw z sf d ds δ C code
     v.1.1 (Y j) v.2 (materialMarkColumn (f := f) ord radius B v p) names (basis x) (e σ)))

/-- Use the true velocity at p and the basis and coefficients fixed at
the central mark. This is an equality of the two physical matrices,
before taking symmetric and alternating entries. -/
theorem MaterialKernelPatch.movingGaussianMatrices_fixed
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
    (same : ∀ i,materialPairRead z (f := f) ord radius B (μ a) p i 0=materialPairRead z (f := f) ord radius B (μ a) q i 0)
    (t : CubicKernelCoordinates (AtCompression q a ha imm).ker) (i : Gamma) :
    let c := ((q,a),t)
    let cp := ((p,a),t)
    let v := μ a
    let Y := fun j => P.gaussianLeftTensor b q a ha imm q a ha (left i c j)
    let cot := P.cotangentReindex (MarkAt q a) (P.within_support (materialRawDecode (n := n) q,a) ha)
    let e := fun σ => P.gaussianNormalRead q a ha names (basis a) (u i c) (right i c σ)
    P.movingGaussianMatrices b q a ha imm names basis coords p a hp (u i cp) (right i cp) (left i cp) =
      (fun ν => positionColumns (coords a) (fun j => originalStressTangent v.1.1 (Y j) (cot (right i c ν))),
       fun σ => covectorColumns (coords a) (fun j => physicalFastCovector «D» raw z sf d ds δ C code v.1.1
         (Y j) v.2 (materialMarkColumn (f := f) ord radius B v p) names (basis a) (e σ))) := by
  intro c cp v Y cot e
  obtain ⟨hu,hr,hl⟩ := (fixed p q a hp ha same t).2 i
  unfold MaterialKernelPatch.movingGaussianMatrices
  rw [hu,hr,hl]
  have ty (j : Fin 96) : P.gaussianLeftTensor b q a ha imm p a hp (left i c j)=Y j := by
    let Q := (cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm (left i c j)
    exact (P.gaussianLeftTensor_eq_heldTensor b q a ha imm p a hp (left i c j)).trans
      ((P.gaussianTensor_fixed b width spray q a ha p q a hp ha imm same Q).trans
        (P.gaussianLeftTensor_eq_heldTensor b q a ha imm q a ha (left i c j)).symm)
  have normal (σ : Fin 2) : P.gaussianNormalRead p a hp names (basis a) (u i c) (right i c σ)=e σ :=
    P.gaussianNormalRead_fixed p q a hp ha names (basis a) (u i c) (right i c σ) same
  simp only [ty,normal] <;> rfl

end MaterialPatchProofs

#print axioms MaterialKernelPatch.gaussianLeftTensor_eq_heldTensor
#print axioms MaterialKernelPatch.movingGaussianMatrices_fixed

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
