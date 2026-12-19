import CriticalEmbedding.Coefficients.NativeOrdinaryTensorTransport
import CriticalEmbedding.Coefficients.NativeOrdinaryCommonTables
import CriticalEmbedding.Coefficients.NativeOrdinarySpectrumData

/-! The two elected Gaussian tables on the physical high-group kernel.
This leaf computes both contraction tables on the original physical mark,
without opening the Schur reserve or constructing a second output basis. -/

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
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
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances

private local instance compactAngle : CompactSpace Real.Angle := by
  let _ : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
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

set_option quotPrecheck false

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "OrdinaryPatch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs

-- Reuse the canonical norm and keep the original tensor equivalence opaque.
-- The physical equalities below are supplied by the native reading lemmas.
set_option backward.isDefEq.respectTransparency true
set_option profiler true
set_option profiler.threshold 50
set_option maxHeartbeats 120000
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.intrinsicStressAtMark
  MaterialKernelPatch.gaussianLeftTensor originalOpeningRiesz cubicKernelCoordinatesEquiv
  gaussianPolarTangent physicalFastCovector gaussianValueColumn

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance atlasTableFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm


open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.ThirdBatch06
open scoped ComplexOrder Matrix.Norms.Elementwise

-- No regular group or Schur witness enters the computation of these
-- two tables. The actual program is applied only after choosing the mark.

/-- Transport the elected left coordinates to the original stress fiber.
Both sides are read at the same point of the moving graph. -/
theorem MaterialKernelPatch.ordinary_original_tensor
    (q : Parameter) (a : ChartSpace) (ha : (q,a) ∈ P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x) ∈ P.rawSource)
    (imm : ∀ y, Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (v : CubicKernelCoordinates (AtCompression q a ha imm).ker) :
    let vec := P.varyingStressEquiv b q a ha p x hx imm
      ((cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm v)
    let R := originalOpeningRiesz (Forms b P (MarkAt p x)) (AtCompression p x hx imm)
    (P.intrinsicStressAtMark b p x hx imm (R.symm (R vec))).val =
      P.gaussianLeftTensor b q a ha imm p x hx v := by
  intro vec R
  have go := congrArg (fun z => (P.intrinsicStressAtMark b p x hx imm z).val)
    (R.symm_apply_apply vec)
  exact go.trans (P.ordinary_stress_transport b q a ha p x hx imm v)

private theorem MaterialKernelPatch.elected_pair_fst_eq
    (q : Parameter) (a : ChartSpace) (ha : (q,a) ∈ P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x) ∈ P.rawSource)
    (imm : ∀ y, Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (y : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ y).1.1)
    (basis : (y : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ y).1.1))
    (u : Cov) (right : Fin 2 → Cov)
    (left : Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker) (ν : Fin 2) :
    let k := μ x
    let cot := P.cotangentReindex (MarkAt p x)
      (P.within_support (materialRawDecode (n := n) p,x) hx)
    Matrix.of (fun (i : Fin n) (t : Fin 96) =>
      (basis x).coord i (gaussianPolarTangent (n := n) (M := M) k.1.1
        (P.gaussianLeftTensor b q a ha imm p x hx (left t)) (cot (right ν)))) =
      (P.movingGaussianMatrices b q a ha imm names normal basis p x hx u right left).1 ν := by
  ext i t
  rfl

private theorem MaterialKernelPatch.elected_pair_snd_eq
    (q : Parameter) (a : ChartSpace) (ha : (q,a) ∈ P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x) ∈ P.rawSource)
    (imm : ∀ y, Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (y : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ y).1.1)
    (basis : (y : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ y).1.1))
    (u : Cov) (right : Fin 2 → Cov)
    (left : Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker) (ν : Fin 2) :
    let k := μ x
    Matrix.of (fun (i : Fin n) (t : Fin 96) =>
      physicalFastCovector «D» raw z sf d ds δ C code k.1.1
        (P.gaussianLeftTensor b q a ha imm p x hx (left t)) k.2
        (gaussianValueColumn (f := f) ord radius B k p) names (normal x)
        (P.gaussianNormalRead p x hx names (normal x) u (right ν)) (basis x i)) =
      (P.movingGaussianMatrices b q a ha imm names normal basis p x hx u right left).2 ν := by
  ext i t
  rfl

private theorem MaterialKernelPatch.elected_opened_fst_eq
    (p : Parameter) (x : ChartSpace) (hx : (p,x) ∈ P.rawSource)
    (imm : ∀ y, Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (y : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ y).1.1)
    (basis : (y : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ y).1.1))
    (ξ : Cov) (r : Fin 2 → Cov)
    (l : Fin 2 → CubicKernelCoordinates (Module.Dual ℝ (AtCompression p x hx imm).ker)) :
    let k := μ x
    let cot := P.cotangentReindex (MarkAt p x)
      (P.within_support (materialRawDecode (n := n) p,x) hx)
    let R := originalOpeningRiesz (Forms b P (MarkAt p x)) (AtCompression p x hx imm)
    (Pi.basisFun ℝ (Fin 2)).constr ℝ (fun ν => Matrix.of (fun (i : Fin n) (t : Fin 2) =>
      (basis x).coord i (gaussianPolarTangent (n := n) (M := M) k.1.1
        (P.intrinsicStressAtMark b p x hx imm (R.symm (l t))).val (cot (r ν))))) =
      (P.openedReadTables b p x hx imm names (normal x) (basis x) ξ r l).1 :=
  congrArg ((Pi.basisFun ℝ (Fin 2)).constr ℝ) (funext fun _ => Matrix.ext fun _ _ => rfl)

private theorem MaterialKernelPatch.elected_opened_snd_eq
    (p : Parameter) (x : ChartSpace) (hx : (p,x) ∈ P.rawSource)
    (imm : ∀ y, Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    {h e : ℕ} (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (y : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ y).1.1)
    (basis : (y : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ y).1.1))
    (ξ : Cov) (r : Fin 2 → Cov)
    (l : Fin 2 → CubicKernelCoordinates (Module.Dual ℝ (AtCompression p x hx imm).ker)) :
    let k := μ x
    let R := originalOpeningRiesz (Forms b P (MarkAt p x)) (AtCompression p x hx imm)
    (Pi.basisFun ℝ (Fin 2)).constr ℝ (fun ν => Matrix.of (fun (i : Fin n) (t : Fin 2) =>
      physicalFastCovector «D» raw z sf d ds δ C code k.1.1
        (P.intrinsicStressAtMark b p x hx imm (R.symm (l t))).val k.2
        (gaussianValueColumn (f := f) ord radius B k p) names (normal x)
        (P.gaussianNormalRead p x hx names (normal x) ξ (r ν)) (basis x i))) =
      (P.openedReadTables b p x hx imm names (normal x) (basis x) ξ r l).2 :=
  congrArg ((Pi.basisFun ℝ (Fin 2)).constr ℝ) (funext fun _ => Matrix.ext fun _ _ => rfl)

/-- One pair of multilinear maps simultaneously represents the 96 original
high-group columns and every two-column reading along the opening.
The normal coefficient is evaluated at the current angular covector. -/
theorem MaterialKernelPatch.ordinary_elected_tables
    (q : Parameter) (a : ChartSpace) (ha : (q,a) ∈ P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x) ∈ P.rawSource)
    (imm : ∀ y, Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : (y : ChartSpace) → CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ y).1.1)
    (basis : (y : ChartSpace) → Module.Basis (Fin n) ℝ (TangentSpace IM (μ y).1.1))
    (u : Cov) (right : Fin 2 → Cov)
    (left : Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker) :
    let Y := CubicKernelCoordinates (Module.Dual ℝ (AtCompression p x hx imm).ker)
    let R := originalOpeningRiesz (Forms b P (MarkAt p x)) (AtCompression p x hx imm)
    let vec (i : Fin 96) := P.varyingStressEquiv b q a ha p x hx imm
      ((cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm (left i))
    let ref : Fin 96 → Y := fun i => R (vec i)
    let pair := P.movingGaussianMatrices b q a ha imm names normal basis p x hx u right left
    ∃ (X : Fin n → Cov →L[ℝ] Y →L[ℝ] ℝ) (V : Fin n → Cov →L[ℝ] Cov →L[ℝ] Y →L[ℝ] ℝ),
      (∀ ν : Fin 2, openingReadTable X right ref (Pi.single ν 1) = pair.1 ν ∧
        openingReadTable (fun i => V i u) right ref (Pi.single ν 1) = pair.2 ν) ∧
      ∀ (ξ : Cov) (r : Fin 2 → Cov) (l : Fin 2 → Y),
        let tab := P.openedReadTables b p x hx imm names (normal x) (basis x) ξ r l
        openingReadTable X r l = tab.1 ∧ openingReadTable (fun i => V i ξ) r l = tab.2 := by
  intro Y R vec ref pair
  let k := μ x
  let cot := P.cotangentReindex (MarkAt p x)
    (P.within_support (materialRawDecode (n := n) p,x) hx)
  let T (y : Y) := (P.intrinsicStressAtMark b p x hx imm (R.symm y)).val
  let row (i : Fin n) (v : Cov) (Q : Old k.1.1) :=
    (basis x).coord i (gaussianPolarTangent (n := n) (M := M) k.1.1 Q (cot v))
  let speed (i : Fin n) (ξ v : Cov) (Q : Old k.1.1) :=
    physicalFastCovector «D» raw z sf d ds δ C code k.1.1 Q k.2
      (gaussianValueColumn (f := f) ord radius B k p) names (normal x)
      (P.gaussianNormalRead p x hx names (normal x) ξ v) (basis x i)
  obtain ⟨X, V, hHigh, hOpen⟩ := OrdinarySpectrumWindow.common_tables (I := Fin n) (K := Fin 96) (A := Cov)
    (Y := Y) (S := Old k.1.1) T row speed u right ref
    (fun t => P.gaussianLeftTensor b q a ha imm p x hx (left t))
    (fun t => P.ordinary_original_tensor b q a ha p x hx imm (left t))
    (P.opening_gaussian_entries b hf p x hx imm names (normal x) (basis x))
  refine ⟨X, V, fun ν => ⟨(hHigh ν).1.trans (P.elected_pair_fst_eq b q a ha p x hx imm names normal basis u right left ν),
    (hHigh ν).2.trans (P.elected_pair_snd_eq b q a ha p x hx imm names normal basis u right left ν)⟩,
    fun ξ r l => ⟨(hOpen ξ r l).1.trans (P.elected_opened_fst_eq b p x hx imm names normal basis ξ r l),
      (hOpen ξ r l).2.trans (P.elected_opened_snd_eq b p x hx imm names normal basis ξ r l)⟩⟩

end MaterialPatchProofs

#print axioms MaterialKernelPatch.ordinary_original_tensor
#print axioms MaterialKernelPatch.ordinary_elected_tables

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
