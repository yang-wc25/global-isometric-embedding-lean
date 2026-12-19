import CriticalEmbedding.Coefficients.NativeOrdinaryGaussianReadings
import CriticalEmbedding.Coefficients.NativeOrdinarySpectrumData

/-! Pure scalar linearity of the elected position and velocity entry readings.
Exposes only `ℝ`-valued linearity equations so downstream callers never carry
nested `ContinuousLinearMap` operator-norm towers across module boundaries. -/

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

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

section MaterialPatchProofs

set_option backward.isDefEq.respectTransparency true
set_option profiler true
set_option profiler.threshold 50
set_option maxHeartbeats 120000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local irreducible] MaterialKernelPatch.markTensorEquiv
  MaterialKernelPatch.cubicCompression MaterialKernelPatch.cubicOperator
  MaterialKernelPatch.varyingStressEquiv MaterialKernelPatch.cotangentReindex
  MaterialKernelPatch.gaussianNormalRead originalOpeningRiesz
  cubicKernelCoordinatesEquiv physicalFastCovector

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

/-- Scalar bilinear/trilinear laws of the physical position and velocity entry
readings, derived once from `opening_gaussian_entries` with matching `2100`
instances so no caller ever needs to unify `ContinuousLinearMap` towers. -/
theorem MaterialKernelPatch.opening_entries_scalar_linear
    (p : Parameter) (x : ChartSpace) (hx : (p,x) ∈ P.rawSource)
    (imm : ∀ y, Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) {h e : ℕ}
    (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin e))
    (normal : CriticalEmbedding.E e ≃ₗᵢ[ℝ] Nrm (μ x).1.1)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace IM (μ x).1.1)) :
    let Y := CubicKernelCoordinates (Module.Dual ℝ (AtCompression p x hx imm).ker)
    let R := originalOpeningRiesz (Forms b P (MarkAt p x)) (AtCompression p x hx imm)
    let k := μ x
    let cot := P.cotangentReindex (MarkAt p x)
      (P.within_support (materialRawDecode (n := n) p,x) hx)
    let T (y : Y) := (P.intrinsicStressAtMark b p x hx imm (R.symm y)).val
    let row (i : Fin n) (v : Cov) (l : Y) :=
      basis.coord i (gaussianPolarTangent (n := n) (M := M) k.1.1 (T l) (cot v))
    let speed (i : Fin n) (ξ v : Cov) (l : Y) :=
      physicalFastCovector «D» raw z sf d ds δ C code k.1.1 (T l) k.2
        (gaussianValueColumn (f := f) ord radius B k p) names normal
        (P.gaussianNormalRead p x hx names normal ξ v) (basis i)
    (∀ i u₁ u₂ l, row i (u₁ + u₂) l = row i u₁ l + row i u₂ l) ∧
    (∀ i (c : ℝ) u l, row i (c • u) l = c * row i u l) ∧
    (∀ i u l₁ l₂, row i u (l₁ + l₂) = row i u l₁ + row i u l₂) ∧
    (∀ i (c : ℝ) u l, row i u (c • l) = c * row i u l) ∧
    (∀ i ξ₁ ξ₂ v l, speed i (ξ₁ + ξ₂) v l = speed i ξ₁ v l + speed i ξ₂ v l) ∧
    (∀ i (c : ℝ) ξ v l, speed i (c • ξ) v l = c * speed i ξ v l) ∧
    (∀ i ξ v₁ v₂ l, speed i ξ (v₁ + v₂) l = speed i ξ v₁ l + speed i ξ v₂ l) ∧
    (∀ i (c : ℝ) ξ v l, speed i ξ (c • v) l = c * speed i ξ v l) ∧
    (∀ i ξ v l₁ l₂, speed i ξ v (l₁ + l₂) = speed i ξ v l₁ + speed i ξ v l₂) ∧
    (∀ i (c : ℝ) ξ v l, speed i ξ v (c • l) = c * speed i ξ v l) := by
  intro Y R k cot T row speed
  obtain ⟨X₀, V₀, h₀⟩ := P.opening_gaussian_entries b hf p x hx imm names normal basis
  have hf₀ : ∀ i v l, X₀ i v l = row i v l := fun i v l => (h₀ i 0 v l).1
  have hg₀ : ∀ i ξ v l, V₀ i ξ v l = speed i ξ v l := fun i ξ v l => (h₀ i ξ v l).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i u₁ u₂ l
    rw [← hf₀, ← hf₀, ← hf₀, (X₀ i).map_add, ContinuousLinearMap.add_apply]
  · intro i c u l
    rw [← hf₀, ← hf₀, (X₀ i).map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  · intro i u l₁ l₂
    rw [← hf₀, ← hf₀, ← hf₀, (X₀ i u).map_add]
  · intro i c u l
    rw [← hf₀, ← hf₀, (X₀ i u).map_smul, smul_eq_mul]
  · intro i ξ₁ ξ₂ v l
    rw [← hg₀, ← hg₀, ← hg₀, (V₀ i).map_add, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.add_apply]
  · intro i c ξ v l
    rw [← hg₀, ← hg₀, (V₀ i).map_smul, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
  · intro i ξ v₁ v₂ l
    rw [← hg₀, ← hg₀, ← hg₀, (V₀ i ξ).map_add, ContinuousLinearMap.add_apply]
  · intro i c ξ v l
    rw [← hg₀, ← hg₀, (V₀ i ξ).map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  · intro i ξ v l₁ l₂
    rw [← hg₀, ← hg₀, ← hg₀, (V₀ i ξ v).map_add]
  · intro i c ξ v l
    rw [← hg₀, ← hg₀, (V₀ i ξ v).map_smul, smul_eq_mul]

end MaterialPatchProofs

#print axioms MaterialKernelPatch.opening_entries_scalar_linear

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
