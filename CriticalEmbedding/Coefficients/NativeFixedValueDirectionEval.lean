import CriticalEmbedding.Coefficients.NativeFixedValueDirectionField

/-!
# Pointwise-evaluation smoothness bridge for the fixed-value direction field

Calls `MaterialKernelPatch.fixed_value_direction_field` under its native
operator-norm instances (`2100` + `evalFamilyGroup`) and exports pointwise
evaluation smoothness `∀ u v, ContDiffOn ℝ ∞ (fun w => A w u v) P.rawSource`,
so downstream Schur-transport modules (`NativeMovingSchurFiber`,
`NativeMovingRowsFiber`) never need the `2100` `ContinuousLinearMap`
norm-group override.
-/

noncomputable section
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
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
  let _ : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}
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

section Patch
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo ≤ hi} {radius : OldLine n → M × ℝ → ℝ}
  {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0 : ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

private local instance formAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance evalFamilyGroup {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance

private local instance evalFamilySpace {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance

attribute [local instance 2300] evalFamilyGroup evalFamilySpace

local notation:max "MarkAt" q:arg x:arg => (x, Prod.snd (P.rawRead (q, x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q, x) hx) imm

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 250000 in
/-- Evaluation-smooth version of `MaterialKernelPatch.fixed_value_direction_field`.
Avoids exposing `ContDiffOn ℝ ∞ A P.rawSource` under the `2100` operator-norm
instance so downstream transport modules compile without norm-group diamonds. -/
theorem MaterialKernelPatch.fixed_value_direction_field_eval
    (width : lo < hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (q : Parameter) (a : ChartSpace) (ha : (q, a) ∈ P.rawSource)
    (imm : ∀ y, Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (hf : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    ∃ A : Parameter × ChartSpace → Cov →L[ℝ] Cov →L[ℝ]
        CubicKernelCoordinates (Module.Dual ℝ (AtCompression q a ha imm).ker),
      (∀ u v : Cov, ContDiffOn ℝ ∞ (fun w => A w u v) P.rawSource) ∧
      A (q, a) = originalDirectionOperator (Forms b P (MarkAt q a)) (AtCompression q a ha imm) ∧
      (∀ p x (hx : (p, x) ∈ P.rawSource) u,
        (A (p, x) u).ker = rightAt (Forms b P (MarkAt p x)) (AtCompression p x hx imm) u ∧
          ∀ v Q, (cubicKernelCoordinatesEquiv (Module.Dual ℝ (AtCompression q a ha imm).ker)).symm (A (p, x) u v) Q =
            pencilAt (Forms b P (MarkAt p x)) (AtCompression p x hx imm) u v
              (P.varyingStressEquiv b q a ha p x hx imm Q)) ∧
      ∀ p p' x, (p, x) ∈ P.rawSource → (p', x) ∈ P.rawSource →
        (∀ i, materialPairRead z (f := f) ord radius B (μ x) p i 0 =
          materialPairRead z (f := f) ord radius B (μ x) p' i 0) → A (p, x) = A (p', x) := by
  obtain ⟨A, sa, hcenter, hread, hfiber⟩ :=
    P.fixed_value_direction_field b width spray q a ha imm hf hflag hsite
  refine ⟨A, ?_, hcenter, hread, hfiber⟩
  intro u v
  exact (sa.clm_apply (contDiffOn_const (c := u))).clm_apply (contDiffOn_const (c := v))

end Patch

#print axioms MaterialKernelPatch.fixed_value_direction_field_eval

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
