import CriticalEmbedding.Coefficients.NativeFixedValueDirectionField

/-!
# Pointwise-evaluation smoothness bridge for the fixed-value direction field

Calls `MaterialKernelPatch.fixed_value_direction_field` inside an isolated
`With2100` section that returns only bare coordinate evaluations
`F : Parameter × ChartSpace → Fin d → Fin d → Y` (with zero `ContinuousLinearMap`
norm-group instances in its return type), then rebuilds the bilinear operator
`A : Parameter × ChartSpace → Cov →L[ℝ] Cov →L[ℝ] Y` natively in `PublicNo2100`
without `2100` so downstream Schur-transport modules (`NativeMovingSchurFiber`,
`NativeMovingRowsFiber`) have zero norm/topology diamonds.
-/

noncomputable section
set_option cleanup.letToHave false
set_option quotPrecheck false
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

section SharedSchurInstances
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _

def schurFiberOldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
def schurFiberOldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
def schurFiberOldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
def schurFiberStressNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
def schurFiberStressSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
def schurFiberStressFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end SharedSchurInstances

attribute [local instance] NewBatch05.realAngleChartedSpace
def schurFiberSprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

def schurFiberFormAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ

attribute [local instance] schurFiberOldNorm schurFiberOldSpace schurFiberOldFinite
  schurFiberStressNorm schurFiberStressSpace schurFiberStressFinite
  schurFiberSprayTorusChart schurFiberFormAddGroup

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

open scoped Manifold

local notation "Label" => Fin (4*n)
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
local notation:max "MarkAt" q:arg x:arg => (x, Prod.snd (P.rawRead (q, x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q, x) hx) imm

section With2100
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev evalFamilyGroup {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance

private abbrev evalFamilySpace {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance

attribute [local instance 2300] evalFamilyGroup evalFamilySpace

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 250000 in
private theorem fixed_value_direction_eval_raw
    (width : lo < hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (q : Parameter) (a : ChartSpace) (ha : (q, a) ∈ P.rawSource)
    (imm : ∀ y, Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (hf : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    {d : ℕ} (β : Fin d → Cov) :
    ∃ F : Parameter × ChartSpace → Fin d → Fin d →
        CubicKernelCoordinates (Module.Dual ℝ (AtCompression q a ha imm).ker),
      (∀ i j : Fin d, ContDiffOn ℝ ∞ (fun w => F w i j) P.rawSource) ∧
      (∀ p x (hx : (p, x) ∈ P.rawSource) i j Q,
        (cubicKernelCoordinatesEquiv (Module.Dual ℝ (AtCompression q a ha imm).ker)).symm (F (p, x) i j) Q =
          (P.varyingStressEquiv b q a ha p x hx imm Q).val.val (β i) (β j)) ∧
      (∀ p p' x, (p, x) ∈ P.rawSource → (p', x) ∈ P.rawSource →
        (∀ i, materialPairRead z (f := f) ord radius B (μ x) p i 0 =
          materialPairRead z (f := f) ord radius B (μ x) p' i 0) →
        ∀ i j, F (p, x) i j = F (p', x) i j) := by
  obtain ⟨A, sa, _, hread, hfiber⟩ :=
    P.fixed_value_direction_field b width spray q a ha imm hf hflag hsite
  refine ⟨fun w i j => A w (β i) (β j), ?_, ?_, ?_⟩
  · intro i j
    exact (sa.clm_apply (contDiffOn_const (c := β i))).clm_apply (contDiffOn_const (c := β j))
  · intro p x hx i j Q
    exact (hread p x hx (β i)).2 (β j) Q
  · intro p p' x hp hp' same i j
    exact congrArg (fun T => T (β i) (β j)) (hfiber p p' x hp hp' same)

end With2100

section PublicNo2100
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 400000

/-- Evaluation-smooth version of `MaterialKernelPatch.fixed_value_direction_field`
assembled natively without `2100` `ContinuousLinearMap.toNormedAddCommGroup`
so downstream Schur-transport modules compile with zero norm/topology diamonds. -/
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
  let C₀ := AtCompression q a ha imm
  let Y := CubicKernelCoordinates (Module.Dual ℝ C₀.ker)
  let enc := cubicKernelCoordinatesEquiv (Module.Dual ℝ C₀.ker)
  let β := Module.finBasis ℝ Cov
  obtain ⟨F, hF_sm, hF_read, hF_fiber⟩ :=
    fixed_value_direction_eval_raw b P width spray q a ha imm hf hflag hsite β
  let A (w : Parameter × ChartSpace) : Cov →L[ℝ] Cov →L[ℝ] Y :=
    ∑ i, (β.coord i).toContinuousLinearMap.smulRight
      (∑ j, (β.coord j).toContinuousLinearMap.smulRight (F w i j))
  have hA_apply (w : Parameter × ChartSpace) (u v : Cov) :
      A w u v = ∑ i, (β.coord i u) • ∑ j, (β.coord j v) • F w i j := by
    change (∑ i, (β.coord i).toContinuousLinearMap.smulRight
        (∑ j, (β.coord j).toContinuousLinearMap.smulRight (F w i j))) u v = _
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.smul_apply]
  have hA_smooth (u v : Cov) : ContDiffOn ℝ ∞ (fun w => A w u v) P.rawSource := by
    have hfun : (fun w => A w u v) = fun w => ∑ i, (β.coord i u) • ∑ j, (β.coord j v) • F w i j :=
      funext fun w => hA_apply w u v
    rw [hfun]
    exact ContDiffOn.sum fun i _ => (ContDiffOn.sum fun j _ => (hF_sm i j).const_smul _).const_smul _
  have actual (p : Parameter) (x : ChartSpace) (hx : (p, x) ∈ P.rawSource) (u v : Cov) (Q : C₀.ker) :
      enc.symm (A (p, x) u v) Q =
        pencilAt (Forms b P (MarkAt p x)) (AtCompression p x hx imm) u v
          (P.varyingStressEquiv b q a ha p x hx imm Q) := by
    let Bform : LinearMap.BilinForm ℝ Cov := (P.varyingStressEquiv b q a ha p x hx imm Q).val.val
    rw [hA_apply]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    calc
      ∑ i, β.coord i u * ∑ j, β.coord j v * enc.symm (F (p, x) i j) Q
          = ∑ i, β.coord i u * ∑ j, β.coord j v * Bform (β i) (β j) := by
              refine Finset.sum_congr rfl fun i _ => congrArg (β.coord i u * ·) ?_
              refine Finset.sum_congr rfl fun j _ => congrArg (β.coord j v * ·) (hF_read p x hx i j Q)
      _ = ∑ i, β.coord i u * Bform (β i) (∑ j, β.coord j v • β j) := by
              refine Finset.sum_congr rfl fun i _ => congrArg (β.coord i u * ·) ?_
              rw [map_sum]
              refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
      _ = Bform (∑ i, β.coord i u • β i) (∑ j, β.coord j v • β j) := by
              rw [map_sum, LinearMap.sum_apply]
              refine Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      _ = Bform u v := by
              rw [β.sum_repr u, β.sum_repr v]
      _ = _ := rfl
  have extRead {G H : Cov →L[ℝ] Cov →L[ℝ] Y}
      (h : ∀ u v Q, enc.symm (G u v) Q = enc.symm (H u v) Q) : G = H :=
    ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v =>
      enc.symm.injective (LinearMap.ext (h u v))
  refine ⟨A, hA_smooth, ?_, ?_, ?_⟩
  · apply extRead
    intro u v Q
    let row := pencilAt (Forms b P (MarkAt q a)) C₀ u v
    exact (actual q a ha u v Q).trans
      ((congrArg row (P.varyingStressEquiv_self b q a ha imm Q)).trans
        (DFunLike.congr_fun (enc.symm_apply_apply row) Q).symm)
  · intro p x hx u
    refine ⟨?_, actual p x hx u⟩
    ext v
    change A (p, x) u v = 0 ↔ pencilAt (Forms b P (MarkAt p x)) (AtCompression p x hx imm) u v = 0
    constructor
    · intro h
      apply LinearMap.ext
      intro t
      obtain ⟨Q, rfl⟩ := (P.varyingStressEquiv b q a ha p x hx imm).surjective t
      have zero : enc.symm (A (p, x) u v) = 0 :=
        (congrArg enc.symm h).trans enc.symm.map_zero
      exact (actual p x hx u v Q).symm.trans (DFunLike.congr_fun zero Q)
    · intro h
      apply enc.symm.injective
      rw [map_zero]
      exact LinearMap.ext fun Q =>
        (actual p x hx u v Q).trans (DFunLike.congr_fun h (P.varyingStressEquiv b q a ha p x hx imm Q))
  · intro p p' x hp hp' same
    apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
    rw [hA_apply, hA_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (β.coord i u • ·) ?_
    refine Finset.sum_congr rfl fun j _ => congrArg (β.coord j v • ·) (hF_fiber p p' x hp hp' same i j)

end PublicNo2100

end Patch

#print axioms MaterialKernelPatch.fixed_value_direction_field_eval

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
