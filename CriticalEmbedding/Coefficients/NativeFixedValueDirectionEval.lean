import CriticalEmbedding.Coefficients.NativeFixedValueDirectionField
import CriticalEmbedding.Coefficients.NativeOrdinaryFormGroup
import CriticalEmbedding.Coefficients.NativeOrdinarySchurNormal

/-!
# Pointwise-evaluation smoothness bridge for the fixed-value direction field

Calls `MaterialKernelPatch.fixed_value_direction_field` inside an isolated
`With2100` section that extracts ONLY scalar real functions
`F : Parameter × ChartSpace → Fin d → Fin d → Fin k → ℝ`, then rebuilds the
bilinear operator `A : Parameter × ChartSpace → Cov →L[ℝ] Cov →L[ℝ] Y` inside an
abstract-`W` polymorphic helper (`assemble_direction_field_of_scalar`) with the
shared `ordinaryFormAddGroup` and without `2100`, returning the rectangular
Schur surjectivity transfer directly so `originalDirectionOperator` never has to
be unified across distinct `AddCommGroup W` instances on concrete `Forms`.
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

@[instance_reducible] def schurFiberOldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
attribute [local instance] schurFiberOldNorm
@[instance_reducible] def schurFiberOldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
attribute [local instance] schurFiberOldSpace
@[instance_reducible] def schurFiberOldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
@[instance_reducible] def schurFiberStressNorm (k : ℕ) :
    NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
attribute [local instance] schurFiberStressNorm
@[instance_reducible] def schurFiberStressSpace (k : ℕ) :
    NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
attribute [local instance] schurFiberStressSpace
@[instance_reducible] def schurFiberStressFinite (k : ℕ) :
    FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E k)) := inferInstance
end SharedSchurInstances

attribute [local instance] NewBatch05.realAngleChartedSpace
@[instance_reducible] def schurFiberSprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

attribute [local instance] schurFiberOldNorm schurFiberOldSpace schurFiberOldFinite
  schurFiberStressNorm schurFiberStressSpace schurFiberStressFinite
  schurFiberSprayTorusChart

section ScalarBarrier
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev evalFamilyGroup {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance

private abbrev evalFamilySpace {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance

attribute [local instance 2300] evalFamilyGroup evalFamilySpace

private theorem scalar_barrier_of_field
    {Z X K : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    {U : Set Z} {d k : ℕ} (β : Fin d → X) (γ : Fin k → K)
    (A : Z → X →L[ℝ] X →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ K))
    (sa : ContDiffOn ℝ ∞ A U)
    (val : ∀ z, z ∈ U → X → X → K → ℝ)
    (hread : ∀ z (hz : z ∈ U) u v Q,
      (cubicKernelCoordinatesEquiv (Module.Dual ℝ K)).symm (A z u v) Q = val z hz u v Q)
    (R : Z → Z → Prop)
    (hfiber : ∀ z z', R z z' → A z = A z') :
    ∃ F : Z → Fin d → Fin d → Fin k → ℝ,
      (∀ i j r, ContDiffOn ℝ ∞ (fun w => F w i j r) U) ∧
      (∀ z (hz : z ∈ U) i j r, F z i j r = val z hz (β i) (β j) (γ r)) ∧
      (∀ z z', R z z' → ∀ i j r, F z i j r = F z' i j r) := by
  let enc := cubicKernelCoordinatesEquiv (Module.Dual ℝ K)
  refine ⟨fun w i j r => enc.symm (A w (β i) (β j)) (γ r), ?_, ?_, ?_⟩
  · intro i j r
    let evalQ : Module.Dual ℝ K →ₗ[ℝ] ℝ :=
      { toFun := fun φ => φ (γ r)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let ev : CubicKernelCoordinates (Module.Dual ℝ K) →L[ℝ] ℝ :=
      (evalQ.comp enc.symm.toLinearMap).toContinuousLinearMap
    exact ev.contDiff.comp_contDiffOn
      ((sa.clm_apply (contDiffOn_const (c := β i))).clm_apply (contDiffOn_const (c := β j)))
  · intro z hz i j r
    exact hread z hz (β i) (β j) (γ r)
  · intro z z' hR i j r
    exact congrArg (fun T => enc.symm (T (β i) (β j)) (γ r)) (hfiber z z' hR)

end ScalarBarrier

section AbstractAssembly
attribute [local instance] ordinaryFormAddGroup
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 400000

private noncomputable def normedFinBasis (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :=
  Module.finBasis ℝ X

private noncomputable def normedKerFinBasis {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) :=
  Module.finBasis ℝ C.ker

private theorem assemble_direction_field_of_scalar
    {Z X E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (U : Set Z) (z₀ : Z) (hz₀ : z₀ ∈ U)
    (W : Z → Submodule ℝ (LinearMap.BilinForm ℝ X))
    (D₁ : ∀ z, z ∈ U → W z →ₗ[ℝ] E)
    {d k : ℕ} (β : Module.Basis (Fin d) ℝ X) (γ : Module.Basis (Fin k) ℝ (D₁ z₀ hz₀).ker)
    (e : ∀ z (hz : z ∈ U), (D₁ z₀ hz₀).ker → (D₁ z hz).ker)
    (he₀ : ∀ Q, e z₀ hz₀ Q = Q)
    (he_surj : ∀ z (hz : z ∈ U), Surjective (e z hz))
    (he_repr : ∀ z (hz : z ∈ U) u v Q,
      (e z hz Q).val.val u v = ∑ r, γ.coord r Q * (e z hz (γ r)).val.val u v)
    (F : Z → Fin d → Fin d → Fin k → ℝ)
    (hF_sm : ∀ i j r, ContDiffOn ℝ ∞ (fun w => F w i j r) U)
    (hF_read : ∀ z (hz : z ∈ U) i j r,
      F z i j r = (e z hz (γ r)).val.val (β i) (β j)) :
    ∃ A : Z → X →L[ℝ] X →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ (D₁ z₀ hz₀).ker),
      (∀ u v : X, ContDiffOn ℝ ∞ (fun w => A w u v) U) ∧
      (∀ (R : Submodule ℝ X) (ξ : X),
        Surjective (intrinsicTerminalSchur (W z₀) R (D₁ z₀ hz₀) ξ) →
        Surjective ((rankQNormalBlock (A z₀ ξ)).comp ((A z₀).comp R.subtypeL))) ∧
      (∀ z (hz : z ∈ U) u,
        (A z u).ker = rightAt (W z) (D₁ z hz) u ∧
          ∀ v Q, (cubicKernelCoordinatesEquiv (Module.Dual ℝ (D₁ z₀ hz₀).ker)).symm (A z u v) Q =
            pencilAt (W z) (D₁ z hz) u v (e z hz Q)) ∧
      (∀ z z', (∀ i j r, F z i j r = F z' i j r) → A z = A z') := by
  let C₀ := D₁ z₀ hz₀
  let Y := CubicKernelCoordinates (Module.Dual ℝ C₀.ker)
  let enc := cubicKernelCoordinatesEquiv (Module.Dual ℝ C₀.ker)
  let eDual (r : Fin k) : Y := enc (γ.coord r)
  let G (w : Z) (i j : Fin d) : Y := ∑ r, F w i j r • eDual r
  let A (w : Z) : X →L[ℝ] X →L[ℝ] Y :=
    ∑ i, (β.coord i).toContinuousLinearMap.smulRight
      (∑ j, (β.coord j).toContinuousLinearMap.smulRight (G w i j))
  have hA_apply (w : Z) (u v : X) :
      A w u v = ∑ i, (β.coord i u) • ∑ j, (β.coord j v) • G w i j := by
    change (∑ i, (β.coord i).toContinuousLinearMap.smulRight
        (∑ j, (β.coord j).toContinuousLinearMap.smulRight (G w i j))) u v = _
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.smul_apply]
  have hG_smooth (i j : Fin d) : ContDiffOn ℝ ∞ (fun w => G w i j) U := by
    refine ContDiffOn.sum fun r _ => ?_
    let sc : ℝ →L[ℝ] Y := (ContinuousLinearMap.id ℝ ℝ).smulRight (eDual r)
    exact sc.contDiff.comp_contDiffOn (hF_sm i j r)
  have hA_smooth (u v : X) : ContDiffOn ℝ ∞ (fun w => A w u v) U := by
    have hfun : (fun w => A w u v) = fun w => ∑ i, (β.coord i u) • ∑ j, (β.coord j v) • G w i j :=
      funext fun w => hA_apply w u v
    rw [hfun]
    exact ContDiffOn.sum fun i _ => (ContDiffOn.sum fun j _ => (hG_smooth i j).const_smul _).const_smul _
  have hG_read (z : Z) (hz : z ∈ U) (i j : Fin d) (Q : C₀.ker) :
      enc.symm (G z i j) Q = (e z hz Q).val.val (β i) (β j) := by
    have hsum : enc.symm (G z i j) Q = ∑ r, F z i j r * γ.coord r Q := by
      simp only [G, eDual, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, LinearEquiv.symm_apply_apply]
    rw [hsum, he_repr z hz (β i) (β j) Q]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hF_read z hz i j r, mul_comm]
  have actual (z : Z) (hz : z ∈ U) (u v : X) (Q : C₀.ker) :
      enc.symm (A z u v) Q = pencilAt (W z) (D₁ z hz) u v (e z hz Q) := by
    let Bform : LinearMap.BilinForm ℝ X := (e z hz Q).val.val
    rw [hA_apply]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    calc
      ∑ i, β.coord i u * ∑ j, β.coord j v * enc.symm (G z i j) Q
          = ∑ i, β.coord i u * ∑ j, β.coord j v * Bform (β i) (β j) := by
              refine Finset.sum_congr rfl fun i _ => congrArg (β.coord i u * ·) ?_
              refine Finset.sum_congr rfl fun j _ => congrArg (β.coord j v * ·) (hG_read z hz i j Q)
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
  have hcenter : A z₀ = originalDirectionOperator (W z₀) C₀ := by
    apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
    apply enc.symm.injective; apply LinearMap.ext; intro Q
    let row := pencilAt (W z₀) C₀ u v
    exact (actual z₀ hz₀ u v Q).trans
      ((congrArg row (he₀ Q)).trans (DFunLike.congr_fun (enc.symm_apply_apply row) Q).symm)
  refine ⟨A, hA_smooth, fun R ξ onto => original_schur_normal_onto_of_eq (W z₀) C₀ hcenter R ξ onto, ?_, ?_⟩
  · intro z hz u
    refine ⟨?_, actual z hz u⟩
    ext v
    change A z u v = 0 ↔ pencilAt (W z) (D₁ z hz) u v = 0
    constructor
    · intro h
      apply LinearMap.ext; intro t
      obtain ⟨Q, rfl⟩ := he_surj z hz t
      have zero : enc.symm (A z u v) = 0 := (congrArg enc.symm h).trans enc.symm.map_zero
      exact (actual z hz u v Q).symm.trans (DFunLike.congr_fun zero Q)
    · intro h
      apply enc.symm.injective; rw [map_zero]
      exact LinearMap.ext fun Q => (actual z hz u v Q).trans (DFunLike.congr_fun h (e z hz Q))
  · intro z z' hsame
    apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
    rw [hA_apply, hA_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (β.coord i u • ·) ?_
    refine Finset.sum_congr rfl fun j _ => congrArg (β.coord j v • ·) ?_
    refine Finset.sum_congr rfl fun r _ => congrArg (· • eDual r) (hsame i j r)

end AbstractAssembly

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
attribute [local instance 2300] evalFamilyGroup evalFamilySpace

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 250000 in
private theorem fixed_value_direction_eval_scalar
    (width : lo < hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (q : Parameter) (a : ChartSpace) (ha : (q, a) ∈ P.rawSource)
    (imm : ∀ y, Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (hf : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    {d k : ℕ} (β : Fin d → Cov) (γ : Fin k → (AtCompression q a ha imm).ker) :
    ∃ F : Parameter × ChartSpace → Fin d → Fin d → Fin k → ℝ,
      (∀ i j r, ContDiffOn ℝ ∞ (fun w => F w i j r) P.rawSource) ∧
      (∀ p x (hx : (p, x) ∈ P.rawSource) i j r,
        F (p, x) i j r = (P.varyingStressEquiv b q a ha p x hx imm (γ r)).val.val (β i) (β j)) ∧
      (∀ p p' x, (p, x) ∈ P.rawSource → (p', x) ∈ P.rawSource →
        (∀ i, materialPairRead z (f := f) ord radius B (μ x) p i 0 =
          materialPairRead z (f := f) ord radius B (μ x) p' i 0) →
        ∀ i j r, F (p, x) i j r = F (p', x) i j r) := by
  obtain ⟨A, sa, _, hread, hfiber⟩ :=
    P.fixed_value_direction_field b width spray q a ha imm hf hflag hsite
  obtain ⟨F, hF_sm, hF_read, hF_fib⟩ :=
    scalar_barrier_of_field β γ A sa
      (fun w hw u v Q => (P.varyingStressEquiv b q a ha w.1 w.2 hw imm Q).val.val u v)
      (fun w hw u v Q => (hread w.1 w.2 hw u).2 v Q)
      (fun w w' => w ∈ P.rawSource ∧ w' ∈ P.rawSource ∧ w.2 = w'.2 ∧
        ∀ i, materialPairRead z (f := f) ord radius B (μ w.2) w.1 i 0 =
          materialPairRead z (f := f) ord radius B (μ w.2) w'.1 i 0)
      (fun w w' ⟨hw, hw', hx, hsame⟩ => by
        rcases w with ⟨p, x⟩; rcases w' with ⟨p', x'⟩; dsimp only at hx hw hw' hsame; subst hx
        exact hfiber p p' x hw hw' hsame)
  exact ⟨F, hF_sm, fun p x hx => hF_read (p, x) hx,
    fun p p' x hp hp' same => hF_fib (p, x) (p', x) ⟨hp, hp', rfl, same⟩⟩

private theorem varyingStressEquiv_eval_linear_barrier
    (q : Parameter) (a : ChartSpace) (ha : (q, a) ∈ P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p, x) ∈ P.rawSource)
    (imm : ∀ y, Injective (mfderiv IM 𝓘(ℝ,Amb) f y)) :
    Surjective (fun Q => P.varyingStressEquiv b q a ha p x hx imm Q) ∧
    (∀ Q₀ : (AtCompression q a ha imm).ker,
      (∀ x₁ x₂ : Cov, Q₀.val.val x₁ x₂ = 0) →
      ∀ u v : Cov, (P.varyingStressEquiv b q a ha p x hx imm Q₀).val.val u v = 0) ∧
    (∀ Q₁ Q₂ Q₃ : (AtCompression q a ha imm).ker,
      (∀ x₁ x₂ : Cov, Q₃.val.val x₁ x₂ = Q₁.val.val x₁ x₂ + Q₂.val.val x₁ x₂) →
      ∀ u v : Cov,
        (P.varyingStressEquiv b q a ha p x hx imm Q₃).val.val u v =
          (P.varyingStressEquiv b q a ha p x hx imm Q₁).val.val u v +
          (P.varyingStressEquiv b q a ha p x hx imm Q₂).val.val u v) ∧
    (∀ (c : ℝ) (Q₁ Q₂ : (AtCompression q a ha imm).ker),
      (∀ x₁ x₂ : Cov, Q₂.val.val x₁ x₂ = c * Q₁.val.val x₁ x₂) →
      ∀ u v : Cov,
        (P.varyingStressEquiv b q a ha p x hx imm Q₂).val.val u v =
          c * (P.varyingStressEquiv b q a ha p x hx imm Q₁).val.val u v) := by
  let e := P.varyingStressEquiv b q a ha p x hx imm
  refine ⟨e.surjective, ?_, ?_, ?_⟩
  · intro Q₀ h0 u v
    have hQ : Q₀ = 0 := Subtype.ext (Subtype.ext (LinearMap.ext fun x₁ => LinearMap.ext fun x₂ => h0 x₁ x₂))
    rw [hQ, map_zero]; rfl
  · intro Q₁ Q₂ Q₃ hadd u v
    have hQ : Q₃ = Q₁ + Q₂ := Subtype.ext (Subtype.ext (LinearMap.ext fun x₁ => LinearMap.ext fun x₂ => hadd x₁ x₂))
    rw [hQ, map_add]; rfl
  · intro c Q₁ Q₂ hsmul u v
    have hQ : Q₂ = c • Q₁ := Subtype.ext (Subtype.ext (LinearMap.ext fun x₁ => LinearMap.ext fun x₂ => hsmul x₁ x₂))
    rw [hQ, map_smul]; rfl

end With2100

section PublicNo2100
attribute [local instance] ordinaryFormAddGroup
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 50

attribute [local irreducible] MaterialKernelPatch.cubicCompression
  MaterialKernelPatch.cubicOperator MaterialKernelPatch.varyingStressEquiv

/-- Evaluation-smooth version of `MaterialKernelPatch.fixed_value_direction_field`
assembled natively without `2100` `ContinuousLinearMap.toNormedAddCommGroup`
and with the shared `ordinaryFormAddGroup`, returning the rectangular Schur
surjectivity transfer directly so `originalDirectionOperator` is never unified
across distinct `AddCommGroup W` instances on concrete `Forms`. -/
theorem MaterialKernelPatch.fixed_value_direction_field_eval
    (width : lo < hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (q : Parameter) (a : ChartSpace) (ha : (q, a) ∈ P.rawSource)
    (imm : ∀ y, Injective (mfderiv IM 𝓘(ℝ,Amb) f y))
    (hf : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    ∃ A : Parameter × ChartSpace → Cov →L[ℝ] Cov →L[ℝ]
        CubicKernelCoordinates (Module.Dual ℝ (AtCompression q a ha imm).ker),
      (∀ u v : Cov, ContDiffOn ℝ ∞ (fun w => A w u v) P.rawSource) ∧
      (∀ (R : Submodule ℝ Cov) (ξ : Cov),
        Surjective (intrinsicTerminalSchur (Forms b P (MarkAt q a)) R (AtCompression q a ha imm) ξ) →
        Surjective ((rankQNormalBlock (A (q, a) ξ)).comp ((A (q, a)).comp R.subtypeL))) ∧
      (∀ p x (hx : (p, x) ∈ P.rawSource) u,
        (A (p, x) u).ker = rightAt (Forms b P (MarkAt p x)) (AtCompression p x hx imm) u ∧
          ∀ v Q, (cubicKernelCoordinatesEquiv (Module.Dual ℝ (AtCompression q a ha imm).ker)).symm (A (p, x) u v) Q =
            pencilAt (Forms b P (MarkAt p x)) (AtCompression p x hx imm) u v
              (P.varyingStressEquiv b q a ha p x hx imm Q)) ∧
      ∀ p p' x, (p, x) ∈ P.rawSource → (p', x) ∈ P.rawSource →
        (∀ i, materialPairRead z (f := f) ord radius B (μ x) p i 0 =
          materialPairRead z (f := f) ord radius B (μ x) p' i 0) → A (p, x) = A (p', x) := by
  let β := normedFinBasis Cov
  let γ := normedKerFinBasis (Forms b P (MarkAt q a)) (AtCompression q a ha imm)
  obtain ⟨F, hF_sm, hF_read, hF_fiber⟩ :=
    fixed_value_direction_eval_scalar b P width spray q a ha imm hf hflag hsite
      (fun i => β i) (fun r => γ r)
  have hbar := fun w (hw : w ∈ P.rawSource) =>
    varyingStressEquiv_eval_linear_barrier b P q a ha w.1 w.2 hw imm
  have he_repr : ∀ w (hw : w ∈ P.rawSource) u v (Q : (AtCompression q a ha imm).ker),
      (P.varyingStressEquiv b q a ha w.1 w.2 hw imm Q).val.val u v =
        ∑ r, γ.coord r Q * (P.varyingStressEquiv b q a ha w.1 w.2 hw imm (γ r)).val.val u v := by
    intro w hw u v Q
    obtain ⟨_, h0, hadd, hsmul⟩ := hbar w hw
    have hsum : ∀ (s : Finset _),
        (P.varyingStressEquiv b q a ha w.1 w.2 hw imm (∑ r ∈ s, γ.coord r Q • γ r)).val.val u v =
          ∑ r ∈ s, γ.coord r Q * (P.varyingStressEquiv b q a ha w.1 w.2 hw imm (γ r)).val.val u v := by
      classical
      intro s
      refine Finset.induction_on s ?_ ?_
      · rw [Finset.sum_empty, Finset.sum_empty]
        exact h0 0 (fun _ _ => rfl) u v
      · intro r s hr ih
        rw [Finset.sum_insert hr, Finset.sum_insert hr]
        rw [hadd (γ.coord r Q • γ r) (∑ j ∈ s, γ.coord j Q • γ j)
          (γ.coord r Q • γ r + ∑ j ∈ s, γ.coord j Q • γ j) (fun _ _ => rfl) u v]
        rw [hsmul (γ.coord r Q) (γ r) (γ.coord r Q • γ r) (fun _ _ => rfl) u v, ih]
    simpa only [γ.sum_repr Q] using hsum Finset.univ
  obtain ⟨A, hA_sm, hA_onto, hA_read, hA_eq⟩ :=
    assemble_direction_field_of_scalar (Z := Parameter × ChartSpace) (X := Cov) (E := Fin (n - 1) → ℝ)
      P.rawSource (q, a) ha
      (fun w => Forms b P (MarkAt w.1 w.2))
      (fun w hw => AtCompression w.1 w.2 hw imm)
      β γ
      (fun w hw Q => P.varyingStressEquiv b q a ha w.1 w.2 hw imm Q)
      (P.varyingStressEquiv_self b q a ha imm)
      (fun w hw => (hbar w hw).1)
      he_repr
      F hF_sm (fun w hw i j r => hF_read w.1 w.2 hw i j r)
  exact ⟨A, hA_sm, hA_onto, fun p x hx u => hA_read (p, x) hx u,
    fun p p' x hp hp' same => hA_eq (p, x) (p', x) (hF_fiber p p' x hp hp' same)⟩

end PublicNo2100

end Patch

#print axioms MaterialKernelPatch.fixed_value_direction_field_eval

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
