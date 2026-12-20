import CriticalEmbedding.Coefficients.NativeFixedValueDirectionField
import CriticalEmbedding.Coefficients.NativeOrdinaryFormGroup
import CriticalEmbedding.Coefficients.NativeOrdinarySchurNormal
import CriticalEmbedding.Coefficients.NativeOrdinarySchurTransport
import CriticalEmbedding.Coefficients.NativeSignedMarkNeighborhood

/-!
# Scalar-barrier bridge for the fixed-value direction field

Calls `MaterialKernelPatch.fixed_value_direction_field` inside an isolated
`With2100` section that extracts ONLY scalar real functions
`F : Parameter × ChartSpace → Fin d → Fin d → Fin k → ℝ` together with a
purely real-valued linearity barrier for `MaterialKernelPatch.varyingStressEquiv`.

The polymorphic `AbstractAssembly` section builds the bilinear operator
`A : Z → X →L[ℝ] X →L[ℝ] Y` internally over an abstract `[NormedAddCommGroup X]`
and directly applies `original_signed_moving_schur_chart_of_eval` and
`transport_original_presented_rows_of_eval`, so concrete callers over
`Cov = Model →L[ℝ] ℝ` never expose or unify `Cov →L[ℝ] Cov →L[ℝ] Y` across
`ContinuousLinearMap.topologicalSpace` vs `PseudoMetricSpace`.
-/

noncomputable section
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxRecDepth 8192
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils
  CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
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
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance scalarFormGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance scalarFormSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance scalarOpGroup {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    NormedAddCommGroup (W →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := X →L[ℝ] X →L[ℝ] ℝ)

private local instance scalarOpSpace {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    NormedSpace ℝ (W →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := W) (F := X →L[ℝ] X →L[ℝ] ℝ)

private theorem scalar_smooth_of_cubic
    {Z V W G X : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set Z} (split : G × W →L[ℝ] V)
    (F : Z → V →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) (L : Z → G →L[ℝ] W)
    (sf : ContDiffOn ℝ ∞ F U) (sl : ContDiffOn ℝ ∞ L U)
    (g : G) (u v : X) :
    ContDiffOn ℝ ∞ (fun z => F z (split (g, L z g)) u v) U := by
  have sk : ContDiffOn ℝ ∞ (fun _ : Z => g) U := contDiffOn_const
  have moved : ContDiffOn ℝ ∞ (fun z => split (g, L z g)) U :=
    split.contDiff.comp_contDiffOn (sk.prodMk (sl.clm_apply sk))
  exact ((sf.clm_apply moved).clm_apply (contDiffOn_const (c := u))).clm_apply
    (contDiffOn_const (c := v))

end ScalarBarrier

section AbstractAssembly
attribute [local instance] ordinaryFormAddGroup
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 400000

def normedFinBasis (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :=
  Module.finBasis ℝ X

def normedKerFinBasis {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) :=
  Module.finBasis ℝ C.ker

theorem eval_repr_of_linear_barrier {K : Type*} [AddCommGroup K] [Module ℝ K]
    {k : ℕ} (γ : Module.Basis (Fin k) ℝ K)
    (f : K → ℝ) (h0 : f 0 = 0)
    (hadd : ∀ a b, f (a + b) = f a + f b)
    (hsmul : ∀ (c : ℝ) a, f (c • a) = c * f a)
    (Q : K) : f Q = ∑ r, γ.coord r Q * f (γ r) := by
  have hsum : ∀ s : Finset (Fin k),
      f (∑ r ∈ s, γ.coord r Q • γ r) = ∑ r ∈ s, γ.coord r Q * f (γ r) := by
    classical
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [Finset.sum_empty, Finset.sum_empty]; exact h0
    · intro r s hr ih
      rw [Finset.sum_insert hr, Finset.sum_insert hr, hadd, hsmul, ih]
  have hrep : ∑ r, γ.coord r Q • γ r = Q := by
    simpa only [Module.Basis.coord_apply] using γ.sum_repr Q
  simpa only [hrep] using hsum Finset.univ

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
            pencilAt (W z) (D₁ z hz) u v (e z hz Q)) := by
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
    simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', _root_.smul_apply]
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
              rw [map_sum Bform]
              simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      _ = Bform u v := by
              have hu : ∑ i, β.coord i u • β i = u := by
                simpa only [Module.Basis.coord_apply] using β.sum_repr u
              have hv : ∑ j, β.coord j v • β j = v := by
                simpa only [Module.Basis.coord_apply] using β.sum_repr v
              rw [hu, hv]
      _ = _ := rfl
  have hcenter : A z₀ = originalDirectionOperator (W z₀) C₀ := by
    apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
    apply enc.symm.injective; apply LinearMap.ext; intro Q
    let row := pencilAt (W z₀) C₀ u v
    exact (actual z₀ hz₀ u v Q).trans
      ((congrArg row (he₀ Q)).trans (DFunLike.congr_fun (enc.symm_apply_apply row) Q).symm)
  refine ⟨A, hA_smooth, fun R ξ onto => original_schur_normal_onto_of_eq (W z₀) C₀ hcenter R ξ onto, ?_⟩
  intro z hz u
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
    exact enc.symm.injective
      ((LinearMap.ext fun Q => (actual z hz u v Q).trans (DFunLike.congr_fun h (e z hz Q))).trans
        enc.symm.map_zero.symm)

/-- Build the moving signed Schur chart directly from the scalar direction table `F`,
returning norm-ball witnesses so concrete `Cov` callers never unify `Cov →L[ℝ] Cov →L[ℝ] Y`
or `ContinuousLinearMap.topologicalSpace`. -/
theorem moving_schur_chart_of_scalar
    {Z X E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (U : Set Z) (hU : IsOpen U) (z₀ : Z) (hz₀ : z₀ ∈ U)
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
      F z i j r = (e z hz (γ r)).val.val (β i) (β j))
    (ξ : X) (K R : Submodule ℝ X) (hR : R ≤ K)
    (onto : Surjective (intrinsicTerminalSchur (W z₀) R (D₁ z₀ hz₀) ξ))
    (σ : (D₁ z₀ hz₀).ker) (sign : ℝ)
    (hpos : 0 < sign * σ.val.val ξ ξ) :
    let C₀ := D₁ z₀ hz₀
    let σ₀ := cubicKernelCoordinatesEquiv C₀.ker σ
    ∃ θ : Z × K → K,
      (∃ r₁ : ℝ, 0 < r₁ ∧ ∀ a : K, ‖(a : X)‖ < r₁ → θ (z₀, a) = a) ∧
      ∃ r₂ : ℝ, 0 < r₂ ∧
        ∀ y : (Z × K) × CubicKernelCoordinates C₀.ker,
          dist y.1.1 z₀ < r₂ → ‖(y.1.2 : X)‖ < r₂ → dist y.2 σ₀ < r₂ →
          ∃ hz : y.1.1 ∈ U,
            let v := ξ + (θ y.1 : X)
            let ref := ξ + (y.1.2 : X)
            let Q := e y.1.1 hz ((cubicKernelCoordinatesEquiv C₀.ker).symm y.2)
            ContDiffAt ℝ ∞ θ y.1 ∧ (fderiv ℝ (fun a => θ (y.1.1, a)) y.1.2).IsInvertible ∧
            finrank ℝ (rightAt (W y.1.1) (D₁ y.1.1 hz) v) =
              finrank ℝ (rightAt (W z₀) C₀ ref) ∧
            0 < sign * Q.val.val v v := by
  intro C₀ σ₀
  obtain ⟨A, hA_sm, hA_onto, hA_read⟩ :=
    assemble_direction_field_of_scalar U z₀ hz₀ W D₁ β γ e he₀ he_surj he_repr F hF_sm hF_read
  have hstart : 0 < sign * coefficientPair C₀.ker (A z₀ ξ ξ) σ₀ := by
    have hpair : coefficientPair C₀.ker (A z₀ ξ ξ) σ₀ = σ.val.val ξ ξ :=
      ((coefficientPair_apply C₀.ker (A z₀ ξ ξ) σ₀).trans
        ((hA_read z₀ hz₀ ξ).2 ξ ((cubicKernelCoordinatesEquiv C₀.ker).symm σ₀))).trans
        (congrArg (fun t : C₀.ker => t.val.val ξ ξ)
          ((congrArg (e z₀ hz₀) ((cubicKernelCoordinatesEquiv C₀.ker).symm_apply_apply σ)).trans
            (he₀ σ)))
    rw [hpair]
    exact hpos
  obtain ⟨θ, hfixed, hvary⟩ :=
    original_signed_moving_schur_chart_of_eval A U hU z₀ hz₀ hA_sm ξ K R hR
      (hA_onto R ξ onto) (coefficientPair C₀.ker) σ₀ sign hstart
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hfixed
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp hvary
  refine ⟨θ, ⟨r₁, hr₁, fun a ha => hball₁ ?_⟩, ⟨r₂, hr₂, fun y h1 h2 h3 => ?_⟩⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Submodule.coe_zero, dist_zero_right]; exact ha
  · have hy : y ∈ Metric.ball ((z₀, (0 : K)), σ₀) r₂ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
      refine ⟨⟨h1, ?_⟩, h3⟩
      rw [Subtype.dist_eq, Submodule.coe_zero, dist_zero_right]; exact h2
    obtain ⟨hz, hcd, hinv, hdim, hpos'⟩ := hball₂ hy
    let v : X := ξ + (θ y.1 : X)
    let ref : X := ξ + (y.1.2 : X)
    have hdim' :
        finrank ℝ (rightAt (W y.1.1) (D₁ y.1.1 hz) v) =
          finrank ℝ (rightAt (W z₀) C₀ ref) :=
      (congrArg (fun S : Submodule ℝ X => finrank ℝ S) (hA_read y.1.1 hz v).1).symm.trans
        (hdim.trans (congrArg (fun S : Submodule ℝ X => finrank ℝ S) (hA_read z₀ hz₀ ref).1))
    have hpair' :
        coefficientPair C₀.ker (A y.1.1 v v) y.2 =
          (e y.1.1 hz ((cubicKernelCoordinatesEquiv C₀.ker).symm y.2)).val.val v v :=
      (coefficientPair_apply C₀.ker (A y.1.1 v v) y.2).trans
        ((hA_read y.1.1 hz v).2 v ((cubicKernelCoordinatesEquiv C₀.ker).symm y.2))
    exact ⟨hz, hcd, hinv, hdim', hpair' ▸ hpos'⟩

/-- Transport the moving ordinary right and left rows directly from the scalar
direction table `F`, keeping `A : Z → X →L[ℝ] X →L[ℝ] Y` purely internal to this
polymorphic section. -/
theorem transport_rows_of_scalar
    {Z T X E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {Y : Z → Type*} [∀ z, AddCommGroup (Y z)] [∀ z, Module ℝ (Y z)]
    (U : Set Z) (hU : IsOpen U) (z₀ : Z) (hz₀ : z₀ ∈ U)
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
      F z i j r = (e z hz (γ r)).val.val (β i) (β j))
    (K : Submodule ℝ X) (u : X) (time : T) (ψ : T → K)
    (r : T → Fin 2 → X)
    (l : T → Fin 2 → CubicKernelCoordinates (Module.Dual ℝ (D₁ z₀ hz₀).ker))
    (onto : Surjective (intrinsicTerminalSchur (W z₀) K (D₁ z₀ hz₀) (u + (ψ time : X))))
    (cot : ∀ z, z ∈ U → X ≃ₗ[ℝ] Y z)
    (polar : ∀ z, z ∈ U → X → Y z → CubicKernelCoordinates (Module.Dual ℝ (D₁ z₀ hz₀).ker) → ℝ)
    (hpolar : ∀ z (hz : z ∈ U) χ v (s : CubicKernelCoordinates (Module.Dual ℝ (D₁ z₀ hz₀).ker)),
      (e z hz ((originalOpeningRiesz (W z₀) (D₁ z₀ hz₀)).symm s)).val.val χ v =
        polar z hz χ (cot z hz v) s)
    (ref : ∀ᶠ t in 𝓝 time,
      let ξ := u + (ψ t : X)
      ContDiffAt ℝ ∞ ψ t ∧ (∀ i, ContDiffAt ℝ ∞ (fun v => r v i) t) ∧
      (∀ i, ContDiffAt ℝ ∞ (fun v => l v i) t) ∧
      (∀ i, cot z₀ hz₀ (r t i) ∈ (rightAt (W z₀) (D₁ z₀ hz₀) ξ).map (cot z₀ hz₀).toLinearMap) ∧
      ∀ i η, polar z₀ hz₀ ξ η (l t i) = 0) :
    ∃ (angle : Z × T → X) (right : Z × T → Fin 2 → X)
      (left : Z × T → Fin 2 → CubicKernelCoordinates (Module.Dual ℝ (D₁ z₀ hz₀).ker)),
      (∀ᶠ t in 𝓝 time, angle (z₀, t) = u + (ψ t : X) ∧ right (z₀, t) = r t ∧ left (z₀, t) = l t) ∧
      ∀ᶠ y in 𝓝 (z₀, time), ∃ hz : y.1 ∈ U,
        ContDiffAt ℝ ∞ angle y ∧ (∀ i, ContDiffAt ℝ ∞ (fun v => right v i) y) ∧
        (∀ i, ContDiffAt ℝ ∞ (fun v => left v i) y) ∧
        finrank ℝ (rightAt (W y.1) (D₁ y.1 hz) (angle y)) =
          finrank ℝ (rightAt (W z₀) (D₁ z₀ hz₀) (u + (ψ y.2 : X))) ∧
        (∀ i, right y i ∈ rightAt (W y.1) (D₁ y.1 hz) (angle y)) ∧
        (∀ i, cot y.1 hz (right y i) ∈ (rightAt (W y.1) (D₁ y.1 hz) (angle y)).map (cot y.1 hz).toLinearMap) ∧
        ∀ i η, polar y.1 hz (angle y) η (left y i) = 0 := by
  obtain ⟨A, hA_sm, hA_onto, hA_read⟩ :=
    assemble_direction_field_of_scalar U z₀ hz₀ W D₁ β γ e he₀ he_surj he_repr F hF_sm hF_read
  exact transport_original_presented_rows_of_eval A U hU z₀ hz₀ hA_sm K u time ψ r l
    (hA_onto K (u + (ψ time : X)) onto)
    (fun z hz χ => rightAt (W z) (D₁ z hz) χ) cot polar
    (fun z hz χ => (hA_read z hz χ).1)
    (fun z hz χ v s =>
      (ordinaryOpeningRiesz_pair_eval (W z₀) (D₁ z₀ hz₀) s (A z χ v)).trans
        (((hA_read z hz χ).2 v ((originalOpeningRiesz (W z₀) (D₁ z₀ hz₀)).symm s)).trans
          (hpolar z hz χ v s)))
    ref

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
attribute [local instance] ordinaryFormAddGroup

private local instance evalFormGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance evalFormSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance evalOpGroup {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedAddCommGroup (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

private local instance evalOpSpace {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedSpace ℝ (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 240000 in
set_option maxHeartbeats 600000 in
theorem MaterialKernelPatch.fixed_value_direction_eval_scalar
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
  let split := (supportedRankKernelCoordinates (MaterialKernelPatch.compression P (MaterialKernelPatch.center P))).toContinuousLinearMap
  let s (w : Parameter × ChartSpace) := MarkAt w.1 w.2
  let q_vec (r : Fin k) := (P.graphFrameEquiv b q a ha imm).symm (γ r)
  let F (w : Parameter × ChartSpace) (i j : Fin d) (r : Fin k) : ℝ :=
    P.cubicOperator b (s w) (split (q_vec r, (P.rawRead w).1 (q_vec r))) (β i) (β j)
  have rawSm := P.raw_submersion.2.1
  have ms : ContDiffOn ℝ ∞ s P.rawSource := contDiffOn_snd.prodMk rawSm.snd
  have ci := P.cubic_inputs b hf hflag hsite
  have hOp : ContDiffOn ℝ ∞ (fun w => P.cubicOperator b (s w)) P.rawSource :=
    ci.2.1.comp ms (fun w hw => ci.2.2.2.2 w hw)
  refine ⟨F, ?_, fun p x hx i j r => rfl, ?_⟩
  · intro i j r
    exact scalar_smooth_of_cubic split (fun w => P.cubicOperator b (s w))
      (fun w => (P.rawRead w).1) hOp rawSm.fst (q_vec r) (β i) (β j)
  · intro p p' x hp hp' same i j r
    exact P.fixed_value_stress_read b width spray q a ha p p' x hp hp' imm same (γ r) (β i) (β j)

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 400000 in
theorem MaterialKernelPatch.varyingStressEquiv_eval_linear_barrier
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
    exact congrArg (fun t => t.val.val u v) ((congrArg e hQ).trans e.map_zero)
  · intro Q₁ Q₂ Q₃ hadd u v
    have hQ : Q₃ = Q₁ + Q₂ := Subtype.ext (Subtype.ext (LinearMap.ext fun x₁ => LinearMap.ext fun x₂ => hadd x₁ x₂))
    exact congrArg (fun t => t.val.val u v) ((congrArg e hQ).trans (e.map_add Q₁ Q₂))
  · intro c Q₁ Q₂ hsmul u v
    have hQ : Q₂ = c • Q₁ := Subtype.ext (Subtype.ext (LinearMap.ext fun x₁ => LinearMap.ext fun x₂ => hsmul x₁ x₂))
    exact congrArg (fun t => t.val.val u v) ((congrArg e hQ).trans (e.map_smul c Q₁))

end With2100

end Patch

#print axioms moving_schur_chart_of_scalar
#print axioms transport_rows_of_scalar
#print axioms MaterialKernelPatch.fixed_value_direction_eval_scalar
#print axioms MaterialKernelPatch.varyingStressEquiv_eval_linear_barrier

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
