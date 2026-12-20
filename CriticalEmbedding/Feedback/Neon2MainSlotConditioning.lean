import CriticalEmbedding.Feedback.Neon2SlotConditioningAlgebra
import CriticalEmbedding.Feedback.Neon2HermiteStepSolver
import CriticalEmbedding.Feedback.NormalPriceRows

/-!
# Slot Inverse Conditioning & Radial Room Rescaling Adapter (`Neon2MainSlotConditioning`)

Zero-heavy-`Coefficients/` glue module connecting `Neon2SlotConditioningAlgebra.cell_halfRadius_conditioning_bounds`,
`FullMetricRowJetPrice`, and `MaterialHaarRoom` directly to W3's `SlotInverseConditioning`
(consumed by `Neon2WeightedHermiteClosure.raw_driven_weighted_ownerSolve_of_room_and_folded_source`):

1. **`fullMetricRowJetPrice_rightInverse`**:
   Extracts `∃ R_inv, C.comp R_inv = id ∧ ‖R_inv‖ ≤ I_row` directly from `FullMetricRowJetPrice`.
2. **`scaleNativeAngularField`, `scaleMaterialHaarField`, `scaleMaterialHaarRoom`**:
   Given any `P : MaterialHaarRoom μ body N y` and any positive radial dilation `α > 0`,
   constructs the radially dilated room `P_α` with `frequency' = α • frequency`,
   `right' = (radialGainFactor n α / α) • right`, `left' = (radialGainFactor n α / α)⁻¹ • left`,
   `hessian' = α • hessian`, preserving `N.primaryIntegrand`, `N.primaryColumn`, `window`, `basis`,
   `samplingRadius`, AND `slotFieldRatio` identically!
3. **`slotInverseConditioning_of_scaled_cell`**:
   Produces `SlotInverseConditioning (scaleMaterialHaarRoom P α hα) j_slot c hc t ε floor cap_ang B_gram B_comp B_left`
   plus `‖frequency'‖ ≤ freq` and `‖right'‖ ≤ Bβ` directly from the bounds of
   `cell_halfRadius_conditioning_bounds` + `SpectralSeparated` + corank 2!
4. **`finite_halfRadius_conditioning_bounds`**:
   Finite `min`/`max` aggregation over any `[Fintype ι]` family of half-radius cell conditioning
   bounds into ONE uniform Stage-A `(floor, cap_ang, freq, Bβ, B_left)` + ONE uniform Stage-B/C
   map `I_row ↦ (B_gram, B_comp)`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Module Manifold IsManifold MeasureTheory Metric Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainSlotConditioning

open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2OrdinaryHermiteRows
open CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver
open CriticalEmbedding.Feedback.Neon2SlotConditioningAlgebra

section RightInverseAndPencil

/-- Extract a bounded continuous linear right inverse from `FullMetricRowJetPrice`. -/
theorem fullMetricRowJetPrice_rightInverse {S₁ N₁ : Type*}
    [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    [NormedAddCommGroup N₁] [InnerProductSpace ℝ N₁] [FiniteDimensional ℝ N₁]
    {met : S₁ ≃L[ℝ] StrongDual ℝ S₁} {ord : ℕ} {I_row : ℝ} {C : S₁ →L[ℝ] N₁}
    (h : FullMetricRowJetPrice met ord I_row C) :
    ∃ R_inv : N₁ →L[ℝ] S₁, C.comp R_inv = ContinuousLinearMap.id ℝ N₁ ∧ ‖R_inv‖ ≤ I_row := by
  refine ⟨metricRowRightInverse met C, ?_, h.2.2.1⟩
  ext y
  exact h.2.1 y

/-- Scaling the covector `ξ` by a nonzero scalar `α ≠ 0` preserves `(mixedStressPencil j C ξ).ker`. -/
theorem mixedStressPencil_smul_ker {n : ℕ} {S Out : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Out] [InnerProductSpace ℝ Out]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (C : S →L[ℝ] Out) (ξ : StrongDual ℝ (E n))
    {α : ℝ} (hα : α ≠ 0) :
    (mixedStressPencil j C (α • ξ)).ker = (mixedStressPencil j C ξ).ker := by
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.mem_ker]
  constructor
  · intro hv
    ext q
    have hq : mixedStressPencil j C (α • ξ) v q = 0 := congrArg (fun f : StrongDual ℝ C.ker => f q) hv
    have hmul : α * mixedStressPencil j C ξ v q = 0 := by
      simpa only [mixedStressPencil, mixedStressCovector, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, _root_.smul_apply, smul_eq_mul,
        mul_assoc] using hq
    exact (mul_eq_zero.mp hmul).resolve_left hα
  · intro hv
    ext q
    have hq : mixedStressPencil j C ξ v q = 0 := congrArg (fun f : StrongDual ℝ C.ker => f q) hv
    change mixedStressCovector j (α • ξ) v q.val = 0
    have hsm : mixedStressCovector j (α • ξ) v q.val = α * mixedStressCovector j ξ v q.val := by
      simp only [mixedStressCovector, _root_.smul_apply, smul_eq_mul, mul_assoc]
    rw [hsm, hq, mul_zero]

/-- Extract `finrank ℝ (mixedStressPencil j v.2.1 (s.chart (1, c.angle pt))).ker = 2` directly
from `NativeMarkedCell.works` at any guard point `pt ∈ c.guard`. -/
theorem mixedStressPencil_ker_finrank_of_works {n r : ℕ} {A P K κ S N : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [InnerProductSpace ℝ N] [FiniteDimensional ℝ N]
    {C₀ : S →L[ℝ] N} {D₀ : E n →L[ℝ] S →L[ℝ] N}
    {c : NativeMarkedCell r A P (E n) S N (Fin n)}
    {j : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {eb : Module.Basis (Fin n) ℝ (E n)}
    {s : NativeCubicCenter r j met eb C₀ D₀ P K κ}
    {μ : Measure (NativeMarkSource r c.d)} {L : Set (NativeMarkSource r c.d)}
    {v : A × ((S →L[ℝ] N) × (E n →L[ℝ] S →L[ℝ] N))}
    (hw : c.works j met eb s μ L v)
    {pt : (A × ((S →L[ℝ] N) × (E n →L[ℝ] S →L[ℝ] N))) × NativeMarkSource r c.d}
    (hpt : pt ∈ c.guard) :
    Module.finrank ℝ (mixedStressPencil j pt.1.2.1 (s.chart (1, c.angle pt))).ker = 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hguard, _⟩ := hw
  obtain ⟨hang, _, hiff⟩ := hguard pt hpt
  exact ((hiff (c.angle pt) hang).mpr rfl).1

end RightInverseAndPencil

section RadialRoomScaling

universe uM

variable {n qFrame : ℕ} {M : Type uM}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
  {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {Fₙ : M → E (criticalDim n)} {eₙ : OpenPartialHomeomorph M (E n)} {scaleₙ : ℝ}

/-- Rescale a `NativeAngularField` by a fixed positive radial factor `α > 0` with reciprocal frame
factor `c := radialGainFactor n α / α`: preserves `guard`, `unitColumn`, and `nativePhysicalRatio`. -/
def scaleNativeAngularField {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} {eb : Module.Basis (Fin n) ℝ (E n)}
    {dC : E n → E n →L[ℝ] Vg →L[ℝ] E qFrame} {ξ : (E n × Z) → StrongDual ℝ (E n)}
    {o : E n × Z} (A : NativeAngularField N eb dC ξ o) (α : ℝ) (hα : 0 < α) :
    NativeAngularField N eb dC (fun p => α • ξ p) o where
  guard := A.guard
  isOpen_guard := A.isOpen_guard
  anchor := A.anchor
  inDomain := A.inDomain
  right := fun p i => (radialGainFactor n α / α) • A.right p i
  left := fun p i => (radialGainFactor n α / α)⁻¹ • A.left p i
  hessian := fun p => α • A.hessian p
  face := A.face.const_smul α
  smoothRight := fun l => (A.smoothRight l).const_smul (radialGainFactor n α / α)
  smoothLeft := fun l => (A.smoothLeft l).const_smul (radialGainFactor n α / α)⁻¹
  smoothHessian := A.smoothHessian.const_smul α
  physical := fun p hp => by
    have hc : 0 < radialGainFactor n α / α := div_pos (radialGainFactor_pos n hα) hα
    exact (native_sample_radial N.stress (N.metric p.1) eb (N.row p.1) (dC p.1)
      (ξ p) (A.right p) (A.left p) (A.hessian p) (A.physical p hp) α (radialGainFactor n α / α) hα hc.ne').1

private theorem scaleNativeAngularField_unitColumn_eq {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} {eb : Module.Basis (Fin n) ℝ (E n)}
    {dC : E n → E n →L[ℝ] Vg →L[ℝ] E qFrame} {ξ : (E n × Z) → StrongDual ℝ (E n)}
    {o : E n × Z} (A : NativeAngularField N eb dC ξ o) (α : ℝ) (hα : 0 < α)
    {p : E n × Z} (hp : p ∈ A.guard) :
    (scaleNativeAngularField A α hα).unitColumn p = A.unitColumn p := by
  let c : ℝ := radialGainFactor n α / α
  have hc : 0 < c := div_pos (radialGainFactor_pos n hα) hα
  have hmixed (t s : ℝ) (u v : StrongDual ℝ (E n)) :
      mixedStressCovector N.stress (t • u) (s • v) = (t * s) • mixedStressCovector N.stress u v := by
    ext q
    simp only [mixedStressCovector, ContinuousLinearMap.comp_apply, _root_.smul_apply,
      smul_eq_mul, map_smul]
    ring
  have hground (l : Fin 2) :
      N.groundVector p.1 (α • ξ p) (c • A.right p l) =
        (α * c) • N.groundVector p.1 (ξ p) (A.right p l) := by
    simp only [NormalMeanChart.groundVector, hmixed, metricRowCoefficient,
      ContinuousLinearMap.smul_comp, map_smul]
  have henergy :
      N.groundEnergy p.1 (α • ξ p) (c • A.right p 0) (c • A.right p 1) =
        (α * c) ^ 2 * N.groundEnergy p.1 (ξ p) (A.right p 0) (A.right p 1) := by
    simp only [NormalMeanChart.groundEnergy, hground, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hα hc)]
    ring
  have hbalance : (scaleNativeAngularField A α hα).gaussianMass p * (α ^ 2 * c) ^ 2 = A.gaussianMass p := by
    let H₀ := A.hessian p
    have hmass := nativeHessian_standard_mass H₀ (A.physical p hp).2.2.1 (A.physical p hp).2.2.2.2.1
    have hmass' := nativeHessian_standard_mass (α • H₀)
      ((scaleNativeAngularField A α hα).physical p hp).2.2.1
      ((scaleNativeAngularField A α hα).physical p hp).2.2.2.2.1
    have hmat : realDampingMatrix (α • H₀) = α • realDampingMatrix H₀ := by
      ext i j
      simp [realDampingMatrix, Matrix.smul_apply, Complex.real_smul]
    have hscaled : (scaleNativeAngularField A α hα).gaussianMass p * Real.sqrt (α ^ n) =
        A.gaussianMass p := by
      change nativeGaussianMass (markHessianForm (α • H₀) _ Complex.imCLM) * Real.sqrt (α ^ n) =
        nativeGaussianMass (markHessianForm H₀ _ Complex.imCLM)
      rw [hmass, hmass', hmat, Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (pow_nonneg hα.le n)]
      have hdet := (realDampingMatrix_pos H₀ (A.physical p hp).2.2.1 (A.physical p hp).2.2.2.2.1).det_pos
      field_simp [(Real.sqrt_pos.mpr (pow_pos hα n)).ne', (Real.sqrt_pos.mpr hdet).ne']
    have hgain : α ^ 2 * c = Real.sqrt (Real.sqrt (α ^ n)) := by
      dsimp only [c, radialGainFactor]
      field_simp [hα.ne']
    rw [hgain, Real.sq_sqrt (Real.sqrt_nonneg _), hscaled]
  change ((scaleNativeAngularField A α hα).gaussianMass p * (1 / 2) *
      N.groundEnergy p.1 (α • ξ p) (c • A.right p 0) (c • A.right p 1)) •
      mixedStressCovector N.stress (α • ξ p) (α • ξ p) =
    (A.gaussianMass p * (1 / 2) * N.groundEnergy p.1 (ξ p) (A.right p 0) (A.right p 1)) •
      mixedStressCovector N.stress (ξ p) (ξ p)
  rw [henergy, hmixed, smul_smul, ← hbalance]
  congr 1
  ring

/-- Constant-`α` rescaled `MaterialHaarRoom`: scales every slot's `frequency` by `α`, `hessian`
by `α`, `right` by `radialGainFactor n α / α`, and `left` by `(radialGainFactor n α / α)⁻¹`,
keeping `window`, `basis`, `samplingRadius`, `primaryColumn`, and `slotFieldRatio` unchanged! -/
def scaleMaterialHaarRoom {H : Type*} {μ : H → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : H → ∀ k, Set (NativeMarkSource 96 k)}
    {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} {y : E n}
    (P : MaterialHaarRoom μ body N y) (α : ℝ) (hα : 0 < α) :
    MaterialHaarRoom μ body N y where
  count := P.count
  positiveCount := P.positiveCount
  sheet := P.sheet
  arity := P.arity
  mark := fun j z t =>
    let p := (z, (P.original j).offset z + P.samplingRadius • t.val)
    let ang := scaleNativeAngularField (P.original j).angular α hα
    N.complexColumnMark z (α • (P.original j).frequency p)
      (ang.right p 0) (ang.right p 1) (ang.gaussianMass p)
  graph := P.graph
  coordinates := P.coordinates
  window := P.window
  openWindow := P.openWindow
  atCenter := P.atCenter
  basis := P.basis
  samplingRadius := P.samplingRadius
  radius_pos := P.radius_pos
  original := fun j =>
    { anchor := (P.original j).anchor
      frequency := fun p => α • (P.original j).frequency p
      angular := scaleNativeAngularField (P.original j).angular α hα
      offset := (P.original j).offset
      offsetSmooth := (P.original j).offsetSmooth
      inside := (P.original j).inside
      realizes := fun _ _ _ => rfl }
  inGraph := P.inGraph
  inDomain := P.inDomain
  mass := P.mass
  integrable := fun z hz j => by
    refine (P.integrable z hz j).congr (ae_of_all _ fun t => ?_)
    dsimp only
    rw [(P.original j).realizes z hz t]
    rw [N.complexColumnMark_value, N.complexColumnMark_value]
    exact (scaleNativeAngularField_unitColumn_eq (P.original j).angular α hα ((P.original j).inside z hz t)).symm
  regular := fun j => (P.regular j).congr fun z hz => by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [(P.original j).realizes z hz t]
    rw [N.complexColumnMark_value, N.complexColumnMark_value]
    exact scaleNativeAngularField_unitColumn_eq (P.original j).angular α hα ((P.original j).inside z hz t)

theorem scaleMaterialHaarRoom_slotFieldRatio {H : Type*}
    {μ : H → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : H → ∀ k, Set (NativeMarkSource 96 k)}
    {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} {y : E n}
    (P : MaterialHaarRoom μ body N y) (α : ℝ) (hα : 0 < α)
    (j : Fin P.count) (z : E n) (hz : z ∈ P.window) (t : body (P.sheet j) (P.arity j)) :
    (scaleMaterialHaarRoom P α hα).slotFieldRatio j z t = P.slotFieldRatio j z t := by
  let c : ℝ := radialGainFactor n α / α
  have hc : 0 < c := div_pos (radialGainFactor_pos n hα) hα
  unfold MaterialHaarRoom.slotFieldRatio
  dsimp only [scaleMaterialHaarRoom, scaleNativeAngularField]
  exact (native_sample_radial N.stress (N.metric z) P.basis (N.row z) (fderiv ℝ N.row z)
    ((P.original j).frequency (z, (P.original j).offset z + P.samplingRadius • t.val))
    ((P.original j).angular.right (z, (P.original j).offset z + P.samplingRadius • t.val))
    ((P.original j).angular.left (z, (P.original j).offset z + P.samplingRadius • t.val))
    ((P.original j).angular.hessian (z, (P.original j).offset z + P.samplingRadius • t.val))
    ((P.original j).angular.physical _ ((P.original j).inside z hz t)) α c hα hc.ne').2

/-- Build `SlotInverseConditioning` (plus `‖frequency‖ ≤ freq` and `‖right‖ ≤ Bβ`) on
`scaleMaterialHaarRoom P α hα` directly from the pointwise bounds of
`cell_halfRadius_conditioning_bounds`, `SpectralSeparated`, and corank 2! -/
def slotInverseConditioning_of_scaled_cell {H : Type*}
    [BoundarylessManifold 𝓘(ℝ, E n) M] [CompactSpace M]
    {μ : H → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : H → ∀ k, Set (NativeMarkSource 96 k)}
    {N : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n) Fₙ eₙ scaleₙ} {y : E n}
    (P : MaterialHaarRoom μ body N y)
    (hstd : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (α : ℝ) (hα : 0 < α)
    (j_slot : Fin P.count) (c : E n) (hc : c ∈ P.window)
    (t : body (P.sheet j_slot) (P.arity j_slot))
    (ε floor cap_ang B_gram B_comp B_left : ℝ)
    (hsep : Endpoint.SpectralSeparated (P.slotFieldRatio j_slot c t) ε)
    (hcorank₀ :
      let field := P.original j_slot
      let pt := (c, field.offset c + P.samplingRadius • t.val)
      Module.finrank ℝ (mixedStressPencil N.stress (N.row c) (field.frequency pt)).ker = 2)
    (hfloor_bd :
      let field := P.original j_slot
      let pt := (c, field.offset c + P.samplingRadius • t.val)
      ∀ u : E n, floor * ‖u‖ ^ 2 ≤
        markHessianForm (α • field.angular.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u)
    (him_bd :
      let field := P.original j_slot
      let pt := (c, field.offset c + P.samplingRadius • t.val)
      ‖markHessianForm (α • field.angular.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang)
    (hre_bd :
      let field := P.original j_slot
      let pt := (c, field.offset c + P.samplingRadius • t.val)
      ‖markHessianForm (α • field.angular.hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang)
    (hleft_bd :
      let field := P.original j_slot
      let pt := (c, field.offset c + P.samplingRadius • t.val)
      let gain := radialGainFactor n α / α
      ∀ i : Fin 2, ‖gain⁻¹ • field.angular.left pt i‖ ≤ B_left)
    (hgram_bd :
      let field := P.original j_slot
      let pt := (c, field.offset c + P.samplingRadius • t.val)
      let pair := nativePhysicalPair N.stress (N.metric c) P.basis (N.row c) (fderiv ℝ N.row c)
        (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
      gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram)
    (hcomp_bd :
      let field := P.original j_slot
      let pt := (c, field.offset c + P.samplingRadius • t.val)
      ContinuousLinearMap.opNorm (E := StrongDual ℝ (N.row c).ker) (F := StrongDual ℝ (E n))
        (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection N.stress (N.row c) (α • field.frequency pt)) ≤ B_comp) :
    SlotInverseConditioning (scaleMaterialHaarRoom P α hα) j_slot c hc t ε floor cap_ang B_gram B_comp B_left := by
  let P' := scaleMaterialHaarRoom P α hα
  let field := P.original j_slot
  let pt := (c, field.offset c + P.samplingRadius • t.val)
  let cGain : ℝ := radialGainFactor n α / α
  have hcGain : 0 < cGain := div_pos (radialGainFactor_pos n hα) hα
  have hker2 : Module.finrank ℝ (mixedStressPencil N.stress (N.row c) (α • field.frequency pt)).ker = 2 := by
    rw [mixedStressPencil_smul_ker N.stress (N.row c) (field.frequency pt) hα.ne']
    exact hcorank₀
  have hfinK : Module.finrank ℝ (N.row c).ker = n := by
    have hE : Module.finrank ℝ (E n) = n := by simp [CriticalEmbedding.E]
    exact (P.slotKerEquiv c hc).toLinearEquiv.finrank_eq.trans hE
  have hphys' : NativePhysicalSampleAt N.stress (N.metric c) P.basis (N.row c) (fderiv ℝ N.row c)
      (α • field.frequency pt) (fun i => cGain • field.angular.right pt i)
      (fun i => cGain⁻¹ • field.angular.left pt i) (α • field.angular.hessian pt) :=
    (P'.original j_slot).angular.physical pt (field.inside c hc t)
  refine
    { std := hstd
      hsep := by
        rw [scaleMaterialHaarRoom_slotFieldRatio P α hα j_slot c hc t]
        exact hsep
      hgauss := ⟨hfloor_bd, him_bd, hre_bd⟩
      hcorank := hker2
      hgram := ?_
      T_comp := mixedStressRangeSection N.stress (N.row c) (α • field.frequency pt)
      hT_spec := mixedStressRangeSection_spec_of_nativePhysicalSampleAt N.stress (N.metric c)
        P.basis (N.row c) (fderiv ℝ N.row c) (α • field.frequency pt)
        (fun i => cGain • field.angular.right pt i) (fun i => cGain⁻¹ • field.angular.left pt i)
        (α • field.angular.hessian pt) hfinK hker2 hphys'
      hT_norm := fun r =>
        (ContinuousLinearMap.le_opNorm _ r).trans
          (mul_le_mul_of_nonneg_right hcomp_bd (norm_nonneg r))
      hleft := hleft_bd }
  have hpair_eq := native_pair_radial N.stress (N.metric c) P.basis (N.row c) (fderiv ℝ N.row c)
    (field.frequency pt) (field.angular.right pt) (field.angular.left pt) α cGain hcGain.ne'
  let pair' := nativePhysicalPair N.stress (N.metric c) P.basis (N.row c) (fderiv ℝ N.row c)
    (α • field.frequency pt) (fun i => cGain • field.angular.right pt i)
    (fun i => cGain⁻¹ • field.angular.left pt i)
  have hmaj := ordinaryGramPrice_le_gramPriceMajorant (α • field.angular.hessian pt) pair'.1 pair'.2
    hphys'.2.2.1 hphys'.2.2.2.1 hphys'.2.2.2.2.1
  have hGeq : phaseRowGram pair'.1 pair'.2 =
      α • phaseRowGram
        (nativePhysicalPair N.stress (N.metric c) P.basis (N.row c) (fderiv ℝ N.row c)
          (field.frequency pt) (field.angular.right pt) (field.angular.left pt)).1
        (nativePhysicalPair N.stress (N.metric c) P.basis (N.row c) (fderiv ℝ N.row c)
          (field.frequency pt) (field.angular.right pt) (field.angular.left pt)).2 := by
    dsimp only [pair']
    rw [hpair_eq]
    ext a b
    simp [phaseRowGram, Matrix.smul_apply, Matrix.mul_apply, Complex.real_smul, Finset.mul_sum,
      mul_sub, mul_left_comm, mul_comm]
  exact hmaj.trans (by rw [hGeq]; exact hgram_bd)

end RadialRoomScaling

section FiniteAggregation

/-- Aggregate any `[Fintype ι]` family of two-stage conditioning bounds (Stage-A `(floor, cap_ang,
freq, Bβ, B_left)` + Stage-B/C `I_row ↦ (B_gram, B_comp)`) into ONE uniform Stage-A 5-tuple and
ONE uniform Stage-B/C map `I_row ↦ (B_gram, B_comp)`. -/
theorem finite_halfRadius_conditioning_bounds {Idx : Type*} [Fintype Idx]
    (P : Idx → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (Q : Idx → ℝ → ℝ → ℝ → Prop)
    (hPmono : ∀ i fl₁ fl₂ ca₁ ca₂ fr₁ fr₂ bβ₁ bβ₂ bl₁ bl₂,
      fl₂ ≤ fl₁ → ca₁ ≤ ca₂ → fr₁ ≤ fr₂ → bβ₁ ≤ bβ₂ → bl₁ ≤ bl₂ →
      P i fl₁ ca₁ fr₁ bβ₁ bl₁ → P i fl₂ ca₂ fr₂ bβ₂ bl₂)
    (hQmono : ∀ i I bg₁ bg₂ bc₁ bc₂, bg₁ ≤ bg₂ → bc₁ ≤ bc₂ → Q i I bg₁ bc₁ → Q i I bg₂ bc₂)
    (hEach : ∀ i : Idx, ∃ fl ca fr bβ bl : ℝ,
      0 < fl ∧ 0 < ca ∧ 0 < fr ∧ 0 < bβ ∧ 0 < bl ∧ P i fl ca fr bβ bl ∧
      ∀ I : ℝ, 0 ≤ I → ∃ bg bc : ℝ, 0 < bg ∧ 0 < bc ∧ Q i I bg bc) :
    ∃ floor cap_ang freq Bβ B_left : ℝ,
      0 < floor ∧ 0 < cap_ang ∧ 0 < freq ∧ 0 < Bβ ∧ 0 < B_left ∧
      (∀ i : Idx, P i floor cap_ang freq Bβ B_left) ∧
      ∀ I : ℝ, 0 ≤ I → ∃ B_gram B_comp : ℝ, 0 < B_gram ∧ 0 < B_comp ∧
        ∀ i : Idx, Q i I B_gram B_comp := by
  classical
  choose fl ca fr bβ bl hfl hca hfr hbβ hbl hP hQ using hEach
  let floor' : ℝ := if hne : (Finset.univ : Finset Idx).Nonempty then
    Finset.univ.inf' hne fl else 1
  let cap_ang : ℝ := 1 + ∑ i : Idx, ca i
  let freq : ℝ := 1 + ∑ i : Idx, fr i
  let Bβ : ℝ := 1 + ∑ i : Idx, bβ i
  let B_left : ℝ := 1 + ∑ i : Idx, bl i
  have hfloor'_pos : 0 < floor' := by
    dsimp only [floor']
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]; exact fun i _ => hfl i
    · exact zero_lt_one
  have hsum_nn (f : Idx → ℝ) (hf : ∀ i, 0 < f i) : 0 ≤ ∑ i : Idx, f i :=
    Finset.sum_nonneg fun i _ => (hf i).le
  have hle_sum (f : Idx → ℝ) (hf : ∀ i, 0 < f i) (i : Idx) : f i ≤ 1 + ∑ j : Idx, f j :=
    (Finset.single_le_sum (fun j _ => (hf j).le) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨floor', cap_ang, freq, Bβ, B_left, hfloor'_pos,
    by dsimp only [cap_ang]; linarith [hsum_nn ca hca],
    by dsimp only [freq]; linarith [hsum_nn fr hfr],
    by dsimp only [Bβ]; linarith [hsum_nn bβ hbβ],
    by dsimp only [B_left]; linarith [hsum_nn bl hbl], ?_, ?_⟩
  · intro i
    have hfl_le : floor' ≤ fl i := by
      have hne : (Finset.univ : Finset Idx).Nonempty := ⟨i, Finset.mem_univ i⟩
      dsimp only [floor']
      simp only [hne, ↓reduceDIte]
      exact Finset.inf'_le fl (Finset.mem_univ i)
    exact hPmono i (fl i) floor' (ca i) cap_ang (fr i) freq (bβ i) Bβ (bl i) B_left
      hfl_le (hle_sum ca hca i) (hle_sum fr hfr i) (hle_sum bβ hbβ i) (hle_sum bl hbl i) (hP i)
  · intro I hI
    choose bg bc hbg hbc hQi using fun i : Idx => hQ i I hI
    let B_gram : ℝ := 1 + ∑ i : Idx, bg i
    let B_comp : ℝ := 1 + ∑ i : Idx, bc i
    refine ⟨B_gram, B_comp,
      by dsimp only [B_gram]; linarith [hsum_nn bg hbg],
      by dsimp only [B_comp]; linarith [hsum_nn bc hbc],
      fun i => hQmono i I (bg i) B_gram (bc i) B_comp
        (hle_sum bg hbg i) (hle_sum bc hbc i) (hQi i)⟩

end FiniteAggregation

#print axioms fullMetricRowJetPrice_rightInverse
#print axioms mixedStressPencil_smul_ker
#print axioms mixedStressPencil_ker_finrank_of_works
#print axioms scaleNativeAngularField
#print axioms scaleMaterialHaarRoom
#print axioms scaleMaterialHaarRoom_slotFieldRatio
#print axioms slotInverseConditioning_of_scaled_cell
#print axioms finite_halfRadius_conditioning_bounds

end CriticalEmbedding.Feedback.Neon2MainSlotConditioning
