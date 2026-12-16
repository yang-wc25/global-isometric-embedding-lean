import CriticalEmbedding.Convergence.PhysicalPacketTransitions
import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorBounds
import CriticalEmbedding.Installation.NativeNaturality
import GlobalEmbedding.Paper.SmoothSymmetricSquareTransport
import GlobalEmbedding.Paper.SymmetricSquareMapProduct
import GlobalEmbedding.Paper.SymmetricSquareMapInverse
import GlobalEmbedding.Paper.ProjectedHessianChain
import CriticalEmbedding.Endpoint.SpatialMaterialRows
import CriticalEmbedding.Endpoint.SpatialPrimaryPolarization
import CriticalEmbedding.Endpoint.NativeAngularGround
import CriticalEmbedding.Convergence.PhysicalIntegerFeedback
import CriticalEmbedding.Convergence.PhysicalForcingSourceJets
import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates
import CriticalEmbedding.Convergence.UnsmoothedPhysicalMetricLimit
import CriticalEmbedding.Convergence.PhysicalNormalMeanSourcePrices
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The original tensor price in the degree-zero material mean

The tensor is read through the existing fixed stress operator in the same
chart. Its Taylor degree is zero while its observation derivative order is
arbitrary. The actual Gaussian diagonal uses the original spatial volume,
angular law and intensity history. Only the target component of the normal
source prices is discharged here; the original mask, row conditioning and
strength-bearing frame retain their actual inputs.

For an original metric residual, the original map and the comparison map
remain independent. The amplitude and operation divisor are applied once
through originalTransferDemand.
-/

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000

open Set Filter Function MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
namespace CriticalEmbedding.Endpoint.GaussianPrimary

variable {n N : ℕ}

private theorem envelopeRow_neg_offset_of_even (a : E n → E N)
    (even : ∀ z, a (-z) = a z) (smooth : Differentiable ℝ a) (y u : E n) :
    envelopeRow a (-y) u = -envelopeRow a y u := by
  have reflected := (smooth (-y)).hasFDerivAt.comp y ((hasFDerivAt_id y).neg)
  change HasFDerivAt (fun z ↦ a (-z))
    ((fderiv ℝ a (-y)).comp (-(ContinuousLinearMap.id ℝ (E n)))) y at reflected
  rw [show (fun z ↦ a (-z)) = a from funext even] at reflected
  have point := DFunLike.congr_fun reflected.fderiv u
  change fderiv ℝ a y u = fderiv ℝ a (-y) (-u) at point
  rw [map_neg] at point
  have odd : fderiv ℝ a (-y) u = -fderiv ℝ a y u := by rw [point, neg_neg]
  simp only [envelopeRow, odd, inner_neg_left, even y, neg_smul]
  abel

/-- Reflecting both the width and the native offset preserves the Hermitian
kernel of two even envelopes, including both of its original velocity rows. -/
theorem kernel_neg_width_neg_offset_of_even (ξ : E n →L[ℝ] ℝ) (a b : E n → E N)
    (ha : ∀ z, a (-z) = a z) (hb : ∀ z, b (-z) = b z)
    (da : Differentiable ℝ a) (db : Differentiable ℝ b) (d : ℝ) (y u v : E n) :
    kernel ξ a b (-d) (-y) u v = kernel ξ a b d y u v := by
  simp only [kernel, realRow, imagRow, norm_neg, envelopeRow_neg_offset_of_even a ha da,
    envelopeRow_neg_offset_of_even b hb db, ha y, hb y, neg_smul, smul_neg, neg_neg]

/-- The first width coefficient of the same uncut kernel is odd in its
native offset. In particular this keeps the two original real envelopes. -/
theorem deriv_kernel_zero_neg_offset_of_even (ξ : E n →L[ℝ] ℝ) (a b : E n → E N)
    (ha : ∀ z, a (-z) = a z) (hb : ∀ z, b (-z) = b z)
    (da : Differentiable ℝ a) (db : Differentiable ℝ b) (y u v : E n) :
    deriv (fun d : ℝ ↦ kernel ξ a b d (-y) u v) 0 =
      -deriv (fun d : ℝ ↦ kernel ξ a b d y u v) 0 := by
  let g := fun d : ℝ ↦ kernel ξ a b d y u v
  have same : (fun d : ℝ ↦ kernel ξ a b d (-y) u v) = (fun d ↦ g (-d)) := by
    funext d
    simpa only [g, neg_neg] using kernel_neg_width_neg_offset_of_even ξ a b ha hb da db (-d) y u v
  have reg : DifferentiableAt ℝ g (-(0:ℝ)) := by
    have rr (w : E n) : DifferentiableAt ℝ (fun d : ℝ => d • envelopeRow a y w - ξ w • b y) (-(0:ℝ)) := by
      fun_prop
    have ii (w : E n) : DifferentiableAt ℝ (fun d : ℝ => d • envelopeRow b y w + ξ w • a y) (-(0:ℝ)) := by
      fun_prop
    exact (differentiableAt_const (1 / 2 * Real.exp (-‖y‖^2))).mul
      (((rr u).inner ℝ (rr v)).add ((ii u).inner ℝ (ii v)))
  have reflected : HasDerivAt (fun d : ℝ ↦ g (-d)) (deriv g (-(0:ℝ)) * (-1)) 0 :=
    reg.hasDerivAt.comp (0:ℝ) (hasDerivAt_id (0:ℝ)).neg
  rw [same]
  simpa only [neg_zero, mul_neg, mul_one] using reflected.deriv

#print axioms kernel_neg_width_neg_offset_of_even
#print axioms deriv_kernel_zero_neg_offset_of_even

end CriticalEmbedding.Endpoint.GaussianPrimary

namespace CriticalEmbedding.Endpoint

open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation
open CriticalEmbedding.NewBatch09 Installation.NativeAccelerationJets

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance mtjChartFormNorm (n : ℕ) : NormedAddCommGroup (ChartForm (E n)) :=
  inferInstanceAs (NormedAddCommGroup (E n →L[ℝ] StrongDual ℝ (E n)))
@[reducible] private local instance mtjChartFormSpace (n : ℕ) : NormedSpace ℝ (ChartForm (E n)) :=
  inferInstanceAs (NormedSpace ℝ (E n →L[ℝ] StrongDual ℝ (E n)))

section FixedTargetReading

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}

private theorem exists_scaled_zeroMean_pullback_entry (room grid : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (stage N : ℕ) (A : ℝ) (hA : 0 ≤ A) (roomUnit baseTariff : ℝ) (positiveTariff : 0 < baseTariff) :
    ∃ entry : ℝ, 0 < entry ∧ entry ≤ 1 ∧
      ∀ (height β factor : ℝ), 0 < height → height ≤ entry → 0 ≤ β → 0 ≤ factor →
      ∀ (v : {s : ℝ // 0 < s}), (v : ℝ) ≤ 1 →
      ∀ (U K O Z : Set (E n)), IsOpen U → IsOpen O → Z ⊆ O →
      ∀ (back : E n → E n), ContDiffOn ℝ ∞ back O → MapsTo back O U → MapsTo back Z K →
      (∀ z ∈ Z, ∀ j, 1 ≤ j → j ≤ N+1 → ‖iteratedFDeriv ℝ j back z‖ ≤ A^j) →
      ∀ w : E n → StrongDual ℝ S, ForcingJet N v U K w (roomUnit * factor) →
      let source := fun y ↦ integerFeedbackStressRead grid
        ((normalMeanStressForm room (w (back y))).bilinearComp (fderiv ℝ back y) (fderiv ℝ back y))
      ContDiffOn ℝ ∞ source O ∧
        WeightedJetBound N v Z source ((baseTariff * factor) * (height^(blockExponent stage+2*β))⁻¹) := by
  let fee := ‖integerFeedbackStressRead grid‖ * (forcingTransitionPrice A N * ‖normalMeanStressReader room‖)
  let precharge := fee * roomUnit
  let cap := fixedSourceThreshold (max 0 precharge) (blockExponent stage) baseTariff
  have bound := fixedSourceThreshold_spec (le_max_left 0 precharge) (blockExponent_pos stage) positiveTariff
  refine ⟨cap, bound.1, bound.2.1.le, ?_⟩
  intro height β factor positive inEntry hβ factorNonneg v small U K O Z openU openO inside back smooth maps observed transition w paid source
  have sample : back '' Z ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact maps (inside hz)
  have owner : ForcingJet N v U (back '' Z) w (roomUnit * factor) := by
    refine ⟨paid.smooth, paid.budget.1, paid.budget.2.1, ?_⟩
    rintro j hj _ ⟨z, hz, rfl⟩
    exact paid.budget.2.2 j hj (back z) (observed hz)
  have form := ForcingJet.linear openU sample (normalMeanStressReader room) owner
  have pull := ForcingJet.pullback openU openO inside back smooth maps small A hA transition form
  have read := ForcingJet.linear openO inside (integerFeedbackStressRead grid) pull
  let δ := height^(blockExponent stage+2*β)
  have δpos : 0 < δ := Real.rpow_pos_of_pos positive _
  have δle : δ ≤ height^(blockExponent stage) :=
    Real.rpow_le_rpow_of_exponent_ge positive (inEntry.trans bound.2.1.le) (by linarith)
  have absorbed : height^(blockExponent stage)*max 0 precharge ≤ baseTariff := by
    simpa only [one_mul, pow_one] using
      bound.2.2 height 1 positive inEntry one_pos le_rfl 1 le_rfl (max 0 precharge) (le_max_left _ _) le_rfl
  have absolute : precharge ≤ baseTariff * δ⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ δpos).2
    calc
      precharge * δ ≤ max 0 precharge * δ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) δpos.le
      _ ≤ max 0 precharge * height^(blockExponent stage) :=
        mul_le_mul_of_nonneg_left δle (le_max_left _ _)
      _ ≤ baseTariff := (mul_comm _ _).le.trans absorbed
  have enough : ‖integerFeedbackStressRead grid‖ *
      (forcingTransitionPrice A N * (‖normalMeanStressReader room‖ * (roomUnit * factor))) ≤
      (baseTariff * factor) * δ⁻¹ := by
    calc
      _ = precharge * factor := by dsimp only [precharge, fee]; ring
      _ ≤ (baseTariff * δ⁻¹) * factor := mul_le_mul_of_nonneg_right absolute factorNonneg
      _ = _ := by ring
  have charged : ForcingJet N v O Z source ((baseTariff * factor) * δ⁻¹) :=
    read.increase enough
  exact ⟨charged.smooth, charged.budget.2.1, charged.budget.2.2⟩

/-- Choose the amplitude entrance before the owner field, rooms and chart origins.
Both slots of the original stress form are transported to the sampled chart.
The degree-zero displacement allowance pays the coordinate change at the original unit. -/
theorem exists_zeroMean_pullback_source_entry (room grid : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (stage N : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ entry : ℝ, 0 < entry ∧ entry ≤ 1 ∧
      ∀ (height β unit : ℝ), 0 < height → height ≤ entry → 0 ≤ β →
      ∀ (v : {s : ℝ // 0 < s}), (v : ℝ) ≤ 1 →
      ∀ (U K O Z : Set (E n)), IsOpen U → IsOpen O → Z ⊆ O →
      ∀ (back : E n → E n), ContDiffOn ℝ ∞ back O → MapsTo back O U → MapsTo back Z K →
      (∀ z ∈ Z, ∀ j, 1 ≤ j → j ≤ N+1 → ‖iteratedFDeriv ℝ j back z‖ ≤ A^j) →
      ∀ w : E n → StrongDual ℝ S, ForcingJet N v U K w unit →
      let source := fun y ↦ integerFeedbackStressRead grid
        ((normalMeanStressForm room (w (back y))).bilinearComp (fderiv ℝ back y) (fderiv ℝ back y))
      ContDiffOn ℝ ∞ source O ∧
        WeightedJetBound N v Z source (unit * (height^(blockExponent stage+2*β))⁻¹) := by
  obtain ⟨entry, positiveEntry, smallEntry, charge⟩ :=
    exists_scaled_zeroMean_pullback_entry room grid stage N A hA 1 1 zero_lt_one
  refine ⟨entry, positiveEntry, smallEntry, ?_⟩
  intro height β unit positive inEntry hβ v small U K O Z openU openO inside back smooth maps observed transition w paid
  simpa only [one_mul] using charge height β unit positive inEntry hβ paid.budget.2.1
    v small U K O Z openU openO inside back smooth maps observed transition w
    (by simpa only [one_mul] using paid)

/-- After the room quote and a positive grid tariff have been fixed, one entrance pays
the two-slot pullback on all later sampled cells at that tariff. -/
theorem exists_zeroMean_pullback_source_entry_of_tariff (room grid : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (stage N : ℕ) (A : ℝ) (hA : 0 ≤ A) (roomUnit baseTariff : ℝ) (positiveTariff : 0 < baseTariff) :
    ∃ entry : ℝ, 0 < entry ∧ entry ≤ 1 ∧
      ∀ (height β : ℝ), 0 < height → height ≤ entry → 0 ≤ β →
      ∀ (v : {s : ℝ // 0 < s}), (v : ℝ) ≤ 1 →
      ∀ (U K O Z : Set (E n)), IsOpen U → IsOpen O → Z ⊆ O →
      ∀ (back : E n → E n), ContDiffOn ℝ ∞ back O → MapsTo back O U → MapsTo back Z K →
      (∀ z ∈ Z, ∀ j, 1 ≤ j → j ≤ N+1 → ‖iteratedFDeriv ℝ j back z‖ ≤ A^j) →
      ∀ w : E n → StrongDual ℝ S, ForcingJet N v U K w roomUnit →
      let source := fun y ↦ integerFeedbackStressRead grid
        ((normalMeanStressForm room (w (back y))).bilinearComp (fderiv ℝ back y) (fderiv ℝ back y))
      ContDiffOn ℝ ∞ source O ∧
        WeightedJetBound N v Z source (baseTariff * (height^(blockExponent stage+2*β))⁻¹) := by
  obtain ⟨entry, positiveEntry, smallEntry, charge⟩ :=
    exists_scaled_zeroMean_pullback_entry room grid stage N A hA roomUnit baseTariff positiveTariff
  refine ⟨entry, positiveEntry, smallEntry, ?_⟩
  intro height β positive inEntry hβ v small U K O Z openU openO inside back smooth maps observed transition w paid
  simpa only [mul_one] using charge height β 1 positive inEntry hβ zero_le_one
    v small U K O Z openU openO inside back smooth maps observed transition w
    (by simpa only [mul_one] using paid)

open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance mtjRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _
private local instance mtjSquareNorm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

/-- The pulled degree-zero material difference is the original full covector on
the two transported slots. The actual sampled row then kills its metric-kernel
correction, also when the two chart metrics are different. -/
theorem NormalMeanChart.material_pullback_source_projection
    {F' : M → E (criticalDim n)} {e' : OpenPartialHomeomorph M (E n)} {σ' : ℝ}
    {Θ : Type*} [MeasurableSpace Θ] («D» : NormalMeanChart S k F e σ)
    (C : NormalMeanChart S k F' e' σ') (cover : ∀ z : «D».domain, PhysicalMeanCover «D» z.1 z.2 Θ)
    (table : MaterialPrimaryTable cover) (target : SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M))
    (scalar : ℝ) (back : E n → E n) (z : E n) (room : back z ∈ «D».domain) (grid : z ∈ C.domain) :
    let H := «D».materialMeanDifference cover table target scalar 0 (back z)
    let J := fderiv ℝ back z
    let transfer := «D».stress.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((symmetricSquareMapL J).comp C.stress.toContinuousLinearEquiv.toContinuousLinearMap)
    let source := integerFeedbackStressRead C.stress ((normalMeanStressForm «D».stress H).bilinearComp J J)
    C.row z = («D».row (back z)).comp transfer →
      source = H.comp transfer ∧ ∀ q : S, source (metricKernelProjection (C.metric z) (C.row z) q) = 0 := by
  intro H J transfer source row
  have product (u t : E n) : transfer (C.stress.symm (symmetricSquareProduct (E n) u t)) =
      «D».stress.symm (symmetricSquareProduct (E n) (J u) (J t)) := by
    change «D».stress.symm (symmetricSquareMapL J (C.stress (C.stress.symm _))) = _
    rw [C.stress.apply_symm_apply, symmetricSquareMapL_product]
  have eq : source = H.comp transfer := by
    apply C.nativeSlotMap_injective
    funext i
    let u := nativeSlotBasis n i.1
    let t := nativeSlotBasis n i.2
    change integerFeedbackStressRead C.stress _ (C.stress.symm (symmetricSquareProduct (E n) u t)) =
      H (transfer (C.stress.symm (symmetricSquareProduct (E n) u t)))
    rw [integerFeedbackStressRead_product, product u t]
    change (H («D».stress.symm (symmetricSquareProduct (E n) (J u) (J t))) +
      H («D».stress.symm (symmetricSquareProduct (E n) (J t) (J u)))) / 2 = _
    rw [symmetricSquareProduct_comm (E n) (J t) (J u)]
    ring
  refine ⟨eq, ?_⟩
  intro q
  let p := metricKernelProjection (C.metric z) (C.row z) q
  have hp : p ∈ (C.row z).ker :=
    metricKernelProjection_mem (C.metric z) (C.positive z grid) (C.row z) (C.onto z grid) q
  have ht : transfer p ∈ («D».row (back z)).ker := by
    rw [row] at hp
    exact hp
  rw [eq]
  exact «D».materialMeanDifference_kills_kernel cover table target scalar 0 (back z) room (transfer p) ht

private theorem material_leading_sub_difference_slot
    {Θ : Type*} [MeasurableSpace Θ] («D» : NormalMeanChart S k F e σ)
    (cover : ∀ z : «D».domain, PhysicalMeanCover «D» z.1 z.2 Θ) (table : MaterialPrimaryTable cover)
    (target : SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M))
    (scalar : ℝ) (z : E n) (hz : z ∈ «D».domain) (u t : E n) :
    normalMeanStressForm «D».stress («D».primaryMeanLeadingOnChart cover table target scalar z) u t -
      «D».materialMeanDifference cover table target scalar 0 z («D».stress.symm (symmetricSquareProduct (E n) u t)) =
      chartTensorField e target.val z u t := by
  let q := «D».stress.symm (symmetricSquareProduct (E n) u t)
  refine Eq.trans ?_ («D».readGlobalMeanTensor_slot target z u t)
  change «D».primaryMeanLeadingOnChart cover table target scalar z q -
    «D».materialMeanDifference cover table target scalar 0 z q = «D».readGlobalMeanTensor target z q
  simpa only [NormalMeanChart.primaryMeanLeadingOnChart, dif_pos hz, ContinuousLinearMap.sub_apply] using
    congrArg (fun f : StrongDual ℝ S ↦ f q)
      («D».materialMeanDifference_coefficients cover table target scalar ⟨z,hz⟩).1

/-- On a sampled chart the actual projected strain row reads the pulled leading
form of the original room. Only nonzero mask values need a room overlap. -/
theorem NormalMeanChart.material_pullback_owner_strain
    {F' : M → E (criticalDim n)} {e' : OpenPartialHomeomorph M (E n)} {σ' : ℝ}
    {Θ : Type*} [MeasurableSpace Θ] («D» : NormalMeanChart S k F e σ)
    (C : NormalMeanChart S k F' e' σ') (cover : ∀ z : «D».domain, PhysicalMeanCover «D» z.1 z.2 Θ)
    (table : MaterialPrimaryTable cover) (target : SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M))
    (scalar : ℝ) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) (z : E n) (hz : z ∈ C.domain) (cut : ℝ) :
    let back := (e : M → E n) ∘ (e'.symm : E n → M)
    let J := fderiv ℝ back z
    let transfer := «D».stress.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((symmetricSquareMapL J).comp C.stress.toContinuousLinearEquiv.toContinuousLinearMap)
    let H := «D».materialMeanDifference cover table target scalar 0 (back z)
    let source := integerFeedbackStressRead C.stress ((normalMeanStressForm «D».stress H).bilinearComp J J)
    let lead := (normalMeanStressForm «D».stress
      («D».primaryMeanLeadingOnChart cover table target scalar (back z))).bilinearComp J J
    (cut ≠ 0 → e'.symm z ∈ e.source ∧ back z ∈ «D».domain ∧ C.row z = («D».row (back z)).comp transfer) →
      ∀ u t : E n,
        let ξ := C.stress.symm (symmetricSquareProduct (E n) u t);
        -(cut * (source ξ - source (metricKernelProjection (C.metric z) (C.row z) ξ))) =
          cut * (chartTensorField e' target.val z u t - lead u t) := by
  intro back J transfer H source lead overlap u t ξ
  by_cases zero : cut = 0
  · simp only [zero, zero_mul, neg_zero]
  obtain ⟨hit, room, row⟩ := overlap zero
  obtain ⟨same, kill⟩ := «D».material_pullback_source_projection C cover table target scalar back z room hz row
  let q := «D».stress.symm (symmetricSquareProduct (E n) (J u) (J t))
  have product : transfer ξ = q := by
    change «D».stress.symm (symmetricSquareMapL J (C.stress (C.stress.symm _))) = _
    rw [C.stress.apply_symm_apply, symmetricSquareMapL_product]
  have coeff : lead u t - H q = chartTensorField e' target.val z u t :=
    (material_leading_sub_difference_slot «D» cover table target scalar (back z) room (J u) (J t)).trans
      (quarticPacketComponent_chart_transition e e' he he' target.val z u t (C.inside hz) hit).symm
  change -(cut * (source ξ - source (metricKernelProjection (C.metric z) (C.row z) ξ))) = _
  rw [kill ξ, sub_zero]
  have read : source ξ = H q := (DFunLike.congr_fun same ξ).trans (congrArg H product)
  rw [read, ← coeff]
  ring

/-- The global tensor and the fixed stress reader evaluate the same two chart slots. -/
theorem NormalMeanChart.readGlobalMeanTensor_eq_fixedStressRead
    («D» : NormalMeanChart S k F e σ)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M)) :
    «D».readGlobalMeanTensor T = integerFeedbackStressRead «D».stress ∘ chartTensorField e T.val := by
  funext z
  apply «D».nativeSlotMap_injective
  funext i
  let u := nativeSlotBasis n i.1
  let v := nativeSlotBasis n i.2
  change «D».readGlobalMeanTensor T z («D».stress.symm (symmetricSquareProduct (E n) u v)) =
    integerFeedbackStressRead «D».stress (chartTensorField e T.val z)
      («D».stress.symm (symmetricSquareProduct (E n) u v))
  rw [«D».readGlobalMeanTensor_slot, integerFeedbackStressRead_product]
  simp only [chartTensorField_apply]
  let p := inverseChartTangent e z u
  let q := inverseChartTangent e z v
  change T.val (e.symm z) p q = (T.val (e.symm z) p q + T.val (e.symm z) q p) / 2
  rw [← (T.property (e.symm z)).eq p q]
  ring

private def packedFieldStrain (σ : ℝ) (F : M → E (criticalDim n)) (W : QuarticMeanField n M) :
    SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M) := by
  refine ⟨linearStrain (I := 𝓘(ℝ,E n)) σ F W.field, ?_⟩
  intro x
  constructor
  intro u v
  let a := actualVelocity (I := 𝓘(ℝ,E n)) F x
  let b := actualVelocity (I := 𝓘(ℝ,E n)) W.field x
  change σ⁻¹ * (inner ℝ (a u) (b v) + inner ℝ (b u) (a v)) =
    σ⁻¹ * (inner ℝ (a v) (b u) + inner ℝ (b v) (a u))
  rw [real_inner_comm (a v) (b u), real_inner_comm (b v) (a u)]
  ring

private theorem meanFrame_range_of_codimension («D» : NormalMeanChart S k F e σ) {z : E n}
    (hz : z ∈ «D».domain) (imm : Function.Injective (fderiv ℝ (F ∘ (e.symm : E n → M)) z))
    (dim : Module.finrank ℝ (E (criticalDim n)) = Module.finrank ℝ (E n) + Module.finrank ℝ (E k)) :
    («D».frame z).range = PolarGap.firstJetNormal (fderiv ℝ (F ∘ (e.symm : E n → M)) z) := by
  let A := fderiv ℝ (F ∘ (e.symm : E n → M)) z
  let N := PolarGap.firstJetNormal A
  have injectiveFrame : Function.Injective («D».frame z) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    have vanish : (InnerProductSpace.toDual ℝ (E k) b).comp («D».row z) = 0 := by
      apply «D».nativeSlotMap_injective
      funext i
      let u := nativeSlotBasis n i.1
      let t := nativeSlotBasis n i.2
      change inner ℝ b («D».row z («D».stress.symm (symmetricSquareProduct (E n) u t))) = 0
      rw [«D».shape z hz u t, real_inner_smul_right, («D».frame z).adjoint_inner_right, hb, inner_zero_left, mul_zero]
    obtain ⟨Q, hQ⟩ := «D».onto z hz b
    have value := DFunLike.congr_fun vanish Q
    change inner ℝ b («D».row z Q) = 0 at value
    rw [hQ] at value
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp value
  have nd : Module.finrank ℝ N = Module.finrank ℝ (E k) := by
    have sum := A.range.finrank_add_finrank_orthogonal
    change Module.finrank ℝ A.range + Module.finrank ℝ N = Module.finrank ℝ (E (criticalDim n)) at sum
    rw [LinearMap.finrank_range_of_inj (f := A.toLinearMap) imm, dim] at sum
    exact Nat.add_left_cancel sum
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨b, rfl⟩
    exact «D».normal z hz b
  · exact (nd.trans (LinearMap.finrank_range_of_inj (f := («D».frame z).toLinearMap) injectiveFrame).symm).le

/-- The strain covector of a field normal near the sampled point factors through the
actual strengthened shape row when that frame has the full normal dimension. -/
theorem NormalMeanChart.normal_strain_kills_row_kernel («D» : NormalMeanChart S k F e σ)
    (W : QuarticMeanField n M) (chart : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (smooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F) {z : E n} (hz : z ∈ «D».domain)
    (imm : Function.Injective (fderiv ℝ (F ∘ (e.symm : E n → M)) z))
    (dim : Module.finrank ℝ (E (criticalDim n)) = Module.finrank ℝ (E n) + Module.finrank ℝ (E k))
    (normal : ∀ᶠ y in 𝓝 z, W.field (e.symm y) ∈ PolarGap.firstJetNormal (fderiv ℝ (F ∘ (e.symm : E n → M)) y))
    (Q : S) (inKernel : Q ∈ («D».row z).ker) :
    integerFeedbackStressRead «D».stress
      (chartTensorField e (linearStrain (I := 𝓘(ℝ,E n)) σ F W.field) z) Q = 0 := by
  let Fc := F ∘ (e.symm : E n → M)
  let Wc := W.field ∘ (e.symm : E n → M)
  let N := PolarGap.firstJetNormal (fderiv ℝ Fc z)
  have inFrame : Wc z ∈ («D».frame z).range := by
    rw [meanFrame_range_of_codimension «D» hz imm dim]
    exact normal.self_of_nhds
  obtain ⟨b, repr⟩ := inFrame
  change («D».frame z) b = Wc z at repr
  have smoothF : ContDiffOn ℝ ∞ Fc e.target :=
    (smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas chart)).contDiffOn
  have smoothW : ContDiffOn ℝ ∞ Wc e.target :=
    (W.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas chart)).contDiffOn
  let T := packedFieldStrain σ F W
  have factor : integerFeedbackStressRead «D».stress (chartTensorField e T.val z) =
      (-2 : ℝ) • (InnerProductSpace.toDual ℝ (E k) b).comp («D».row z) := by
    apply «D».nativeSlotMap_injective
    funext i
    let u := nativeSlotBasis n i.1
    let t := nativeSlotBasis n i.2
    let ξ := «D».stress.symm (symmetricSquareProduct (E n) u t)
    let hessian := fderiv ℝ (fderiv ℝ Fc) z u t
    let second := N.starProjection hessian
    have original := congrArg (fun f : E n → StrongDual ℝ S ↦ f z ξ)
      («D».readGlobalMeanTensor_eq_fixedStressRead T)
    have slot : integerFeedbackStressRead «D».stress (chartTensorField e T.val z) ξ =
        quarticPacketComponent e u t T.val z := original.symm.trans («D».readGlobalMeanTensor_slot T z u t)
    have cross := metricCrossTerm_chart_eqOn e chart F W.field smooth W.smooth u t («D».inside hz)
    change chartBilinCoefficient e (metricCrossTerm (I := 𝓘(ℝ,E n)) F W.field) u t z =
      inner ℝ (fderiv ℝ Fc z u) (fderiv ℝ Wc z t) + inner ℝ (fderiv ℝ Wc z u) (fderiv ℝ Fc z t) at cross
    have mixed := Installation.NormalStrain.mixed_terms_hessian Fc Wc z u t
      ((smoothF.contDiffAt (e.open_target.mem_nhds («D».inside hz))).of_le (by simp))
      ((smoothW.contDiffAt (e.open_target.mem_nhds («D».inside hz))).differentiableAt (by simp)) normal
    have swap : inner ℝ hessian (Wc z) = inner ℝ second (Wc z) := by
      have h := Submodule.starProjection_inner_eq_zero hessian (Wc z) normal.self_of_nhds
      rwa [inner_sub_left, sub_eq_zero] at h
    have row : inner ℝ b («D».row z ξ) = σ⁻¹ * inner ℝ second (Wc z) := by
      have shape : «D».row z ξ = σ⁻¹ • («D».frame z).adjoint second := «D».shape z hz u t
      rw [shape, real_inner_smul_right, («D».frame z).adjoint_inner_right, repr, real_inner_comm (Wc z) second]
    change integerFeedbackStressRead «D».stress (chartTensorField e T.val z) ξ = -2 * inner ℝ b («D».row z ξ)
    rw [slot]
    change σ⁻¹ * chartBilinCoefficient e (metricCrossTerm (I := 𝓘(ℝ,E n)) F W.field) u t z =
      -2 * inner ℝ b («D».row z ξ)
    rw [cross, mixed, show inner ℝ (fderiv ℝ (fderiv ℝ Fc) z u t) (Wc z) = _ from swap, row]
    ring
  have point := DFunLike.congr_fun factor Q
  change integerFeedbackStressRead «D».stress (chartTensorField e T.val z) Q = -2 * inner ℝ b («D».row z Q) at point
  simpa only [T, packedFieldStrain, show «D».row z Q = 0 from inKernel, inner_zero_right, mul_zero] using point

/-- A finite graded sum of the original placed fields is normal to the same global
comparison map. The pointwise statement uses only their owner-frame germs and supports. -/
theorem finite_placed_grade_sum_mem_normalSpace {I : Type*} [Fintype I] {p : ℕ}
    (smooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F)
    (roomChart : I → OpenPartialHomeomorph M (E n))
    (chart : ∀ i, roomChart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (rank : I → ℕ) («D» : ∀ i, NormalMeanChart S (rank i) F (roomChart i) σ)
    (fields : Fin (p+1) → I → QuarticMeanField n M)
    (coeff : Fin (p+1) → (i : I) → E n → E (rank i))
    (support : ∀ j i, tsupport (fields j i).field ⊆ (roomChart i).symm '' («D» i).domain)
    (placed : ∀ j i z, z ∈ («D» i).domain →
      (fields j i).field ∘ ((roomChart i).symm : E n → M) =ᶠ[𝓝 z]
        fun y ↦ («D» i).frame y (coeff j i y))
    (d : ℝ) (x : M) :
    (∑ j : Fin (p+1), d^j.val • ∑ i : I, (fields j i).field x) ∈ normalSpace (I := 𝓘(ℝ,E n)) F x := by
  classical
  have each (j : Fin (p+1)) (i : I) : (fields j i).field x ∈ normalSpace (I := 𝓘(ℝ,E n)) F x := by
    by_cases hit : x ∈ tsupport (fields j i).field
    · obtain ⟨z, hz, eq⟩ := support j i hit
      rw [← eq, ← Installation.chart_firstJetNormal_eq F (roomChart i) (chart i) z ((«D» i).inside hz)
        ((smooth ((roomChart i).symm z)).mdifferentiableAt (by simp))]
      have value : (fields j i).field ((roomChart i).symm z) = («D» i).frame z (coeff j i z) :=
        (placed j i z hz).eq_of_nhds
      rw [value]
      exact («D» i).normal z hz (coeff j i z)
    · have zero : (fields j i).field x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hit).eq_of_nhds
      rw [zero]
      exact Submodule.zero_mem _
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ each j i)

/-- A room's signed stress covector gives the price of its placed strain in another
chart. Both chart tangents are transported on the common open neighborhood of the samples. -/
theorem NormalMeanReading.weighted_chart_strain_of_owner_covector {P : QuarticMeanField n M}
    (s : S ≃ₗ[ℝ] SymmetricSquare (E n)) (H : E n → StrongDual ℝ S) {U : Set (E n)}
    (reading : NormalMeanReading F e σ P U
      (fun u t y ↦ H y (s.symm (symmetricSquareProduct (E n) u t))))
    (smoothF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F) (slope : σ ≠ 0)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (ob : OpenPartialHomeomorph M (E n)) (hob : ob ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (openU : IsOpen U) (Z : Set (E n)) (inTarget : Z ⊆ ob.target)
    (land : ∀ z ∈ Z, ob.symm z ∈ e.source ∧ e (ob.symm z) ∈ U)
    (N : ℕ) (v : {t : ℝ // 0 < t}) (small : (v:ℝ) ≤ 1) (A : ℝ) (hA : 0 ≤ A)
    (transition : ∀ z ∈ Z, ∀ k, 1 ≤ k → k ≤ N+1 →
      ‖iteratedFDeriv ℝ k ((e : M → E n) ∘ (ob.symm : E n → M)) z‖ ≤ A^k)
    (gain B : ℝ) (paid : ForcingJet N v U U (fun z ↦ gain • H z) B) :
    WeightedJetBound N v Z (fun y ↦ gain • chartTensorField ob
      (linearStrain (I := 𝓘(ℝ,E n)) σ F P.field) y)
      (forcingTransitionPrice A N * (‖normalMeanStressReader s‖ * B)) := by
  let back := (e : M → E n) ∘ (ob.symm : E n → M)
  let both := ob.target ∩ (ob.symm : E n → M) ⁻¹' e.source
  have openBoth : IsOpen both := ob.isOpen_inter_preimage_symm e.open_source
  have backSmooth : ContDiffOn ℝ ∞ back both := maximalTransition_contDiffOn he hob
  let O := both ∩ back ⁻¹' U
  have opened : IsOpen O := backSmooth.continuousOn.isOpen_inter_preimage openBoth openU
  have samples : Z ⊆ O := fun z hz ↦ ⟨⟨inTarget hz, (land z hz).1⟩, (land z hz).2⟩
  have maps : MapsTo back O U := fun _ hy ↦ hy.2
  have mapped : back '' Z ⊆ U := by
    rintro _ ⟨y,hy,rfl⟩
    exact maps (samples hy)
  have restricted : ForcingJet N v U (back '' Z) (fun z ↦ gain • H z) B :=
    ⟨paid.smooth, paid.budget.1, paid.budget.2.1, fun k hk y hy ↦ paid.budget.2.2 k hk y (mapped hy)⟩
  have form := ForcingJet.linear openU mapped (normalMeanStressReader s) restricted
  have pull := ForcingJet.pullback openU opened samples back (backSmooth.mono Set.inter_subset_left)
    maps small A hA transition form
  let strain := linearStrain (I := 𝓘(ℝ,E n)) σ F P.field
  have same : EqOn (fun y ↦ gain • chartTensorField ob strain y)
      (fun y ↦ (normalMeanStressForm s (gain • H (back y))).bilinearComp
        (fderiv ℝ back y) (fderiv ℝ back y)) O := by
    intro y hy
    ext u t
    change gain * quarticPacketComponent ob u t strain y =
      gain * H (back y) (s.symm (symmetricSquareProduct (E n) (fderiv ℝ back y u) (fderiv ℝ back y t)))
    have slots := quarticPacketComponent_chart_transition e ob he hob strain y u t hy.1.1 hy.1.2
    exact congrArg (fun a : ℝ ↦ gain * a) (slots.trans
      (reading.eq_strain smoothF he slope openU (back y) hy.2 (fderiv ℝ back y u) (fderiv ℝ back y t)))
  exact (ForcingJet.congr opened samples pull same).budget.2

private theorem forcingJet_sum_on_active_rooms {Room : Type*} [Fintype Room]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : ℕ} {v : {t : ℝ // 0 < t}}
    {U Z : Set (E n)} (opened : IsOpen U) (inside : Z ⊆ U)
    (f : Room → E n → V) (body : Room → Set (E n)) (K : ℕ) (price : ℝ) (hp : 0 ≤ price)
    (per : ∀ i, ForcingJet N v U (Z ∩ body i) (f i) price)
    (off : ∀ i z, z ∈ Z → z ∉ body i → f i =ᶠ[𝓝 z] 0)
    (overlap : ∀ z ∈ Z, (Finset.univ.filter (fun i ↦ z ∈ body i)).card ≤ K) :
    ForcingJet N v U Z (fun y ↦ ∑ i, f i y) ((K:ℝ)*price) := by
  classical
  have smooth : ContDiffOn ℝ ∞ (fun y ↦ ∑ i, f i y) U :=
    ContDiffOn.sum (s := Finset.univ) (fun i _ ↦ (per i).smooth)
  refine ⟨smooth, smooth.of_le (by simp), mul_nonneg (Nat.cast_nonneg _) hp, ?_⟩
  intro k hk z hz
  let live := Finset.univ.filter (fun i ↦ z ∈ body i)
  have reg (i : Room) (_ : i ∈ (Finset.univ : Finset Room)) : ContDiffAt ℝ k (f i) z :=
    ((per i).smooth.contDiffAt (opened.mem_nhds (inside hz))).of_le (by simp)
  rw [iteratedFDeriv_fun_sum_apply reg]
  have reduce : (∑ i, iteratedFDeriv ℝ k (f i) z) = ∑ i ∈ live, iteratedFDeriv ℝ k (f i) z := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ absent
    have inactive : z ∉ body i := fun h ↦ absent (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    simpa only [iteratedFDeriv_zero, Pi.zero_apply] using ((off i z hz inactive).iteratedFDeriv ℝ k).eq_of_nhds
  rw [reduce]
  calc
    _ ≤ (v:ℝ)^k * ∑ i ∈ live, ‖iteratedFDeriv ℝ k (f i) z‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg v.property.le _)
    _ = ∑ i ∈ live, (v:ℝ)^k * ‖iteratedFDeriv ℝ k (f i) z‖ := by rw [Finset.mul_sum]
    _ ≤ ∑ _i ∈ live, price := Finset.sum_le_sum (fun i hi ↦
      (per i).budget.2.2 k hk z ⟨hz, (Finset.mem_filter.mp hi).2⟩)
    _ = (live.card:ℝ) * price := by simp
    _ ≤ (K:ℝ)*price := mul_le_mul_of_nonneg_right (by exact_mod_cast overlap z hz) hp

private theorem finite_chart_strain_sum {I : Type*} [Fintype I] (F : M → E (criticalDim n)) (σ : ℝ)
    (P : I → QuarticMeanField n M) (e : OpenPartialHomeomorph M (E n)) (z : E n) :
    chartTensorField e (linearStrain (I := 𝓘(ℝ,E n)) σ F (finiteNormalMean Finset.univ P).field) z =
      ∑ i, chartTensorField e (linearStrain (I := 𝓘(ℝ,E n)) σ F (P i).field) z := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro t
  simp only [ContinuousLinearMap.sum_apply]
  exact (finite_normal_mean_strain Finset.univ P F σ).2 (e.symm z)
    (inverseChartTangent e z u) (inverseChartTangent e z t)

open GlobalEmbedding.Continuation in
private theorem scaled_chart_strain (F : M → E (criticalDim n)) (σ c : ℝ) (P : QuarticMeanField n M)
    (e : OpenPartialHomeomorph M (E n)) (z : E n) :
    chartTensorField e (linearStrain (I := 𝓘(ℝ,E n)) σ F (c • P.field)) z =
      c • chartTensorField e (linearStrain (I := 𝓘(ℝ,E n)) σ F P.field) z := by
  let x := e.symm z
  have vel : actualVelocity (I := 𝓘(ℝ,E n)) (c • P.field) x = c • actualVelocity (I := 𝓘(ℝ,E n)) P.field x :=
    const_smul_mfderiv (P.smooth.mdifferentiable (by simp) x) c
  ext u t
  change σ⁻¹ * (inner ℝ (actualVelocity (I := 𝓘(ℝ,E n)) F x (inverseChartTangent e z u))
    (actualVelocity (I := 𝓘(ℝ,E n)) (c • P.field) x (inverseChartTangent e z t)) +
    inner ℝ (actualVelocity (I := 𝓘(ℝ,E n)) (c • P.field) x (inverseChartTangent e z u))
    (actualVelocity (I := 𝓘(ℝ,E n)) F x (inverseChartTangent e z t))) =
    c * (σ⁻¹ * (inner ℝ (actualVelocity (I := 𝓘(ℝ,E n)) F x (inverseChartTangent e z u))
      (actualVelocity (I := 𝓘(ℝ,E n)) P.field x (inverseChartTangent e z t)) +
      inner ℝ (actualVelocity (I := 𝓘(ℝ,E n)) P.field x (inverseChartTangent e z u))
      (actualVelocity (I := 𝓘(ℝ,E n)) F x (inverseChartTangent e z t))))
  rw [vel]
  simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
  ring

private theorem chart_strain_contDiffOn (F : M → E (criticalDim n))
    (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F) (σ : ℝ) (P : QuarticMeanField n M)
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) :
    ContDiffOn ℝ ∞ (chartTensorField e (linearStrain (I := 𝓘(ℝ,E n)) σ F P.field)) e.target := by
  have f := (hF.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have p := (P.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have df := f.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  have dp := p.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  apply (((nativeGramPair_contDiffOn df dp).add (nativeGramPair_contDiffOn dp df)).const_smul σ⁻¹).congr
  intro z hz
  ext u t
  exact congrArg (fun c : ℝ ↦ σ⁻¹*c) (metricCrossTerm_chart_eqOn e he F P.field hF P.smooth u t hz)

open scoped NNReal in
/-- The complete power-weighted strain is paid by the bounded number of active rooms
at each sample. Each room is priced at the original positive width raised to its grade. -/
theorem placed_grade_strain_forcingJet {Room : Type*} [Fintype Room] {p N : ℕ}
    (F : M → E (criticalDim n)) (smoothF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F)
    (σ : ℝ) (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) {U Z : Set (E n)}
    (opened : IsOpen U) (samples : Z ⊆ U) (inside : U ⊆ e.target)
    (v w : {t : ℝ // 0 < t}) (d : ℝ) (dpos : 0 ≤ d) (within : d ≤ (w:ℝ))
    (fields : Fin (p+1) → Room → QuarticMeanField n M) (K : ℕ) (fee : Fin (p+1) → ℝ≥0)
    (overlap : ∀ j z, z ∈ Z → (Finset.univ.filter
      (fun i : Room ↦ e.symm z ∈ tsupport (fields j i).field)).card ≤ K)
    (per : ∀ j i, WeightedJetBound N v (Z ∩ (e.symm : E n → M) ⁻¹' tsupport (fields j i).field)
      (fun y ↦ (w:ℝ)^j.val • chartTensorField e (linearStrain (I := 𝓘(ℝ,E n)) σ F (fields j i).field) y)
      (fee j)) :
    let W := finiteNormalMean Finset.univ (fun j : Fin (p+1) ↦
      let stage := finiteNormalMean Finset.univ (fields j)
      (⟨d^j.val • stage.field, ((d^j.val) • ContinuousLinearMap.id ℝ (E (criticalDim n))).contMDiff.comp stage.smooth⟩ : QuarticMeanField n M))
    ForcingJet N v U Z (chartTensorField e (linearStrain (I := 𝓘(ℝ,E n)) σ F W.field))
      (∑ j, (K:ℝ)*(fee j:ℝ)) := by
  classical
  intro W
  let A := fun (j : Fin (p+1)) (i : Room) ↦ chartTensorField e
    (linearStrain (I := 𝓘(ℝ,E n)) σ F (fields j i).field)
  let B := fun (j : Fin (p+1)) (i : Room) (y : E n) ↦ (w:ℝ)^j.val • A j i y
  let grade := fun (j : Fin (p+1)) (y : E n) ↦ ∑ i, B j i y
  have outside (j : Fin (p+1)) (i : Room) (z : E n) (hz : z ∈ Z)
      (unused : e.symm z ∉ tsupport (fields j i).field) : B j i =ᶠ[𝓝 z] 0 := by
    have far : ∀ᶠ y in 𝓝 z, e.symm y ∉ tsupport (fields j i).field :=
      (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (inside (samples hz)))).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds unused)
    filter_upwards [far] with y hy
    have zero : A j i y = 0 := by
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro t
      have curve := quarticMetricPath_off_support F (fields j i).field (e.symm y) hy
        (inverseChartTangent e y u) (inverseChartTangent e y t)
      rw [deriv_actual_metric_path F (fields j i).field smoothF (fields j i).smooth] at curve
      change σ⁻¹ * metricCrossTerm (I := 𝓘(ℝ,E n)) F (fields j i).field (e.symm y)
        (inverseChartTangent e y u) (inverseChartTangent e y t) = 0
      rw [curve, mul_zero]
    change (w:ℝ)^j.val • A j i y = 0
    rw [zero, smul_zero]
  have roomJet (j : Fin (p+1)) (i : Room) : ForcingJet N v U (Z ∩ (e.symm : E n → M) ⁻¹' tsupport (fields j i).field)
      (B j i) (fee j) := by
    have smooth : ContDiffOn ℝ ∞ (B j i) U :=
      ((chart_strain_contDiffOn F smoothF σ (fields j i) e he).mono inside).const_smul _
    exact ⟨smooth, smooth.of_le (by simp), (per j i).1, (per j i).2⟩
  have priced (j : Fin (p+1)) : ForcingJet N v U Z (grade j) ((K:ℝ)*(fee j:ℝ)) :=
    forcingJet_sum_on_active_rooms opened samples (B j)
      (fun i ↦ (e.symm : E n → M) ⁻¹' tsupport (fields j i).field) K (fee j) (fee j).property
      (roomJet j) (outside j) (overlap j)
  let ratio := d / (w:ℝ)
  have ratio0 : 0 ≤ ratio := div_nonneg dpos w.property.le
  have ratio1 : ratio ≤ 1 := (div_le_one w.property).mpr within
  have scaled (j : Fin (p+1)) : ForcingJet N v U Z (ratio^j.val • grade j) ((K:ℝ)*(fee j:ℝ)) := by
    apply (ForcingJet.scale opened samples (ratio^j.val) (priced j)).increase
    rw [abs_of_nonneg (pow_nonneg ratio0 _)]
    exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (fee j).property) (pow_le_one₀ ratio0 ratio1)
  apply ForcingJet.congr opened samples (ForcingJet.sum opened samples Finset.univ
    (fun j ↦ ratio^j.val • grade j) (fun j ↦ (K:ℝ)*(fee j:ℝ)) (fun j _ ↦ scaled j))
  intro y _
  let stages := fun j : Fin (p+1) ↦ finiteNormalMean Finset.univ (fields j)
  let weighted := fun j : Fin (p+1) ↦ (⟨d^j.val • (stages j).field,
    ((d^j.val) • ContinuousLinearMap.id ℝ (E (criticalDim n))).contMDiff.comp (stages j).smooth⟩ : QuarticMeanField n M)
  change chartTensorField e (linearStrain (I := 𝓘(ℝ,E n)) σ F
    (finiteNormalMean Finset.univ weighted).field) y = ∑ j, ratio^j.val • grade j y
  rw [finite_chart_strain_sum]
  apply Finset.sum_congr rfl
  intro j _
  change chartTensorField e (linearStrain (I := 𝓘(ℝ,E n)) σ F (d^j.val • (stages j).field)) y =
    ratio^j.val • ∑ i, (w:ℝ)^j.val • A j i y
  rw [scaled_chart_strain, show chartTensorField e (linearStrain (I := 𝓘(ℝ,E n)) σ F (stages j).field) y =
    ∑ i, A j i y from finite_chart_strain_sum F σ (fields j) e y, ← Finset.smul_sum, smul_smul,
    ← mul_pow, show ratio * (w:ℝ) = d from div_mul_cancel₀ _ w.property.ne']

/-- At Taylor degree zero the actual tensor price controls every observation order through N. -/
theorem NormalMeanChart.zeroGrade_forcingJet_of_chartTensor
    («D» : NormalMeanChart S k F e σ)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M))
    (N : ℕ) (v : {r : ℝ // 0 < r}) (C_T : ℝ)
    (smooth : ContDiffOn ℝ ∞ (chartTensorField e T.val) «D».domain)
    (price : WeightedJetBound N v «D».domain (chartTensorField e T.val) C_T) :
    ForcingJet N v «D».domain «D».domain («D».gradeTarget T 0)
      (‖integerFeedbackStressRead «D».stress‖ * C_T) := by
  have raw : ForcingJet N v «D».domain «D».domain (chartTensorField e T.val) C_T :=
    ⟨smooth, smooth.of_le (by simp), price.1, price.2⟩
  have zeroTarget : «D».gradeTarget T 0 = «D».readGlobalMeanTensor T := by
    funext z
    simp [NormalMeanChart.gradeTarget]
  rw [zeroTarget, «D».readGlobalMeanTensor_eq_fixedStressRead T]
  exact ForcingJet.linear «D».openDomain (by intro z hz; exact hz)
    (integerFeedbackStressRead «D».stress) raw

/-- The actual prescribed residual of Fn is divided by amplitude squared
and h exactly once. Fn need not be the comparison map F underlying D. -/
theorem NormalMeanChart.zeroGrade_originalTransferDemand
    («D» : NormalMeanChart S k F e σ) (g : Reference.Draft.Metric n M)
    (Fn : M → E (criticalDim n)) (amplitude h : ℝ)
    (hFn : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fn)
    (chart : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (N : ℕ) (v : {r : ℝ // 0 < r}) (C_R : ℝ)
    (price : WeightedJetBound N v «D».domain (chartTensorField e (originalResidual g Fn)) C_R) :
    ForcingJet N v «D».domain «D».domain
      («D».gradeTarget (originalTransferDemand g Fn amplitude h) 0)
      (‖integerFeedbackStressRead «D».stress‖ * (|h⁻¹ * (amplitude^2)⁻¹| * C_R)) := by
  let c : ℝ := h⁻¹ * (amplitude^2)⁻¹
  have equal : chartTensorField e (originalTransferDemand g Fn amplitude h).val =
      c • chartTensorField e (originalResidual g Fn) := by
    change chartTensorField e (h⁻¹ • ((amplitude^2)⁻¹ • originalResidual g Fn)) = _
    rw [chartTensorField_smul, chartTensorField_smul, smul_smul]
  have smooth := (chartTensorField_originalResidual_contDiffOn e chart g Fn hFn).mono «D».inside
  have raw : ForcingJet N v «D».domain «D».domain (chartTensorField e (originalResidual g Fn)) C_R :=
    ⟨smooth, smooth.of_le (by simp), price.1, price.2⟩
  have scaled := ForcingJet.scale «D».openDomain (by intro z hz; exact hz) c raw
  apply «D».zeroGrade_forcingJet_of_chartTensor (originalTransferDemand g Fn amplitude h) N v
    (|c| * C_R)
  · rw [equal]
    exact scaled.smooth
  · rw [equal]
    exact ⟨scaled.budget.2.1, scaled.budget.2.2⟩

end FixedTargetReading

section NormalPosition

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "Pos" => {r : ℝ // 0 < r}
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
  {«D» : NormalMeanChart S k F e σ}
local notation "Fc" => (F ∘ (e.symm : X → M))
variable {Ω : Type*} [MeasurableSpace Ω]
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Ω}

namespace MaterialPrimaryTable

/-- Subtract the original degree-zero target using its original tensor budget. -/
theorem difference_zero_budget_of_chartTensor
    (table : MaterialPrimaryTable A) (μ : Measure X)
    (T : SymmetricTensorSection (I := IM) (M := M))
    (C : ℝ) (N : ℕ) (v : Pos)
    (native : ∀ z i l, (table.source z i l).nativeMeasure = μ)
    (h : table.DiagonalIntegrable μ T C 0)
    (rows : MaterialIntegralRows N v «D».domain μ (table.diagonalIntegrand T C 0))
    (smoothDifference : ContDiffOn ℝ ∞ («D».materialMeanDifference A table T C 0) «D».domain)
    (smoothTensor : ContDiffOn ℝ ∞ (chartTensorField e T.val) «D».domain)
    (C_T : ℝ) (price : WeightedJetBound N v «D».domain (chartTensorField e T.val) C_T) :
    WeightedJetBound N v «D».domain («D».materialMeanDifference A table T C 0)
      (rows.price + ‖integerFeedbackStressRead «D».stress‖ * C_T) := by
  have target := «D».zeroGrade_forcingJet_of_chartTensor T N v C_T smoothTensor price
  exact table.difference_native_budget μ T C 0 N v native h rows smoothDifference
    target.budget.1 ⟨target.budget.2.1, target.budget.2.2⟩

end MaterialPrimaryTable

/-- Price the degree-zero physical normal position directly from the
observed chart tensor of the same material input. -/
def materialNormalSourcePrices_of_chartTensor
    (table : MaterialPrimaryTable A) (μ : Measure X)
    (T : SymmetricTensorSection (I := IM) (M := M)) (C : ℝ) (J : ℕ) (v : Pos) (cut : X → ℝ)
    (hw : ContDiffOn ℝ ∞ («D».materialMeanDifference A table T C 0) «D».domain)
    (hc : ContDiffOn ℝ ∞ cut «D».domain)
    (outside : ∀ z ∈ «D».domain, z ∉ «D».support → cut z = 0)
    (native : ∀ z i l, (table.source z i l).nativeMeasure = μ)
    (h : table.DiagonalIntegrable μ T C 0)
    (data : MaterialIntegralRows (J+1) v «D».domain μ (table.diagonalIntegrand T C 0))
    (smooth : ContDiffOn ℝ ∞ (chartTensorField e T.val) «D».domain)
    (tensorFee cutFee upper lower frameFee : ℝ) (rowFee : Fin k → ℝ)
    (tensor : WeightedJetBound (J+1) v «D».domain (chartTensorField e T.val) tensorFee)
    (mask : WeightedJetBound (J+1) v «D».domain cut cutFee)
    (positive : 0 < lower)
    (shape : ∀ i : Fin k, ContDiffOn ℝ ∞ (normalizedNormalShapeRow σ Fc
      (fun x ↦ «D».frame x (EuclideanSpace.single i 1))) «D».domain)
    (guard : ∀ z ∈ «D».domain, normalRowEntryMap σ Fc
      (fun i x ↦ «D».frame x (EuclideanSpace.single i 1)) z ∈ FirstJetClass.firstJets upper lower)
    (geometry : ∀ i : Fin k, WeightedJetBound (J+1) v «D».domain (normalizedNormalShapeRow σ Fc
      (fun x ↦ «D».frame x (EuclideanSpace.single i 1))) (rowFee i))
    (columns : JetBudget (J+1) v «D».domain «D».domain «D».frame frameFee) :
    RealizedNormalMean.SourcePrices
      («D».withPrimaryDifference («D».materialMeanDifference A table T C 0) cut hw hc outside) J v := by
  let paid := «D».zeroGrade_forcingJet_of_chartTensor T (J+1) v tensorFee smooth tensor
  exact materialNormalSourcePrices table μ T C 0 J v cut hw hc outside native h data
    paid.budget.1 (‖integerFeedbackStressRead «D».stress‖ * tensorFee) cutFee upper lower frameFee
    rowFee ⟨paid.budget.2.1, paid.budget.2.2⟩ mask positive shape guard geometry columns

end NormalPosition

section SpatialZeroTarget

variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
local notation "Pos" => {r : ℝ // 0 < r}
local notation "IM" => 𝓘(ℝ, X)
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → E (criticalDim n)}
  {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily

variable (G : SpatialGaussianFamily A I)
  (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
  (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M)) (C : ℝ)
local notation "table" => (G.table pol)
local notation "history" => constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) C (table).operator

/-- The original degree-zero diagonal supplies its own integrability and
all-order regularity. Its fee precedes every later radius and tensor price. -/
theorem exists_zero_difference_price_of_chartTensor
    (coeff : ∀ a : I, G.Coefficients a ((history 0).2)) (N : ℕ)
    (smooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) «D».domain) :
    ContDiffOn ℝ ∞ («D».materialMeanDifference A table T C 0) «D».domain ∧
      ∃ fee ≥ 0, ∀ v : Pos, (v:ℝ) ≤ 1 → ∀ C_T : ℝ,
        WeightedJetBound N v «D».domain (chartTensorField (site.chart i) T.val) C_T →
        WeightedJetBound N v «D».domain («D».materialMeanDifference A table T C 0)
          (fee + ‖integerFeedbackStressRead «D».stress‖ * C_T) := by
  let f := (table).diagonalIntegrand T C 0
  have data (q : Fin (0+1)) (a : I) :
      G.Coefficients a ((history (0-q.val)).2) := by
    simpa only [Nat.zero_sub] using coeff a
  have purchase := fun m : ℕ ↦ G.exists_diagonal_rows pol T C 0 data m
  have regular : ContDiffOn ℝ ∞ (fun z ↦ ∫ y, f y z) «D».domain := by
    apply materialIntegral_smooth «D».openDomain
    intro m
    obtain ⟨_, _, all⟩ := (purchase m).2
    obtain ⟨rows, _⟩ := all ⟨1, one_pos⟩ le_rfl
    exact ⟨rows⟩
  have targetReg : ContDiffOn ℝ ∞ («D».gradeTarget T 0) «D».domain := by
    have zero : «D».gradeTarget T 0 = «D».readGlobalMeanTensor T := by
      funext z
      simp [NormalMeanChart.gradeTarget]
    rw [zero, «D».readGlobalMeanTensor_eq_fixedStressRead T]
    exact (integerFeedbackStressRead «D».stress).contDiff.comp_contDiffOn smooth
  have hs : ContDiffOn ℝ ∞ («D».materialMeanDifference A table T C 0) «D».domain := by
    apply (regular.sub targetReg).congr
    intro z hz
    exact (table).difference_eq_nativeIntegral volume T C 0 (G.table_native pol) (purchase N).1 z hz
  obtain ⟨fee, hfee, pay⟩ := (purchase N).2
  refine ⟨hs, fee, hfee, ?_⟩
  intro v hv C_T chartFee
  obtain ⟨rows, hrows⟩ := pay v hv
  rw [← hrows]
  exact (table).difference_zero_budget_of_chartTensor volume T C N v (G.table_native pol)
    (purchase N).1 rows hs smooth C_T chartFee

end SpatialGaussianFamily
end SpatialZeroTarget


section AffineMaterialTarget

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω]
local notation "X" => E n
local notation "Cov" => StrongDual ℝ S

/-- The actual broad zero-target part of the original finite material mean. -/
def NormalMeanChart.zeroMeanOffset («D» : NormalMeanChart S k F e σ)
    (A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Ω) (z : X) : Cov := by
  classical
  exact if hz : z ∈ «D».domain then
    let B := A ⟨z,hz⟩
    B.leading (B.selected 0 1 0)
  else 0

/-- The original signed leading solve minus the target, as one target-independent
continuous linear response in the full stress covector fiber. -/
def NormalMeanChart.zeroMeanResponse («D» : NormalMeanChart S k F e σ)
    (A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Ω) (z : X) : Cov →L[ℝ] Cov := by
  classical
  exact if hz : z ∈ «D».domain then by
    let B := A ⟨z,hz⟩
    let g (i : Fin B.count) (j : Fin (B.menu i).count) : Cov →ₗ[ℝ] ℝ :=
      let P := B.menu i
      let coord := P.coordinates.toLinearEquiv.toLinearMap.comp («D».projectMean z hz)
      (innerSL ℝ (P.vector j)).toLinearMap.comp
        ((matrixExponentialHessian P.vector 0).inverse.toLinearMap.comp coord)
    let L : Cov →ₗ[ℝ] Cov :=
      (∑ i : Fin B.count, ∑ j : Fin (B.menu i).count,
        (((B.mask i)^2 : ℝ) • g i j).smulRight ((B.menu i).column j)) - LinearMap.id
    have readL (H : Cov) : L H = B.leading (B.selected 1 0 H) - H := by
      simp only [L, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
        LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul,
        PhysicalMeanCover.leading, PhysicalMeanMenu.fullMean,
        PhysicalMeanCover.selected, PhysicalMeanMenu.intensity,
        if_neg Nat.one_ne_zero, zero_mul, zero_add] <;> rfl
    let R : Cov →ₗ[ℝ] Cov :=
      { toFun := fun H ↦ B.leading (B.selected 1 0 H) - H
        map_add' := fun x y ↦ by simpa only [readL] using L.map_add x y
        map_smul' := fun c x ↦ by simpa only [readL, RingHom.id_apply] using L.map_smul c x }
    exact R.toContinuousLinearMap
  else 0

/-- The same table's entire degree-zero difference is an affine expression
in its actual target, with no separate assumption on recursive history. -/
theorem NormalMeanChart.materialMeanDifference_zero_eq_affine («D» : NormalMeanChart S k F e σ)
    (A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Ω) (P : MaterialPrimaryTable A)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M)) (C : ℝ) :
    «D».materialMeanDifference A P T C 0 = fun z ↦
      C • «D».zeroMeanOffset A z + «D».zeroMeanResponse A z («D».readGlobalMeanTensor T z) := by
  classical
  funext z
  by_cases hz : z ∈ «D».domain
  · let x : «D».domain := ⟨z,hz⟩
    let B := A x
    let target : «D».domain → Cov := fun y ↦ «D».readGlobalMeanTensor T y.1
    have initial := constructedMeanGrade_initial A target C P.operator
    have actual : «D».materialMeanDifference A P T C 0 z =
        B.leading (B.selected 0 C (target x)) - target x := by
      rw [NormalMeanChart.materialMeanDifference, dif_pos hz]
      change P.operator 0 (constructedMeanGrade A target C P.operator 0).2 x -
        (constructedMeanGrade A target C P.operator 0).1 x = _
      rw [initial.1, initial.2, P.operator_zero] <;> rfl
    have split : B.leading (B.selected 0 C (target x)) =
        C • B.leading (B.selected 0 1 0) + B.leading (B.selected 1 0 (target x)) := by
      simp [PhysicalMeanCover.leading, PhysicalMeanMenu.fullMean,
        PhysicalMeanCover.selected, PhysicalMeanMenu.intensity, PhysicalMeanMenu.gramCoefficient,
        add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, mul_assoc]
    rw [actual, NormalMeanChart.zeroMeanOffset, dif_pos hz,
      NormalMeanChart.zeroMeanResponse, dif_pos hz]
    change B.leading (B.selected 0 C (target x)) - target x =
      C • B.leading (B.selected 0 1 0) + (B.leading (B.selected 1 0 (target x)) - target x)
    rw [split, add_sub_assoc]
  · simp [NormalMeanChart.materialMeanDifference, NormalMeanChart.zeroMeanOffset,
      NormalMeanChart.zeroMeanResponse, hz]

/-- The first forcing uses the linear leading response at the negative
first Taylor coefficient of the already selected zeroth intensity. -/
theorem NormalMeanChart.materialMeanDifference_one_eq_response («D» : NormalMeanChart S k F e σ)
    (A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Ω) (table : MaterialPrimaryTable A)
    (T : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M)) (C : ℝ) (z : «D».domain) :
    let stages := constructedMeanGrade A (fun x ↦ «D».readGlobalMeanTensor T x.1) C table.operator
    «D».materialMeanDifference A table T C 1 z.1 =
      -(«D».zeroMeanResponse A z.1 (table.operator 1 (stages 0).2 z)) := by
  intro stages
  let target := fun x : «D».domain ↦ «D».readGlobalMeanTensor T x.1
  have first : (stages 1).1 z = -(table.operator 1 (stages 0).2 z) := by
    have h := constructedMeanGrade_higher A target C table.operator 0 z
    change (stages 1).1 z = -(∑ j : Fin 1, table.operator (j.val+1) (stages (1-(j.val+1))).2 z) at h
    rw [Fin.sum_univ_one] at h
    exact h
  have intensity : (stages 1).2 z = (A z).selected 1 0 ((stages 1).1 z) := by
    have h := congrFun (constructedMeanGrade_intensity A target C table.operator 1) z
    change (stages 1).2 z = (A z).selected 1 C ((stages 1).1 z) at h
    rw [h]
    funext i j
    simp only [PhysicalMeanCover.selected, if_neg Nat.one_ne_zero]
  rw [NormalMeanChart.materialMeanDifference, dif_pos z.property]
  change table.operator 0 (stages 1).2 z - (stages 1).1 z = _
  rw [table.operator_zero]
  change (A z).leading ((stages 1).2 z) - (stages 1).1 z = _
  rw [intensity, first, ← («D».zeroMeanResponse A z.1).map_neg]
  rw [NormalMeanChart.zeroMeanResponse, dif_pos z.property] <;> rfl

end AffineMaterialTarget


section AffineZeroDifferencePrice

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Cov" => StrongDual ℝ S
local notation "IM" => 𝓘(ℝ, X)
local notation "Pos" => {r : ℝ // 0 < r}
variable {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
  {«D» : NormalMeanChart S k F e σ}
variable {Ω : Type*} [MeasurableSpace Ω]
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Ω}

private theorem mtj_affine_read_jet {B₀ W : Type*}
    [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {N : ℕ} {w : Pos} {O Z : Set (E n)} (ho : IsOpen O) (hz : Z ⊆ O)
    (c : ℝ) (R : B₀ →L[ℝ] W) {o : E n → W} {a : E n → W →L[ℝ] W} {s : E n → B₀}
    {p q r : ℝ} (oh : ForcingJet N w O Z o p) (ah : ForcingJet N w O Z a q)
    (sh : ForcingJet N w O Z s r) :
    ForcingJet N w O Z (fun x ↦ c • o x + a x (R (s x)))
      (|c| * p + (2 : ℝ)^N * q * (‖R‖ * r)) := by
  exact ForcingJet.add ho hz (ForcingJet.scale ho hz c oh)
    (ForcingJet.bilinear (V := W →L[ℝ] W) (P := W) (Q := W) ho hz
      (ContinuousLinearMap.id ℝ (W →L[ℝ] W))
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := W →L[ℝ] W)) ah
      (ForcingJet.linear ho hz R sh))

/-- The original degree-zero difference is purchased from two target-independent
material fields and the actual tensor table on the same observation body. -/
theorem MaterialPrimaryTable.zeroDifference_forcingJet_of_offset_response
    (table : MaterialPrimaryTable A)
    (T : SymmetricTensorSection (I := IM) (M := M))
    (C : ℝ) (N : ℕ) (v : Pos) (Z : Set X) (inside : Z ⊆ «D».domain)
    (C_Z C_U C_T : ℝ)
    (off : ForcingJet N v «D».domain Z («D».zeroMeanOffset A) C_Z)
    (resp : ForcingJet N v «D».domain Z («D».zeroMeanResponse A) C_U)
    (tensor : ForcingJet N v «D».domain Z (chartTensorField e T.val) C_T) :
    ForcingJet N v «D».domain Z («D».materialMeanDifference A table T C 0)
      (|C| * C_Z + (2:ℝ)^N * C_U *
        (‖integerFeedbackStressRead «D».stress‖ * C_T)) := by
  rw [«D».materialMeanDifference_zero_eq_affine A table T C, «D».readGlobalMeanTensor_eq_fixedStressRead T]
  exact mtj_affine_read_jet (W := Cov) (B₀ := ChartForm X) «D».openDomain inside C
    (integerFeedbackStressRead «D».stress) off resp tensor

end AffineZeroDifferencePrice


section FiniteTestGeometry

variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
local notation "V" => E (criticalDim n)
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M
local notation "Pos" => {r : ℝ // 0 < r}
local notation "IM" => 𝓘(ℝ, X)
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»} {σ : ℝ}
  {F : M → E (criticalDim n)}
  {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}

namespace SpatialGaussianFamily

open GaussianPrimary in
private theorem flatGround_slot_reflect (menu : CenteredGaussianMenu Kθ n)
    (flat : ∀ (θ : Kθ) (d : ℝ) (x : X), menu.mark θ (d,x) =
      { menu.mark θ (0,x) with width := d })
    (grade : ∀ j, menu.grade j = 0) (multi : ∀ j i, menu.multi j i = 0)
    (θ : Kθ) (x y u v : X) (d : ℝ) :
    (menu.mark θ (d,x)).cutSlot menu.cutoff menu.coordinate menu.grade menu.multi 0 (-y) u v =
      (menu.mark θ (-d,x)).cutSlot menu.cutoff menu.coordinate menu.grade menu.multi 0 y u v := by
  let amp := menu.amplitude θ (0,x)
  have ev (im : Bool) (s : X) : amp im (-s) = amp im s := by
    simp [amp, CenteredGaussianMenu.amplitude, PolynomialMark.chartAmplitude, relativeFactor,
      PolynomialMark.chirped, PolynomialMark.polynomial, grade, multi]
  have reg (im : Bool) : Differentiable ℝ (amp im) :=
    (menu.amplitude_regular θ (0,x) im).differentiable (by simp)
  have same (w : ℝ) (im : Bool) : menu.amplitude θ (w,x) im = amp im := by
    funext s
    unfold CenteredGaussianMenu.amplitude
    rw [flat θ w x]
    simp [amp, CenteredGaussianMenu.amplitude, PolynomialMark.chartAmplitude,
      PolynomialMark.chirped, PolynomialMark.polynomial, grade]
  have slot (w : ℝ) (s : X) :
      (menu.mark θ (w,x)).cutSlot menu.cutoff menu.coordinate menu.grade menu.multi 0 s u v =
        (menu.mark θ (0,x)).weight * kernel (menu.mark θ (0,x)).frequency
          (amp false) (amp true) w s u v := by
    rw [PolynomialMark.cutSlot, menu.zero_cut_amplitude, menu.zero_cut_amplitude,
      same, same, flat θ w x]
  rw [slot, slot]
  exact congrArg ((menu.mark θ (0,x)).weight * ·) (by
    simpa only [neg_neg] using kernel_neg_width_neg_offset_of_even
      (menu.mark θ (0,x)).frequency (amp false) (amp true)
      (ev false) (ev true) (reg false) (reg true) (-d) y u v)

private theorem reflected_first_coefficient (L : MaterialPrimarySource A)
    (measure : L.nativeMeasure = (volume : Measure X))
    (reflect : ∀ x y θ d, L.resolved x (-y) θ d = L.resolved x y θ (-d))
    (t : MeanIntensityField A) : L.toTaylor.coefficient t 1 = 0 := by
  have even (y : X) : L.toTaylor.centerAmplitude t 0 (-y) = L.toTaylor.centerAmplitude t 0 y := by
    funext x
    apply congrArg (fun v : StrongDual ℝ S ↦ (L.siteIntensity t x * L.centerJacobian x) • v)
    apply integral_congr_ae
    filter_upwards [] with θ
    change L.kernelCoefficient 0 x (-y) θ = L.kernelCoefficient 0 x y θ
    simpa only [MaterialPrimarySource.kernelCoefficient, Nat.factorial_zero, Nat.cast_one,
      inv_one, one_smul, iteratedDeriv_zero, neg_zero] using reflect x y θ 0
  have odd (x y : X) : L.toTaylor.centerAmplitude t 1 (-y) x = -L.toTaylor.centerAmplitude t 1 y x := by
    have ker (θ) : L.kernelCoefficient 1 x (-y) θ = -L.kernelCoefficient 1 x y θ := by
      have turn : L.resolved x (-y) θ = fun d ↦ L.resolved x y θ (-d) :=
        funext (reflect x y θ)
      simp only [MaterialPrimarySource.kernelCoefficient, Nat.factorial_one, Nat.cast_one,
        inv_one, one_smul, iteratedDeriv_one, turn, deriv_comp_neg, neg_zero]
    change (L.siteIntensity t x * L.centerJacobian x) • (∫ θ, L.kernelCoefficient 1 x (-y) θ ∂L.siteLaw x) =
      -((L.siteIntensity t x * L.centerJacobian x) • ∫ θ, L.kernelCoefficient 1 x y θ ∂L.siteLaw x)
    simp_rw [ker]
    rw [integral_neg, smul_neg]
  have cancel (f : X → StrongDual ℝ S) (flip : ∀ y, f (-y) = -f y) : (∫ y, f y) = 0 := by
    have eq := MeasureTheory.integral_neg_eq_self f (volume : Measure X)
    simp_rw [flip] at eq
    rw [integral_neg] at eq
    ext q
    have h := congrArg (fun w : StrongDual ℝ S ↦ w q) eq
    change -((∫ y, f y) q) = (∫ y, f y) q at h
    change (∫ y, f y) q = 0
    linarith
  have spatial : L.toTaylor.moment t 0 1 = 0 := by
    rw [L.moment_eq_integral, measure]
    apply cancel
    intro y
    simp only [MaterialPrimarySource.nativeTerm, even, Nat.factorial_one, Nat.cast_one,
      inv_one, one_smul, iteratedFDeriv_one_apply, map_neg, neg_neg]
  have width : L.toTaylor.moment t 1 0 = 0 := by
    rw [L.moment_eq_integral, measure]
    apply cancel
    intro y
    simp only [MaterialPrimarySource.nativeTerm, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_smul, iteratedFDeriv_zero_apply, odd, map_neg]
  rw [PrimaryTaylorSource.coefficient, Fin.sum_univ_two]
  change L.toTaylor.moment t 0 1 + L.toTaylor.moment t 1 0 = 0
  rw [spatial, width, add_zero]

/-- For the fixed ground Gaussian list, the first material difference vanishes on
the whole chart model for the original law, physical table, and zeroth intensity. -/
theorem materialMeanDifference_one_eq_zero_of_flat_ground
    (G : SpatialGaussianFamily A I)
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (flat : ∀ a (θ : Kθ) (d : ℝ) (x : X), (G.menu a).mark θ (d,x) =
      { (G.menu a).mark θ (0,x) with width := d })
    (grade : ∀ a j, (G.menu a).grade j = 0)
    (multi : ∀ a j i, (G.menu a).multi j i = 0)
    (T : SymmetricTensorSection (I := IM) (M := M)) (C : ℝ) :
    «D».materialMeanDifference A (G.table pol) T C 1 = 0 := by
  have reflect (a : I) (x y : X) (θ : Kθ) (d : ℝ) :
      (G.mother pol a).resolved x (-y) θ d = (G.mother pol a).resolved x y θ (-d) := by
    change (if x ∈ (G.plan a).tube.centerWindow then (G.transport a).symm
      (GaussianSourcePlan.extended («D» := «D») (G := G.menu a) (-y) θ (d,x)) else 0) =
      (if x ∈ (G.plan a).tube.centerWindow then (G.transport a).symm
        (GaussianSourcePlan.extended («D» := «D») (G := G.menu a) y θ (-d,x)) else 0)
    by_cases hx : x ∈ (G.plan a).tube.centerWindow
    · simp only [if_pos hx]
      apply congrArg (G.transport a).symm
      apply congrArg «D».ofNativeSlots
      funext j
      exact flatGround_slot_reflect (G.menu a) (flat a) (grade a) (multi a) θ x y _ _ d
    · simp only [if_neg hx]
  have op (t : MeanIntensityField A) (z : «D».domain) : (G.table pol).operator 1 t z = 0 := by
    unfold MaterialPrimaryTable.operator
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro l _
    let a := (G.labels z).symm ⟨b,l⟩
    exact reflected_first_coefficient ((G.mother pol a).atNativeCenter z.1) rfl (reflect a) t
  funext x
  by_cases hx : x ∈ «D».domain
  · simpa only [op, map_zero, neg_zero, Pi.zero_apply] using
      «D».materialMeanDifference_one_eq_response A (G.table pol) T C ⟨x,hx⟩
  · simp only [NormalMeanChart.materialMeanDifference, dif_neg hx, Pi.zero_apply]

private theorem nativeReading_zero_integral
    (G : SpatialGaussianFamily A I)
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (a : I) (t : MeanIntensityField A) (x : X) (hx : x ∈ «D».domain) :
    (∫ y, G.nativeReading pol a t 0 0 y x ∂volume) =
      t ⟨x,hx⟩ (G.labels ⟨x,hx⟩ a).1 (G.labels ⟨x,hx⟩ a).2 •
        ((A ⟨x,hx⟩).menu (G.labels ⟨x,hx⟩ a).1).column (G.labels ⟨x,hx⟩ a).2 := by
  let z : «D».domain := ⟨x,hx⟩
  let L := (G.mother pol a).atNativeCenter x
  have measure : L.nativeMeasure = (volume : Measure X) := rfl
  have centerSite : L.site L.center = some ⟨z, (G.labels z a).1, (G.labels z a).2⟩ := by
    change spatialMaterialName G.labels a z.1 = some ⟨z, (G.labels z a).1, (G.labels z a).2⟩
    exact spatialMaterialName_center G.labels z a
  calc
    (∫ y, G.nativeReading pol a t 0 0 y x ∂volume) = L.toTaylor.moment t 0 0 := by
      change (∫ y, L.nativeTerm t 0 0 y ∂volume) = _
      simpa only [measure] using (L.moment_eq_integral t 0 0).symm
    _ = L.toTaylor.coefficient t 0 :=
      (L.toTaylor.moment_zero t 0).trans (L.toTaylor.coefficient_zero t).symm
    _ = _ := L.zero_coefficient t z (G.labels z a).1 (G.labels z a).2 centerSite

/-- A unit-intensity source supplies smoothness of its full original angular column. -/
theorem nativeColumn_contDiffOn_of_unitIntensity
    (G : SpatialGaussianFamily A I)
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (a : I) (unitData : G.Coefficients a (fun _ _ _ ↦ (1 : ℝ))) :
    ContDiffOn ℝ ∞ (fun x : X ↦
      if hx : x ∈ «D».domain then
        let z : «D».domain := ⟨x,hx⟩
        ((A z).menu (G.labels z a).1).column (G.labels z a).2
      else (0 : StrongDual ℝ S)) «D».domain := by
  classical
  let t : MeanIntensityField A := fun _ _ _ ↦ (1 : ℝ)
  let integrand := G.nativeReading pol a t 0 0
  have regular : ContDiffOn ℝ ∞ (fun x : X ↦ ∫ y, integrand y x ∂volume) «D».domain := by
    apply materialIntegral_smooth «D».openDomain
    intro m
    obtain ⟨_, _, pay⟩ := G.exists_nativeReading_rows pol a t unitData 0 0 m
    obtain ⟨rows, _⟩ := pay ⟨1,one_pos⟩ le_rfl
    exact ⟨rows⟩
  apply regular.congr
  intro x hx
  rw [dif_pos hx]
  simpa only [t, one_smul] using (G.nativeReading_zero_integral pol a t x hx).symm

/-- Reuse the original material data for a genuine smooth same-label scalar intensity. -/
noncomputable def Coefficients.of_unitIntensity
    {G : SpatialGaussianFamily A I} {a : I}
    (E₁ : G.Coefficients a (fun _ _ _ ↦ (1 : ℝ)))
    (t : MeanIntensityField A) (intensity : E n → ℝ)
    (U : Set (E n)) (hU : IsOpen U) (buffered : closure «D».domain ⊆ U)
    (smoothI : ContDiffOn ℝ ∞ intensity U)
    (read : ∀ z : «D».domain,
      intensity z.1 = t z (G.labels z a).1 (G.labels z a).2) :
    G.Coefficients a t := by
  classical
  have extension : ∃ g : X → ℝ, ContDiff ℝ ∞ g ∧ EqOn g intensity «D».domain := by
    obtain ⟨V₀, hV₀, hKV, hVU⟩ :=
      normal_exists_closure_subset isClosed_closure hU buffered
    obtain ⟨χ, hχ, _, supp, plateau⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV₀ isClosed_closure hKV
    refine ⟨fun x ↦ χ x * intensity x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ U
      · exact hχ.contDiffAt.mul (smoothI.contDiffAt (hU.mem_nhds hx))
      · have outside : x ∈ (closure V₀)ᶜ := fun hxV ↦ hx (hVU hxV)
        have around : (closure V₀)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds outside
        have zero : ContDiffAt ℝ ∞ (fun _ : X ↦ (0 : ℝ)) x := contDiffAt_const
        apply zero.congr_of_eventuallyEq
        filter_upwards [around] with y hy
        have off : y ∉ Function.support χ := by
          rw [supp]
          exact fun hyV ↦ hy (subset_closure hyV)
        change χ y * intensity y = 0
        rw [Function.notMem_support.mp off, zero_mul]
    · intro x hx
      change χ x * intensity x = intensity x
      rw [(plateau x).mp (subset_closure hx), one_mul]
  refine {
    buffer := E₁.buffer
    openBuffer := E₁.openBuffer
    centers := E₁.centers
    inside := E₁.inside
    placed := E₁.placed
    raw := E₁.raw
    smooth := E₁.smooth
    marks := E₁.marks
    density := fun p ↦ extension.choose p.2.2 * E₁.density p
    smoothDensity := ?_
    certified := ?_
    compactCenters := E₁.compactCenters
    compact := E₁.compact
    contains := E₁.contains
    definite := E₁.definite }
  · have proj : ContDiff ℝ ∞ (fun p : P × (ℝ × X) ↦ p.2.2) :=
      contDiff_snd.comp contDiff_snd
    exact (extension.choose_spec.1.comp proj).mul E₁.smoothDensity
  · intro z hz θ
    change extension.choose z.2 * E₁.density (θ.val,z) = _
    simp only [extension.choose_spec.2 (E₁.inside z hz),
      read ⟨z.2, E₁.inside z hz⟩, E₁.certified z hz θ, one_mul, mul_assoc]


private theorem exists_zero_leading_forcingJet
    (G : SpatialGaussianFamily A I)
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (t : MeanIntensityField A) (data : ∀ a : I, G.Coefficients a t) (N : ℕ)
    (f : X → StrongDual ℝ S)
    (same : ∀ x (hx : x ∈ «D».domain), f x = (A ⟨x,hx⟩).leading (t ⟨x,hx⟩)) :
    ∃ fee ≥ 0, ∀ v : Pos, (v : ℝ) ≤ 1 → ForcingJet N v «D».domain «D».domain f fee := by
  classical
  let integrand (a : I) := G.nativeReading pol a t 0 0
  let atom (a : I) (x : X) : StrongDual ℝ S := ∫ y, integrand a y x ∂volume
  have buy (a : I) (m : ℕ) :
      ∃ c ≥ 0, ∀ v : Pos, (v : ℝ) ≤ 1 →
        ∃ rows : MaterialIntegralRows m v «D».domain volume (integrand a), rows.price = c :=
    G.exists_nativeReading_rows pol a t (data a) 0 0 m
  have regular (a : I) : ContDiffOn ℝ ∞ (atom a) «D».domain := by
    change ContDiffOn ℝ ∞ (fun x ↦ ∫ y, integrand a y x ∂volume) «D».domain
    apply materialIntegral_smooth «D».openDomain
    intro m
    obtain ⟨_, _, pay⟩ := buy a m
    obtain ⟨rows, _⟩ := pay ⟨1,one_pos⟩ le_rfl
    exact ⟨rows⟩
  have named : EqOn f (fun x ↦ ∑ a : I, atom a x) «D».domain := by
    intro x hx
    let z : «D».domain := ⟨x,hx⟩
    let term (u : (i : Fin (A z).count) × Fin ((A z).menu i).count) : StrongDual ℝ S :=
      t z u.1 u.2 • ((A z).menu u.1).column u.2
    calc
      f x = (A z).leading (t z) := same x hx
      _ = ∑ u, term u := (Fintype.sum_sigma term).symm
      _ = ∑ a : I, term (G.labels z a) := ((G.labels z).sum_comp term).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        exact (G.nativeReading_zero_integral pol a t x hx).symm
  choose fee nonneg pay using fun a : I ↦ buy a N
  refine ⟨∑ a, fee a, Finset.sum_nonneg (fun a _ ↦ nonneg a), ?_⟩
  intro v hv
  have each (a : I) : ForcingJet N v «D».domain «D».domain (atom a) (fee a) := by
    obtain ⟨rows, cost⟩ := pay a v hv
    rw [← cost]
    exact ⟨regular a, (regular a).of_le (by simp), rows.weighted.1, rows.weighted.2⟩
  exact ForcingJet.congr «D».openDomain Set.Subset.rfl
    (ForcingJet.sum «D».openDomain Set.Subset.rfl Finset.univ atom fee (fun a _ ↦ each a)) named

end SpatialGaussianFamily

private theorem mtj_basis_response {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {κ : Type*} [Fintype κ] (b : Module.Basis κ ℝ W)
    {N : ℕ} {O : Set (E n)} (ho : IsOpen O) (U : E n → W →L[ℝ] W)
    (p : κ → ℝ) (hp : ∀ j, 0 ≤ p j)
    (cols : ∀ (j : κ) (v : Pos), (v : ℝ) ≤ 1 →
      ForcingJet N v O O (fun z ↦ U z (b j) + b j) (p j)) :
    ∃ Cᵤ ≥ 0, ∀ v : Pos, (v : ℝ) ≤ 1 → ForcingJet N v O O U Cᵤ := by
  classical
  have inside : O ⊆ O := Set.Subset.rfl
  let c (j : κ) : StrongDual ℝ W := (b.coord j).toContinuousLinearMap
  let L (j : κ) := ContinuousLinearMap.smulRightL ℝ W W (c j)
  let q (j : κ) := ‖c j‖ * (p j + ‖b j‖)
  have hL (j : κ) := ContinuousLinearMap.opNorm_le_bound (σ₁₂ := RingHom.id ℝ)
    (E := W) (F := W →L[ℝ] W)
    (L j) (c j).opNorm_nonneg (fun u ↦ ((c j).norm_smulRight_apply u).le)
  refine ⟨∑ j, q j,
    Finset.sum_nonneg (fun j _ ↦ mul_nonneg (norm_nonneg (c j)) (add_nonneg (hp j) (norm_nonneg (b j)))), ?_⟩
  intro v hv
  have col (j : κ) : ForcingJet N v O O (fun z ↦ U z (b j)) (p j + ‖b j‖) := by
    have hconst : ForcingJet N v O O (fun _ : E n ↦ b j) ‖b j‖ := ForcingJet.const (b j)
    apply ForcingJet.congr ho inside
      (ForcingJet.sub ho inside (cols j v hv) hconst)
    intro z _
    change U z (b j) = (U z (b j) + b j) - b j
    simp
  let part (j : κ) (z : X) := L j (U z (b j))
  have paid (j : κ) : ForcingJet N v O O (part j) (q j) := by
    exact (ForcingJet.linear ho inside (L j) (col j)).increase
      (mul_le_mul_of_nonneg_right (hL j) (add_nonneg (hp j) (norm_nonneg _)))
  have joined := ForcingJet.sum ho inside Finset.univ part q (fun j _ ↦ paid j)
  apply ForcingJet.congr ho inside joined
  intro z _
  apply ContinuousLinearMap.ext
  intro H
  change U z H = (ContinuousLinearMap.apply ℝ W H) (∑ j, part j z)
  rw [map_sum]
  change U z H = ∑ j, b.repr H j • U z (b j)
  simpa only [map_sum, map_smul] using (congrArg (U z) (b.sum_repr H)).symm

/-- One offset test and finitely many fixed basis tests purchase the actual
geometry before every later target tensor, amplitude and observation width. -/
theorem SpatialGaussianFamily.exists_zeroMean_geometry_prices_of_finite_tests
    (G : SpatialGaussianFamily A I)
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    {κ : Type*} [Fintype κ] (b : Module.Basis κ ℝ (StrongDual ℝ S))
    (offsetData : ∀ a : I, G.Coefficients a
      (fun z ↦ (A z).selected 0 1 (0 : StrongDual ℝ S)))
    (basisData : ∀ j : κ, ∀ a : I, G.Coefficients a
      (fun z ↦ (A z).selected 1 0 (b j)))
    (N : ℕ) :
    ∃ C₀ Cᵤ : ℝ, 0 ≤ C₀ ∧ 0 ≤ Cᵤ ∧
      ∀ v : Pos, (v : ℝ) ≤ 1 →
        ForcingJet N v «D».domain «D».domain («D».zeroMeanOffset A) C₀ ∧
        ForcingJet N v «D».domain «D».domain («D».zeroMeanResponse A) Cᵤ := by
  classical
  let U := «D».zeroMeanResponse A

  obtain ⟨C₀, hC₀, off⟩ := G.exists_zero_leading_forcingJet pol
    (fun z ↦ (A z).selected 0 1 (0 : StrongDual ℝ S)) offsetData N
    («D».zeroMeanOffset A) (by
      intro z hz
      rw [NormalMeanChart.zeroMeanOffset, dif_pos hz])
  let lead (j : κ) (z : X) := U z (b j) + b j
  have getColumn (j : κ) : ∃ p : ℝ, 0 ≤ p ∧ ∀ v : Pos, (v : ℝ) ≤ 1 →
      ForcingJet N v «D».domain «D».domain (lead j) p := by
    apply G.exists_zero_leading_forcingJet pol (fun z ↦ (A z).selected 1 0 (b j))
      (basisData j) N (lead j)
    intro z hz
    change «D».zeroMeanResponse A z (b j) + b j = _
    rw [NormalMeanChart.zeroMeanResponse, dif_pos hz]
    change (A ⟨z,hz⟩).leading ((A ⟨z,hz⟩).selected 1 0 (b j)) - b j + b j = _
    exact sub_add_cancel _ _
  choose p hp cols using getColumn
  obtain ⟨Cᵤ,hCᵤ,hjet⟩ := mtj_basis_response (W := StrongDual ℝ S) (N := N) b «D».openDomain U p hp cols
  exact ⟨C₀, Cᵤ, hC₀, hCᵤ, fun v hv ↦ ⟨off v hv, hjet v hv⟩⟩

end FiniteTestGeometry

/-- The actual physical smoothed tensor, on its original normal-grid observation set. -/
theorem physicalMixedSite_demand_forcingJet_on_normalGrid
    {n k : ℕ} {M «ι» κ : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [CompactSpace M]
    [Fintype «ι»] [DecidableEq «ι»]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (A : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry A)
    (c : «ι» → E n) (s : {x : ℝ // 0 < x}) (hs : (s : ℝ) ≤ 1)
    (B : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (Fstar : M → E (criticalDim n))
    (hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (r m depth : ℕ) (fine : ℝ) (hFine : 0 ≤ fine)
    (smallFine : 2 * fine ≤ blockExponent r / 4096)
    (p : PhysicalIterationState (n := n) (M := M))
    (R α ρ : ℝ) (exponent : (B r).ε = blockExponent r / 2048)
    (standard : PhysicalIterationStandard A c s hs B g Fstar ((s : ℝ) * μ) r p)
    (source : PhysicalCorrectionOrderAt A c s B g Fstar μ R α ρ r
      (quarticFeedbackOrder m depth) p)
    (phase : «ι» → κ → E n → ℝ) (wavelength : «ι» → κ → ℝ)
    (l : Fin 2) (i : «ι») (o : «ι» → E n) (gridWidth : {x : ℝ // 0 < x})
    (cell : Fin n → ℤ) (Fchart : M → E (criticalDim n)) (slope : ℝ) :
    let site := physicalMixedSite A win c s hs (B r) g Fstar hF μ hμ hμ₁ r
      fine hFine smallFine p phase wavelength
    let v : {x : ℝ // 0 < x} :=
      ⟨Real.sqrt (p.amplitude ^ blockExponent r),
        Real.sqrt_pos.2 (Real.rpow_pos_of_pos p.positive _)⟩
    ∀ «D» : NormalMeanChart S k Fchart (site.chart i) slope,
      ForcingJet (quarticFeedbackBase m depth l.castSucc + 3) v «D».domain
        («D».domain ∩ physicalGridSourceBody A c s o gridWidth i cell)
        (chartTensorField (site.chart i) site.demand.val)
        (exitGainPrice (n := n) (B r) (quarticFeedbackOrder m depth) ρ) := by
  classical
  intro site v «D»
  let atlas := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let w := p.width * p.amplitude ^ (B r).ε
  let σ := (s : ℝ) * μ
  let Fn := installedPosition Fstar p.position σ
  let Din := originalTransferDemand g Fn σ p.amplitude
  let Q := smoothedCorrectionPair (B r).grade w atlas.part atlas.chart atlas.cutoff p.position Din
  have current : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ Fn :=
    hF.add (contMDiff_const_rescale p.position p.smooth σ)
  have inputRegular := incoming_tensor_total_contMDiff g Fn current p.positive.ne' Din
    (originalTransferDemand_spec g Fn σ p.amplitude p.positive)
  have outputRegular := (smoothedCorrectionPair_spec (B r).grade w atlas.part atlas.chart
    atlas.maximal atlas.subordinate atlas.cutoff (fun a ↦ (atlas.regular a).1)
    (fun a ↦ (atlas.regular a).2.1) (fun a ↦ (atlas.regular a).2.2)
    p.position p.smooth Din inputRegular).2.2.2
  have whole := chartTensorField_contDiffOn (atlas.chart i) (atlas.maximal i) Q.2.val outputRegular
  have smooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) site.demand.val) «D».domain :=
    whole.mono «D».inside
  have nonneg : 0 ≤ exitGainPrice (n := n) (B r) (quarticFeedbackOrder m depth) ρ :=
    pairGainBudget_nonneg n (B r).grade (quarticFeedbackOrder m depth) (B r).overlap
      (B r).partitionPrice (B r).transitionPrice 1 ρ
  have expo : p.incomingExponent + (B r).ε ≤ blockExponent r * (1 / 2 : ℝ) := by
    linarith only [standard.feedback_margin exponent, physicalFeedbackMargin_pos r]
  have fit : (v : ℝ) ≤ w := by
    change Real.sqrt (p.amplitude ^ blockExponent r) ≤
      p.amplitude ^ p.incomingExponent * p.amplitude ^ (B r).ε
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul p.positive.le, ← Real.rpow_add p.positive]
    exact Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le expo
  refine ⟨smooth, smooth.of_le (by simp), nonneg, ?_⟩
  intro j hj z hz
  have seen := (physicalGridSourceBody_spec A c s o gridWidth i cell hs).2.1 hz.2
  have last := (quarticFeedback_pass_orders m depth l.castSucc (Fin.last depth)).2
  have order : j ≤ integerReturnGrade (quarticFeedbackBase m depth l.castSucc) depth
      (Fin.last depth) + 1 := by
    rw [last]
    exact hj
  have raw := (PhysicalCorrectionOrderAt.quartic_feedback_rows hs source l.castSucc i z seen
    (Fin.last depth)).2.2 j order
  change w ^ j * ‖iteratedFDeriv ℝ j (fun y ↦ chartComparisonDemand p.amplitude
    (atlas.chart i) Q.2 y) z‖ ≤
    p.amplitude * exitGainPrice (n := n) (B r) (quarticFeedbackOrder m depth) ρ at raw
  have regular := whole.contDiffAt ((atlas.chart i).open_target.mem_nhds («D».inside hz.1))
  rw [chartComparisonDemand_jet_norm p.amplitude p.positive.le Q.2 (atlas.chart i) z j
    (regular.of_le (by simp))] at raw
  have atWidth : w ^ j * ‖iteratedFDeriv ℝ j (chartTensorField (atlas.chart i) Q.2.val) z‖ ≤
      exitGainPrice (n := n) (B r) (quarticFeedbackOrder m depth) ρ := by
    by_contra! bad
    have strict := mul_lt_mul_of_pos_left bad p.positive
    rw [mul_left_comm p.amplitude (w ^ j) _] at strict
    exact (not_lt_of_ge raw) strict
  change (v : ℝ) ^ j * ‖iteratedFDeriv ℝ j (chartTensorField (atlas.chart i) Q.2.val) z‖ ≤ _
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le fit j)
    (norm_nonneg _)).trans atWidth

/-- The same physical menu intensity in any continuous linear kernel coordinates. -/
theorem PhysicalMeanMenu.intensity_eq_in_coordinates
    {n k : ℕ} {M Ω : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [MeasurableSpace Ω]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {«D» : NormalMeanChart S k F e σ} {z : E n} {hz : z ∈ «D».domain}
    (P₀ : PhysicalMeanMenu «D» z hz Ω) (sign : P₀.Signed)
    {d l : ℕ} (slot : Fin l ≃ Fin P₀.count)
    (coords : («D».row z).ker ≃L[ℝ] E d)
    (base mask : ℝ) (target : StrongDual ℝ S) (u : Fin l) :
    let V := fun j : Fin l ↦ coords («D».projectMean z hz (P₀.column (slot j)))
    let y := coords («D».projectMean z hz target)
    P₀.intensity base mask target (slot u) =
      base * Real.exp (inner ℝ (V u) (matrixExponentialMomentInverse V 0)) +
      mask^2 * inner ℝ (V u) ((matrixExponentialHessian V 0).inverse y) := by
  classical
  intro V y
  let T : E P₀.dim ≃L[ℝ] E d := P₀.coordinates.symm.trans coords
  let adj : E d →L[ℝ] E P₀.dim := T.toContinuousLinearMap.adjoint
  let y₀ := P₀.coordinates («D».projectMean z hz target)
  letI : Nonempty (Fin l) := ⟨u⟩
  letI : Nonempty (Fin P₀.count) := ⟨slot u⟩
  have moved (q : («D».row z).ker) : T (P₀.coordinates q) = coords q := by
    change coords (P₀.coordinates.symm (P₀.coordinates q)) = coords q
    rw [P₀.coordinates.symm_apply_apply]
  have col (j : Fin l) : T (P₀.vector (slot j)) = V j :=
    moved («D».projectMean z hz (P₀.column (slot j)))
  have targ : T y₀ = y := moved («D».projectMean z hz target)
  have pair (j : Fin l) (x : E d) :
      inner ℝ (P₀.vector (slot j)) (adj x) = inner ℝ (V j) x := by
    calc
      _ = inner ℝ (T (P₀.vector (slot j))) x :=
        ContinuousLinearMap.adjoint_inner_right T.toContinuousLinearMap _ _
      _ = _ := by rw [col j]
  have signedV : ∀ x : E d, x ≠ 0 → ∃ j : Fin l, 0 < inner ℝ (V j) x := by
    intro x hx
    have ha : adj x ≠ 0 := by
      intro hzero
      apply hx
      have hh := T.toContinuousLinearMap.adjoint_inner_right (T.symm x) x
      change inner ℝ (T.symm x) (adj x) = inner ℝ (T (T.symm x)) x at hh
      rw [hzero, inner_zero_right, T.apply_symm_apply] at hh
      exact (inner_self_eq_zero (𝕜 := ℝ)).mp hh.symm
    obtain ⟨i, hi⟩ := sign (adj x) ha
    refine ⟨slot.symm i, ?_⟩
    rw [← pair (slot.symm i) x, slot.apply_symm_apply]
    exact hi
  have pushMoment (x : E d) : matrixExponentialMoment V x =
      T (matrixExponentialMoment P₀.vector (adj x)) := by
    let term (i : Fin P₀.count) : E P₀.dim :=
      Real.exp (inner ℝ (P₀.vector i) (adj x)) • P₀.vector i
    change (∑ j, Real.exp (inner ℝ (V j) x) • V j) = T (∑ i, term i)
    rw [← slot.sum_comp term, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change Real.exp (inner ℝ (V j) x) • V j =
      T (Real.exp (inner ℝ (P₀.vector (slot j)) (adj x)) • P₀.vector (slot j))
    rw [map_smul, pair j x, col j]
  have rootSame : adj (matrixExponentialMomentInverse V 0) =
      matrixExponentialMomentInverse P₀.vector 0 := by
    apply matrixExponentialMoment_injective P₀.vector sign
    apply T.injective
    calc
      _ = matrixExponentialMoment V (matrixExponentialMomentInverse V 0) :=
        (pushMoment _).symm
      _ = 0 := matrixExponentialMomentInverse_moment V signedV 0
      _ = _ := by rw [matrixExponentialMomentInverse_moment P₀.vector sign 0, map_zero]
  have gramMap (x : E d) :
      T (matrixExponentialHessian P₀.vector 0 (adj x)) = matrixExponentialHessian V 0 x := by
    have oldGram (w : E P₀.dim) : matrixExponentialHessian P₀.vector 0 w =
        ∑ i : Fin P₀.count, inner ℝ (P₀.vector i) w • P₀.vector i := by
      simp [matrixExponentialHessian, ContinuousLinearMap.sum_apply, InnerProductSpace.rankOne_apply]
    have newGram (w : E d) : matrixExponentialHessian V 0 w =
        ∑ j : Fin l, inner ℝ (V j) w • V j := by
      simp [matrixExponentialHessian, ContinuousLinearMap.sum_apply, InnerProductSpace.rankOne_apply]
    rw [oldGram, map_sum, newGram]
    calc
      _ = ∑ j : Fin l, T (inner ℝ (P₀.vector (slot j)) (adj x) • P₀.vector (slot j)) :=
        (slot.sum_comp (fun i : Fin P₀.count ↦ T (inner ℝ (P₀.vector i) (adj x) • P₀.vector i))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul, pair j x, col j]
  have gramSame : adj ((matrixExponentialHessian V 0).inverse y) =
      (matrixExponentialHessian P₀.vector 0).inverse y₀ := by
    symm
    apply (matrixExponentialHessian_isInvertible P₀.vector sign 0).inverse_apply_eq.mpr
    apply T.injective
    rw [targ, gramMap, (matrixExponentialHessian_isInvertible V signedV 0).self_apply_inverse y]
  change base * Real.exp (inner ℝ (P₀.vector (slot u)) (matrixExponentialMomentInverse P₀.vector 0)) +
    mask^2 * inner ℝ (P₀.vector (slot u)) ((matrixExponentialHessian P₀.vector 0).inverse y₀) = _
  rw [← rootSame, ← gramSame, pair u (matrixExponentialMomentInverse V 0),
    pair u ((matrixExponentialHessian V 0).inverse y)]

section OriginalAngularLaws
open scoped NNReal ENNReal

private theorem compactMaterialHaar_pi_map_label {I : Type*} [Fintype I] [DecidableEq I]
    (Z : I → Type*) [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    [∀ i, FiniteDimensional ℝ (Z i)] [∀ i, MeasurableSpace (Z i)] [∀ i, BorelSpace (Z i)]
    (μ : (i : I) → Measure (Z i)) [∀ i, (μ i).IsAddHaarMeasure]
    (K : (i : I) → Set (Z i)) (hK : ∀ i, IsCompact (K i)) (j : I) :
    let B : Set ((i : I) → Z i) := Set.univ.pi K
    let p : B → K j := fun x => ⟨x.val j, x.property j (Set.mem_univ j)⟩
    (compactMaterialHaar B (Measure.pi μ)).map p =
      (∏ i ∈ Finset.univ.erase j, μ i (K i)) • compactMaterialHaar (K j) (μ j) := by
  intro B p
  let m : ℝ≥0∞ := ∏ i ∈ Finset.univ.erase j, μ i (K i)
  have hB : IsCompact B := isCompact_univ_pi hK
  have hb : Measurable ((↑) : B → ((i : I) → Z i)) := measurable_subtype_coe
  have hj : Measurable ((↑) : K j → Z j) := measurable_subtype_coe
  have hp : Measurable p := ((measurable_pi_apply j).comp hb).subtype_mk
  have comm : ((↑) : K j → Z j) ∘ p = Function.eval j ∘ ((↑) : B → ((i : I) → Z i)) := rfl
  apply (MeasurableEmbedding.subtype_coe (hK j).measurableSet).map_injective
  calc
    (((compactMaterialHaar B (Measure.pi μ)).map p).map ((↑) : K j → Z j)) =
        (compactMaterialHaar B (Measure.pi μ)).map (((↑) : K j → Z j) ∘ p) :=
      Measure.map_map hj hp
    _ = ((compactMaterialHaar B (Measure.pi μ)).map ((↑) : B → ((i : I) → Z i))).map
          (Function.eval j) := by
      rw [comm]
      exact (Measure.map_map (measurable_pi_apply j) hb).symm
    _ = ((Measure.pi μ).restrict B).map (Function.eval j) := by
      rw [(compactMaterialHaar_spec B (Measure.pi μ) hB).2]
    _ = (Measure.pi (fun i => (μ i).restrict (K i))).map (Function.eval j) := by
      rw [show (Measure.pi μ).restrict B = Measure.pi (fun i => (μ i).restrict (K i)) from
        Measure.restrict_pi_pi μ K]
    _ = m • (μ j).restrict (K j) := by
      simpa only [m, Measure.restrict_apply_univ] using
        (Measure.pi_map_eval (fun i => (μ i).restrict (K i)) j)
    _ = (m • compactMaterialHaar (K j) (μ j)).map ((↑) : K j → Z j) := by
      rw [Measure.map_smul m hj.aemeasurable, (compactMaterialHaar_spec (K j) (μ j) (hK j)).2]

private theorem compactMaterialHaar_otherMass_facts {I : Type*} [Fintype I] [DecidableEq I]
    (Z : I → Type*) [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    [∀ i, FiniteDimensional ℝ (Z i)] [∀ i, MeasurableSpace (Z i)] [∀ i, BorelSpace (Z i)]
    (μ : (i : I) → Measure (Z i)) [∀ i, (μ i).IsAddHaarMeasure]
    (K : (i : I) → Set (Z i)) (hK : ∀ i, IsCompact (K i))
    (positive : ∀ i, 0 < μ i (K i)) (j : I) :
    let t : ℝ≥0 := ∏ i ∈ Finset.univ.erase j, (μ i (K i)).toNNReal
    let m : ℝ≥0∞ := ∏ i ∈ Finset.univ.erase j, μ i (K i)
    (↑t : ℝ≥0∞) = m ∧ 0 < t ∧ m ≠ 0 ∧ m ≠ ⊤ := by
  intro t m
  have hmt : m ≠ ⊤ := ENNReal.prod_ne_top (fun i _ => (hK i).measure_ne_top)
  have hmp : 0 < m := CanonicallyOrderedAdd.prod_pos.mpr (fun i _ => positive i)
  have ht : m.toNNReal = t := ENNReal.toNNReal_prod (Finset.univ.erase j) (fun i => μ i (K i))
  refine ⟨?_, ?_, hmp.ne', hmt⟩
  · rw [← ht, ENNReal.coe_toNNReal hmt]
  · rw [← ht]
    exact ENNReal.toNNReal_pos hmp.ne' hmt

section OriginalAngularProduct
open scoped NNReal ENNReal Classical

variable {n k : ℕ} {M : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}

/-- Coordinate pullback of each original angular law and its full physical column. -/
theorem NormalMeanChart.originalAngularProduct_columns
    («D» : NormalMeanChart S k F e σ) (z : E n) {«ι» : Type*} [Fintype «ι»]
    (Z : «ι» → Type*) [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)]
    [∀ j, FiniteDimensional ℝ (Z j)] [∀ j, MeasurableSpace (Z j)] [∀ j, BorelSpace (Z j)]
    (μ : ∀ j, Measure (Z j)) [∀ j, (μ j).IsAddHaarMeasure]
    (K : ∀ j, Set (Z j)) (compact : ∀ j, IsCompact (K j))
    (positive : ∀ j, 0 < μ j (K j))
    (w : ∀ j, K j → ℝ≥0) (cw : ∀ j, Continuous (w j))
    (mark : ∀ j, K j → MeanAngularMark n) :
    let rect : Set (∀ j, Z j) := Set.univ.pi K
    let proj : ∀ j, rect → K j := fun j θ ↦ ⟨θ.1 j, θ.2 j (Set.mem_univ j)⟩
    let β := compactMaterialHaar rect (Measure.pi μ)
    let otherMass : «ι» → ℝ≥0 := fun j ↦ ∏ i ∈ Finset.univ.erase j, (μ i (K i)).toNNReal
    let ν : ∀ j, Measure (K j) := fun j ↦ (compactMaterialHaar (K j) (μ j)).withDensity
      (fun θ ↦ (w j θ : ℝ≥0∞))
    let common : «ι» → Measure rect := fun j ↦ β.withDensity
      (fun θ ↦ ((w j (proj j θ) / otherMass j : ℝ≥0) : ℝ≥0∞))
    (∀ j, Integrable (fun θ ↦ «D».primaryIntegrand z (mark j θ)) (ν j)) →
      ∀ j, (common j).map (proj j) = ν j ∧
        Integrable (fun θ ↦ «D».primaryIntegrand z (mark j (proj j θ))) (common j) ∧
        «D».primaryColumn z (common j) (mark j ∘ proj j) = «D».primaryColumn z (ν j) (mark j) := by
  classical
  intro rect proj β otherMass ν common paid j
  let m : ℝ≥0∞ := ∏ i ∈ Finset.univ.erase j, μ i (K i)
  let base := compactMaterialHaar (K j) (μ j)
  have marginal : β.map (proj j) = m • base :=
    compactMaterialHaar_pi_map_label Z μ K compact j
  obtain ⟨hcoe, hpos, hm0, hmt⟩ :=
    compactMaterialHaar_otherMass_facts Z μ K compact positive j
  change (↑(otherMass j) : ℝ≥0∞) = m at hcoe
  change 0 < otherMass j at hpos
  change m ≠ 0 at hm0
  change m ≠ ⊤ at hmt
  have hproj : Measurable (proj j) :=
    ((measurable_pi_apply j).comp measurable_subtype_coe).subtype_mk
      (h := fun θ : rect ↦ θ.2 j (Set.mem_univ j))
  let raw : K j → ℝ≥0∞ := fun θ ↦ (w j θ : ℝ≥0∞)
  have hraw : Measurable raw := measurable_coe_nnreal_ennreal.comp (cw j).measurable
  let adjusted : K j → ℝ≥0∞ := fun θ ↦ ((w j θ / otherMass j : ℝ≥0) : ℝ≥0∞)
  have hscale : adjusted = m⁻¹ • raw := by
    funext θ
    change ((w j θ / otherMass j : ℝ≥0) : ℝ≥0∞) = m⁻¹ * (w j θ : ℝ≥0∞)
    rw [ENNReal.coe_div hpos.ne', hcoe, div_eq_mul_inv, mul_comm]
  have hadj : Measurable adjusted := by
    rw [hscale]
    change Measurable (fun θ ↦ m⁻¹ * raw θ)
    exact measurable_const.mul hraw
  have returned : (common j).map (proj j) = ν j := by
    calc
      _ = (β.map (proj j)).withDensity adjusted := by
        refine Measure.ext fun s hs ↦ ?_
        change ((β.withDensity (fun θ ↦ adjusted (proj j θ))).map (proj j)) s = _
        rw [Measure.map_apply hproj hs, withDensity_apply _ (hproj hs),
          withDensity_apply _ hs, setLIntegral_map hs hadj hproj]
      _ = (m • base).withDensity adjusted := by rw [marginal]
      _ = ν j := by
        change (m • base).withDensity adjusted = base.withDensity raw
        rw [withDensity_smul_measure, hscale, withDensity_smul _ hraw,
          smul_smul, ENNReal.mul_inv_cancel hm0 hmt, one_smul]
  let f : K j → StrongDual ℝ S := fun θ ↦ «D».primaryIntegrand z (mark j θ)
  have hf : Integrable f ((common j).map (proj j)) := by
    rw [returned]
    exact paid j
  refine ⟨returned,
    (integrable_map_measure hf.aestronglyMeasurable hproj.aemeasurable).mp hf, ?_⟩
  change (∫ θ, f (proj j θ) ∂(common j)) = ∫ θ, f θ ∂(ν j)
  calc
    _ = ∫ θ, f θ ∂((common j).map (proj j)) :=
      (integral_map hproj.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by rw [returned]


end OriginalAngularProduct

end OriginalAngularLaws

section KernelMetricReadings

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {F F' : M → E (criticalDim n)} {e e' : OpenPartialHomeomorph M (E n)} {σ σ' : ℝ}
  («D» : NormalMeanChart S k F e σ) {z : E n}

/-- The projected physical covector represents its restriction in the metric on the row kernel. -/
theorem NormalMeanChart.projectMean_pair_kernel (hz : z ∈ «D».domain) (H : StrongDual ℝ S)
    (q : («D».row z).ker) : «D».metric z («D».projectMean z hz H : S) (q : S) = H (q : S) := by
  have orth := metricKernelProjection_orthogonal («D».metric z) («D».row z)
    ((«D».metric z).symm H) (q : S) q.property
  change «D».metric z ((«D».metric z).symm H - («D».projectMean z hz H : S)) (q : S) = 0 at orth
  rw [map_sub, _root_.sub_apply, ContinuousLinearEquiv.apply_symm_apply] at orth
  exact (sub_eq_zero.mp orth).symm

private theorem kernel_vector_eq_of_metric_pairs (hz : z ∈ «D».domain) {u v : («D».row z).ker}
    (pairs : ∀ q : («D».row z).ker, «D».metric z (u : S) (q : S) = «D».metric z (v : S) (q : S)) : u = v := by
  apply Subtype.ext
  by_contra distinct
  have pos := «D».positive z hz ((u : S) - (v : S)) (sub_ne_zero.mpr distinct)
  have test := pairs (u-v)
  change «D».metric z (u : S) ((u : S)-(v : S)) = «D».metric z (v : S) ((u : S)-(v : S)) at test
  rw [(«D».metric z).map_sub (u : S) (v : S), _root_.sub_apply, test, sub_self] at pos
  exact (lt_irrefl _ pos)

/-- A change of positive metric on a fixed kernel changes its Riesz representative.
One new coordinate map gives the old reading for every physical covector. -/
theorem NormalMeanChart.exists_projectMean_coordinates_of_same_kernel
    (D' : NormalMeanChart S k F' e' σ') (hz : z ∈ «D».domain) (hz' : z ∈ D'.domain)
    (kernel : (D'.row z).ker = («D».row z).ker) {d : ℕ}
    (coordinates : («D».row z).ker ≃L[ℝ] E d) :
    ∃ coordinates' : (D'.row z).ker ≃L[ℝ] E d, ∀ H : StrongDual ℝ S,
      coordinates' (D'.projectMean z hz' H) = coordinates («D».projectMean z hz H) := by
  let toOld := («D».projectMean z hz).comp ((D'.metric z).toLinearMap.comp (D'.row z).ker.subtype)
  let toNew := (D'.projectMean z hz').comp ((«D».metric z).toLinearMap.comp («D».row z).ker.subtype)
  let changeMetric : (D'.row z).ker ≃ₗ[ℝ] («D».row z).ker := {
    toFun := toOld
    invFun := toNew
    map_add' := toOld.map_add
    map_smul' := toOld.map_smul
    left_inv := by
      intro u
      apply kernel_vector_eq_of_metric_pairs D' hz'
      intro q
      change D'.metric z (D'.projectMean z hz' («D».metric z (toOld u : S)) : S) (q : S) = _
      rw [D'.projectMean_pair_kernel hz']
      exact «D».projectMean_pair_kernel hz (D'.metric z (u : S)) ⟨q, kernel.le q.property⟩
    right_inv := by
      intro u
      apply kernel_vector_eq_of_metric_pairs «D» hz
      intro q
      change «D».metric z («D».projectMean z hz (D'.metric z (toNew u : S)) : S) (q : S) = _
      rw [«D».projectMean_pair_kernel hz]
      exact D'.projectMean_pair_kernel hz' («D».metric z (u : S)) ⟨q, kernel.ge q.property⟩ }
  refine ⟨changeMetric.toContinuousLinearEquiv.trans coordinates, ?_⟩
  intro H
  change coordinates (toOld (D'.projectMean z hz' H)) = coordinates («D».projectMean z hz H)
  apply congrArg coordinates
  apply kernel_vector_eq_of_metric_pairs «D» hz
  intro q
  change «D».metric z («D».projectMean z hz (D'.metric z (D'.projectMean z hz' H : S)) : S) (q : S) = _
  rw [«D».projectMean_pair_kernel hz, «D».projectMean_pair_kernel hz]
  exact D'.projectMean_pair_kernel hz' H ⟨q, kernel.ge q.property⟩

end KernelMetricReadings

section GroundMetricReadings

open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04

variable {n k : ℕ} {M : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F F' : M → E (criticalDim n)} {e e' : OpenPartialHomeomorph M (E n)} {σ σ' : ℝ}
  («D» : NormalMeanChart S k F e σ) (D' : NormalMeanChart S k F' e' σ')
  {z : E n} (hz : z ∈ «D».domain) (hz' : z ∈ D'.domain)
  (stress : D'.stress = «D».stress) (row : D'.row z = «D».row z) (frame : D'.frame z = «D».frame z)

include hz hz' stress row frame in
/-- Both original ground vectors, their physical mark and the full unprojected integrand
are preserved by a change of stress metric at this row. -/
theorem NormalMeanChart.ground_mark_eq_of_same_row
    (ξ : StrongDual ℝ (E n)) (polar : Fin 2 → StrongDual ℝ (E n)) (mass : ℝ)
    (null : ∀ t, polar t ∈ (normedMixedStressPencil «D».stress («D».row z) ξ).ker) :
    (∀ t, D'.groundVector z ξ (polar t) = «D».groundVector z ξ (polar t)) ∧
    D'.complexColumnMark z ξ (polar 0) (polar 1) mass = «D».complexColumnMark z ξ (polar 0) (polar 1) mass ∧
    D'.primaryIntegrand z («D».complexColumnMark z ξ (polar 0) (polar 1) mass) =
      «D».primaryIntegrand z («D».complexColumnMark z ξ (polar 0) (polar 1) mass) := by
  have vectors (t : Fin 2) : D'.groundVector z ξ (polar t) = «D».groundVector z ξ (polar t) := by
    have pencil : mixedStressPencil «D».stress («D».row z) ξ (polar t) = 0 :=
      (mem_mixedStressPencil_ker_iff _ _ _ _).mpr ((mem_normedMixedStressPencil_ker_iff _ _ _ _).mp (null t))
    have coeff := native_ground_row_metric «D».stress («D».row z) («D».onto z hz)
      (D'.metric z) («D».metric z) (D'.positive z hz') («D».positive z hz) ξ (polar t) pencil
    simp only [NormalMeanChart.groundVector, NormalMeanChart.primaryVector, stress, row, frame, coeff]
  have energy : D'.groundEnergy z ξ (polar 0) (polar 1) = «D».groundEnergy z ξ (polar 0) (polar 1) := by
    simp only [NormalMeanChart.groundEnergy, vectors]
  have sameMark : D'.complexColumnMark z ξ (polar 0) (polar 1) mass =
      «D».complexColumnMark z ξ (polar 0) (polar 1) mass := by
    simp only [NormalMeanChart.complexColumnMark, NormalMeanChart.columnPolarization, energy, vectors]
  refine ⟨vectors, sameMark, ?_⟩
  calc
    D'.primaryIntegrand z («D».complexColumnMark z ξ (polar 0) (polar 1) mass) =
        D'.primaryIntegrand z (D'.complexColumnMark z ξ (polar 0) (polar 1) mass) :=
      congrArg (D'.primaryIntegrand z) sameMark.symm
    _ = _ := by rw [D'.complexColumnMark_value, «D».complexColumnMark_value, stress, energy]

end GroundMetricReadings

open CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 in
/-- At the same physical row and strength-bearing frame, the actual null polarizations
retain every original angular column under a change of stress metric. The coordinate
map reads all covectors in the elected template coordinates. -/
theorem NormalMeanChart.exists_ground_column_template_readings
    {n k d : ℕ} {M A : Type*} {S : Type} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F F' : M → E (criticalDim n)} {e e' : OpenPartialHomeomorph M (E n)} {σ σ' : ℝ}
    («D» : NormalMeanChart S k F e σ) (D' : NormalMeanChart S k F' e' σ')
    {z : E n} (hz : z ∈ «D».domain) (hz' : z ∈ D'.domain)
    (stress : D'.stress = «D».stress) (row : D'.row z = «D».row z) (frame : D'.frame z = «D».frame z)
    (coordinates : («D».row z).ker ≃L[ℝ] E d)
    (Θ : A → Type*) [∀ a, MeasurableSpace (Θ a)] (law : ∀ a, Measure (Θ a))
    (ξ : ∀ a, Θ a → StrongDual ℝ (E n)) (polar : ∀ a, Θ a → Fin 2 → StrongDual ℝ (E n))
    (mass : ∀ a, Θ a → ℝ)
    (null : ∀ a, ∀ᵐ θ ∂law a, ∀ t, polar a θ t ∈ (normedMixedStressPencil «D».stress («D».row z) (ξ a θ)).ker) :
    let mark := fun (a : A) (θ : Θ a) ↦ «D».complexColumnMark z (ξ a θ) (polar a θ 0) (polar a θ 1) (mass a θ)
    ∃ coordinates' : (D'.row z).ker ≃L[ℝ] E d,
      (∀ H : StrongDual ℝ S, coordinates' (D'.projectMean z hz' H) = coordinates («D».projectMean z hz H)) ∧
      ∀ a, D'.primaryColumn z (law a) (mark a) = «D».primaryColumn z (law a) (mark a) := by
  intro mark
  obtain ⟨coordinates', read⟩ := «D».exists_projectMean_coordinates_of_same_kernel D' hz hz'
    (congrArg (fun B : S →L[ℝ] E k ↦ B.ker) row) coordinates
  refine ⟨coordinates', read, ?_⟩
  intro a
  apply integral_congr_ae
  filter_upwards [null a] with θ hθ
  exact («D».ground_mark_eq_of_same_row D' hz hz' stress row frame (ξ a θ) (polar a θ) (mass a θ) hθ).2.2

/-- Intrinsic stress tests for the same physical menu in arbitrary kernel coordinates. -/
theorem PhysicalMeanMenu.signed_iff_kernel_column
    {n k : ℕ} {M Ω : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [MeasurableSpace Ω]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {«D» : NormalMeanChart S k F e σ} {z : E n} {hz : z ∈ «D».domain}
    (P : PhysicalMeanMenu «D» z hz Ω) :
    P.Signed ↔ ∀ τ : («D».row z).ker, τ ≠ 0 → ∃ i : Fin P.count, 0 < P.column i (τ : S) := by
  classical
  let L : E P.dim →L[ℝ] S :=
    («D».row z).ker.subtypeL.comp P.coordinates.symm.toContinuousLinearMap
  let restrictCov : StrongDual ℝ S →L[ℝ] StrongDual ℝ (E P.dim) :=
    (ContinuousLinearMap.compL ℝ (E P.dim) S ℝ).flip L
  let B : E P.dim →L[ℝ] StrongDual ℝ (E P.dim) :=
    (restrictCov.comp ((«D».metric z).toContinuousLinearMap.comp L)).flip
  let A : E P.dim →L[ℝ] E P.dim := InnerProductSpace.continuousLinearMapOfBilin B
  have pair (x y : E P.dim) : inner ℝ x (A y) = «D».metric z (L x) (L y) := by
    calc
      _ = inner ℝ (A y) x := real_inner_comm _ _
      _ = B y x := InnerProductSpace.continuousLinearMapOfBilin_apply B y x
      _ = _ := rfl
  have hL : Function.Injective L := by
    intro x y h
    exact P.coordinates.symm.injective (Subtype.ext h)
  have hn {x : E P.dim} (hx : x ≠ 0) : A x ≠ 0 := by
    intro zero
    have nL : L x ≠ 0 := fun h ↦ hx (hL (h.trans (map_zero L).symm))
    have h := pair x x
    rw [zero, inner_zero_right] at h
    exact (ne_of_gt («D».positive z hz (L x) nL)) h.symm
  have hinj : Function.Injective A := by
    intro x y h
    by_contra hxy
    exact hn (sub_ne_zero.mpr hxy) (by rw [map_sub, h, sub_self])
  have onto : Function.Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hinj
  have pull (τ : («D».row z).ker) : L (P.coordinates τ) = (τ : S) := by
    change ((P.coordinates.symm (P.coordinates τ) : («D».row z).ker) : S) = (τ : S)
    rw [P.coordinates.symm_apply_apply]
  have read (i : Fin P.count) (y : E P.dim) :
      inner ℝ (P.vector i) (A y) = P.column i (L y) := by
    rw [pair, show L (P.vector i) = («D».projectMean z hz (P.column i) : S) from pull _]
    exact «D».projectMean_pair_kernel hz (P.column i) (P.coordinates.symm y)
  constructor
  · intro signed τ hτ
    have hu : P.coordinates τ ≠ 0 := fun h ↦
      hτ (P.coordinates.injective (h.trans (map_zero P.coordinates).symm))
    obtain ⟨i, hi⟩ := signed (A (P.coordinates τ)) (hn hu)
    exact ⟨i, by simpa only [read, pull] using hi⟩
  · intro signed u hu
    obtain ⟨y, hy⟩ := onto u
    have hτ : P.coordinates.symm y ≠ 0 := by
      intro h
      have hzero : y = 0 := P.coordinates.symm.injective
        (h.trans (map_zero P.coordinates.symm).symm)
      exact hu (hy.symm.trans (by rw [hzero, map_zero]))
    obtain ⟨i, hi⟩ := signed (P.coordinates.symm y) hτ
    refine ⟨i, ?_⟩
    rw [← hy, read]
    exact hi


open scoped ComplexOrder MatrixOrder in
/-- The positive Gram of the actual full native jet excludes zero physical
energy in the original normal frame. -/
theorem NormalMeanChart.groundEnergy_pos_of_native_gram
    {n k : ℕ} {M : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    («D» : NormalMeanChart S k F e σ) {z : E n} (hz : z ∈ «D».domain)
    (basis : Module.Basis (Fin n) ℝ (E n)) (dC : E n →L[ℝ] S →L[ℝ] E k)
    (ξ : StrongDual ℝ (E n)) (right : Fin 2 → StrongDual ℝ (E n)) (left : Fin 2 → S)
    (gram :
      let T := CriticalEmbedding.SignedPencils.P04.nativePhysicalPair
        «D».stress («D».metric z) basis («D».row z) dC ξ right left
      (CriticalEmbedding.NewBatch06.phaseRowGram T.1 T.2).PosDef) :
    0 < «D».groundEnergy z ξ (right 0) (right 1) := by
  classical
  have frameZero (a : E k) (ha : «D».frame z a = 0) : a = 0 := by
    have rowZero : (InnerProductSpace.toDual ℝ (E k) a).comp («D».row z) = 0 := by
      apply «D».nativeSlotMap_injective
      funext i
      let v := nativeSlotBasis n i.1
      let w := nativeSlotBasis n i.2
      change inner ℝ a («D».row z («D».stress.symm (symmetricSquareProduct (E n) v w))) = 0
      rw [«D».shape z hz v w, real_inner_smul_right, («D».frame z).adjoint_inner_right,
        ha, inner_zero_left, mul_zero]
    obtain ⟨q, hq⟩ := «D».onto z hz a
    have h := congrArg (fun c : StrongDual ℝ S ↦ c q) rowZero
    change inner ℝ a («D».row z q) = 0 at h
    rw [hq] at h
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp h
  by_contra! henergy
  change ‖«D».groundVector z ξ (right 0)‖ ^ 2 + ‖«D».groundVector z ξ (right 1)‖ ^ 2 ≤ 0 at henergy
  have small (i : Fin 2) : ‖«D».groundVector z ξ (right i)‖ ^ 2 ≤ 0 := by
    fin_cases i
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans henergy
    · exact (le_add_of_nonneg_left (sq_nonneg _)).trans henergy
  have groundZero (i : Fin 2) : «D».groundVector z ξ (right i) = 0 := by
    by_contra nz
    exact (not_lt_of_ge (small i)) (pow_pos (norm_pos_iff.mpr nz) 2)
  let coeff (i : Fin 2) : StrongDual ℝ (E k) :=
    metricRowCoefficient («D».metric z) («D».row z) (mixedStressCovector «D».stress ξ (right i))
  have coeffZero (i : Fin 2) : coeff i = 0 := by
    have hground := groundZero i
    change «D».frame z ((InnerProductSpace.toDual ℝ (E k)).symm (coeff i)) = 0 at hground
    apply (InnerProductSpace.toDual ℝ (E k)).symm.injective
    rw [map_zero]
    exact frameZero _ hground
  let tab (i : Fin 2) : Matrix (Fin n) (Fin 2) ℝ :=
    (CriticalEmbedding.SignedPencils.P04.fullShapeJetTable «D».stress («D».metric z)
      basis («D».row z, dC) ξ (right i) left).2
  have tabZero (i : Fin 2) : tab i = 0 := by
    funext a b
    change coeff i (dC (basis a) (left b)) = 0
    exact congrArg (fun c : StrongDual ℝ (E k) ↦ c (dC (basis a) (left b))) (coeffZero i)
  let T := CriticalEmbedding.SignedPencils.P04.nativePhysicalPair «D».stress («D».metric z)
    basis («D».row z) dC ξ right left
  have secondZero : T.2 = 0 := by
    change CriticalEmbedding.NewBatch06.columnsOfRealImag
      (Fintype.linearCombination ℝ tab (Pi.single 0 1))
      (Fintype.linearCombination ℝ tab (Pi.single 1 1)) = 0
    simp only [Fintype.linearCombination_apply_single, one_smul, tabZero] <;> rfl
  have positive : (CriticalEmbedding.NewBatch06.phaseRowGram T.1 T.2).PosDef := gram
  have emptyGram : CriticalEmbedding.NewBatch06.phaseRowGram T.1 T.2 = 0 := by
    rw [secondZero]
    simp [CriticalEmbedding.NewBatch06.phaseRowGram]
  rw [emptyGram] at positive
  exact (lt_irrefl (0 : ℂ)) (positive.diag_pos (i := (0 : Fin 2)))

open scoped ComplexOrder MatrixOrder in
/-- Strict sign of the whole original angular column, with its original
measure and every physical mass factor retained. -/
theorem NormalMeanChart.primaryColumn_pos_of_native_gram
    {n k : ℕ} {M Ω : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [MeasurableSpace Ω]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    («D» : NormalMeanChart S k F e σ) (z : E n) (hz : z ∈ «D».domain)
    (basis : Module.Basis (Fin n) ℝ (E n)) (dC : E n →L[ℝ] S →L[ℝ] E k)
    (ν : Measure Ω) (hν : ν ≠ 0) (ξ : Ω → StrongDual ℝ (E n))
    (right : Ω → Fin 2 → StrongDual ℝ (E n)) (left : Ω → Fin 2 → S)
    (mass : Ω → ℝ) (τ : S)
    (gram : ∀ᵐ θ ∂ν,
      let T := CriticalEmbedding.SignedPencils.P04.nativePhysicalPair
        «D».stress («D».metric z) basis («D».row z) dC (ξ θ) (right θ) (left θ)
      (CriticalEmbedding.NewBatch06.phaseRowGram T.1 T.2).PosDef)
    (mass_pos : ∀ᵐ θ ∂ν, 0 < mass θ)
    (mixed_pos : ∀ᵐ θ ∂ν, 0 < mixedStressCovector «D».stress (ξ θ) (ξ θ) τ)
    (integrable : Integrable (fun θ ↦ «D».primaryIntegrand z
      («D».complexColumnMark z (ξ θ) (right θ 0) (right θ 1) (mass θ))) ν) :
    0 < («D».primaryColumn z ν (fun θ ↦
      «D».complexColumnMark z (ξ θ) (right θ 0) (right θ 1) (mass θ))) τ := by
  let f : Ω → StrongDual ℝ S := fun θ ↦ «D».primaryIntegrand z
    («D».complexColumnMark z (ξ θ) (right θ 0) (right θ 1) (mass θ))
  have hf : Integrable f ν := integrable
  have hfτ : Integrable (fun θ ↦ f θ τ) ν :=
    (ContinuousLinearMap.apply ℝ ℝ τ).integrable_comp hf
  have positive : ∀ᵐ θ ∂ν, 0 < f θ τ := by
    filter_upwards [gram, mass_pos, mixed_pos] with θ hg hm hs
    have he := «D».groundEnergy_pos_of_native_gram hz basis dC (ξ θ) (right θ) (left θ) hg
    change 0 < («D».primaryIntegrand z
      («D».complexColumnMark z (ξ θ) (right θ 0) (right θ 1) (mass θ))) τ
    rw [«D».complexColumnMark_value]
    change 0 < (mass θ * (1 / 2 : ℝ) * «D».groundEnergy z (ξ θ) (right θ 0) (right θ 1)) *
      (mixedStressCovector «D».stress (ξ θ) (ξ θ) τ)
    exact mul_pos (mul_pos (mul_pos hm (by norm_num)) he) hs
  change 0 < (∫ θ, f θ ∂ν) τ
  rw [ContinuousLinearMap.integral_apply hf τ]
  have nonneg : 0 ≤ᵐ[ν] (fun θ ↦ f θ τ) := positive.mono fun _ h ↦ h.le
  apply lt_of_le_of_ne (integral_nonneg_of_ae nonneg)
  intro h
  have hzτ := (integral_eq_zero_iff_of_nonneg_ae nonneg hfτ).mp h.symm
  letI : (ae ν).NeBot := ae_neBot.2 hν
  obtain ⟨θ, hp, heq⟩ := (positive.and hzτ).exists
  exact hp.ne' heq

private theorem exists_injective_original_kernel_tests
    {S : Type} {Θ : Type*} {d : ℕ} [NormedAddCommGroup S] [NormedSpace ℝ S] [Nonempty Θ]
    (K : Submodule ℝ S) (coords : K ≃L[ℝ] E d) (H : Θ → StrongDual ℝ S)
    (rich : ∀ τ : K, τ ≠ 0 → ∃ θ : Θ, 0 < H θ (τ : S)) :
    ∃ (N : ℕ) (_ : 0 < N) (pick : Fin N ↪ Θ),
      ∀ τ : K, τ ≠ 0 → ∃ i : Fin N, 0 < H (pick i) (τ : S) := by
  classical
  let L : E d →L[ℝ] S := K.subtypeL.comp coords.symm.toContinuousLinearMap
  let v : Θ → E d := fun θ ↦ (InnerProductSpace.toDual ℝ (E d)).symm ((H θ).comp L)
  have read (θ : Θ) (u : E d) :
      inner ℝ (v θ) u = H θ (coords.symm u : S) := by
    exact InnerProductSpace.toDual_symm_apply (x := u) (y := (H θ).comp L)
  have sign (u : E d) (hu : u ≠ 0) : ∃ θ : Θ, 0 < inner ℝ (v θ) u := by
    have hτ : coords.symm u ≠ 0 := fun h ↦
      hu (coords.symm.injective (h.trans (map_zero coords.symm).symm))
    obtain ⟨θ, hit⟩ := rich (coords.symm u) hτ
    refine ⟨θ, ?_⟩
    rw [read]
    exact hit
  letI : TopologicalSpace Θ := ⊥
  letI : MeasurableSpace Θ := ⊥
  obtain ⟨m, hm, node, hits⟩ := exists_finite_centered_moment_menu v sign
  let nodes : Finset Θ := Finset.univ.image node
  have mem (i : Fin m) : node i ∈ nodes :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  letI : Nonempty nodes := ⟨⟨node ⟨0, hm⟩, mem ⟨0, hm⟩⟩⟩
  let e : nodes ≃ Fin (Fintype.card nodes) := Fintype.equivFin nodes
  let pick : Fin (Fintype.card nodes) ↪ Θ :=
    ⟨fun i ↦ (e.symm i).val, fun _ _ h ↦ e.symm.injective (Subtype.ext h)⟩
  refine ⟨Fintype.card nodes, Fintype.card_pos, pick, ?_⟩
  intro τ hτ
  have hu : coords τ ≠ 0 := fun h ↦
    hτ (coords.injective (h.trans (map_zero coords).symm))
  obtain ⟨i, hi⟩ := hits (coords τ) hu
  let a : nodes := ⟨node i, mem i⟩
  have picked : pick (e a) = node i := by
    change (e.symm (e a)).val = node i
    rw [e.symm_apply_apply]
  refine ⟨e a, ?_⟩
  rw [picked]
  rw [read, coords.symm_apply_apply] at hi
  exact hi

open scoped NNReal ENNReal Classical in
/-- Choose one finite set of original angular candidates and retain their
original laws, marks and full columns in the same signed product menu. -/
theorem NormalMeanChart.exists_signed_menu_of_original_angular_candidates
    {n k d : ℕ} {M Θ : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] [Nonempty Θ]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    («D» : NormalMeanChart S k F e σ) (z : E n) (hz : z ∈ «D».domain)
    (coords : («D».row z).ker ≃L[ℝ] E d)
    (Z : Θ → Type*) [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    [∀ i, FiniteDimensional ℝ (Z i)] [∀ i, MeasurableSpace (Z i)] [∀ i, BorelSpace (Z i)]
    (μ : ∀ i, Measure (Z i)) [∀ i, (μ i).IsAddHaarMeasure]
    (K : ∀ i, Set (Z i)) (compact : ∀ i, IsCompact (K i)) (positive : ∀ i, 0 < μ i (K i))
    (w : ∀ i, K i → ℝ≥0) (cw : ∀ i, Continuous (w i))
    (P₀ : ∀ i, PhysicalMeanMenu «D» z hz (K i)) (old : ∀ i, Fin (P₀ i).count)
    (law : ∀ i, (P₀ i).law (old i) = (compactMaterialHaar (K i) (μ i)).withDensity
      (fun θ ↦ (w i θ : ℝ≥0∞)))
    (rich : ∀ τ : («D».row z).ker, τ ≠ 0 → ∃ i, 0 < (P₀ i).column (old i) (τ : S)) :
    ∃ (N : ℕ) (_ : 0 < N) (pick : Fin N ↪ Θ),
      let rect : Set ((i : Fin N) → Z (pick i)) := Set.univ.pi (fun i ↦ K (pick i))
      let proj : ∀ i : Fin N, rect → K (pick i) := fun i θ ↦ ⟨θ.1 i, θ.2 i (Set.mem_univ i)⟩
      let β := compactMaterialHaar rect (Measure.pi (fun i ↦ μ (pick i)))
      let otherMass : Fin N → ℝ≥0 := fun i ↦ ∏ a ∈ Finset.univ.erase i, (μ (pick a) (K (pick a))).toNNReal
      ∃ (P : PhysicalMeanMenu «D» z hz rect) (slot : Fin N ≃ Fin P.count),
        P.dim = d ∧ HEq P.coordinates coords ∧ P.Signed ∧ ∀ i,
          P.law (slot i) = β.withDensity (fun θ ↦ ((w (pick i) (proj i θ) / otherMass i : ℝ≥0) : ℝ≥0∞)) ∧
          (P.law (slot i)).map (proj i) = (P₀ (pick i)).law (old (pick i)) ∧
          P.mark (slot i) = (P₀ (pick i)).mark (old (pick i)) ∘ proj i ∧
          P.column (slot i) = (P₀ (pick i)).column (old (pick i)) := by
  classical
  obtain ⟨N, hN, pick, finiteRich⟩ := exists_injective_original_kernel_tests
    («D».row z).ker coords (fun i ↦ (P₀ i).column (old i)) rich
  refine ⟨N, hN, pick, ?_⟩
  intro rect proj β otherMass
  let common : Fin N → Measure rect := fun i ↦ β.withDensity
    (fun θ ↦ ((w (pick i) (proj i θ) / otherMass i : ℝ≥0) : ℝ≥0∞))
  let mark : Fin N → rect → MeanAngularMark n :=
    fun i ↦ (P₀ (pick i)).mark (old (pick i)) ∘ proj i
  let srcMark : ∀ i : Fin N, K (pick i) → MeanAngularMark n :=
    fun i ↦ (P₀ (pick i)).mark (old (pick i))
  let srcLaw : ∀ i : Fin N, Measure (K (pick i)) := fun i ↦
    (compactMaterialHaar (K (pick i)) (μ (pick i))).withDensity
      (fun θ ↦ (w (pick i) θ : ℝ≥0∞))
  have srcEq (i : Fin N) : srcLaw i = (P₀ (pick i)).law (old (pick i)) :=
    (law (pick i)).symm
  have srcPaid (i : Fin N) :
      Integrable (fun θ ↦ «D».primaryIntegrand z (srcMark i θ)) (srcLaw i) := by
    rw [srcEq i]
    exact (P₀ (pick i)).integrable (old (pick i))
  have returned := «D».originalAngularProduct_columns z («ι» := Fin N)
    (fun i ↦ Z (pick i)) (fun i ↦ μ (pick i)) (fun i ↦ K (pick i))
    (fun i ↦ compact (pick i)) (fun i ↦ positive (pick i))
    (fun i ↦ w (pick i)) (fun i ↦ cw (pick i)) srcMark srcPaid
  have hrect : IsCompact rect := isCompact_univ_pi (fun i : Fin N ↦ compact (pick i))
  letI : CompactSpace rect := isCompact_iff_compactSpace.mp hrect
  letI : IsFiniteMeasure β :=
    (compactMaterialHaar_spec rect (Measure.pi (fun i : Fin N ↦ μ (pick i))) hrect).1
  have data (i : Fin N) : IsFiniteMeasure (common i) ∧
      (common i).map (proj i) = (P₀ (pick i)).law (old (pick i)) ∧
      Integrable (fun θ ↦ «D».primaryIntegrand z (mark i θ)) (common i) ∧
      «D».primaryColumn z (common i) (mark i) = (P₀ (pick i)).column (old (pick i)) := by
    have cp : Continuous (proj i) :=
      ((continuous_apply i).comp continuous_subtype_val).subtype_mk
        (fun θ : rect ↦ θ.2 i (Set.mem_univ i))
    have adjusted : Continuous (fun θ : rect ↦ w (pick i) (proj i θ) / otherMass i) := by
      simp only [div_eq_mul_inv]
      exact ((cw (pick i)).comp cp).mul
        (continuous_const : Continuous (fun _ : rect ↦ (otherMass i)⁻¹))
    have hf : IsFiniteMeasure (common i) :=
      compactMaterialHaar_weight_finite β _ adjusted
    let rest (j : Fin N) := Finset.univ.filter (fun t => t ≠ j)
    have canon (dec : DecidableEq (Fin N)) (j : Fin N) :
        @Finset.erase _ dec Finset.univ j = rest j := by
      letI : DecidableEq (Fin N) := dec
      ext t
      simp [rest]
    have bundle : (common i).map (proj i) = srcLaw i ∧
        Integrable (fun θ ↦ «D».primaryIntegrand z (mark i θ)) (common i) ∧
        «D».primaryColumn z (common i) (mark i) = «D».primaryColumn z (srcLaw i) (srcMark i) := by
      simpa only [common, proj, rect, β, otherMass, srcLaw, mark, Function.comp_apply, canon] using returned i
    obtain ⟨marginal, paid, full⟩ := bundle
    refine ⟨hf, marginal.trans (srcEq i), paid, full.trans ?_⟩
    change «D».primaryColumn z (srcLaw i) (srcMark i) =
      «D».primaryColumn z ((P₀ (pick i)).law (old (pick i))) (srcMark i)
    rw [srcEq i]
  let P : PhysicalMeanMenu «D» z hz rect :=
    { count := N
      count_pos := hN
      dim := d
      coordinates := coords
      law := common
      mark := mark
      integrable := fun i ↦ (data i).2.2.1 }
  let slot : Fin N ≃ Fin P.count := Equiv.refl (Fin N)
  have sameColumn (i : Fin N) :
      P.column (slot i) = (P₀ (pick i)).column (old (pick i)) := (data i).2.2.2
  refine ⟨P, slot, rfl, HEq.rfl, ?_, ?_⟩
  · apply P.signed_iff_kernel_column.mpr
    intro τ hτ
    obtain ⟨i, hi⟩ := finiteRich τ hτ
    refine ⟨slot i, ?_⟩
    rw [sameColumn i]
    exact hi
  · intro i
    exact ⟨rfl, (data i).2.1, rfl, sameColumn i⟩

open CriticalEmbedding.SignedPencils.P04 in
/-- Pull the same originally selected material cell along a smooth physical
slice, preserving its whole guard and both frames and Hessian. -/
theorem NormalMeanChart.exists_sliced_markedCellAngularField
    {n k r : ℕ} {M A P K κ : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [Fintype κ] [DecidableEq κ]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    («D» : NormalMeanChart S k F e σ) (basis : Module.Basis (Fin n) ℝ (E n))
    (metric₀ : S ≃L[ℝ] StrongDual ℝ S) (hmetric₀ : ∀ q : S, q ≠ 0 → 0 < metric₀ q q)
    (C₀ : S →L[ℝ] E k) (dC₀ : E n →L[ℝ] S →L[ℝ] E k)
    (s : NativeCubicCenter r «D».stress metric₀ basis C₀ dC₀ P K κ)
    (c : NativeMarkedCell r A P (E n) S (E k) (Fin n))
    (opened : IsOpen c.guard) (smooth : c.smoothOnGuard)
    (O : Set (E n)) (hO : IsOpen O) (inDomain : O ⊆ «D».domain)
    (φ : E n → A) (hφ : ContDiffOn ℝ ∞ φ O) (x₀ : E n) (hx₀ : x₀ ∈ O)
    {μ : Measure (NativeMarkSource r c.d)} {support : Set (NativeMarkSource r c.d)}
    (works : c.works «D».stress metric₀ basis s μ support
      (φ x₀,(«D».row x₀,fderiv ℝ «D».row x₀))) :
    let raw := fun x : E n ↦ (φ x,(«D».row x,fderiv ℝ «D».row x))
    let inc := fun p : E n × NativeMarkSource r c.d ↦ (raw p.1,p.2)
    ∃ G : NativeAngularField «D» basis (fderiv ℝ «D».row)
        (fun p ↦ s.chart (1,c.angle (inc p))) (x₀,c.sectionPoint (raw x₀)),
      G.guard = (Prod.fst ⁻¹' O) ∩ inc ⁻¹' c.guard ∧
      G.right = c.right ∘ inc ∧ G.left = c.left ∘ inc ∧ G.hessian = c.hessian ∘ inc := by
  intro raw inc
  let B := (Prod.fst : E n × NativeMarkSource r c.d → E n) ⁻¹' O
  let W := B ∩ inc ⁻¹' c.guard
  have hB : IsOpen B := hO.preimage continuous_fst
  have hraw : ContDiffOn ℝ ∞ raw O :=
    hφ.prodMk ((«D».rowSmooth.mono inDomain).prodMk
      ((«D».rowSmooth.fderiv_of_isOpen «D».openDomain (m := ∞) (by simp)).mono inDomain))
  have hinc : ContDiffOn ℝ ∞ inc B :=
    (hraw.comp contDiffOn_fst (fun _ h ↦ h)).prodMk contDiffOn_snd
  have hW : IsOpen W := isOpen_iff_mem_nhds.mpr fun p hp ↦
    inter_mem (hB.mem_nhds hp.1)
      ((hinc.contDiffAt (hB.mem_nhds hp.1)).continuousAt.preimage_mem_nhds
        (opened.mem_nhds hp.2))
  have track : ContDiffOn ℝ ∞ inc W := hinc.mono (show W ⊆ B from inter_subset_left)
  have inGuard : MapsTo inc W c.guard := fun _ h ↦ h.2
  have angle : ContDiffOn ℝ ∞ (fun p ↦ s.chart (1,c.angle (inc p))) W :=
    s.chart.contDiff.comp_contDiffOn (contDiffOn_const.prodMk (smooth.2.2.2.comp track inGuard))
  have samples := works.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨⟨W,hW,⟨hx₀,works.1⟩,fun _ h ↦ inDomain h.1,
    c.right ∘ inc,c.left ∘ inc,c.hessian ∘ inc,angle,
    fun j ↦ (smooth.1 j).comp track inGuard,
    fun j ↦ (smooth.2.1 j).comp track inGuard,
    smooth.2.2.1.comp track inGuard,?_⟩,rfl,rfl,rfl,rfl⟩
  intro p hp
  exact native_ground_sample_metric «D».stress («D».row p.1) («D».onto p.1 (inDomain hp.1))
    metric₀ («D».metric p.1) hmetric₀ («D».positive p.1 (inDomain hp.1))
    basis _ _ _ _ _ (samples _ hp.2).1

open Module (Basis) in
open CriticalEmbedding.SignedPencils.P04 GaussianPrimary in
open scoped NNReal ENNReal in
/-- One growing primary and original fiber menus from that same cell,
with the actual mark retained at every real native width. -/
theorem NormalMeanChart.exists_growing_primary_of_sliced_marked_cell
    {n k r : ℕ} {M A P K κ : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [Fintype κ] [DecidableEq κ]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    («D» : NormalMeanChart S k F e σ) (basis : Basis (Fin n) ℝ (E n))
    (metric₀ : S ≃L[ℝ] StrongDual ℝ S) (hmetric₀ : ∀ q : S, q ≠ 0 → 0 < metric₀ q q)
    (C₀ : S →L[ℝ] E k) (dC₀ : E n →L[ℝ] S →L[ℝ] E k)
    (s : NativeCubicCenter r «D».stress metric₀ basis C₀ dC₀ P K κ)
    (c : NativeMarkedCell r A P (E n) S (E k) (Fin n)) (opened : IsOpen c.guard)
    (smooth : c.smoothOnGuard) (cap : ℝ) (hcap : 0 < cap) (hscale : cap ≤ c.scale)
    (μ : Measure (NativeMarkSource r c.d)) [μ.IsAddHaarMeasure]
    (L : Set (NativeMarkSource r c.d)) (compact : IsCompact L)
    (O : Set (E n)) (hO : IsOpen O) (inDomain : O ⊆ «D».domain)
    (φ : E n → A) (hφ : ContDiffOn ℝ ∞ φ O) (x₀ : E n) (hx₀ : x₀ ∈ O)
    (works : ∀ x ∈ O, c.works «D».stress metric₀ basis s μ L (φ x,(«D».row x,fderiv ℝ «D».row x)))
    (coord : E n ≃L[ℝ] (Fin n → ℝ)) (χ : E n → ℝ)
    (hc : HasCompactSupport χ) (sc : ContDiff ℝ ∞ χ)
    (amp : E n × NativeMarkSource r c.d → ℝ) :
    let raw := fun x : E n ↦ (φ x,(«D».row x,fderiv ℝ «D».row x))
    let inc := fun p : E n × NativeMarkSource r c.d ↦ (raw p.1,p.2)
    ContDiffOn ℝ ∞ amp ((Prod.fst ⁻¹' O) ∩ inc ⁻¹' c.guard) →
    ∃ T : GrowingPrimaryMenu (Fin 1) (ℝ × (E n × NativeMarkSource r c.d)) n,
      ∃ ε > 0, ∃ a₀ > 0, a₀ ≤ cap ∧ T.cutoff = χ ∧
      (∀ j, T.grade j = 0 ∧ ∀ l, T.powers j l = 0) ∧
      ∀ x ∈ Metric.ball x₀ ε, ∃ inside : x ∈ O,
        c.works «D».stress metric₀ basis s μ L (raw x) ∧
        ∀ a ∈ Ioc (0:ℝ) a₀,
          let p := fun θ : NativeMarkSource r c.d ↦ (x,c.sectionPoint (raw x)+a • θ)
          let t := fun θ : NativeMarkSource r c.d ↦ inc (p θ)
          let ξ := fun θ : NativeMarkSource r c.d ↦ s.chart (1,c.angle (t θ))
          (∀ θ ∈ L, (∀ d ∈ Icc (0:ℝ) 1, (d,p θ) ∈ T.parameters) ∧
            ∀ d : ℝ, T.mark (d,p θ) = ⟨d,amp (p θ),ξ θ,
              markHessianForm (c.hessian (t θ)) coord Complex.imCLM,
              markHessianForm (c.hessian (t θ)) coord Complex.reCLM,
              fun _ ↦ «D».groundVector x (ξ θ) (c.right (t θ) 0),
              fun _ ↦ «D».groundVector x (ξ θ) (c.right (t θ) 1)⟩) ∧
          ∀ (weight : L → ℝ≥0), Continuous weight → ∀ (scalar : L → ℝ), Continuous scalar →
          ∀ {dim : ℕ} (frame : («D».row x).ker ≃L[ℝ] E dim) (J : ℝ),
            let law := (compactMaterialHaar L μ).withDensity (fun θ ↦ (weight θ : ℝ≥0∞))
            let mark := fun θ : L ↦ «D».complexColumnMark x (ξ θ.val)
              (c.right (t θ.val) 0) (c.right (t θ.val) 1)
              (J*nativeGaussianMass (markHessianForm (c.hessian (t θ.val)) coord Complex.imCLM)*scalar θ)
            ∃ (P₀ : PhysicalMeanMenu «D» x (inDomain inside) L) (j : Fin P₀.count),
              P₀.dim = dim ∧ HEq P₀.coordinates frame ∧
              P₀.law j = law ∧ P₀.mark j = mark ∧ P₀.column j = «D».primaryColumn x law mark := by
  classical
  intro raw inc regAmp
  obtain ⟨G, hGuard, hRight, _hLeft, hHessian⟩ :=
    «D».exists_sliced_markedCellAngularField basis metric₀ hmetric₀ C₀ dC₀ s c
      opened smooth O hO inDomain φ hφ x₀ hx₀ (works x₀ hx₀)
  have regAmpG : ContDiffOn ℝ ∞ amp G.guard := by
    rw [hGuard]
    exact regAmp
  obtain ⟨r₀, pos, T, body, cut, degree, seed⟩ :=
    G.exists_ground_growing_primary coord χ hc sc amp regAmpG
  let o := (x₀, c.sectionPoint (raw x₀))
  obtain ⟨h, hpos, tube⟩ := exists_native_affine_body_scale L compact o r₀ pos
  have rawSmooth : ContDiffOn ℝ ∞ raw O :=
    hφ.prodMk ((«D».rowSmooth.mono inDomain).prodMk
      ((«D».rowSmooth.fderiv_of_isOpen «D».openDomain (m := ∞) (by simp)).mono inDomain))
  have rawCont : ContinuousAt raw x₀ :=
    (rawSmooth.contDiffAt (hO.mem_nhds hx₀)).continuousAt
  have secAt : ContinuousAt c.sectionPoint (raw x₀) := (works x₀ hx₀).2.1.continuousAt
  have sectionCont : ContinuousAt (fun x ↦ c.sectionPoint (raw x)) x₀ := secAt.comp rawCont
  have quarter : 0 < r₀ / 4 := by positivity
  have «near» : ∀ᶠ x in 𝓝 x₀, x ∈ O ∧ x ∈ Metric.ball x₀ (r₀/4) ∧
      c.sectionPoint (raw x) ∈ Metric.ball o.2 (r₀/4) :=
    Filter.inter_mem (hO.mem_nhds hx₀)
      (Filter.inter_mem (Metric.ball_mem_nhds x₀ quarter)
        (sectionCont.preimage_mem_nhds (Metric.ball_mem_nhds o.2 quarter)))
  obtain ⟨ε, ep, window⟩ := Metric.mem_nhds_iff.mp «near»
  refine ⟨T, ε, ep, min h cap, lt_min hpos hcap, min_le_right _ _, cut, degree, ?_⟩
  intro x hε
  have good := window hε
  have active := works x good.1
  refine ⟨good.1, active, ?_⟩
  intro a ha p t ξ
  constructor
  · intro θ hθ
    have onCore : p θ ∈ Metric.closedBall o r₀ := Metric.ball_subset_closedBall
      (tube x good.2.1 _ good.2.2 a ha.1 (ha.2.trans (min_le_left _ _)) hθ)
    constructor
    · intro d hd
      rw [body]
      exact ⟨hd, onCore⟩
    · intro d
      simpa only [NativeAngularField.realGround, hRight, hHessian, Function.comp_apply]
        using seed (p θ) onCore d
  · intro weight cw scalar cs dim frame J law mark
    let b := c.sectionPoint (raw x)
    have scale_le : a ≤ c.scale := (ha.2.trans (min_le_right _ _)).trans hscale
    have farm := active.2.2.2.2.2.2.2.2.2.2.2.2.2
    have maps : MapsTo (fun θ : NativeMarkSource r c.d ↦ (x,b+a • θ)) L G.guard := by
      intro θ hθ
      rw [hGuard]
      exact ⟨good.1,(farm a ha.1 scale_le).1 hθ⟩
    let P₀ := G.fiberMenu (μ := μ) L compact x (inDomain good.1) b a maps
      weight cw scalar cs coord frame J
    let j : Fin P₀.count := ⟨0,one_pos⟩
    obtain ⟨originalLaw, originalMark, _⟩ :=
      G.fiberMenu_column (μ := μ) L compact x (inDomain good.1) b a maps
        weight cw scalar cs coord frame J
    have lawEq : P₀.law j = law := originalLaw
    have markEq : P₀.mark j = mark := by
      funext θ
      simpa only [hRight, hHessian, Function.comp_apply] using originalMark θ
    have fullColumn : P₀.column j = «D».primaryColumn x law mark := by
      change «D».primaryColumn x (P₀.law j) (P₀.mark j) = «D».primaryColumn x law mark
      rw [lawEq, markEq]
    exact ⟨P₀,j,rfl,HEq.rfl,lawEq,markEq,fullColumn⟩

private theorem mtj_smulRight_smooth {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Set Z} {r : Z → StrongDual ℝ V} {c : Z → V}
    (hr : ContDiffOn ℝ ∞ r W) (hc : ContDiffOn ℝ ∞ c W) :
    ContDiffOn ℝ ∞ (fun x ↦ (r x).smulRight (c x)) W := by
  let L := ContinuousLinearMap.smulRightL ℝ V V
  have h := (L.contDiff.comp_contDiffOn hr).clm_apply hc
  apply h.congr
  intro x _
  apply ContinuousLinearMap.ext
  intro u
  rfl

/-- Price the original complete degree-zero mean fields from their same named columns.
The compact collar and all original geometry are fixed before later targets and widths. -/
theorem SpatialGaussianFamily.exists_zeroMean_geometry_prices_of_named_columns
    {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»}
    {σ : ℝ} {F : M → E (criticalDim n)}
    {«D» : NormalMeanChart S k F (site.chart i) σ}
    {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
    (G : SpatialGaussianFamily A I)
    (W : Set (E n)) (hW : IsOpen W) (Kx : Set (E n))
    (compact : IsCompact Kx) (contains : «D».domain ⊆ Kx) (inside : Kx ⊆ W)
    (column : I → E n → StrongDual ℝ S)
    (offset : I → E n → ℝ)
    (response : I → E n → StrongDual ℝ S →L[ℝ] ℝ)
    (smoothColumn : ∀ a, ContDiffOn ℝ ∞ (column a) W)
    (smoothOffset : ∀ a, ContDiffOn ℝ ∞ (offset a) W)
    (smoothResponse : ∀ a, ContDiffOn ℝ ∞ (response a) W)
    (sameColumn : ∀ (z : «D».domain) (a : I),
      column a z.1 = ((A z).menu (G.labels z a).1).column (G.labels z a).2)
    (sameOffset : ∀ (z : «D».domain) (a : I),
      offset a z.1 = (A z).selected 0 1 (0 : StrongDual ℝ S)
        (G.labels z a).1 (G.labels z a).2)
    (sameResponse : ∀ (z : «D».domain) (a : I) (H : StrongDual ℝ S),
      response a z.1 H = (A z).selected 1 0 H (G.labels z a).1 (G.labels z a).2)
    (N : ℕ) :
    ∃ C₀ Cᵤ : ℝ, 0 ≤ C₀ ∧ 0 ≤ Cᵤ ∧
      ∀ v : {r : ℝ // 0 < r}, (v : ℝ) ≤ 1 →
        ForcingJet N v «D».domain «D».domain («D».zeroMeanOffset A) C₀ ∧
        ForcingJet N v «D».domain «D».domain («D».zeroMeanResponse A) Cᵤ := by
  classical
  let off : E n → StrongDual ℝ S := fun x ↦ ∑ a : I, offset a x • column a x
  let resp : E n → StrongDual ℝ S →L[ℝ] StrongDual ℝ S := fun x ↦
    (∑ a : I, (response a x).smulRight (column a x)) -
      ContinuousLinearMap.id ℝ (StrongDual ℝ S)
  have soff : ContDiffOn ℝ ∞ off W :=
    ContDiffOn.sum (s := Finset.univ) (f := fun a x ↦ offset a x • column a x)
      (fun a _ ↦ (smoothOffset a).smul (smoothColumn a))
  have rankOneSmooth (a : I) :
      ContDiffOn ℝ ∞ (fun x ↦ (response a x).smulRight (column a x)) W := by
    exact mtj_smulRight_smooth (V := StrongDual ℝ S) (smoothResponse a) (smoothColumn a)
  have sresp : ContDiffOn ℝ ∞ resp W :=
    (ContDiffOn.sum (s := Finset.univ)
      (f := fun a x ↦ (response a x).smulRight (column a x)) (fun a _ ↦ rankOneSmooth a)).sub
      (contDiffOn_const (c := ContinuousLinearMap.id ℝ (StrongDual ℝ S)))
  have namedLeading (z : «D».domain)
      (t : (b : Fin (A z).count) → Fin ((A z).menu b).count → ℝ) :
      (A z).leading t = ∑ a : I, t (G.labels z a).1 (G.labels z a).2 • column a z.1 := by
    let term (u : (i : Fin (A z).count) × Fin ((A z).menu i).count) : StrongDual ℝ S :=
      t u.1 u.2 • ((A z).menu u.1).column u.2
    calc
      (A z).leading t = ∑ u, term u := (Fintype.sum_sigma term).symm
      _ = ∑ a : I, term (G.labels z a) := ((G.labels z).sum_comp term).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        dsimp only [term]
        rw [sameColumn z a]
  have offSame : EqOn («D».zeroMeanOffset A) off «D».domain := by
    intro x hx
    let z : «D».domain := ⟨x,hx⟩
    rw [NormalMeanChart.zeroMeanOffset, dif_pos hx]
    change (A z).leading ((A z).selected 0 1 (0 : StrongDual ℝ S)) =
      ∑ a : I, offset a z.1 • column a z.1
    rw [namedLeading]
    apply Finset.sum_congr rfl
    intro a _
    rw [sameOffset z a]
  have respSame : EqOn («D».zeroMeanResponse A) resp «D».domain := by
    intro x hx
    let z : «D».domain := ⟨x,hx⟩
    rw [NormalMeanChart.zeroMeanResponse, dif_pos hx]
    apply ContinuousLinearMap.ext
    intro H
    change (A z).leading ((A z).selected 1 0 H) - H =
        (∑ a : I, (response a z.1).smulRight (column a z.1)) H - H
    rw [ContinuousLinearMap.sum_apply, namedLeading]
    apply congrArg (fun y : StrongDual ℝ S ↦ y - H)
    apply Finset.sum_congr rfl
    intro a _
    change (A z).selected 1 0 H (G.labels z a).1 (G.labels z a).2 • column a z.1 =
      response a z.1 H • column a z.1
    rw [sameResponse z a H]
  have buy {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (model actual : E n → Y) (sf : ContDiffOn ℝ ∞ model W)
      (same : EqOn actual model «D».domain) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ v : {r : ℝ // 0 < r}, (v : ℝ) ≤ 1 →
        ForcingJet N v «D».domain «D».domain actual C := by
    obtain ⟨C, hC, cost⟩ := exists_compact_coefficient_jet_price (fun _ : Unit ↦ Kx)
      (fun _ ↦ compact) (fun _ : Unit ↦ model)
      (fun _ z hz ↦ sf.contDiffAt (hW.mem_nhds (inside hz))) 0 N
    have sfD : ContDiffOn ℝ ∞ model «D».domain := sf.mono (contains.trans inside)
    refine ⟨C, hC, ?_⟩
    intro v hv
    have modelPaid : ForcingJet N v «D».domain «D».domain model C := by
      refine ⟨sfD, sfD.of_le (by simp), hC, ?_⟩
      intro j hj z hz
      have raw : ‖iteratedFDeriv ℝ j model z‖ ≤ C := by
        simpa only [Nat.add_zero] using cost () j hj z (contains hz)
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ v.property.le hv)).trans raw
    exact ForcingJet.congr «D».openDomain Set.Subset.rfl modelPaid same
  obtain ⟨C₀, hC₀, pay₀⟩ := buy off («D».zeroMeanOffset A) soff offSame
  obtain ⟨Cᵤ, hCᵤ, payᵤ⟩ := buy resp («D».zeroMeanResponse A) sresp respSame
  exact ⟨C₀, Cᵤ, hC₀, hCᵤ, fun v hv ↦ ⟨pay₀ v hv, payᵤ v hv⟩⟩

namespace MTJUniform

private abbrev Cfg (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    {I : Type*} (count dim : I → ℕ) :=
  (a : I) → (Fin (count a) → V) × ((V →L[ℝ] E (dim a)) × (ℝ × ℝ))

variable {I : Type*} {V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

private def vec {count dim : I → ℕ} (κ : Cfg V count dim) (a : I) (j : Fin (count a)) :
    E (dim a) := (κ a).2.1 ((κ a).1 j)

private def signedSet (count dim : I → ℕ) : Set (Cfg V count dim) :=
  {κ | ∀ a : I, ∀ u : E (dim a), u ≠ 0 → ∃ j : Fin (count a), 0 < inner ℝ (vec κ a j) u}

private def marginSet (count dim : I → ℕ) (M₀ γ : ℝ) : Set (Cfg V count dim) :=
  {κ | ‖κ‖ ≤ M₀ ∧ ∀ a : I, ∀ u : E (dim a), ‖u‖ = 1 →
    ∃ j : Fin (count a), γ ≤ inner ℝ (vec κ a j) u}

private theorem vec_smooth (count dim : I → ℕ) (a : I) (j : Fin (count a)) :
    ContDiff ℝ ∞ (fun κ : Cfg V count dim ↦ vec κ a j) := by
  have rd : ContDiff ℝ ∞ (fun κ : Cfg V count dim ↦ (κ a).2.1) := by fun_prop
  have col : ContDiff ℝ ∞ (fun κ : Cfg V count dim ↦ (κ a).1 j) := by fun_prop
  exact rd.clm_apply col

private theorem signed_of_unitMargin {d l : ℕ} (v : Fin l → E d) {r : ℝ} (hr : 0 < r)
    (margin : ∀ u : E d, ‖u‖ = 1 → ∃ j, r ≤ inner ℝ (v j) u) :
    ∀ u : E d, u ≠ 0 → ∃ j, 0 < inner ℝ (v j) u := by
  intro u hu
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have unit : ‖(‖u‖⁻¹ : ℝ) • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  obtain ⟨j,hj⟩ := margin _ unit
  refine ⟨j, ?_⟩
  have pos : 0 < ‖u‖⁻¹ * inner ℝ (v j) u := by
    simpa only [real_inner_smul_right] using hr.trans_le hj
  by_contra! nonpos
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hn).le nonpos)) pos

private theorem signedSet_open (count dim : I → ℕ) (label : (a : I) → Fin (count a)) :
    IsOpen (signedSet (V := V) count dim) := by
  classical
  let U (a : I) : Set (Cfg V count dim) :=
    {κ | ∀ u : E (dim a), u ≠ 0 → ∃ j : Fin (count a), 0 < inner ℝ (vec κ a j) u}
  have each (a : I) : IsOpen (U a) := by
    letI : Nonempty (Fin (count a)) := ⟨label a⟩
    apply isOpen_iff_mem_nhds.mpr
    intro κ hκ
    have sign : ∀ u : E (dim a), u ≠ 0 → ∃ j, 0 < inner ℝ u (vec κ a j) := by
      intro u hu
      obtain ⟨j,hj⟩ := hκ u hu
      exact ⟨j, by rw [real_inner_comm]; exact hj⟩
    obtain ⟨ε,r,hε,hr,stable⟩ := finite_positive_span_stable (vec κ a) sign
    have cv : Continuous (fun τ : Cfg V count dim ↦ vec τ a) :=
      continuous_pi fun j ↦ (vec_smooth (V := V) count dim a j).continuous
    have «near» : (fun τ : Cfg V count dim ↦ vec τ a) ⁻¹' Metric.ball (vec κ a) ε ∈ 𝓝 κ :=
      cv.continuousAt (Metric.ball_mem_nhds _ hε)
    filter_upwards [«near»] with τ ht
    have distance : ‖vec τ a - vec κ a‖ < ε := by
      change dist (vec τ a) (vec κ a) < ε at ht
      simpa only [dist_eq_norm] using ht
    have close (j : Fin (count a)) : ‖vec τ a j - vec κ a j‖ ≤ ε :=
      (norm_le_pi_norm (vec τ a - vec κ a) j).trans distance.le
    apply signed_of_unitMargin (vec τ a) hr
    intro u hu
    obtain ⟨j,hj⟩ := (stable (vec τ a) close).1 u hu
    exact ⟨j, by rwa [real_inner_comm]⟩
  have eqU : signedSet (V := V) count dim = ⋂ a, U a := by
    ext κ
    simp only [signedSet, U, Set.mem_iInter, Set.mem_setOf_eq]
  rw [eqU]
  exact isOpen_iInter_of_finite each

private theorem marginSet_compact (count dim : I → ℕ) (M₀ γ : ℝ) :
    IsCompact (marginSet (V := V) count dim M₀ γ) := by
  classical
  let margins : Set (Cfg V count dim) :=
    ⋂ a : I, ⋂ u : {w : E (dim a) // ‖w‖ = 1},
      ⋃ j : Fin (count a), {κ : Cfg V count dim | γ ≤ inner ℝ (vec κ a j) u.1}
  have closed : IsClosed margins :=
    isClosed_iInter fun a ↦ isClosed_iInter fun u ↦ isClosed_iUnion_of_finite fun j ↦
      isClosed_le continuous_const ((vec_smooth (V := V) count dim a j).continuous.inner continuous_const)
  have eqK : marginSet (V := V) count dim M₀ γ =
      Metric.closedBall (0 : Cfg V count dim) M₀ ∩ margins := by
    ext κ
    simp only [marginSet, margins, Set.mem_setOf_eq, Set.mem_inter_iff, Metric.mem_closedBall,
      dist_zero_right, Set.mem_iInter, Set.mem_iUnion, Subtype.forall]
  rw [eqK]
  exact (isCompact_closedBall _ _).inter_right closed

private theorem marginSet_subset (count dim : I → ℕ) (M₀ γ : ℝ) (hγ : 0 < γ) :
    marginSet (V := V) count dim M₀ γ ⊆ signedSet (V := V) count dim := by
  intro κ hk a
  exact signed_of_unitMargin (vec κ a) hγ (hk.2 a)

private def weight {count dim : I → ℕ} (label : (a : I) → Fin (count a)) (a : I)
    (κ : Cfg V count dim) : ℝ :=
  Real.exp (inner ℝ (vec κ a (label a)) (matrixExponentialMomentInverse (vec κ a) 0))

private def response {count dim : I → ℕ} (label : (a : I) → Fin (count a)) (a : I)
    (κ : Cfg V count dim) : V →L[ℝ] ℝ :=
  (κ a).2.2.1 ^ 2 • (innerSL ℝ (vec κ a (label a))).comp
    ((matrixExponentialHessian (vec κ a) 0).inverse.comp (κ a).2.1)

private def fullOffset {count dim : I → ℕ} (label : (a : I) → Fin (count a))
    (κ : Cfg V count dim) : V :=
  ∑ a : I, ((κ a).2.2.2 ^ 2 * weight label a κ) • (κ a).1 (label a)

private def fullResponse {count dim : I → ℕ} (label : (a : I) → Fin (count a))
    (κ : Cfg V count dim) : V →L[ℝ] V :=
  (∑ a : I, (response label a κ).smulRight ((κ a).1 (label a))) - ContinuousLinearMap.id ℝ V

private theorem weight_smooth (count dim : I → ℕ) (label : (a : I) → Fin (count a)) (a : I) :
    ContDiffOn ℝ ∞ (weight (V := V) (dim := dim) label a) (signedSet (V := V) count dim) := by
  letI : Nonempty (Fin (count a)) := ⟨label a⟩
  let W := signedSet (V := V) count dim
  have root := matrixExponentialMomentInverse_contDiffOn W
    (signedSet_open (V := V) count dim label) (fun κ ↦ vec κ a) (fun _ ↦ (0 : E (dim a)))
    (fun j ↦ (vec_smooth (V := V) count dim a j).contDiffOn) contDiffOn_const
    (fun κ hk ↦ hk a)
  exact (((vec_smooth (V := V) count dim a (label a)).contDiffOn).inner ℝ root).exp

private theorem response_smooth (count dim : I → ℕ) (label : (a : I) → Fin (count a)) (a : I) :
    ContDiffOn ℝ ∞ (response (V := V) (dim := dim) label a) (signedSet (V := V) count dim) := by
  classical
  let W := signedSet (V := V) count dim
  have sv (j : Fin (count a)) : ContDiffOn ℝ ∞ (fun κ : Cfg V count dim ↦ vec κ a j) W :=
    (vec_smooth (V := V) count dim a j).contDiffOn
  have term (j : Fin (count a)) : ContDiffOn ℝ ∞
      (fun κ : Cfg V count dim ↦ InnerProductSpace.rankOne ℝ (vec κ a j) (vec κ a j)) W := by
    have dual := (innerSL ℝ).contDiff.comp_contDiffOn (sv j)
    have row := ((ContinuousLinearMap.smulRightL ℝ (E (dim a)) (E (dim a))).contDiff.comp_contDiffOn dual).clm_apply (sv j)
    apply row.congr
    intro κ _
    apply ContinuousLinearMap.ext
    intro u
    rfl
  have gram : ContDiffOn ℝ ∞
      (fun κ : Cfg V count dim ↦ matrixExponentialHessian (vec κ a) 0) W := by
    apply (ContDiffOn.sum (s := Finset.univ)
      (f := fun j (κ : Cfg V count dim) ↦ InnerProductSpace.rankOne ℝ (vec κ a j) (vec κ a j))
      (fun j _ ↦ term j)).congr
    intro κ _
    simp only [matrixExponentialHessian, inner_zero_right, Real.exp_zero, one_smul]
  have invGram : ContDiffOn ℝ ∞
      (fun κ : Cfg V count dim ↦ (matrixExponentialHessian (vec κ a) 0).inverse) W := by
    intro κ hk
    have reg := gram.contDiffAt ((signedSet_open (V := V) count dim label).mem_nhds hk)
    have inv := (matrixExponentialHessian_isInvertible (vec κ a) (hk a) 0).contDiffAt_map_inverse (n := ∞)
    exact (inv.comp κ reg).contDiffWithinAt
  have rd : ContDiffOn ℝ ∞ (fun κ : Cfg V count dim ↦ (κ a).2.1) W := by fun_prop
  have mask : ContDiffOn ℝ ∞ (fun κ : Cfg V count dim ↦ (κ a).2.2.1) W := by fun_prop
  have dual := (innerSL ℝ).contDiff.comp_contDiffOn (sv (label a))
  exact (mask.pow 2).smul (dual.clm_comp (invGram.clm_comp rd))

private theorem fullOffset_smooth (count dim : I → ℕ) (label : (a : I) → Fin (count a)) :
    ContDiffOn ℝ ∞ (fullOffset (V := V) (dim := dim) label) (signedSet (V := V) count dim) := by
  let W := signedSet (V := V) count dim
  unfold fullOffset
  apply ContDiffOn.sum (s := Finset.univ)
    (f := fun a (κ : Cfg V count dim) ↦ ((κ a).2.2.2 ^ 2 * weight label a κ) • (κ a).1 (label a))
  intro a _
  have guard : ContDiffOn ℝ ∞ (fun κ : Cfg V count dim ↦ (κ a).2.2.2) W := by fun_prop
  have col : ContDiffOn ℝ ∞ (fun κ : Cfg V count dim ↦ (κ a).1 (label a)) W := by fun_prop
  exact ((guard.pow 2).mul (weight_smooth (V := V) count dim label a)).smul col

private theorem fullResponse_smooth (count dim : I → ℕ) (label : (a : I) → Fin (count a)) :
    ContDiffOn ℝ ∞ (fullResponse (V := V) (dim := dim) label) (signedSet (V := V) count dim) := by
  let W := signedSet (V := V) count dim
  have one (a : I) : ContDiffOn ℝ ∞
      (fun κ : Cfg V count dim ↦ (response label a κ).smulRight ((κ a).1 (label a))) W := by
    have col : ContDiffOn ℝ ∞ (fun κ : Cfg V count dim ↦ (κ a).1 (label a)) W := by fun_prop
    let L := ContinuousLinearMap.smulRightL ℝ V V
    have h := (L.contDiff.comp_contDiffOn (response_smooth (V := V) count dim label a)).clm_apply col
    apply h.congr
    intro κ _
    apply ContinuousLinearMap.ext
    intro u
    rfl
  exact (ContDiffOn.sum (s := Finset.univ)
    (f := fun a (κ : Cfg V count dim) ↦ (response label a κ).smulRight ((κ a).1 (label a)))
    (fun a _ ↦ one a)).sub (contDiffOn_const (c := ContinuousLinearMap.id ℝ V))

end MTJUniform

private theorem exists_native_material_pullback_price {P Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n N : ℕ) {W K : Set P} (openW : IsOpen W) (compactK : IsCompact K) (inW : K ⊆ W)
    (g : P → Y) (hg : ContDiffOn ℝ ∞ g W) (L : ℝ) (hL : 1 ≤ L) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ (U : Set (E n)), IsOpen U →
      ∀ (b v : {r : ℝ // 0 < r}), (v : ℝ) ≤ b → ∀ raw : E n → P,
      ContDiffOn ℝ ∞ raw U → MapsTo raw U K →
      (∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ x ∈ U, (b : ℝ)^j * ‖iteratedFDeriv ℝ j raw x‖ ≤ L) →
      ForcingJet N v U U (g ∘ raw) fee := by
  obtain ⟨A, hA, price⟩ := exists_compact_coefficient_jet_price (fun _ : Unit ↦ K)
    (fun _ ↦ compactK) (fun _ : Unit ↦ g)
    (fun _ x hx ↦ hg.contDiffAt (openW.mem_nhds (inW hx))) 0 N
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  refine ⟨(N.factorial : ℝ) * A * L^N, by positivity, ?_⟩
  intro U openU b v hv raw hraw into slow
  have maps : MapsTo raw U W := fun _ hx ↦ inW (into hx)
  have reg : ContDiffOn ℝ ∞ (g ∘ raw) U := hg.comp hraw maps
  refine ⟨reg, reg.of_le (by simp), by positivity, ?_⟩
  intro j hj x hx
  have outer (i : ℕ) (hi : i ≤ j) : ‖iteratedFDerivWithin ℝ i g W (raw x)‖ ≤ A := by
    rw [iteratedFDerivWithin_of_isOpen i openW (maps hx)]
    simpa only [Nat.add_zero] using price () i (hi.trans hj) (raw x) (into hx)
  have innerB (i : ℕ) (hp : 1 ≤ i) (hi : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i raw U x‖ ≤ (L / (b : ℝ))^i := by
    rw [iteratedFDerivWithin_of_isOpen i openU hx, div_pow]
    apply (le_div_iff₀ (pow_pos b.property i)).2
    calc
      ‖iteratedFDeriv ℝ i raw x‖ * (b : ℝ)^i = (b : ℝ)^i * ‖iteratedFDeriv ℝ i raw x‖ := mul_comm _ _
      _ ≤ L := slow i hp (hi.trans hj) x hx
      _ ≤ L^i := by simpa only [pow_one] using (pow_le_pow_right₀ hL hp)
  have chain := norm_iteratedFDerivWithin_comp_le hg hraw (n := j) (by simp)
    openW.uniqueDiffOn openU.uniqueDiffOn maps hx outer innerB
  rw [iteratedFDerivWithin_of_isOpen j openU hx] at chain
  calc
    (v : ℝ)^j * ‖iteratedFDeriv ℝ j (g ∘ raw) x‖ ≤
        (b : ℝ)^j * ((j.factorial : ℝ) * A * (L / (b : ℝ))^j) :=
      mul_le_mul (pow_le_pow_left₀ v.property.le hv j) chain (norm_nonneg _) (pow_nonneg b.property.le j)
    _ = (j.factorial : ℝ) * A * L^j := by
      rw [div_pow]
      field_simp [b.property.ne'] <;> ring
    _ ≤ (N.factorial : ℝ) * A * L^N :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hA)
        (pow_le_pow_right₀ hL hj) (pow_nonneg hL₀ j) (mul_nonneg (Nat.cast_nonneg _) hA)

open MTJUniform in
private theorem exists_native_configuration_reserve {I V : Type*} [Fintype I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (count dim : I → ℕ) (label : (a : I) → Fin (count a)) (M₀ γ : ℝ) (hγ : 0 < γ) :
    ∃ reserve : ℝ, 0 < reserve ∧ ∀ p ∈ marginSet (V := V) count dim M₀ γ,
      ∀ (a : I) (bound C : ℝ), 0 ≤ bound → reserve * (1 + bound) ≤ C →
        ∀ H : V, ‖H‖ ≤ bound → 1 ≤ C * weight label a p + response label a p H := by
  classical
  let K := marginSet (V := V) count dim M₀ γ
  let W := signedSet (V := V) count dim
  have compactK : IsCompact K := marginSet_compact (V := V) count dim M₀ γ
  have openW : IsOpen W := signedSet_open (V := V) count dim label
  have inside : K ⊆ W := marginSet_subset (V := V) count dim M₀ γ hγ
  have invSmooth (a : I) : ContDiffOn ℝ ∞ (fun p : Cfg V count dim ↦ (weight label a p)⁻¹) W :=
    (weight_smooth (V := V) count dim label a).inv (fun p _ ↦ (Real.exp_pos _).ne')
  obtain ⟨Q, hQ, inversePrice⟩ := exists_compact_coefficient_jet_price (fun _ : I ↦ K)
    (fun _ ↦ compactK) (fun a (p : Cfg V count dim) ↦ (weight label a p)⁻¹)
    (fun a x hx ↦ (invSmooth a).contDiffAt (openW.mem_nhds (inside hx))) 0 0
  obtain ⟨R, hR, responsePrice⟩ := exists_compact_coefficient_jet_price (fun _ : I ↦ K)
    (fun _ ↦ compactK) (fun a (p : Cfg V count dim) ↦ response label a p)
    (fun a x hx ↦ (response_smooth (V := V) count dim label a).contDiffAt
      (openW.mem_nhds (inside hx))) 0 0
  refine ⟨(1 + Q) * (1 + R), by positivity, ?_⟩
  intro p hp a bound C hb hC H hH
  have hw : 0 < weight label a p := Real.exp_pos _
  have inverseBound : (weight label a p)⁻¹ ≤ Q := by
    simpa only [Nat.add_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw)] using
      inversePrice a 0 le_rfl p hp
  have linearBound : ‖response label a p‖ ≤ R := by
    simpa only [Nat.add_zero, norm_iteratedFDeriv_zero] using responsePrice a 0 le_rfl p hp
  have unitBound : 1 ≤ Q * weight label a p := calc
    (1 : ℝ) = (weight label a p)⁻¹ * weight label a p := (inv_mul_cancel₀ hw.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right inverseBound hw.le
  have enoughWeight : 1 ≤ (1 + Q) * weight label a p := by nlinarith only [unitBound, hw]
  have paid : (1 + R) * (1 + bound) ≤ C * weight label a p := calc
    _ = (1 + R) * (1 + bound) * 1 := (mul_one _).symm
    _ ≤ (1 + R) * (1 + bound) * ((1 + Q) * weight label a p) :=
      mul_le_mul_of_nonneg_left enoughWeight (by positivity)
    _ = ((1 + Q) * (1 + R)) * (1 + bound) * weight label a p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC hw.le
  have ab : |response label a p H| ≤ R * bound := by
    rw [← Real.norm_eq_abs]
    exact ((response label a p).le_opNorm H).trans
      (mul_le_mul linearBound hH (norm_nonneg _) hR)
  have margin : 1 + R * bound ≤ (1 + R) * (1 + bound) := by
    nlinarith only [hR, hb]
  linarith only [paid, margin, ab, neg_abs_le (response label a p H)]

universe uMTJLabel uMTJActualLabel uMTJAngle

private theorem exists_native_geometry_control_over_material_fibers_with_floor
    {n : ℕ} {«ι» M : Type*} {I : Type uMTJLabel} {S : Type} [Fintype «ι»] [Fintype I]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (count dim : I → ℕ) (label : (a : I) → Fin (count a))
    (M₀ γ : ℝ) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) :
    ∃ reserve : ℝ, 0 < reserve ∧
      ∀ (N : ℕ) (slowPrice : ℝ), 1 ≤ slowPrice →
        ∃ C₀ Cᵤ : ℝ, 0 ≤ C₀ ∧ 0 ≤ Cᵤ ∧
          ∀ (k : ℕ) (J : Type uMTJActualLabel) [Fintype J] (names : I ≃ J)
            (P : Type uMTJAngle) [NormedAddCommGroup P] [NormedSpace ℝ P]
            [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (Kθ : Set P)
            (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι») (σ : ℝ)
            (F : M → E (criticalDim n)) («D» : NormalMeanChart S k F (site.chart i) σ)
            (A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ)
            (G : SpatialGaussianFamily A J)
            (bslow v : {r : ℝ // 0 < r}), (v : ℝ) ≤ bslow →
          ∀ raw : E n → (a : I) →
              (Fin (count a) → StrongDual ℝ S) ×
                ((StrongDual ℝ S →L[ℝ] E (dim a)) × (ℝ × ℝ)),
            ContDiffOn ℝ ∞ raw «D».domain →
            (∀ x ∈ «D».domain, ‖raw x‖ ≤ M₀) →
            (∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ x ∈ «D».domain,
              (bslow : ℝ)^j * ‖iteratedFDeriv ℝ j raw x‖ ≤ slowPrice) →
            (∀ x ∈ «D».domain, ∀ a : I, ∀ u : E (dim a), ‖u‖ = 1 →
              ∃ j : Fin (count a),
                γ ≤ inner ℝ ((raw x a).2.1 ((raw x a).1 j)) u) →
          ∀ (coordinates : (z : «D».domain) → (a : I) →
              («D».row z.1).ker ≃L[ℝ] E (dim a))
            (enumeration : (z : «D».domain) → (a : I) →
              Fin (count a) ≃ Fin (((A z).menu (G.labels z (names a)).1).count)),
            (∀ (z : «D».domain) (a : I),
              enumeration z a (label a) = (G.labels z (names a)).2) →
            (∀ (z : «D».domain) (a : I) (j : Fin (count a)),
              (raw z.1 a).1 j = ((A z).menu (G.labels z (names a)).1).column (enumeration z a j)) →
            (∀ (z : «D».domain) (a : I) (H : StrongDual ℝ S),
              (raw z.1 a).2.1 H = coordinates z a («D».projectMean z.1 z.2 H)) →
            (∀ (z : «D».domain) (a : I),
              (raw z.1 a).2.2.1 = (A z).mask (G.labels z (names a)).1) →
            (∀ (z : «D».domain) (a : I),
              (raw z.1 a).2.2.2 = (A z).guard (G.labels z (names a)).1) →
            ForcingJet N v «D».domain «D».domain («D».zeroMeanOffset A) C₀ ∧
            ForcingJet N v «D».domain «D».domain («D».zeroMeanResponse A) Cᵤ ∧
            ∀ (bound C : ℝ), 0 ≤ bound → reserve * (1 + bound) ≤ C →
              ∀ (z : «D».domain) (a : I), (A z).guard (G.labels z (names a)).1 = 1 →
                ∀ H : StrongDual ℝ S, ‖H‖ ≤ bound →
                  1 ≤ (A z).selected 0 C H (G.labels z (names a)).1 (G.labels z (names a)).2 := by
  classical
  let K := MTJUniform.marginSet (V := StrongDual ℝ S) count dim M₀ γ
  let W := MTJUniform.signedSet (V := StrongDual ℝ S) count dim
  have openW : IsOpen W := MTJUniform.signedSet_open (V := StrongDual ℝ S) count dim label
  have compactK : IsCompact K := MTJUniform.marginSet_compact (V := StrongDual ℝ S) count dim M₀ γ
  have inside : K ⊆ W := MTJUniform.marginSet_subset (V := StrongDual ℝ S) count dim M₀ γ hγ
  obtain ⟨reserve, reservePos, reservePaid⟩ :=
    exists_native_configuration_reserve (V := StrongDual ℝ S) count dim label M₀ γ hγ
  refine ⟨reserve, reservePos, ?_⟩
  intro N slowPrice slowOne
  obtain ⟨C₀, hC₀, pay₀⟩ := exists_native_material_pullback_price n N openW compactK inside
    (MTJUniform.fullOffset label) (MTJUniform.fullOffset_smooth (V := StrongDual ℝ S) count dim label)
    slowPrice slowOne
  obtain ⟨Cᵤ, hCᵤ, payᵤ⟩ := exists_native_material_pullback_price n N openW compactK inside
    (MTJUniform.fullResponse label) (MTJUniform.fullResponse_smooth (V := StrongDual ℝ S) count dim label)
    slowPrice slowOne
  refine ⟨C₀, Cᵤ, hC₀, hCᵤ, ?_⟩
  intro k J _ names P _ _ _ _ _ Kθ site i σ F «D» A G bslow v fit raw smooth bound slow
    margin coordinates enumeration named sameColumn sameRead sameMask sameGuard
  have inK : MapsTo raw «D».domain K := fun x hx ↦ ⟨bound x hx, margin x hx⟩
  have readSelected (z : «D».domain) (a : I) (q : ℕ) (C : ℝ) (H : StrongDual ℝ S) :
      (A z).selected q C H (G.labels z (names a)).1 (G.labels z (names a)).2 =
        (if q = 0 then C * (raw z.1 a).2.2.2 ^ 2 else 0) *
          MTJUniform.weight label a (raw z.1) + MTJUniform.response label a (raw z.1) H := by
    let Q := (A z).menu (G.labels z (names a)).1
    let p := fun j : Fin (count a) ↦ coordinates z a
      («D».projectMean z.1 z.2 (Q.column (enumeration z a j)))
    let base : ℝ := if q = 0 then C * (raw z.1 a).2.2.2 ^ 2 else 0
    let mask : ℝ := (raw z.1 a).2.2.1
    have rows : p = MTJUniform.vec (raw z.1) a := by
      funext j
      exact ((sameRead z a ((raw z.1 a).1 j)).trans
        (congrArg (fun W : StrongDual ℝ S ↦ coordinates z a («D».projectMean z.1 z.2 W))
          (sameColumn z a j))).symm
    have ht := Q.intensity_eq_in_coordinates ((A z).signed (G.labels z (names a)).1)
      (enumeration z a) (coordinates z a) base mask H (label a)
    change Q.intensity base mask H (enumeration z a (label a)) =
      base * Real.exp (inner ℝ (p (label a)) (matrixExponentialMomentInverse p 0)) +
      mask^2 * inner ℝ (p (label a)) ((matrixExponentialHessian p 0).inverse
        (coordinates z a («D».projectMean z.1 z.2 H))) at ht
    rw [rows, ← sameRead z a H, named z a] at ht
    change Q.intensity (if q = 0 then C * ((A z).guard (G.labels z (names a)).1)^2 else 0)
      ((A z).mask (G.labels z (names a)).1) H (G.labels z (names a)).2 = _
    rw [← sameGuard z a, ← sameMask z a]
    exact ht
  have namedLeading (z : «D».domain)
      (t : (b : Fin (A z).count) → Fin ((A z).menu b).count → ℝ) :
      (A z).leading t = ∑ a : I, t (G.labels z (names a)).1 (G.labels z (names a)).2 • (raw z.1 a).1 (label a) := by
    let term (u : (b : Fin (A z).count) × Fin ((A z).menu b).count) : StrongDual ℝ S :=
      t u.1 u.2 • ((A z).menu u.1).column u.2
    calc
      (A z).leading t = ∑ u, term u := (Fintype.sum_sigma term).symm
      _ = ∑ a : I, term (G.labels z (names a)) := ((names.trans (G.labels z)).sum_comp term).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        dsimp only [term]
        rw [sameColumn z a (label a), named z a]
  have offSame : EqOn («D».zeroMeanOffset A) (MTJUniform.fullOffset label ∘ raw) «D».domain := by
    intro x hx
    let z : «D».domain := ⟨x,hx⟩
    rw [NormalMeanChart.zeroMeanOffset, dif_pos hx]
    change (A z).leading ((A z).selected 0 1 (0 : StrongDual ℝ S)) =
      ∑ a : I, ((raw z.1 a).2.2.2^2 * MTJUniform.weight label a (raw z.1)) • (raw z.1 a).1 (label a)
    rw [namedLeading]
    apply Finset.sum_congr rfl
    intro a _
    rw [readSelected]
    simp only [if_true, if_pos rfl, one_mul, map_zero, add_zero]
  have respSame : EqOn («D».zeroMeanResponse A) (MTJUniform.fullResponse label ∘ raw) «D».domain := by
    intro x hx
    let z : «D».domain := ⟨x,hx⟩
    rw [NormalMeanChart.zeroMeanResponse, dif_pos hx]
    apply ContinuousLinearMap.ext
    intro H
    change (A z).leading ((A z).selected 1 0 H) - H =
        (∑ a : I, (MTJUniform.response label a (raw z.1)).smulRight ((raw z.1 a).1 (label a))) H - H
    rw [ContinuousLinearMap.sum_apply, namedLeading]
    apply congrArg (fun y : StrongDual ℝ S ↦ y - H)
    apply Finset.sum_congr rfl
    intro a _
    change (A z).selected 1 0 H (G.labels z (names a)).1 (G.labels z (names a)).2 • (raw z.1 a).1 (label a) =
      MTJUniform.response label a (raw z.1) H • (raw z.1 a).1 (label a)
    rw [readSelected]
    simp only [if_false, if_neg (by decide : (1 : ℕ) ≠ 0), zero_mul, zero_add]
  have positive (bound C : ℝ) (hb : 0 ≤ bound) (hC : reserve * (1 + bound) ≤ C)
      (z : «D».domain) (a : I) (plateau : (A z).guard (G.labels z (names a)).1 = 1)
      (H : StrongDual ℝ S) (hH : ‖H‖ ≤ bound) :
      1 ≤ (A z).selected 0 C H (G.labels z (names a)).1 (G.labels z (names a)).2 := by
    have one : (raw z.1 a).2.2.2 = 1 := (sameGuard z a).trans plateau
    rw [readSelected]
    simpa only [if_true, if_pos rfl, one, one_pow, mul_one] using
      (reservePaid (raw z.1) (inK z.2) a bound C hb hC H hH)
  exact ⟨ForcingJet.congr «D».openDomain Set.Subset.rfl
      (pay₀ «D».domain «D».openDomain bslow v fit raw smooth inK slow) offSame,
    ForcingJet.congr «D».openDomain Set.Subset.rfl
      (payᵤ «D».domain «D».openDomain bslow v fit raw smooth inK slow) respSame,
    positive⟩

/-- Uniform control of the original mean from its actual finite numerical data.
The positive reserve precedes all finite orders and every later physical menu. -/
theorem SpatialGaussianFamily.exists_uniform_zeroMean_control_of_native_data
    {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] {Kθ : Set P}
    (count dim : I → ℕ) (label : (a : I) → Fin (count a))
    (M₀ γ : ℝ) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) :
    ∃ reserve : ℝ, 0 < reserve ∧
      ∀ (N : ℕ) (slowPrice : ℝ), 1 ≤ slowPrice →
        ∃ C₀ Cᵤ : ℝ, 0 ≤ C₀ ∧ 0 ≤ Cᵤ ∧
          ∀ (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (i : «ι») (σ : ℝ)
            (F : M → E (criticalDim n)) («D» : NormalMeanChart S k F (site.chart i) σ)
            (A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ)
            (G : SpatialGaussianFamily A I)
            (bslow v : {r : ℝ // 0 < r}), (v : ℝ) ≤ bslow →
          ∀ raw : E n → (a : I) →
              (Fin (count a) → StrongDual ℝ S) ×
                ((StrongDual ℝ S →L[ℝ] E (dim a)) × (ℝ × ℝ)),
            ContDiffOn ℝ ∞ raw «D».domain →
            (∀ x ∈ «D».domain, ‖raw x‖ ≤ M₀) →
            (∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ x ∈ «D».domain,
              (bslow : ℝ)^j * ‖iteratedFDeriv ℝ j raw x‖ ≤ slowPrice) →
            (∀ x ∈ «D».domain, ∀ a : I, ∀ u : E (dim a), ‖u‖ = 1 →
              ∃ j : Fin (count a),
                γ ≤ inner ℝ ((raw x a).2.1 ((raw x a).1 j)) u) →
          ∀ (coordinates : (z : «D».domain) → (a : I) →
              («D».row z.1).ker ≃L[ℝ] E (dim a))
            (enumeration : (z : «D».domain) → (a : I) →
              Fin (count a) ≃ Fin (((A z).menu (G.labels z a).1).count)),
            (∀ (z : «D».domain) (a : I),
              enumeration z a (label a) = (G.labels z a).2) →
            (∀ (z : «D».domain) (a : I) (j : Fin (count a)),
              (raw z.1 a).1 j = ((A z).menu (G.labels z a).1).column (enumeration z a j)) →
            (∀ (z : «D».domain) (a : I) (H : StrongDual ℝ S),
              (raw z.1 a).2.1 H = coordinates z a («D».projectMean z.1 z.2 H)) →
            (∀ (z : «D».domain) (a : I),
              (raw z.1 a).2.2.1 = (A z).mask (G.labels z a).1) →
            (∀ (z : «D».domain) (a : I),
              (raw z.1 a).2.2.2 = (A z).guard (G.labels z a).1) →
            ForcingJet N v «D».domain «D».domain («D».zeroMeanOffset A) C₀ ∧
            ForcingJet N v «D».domain «D».domain («D».zeroMeanResponse A) Cᵤ ∧
            ∀ (bound C : ℝ), 0 ≤ bound → reserve * (1 + bound) ≤ C →
              ∀ (z : «D».domain) (a : I), (A z).guard (G.labels z a).1 = 1 →
                ∀ H : StrongDual ℝ S, ‖H‖ ≤ bound →
                  0 < (A z).selected 0 C H (G.labels z a).1 (G.labels z a).2 := by
  refine (exists_native_geometry_control_over_material_fibers_with_floor
    (n := n) («ι» := «ι») (M := M) (S := S) count dim label M₀ γ hM₀ hγ).elim
    fun reserve ⟨reservePos, prices⟩ ↦ ⟨reserve, reservePos, fun N slowPrice slowOne ↦
      (prices N slowPrice slowOne).elim fun C₀ ⟨Cᵤ, hC₀, hCᵤ, geometry⟩ ↦
        let purchased := geometry k I (Equiv.refl I) P Kθ
        ⟨C₀, Cᵤ, hC₀, hCᵤ, ?_⟩⟩
  intro site i σ F «D» A G bslow v fit raw smooth bound slow margin coordinates enumeration
    named sameColumn sameRead sameMask sameGuard
  obtain ⟨off, resp, floorPaid⟩ := purchased site i σ F «D» A G bslow v fit raw smooth bound
    slow margin coordinates enumeration named sameColumn sameRead sameMask sameGuard
  exact ⟨off, resp, fun upper C hb hC z a plateau H hH ↦
    lt_of_lt_of_le zero_lt_one (floorPaid upper C hb hC z a plateau H hH)⟩

/-- The same physical pair has a zero-order tensor price before every later kernel grade. -/
theorem exists_physicalMixedSite_demand_norm_bound
    {n : ℕ} {M «ι» κ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [Fintype «ι»]
    (A : BufferedScalarAtlas «ι» n M) :
    ∃ Cₜ : ℝ, 0 ≤ Cₜ ∧
      ∀ (win : MixedPriceGeometry A) (c : «ι» → E n) (s : {t : ℝ // 0 < t})
        (hs : (s : ℝ) ≤ 1) (block : TransferBlock) (g : Reference.Draft.Metric n M)
        (Fstar : M → E (criticalDim n))
        (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fstar)
        (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ) (fine : ℝ) (hfine : 0 ≤ fine)
        (smallFine : 2*fine ≤ blockExponent r/4096) (p : PhysicalIterationState (n:=n) (M:=M))
        (phase : «ι» → κ → E n → ℝ) (wavelength : «ι» → κ → ℝ),
        StandardPhysicalClass (TransferAtlas.ofBufferedScalarAtlas A c s hs) block g Fstar
          p.position ((s:ℝ)*μ) p.amplitude p.width →
        2*(p.width*p.amplitude^block.ε) ≤ A.radius →
        let site := physicalMixedSite A win c s hs block g Fstar hF μ hμ hμ₁ r fine hfine
          smallFine p phase wavelength
        ∀ (i : «ι») (z : E n), z ∈ site.obs i →
          ‖chartTensorField (site.chart i) site.demand.val z‖ ≤ Cₜ := by
  classical
  obtain ⟨P, T, hP, hT₁, obsPrice⟩ := A.exists_native_observation_prices 1
  have hT : 0 ≤ T := zero_le_one.trans hT₁
  refine ⟨tensorAtlasGainCost 0 (Fintype.card «ι») P T 2,
    tensorAtlasGainCost_nonneg 0 (Fintype.card «ι») hP hT (by norm_num), ?_⟩
  intro win c s hs block g Fstar hF μ hμ hμ₁ r fine hfine smallFine p phase wavelength
    standard buffer site i z hz
  let atlas := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let w := p.width * p.amplitude ^ block.ε
  let σ := (s : ℝ) * μ
  let Fn := installedPosition Fstar p.position σ
  let Din := originalTransferDemand g Fn σ p.amplitude
  let K := smoothingKernel n block.grade
  let D₀ := continuousTensorSection Din.val
  let Q := smoothedCorrectionPair block.grade w atlas.part atlas.chart atlas.cutoff p.position Din
  let ob := atlas.chart i
  have hw : 0 < w := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have current : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fn :=
    hF.add (contMDiff_const_rescale p.position p.smooth σ)
  have inputRegular := incoming_tensor_total_contMDiff g Fn current p.positive.ne' Din
    (originalTransferDemand_spec g Fn σ p.amplitude p.positive)
  change 2*w ≤ atlas.radius at buffer
  change z ∈ tsupport (A.nativeCutoffs c s i) at hz
  have htarget : z ∈ ob.target := (atlas.regular i).2.2 hz
  have active := obsPrice c s hs i z hz
  have kernelFacts := smoothingKernel_spec n block.grade
  obtain ⟨_, _, _, _, plateau, centerIn, _, segment⟩ :=
    atlasTaylorWindow_spec atlas.part atlas.chart atlas.cutoff atlas.radius_pos
      (fun j ↦ (atlas.regular j).2.2) atlas.plateau
  have hraw (j : «ι») (hj : j ∈ atlas.part.fintsupport (ob.symm z))
      (k : ℕ) (hk : k ≤ 0) :
      ‖iteratedFDeriv ℝ k
        (nativeConvolution volume K w (maximalTensorInput (atlas.chart j) (atlas.cutoff j) D₀))
        (atlas.chart j (ob.symm z))‖ ≤ (1 : ℝ) * 2 := by
    have kz : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    rw [norm_iteratedFDeriv_zero, one_mul]
    let x := atlas.chart j (ob.symm z)
    have hx := centerIn j (ob.symm z) ((atlas.part.mem_fintsupport_iff _ j).mp hj)
    have samples (y : E n) (hy : y ∈ tsupport K) :
        ‖maximalTensorInput (atlas.chart j) (atlas.cutoff j) D₀ (x - w • y)‖ ≤ 1 := by
      have hyV : x - w • y ∈ atlasTaylorWindow atlas.part atlas.chart j atlas.radius := by
        simpa only [one_smul] using
          segment K kernelFacts.2.2.1 w hw buffer j x hx y hy (1 : ℝ) ⟨zero_le_one, le_rfl⟩
      have cutoff_eq : atlas.cutoff j (x - w • y) = 1 := plateau j hyV
      rw [maximalTensorInput, cutoff_eq, one_smul]
      change ‖maximalTensorCoordinates (atlas.chart j) (continuousTensorSection Din.val)
        (x - w • y)‖ ≤ 1
      rw [← chartTensorField_eq_maximalCoordinates (atlas.chart j) Din.val]
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
        standard.tensor j (x - w • y) hyV 0 (Nat.zero_le _)
    exact (nativeConvolution_value_le volume kernelFacts.1.continuous kernelFacts.2.1
      hw x 1 samples).trans (by
        simpa only [mul_one] using smoothingKernel_L1_le_two n block.grade)
  have model := maximalChartTensorSmoothing_jet_le_of_model atlas.part atlas.chart atlas.maximal
    atlas.subordinate atlas.cutoff (fun j ↦ (atlas.regular j).1)
    (fun j ↦ (atlas.regular j).2.2) ob (atlas.maximal i) htarget
    0 (Fintype.card «ι») hP hT (Finset.card_le_univ _)
    (fun j hj a ha ↦ (active j hj).1 a (by omega))
    (fun j hj k hk hk' ↦ (active j hj).2 k hk (by omega))
    volume (smoothingKernel_spec n block.grade).1 (smoothingKernel_spec n block.grade).2.1
    hw D₀ inputRegular (R := 1) (L := 2) zero_le_one (by norm_num) hraw
  change ‖chartTensorField ob Q.2.val z‖ ≤ _
  have same : chartTensorField ob Q.2.val z =
      maximalTensorCoordinates ob
        (maximalChartTensorSmoothing volume (scaledMomentKernel w K)
          atlas.part atlas.chart atlas.cutoff D₀) z := by
    ext u v
    rfl
  rw [same]
  simpa only [norm_iteratedFDeriv_zero, mul_one] using model

/-- Finite tensor prices for the same physical pair precede the actual block and state. -/
theorem exists_physicalMixedSite_demand_forcingJet_bound
    {n : ℕ} {M «ι» κ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [Fintype «ι»]
    (A : BufferedScalarAtlas «ι» n M) (M₀ N : ℕ) :
    ∃ Cₜ : ℝ, 0 ≤ Cₜ ∧
      ∀ (win : MixedPriceGeometry A) (c : «ι» → E n) (s : {t : ℝ // 0 < t})
        (hs : (s : ℝ) ≤ 1) (block : TransferBlock), block.grade = M₀ →
      ∀ (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
        (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fstar)
        (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ) (fine : ℝ) (hfine : 0 ≤ fine)
        (smallFine : 2*fine ≤ blockExponent r/4096) (p : PhysicalIterationState (n:=n) (M:=M))
        (phase : «ι» → κ → E n → ℝ) (wavelength : «ι» → κ → ℝ),
        StandardPhysicalClass (TransferAtlas.ofBufferedScalarAtlas A c s hs) block g Fstar
          p.position ((s:ℝ)*μ) p.amplitude p.width →
        2*(p.width*p.amplitude^block.ε) ≤ A.radius →
        let site := physicalMixedSite A win c s hs block g Fstar hF μ hμ hμ₁ r fine hfine
          smallFine p phase wavelength
        ∀ (v : {t : ℝ // 0 < t}), (v : ℝ) ≤ p.width*p.amplitude^block.ε → ∀ i : «ι»,
          ForcingJet N v (site.chart i).target (site.obs i)
            (chartTensorField (site.chart i) site.demand.val) Cₜ := by
  classical
  obtain ⟨P, T, hP, hT₁, obsPrice⟩ := A.exists_native_observation_prices (N+1)
  have hT : 0 ≤ T := zero_le_one.trans hT₁
  let K := smoothingKernel n M₀
  let cost (j : ℕ) := tensorAtlasGainCost j (Fintype.card «ι») P T (kernelJetBudget volume K j)
  have kernelNonneg (j : ℕ) : 0 ≤ kernelJetBudget volume K j :=
    Finset.sum_nonneg (fun _ _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
  have costNonneg (j : ℕ) : 0 ≤ cost j :=
    tensorAtlasGainCost_nonneg j (Fintype.card «ι») hP hT (kernelNonneg j)
  let Cₜ := ∑ j ∈ Finset.range (N+1), cost j
  have hCₜ : 0 ≤ Cₜ := Finset.sum_nonneg (fun j _ ↦ costNonneg j)
  refine ⟨Cₜ, hCₜ, ?_⟩
  intro win c s hs block hgrade g Fstar hF μ hμ hμ₁ r fine hfine smallFine p phase wavelength
    standard buffer site v fit i
  let atlas := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let w := p.width * p.amplitude ^ block.ε
  let σ := (s : ℝ) * μ
  let Fn := installedPosition Fstar p.position σ
  let Din := originalTransferDemand g Fn σ p.amplitude
  let D₀ := continuousTensorSection Din.val
  let ob := atlas.chart i
  let Q := smoothedCorrectionPair block.grade w atlas.part atlas.chart atlas.cutoff p.position Din
  have hw : 0 < w := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have hw₁ : w ≤ 1 := calc
    w ≤ p.width * 1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one p.positive.le p.small.le block.ε_pos.le) p.width_pos.le
    _ ≤ 1 := by simpa only [mul_one] using p.width_le_one
  have current : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fn :=
    hF.add (contMDiff_const_rescale p.position p.smooth σ)
  have inputRegular := incoming_tensor_total_contMDiff g Fn current p.positive.ne' Din
    (originalTransferDemand_spec g Fn σ p.amplitude p.positive)
  have outputRegular := (smoothedCorrectionPair_spec block.grade w atlas.part atlas.chart
    atlas.maximal atlas.subordinate atlas.cutoff (fun a ↦ (atlas.regular a).1)
    (fun a ↦ (atlas.regular a).2.1) (fun a ↦ (atlas.regular a).2.2)
    p.position p.smooth Din inputRegular).2.2.2
  have whole := chartTensorField_contDiffOn ob (atlas.maximal i) Q.2.val outputRegular
  have same : chartTensorField ob Q.2.val =
      maximalTensorCoordinates ob (maximalChartTensorSmoothing volume (scaledMomentKernel w K)
        atlas.part atlas.chart atlas.cutoff D₀) := by
    refine (congrArg (fun m : ℕ ↦ chartTensorField ob
      (smoothedCorrectionPair m w atlas.part atlas.chart atlas.cutoff p.position Din).2.val)
      hgrade).trans ?_
    funext x
    ext a b
    rfl
  change 2*w ≤ atlas.radius at buffer
  change (v : ℝ) ≤ w at fit
  change ForcingJet N v ob.target (site.obs i) (chartTensorField ob Q.2.val) Cₜ
  refine ⟨whole, whole.of_le (by simp), hCₜ, ?_⟩
  intro j hj z hz
  change z ∈ tsupport (A.nativeCutoffs c s i) at hz
  have htarget : z ∈ ob.target := (atlas.regular i).2.2 hz
  have active := obsPrice c s hs i z hz
  have gainKernelFacts := smoothingKernel_spec n M₀
  obtain ⟨innerOpen, outerOpen, _, _, plateau, centerIn, _, segment⟩ :=
    atlasTaylorWindow_spec atlas.part atlas.chart atlas.cutoff atlas.radius_pos
      (fun a ↦ (atlas.regular a).2.2) atlas.plateau
  have hraw (a : «ι») (ha : a ∈ atlas.part.fintsupport (ob.symm z))
      (k : ℕ) (hk : k ≤ j) :
      ‖iteratedFDeriv ℝ k
        (nativeConvolution volume K w (maximalTensorInput (atlas.chart a) (atlas.cutoff a) D₀))
        (atlas.chart a (ob.symm z))‖ ≤ (w⁻¹)^j * kernelJetBudget volume K j := by
    have buffered (x : E n) (hx : x ∈ atlasTaylorWindow atlas.part atlas.chart a (atlas.radius / 2))
        (y : E n) (hy : y ∈ tsupport K) :
        x - w • y ∈ atlasTaylorWindow atlas.part atlas.chart a atlas.radius := by
      simpa only [one_smul] using
        segment K gainKernelFacts.2.2.1 w hw buffer a x hx y hy (1 : ℝ) ⟨zero_le_one, le_rfl⟩
    have sourceZero (x : E n) (hx : x ∈ atlasTaylorWindow atlas.part atlas.chart a atlas.radius) :
        ‖iteratedFDeriv ℝ 0 (maximalTensorInput (atlas.chart a) (atlas.cutoff a) D₀) x‖ ≤ 1 := by
      have cutoff_eq : atlas.cutoff a x = 1 := plateau a hx
      rw [norm_iteratedFDeriv_zero, maximalTensorInput, cutoff_eq, one_smul]
      change ‖maximalTensorCoordinates (atlas.chart a) (continuousTensorSection Din.val) x‖ ≤ 1
      rw [← chartTensorField_eq_maximalCoordinates (atlas.chart a) Din.val]
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
        standard.tensor a x hx 0 (Nat.zero_le _)
    have native := smoothingKernel_high_jet_bound n M₀ 0 k hw
      (innerOpen a) (outerOpen a)
      (maximalTensorInput_contDiff (atlas.maximal a) (atlas.regular a).1
        (atlas.regular a).2.2 («D» := D₀) inputRegular).contDiffOn
      buffered (zero_le_one : (0 : ℝ) ≤ 1) sourceZero
      (centerIn a (ob.symm z) ((atlas.part.mem_fintsupport_iff _ a).mp ha))
    have below : (∫ y, ‖iteratedFDeriv ℝ k K y‖) ≤ kernelJetBudget volume K j :=
      Finset.single_le_sum (f := fun l ↦ ∫ y, ‖iteratedFDeriv ℝ l K y‖)
        (fun l _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    calc
      _ ≤ (w⁻¹)^k * (∫ y, ‖iteratedFDeriv ℝ k K y‖) := by
        simpa only [Nat.add_zero, one_mul] using native
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ ((one_le_inv₀ hw).2 hw₁) hk) below
        (integral_nonneg (fun _ ↦ norm_nonneg _)) (pow_nonneg (inv_nonneg.mpr hw.le) _)
  have model := maximalChartTensorSmoothing_jet_le_of_model atlas.part atlas.chart atlas.maximal
    atlas.subordinate atlas.cutoff (fun a ↦ (atlas.regular a).1)
    (fun a ↦ (atlas.regular a).2.2) ob (atlas.maximal i) htarget
    j (Fintype.card «ι») hP hT (Finset.card_le_univ _)
    (fun a ha k hk ↦ (active a ha).1 k (by omega))
    (fun a ha k hk hk' ↦ (active a ha).2 k hk (by omega))
    volume (smoothingKernel_spec n M₀).1 (smoothingKernel_spec n M₀).2.1 hw D₀ inputRegular
    (R := (w⁻¹)^j) (L := kernelJetBudget volume K j)
    (pow_nonneg (inv_nonneg.mpr hw.le) j) (kernelNonneg j) hraw
  have bound : ‖iteratedFDeriv ℝ j (chartTensorField ob Q.2.val) z‖ ≤ cost j * (w⁻¹)^j := by
    rw [same]
    exact model
  calc
    (v : ℝ)^j * ‖iteratedFDeriv ℝ j (chartTensorField ob Q.2.val) z‖
        ≤ w^j * (cost j * (w⁻¹)^j) :=
      mul_le_mul (pow_le_pow_left₀ v.property.le fit j) bound (norm_nonneg _) (pow_nonneg hw.le j)
    _ = cost j := by
      rw [mul_left_comm (w^j) (cost j) _, ← mul_pow, mul_inv_cancel₀ hw.ne', one_pow, mul_one]
    _ ≤ Cₜ := Finset.single_le_sum (f := cost) (fun k _ ↦ costNonneg k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

open scoped NNReal in
/-- Prepay the actual broad material scalar and primitive fee before the physical block. -/
theorem SpatialGaussianFamily.exists_uniform_physical_zeroMean_prices
    {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] {Kθ : Set P}
    (atlas : BufferedScalarAtlas «ι» n M) (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (count dim : I → ℕ) (label : (a : I) → Fin (count a))
    (M₀ γ : ℝ) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) :
    ∃ scalar : ℝ, 0 < scalar ∧
      ∀ (r m : ℕ) (slowPrice : ℝ), 1 ≤ slowPrice →
        let kernelGrade := Checks.outputGrade (blockExponent r)
        let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc + 3
        ∃ unit : ℝ≥0,
          ∀ (win : MixedPriceGeometry atlas) (c : «ι» → E n) (s : {t : ℝ // 0 < t})
            (hs : (s : ℝ) ≤ 1) (B : ℕ → TransferBlock),
            (B r).grade = kernelGrade → (B r).ε = blockExponent r / 2048 →
          ∀ (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
            (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fstar)
            (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (fine : ℝ) (hfine : 0 ≤ fine)
            (smallFine : 2*fine ≤ blockExponent r/4096)
            (p : PhysicalIterationState (n:=n) (M:=M))
            (phase : «ι» → (ℕ ⊕ ℕ) → E n → ℝ) (wavelength : «ι» → (ℕ ⊕ ℕ) → ℝ),
            PhysicalIterationStandard atlas c s hs B g Fstar ((s:ℝ)*μ) r p →
            2*(p.width*p.amplitude^(B r).ε) ≤ atlas.radius →
            let site := physicalMixedSite atlas win c s hs (B r) g Fstar hF μ hμ hμ₁ r fine hfine
              smallFine p phase wavelength
            let v : {t : ℝ // 0 < t} :=
              ⟨Real.sqrt (p.amplitude ^ blockExponent r),
                Real.sqrt_pos.2 (Real.rpow_pos_of_pos p.positive _)⟩
            ∀ (i : «ι») («D» : NormalMeanChart S k site.G (site.chart i) site.slope),
              «D».stress = stress →
            ∀ (A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ)
              (G : SpatialGaussianFamily A I)
              (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
              (bslow : {t : ℝ // 0 < t}), (v : ℝ) ≤ bslow →
            ∀ raw : E n → (a : I) →
                (Fin (count a) → StrongDual ℝ S) ×
                  ((StrongDual ℝ S →L[ℝ] E (dim a)) × (ℝ × ℝ)),
              ContDiffOn ℝ ∞ raw «D».domain →
              (∀ x ∈ «D».domain, ‖raw x‖ ≤ M₀) →
              (∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ x ∈ «D».domain,
                (bslow : ℝ)^j * ‖iteratedFDeriv ℝ j raw x‖ ≤ slowPrice) →
              (∀ x ∈ «D».domain, ∀ a : I, ∀ u : E (dim a), ‖u‖ = 1 →
                ∃ j : Fin (count a),
                  γ ≤ inner ℝ ((raw x a).2.1 ((raw x a).1 j)) u) →
            ∀ (coordinates : (z : «D».domain) → (a : I) →
                («D».row z.1).ker ≃L[ℝ] E (dim a))
              (enumeration : (z : «D».domain) → (a : I) →
                Fin (count a) ≃ Fin (((A z).menu (G.labels z a).1).count)),
              (∀ (z : «D».domain) (a : I), enumeration z a (label a) = (G.labels z a).2) →
              (∀ (z : «D».domain) (a : I) (j : Fin (count a)),
                (raw z.1 a).1 j = ((A z).menu (G.labels z a).1).column (enumeration z a j)) →
              (∀ (z : «D».domain) (a : I) (H : StrongDual ℝ S),
                (raw z.1 a).2.1 H = coordinates z a («D».projectMean z.1 z.2 H)) →
              (∀ (z : «D».domain) (a : I), (raw z.1 a).2.2.1 = (A z).mask (G.labels z a).1) →
              (∀ (z : «D».domain) (a : I), (raw z.1 a).2.2.2 = (A z).guard (G.labels z a).1) →
              ForcingJet N v «D».domain («D».domain ∩ site.obs i)
                («D».materialMeanDifference A (G.table pol) site.demand scalar 0) (unit : ℝ) ∧
              (∀ (z : «D».domain), z.1 ∈ site.obs i → ∀ a : I,
                (A z).guard (G.labels z a).1 = 1 →
                0 < (A z).selected 0 scalar («D».readGlobalMeanTensor site.demand z.1)
                  (G.labels z a).1 (G.labels z a).2) ∧
              (unit : ℝ) ≤ (unit : ℝ) * site.δ ^ (-1 : ℝ) := by
  classical
  obtain ⟨reserve, reservePos, geometryPrices⟩ :=
    SpatialGaussianFamily.exists_uniform_zeroMean_control_of_native_data
      (n := n) (k := k) («ι» := «ι») (M := M) (S := S) (P := P) (Kθ := Kθ)
      count dim label M₀ γ hM₀ hγ
  obtain ⟨Cₜ, hCₜ, lowPrice⟩ :=
    exists_physicalMixedSite_demand_norm_bound (κ := ℕ ⊕ ℕ) atlas
  let cap := ‖integerFeedbackStressRead stress‖ * Cₜ
  have capNonneg : 0 ≤ cap := mul_nonneg (ContinuousLinearMap.opNorm_nonneg (integerFeedbackStressRead stress)) hCₜ
  let scalar := reserve * (1 + cap)
  have scalarPos : 0 < scalar := mul_pos reservePos (add_pos_of_pos_of_nonneg zero_lt_one capNonneg)
  refine ⟨scalar, scalarPos, ?_⟩
  intro r m slowPrice slowOne kernelGrade N
  obtain ⟨C₀, Cᵤ, hC₀, hCᵤ, geometry⟩ := geometryPrices N slowPrice slowOne
  obtain ⟨Eₙ, hEₙ, highPrice⟩ :=
    exists_physicalMixedSite_demand_forcingJet_bound (κ := ℕ ⊕ ℕ) atlas kernelGrade N
  let unit : ℝ≥0 := ⟨|scalar| * C₀ + (2 : ℝ)^N * Cᵤ * (‖integerFeedbackStressRead stress‖ * Eₙ),
    add_nonneg (mul_nonneg (abs_nonneg _) hC₀)
      (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N) hCᵤ)
        (mul_nonneg (ContinuousLinearMap.opNorm_nonneg (integerFeedbackStressRead stress)) hEₙ))⟩
  refine ⟨unit, ?_⟩
  intro win c s hs B hgrade exponent g Fstar hF μ hμ hμ₁ fine hfine smallFine
    p phase wavelength standard buffer site v i «D» sameStress A G pol bslow fitSlow raw
    rawSmooth rawNorm rawJets margin coordinates enumeration named sameColumn sameRead sameMask sameGuard
  obtain ⟨off, resp, positive⟩ := geometry site i site.slope site.G «D» A G bslow v fitSlow
    raw rawSmooth rawNorm rawJets margin coordinates enumeration named sameColumn sameRead sameMask sameGuard
  have expo : p.incomingExponent + (B r).ε ≤ blockExponent r * (1 / 2 : ℝ) := by
    linarith only [standard.feedback_margin exponent, physicalFeedbackMargin_pos r]
  have fit : (v : ℝ) ≤ p.width * p.amplitude ^ (B r).ε := by
    change Real.sqrt (p.amplitude ^ blockExponent r) ≤
      p.amplitude ^ p.incomingExponent * p.amplitude ^ (B r).ε
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul p.positive.le, ← Real.rpow_add p.positive]
    exact Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le expo
  have high := highPrice win c s hs (B r) hgrade g Fstar hF μ hμ hμ₁ r fine hfine
    smallFine p phase wavelength standard.1 buffer v fit i
  have low := lowPrice win c s hs (B r) g Fstar hF μ hμ hμ₁ r fine hfine
    smallFine p phase wavelength standard.1 buffer
  let Z := «D».domain ∩ site.obs i
  have inside : Z ⊆ «D».domain := fun _ hx ↦ hx.1
  have narrow {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {f : E n → V} {fee : ℝ} (paid : ForcingJet N v «D».domain «D».domain f fee) :
      ForcingJet N v «D».domain Z f fee :=
    ⟨paid.smooth, paid.budget.1, paid.budget.2.1, fun j hj x hx ↦ paid.budget.2.2 j hj x (inside hx)⟩
  have target : ForcingJet N v «D».domain Z (chartTensorField (site.chart i) site.demand.val) Eₙ :=
    ⟨high.smooth.mono «D».inside, high.budget.1.mono «D».inside, high.budget.2.1,
      fun j hj x hx ↦ high.budget.2.2 j hj x hx.2⟩
  have difference := (G.table pol).zeroDifference_forcingJet_of_offset_response
    site.demand scalar N v Z inside C₀ Cᵤ Eₙ (narrow off) (narrow resp) target
  rw [sameStress] at difference
  refine ⟨difference, ?_, ?_⟩
  · intro z hz a plateau
    apply positive cap scalar capNonneg le_rfl z a plateau («D».readGlobalMeanTensor site.demand z.1)
    rw [«D».readGlobalMeanTensor_eq_fixedStressRead site.demand, Function.comp_apply, sameStress]
    exact ((integerFeedbackStressRead stress).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (low i z.1 hz) (ContinuousLinearMap.opNorm_nonneg (integerFeedbackStressRead stress)))
  · have hδ : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
    have hδ₁ : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
    have hδgain : (1 : ℝ) ≤ site.δ ^ (-1 : ℝ) := by
      simpa only [Real.rpow_zero] using
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by norm_num : (-1 : ℝ) ≤ 0))
    calc
      (unit : ℝ) = (unit : ℝ) * 1 := (mul_one _).symm
      _ ≤ (unit : ℝ) * site.δ ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left hδgain unit.property

open scoped NNReal in
/-- Prepay one scalar and the affine material primitive for retuned targets on the
original finite templates. A zeroth target bound fixes the scalar before the
spatial order, prices, reached state, or target is chosen. -/
theorem SpatialGaussianFamily.exists_prepaid_retuned_zeroMean_prices
    {n : ℕ} {«ι» M T : Type*} {S : Type} [Fintype «ι»] [Fintype T]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (I : T → Type uMTJLabel) [∀ t, Fintype (I t)]
    (count dim : (t : T) → I t → ℕ) (label : (t : T) → (a : I t) → Fin (count t a))
    (M₀ γ : T → ℝ) (hM₀ : ∀ t, 0 ≤ M₀ t) (hγ : ∀ t, 0 < γ t)
    (targetBound : ℝ) (targetBoundNN : 0 ≤ targetBound) :
    ∃ scalar : ℝ, 0 < scalar ∧
      ∀ (N : ℕ) (slowPrice : T → ℝ), (∀ t, 1 ≤ slowPrice t) →
      ∀ (targetFee : ℝ), 0 ≤ targetFee → ∃ unit : ℝ≥0,
          ∀ (t : T) (k : ℕ) (J : Type uMTJActualLabel) [Fintype J] (names : I t ≃ J)
            (P : Type uMTJAngle) [NormedAddCommGroup P] [NormedSpace ℝ P]
            [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (Kθ : Set P)
            (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (v : {r : ℝ // 0 < r})
            (i : «ι») («D» : NormalMeanChart S k site.G (site.chart i) site.slope),
              «D».stress = stress →
            ∀ (A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ)
              (G : SpatialGaussianFamily A J)
              (pol : ∀ j : J, GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j))
              (bslow : {t : ℝ // 0 < t}), (v : ℝ) ≤ bslow →
            ∀ raw : E n → (a : I t) →
                (Fin (count t a) → StrongDual ℝ S) ×
                  ((StrongDual ℝ S →L[ℝ] E (dim t a)) × (ℝ × ℝ)),
              ContDiffOn ℝ ∞ raw «D».domain →
              (∀ x ∈ «D».domain, ‖raw x‖ ≤ M₀ t) →
              (∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ x ∈ «D».domain,
                (bslow : ℝ)^j * ‖iteratedFDeriv ℝ j raw x‖ ≤ slowPrice t) →
              (∀ x ∈ «D».domain, ∀ a : I t, ∀ u : E (dim t a), ‖u‖ = 1 →
                ∃ j : Fin (count t a),
                  γ t ≤ inner ℝ ((raw x a).2.1 ((raw x a).1 j)) u) →
            ∀ (coordinates : (z : «D».domain) → (a : I t) →
                («D».row z.1).ker ≃L[ℝ] E (dim t a))
              (enumeration : (z : «D».domain) → (a : I t) →
                Fin (count t a) ≃ Fin (((A z).menu (G.labels z (names a)).1).count)),
              (∀ (z : «D».domain) (a : I t), enumeration z a (label t a) = (G.labels z (names a)).2) →
              (∀ (z : «D».domain) (a : I t) (j : Fin (count t a)),
                (raw z.1 a).1 j = ((A z).menu (G.labels z (names a)).1).column (enumeration z a j)) →
              (∀ (z : «D».domain) (a : I t) (H : StrongDual ℝ S),
                (raw z.1 a).2.1 H = coordinates z a («D».projectMean z.1 z.2 H)) →
              (∀ (z : «D».domain) (a : I t), (raw z.1 a).2.2.1 = (A z).mask (G.labels z (names a)).1) →
              (∀ (z : «D».domain) (a : I t), (raw z.1 a).2.2.2 = (A z).guard (G.labels z (names a)).1) →
            ∀ (Z : Set (E n)), Z ⊆ «D».domain →
            ∀ (H : SymmetricTensorSection (I := 𝓘(ℝ, E n)) (M := M)),
              (∀ z ∈ Z,
                ‖chartTensorField (site.chart i) H.val z‖ ≤ targetBound) →
              ForcingJet N v «D».domain Z
                (chartTensorField (site.chart i) H.val) targetFee →
              ForcingJet N v «D».domain Z
                («D».materialMeanDifference A (G.table pol) H scalar 0) (unit : ℝ) ∧
              (∀ (z : «D».domain), z.1 ∈ Z → ∀ a : I t,
                (A z).guard (G.labels z (names a)).1 = 1 →
                1 ≤ (A z).selected 0 scalar («D».readGlobalMeanTensor H z.1)
                  (G.labels z (names a)).1 (G.labels z (names a)).2) ∧
              (unit : ℝ) ≤ (unit : ℝ) * site.δ ^ (-1 : ℝ) := by
  classical
  have buy (t : T) :
      ∃ reserve : ℝ, 0 < reserve ∧
        ∀ (order : ℕ) (price : ℝ), 1 ≤ price →
          ∃ C₀ Cᵤ : ℝ, 0 ≤ C₀ ∧ 0 ≤ Cᵤ ∧
            ∀ (k : ℕ) (J : Type uMTJActualLabel) [Fintype J] (names : I t ≃ J)
              (P : Type uMTJAngle), _ :=
    exists_native_geometry_control_over_material_fibers_with_floor
      (n := n) («ι» := «ι») (M := M) (S := S)
      (count t) (dim t) (label t) (M₀ t) (γ t) (hM₀ t) (hγ t)
  choose reserve hReserve geometryPrices using buy
  let cap := ‖integerFeedbackStressRead stress‖ * targetBound
  have capNonneg : 0 ≤ cap :=
    mul_nonneg (ContinuousLinearMap.opNorm_nonneg (integerFeedbackStressRead stress)) targetBoundNN
  let R : ℝ := 1 + ∑ t : T, reserve t
  have sumNonneg : 0 ≤ ∑ t : T, reserve t :=
    Finset.sum_nonneg (fun t _ ↦ (hReserve t).le)
  have Rpos : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one sumNonneg
  have hRt (t : T) : reserve t ≤ R := by
    have h : reserve t ≤ ∑ u : T, reserve u :=
      Finset.single_le_sum (f := reserve) (fun u _ ↦ (hReserve u).le) (Finset.mem_univ t)
    dsimp only [R]
    linarith only [h]
  let scalar := R * (1 + cap)
  have scalarPos : 0 < scalar := mul_pos Rpos (add_pos_of_pos_of_nonneg zero_lt_one capNonneg)
  have paidScalar (t : T) : reserve t * (1 + cap) ≤ scalar :=
    mul_le_mul_of_nonneg_right (hRt t) (add_nonneg zero_le_one capNonneg)
  refine ⟨scalar, scalarPos, ?_⟩
  intro N slowPrice slowOne targetFee targetFeeNN
  choose C₀ Cᵤ hC₀ hCᵤ geometry using (fun t : T ↦ geometryPrices t N (slowPrice t) (slowOne t))
  let fee (t : T) : ℝ :=
    |scalar| * C₀ t + (2 : ℝ)^N * Cᵤ t * (‖integerFeedbackStressRead stress‖ * targetFee)
  have feeNonneg (t : T) : 0 ≤ fee t :=
    add_nonneg (mul_nonneg (abs_nonneg _) (hC₀ t))
      (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N) (hCᵤ t))
        (mul_nonneg (ContinuousLinearMap.opNorm_nonneg (integerFeedbackStressRead stress)) targetFeeNN))
  let unit : ℝ≥0 := ⟨∑ t : T, fee t, Finset.sum_nonneg (fun t _ ↦ feeNonneg t)⟩
  have paidFee (t : T) : fee t ≤ (unit : ℝ) :=
    Finset.single_le_sum (f := fee) (fun u _ ↦ feeNonneg u) (Finset.mem_univ t)
  refine ⟨unit, ?_⟩
  intro t k J _ names P _ _ _ _ _ Kθ site v i «D» sameStress A G pol bslow fitSlow
    raw rawSmooth rawNorm rawJets margin coordinates enumeration named sameColumn sameRead sameMask sameGuard
    Z inside H low target
  obtain ⟨off, resp, positive⟩ := geometry t k J names P Kθ site i site.slope site.G «D» A G
    bslow v fitSlow raw rawSmooth rawNorm rawJets margin coordinates enumeration named sameColumn
    sameRead sameMask sameGuard
  have narrow {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {f : E n → V} {fee : ℝ} (paid : ForcingJet N v «D».domain «D».domain f fee) :
      ForcingJet N v «D».domain Z f fee :=
    ⟨paid.smooth, paid.budget.1, paid.budget.2.1, fun j hj x hx ↦ paid.budget.2.2 j hj x (inside hx)⟩
  have difference := (G.table pol).zeroDifference_forcingJet_of_offset_response
    H scalar N v Z inside (C₀ t) (Cᵤ t) targetFee (narrow off) (narrow resp) target
  rw [sameStress] at difference
  refine ⟨difference.increase (paidFee t), ?_, ?_⟩
  · intro z hz a plateau
    apply positive cap scalar capNonneg (paidScalar t) z a plateau
      («D».readGlobalMeanTensor H z.1)
    rw [«D».readGlobalMeanTensor_eq_fixedStressRead H, Function.comp_apply, sameStress]
    exact ((integerFeedbackStressRead stress).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (low z.1 hz) (ContinuousLinearMap.opNorm_nonneg (integerFeedbackStressRead stress)))
  · have hδ : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
    have hδ₁ : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
    have hδgain : (1 : ℝ) ≤ site.δ ^ (-1 : ℝ) := by
      simpa only [Real.rpow_zero] using
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ₁ (by norm_num : (-1 : ℝ) ≤ 0))
    calc
      (unit : ℝ) = (unit : ℝ) * 1 := (mul_one _).symm
      _ ≤ (unit : ℝ) * site.δ ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left hδgain unit.property


open scoped NNReal in
/-- The same early scalar and primitive fee give a unit lower bound at each guarded slot. -/
theorem SpatialGaussianFamily.exists_uniform_physical_zeroMean_prices_of_templates_with_floor
    {n : ℕ} {«ι» M T : Type*} {S : Type} [Fintype «ι»] [Fintype T]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (atlas : BufferedScalarAtlas «ι» n M) (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (I : T → Type uMTJLabel) [∀ t, Fintype (I t)]
    (count dim : (t : T) → I t → ℕ) (label : (t : T) → (a : I t) → Fin (count t a))
    (M₀ γ : T → ℝ) (hM₀ : ∀ t, 0 ≤ M₀ t) (hγ : ∀ t, 0 < γ t) :
    ∃ scalar : ℝ, 0 < scalar ∧
      ∀ (r m : ℕ) (slowPrice : T → ℝ), (∀ t, 1 ≤ slowPrice t) →
        let kernelGrade := Checks.outputGrade (blockExponent r)
        let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc + 3
        ∃ unit : ℝ≥0,
          ∀ (t : T) (k : ℕ) (J : Type uMTJActualLabel) [Fintype J] (names : I t ≃ J)
            (P : Type uMTJAngle) [NormedAddCommGroup P] [NormedSpace ℝ P]
            [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (Kθ : Set P)
            (win : MixedPriceGeometry atlas) (c : «ι» → E n) (s : {t : ℝ // 0 < t})
            (hs : (s : ℝ) ≤ 1) (B : ℕ → TransferBlock),
            (B r).grade = kernelGrade → (B r).ε = blockExponent r / 2048 →
          ∀ (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
            (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fstar)
            (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (fine : ℝ) (hfine : 0 ≤ fine)
            (smallFine : 2*fine ≤ blockExponent r/4096)
            (p : PhysicalIterationState (n:=n) (M:=M))
            (phase : «ι» → (ℕ ⊕ ℕ) → E n → ℝ) (wavelength : «ι» → (ℕ ⊕ ℕ) → ℝ),
            PhysicalIterationStandard atlas c s hs B g Fstar ((s:ℝ)*μ) r p →
            2*(p.width*p.amplitude^(B r).ε) ≤ atlas.radius →
            let site := physicalMixedSite atlas win c s hs (B r) g Fstar hF μ hμ hμ₁ r fine hfine
              smallFine p phase wavelength
            let v : {t : ℝ // 0 < t} :=
              ⟨Real.sqrt (p.amplitude ^ blockExponent r),
                Real.sqrt_pos.2 (Real.rpow_pos_of_pos p.positive _)⟩
            ∀ (i : «ι») («D» : NormalMeanChart S k site.G (site.chart i) site.slope),
              «D».stress = stress →
            ∀ (A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ)
              (G : SpatialGaussianFamily A J)
              (pol : ∀ j : J, GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j))
              (bslow : {t : ℝ // 0 < t}), (v : ℝ) ≤ bslow →
            ∀ raw : E n → (a : I t) →
                (Fin (count t a) → StrongDual ℝ S) ×
                  ((StrongDual ℝ S →L[ℝ] E (dim t a)) × (ℝ × ℝ)),
              ContDiffOn ℝ ∞ raw «D».domain →
              (∀ x ∈ «D».domain, ‖raw x‖ ≤ M₀ t) →
              (∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ x ∈ «D».domain,
                (bslow : ℝ)^j * ‖iteratedFDeriv ℝ j raw x‖ ≤ slowPrice t) →
              (∀ x ∈ «D».domain, ∀ a : I t, ∀ u : E (dim t a), ‖u‖ = 1 →
                ∃ j : Fin (count t a),
                  γ t ≤ inner ℝ ((raw x a).2.1 ((raw x a).1 j)) u) →
            ∀ (coordinates : (z : «D».domain) → (a : I t) →
                («D».row z.1).ker ≃L[ℝ] E (dim t a))
              (enumeration : (z : «D».domain) → (a : I t) →
                Fin (count t a) ≃ Fin (((A z).menu (G.labels z (names a)).1).count)),
              (∀ (z : «D».domain) (a : I t), enumeration z a (label t a) = (G.labels z (names a)).2) →
              (∀ (z : «D».domain) (a : I t) (j : Fin (count t a)),
                (raw z.1 a).1 j = ((A z).menu (G.labels z (names a)).1).column (enumeration z a j)) →
              (∀ (z : «D».domain) (a : I t) (H : StrongDual ℝ S),
                (raw z.1 a).2.1 H = coordinates z a («D».projectMean z.1 z.2 H)) →
              (∀ (z : «D».domain) (a : I t), (raw z.1 a).2.2.1 = (A z).mask (G.labels z (names a)).1) →
              (∀ (z : «D».domain) (a : I t), (raw z.1 a).2.2.2 = (A z).guard (G.labels z (names a)).1) →
              ForcingJet N v «D».domain («D».domain ∩ site.obs i)
                («D».materialMeanDifference A (G.table pol) site.demand scalar 0) (unit : ℝ) ∧
              (∀ (z : «D».domain), z.1 ∈ site.obs i → ∀ a : I t,
                (A z).guard (G.labels z (names a)).1 = 1 →
                1 ≤ (A z).selected 0 scalar («D».readGlobalMeanTensor site.demand z.1)
                  (G.labels z (names a)).1 (G.labels z (names a)).2) ∧
              (unit : ℝ) ≤ (unit : ℝ) * site.δ ^ (-1 : ℝ) := by
  obtain ⟨Cₜ, hCₜ, lowPrice⟩ :=
    exists_physicalMixedSite_demand_norm_bound (κ := ℕ ⊕ ℕ) atlas
  obtain ⟨scalar, scalarPos, stages⟩ :=
    SpatialGaussianFamily.exists_prepaid_retuned_zeroMean_prices (n := n) («ι» := «ι») (M := M)
      stress I count dim label M₀ γ hM₀ hγ Cₜ hCₜ
  refine ⟨scalar, scalarPos, ?_⟩
  intro r m slowPrice slowOne kernelGrade N
  obtain ⟨Eₙ, hEₙ, highPrice⟩ :=
    exists_physicalMixedSite_demand_forcingJet_bound (κ := ℕ ⊕ ℕ) atlas kernelGrade N
  obtain ⟨unit, all⟩ := stages N slowPrice slowOne Eₙ hEₙ
  refine ⟨unit, ?_⟩
  intro t k J _ names P _ _ _ _ _ Kθ win c s hs B hgrade exponent g Fstar hF μ hμ hμ₁ fine
    hfine smallFine p phase wavelength standard buffer site v i «D» sameStress A G pol bslow fitSlow
    raw rawSmooth rawNorm rawJets margin coordinates enumeration named sameColumn sameRead sameMask sameGuard
  have expo : p.incomingExponent + (B r).ε ≤ blockExponent r * (1 / 2 : ℝ) := by
    linarith only [standard.feedback_margin exponent, physicalFeedbackMargin_pos r]
  have fit : (v : ℝ) ≤ p.width * p.amplitude ^ (B r).ε := by
    change Real.sqrt (p.amplitude ^ blockExponent r) ≤
      p.amplitude ^ p.incomingExponent * p.amplitude ^ (B r).ε
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul p.positive.le, ← Real.rpow_add p.positive]
    exact Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le expo
  have high := highPrice win c s hs (B r) hgrade g Fstar hF μ hμ hμ₁ r fine hfine
    smallFine p phase wavelength standard.1 buffer v fit i
  have low := lowPrice win c s hs (B r) g Fstar hF μ hμ hμ₁ r fine hfine
    smallFine p phase wavelength standard.1 buffer
  have target : ForcingJet N v «D».domain («D».domain ∩ site.obs i)
      (chartTensorField (site.chart i) site.demand.val) Eₙ :=
    ⟨high.smooth.mono «D».inside, high.budget.1.mono «D».inside, high.budget.2.1,
      fun j hj x hx ↦ high.budget.2.2 j hj x hx.2⟩
  obtain ⟨forcing, floor, reserve⟩ := all t k J names P Kθ site v i «D» sameStress A G pol bslow fitSlow
    raw rawSmooth rawNorm rawJets margin coordinates enumeration named sameColumn sameRead sameMask sameGuard
    («D».domain ∩ site.obs i) inter_subset_left site.demand (fun z hz ↦ low i z hz.2) target
  exact ⟨forcing, fun z hz ↦ floor z ⟨z.2, hz⟩, reserve⟩

open scoped NNReal in
/-- One early original scalar and primitive fee for all admitted finite material templates. -/
theorem SpatialGaussianFamily.exists_uniform_physical_zeroMean_prices_of_templates
    {n : ℕ} {«ι» M T : Type*} {S : Type} [Fintype «ι»] [Fintype T]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (atlas : BufferedScalarAtlas «ι» n M) (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (I : T → Type uMTJLabel) [∀ t, Fintype (I t)]
    (count dim : (t : T) → I t → ℕ) (label : (t : T) → (a : I t) → Fin (count t a))
    (M₀ γ : T → ℝ) (hM₀ : ∀ t, 0 ≤ M₀ t) (hγ : ∀ t, 0 < γ t) :
    ∃ scalar : ℝ, 0 < scalar ∧
      ∀ (r m : ℕ) (slowPrice : T → ℝ), (∀ t, 1 ≤ slowPrice t) →
        let kernelGrade := Checks.outputGrade (blockExponent r)
        let N := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc + 3
        ∃ unit : ℝ≥0,
          ∀ (t : T) (k : ℕ) (J : Type uMTJActualLabel) [Fintype J] (names : I t ≃ J)
            (P : Type uMTJAngle) [NormedAddCommGroup P] [NormedSpace ℝ P]
            [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (Kθ : Set P)
            (win : MixedPriceGeometry atlas) (c : «ι» → E n) (s : {t : ℝ // 0 < t})
            (hs : (s : ℝ) ≤ 1) (B : ℕ → TransferBlock),
            (B r).grade = kernelGrade → (B r).ε = blockExponent r / 2048 →
          ∀ (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
            (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fstar)
            (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (fine : ℝ) (hfine : 0 ≤ fine)
            (smallFine : 2*fine ≤ blockExponent r/4096)
            (p : PhysicalIterationState (n:=n) (M:=M))
            (phase : «ι» → (ℕ ⊕ ℕ) → E n → ℝ) (wavelength : «ι» → (ℕ ⊕ ℕ) → ℝ),
            PhysicalIterationStandard atlas c s hs B g Fstar ((s:ℝ)*μ) r p →
            2*(p.width*p.amplitude^(B r).ε) ≤ atlas.radius →
            let site := physicalMixedSite atlas win c s hs (B r) g Fstar hF μ hμ hμ₁ r fine hfine
              smallFine p phase wavelength
            let v : {t : ℝ // 0 < t} :=
              ⟨Real.sqrt (p.amplitude ^ blockExponent r),
                Real.sqrt_pos.2 (Real.rpow_pos_of_pos p.positive _)⟩
            ∀ (i : «ι») («D» : NormalMeanChart S k site.G (site.chart i) site.slope),
              «D».stress = stress →
            ∀ (A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ)
              (G : SpatialGaussianFamily A J)
              (pol : ∀ j : J, GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j))
              (bslow : {t : ℝ // 0 < t}), (v : ℝ) ≤ bslow →
            ∀ raw : E n → (a : I t) →
                (Fin (count t a) → StrongDual ℝ S) ×
                  ((StrongDual ℝ S →L[ℝ] E (dim t a)) × (ℝ × ℝ)),
              ContDiffOn ℝ ∞ raw «D».domain →
              (∀ x ∈ «D».domain, ‖raw x‖ ≤ M₀ t) →
              (∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ x ∈ «D».domain,
                (bslow : ℝ)^j * ‖iteratedFDeriv ℝ j raw x‖ ≤ slowPrice t) →
              (∀ x ∈ «D».domain, ∀ a : I t, ∀ u : E (dim t a), ‖u‖ = 1 →
                ∃ j : Fin (count t a),
                  γ t ≤ inner ℝ ((raw x a).2.1 ((raw x a).1 j)) u) →
            ∀ (coordinates : (z : «D».domain) → (a : I t) →
                («D».row z.1).ker ≃L[ℝ] E (dim t a))
              (enumeration : (z : «D».domain) → (a : I t) →
                Fin (count t a) ≃ Fin (((A z).menu (G.labels z (names a)).1).count)),
              (∀ (z : «D».domain) (a : I t), enumeration z a (label t a) = (G.labels z (names a)).2) →
              (∀ (z : «D».domain) (a : I t) (j : Fin (count t a)),
                (raw z.1 a).1 j = ((A z).menu (G.labels z (names a)).1).column (enumeration z a j)) →
              (∀ (z : «D».domain) (a : I t) (H : StrongDual ℝ S),
                (raw z.1 a).2.1 H = coordinates z a («D».projectMean z.1 z.2 H)) →
              (∀ (z : «D».domain) (a : I t), (raw z.1 a).2.2.1 = (A z).mask (G.labels z (names a)).1) →
              (∀ (z : «D».domain) (a : I t), (raw z.1 a).2.2.2 = (A z).guard (G.labels z (names a)).1) →
              ForcingJet N v «D».domain («D».domain ∩ site.obs i)
                («D».materialMeanDifference A (G.table pol) site.demand scalar 0) (unit : ℝ) ∧
              (∀ (z : «D».domain), z.1 ∈ site.obs i → ∀ a : I t,
                (A z).guard (G.labels z (names a)).1 = 1 →
                0 < (A z).selected 0 scalar («D».readGlobalMeanTensor site.demand z.1)
                  (G.labels z (names a)).1 (G.labels z (names a)).2) ∧
              (unit : ℝ) ≤ (unit : ℝ) * site.δ ^ (-1 : ℝ) := by
  refine (SpatialGaussianFamily.exists_uniform_physical_zeroMean_prices_of_templates_with_floor
    atlas stress I count dim label M₀ γ hM₀ hγ).elim fun scalar ⟨scalarPos, buy⟩ ↦
    ⟨scalar, scalarPos, fun r m slowPrice slowOne ↦
      (buy r m slowPrice slowOne).elim fun unit paid ↦ ⟨unit,
        fun t k J [fj : Fintype J] names P
          [np : NormedAddCommGroup P] [sp : NormedSpace ℝ P]
          [fp : FiniteDimensional ℝ P] [mp : MeasurableSpace P] [bp : BorelSpace P] Kθ ↦
          let purchased := paid t k J names P Kθ
          ?_⟩⟩
  intro win c s hs B hgrade exponent g Fstar hF μ hμ hμ₁ fine hfine smallFine p phase wavelength
    standard buffer site v i «D» sameStress A G pol bslow fitSlow raw rawSmooth rawNorm rawJets
    margin coordinates enumeration named sameColumn sameRead sameMask sameGuard
  obtain ⟨difference, floorPaid, gain⟩ := purchased win c s hs B hgrade exponent g Fstar hF μ
    hμ hμ₁ fine hfine smallFine p phase wavelength standard buffer i «D» sameStress A G pol
    bslow fitSlow raw rawSmooth rawNorm rawJets margin coordinates enumeration named
    sameColumn sameRead sameMask sameGuard
  exact ⟨difference, fun z hz a plateau ↦ lt_of_lt_of_le zero_lt_one (floorPaid z hz a plateau), gain⟩

open scoped NNReal in
/-- Buy one scalar and one broad-stage primitive price before selecting the
physical grid and its material summands, then assemble their original normal sources. -/
theorem SpatialGaussianFamily.exists_uniform_physical_grid_zeroMean_sources
    {n : ℕ} {«ι» M T : Type*} {S : Type} [Fintype «ι»] [DecidableEq «ι»] [Fintype T]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (atlas : BufferedScalarAtlas «ι» n M) (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (I : T → Type uMTJLabel) [∀ t, Fintype (I t)]
    (count dim : (t : T) → I t → ℕ) (label : (t : T) → (a : I t) → Fin (count t a))
    (M₀ γ : T → ℝ) (hM₀ : ∀ t, 0 ≤ M₀ t) (hγ : ∀ t, 0 < γ t) :
    ∃ scalar : ℝ, 0 < scalar ∧
      ∀ (r m : ℕ) (slowPrice : T → ℝ), (∀ t, 1 ≤ slowPrice t) →
        let kernelGrade := Checks.outputGrade (blockExponent r)
        let Jₘ := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc + 2
        ∃ unit : ℝ≥0,
          ∀ (q : ℕ) (BIdx F : Type*) [Fintype BIdx] [DecidableEq BIdx]
            [NormedAddCommGroup F] [NormedSpace ℝ F]
            (βbasis : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (Fbasis : Module.Basis BIdx ℝ F)
            (priceBase : Fin 2 → PhysicalNormalMeanPrices) (rawBook : NativeGridSeedCosts)
            (rates : Fin 3 → MixedInverseRates) (win : MixedPriceGeometry atlas),
            let prices : Fin 2 → PhysicalNormalMeanPrices := fun l ↦
              if l = 0 then { priceBase l with unit := unit, loss := 0 } else priceBase l
            let book := rawBook.withGridNormalMeans atlas win r m prices
            let gridParams := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) stress βbasis Fbasis
              atlas win r m rates book
            ∀ (c : «ι» → E n) (s : {t : ℝ // 0 < t}) (hs : (s : ℝ) ≤ 1) (B : ℕ → TransferBlock),
              (B r).grade = kernelGrade → (B r).ε = blockExponent r / 2048 →
            ∀ (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
              (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fstar)
              (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
              (p : PhysicalIterationState (n := n) (M := M))
              (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ),
              PhysicalIterationStandard atlas c s hs B g Fstar ((s : ℝ)*μ) r p →
              2*(p.width*p.amplitude^(B r).ε) ≤ atlas.radius →
              let site := physicalMixedSite atlas win c s hs (B r) g Fstar hF μ hμ hμ₁ r gridParams.β gridParams.beta_pos.le
                gridParams.fine_width p (fun i l x ↦ phase l ((atlas.nativeCharts c s i).symm x)) (fun _ ↦ wave)
              let L := site.withMaterialPhases phase wave
              let v : {t : ℝ // 0 < t} := ⟨Real.sqrt (p.amplitude ^ blockExponent r),
                Real.sqrt_pos.2 (Real.rpow_pos_of_pos p.positive _)⟩
              ∀ (o : «ι» → E n) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ))
                (small : (b : ℝ) ≤ 1) (fit : (v : ℝ) ≤ b)
                (enough : ∀ i x, x ∈ tsupport (atlas.part i) →
                  gridCardinalStencil (nativeChart (L.chart i) (o i) b x) ⊆ box)
                (carry : ∀ i, tsupport (atlas.part i) ⊆ site.window i),
                let cuts : Finset («ι» × (Fin n → ℤ)) := Finset.univ ×ˢ box
                ∀ (cnt : ℕ) (slot : Fin cnt → ↥cuts) (rank : Fin cnt → ℕ) (kind : Fin cnt → T),
                  let own := fun a : Fin cnt ↦ (slot a).val.1
                  let idx := fun a : Fin cnt ↦ (slot a).val.2
                  ∀ («D» : (a : Fin cnt) → NormalMeanChart S (rank a) L.G (L.chart (own a)) L.slope),
                    (∀ a, («D» a).stress = stress) →
                  ∀ (J : Fin cnt → Type uMTJActualLabel) [∀ a, Fintype (J a)]
                    (names : (a : Fin cnt) → I (kind a) ≃ J a)
                    (P : Fin cnt → Type uMTJAngle) [∀ a, NormedAddCommGroup (P a)]
                    [∀ a, NormedSpace ℝ (P a)] [∀ a, FiniteDimensional ℝ (P a)]
                    [∀ a, MeasurableSpace (P a)] [∀ a, BorelSpace (P a)]
                    (Kθ : (a : Fin cnt) → Set (P a))
                    (A : (a : Fin cnt) → (z : («D» a).domain) → PhysicalMeanCover («D» a) z.1 z.2 (Kθ a))
                    (G : (a : Fin cnt) → SpatialGaussianFamily (A a) (J a))
                    (pol : (a : Fin cnt) → ∀ j : J a,
                      GaussianSourcePlan.EnergyAgreement ((G a).plan j) ((G a).measureData j))
                    (bslow : Fin cnt → {x : ℝ // 0 < x}), (∀ a, (v : ℝ) ≤ bslow a) →
                  ∀ raw : (a : Fin cnt) → E n → (u : I (kind a)) →
                      (Fin (count (kind a) u) → StrongDual ℝ S) ×
                        ((StrongDual ℝ S →L[ℝ] E (dim (kind a) u)) × (ℝ × ℝ)),
                    (∀ a, ContDiffOn ℝ ∞ (raw a) («D» a).domain) →
                    (∀ a, ∀ x ∈ («D» a).domain, ‖raw a x‖ ≤ M₀ (kind a)) →
                    (∀ a (j : ℕ), 1 ≤ j → j ≤ Jₘ+1 → ∀ x ∈ («D» a).domain,
                      (bslow a : ℝ)^j * ‖iteratedFDeriv ℝ j (raw a) x‖ ≤ slowPrice (kind a)) →
                    (∀ a, ∀ x ∈ («D» a).domain, ∀ u : I (kind a), ∀ y : E (dim (kind a) u),
                      ‖y‖ = 1 → ∃ j : Fin (count (kind a) u),
                        γ (kind a) ≤ inner ℝ ((raw a x u).2.1 ((raw a x u).1 j)) y) →
                    let flat := fun (a : Fin cnt) (z : («D» a).domain) (u : I (kind a)) ↦
                      (G a).labels z (names a u)
                    ∀ (coordinates : (a : Fin cnt) → (z : («D» a).domain) → (u : I (kind a)) →
                        ((«D» a).row z.1).ker ≃L[ℝ] E (dim (kind a) u))
                      (enumeration : (a : Fin cnt) → (z : («D» a).domain) → (u : I (kind a)) →
                        Fin (count (kind a) u) ≃ Fin (((A a z).menu (flat a z u).1).count)),
                      (∀ a z u, enumeration a z u (label (kind a) u) = (flat a z u).2) →
                      (∀ a z u (j : Fin (count (kind a) u)), (raw a z.1 u).1 j =
                        ((A a z).menu (flat a z u).1).column (enumeration a z u j)) →
                      (∀ a z u (H : StrongDual ℝ S), (raw a z.1 u).2.1 H =
                        coordinates a z u ((«D» a).projectMean z.1 z.2 H)) →
                      (∀ a z u, (raw a z.1 u).2.2.1 = (A a z).mask (flat a z u).1) →
                      (∀ a z u, (raw a z.1 u).2.2.2 = (A a z).guard (flat a z u).1) →
                      let w := fun a : Fin cnt ↦ («D» a).materialMeanDifference (A a)
                        ((G a).table (pol a)) L.demand scalar 0
                      let cut := fun a : Fin cnt ↦
                        (physicalGridMask L.atlas L.center L.scale o b (own a) (idx a)) ∘
                          (((L.chart (own a)).symm) : E n → M)
                      let mask := fun a : Fin cnt ↦ normalMean_physical_mask_jets L o b (own a) (idx a)
                        (Jₘ+1) v small fit («D» a).domain («D» a).openDomain («D» a).inside
                      let Fc := fun a : Fin cnt ↦ L.G ∘ ((L.chart (own a)).symm : E n → M)
                      let cols := fun (a : Fin cnt) (j : Fin (rank a)) (x : E n) ↦
                        («D» a).frame x (EuclideanSpace.single j 1)
                      ∀ (upper lower frame : Fin cnt → ℝ) (row : (a : Fin cnt) → Fin (rank a) → ℝ),
                        (∀ a, ∀ z ∈ («D» a).domain, z ∉ («D» a).support → cut a z = 0) →
                        (∀ a, 0 < lower a) →
                        (∀ a, JetBudget (Jₘ+1) v («D» a).domain («D» a).domain («D» a).frame (frame a)) →
                        (∀ a (j : Fin (rank a)), ContDiffOn ℝ ∞
                          (normalizedNormalShapeRow L.slope (Fc a) (cols a j)) («D» a).domain) →
                        (∀ a, ∀ z ∈ («D» a).domain, normalRowEntryMap L.slope (Fc a) (cols a) z ∈
                          FirstJetClass.firstJets (upper a) (lower a)) →
                        (∀ a (j : Fin (rank a)), WeightedJetBound (Jₘ+1) v («D» a).domain
                          (normalizedNormalShapeRow L.slope (Fc a) (cols a j)) (row a j)) →
                        (∀ a, ((prices 0).reserve : ℝ) ≤ lower a) →
                        (∀ a, (∑ j, row a j) ≤ ((prices 0).rows : ℝ)) →
                        (∀ a, frame a ≤ ((prices 0).frame : ℝ)) →
                        (∀ a, ‖normalMeanStressReader («D» a).stress‖ ≤ ((prices 0).stress : ℝ)) →
                        (∀ c' : ↥cuts, (Finset.univ.filter (fun a : Fin cnt ↦ slot a = c')).card ≤
                          (prices 0).components) →
                        ∃ H : (a : Fin cnt) →
                            NormalGridMeanMaterial L o b (own a) (idx a) («D» a) Jₘ v,
                          (∀ a, (H a).difference = w a ∧ (H a).differencePrice = (unit : ℝ) ∧
                            (H a).upper = upper a ∧ (H a).lower = lower a ∧
                            (H a).rowPrice = row a ∧ (H a).framePrice = frame a) ∧
                          (∀ (a : Fin cnt) (z : («D» a).domain), z.1 ∈ L.obs (own a) →
                            ∀ u : I (kind a), (A a z).guard (flat a z u).1 = 1 →
                              0 < (A a z).selected 0 scalar ((«D» a).readGlobalMeanTensor L.demand z.1)
                                (flat a z u).1 (flat a z u).2) ∧
                          ∀ means : Fin cnt → QuarticMeanField n M,
                            (∀ a, tsupport (means a).field ⊆
                              (L.chart (own a)).symm '' («D» a).support) →
                            (∀ a z, z ∈ («D» a).domain →
                              (means a).field ∘ ((L.chart (own a)).symm : E n → M) =ᶠ[𝓝 z]
                                ((«D» a).withPrimaryDifference (H a).difference (cut a) (H a).smooth
                                  (mask a).smooth (H a).supported).position) →
                            Nonempty (SpatialNormalMeanSources (q := q) stress βbasis Fbasis site
                              phase wave r m rates book (0 : Fin 2).castSucc cnt means 0) := by
  classical
  have early :
      ∃ scalar : ℝ, 0 < scalar ∧
        ∀ (r m : ℕ) (slowPrice : T → ℝ), (∀ t, 1 ≤ slowPrice t) →
          ∃ unit : ℝ≥0, ∀ (t : T) (k : ℕ) (J : Type uMTJActualLabel) [Fintype J]
            (names : I t ≃ J) (P : Type uMTJAngle), _ :=
    SpatialGaussianFamily.exists_uniform_physical_zeroMean_prices_of_templates
      atlas stress I count dim label M₀ γ hM₀ hγ
  obtain ⟨scalar, scalarPos, buy⟩ := early
  refine ⟨scalar, scalarPos, ?_⟩
  intro r m slowPrice slowOne kernelGrade Jₘ
  obtain ⟨unit, paid⟩ := buy r m slowPrice slowOne
  refine ⟨unit, ?_⟩
  intro q BIdx F _ _ _ _ βbasis Fbasis priceBase rawBook rates win prices book gridParams
    c s hs B hgrade exponent g Fstar hF μ hμ hμ₁ p phase wave standard buffer site L v
    o b box small fit enough carry cuts cnt slot rank kind own idx «D» sameStress
    J _ names P _ _ _ _ _ Kθ A G pol bslow fitSlow raw rawSmooth rawNorm rawJets margin
    flat coordinates enumeration named sameColumn sameRead sameMask sameGuard
    w cut mask Fc cols upper lower frame row supported lowerPos frameJets shape classBound
    rowJets floors rowTotals frames stressCap many
  have receipt (a : Fin cnt) :
      ForcingJet (Jₘ+1) v («D» a).domain ((«D» a).domain ∩ L.obs (own a)) (w a) (unit : ℝ) ∧
      (∀ z : («D» a).domain, z.1 ∈ L.obs (own a) → ∀ u : I (kind a),
        (A a z).guard (flat a z u).1 = 1 →
        0 < (A a z).selected 0 scalar ((«D» a).readGlobalMeanTensor L.demand z.1)
          (flat a z u).1 (flat a z u).2) ∧
      (unit : ℝ) ≤ (unit : ℝ) * L.δ ^ (-1 : ℝ) :=
    paid (kind a) (rank a) (J a) (names a) (P a) (Kθ a) win c s hs B hgrade exponent
      g Fstar hF μ hμ hμ₁ gridParams.β gridParams.beta_pos.le gridParams.fine_width p
      (fun i l x ↦ phase l ((atlas.nativeCharts c s i).symm x)) (fun _ ↦ wave)
      standard buffer (own a) («D» a) (sameStress a) (A a) (G a) (pol a)
      (bslow a) (fitSlow a) (raw a) (rawSmooth a) (rawNorm a) (rawJets a) (margin a)
      (coordinates a) (enumeration a) (named a) (sameColumn a) (sameRead a)
      (sameMask a) (sameGuard a)
  have gridFee (a : Fin cnt) : WeightedJetBound (Jₘ+1) v
      ((«D» a).domain ∩ physicalGridSourceBody L.atlas L.center L.scale o b (own a) (idx a))
      (w a) (unit : ℝ) := by
    refine ⟨(receipt a).1.budget.2.1, ?_⟩
    intro j hj x hx
    have seen : x ∈ L.obs (own a) :=
      (physicalGridSourceBody_spec L.atlas L.center L.scale o b (own a) (idx a) L.smallScale).2.1 hx.2
    exact (receipt a).1.budget.2.2 j hj x ⟨hx.1, seen⟩
  let H (a : Fin cnt) : NormalGridMeanMaterial L o b (own a) (idx a) («D» a) Jₘ v :=
    NormalGridMeanMaterial.of_continuousPrimary L o b (own a) (idx a) («D» a)
      (A a) ((G a).table (pol a)) L.demand scalar 0 (receipt a).1.smooth (supported a)
      (upper a) (lower a) (frame a) (unit : ℝ) (row a) (lowerPos a)
      (frameJets a) (shape a) (classBound a) (rowJets a) (gridFee a)
  refine ⟨H, ?_, ?_, ?_⟩
  · exact fun a ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact fun a ↦ (receipt a).2.1
  · intro means supports germs
    have unit0 : (prices 0).unit = unit := by
      simp only [prices, if_pos rfl]
    have loss0 : (prices 0).loss = 0 := by
      simp only [prices, if_pos rfl]
    have exponent0 : (1 - 3 * (((0 : Fin 2).val + 1 : ℕ) : ℝ)) / 2 = (-1 : ℝ) := by
      norm_num
    have primitive (a : Fin cnt) : (H a).differencePrice ≤
        ((prices 0).unit : ℝ) * site.amplitude ^
          (-((prices 0).loss : ℝ) * (gridParams.β + gridParams.η)) *
          L.δ ^ ((1 - 3 * (((0 : Fin 2).val + 1 : ℕ) : ℝ)) / 2) := by
      have hf : (H a).differencePrice = (unit : ℝ) := rfl
      have bound : (unit : ℝ) ≤ (unit : ℝ) * L.δ ^ (-1 : ℝ) := (receipt a).2.2
      simpa only [hf, unit0, loss0, NNReal.coe_zero, neg_zero, zero_mul,
        Real.rpow_zero, mul_one, exponent0] using bound
    exact ⟨SpatialNormalMeanSources.of_physicalGrid (q := q) stress βbasis Fbasis site
      phase wave r m rates rawBook prices o b box enough (0 : Fin 2) cnt means slot rank
      «D» H small fit carry supports germs floors rowTotals frames stressCap many primitive⟩


private theorem placedNormalMean_value_le_occupied
    {n k J : ℕ} {M S κ «ι» : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq κ]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {v : {r : ℝ // 0 < r}} (L : MixedPhysicalSite κ «ι» n M) (owner : «ι»)
    («D» : NormalMeanChart S k L.G (L.chart owner) L.slope)
    (cost : RealizedNormalMean.SourcePrices «D» J v) (U : QuarticMeanField n M)
    (supp : tsupport U.field ⊆ (L.chart owner).symm '' «D».support)
    (ann : ∀ z ∈ «D».domain, ∀ q ∈ («D».row z).ker, «D».forcing z q = 0)
    (germ : ∀ z ∈ «D».domain,
      U.field ∘ ((L.chart owner).symm : E n → M) =ᶠ[𝓝 z] «D».position)
    (x : M) :
    ‖U.field x‖ ≤ normalMeanOccupiedPrice ((L.chart owner).symm '' «D».support) x
      ((normalMeanChartPrice L J : ℝ) * cost.positionPrice «D») := by
  classical
  by_cases hit : x ∈ (L.chart owner).symm '' «D».support
  · simp only [normalMeanOccupiedPrice, if_pos hit]
    obtain ⟨y, hy, hyx⟩ := hit
    have yd : y ∈ «D».domain := «D».buffered hy
    let Fc := L.G ∘ ((L.chart owner).symm : E n → M)
    let cols := fun (i : Fin k) (z : E n) ↦ «D».frame z (EuclideanSpace.single i 1)
    let N := inImageNormalDisplacement L.slope Fc cols (RealizedNormalMean.signedForm «D»)
    let ident := fun _ : E n ↦ ContinuousLinearMap.id ℝ (E k)
    have tables := inImage_frame_velocity_selfGram_jetBudgets L.slope Fc «D».frame ident
      (RealizedNormalMean.signedForm «D») «D».openDomain J v cost.upper cost.lower cost.forcing
      cost.frame 1 cost.row cost.positive cost.shape (RealizedNormalMean.signedForm_smooth «D»)
      cost.classBound cost.rowJets cost.forcingJets cost.frameJets
      (RealizedNormalMean.id_strength_budget (k := k) «D».domain (J+1) v)
    have position : JetBudget (J+1) v «D».domain «D».domain N (cost.positionPrice «D») := tables.1
    have atZero : ‖N y‖ ≤ cost.positionPrice «D» := by
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
        (position.2.2 0 (Nat.zero_le _) y yd)
    have same : U.field x = N y := by
      calc
        _ = U.field ((L.chart owner).symm y) := congrArg U.field hyx.symm
        _ = «D».position y := (germ y yd).eq_of_nhds
        _ = N y := RealizedNormalMean.position_eq_inImage «D» y yd (ann y yd)
          (UniformPolar.injective_of_lower (normalRowEntryMap L.slope Fc cols y)
            cost.lower cost.positive (cost.classBound y yd).2)
    let T := L.atlas.returnedVelocityTransition L.window L.closed L.inside J
    have transOne : (1 : NNReal) ≤ T := by
      change (1 : ℝ) ≤ L.atlas.integerPacketTransitionCost L.window L.closed L.inside J
      exact (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside J).1
    have sumOne : (1 : NNReal) ≤
        ∑ p ∈ Finset.range (J+1), (p.factorial : NNReal) * T^p := by
      have h := Finset.single_le_sum (s := Finset.range (J+1))
        (f := fun p : ℕ ↦ (p.factorial : NNReal) * T^p) (fun _ _ ↦ zero_le)
        (Finset.mem_range.mpr (Nat.zero_lt_succ J))
      simpa only [Nat.factorial_zero, Nat.cast_one, pow_zero, one_mul] using h
    have twoOne : (1 : NNReal) ≤ 2^J := by
      simpa only [one_pow] using pow_le_pow_left₀ (zero_le)
        (show (1 : NNReal) ≤ 2 by norm_num) J
    have powOne : (1 : NNReal) ≤ T^(J+1) := by
      simpa only [one_pow] using pow_le_pow_left₀ (zero_le) transOne (J+1)
    have chartOne : (1 : NNReal) ≤ normalMeanChartPrice L J := by
      change 1 ≤ (2 : NNReal)^J *
        (∑ p ∈ Finset.range (J+1), (p.factorial : NNReal) * T^p) * T^(J+1)
      simpa only [one_mul] using
        (mul_le_mul (mul_le_mul twoOne sumOne (zero_le) (zero_le)) powOne
          (zero_le) (zero_le))
    have chartOneReal : (1 : ℝ) ≤ (normalMeanChartPrice L J : ℝ) := by exact_mod_cast chartOne
    rw [same]
    exact atZero.trans ((one_mul (cost.positionPrice «D»)).symm.le.trans
      (mul_le_mul_of_nonneg_right chartOneReal position.2.1))
  · have off : x ∉ tsupport U.field := fun h ↦ hit (supp h)
    have zero : U.field x = 0 := (notMem_tsupport_iff_eventuallyEq.mp off).eq_of_nhds
    simp only [zero, norm_zero, normalMeanOccupiedPrice, if_neg hit, le_rfl]

private theorem material_observed_sum_cap (N : ℕ) (x C : ℝ) (f : Fin N → ℝ)
    (hx : x ≤ C) (hC : 0 ≤ C) (hN : 1 ≤ N) (each : ∀ i, f i ≤ C) :
    max x (∑ i, f i) ≤ (N : ℝ) * C := by
  have one : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine max_le (hx.trans ?_) ?_
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right one hC
  · calc
      _ ≤ ∑ _i : Fin N, C := Finset.sum_le_sum fun i _ ↦ each i
      _ = _ := by simp [nsmul_eq_mul]

private theorem material_mean_loss (a ell τ : ℝ) (ha : 0 < a) (small : a ≤ 1)
    (paid : ell * τ ≤ 1/160) :
    a * a ^ (-ell * τ) ≤ a ^ (1 - 1/40 : ℝ) := by
  calc
    a * a ^ (-ell * τ) = a ^ (1 + -ell * τ) := by
      rw [Real.rpow_add ha, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge ha small (by linarith only [paid])

open GlobalEmbedding.Continuation in
open scoped NNReal in
private theorem material_grid_mean_loss
    {n q : ℕ} {κ «ι» M S BIdx F : Type*}
    [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (β : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis BIdx ℝ F)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates)
    (A : BufferedScalarAtlas «ι» n M)
    (windows : MixedPriceGeometry A) (book : NativeGridSeedCosts) :
    let params := pricedGridParameters (κ := κ) (q := q) j β basis A windows r m rates book
    ((book.mean 0).loss : ℝ) * (params.β + params.η) ≤ 1/160 := by
  intro params
  let cost := book.physicalAtlasPrices A windows.window windows.closed windows.inside r m
  let buffered := fun i : Fin 3 ↦ (rates i).buffered
  let cuts := nativeGridCountRate «ι» n
  let d := nativeGridFeedbackDepth n r
  let seeds := prepaidGridBook (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d buffered cost cuts
  let gram := quarticGramSeedRate (quarticFeedbackSourceOrder m d 1)
    (seeds.2 0) (seeds.2 1) (seeds.2 2) 1
  have meanVel : (cost.mean 0).loss ≤ (seeds.2 1).loss := le_max_left _ _
  have velGram : (seeds.2 1).loss ≤ gram.loss := by
    change _ ≤ max (0 + (seeds.2 0).loss + (seeds.2 1).loss)
      (0 + (seeds.2 1).loss + (seeds.2 0).loss)
    exact (le_add_of_nonneg_left (show (0 : ℝ≥0) ≤ 0 + (seeds.2 0).loss from bot_le)).trans (le_max_left _ _)
  have stage : seeds.1 1 = foldedPhysicalSeedRate j (quarticFeedbackSourceOrder m d 1) 1
      (cost.mask 1) (seeds.2 0) (seeds.2 1) (seeds.2 2) 1 :=
    prepaidGridBook_stage (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis m d buffered cost cuts 1
  have gramFold : gram.loss ≤ (seeds.1 1).loss := by
    rw [stage]
    change gram.loss ≤ (0 + (cost.mask 1).loss) + max gram.loss gram.loss
    rw [max_self]
    exact le_add_of_nonneg_left (show (0 : ℝ≥0) ≤ 0 + (cost.mask 1).loss from bot_le)
  have included : ((cost.mean 0).loss : ℝ) ≤ 3 * (cost.primaryCount.loss : ℝ) + ((seeds.1 1).loss : ℝ) := by
    have folded : ((cost.mean 0).loss : ℝ) ≤ ((seeds.1 1).loss : ℝ) := meanVel.trans (velGram.trans gramFold)
    linarith only [folded, cost.primaryCount.loss.property]
  let inventory := nativeGridParameterLoss (κ := κ) («ι» := «ι») (q := q) (M := M) j β basis r m buffered cost cuts
  have fee := physicalSamplingParameters_fee n r Finset.univ inventory (Finset.mem_univ (1 : Fin 3))
  change (3 * (cost.primaryCount.loss : ℝ) + ((seeds.1 1).loss : ℝ)) * (params.β + params.η) ≤ 1/160 at fee
  exact (mul_le_mul_of_nonneg_right included (add_nonneg params.beta_pos.le params.eta_pos.le)).trans fee

open scoped NNReal in
private theorem broad_movement_of_position_and_jets
    {n q cnt : ℕ} {κ «ι» M S BIdx F : Type*}
    [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (βbasis : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis BIdx ℝ F)
    (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (means : Fin cnt → QuarticMeanField n M)
    (jets : MaterialGridMeanJets (q := q) stress βbasis basis site phase wave r m rates raw
      (0 : Fin 2).castSucc means) :
    let L := site.withMaterialPhases phase wave
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let params := pricedGridParameters (κ := κ) (q := q) stress βbasis basis site.atlas win r m rates raw
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
    let C : ℝ≥0 := ((grade + 3 : ℕ) : ℝ≥0) * (raw.mean 0).coefficient
    let height := site.amplitude ^ (-((raw.mean 0).loss : ℝ) * (params.β + params.η))
    let value : «ι» → E n → ℝ := fun _ _ ↦ ((C : ℝ) * height) * L.δ ^ (-3 / 2 : ℝ)
    site.exponent = blockExponent r + 2 * params.β →
      (∀ a z, z ∈ L.obs a → (∑ i, ‖(means i).field ((L.chart a).symm z)‖) ≤
        ((raw.mean 0).coefficient : ℝ) * height * L.δ ^ (-1 : ℝ)) →
      (∀ a z, z ∈ L.obs a →
        meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘
          ((L.chart a).symm : E n → M)) z grade L.δ ≤ value a z) ∧
      (C ≤ raw.meanMovement 0 → ∀ a z, z ∈ L.obs a →
        (Real.sqrt site.amplitude)^2 * value a z ≤ (raw.meanMovement 0 : ℝ) *
          (site.amplitude ^ (1 - 1 / 40 : ℝ) * L.δ ^ (-3 / 2 : ℝ))) := by
  classical
  intro L win params grade C height value width position
  let v : ℝ := Real.sqrt (site.amplitude ^ blockExponent r)
  let coef : ℝ := ((raw.mean 0).coefficient : ℝ) * height
  let perOrder : ℝ := coef * L.δ ^ (-3 / 2 : ℝ)
  have hd : 0 < L.δ := Real.rpow_pos_of_pos site.positive _
  have hd₁ : L.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  have hfactor : 0 ≤ L.δ ^ (-3 / 2 : ℝ) := Real.rpow_nonneg hd.le _
  have height0 : 0 ≤ height := Real.rpow_nonneg site.positive.le _
  have coef0 : 0 ≤ coef := mul_nonneg (raw.mean 0).coefficient.property height0
  have order0 : 0 ≤ perOrder := mul_nonneg coef0 hfactor
  have wide : L.δ ≤ v := by
    calc
      L.δ = L.δ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.sqrt L.δ := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)
      _ ≤ v := by
        apply Real.sqrt_le_sqrt
        apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        change blockExponent r ≤ site.exponent
        rw [width]
        linarith only [params.beta_pos]
  have coeff_eq : (C : ℝ) = ((grade+3 : ℕ) : ℝ) * ((raw.mean 0).coefficient : ℝ) := by
    simp only [C, NNReal.coe_mul, NNReal.coe_natCast]
  have value_eq (a : «ι») (z : E n) :
      value a z = ((grade+3 : ℕ) : ℝ) * perOrder := by
    change ((C : ℝ) * height) * L.δ ^ (-3 / 2 : ℝ) = _
    rw [coeff_eq]
    dsimp only [perOrder, coef]
    ring
  constructor
  · intro a z hz
    let x : M := (L.chart a).symm z
    let f := (finiteNormalMean Finset.univ means).field ∘ ((L.chart a).symm : E n → M)
    have actual : ‖f z‖ ≤ perOrder := calc
      ‖f z‖ = ‖∑ i : Fin cnt, (means i).field x‖ := by
        simp only [f, x, Function.comp_apply, finiteNormalMean, Finset.sum_apply]
      _ ≤ ∑ i : Fin cnt, ‖(means i).field x‖ := norm_sum_le _ _
      _ ≤ coef * L.δ ^ (-1 : ℝ) := position a z hz
      _ ≤ perOrder := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num : (-3 / 2 : ℝ) ≤ -1)) coef0
    obtain ⟨fee, feePaid, each⟩ := jets 0 rfl a z hz
    have feeBound : (∑ i, fee i) ≤ perOrder := by
      have exp1 : -3 * (((0 : Fin 2).val+1 : ℕ) : ℝ) / 2 = (-3 / 2 : ℝ) := by norm_num
      have bound := feePaid.bound
      rw [ForcingSeedRate.value, exp1] at bound
      exact bound
    have observed (j : Fin (grade+3)) :
        L.δ^j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ f) z‖ ≤ perOrder := by
      have hj : j.val ≤ grade+2 := by have hj' := j.isLt; omega
      rw [norm_iteratedFDeriv_fderiv]
      exact (finiteNormalMean_observed_jet L means a z hz j.val L.δ v hd.le wide fee
        (fun i ↦ each i j.val hj)).trans feeBound
    change max ‖f z‖ (∑ j : Fin (grade+3),
      L.δ^j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ f) z‖) ≤ value a z
    rw [value_eq a z]
    exact material_observed_sum_cap (grade+3) ‖f z‖ perOrder
      (fun j ↦ L.δ^j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ f) z‖)
      actual order0 (by omega) observed
  · intro prepaid a z _
    have cap : (C : ℝ) ≤ (raw.meanMovement 0 : ℝ) := by exact_mod_cast prepaid
    have lossPaid := material_grid_mean_loss (κ := κ) (q := q) (j := stress) (β := βbasis)
      (basis := basis) (r := r) (m := m) (rates := rates) site.atlas win raw
    have hbase : site.amplitude * height ≤ site.amplitude ^ (1 - 1 / 40 : ℝ) :=
      material_mean_loss site.amplitude ((raw.mean 0).loss : ℝ) (params.β + params.η)
        site.positive site.small lossPaid
    change (Real.sqrt site.amplitude)^2 * (((C : ℝ) * height) * L.δ ^ (-3 / 2 : ℝ)) ≤ _
    rw [Real.sq_sqrt site.positive.le]
    calc
      _ = (C : ℝ) * ((site.amplitude * height) * L.δ ^ (-3 / 2 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul cap (mul_le_mul_of_nonneg_right hbase hfactor)
        (mul_nonneg (mul_nonneg site.positive.le height0) hfactor) (raw.meanMovement 0).property

open scoped NNReal in
/-- The original broad mean has one pointwise movement price on every observing chart.
The same price pays the installed movement rate when the book reserves its coefficient. -/
theorem _root_.CriticalEmbedding.Convergence.SpatialNormalMeanSources.broad_movement_bound
    {n q cnt : ℕ} {κ «ι» M S BIdx F : Type*}
    [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (βbasis : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis BIdx ℝ F)
    (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (means : Fin cnt → QuarticMeanField n M)
    (source : SpatialNormalMeanSources (q := q) stress βbasis basis site phase wave r m rates raw
      (0 : Fin 2).castSucc cnt means 0) :
    let L := site.withMaterialPhases phase wave
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let params := pricedGridParameters (κ := κ) (q := q) stress βbasis basis site.atlas win r m rates raw
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
    let C : ℝ≥0 := ((grade + 3 : ℕ) : ℝ≥0) * (raw.mean 0).coefficient
    let value : «ι» → E n → ℝ := fun _ _ ↦ (C : ℝ) * L.δ ^ (-3 / 2 : ℝ)
    site.exponent = blockExponent r + 2 * params.β → (raw.mean 0).loss = 0 →
      (∀ a z, z ∈ L.obs a →
        meanObservationPrice ((finiteNormalMean Finset.univ means).field ∘
          ((L.chart a).symm : E n → M)) z grade L.δ ≤ value a z) ∧
      (C ≤ raw.meanMovement 0 → ∀ a z, z ∈ L.obs a →
        (Real.sqrt site.amplitude)^2 * value a z ≤ (raw.meanMovement 0 : ℝ) *
          (site.amplitude ^ (1 - 1 / 40 : ℝ) * L.δ ^ (-3 / 2 : ℝ))) := by
  classical
  intro L win params grade C value width loss0
  have jets := materialGridMeanJets_of_normalSources (q := q) stress βbasis basis site phase wave
    r m rates raw (0 : Fin 2).castSucc means source.owner source.rank source.chart width
    source.body source.support source.kernel source.germ (fun _ _ ↦ source.source)
    (fun l hl a z hz ↦ by
      have eq : l = (0 : Fin 2) := Fin.ext (congrArg (fun i : Fin 3 => i.val) hl)
      subst l
      exact source.price a z hz)
  have position (a : «ι») (z : E n) (hz : z ∈ L.obs a) :
      (∑ i, ‖(means i).field ((L.chart a).symm z)‖) ≤ ((raw.mean 0).coefficient : ℝ) * L.δ^(-1:ℝ) := by
    let x := (L.chart a).symm z
    let coef : ℝ := (raw.mean 0).coefficient
    let toll (i : Fin cnt) := normalMeanOccupiedPrice
      ((L.chart (source.owner i)).symm '' (source.chart i).support) x
      ((normalMeanChartPrice L (grade+2) : ℝ) * (source.source i).positionPrice (source.chart i))
    have total : ∑ i, toll i ≤ coef * L.δ ^ (-1 : ℝ) := by
      have exp0 : (1 - 3 * (((0 : Fin 2).val+1 : ℕ) : ℝ)) / 2 = (-1 : ℝ) := by norm_num
      have bound := source.price a z hz
      rw [exp0] at bound
      simpa only [loss0, NNReal.coe_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one] using bound
    calc
      (∑ i, ‖(means i).field x‖) ≤ ∑ i, toll i := Finset.sum_le_sum fun i _ ↦
        CriticalEmbedding.Endpoint.placedNormalMean_value_le_occupied L (source.owner i)
          (source.chart i) (source.source i) (means i) (source.support i)
          (source.kernel i) (source.germ i) x
      _ ≤ coef * L.δ ^ (-1 : ℝ) := total
  have paid := CriticalEmbedding.Endpoint.broad_movement_of_position_and_jets (q := q)
    stress βbasis basis site phase wave r m rates raw means jets width (fun a z hz ↦ by
      simpa only [loss0, NNReal.coe_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one] using position a z hz)
  simpa only [loss0, NNReal.coe_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one] using paid


/-- Transport the target and the supplied leading form in both slots of each occupied chart.
The field vanishes off its placed support, and the uncovered part of the target is retained. -/
theorem broad_material_target_sub_placed_owner_eqOn
    {n cnt : ℕ} {«ι» κ M : Type*} {S : Type}
    [Fintype «ι»] [DecidableEq «ι»] [DecidableEq κ]
    [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (L : MixedPhysicalSite κ «ι» n M) (o : «ι» → E n) (b : {w : ℝ // 0 < w})
    (own : Fin cnt → «ι») (idx : Fin cnt → Fin n → ℤ) (rank : Fin cnt → ℕ)
    («D» : ∀ a, NormalMeanChart S (rank a) L.G (L.chart (own a)) L.slope)
    (ownerLead : Fin cnt → E n → ChartForm (E n))
    (means : Fin cnt → QuarticMeanField n M)
    (support : ∀ a, tsupport (means a).field ⊆ (L.chart (own a)).symm '' («D» a).support) :
    let mask := fun a : Fin cnt ↦ physicalGridMask L.atlas L.center L.scale o b (own a) (idx a)
    (∀ a z, z ∈ («D» a).domain → ∀ u t : E n,
      quarticPacketComponent (L.chart (own a)) u t
        (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G (means a).field) z =
        mask a ((L.chart (own a)).symm z) *
          (chartTensorField (L.chart (own a)) L.demand.val z u t - ownerLead a z u t)) →
    ∀ i : «ι»,
    let x := ((L.chart i).symm : E n → M)
    let R := fun a : Fin cnt ↦ ((L.chart (own a)) : M → E n) ∘ x
    let m := fun (a : Fin cnt) (y : E n) ↦
      if x y ∈ (L.chart (own a)).source ∧ R a y ∈ («D» a).domain then mask a (x y) else 0
    let lead := fun (a : Fin cnt) (y : E n) ↦
      (ownerLead a (R a y)).bilinearComp
        (fderiv ℝ (R a) y) (fderiv ℝ (R a) y)
    EqOn (fun y ↦ chartTensorField (L.chart i) L.demand.val y -
      chartTensorField (L.chart i)
        (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G (finiteNormalMean Finset.univ means).field) y)
      (fun y ↦ (1 - ∑ a, m a y) • chartTensorField (L.chart i) L.demand.val y +
        ∑ a, m a y • lead a y) (L.chart i).target := by
  classical
  intro mask owner i x R m lead y hy
  have maximal (j : «ι») : L.chart j ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart j) (L.center j) L.scale
  have smoothG : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ L.G :=
    (show ContDiff ℝ ∞ (fun w : E (criticalDim n) ↦ (L.scale : ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((L.scale : ℝ)⁻¹)).contMDiff.comp L.smooth
  have transport (a : Fin cnt) (hit : x y ∈ (L.chart (own a)).source)
      (T : TensorSection (I := 𝓘(ℝ,E n)) (M := M)) (u t : E n) :
      chartTensorField (L.chart i) T y u t =
        chartTensorField (L.chart (own a)) T (R a y)
          (fderiv ℝ (R a) y u) (fderiv ℝ (R a) y t) := by
    change quarticPacketComponent (L.chart i) u t T y =
      quarticPacketComponent (L.chart (own a))
        (fderiv ℝ (R a) y u) (fderiv ℝ (R a) y t) T (R a y)
    exact quarticPacketComponent_chart_transition (L.chart (own a)) (L.chart i)
      (maximal (own a)) (maximal i) T y u t hy hit
  let strain := fun a : Fin cnt ↦ linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G (means a).field
  have piece (a : Fin cnt) (u t : E n) :
      chartTensorField (L.chart i) (strain a) y u t =
        m a y * (chartTensorField (L.chart i) L.demand.val y u t - lead a y u t) := by
    by_cases hit : x y ∈ (L.chart (own a)).source ∧ R a y ∈ («D» a).domain
    · let ju := fderiv ℝ (R a) y u
      let jt := fderiv ℝ (R a) y t
      have back : (L.chart (own a)).symm (R a y) = x y := (L.chart (own a)).left_inv hit.1
      have mm : m a y = mask a (x y) := if_pos hit
      have leadAt : lead a y u t = ownerLead a (R a y) ju jt := rfl
      calc
        _ = mask a ((L.chart (own a)).symm (R a y)) *
            (chartTensorField (L.chart (own a)) L.demand.val (R a y) ju jt -
              ownerLead a (R a y) ju jt) :=
          (transport a hit.1 (strain a) u t).trans (owner a (R a y) hit.2 ju jt)
        _ = _ := by rw [back, mm, leadAt, transport a hit.1 L.demand.val u t]
    · have off : x y ∉ tsupport (means a).field := by
        intro hx
        obtain ⟨z, hz, hzx⟩ := support a hx
        have zd := («D» a).buffered hz
        have zt := («D» a).inside zd
        apply hit
        constructor
        · rw [← hzx]
          exact (L.chart (own a)).map_target zt
        · change (L.chart (own a)) (x y) ∈ («D» a).domain
          rw [← hzx, (L.chart (own a)).right_inv zt]
          exact zd
      have zero : chartTensorField (L.chart i) (strain a) y u t = 0 := by
        have curve := quarticMetricPath_off_support L.G (means a).field (x y) off
          (inverseChartTangent (L.chart i) y u) (inverseChartTangent (L.chart i) y t)
        rw [deriv_actual_metric_path L.G (means a).field smoothG (means a).smooth] at curve
        change L.slope⁻¹ * metricCrossTerm (I := 𝓘(ℝ,E n)) L.G (means a).field (x y)
          (inverseChartTangent (L.chart i) y u) (inverseChartTangent (L.chart i) y t) = 0
        rw [curve, mul_zero]
      rw [zero, show m a y = 0 from if_neg hit, zero_mul]
  have sumAt (u t : E n) :
      chartTensorField (L.chart i)
        (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G (finiteNormalMean Finset.univ means).field) y u t =
        ∑ a, chartTensorField (L.chart i) (strain a) y u t :=
    (finite_normal_mean_strain Finset.univ means L.G L.slope).2 (x y)
      (inverseChartTangent (L.chart i) y u) (inverseChartTangent (L.chart i) y t)
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro t
  change chartTensorField (L.chart i) L.demand.val y u t -
    chartTensorField (L.chart i)
      (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G (finiteNormalMean Finset.univ means).field) y u t =
    ((1 - ∑ a, m a y) • chartTensorField (L.chart i) L.demand.val y +
      ∑ a, m a y • lead a y) u t
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, smul_eq_mul]
  rw [sumAt u t]
  simp_rw [piece]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Transfer material readings of the placed fields to the whole observing chart.
Masks with incomplete coverage retain the corresponding part of the target. -/
theorem broad_material_target_sub_placed_read_eqOn
    {n cnt : ℕ} {«ι» κ M : Type*} {S : Type}
    [Fintype «ι»] [DecidableEq «ι»] [DecidableEq κ]
    [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (L : MixedPhysicalSite κ «ι» n M) (o : «ι» → E n) (b : {w : ℝ // 0 < w})
    (own : Fin cnt → «ι») (idx : Fin cnt → Fin n → ℤ) (rank : Fin cnt → ℕ)
    («D» : ∀ a, NormalMeanChart S (rank a) L.G (L.chart (own a)) L.slope)
    (Ω : Fin cnt → Type*) [∀ a, MeasurableSpace (Ω a)]
    (A : ∀ a (z : («D» a).domain), PhysicalMeanCover («D» a) z.1 z.2 (Ω a))
    (P : ∀ a, MaterialPrimaryTable (A a)) (scalar : ℝ)
    (means : Fin cnt → QuarticMeanField n M)
    (support : ∀ a, tsupport (means a).field ⊆ (L.chart (own a)).symm '' («D» a).support) :
    let mask := fun a : Fin cnt ↦ physicalGridMask L.atlas L.center L.scale o b (own a) (idx a)
    (∀ a z, z ∈ («D» a).domain → ∀ u t : E n,
      quarticPacketComponent (L.chart (own a)) u t
        (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G (means a).field) z =
        -(mask a ((L.chart (own a)).symm z) * («D» a).materialMeanDifference (A a) (P a) L.demand scalar 0 z
          ((«D» a).stress.symm (symmetricSquareProduct (E n) u t)))) →
    ∀ i : «ι»,
    let x := ((L.chart i).symm : E n → M)
    let R := fun a : Fin cnt ↦ ((L.chart (own a)) : M → E n) ∘ x
    let m := fun (a : Fin cnt) (y : E n) ↦
      if x y ∈ (L.chart (own a)).source ∧ R a y ∈ («D» a).domain then mask a (x y) else 0
    let lead := fun (a : Fin cnt) (y : E n) ↦
      (normalMeanStressForm («D» a).stress
        ((«D» a).primaryMeanLeadingOnChart (A a) (P a) L.demand scalar (R a y))).bilinearComp
        (fderiv ℝ (R a) y) (fderiv ℝ (R a) y)
    EqOn (fun y ↦ chartTensorField (L.chart i) L.demand.val y -
      chartTensorField (L.chart i)
        (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G (finiteNormalMean Finset.univ means).field) y)
      (fun y ↦ (1 - ∑ a, m a y) • chartTensorField (L.chart i) L.demand.val y +
        ∑ a, m a y • lead a y) (L.chart i).target := by
  classical
  intro mask owner i
  refine broad_material_target_sub_placed_owner_eqOn L o b own idx rank «D»
    (fun a z ↦ normalMeanStressForm («D» a).stress
      ((«D» a).primaryMeanLeadingOnChart (A a) (P a) L.demand scalar z)) means support ?_ i
  intro a z hz u t
  rw [owner a z hz u t]
  rw [← material_leading_sub_difference_slot («D» a) (A a) (P a) L.demand scalar z hz u t]
  ring

/-- The same placed broad means retain their full original tensor defect in every observer.
The uncovered target term is explicit; target coverage and quadrature errors remain separate. -/
theorem broad_material_target_sub_placed_strain_eqOn
    {n cnt J : ℕ} {«ι» κ M : Type*} {S : Type}
    [Fintype «ι»] [DecidableEq «ι»] [DecidableEq κ]
    [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (L : MixedPhysicalSite κ «ι» n M) (o : «ι» → E n) (b v : {w : ℝ // 0 < w})
    (own : Fin cnt → «ι») (idx : Fin cnt → Fin n → ℤ) (rank : Fin cnt → ℕ)
    («D» : ∀ a, NormalMeanChart S (rank a) L.G (L.chart (own a)) L.slope)
    (Ω : Fin cnt → Type*) [∀ a, MeasurableSpace (Ω a)]
    (A : ∀ a (z : («D» a).domain), PhysicalMeanCover («D» a) z.1 z.2 (Ω a))
    (P : ∀ a, MaterialPrimaryTable (A a)) (scalar : ℝ)
    (H : ∀ a, NormalGridMeanMaterial L o b (own a) (idx a) («D» a) J v)
    (same : ∀ a, (H a).difference = («D» a).materialMeanDifference (A a) (P a) L.demand scalar 0)
    (small : (b : ℝ) ≤ 1) (fit : (v : ℝ) ≤ b)
    (means : Fin cnt → QuarticMeanField n M)
    (support : ∀ a, tsupport (means a).field ⊆ (L.chart (own a)).symm '' («D» a).support) :
    let mask := fun a : Fin cnt ↦ physicalGridMask L.atlas L.center L.scale o b (own a) (idx a)
    let tab := fun a : Fin cnt ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      («D» a).domain («D» a).openDomain («D» a).inside
    let old := fun a : Fin cnt ↦ («D» a).withPrimaryDifference (H a).difference
      (mask a ∘ ((L.chart (own a)).symm : E n → M)) (H a).smooth (tab a).smooth (H a).supported
    (∀ a y, y ∈ («D» a).domain → (means a).field ∘ ((L.chart (own a)).symm : E n → M)
      =ᶠ[𝓝 y] (old a).position) →
    ∀ (i : «ι») (O : Set (E n)), IsOpen O → O ⊆ (L.chart i).target →
    let x := ((L.chart i).symm : E n → M)
    let R := fun a : Fin cnt ↦ ((L.chart (own a)) : M → E n) ∘ x
    let m := fun (a : Fin cnt) (y : E n) ↦
      if x y ∈ (L.chart (own a)).source ∧ R a y ∈ («D» a).domain then mask a (x y) else 0
    let lead := fun (a : Fin cnt) (y : E n) ↦
      (normalMeanStressForm («D» a).stress
        ((«D» a).primaryMeanLeadingOnChart (A a) (P a) L.demand scalar (R a y))).bilinearComp
        (fderiv ℝ (R a) y) (fderiv ℝ (R a) y)
    EqOn (fun y ↦ chartTensorField (L.chart i) L.demand.val y -
      chartTensorField (L.chart i)
        (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G (finiteNormalMean Finset.univ means).field) y)
      (fun y ↦ (1 - ∑ a, m a y) • chartTensorField (L.chart i) L.demand.val y +
        ∑ a, m a y • lead a y) O := by
  classical
  intro mask tab old germs i O _ inside x R m lead y hy
  apply broad_material_target_sub_placed_read_eqOn L o b own idx rank «D» Ω A P scalar means support ?_ i (inside hy)
  intro a z hz u t
  let q := («D» a).stress.symm (symmetricSquareProduct (E n) u t)
  have chart := nativeChart_mem_maximalAtlas (L.atlas.smoothChart (own a)) (L.center (own a)) L.scale
  have smoothG : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ L.G :=
    (show ContDiff ℝ ∞ (fun p : E (criticalDim n) ↦ (L.scale : ℝ)⁻¹ • p) from
      contDiff_id.const_smul ((L.scale : ℝ)⁻¹)).contMDiff.comp L.smooth
  have kernel : (old a).forcing z ((old a).kernelPart z q) = 0 := by
    change -(mask a ((L.chart (own a)).symm z) * (H a).difference z ((old a).kernelPart z q)) = 0
    rw [(H a).compatible z hz _ ((old a).kernelPart_mem hz q), mul_zero, neg_zero]
  have hs := (old a).strain (P := means a) chart smoothG L.slope_ne hz (germs a z hz) u t
  change quarticPacketComponent (L.chart (own a)) u t
    (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G (means a).field) z =
      (old a).forcing z q - (old a).forcing z ((old a).kernelPart z q) at hs
  rw [kernel, sub_zero] at hs
  change quarticPacketComponent (L.chart (own a)) u t
    (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G (means a).field) z =
      -(mask a ((L.chart (own a)).symm z) * (H a).difference z q) at hs
  simpa only [same a] using hs

private theorem occupied_grid_global_residual {n cnt : ℕ} {«ι» κ M : Type*}
    [Fintype «ι»] [DecidableEq «ι»] [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
    (L : MixedPhysicalSite κ «ι» n M) (o : «ι» → E n) (b : {w : ℝ // 0 < w})
    (box : Finset (Fin n → ℤ)) (enough : ∀ i x, x ∈ tsupport (L.atlas.part i) →
      gridCardinalStencil (nativeChart (L.chart i) (o i) b x) ⊆ box)
    (slot : Fin cnt ↪ ↥((Finset.univ : Finset «ι») ×ˢ box))
    (covered : ∀ c : ↥((Finset.univ : Finset «ι») ×ˢ box),
      (physicalGridSourceBody L.atlas L.center L.scale o b c.val.1 c.val.2).Nonempty →
      ∃ a : Fin cnt, slot a = c)
    (Ω : Fin cnt → Set (E n)) (body : ∀ a, physicalGridSourceBody L.atlas L.center L.scale o b
      (slot a).val.1 (slot a).val.2 ⊆ Ω a)
    (T : TensorSection (I := 𝓘(ℝ,E n)) (M := M)) (i : «ι») :
    let own := fun a : Fin cnt ↦ L.chart (slot a).val.1
    let mask := fun a : Fin cnt ↦ physicalGridMask L.atlas L.center L.scale o b (slot a).val.1 (slot a).val.2
    let x := ((L.chart i).symm : E n → M)
    let R := fun a : Fin cnt ↦ ((own a) : M → E n) ∘ x
    let mass := fun (a : Fin cnt) (y : E n) ↦ if x y ∈ (own a).source ∧ R a y ∈ Ω a then mask a (x y) else 0
    let lead := fun (a : Fin cnt) (y : E n) ↦
      (chartTensorField (own a) L.demand.val (R a y) - chartTensorField (own a) T (R a y)).bilinearComp
        (fderiv ℝ (R a) y) (fderiv ℝ (R a) y)
    EqOn (fun y ↦ (1 - ∑ a, mass a y) • chartTensorField (L.chart i) L.demand.val y +
      ∑ a, mass a y • lead a y) (fun y ↦ chartTensorField (L.chart i) L.demand.val y -
      chartTensorField (L.chart i) T y) (L.chart i).target := by
  classical
  intro own mask x R mass lead y hy
  have grid := physicalGrid_effective_mask_read L o b box enough slot covered Ω body
  have total : (∑ a, mass a y) = 1 := grid.2.1 (x y)
  change (1 - ∑ a, mass a y) • chartTensorField (L.chart i) L.demand.val y +
      ∑ a, mass a y • lead a y = chartTensorField (L.chart i) L.demand.val y -
        chartTensorField (L.chart i) T y
  rw [total, sub_self, zero_smul, zero_add]
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro t
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  change (∑ a, mass a y *
    (quarticPacketComponent (own a) (fderiv ℝ (R a) y u) (fderiv ℝ (R a) y t) L.demand.val (R a y) -
      quarticPacketComponent (own a) (fderiv ℝ (R a) y u) (fderiv ℝ (R a) y t) T (R a y))) =
    quarticPacketComponent (L.chart i) u t L.demand.val y - quarticPacketComponent (L.chart i) u t T y
  simp only [mul_sub, Finset.sum_sub_distrib]
  exact congrArg₂ (fun s t : ℝ ↦ s - t) (grid.2.2 i L.demand.val u t hy) (grid.2.2 i T u t hy)

/-- The original full grid puts one placed material mean at each physical cut.
Its target minus the placed strain is the weighted sum of the transported leading forms. -/
theorem broad_material_target_sub_placed_strain_eqOn_grid
    {n cnt J : ℕ} {«ι» κ M : Type*} {S : Type}
    [Fintype «ι»] [DecidableEq «ι»] [DecidableEq κ]
    [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (L : MixedPhysicalSite κ «ι» n M) (o : «ι» → E n) (b v : {w : ℝ // 0 < w})
    (box : Finset (Fin n → ℤ))
    (enough : ∀ i x, x ∈ tsupport (L.atlas.part i) →
      gridCardinalStencil (nativeChart (L.chart i) (o i) b x) ⊆ box)
    (slot : Fin cnt ≃ ↥((Finset.univ : Finset «ι») ×ˢ box)) (rank : Fin cnt → ℕ)
    («D» : ∀ a, NormalMeanChart S (rank a) L.G (L.chart (slot a).val.1) L.slope)
    (body : ∀ a, physicalGridSourceBody L.atlas L.center L.scale o b (slot a).val.1
      (slot a).val.2 ⊆ («D» a).domain)
    (Ω : Fin cnt → Type*) [∀ a, MeasurableSpace (Ω a)]
    (A : ∀ a (z : («D» a).domain), PhysicalMeanCover («D» a) z.1 z.2 (Ω a))
    (P : ∀ a, MaterialPrimaryTable (A a)) (scalar : ℝ)
    (H : ∀ a, NormalGridMeanMaterial L o b (slot a).val.1 (slot a).val.2 («D» a) J v)
    (same : ∀ a, (H a).difference = («D» a).materialMeanDifference (A a) (P a) L.demand scalar 0)
    (small : (b : ℝ) ≤ 1) (fit : (v : ℝ) ≤ b)
    (means : Fin cnt → QuarticMeanField n M)
    (support : ∀ a, tsupport (means a).field ⊆ (L.chart (slot a).val.1).symm '' («D» a).support) :
    let mask := fun a : Fin cnt ↦ physicalGridMask L.atlas L.center L.scale o b
      (slot a).val.1 (slot a).val.2
    let tab := fun a : Fin cnt ↦ normalMean_physical_mask_jets L o b (slot a).val.1
      (slot a).val.2 (J+1) v small fit («D» a).domain («D» a).openDomain («D» a).inside
    let old := fun a : Fin cnt ↦ («D» a).withPrimaryDifference (H a).difference
      (mask a ∘ ((L.chart (slot a).val.1).symm : E n → M))
      (H a).smooth (tab a).smooth (H a).supported
    (∀ a y, y ∈ («D» a).domain → (means a).field ∘ ((L.chart (slot a).val.1).symm : E n → M)
      =ᶠ[𝓝 y] (old a).position) →
    ∀ (i : «ι») (O : Set (E n)), IsOpen O → O ⊆ (L.chart i).target →
    let x := ((L.chart i).symm : E n → M)
    let R := fun a : Fin cnt ↦ ((L.chart (slot a).val.1) : M → E n) ∘ x
    let lead := fun (a : Fin cnt) (y : E n) ↦
      (normalMeanStressForm («D» a).stress
        ((«D» a).primaryMeanLeadingOnChart (A a) (P a) L.demand scalar (R a y))).bilinearComp
        (fderiv ℝ (R a) y) (fderiv ℝ (R a) y)
    let lhs := fun y ↦ chartTensorField (L.chart i) L.demand.val y -
      chartTensorField (L.chart i)
        (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G (finiteNormalMean Finset.univ means).field) y
    let rhs := fun y ↦ ∑ a, mask a (x y) • lead a y
    EqOn lhs rhs O ∧ ∀ k : ℕ,
      EqOn (iteratedFDerivWithin ℝ k lhs O) (iteratedFDerivWithin ℝ k rhs O) O := by
  classical
  intro mask tab old germs i O hO inside x R lead lhs rhs
  let own := fun a : Fin cnt ↦ (slot a).val.1
  let idx := fun a : Fin cnt ↦ (slot a).val.2
  let eff := fun (a : Fin cnt) (y : E n) ↦
    if x y ∈ (L.chart (own a)).source ∧ R a y ∈ («D» a).domain then mask a (x y) else 0
  have grid := physicalGrid_effective_mask_read L o b box enough slot.toEmbedding (fun c _ ↦ slot.surjective c)
    (fun a ↦ («D» a).domain) body
  have maskEq (a : Fin cnt) (y : E n) : eff a y = mask a (x y) := grid.1 a (x y)
  have maskSum (p : M) : ∑ a, mask a p = 1 :=
    (Finset.sum_congr rfl (fun a _ ↦ (grid.1 a p).symm)).trans (grid.2.1 p)
  have general : EqOn lhs (fun y ↦
      (1 - ∑ a, eff a y) • chartTensorField (L.chart i) L.demand.val y +
        ∑ a, eff a y • lead a y) O :=
    broad_material_target_sub_placed_strain_eqOn L o b v own idx rank «D» Ω A P scalar H same
      small fit means support germs i O hO inside
  have eq : EqOn lhs rhs O := by
    intro y hy
    have hzero : (0 : ℝ) • chartTensorField (L.chart i) L.demand.val y = 0 := by
      ext u t
      simp [ContinuousLinearMap.smul_apply]
    simpa only [maskEq, maskSum (x y), sub_self, hzero, zero_add, rhs] using general hy
  exact ⟨eq, fun k ↦ eq.iteratedFDerivWithin k⟩

section ObserverRechart

open scoped TensorProduct
open GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance mtjObserverRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private noncomputable local instance mtjObserverSquareNormed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

private theorem normalMean_observer_shape
    {n k : ℕ} {M : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {σ : ℝ}
    {e d : OpenPartialHomeomorph M (E n)} («D» : NormalMeanChart S k F e σ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) 2 F)
    (y : E n) (hy : y ∈ d.target) (hit : d.symm y ∈ e.source)
    (active : e (d.symm y) ∈ «D».domain) :
    let R := (e : M → E n) ∘ (d.symm : E n → M)
    let Fd := F ∘ (d.symm : E n → M)
    let N := (LinearMap.range (fderiv ℝ Fd y).toLinearMap)ᗮ
    (∀ b : E k, «D».frame (R y) b ∈ N) ∧
      ∀ u v : E n,
        «D».row (R y) («D».stress.symm (symmetricSquareProduct (E n)
          (fderiv ℝ R y u) (fderiv ℝ R y v))) =
          σ⁻¹ • («D».frame (R y)).adjoint
            (N.starProjection (fderiv ℝ (fderiv ℝ Fd) y u v)) := by
  intro R Fd N
  let Fe := F ∘ (e.symm : E n → M)
  let Ne := (LinearMap.range (fderiv ℝ Fe (R y)).toLinearMap)ᗮ
  let U := d.target ∩ (d.symm : E n → M) ⁻¹' e.source
  have hU : IsOpen U := d.isOpen_inter_preimage_symm e.open_source
  have hu : y ∈ U := ⟨hy, hit⟩
  have hRy : R y ∈ e.target := e.map_source hit
  have back : e.symm (R y) = d.symm y := e.left_inv hit
  have ne : N = Ne := by
    have obs := CriticalEmbedding.Installation.chart_firstJetNormal_eq F d hd y hy
      ((hF (d.symm y)).mdifferentiableAt (by norm_num))
    have own := CriticalEmbedding.Installation.chart_firstJetNormal_eq F e he (R y) hRy
      ((hF (e.symm (R y))).mdifferentiableAt (by norm_num))
    rw [back] at own
    exact obs.trans own.symm
  have projCongr (K K' : Submodule ℝ (E (criticalDim n))) [K.HasOrthogonalProjection]
      [K'.HasOrthogonalProjection] (h : K = K') : K.starProjection = K'.starProjection := by
    subst K'
    rfl
  have projEq := projCongr N Ne ne
  refine ⟨?_, ?_⟩
  · intro b
    rw [ne]
    exact «D».normal (R y) active b
  · intro u v
    have rep : Fd =ᶠ[𝓝 y] Fe ∘ R := by
      filter_upwards [hU.mem_nhds hu] with t ht
      change F (d.symm t) = F (e.symm (e (d.symm t)))
      rw [e.left_inv ht.2]
    have smoothFe : ContDiffAt ℝ 2 Fe (R y) :=
      ((hF (e.symm (R y))).comp (R y)
        ((contMDiffAt_symm_of_mem_maximalAtlas he hRy).of_le (by simp))).contDiffAt
    have smoothR : ContDiffAt ℝ 2 R y :=
      ((maximalTransition_contDiffOn he hd).contDiffAt (hU.mem_nhds hu)).of_le (by simp)
    have kill (t : E n) : N.starProjection (fderiv ℝ Fe (R y) t) = 0 := by
      rw [projEq]
      exact Submodule.starProjection_orthogonal_apply_eq_zero
        (show fderiv ℝ Fe (R y) t ∈ LinearMap.range (fderiv ℝ Fe (R y)).toLinearMap from
          ⟨t, rfl⟩)
    have projected : N.starProjection (fderiv ℝ (fderiv ℝ Fd) y u v) =
        Ne.starProjection (fderiv ℝ (fderiv ℝ Fe) (R y) (fderiv ℝ R y u) (fderiv ℝ R y v)) := by
      calc
        _ = N.starProjection (fderiv ℝ (fderiv ℝ (Fe ∘ R)) y u v) := by
          rw [rep.fderiv.fderiv_eq]
        _ = N.starProjection
            (fderiv ℝ (fderiv ℝ Fe) (R y) (fderiv ℝ R y u) (fderiv ℝ R y v)) :=
          GlobalEmbedding.Paper.projected_hessian_chain Fe R N.starProjection y smoothFe smoothR kill u v
        _ = _ := by rw [projEq]
    rw [projected]
    exact «D».shape (R y) active (fderiv ℝ R y u) (fderiv ℝ R y v)

/-- A genuine local normal-mean model in the observing chart represents the same placed field.
The original row, frame and degree-zero forcing are transported through the same two chart slots. -/
theorem NormalMeanChart.exists_observer_active_reading
    {n k : ℕ} {M : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {σ : ℝ}
    {e d : OpenPartialHomeomorph M (E n)} («D» : NormalMeanChart S k F e σ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) 2 F)
    (P : QuarticMeanField n M)
    (germ : ∀ p ∈ «D».domain, P.field ∘ (e.symm : E n → M) =ᶠ[𝓝 p] «D».position)
    (ann : ∀ p ∈ «D».domain, ∀ q ∈ («D».row p).ker, «D».forcing p q = 0)
    (z : E n) (hz : z ∈ d.target) (hit : d.symm z ∈ e.source)
    (active : e (d.symm z) ∈ «D».domain) :
    let R := (e : M → E n) ∘ (d.symm : E n → M)
    ∃ (D' : NormalMeanChart S k F d σ) (O : Set (E n)),
      IsOpen O ∧ z ∈ O ∧ O ⊆ D'.domain ∧ D'.stress = «D».stress ∧
      D'.frame = «D».frame ∘ R ∧ D'.metric = «D».metric ∘ R ∧
      (∀ y ∈ D'.domain, d.symm y ∈ e.source ∧ R y ∈ «D».domain) ∧
      (∀ y ∈ D'.domain, ∀ u v : E n,
        D'.row y («D».stress.symm (symmetricSquareProduct (E n) u v)) =
        «D».row (R y) («D».stress.symm (symmetricSquareProduct (E n)
          (fderiv ℝ R y u) (fderiv ℝ R y v)))) ∧
      EqOn (P.field ∘ (d.symm : E n → M)) D'.position O ∧
      (∀ y ∈ O, ∀ q ∈ (D'.row y).ker, D'.forcing y q = 0) ∧
      (∀ u v : E n, EqOn
        (fun y ↦ D'.forcing y (D'.stress.symm (symmetricSquareProduct (E n) u v)))
        (fun y ↦ «D».forcing (R y) («D».stress.symm (symmetricSquareProduct (E n)
          (fderiv ℝ R y u) (fderiv ℝ R y v)))) O) ∧
      NormalMeanReading F d σ P O
        (fun u v y ↦ D'.forcing y (D'.stress.symm (symmetricSquareProduct (E n) u v))) := by
  classical
  intro R
  let U₀ := d.target ∩ (d.symm : E n → M) ⁻¹' e.source
  have open₀ : IsOpen U₀ := d.isOpen_inter_preimage_symm e.open_source
  have reg₀ : ContDiffOn ℝ ∞ R U₀ := maximalTransition_contDiffOn he hd
  let U := U₀ ∩ R ⁻¹' «D».domain
  have openU : IsOpen U := reg₀.continuousOn.isOpen_inter_preimage open₀ «D».openDomain
  have center : z ∈ U := ⟨⟨hz,hit⟩,active⟩
  have reg : ContDiffOn ℝ ∞ R U := reg₀.mono Set.inter_subset_left
  have maps : MapsTo R U «D».domain := fun _ hy ↦ hy.2
  obtain ⟨χ,V,hχ,compactχ,tsχ,_,openV,centerV,one⟩ :=
    Smoothing.exists_buffer_cutoff (inner := ({z} : Set (E n))) isCompact_singleton openU
      (Set.singleton_subset_iff.mpr center)
  let O := U ∩ V
  let C : S ≃L[ℝ] SymmetricSquare (E n) := «D».stress.toContinuousLinearEquiv
  let J (y : E n) : S →L[ℝ] S := C.symm.toContinuousLinearMap.comp
    ((symmetricSquareMapL (fderiv ℝ R y)).comp C.toContinuousLinearMap)
  have dr : ContDiffOn ℝ ∞ (fderiv ℝ R) U :=
    reg.fderiv_of_isOpen openU (m := ∞) (by simp)
  have lifted : ContDiffOn ℝ ∞ (fun y ↦ symmetricSquareMapL (fderiv ℝ R y)) U :=
    (smooth_symmetric_square_transport (E := E n) (F := E n) (n := ∞)).comp_contDiffOn dr
  have jSmooth : ContDiffOn ℝ ∞ J U :=
    (contDiffOn_const (c := C.symm.toContinuousLinearMap)).clm_comp
      (lifted.clm_comp (contDiffOn_const (c := C.toContinuousLinearMap)))
  have jPure (y u v : E n) :
      J y («D».stress.symm (symmetricSquareProduct (E n) u v)) =
        «D».stress.symm (symmetricSquareProduct (E n) (fderiv ℝ R y u) (fderiv ℝ R y v)) := by
    change «D».stress.symm (symmetricSquareMapL (fderiv ℝ R y)
      («D».stress («D».stress.symm _))) = _
    rw [«D».stress.apply_symm_apply, symmetricSquareMapL_product]
  have jOnto (y : E n) (hy : y ∈ U) : Function.Surjective (J y) := by
    let back := (d : M → E n) ∘ (e.symm : E n → M)
    let U₁ := e.target ∩ (e.symm : E n → M) ⁻¹' d.source
    have open₁ : IsOpen U₁ := e.isOpen_inter_preimage_symm d.open_source
    have h₁ : R y ∈ U₁ := by
      refine ⟨e.map_source hy.1.2, ?_⟩
      change e.symm (e (d.symm y)) ∈ d.source
      rw [e.left_inv hy.1.2]
      exact d.map_target hy.1.1
    have rev : back (R y) = y := by
      simp only [back,R,Function.comp_apply,e.left_inv hy.1.2,d.right_inv hy.1.1]
    have revReg : ContDiffOn ℝ ∞ back U₁ := maximalTransition_contDiffOn hd he
    have localId : R ∘ back =ᶠ[𝓝 (R y)] (id : E n → E n) := by
      filter_upwards [open₁.mem_nhds h₁] with p hp
      change e (d.symm (d (e.symm p))) = p
      rw [d.left_inv hp.2, e.right_inv hp.1]
    have hr : DifferentiableAt ℝ R (back (R y)) := by
      rw [rev]
      exact (reg.contDiffAt (openU.mem_nhds hy)).differentiableAt (by simp)
    have chain := fderiv_comp (R y) hr
      ((revReg.contDiffAt (open₁.mem_nhds h₁)).differentiableAt (by simp))
    rw [rev,localId.fderiv_eq,fderiv_id] at chain
    intro q
    refine ⟨«D».stress.symm (symmetricSquareMapL (fderiv ℝ back (R y)) («D».stress q)), ?_⟩
    change «D».stress.symm (symmetricSquareMapL (fderiv ℝ R y)
      («D».stress («D».stress.symm _))) = q
    rw [«D».stress.apply_symm_apply,symmetricSquareMapL_apply,symmetricSquareMapL_apply,
      symmetricSquareMap_comp,chain.symm,symmetricSquareMap_id,«D».stress.symm_apply_apply]
  let D' : NormalMeanChart S k F d σ := {
    domain := U
    openDomain := openU
    inside := fun _ hy ↦ hy.1.1
    support := tsupport χ
    compact := compactχ
    buffered := tsχ
    stress := «D».stress
    metric := «D».metric ∘ R
    row := fun y ↦ («D».row (R y)).comp (J y)
    frame := «D».frame ∘ R
    forcing := fun y ↦ χ y • ((«D».forcing (R y)).comp (J y))
    metricSmooth := «D».metricSmooth.comp reg maps
    rowSmooth := («D».rowSmooth.comp reg maps).clm_comp jSmooth
    frameSmooth := «D».frameSmooth.comp reg maps
    forcingSmooth := hχ.contDiffOn.smul ((«D».forcingSmooth.comp reg maps).clm_comp jSmooth)
    positive := fun y hy ↦ «D».positive (R y) hy.2
    onto := fun y hy ↦ («D».onto (R y) hy.2).comp (jOnto y hy)
    vanishes := by
      intro y _ hy
      have off : χ y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds
      rw [off,zero_smul]
    normal := fun y hy ↦ (normalMean_observer_shape «D» he hd hF y hy.1.1 hy.1.2 hy.2).1
    shape := by
      intro y hy u v
      change «D».row (R y) (J y («D».stress.symm (symmetricSquareProduct (E n) u v))) = _
      rw [jPure]
      exact (normalMean_observer_shape «D» he hd hF y hy.1.1 hy.1.2 hy.2).2 u v }
  have placeAnn (y : E n) (hy : y ∈ O) (q : S) (hq : q ∈ (D'.row y).ker) :
      D'.forcing y q = 0 := by
    have oldKer : J y q ∈ («D».row (R y)).ker := hq
    change χ y • («D».forcing (R y) (J y q)) = 0
    rw [ann (R y) hy.1.2 (J y q) oldKer,smul_zero]
  have samePos : EqOn (P.field ∘ (d.symm : E n → M)) D'.position O := by
    intro y hy
    have coeff : metricRowCoefficient (D'.metric y) (D'.row y) (D'.forcing y) =
        metricRowCoefficient («D».metric (R y)) («D».row (R y)) («D».forcing (R y)) := by
      apply ContinuousLinearMap.ext
      intro p
      obtain ⟨q,rfl⟩ := D'.onto y hy.1 p
      rw [D'.recovered_of_annihilates hy.1 q (placeAnn y hy)]
      change (χ y • ((«D».forcing (R y)).comp (J y))) q =
        metricRowCoefficient («D».metric (R y)) («D».row (R y)) («D».forcing (R y))
          («D».row (R y) (J y q))
      rw [one hy.2,one_smul]
      exact («D».recovered_of_annihilates hy.1.2 (J y q) (ann (R y) hy.1.2)).symm
    have coeff' : D'.coefficient y = «D».coefficient (R y) :=
      congrArg (fun t : StrongDual ℝ (E k) ↦ (-1/2 : ℝ) • t) coeff
    change P.field (d.symm y) =
      «D».frame (R y) ((InnerProductSpace.toDual ℝ (E k)).symm (D'.coefficient y))
    rw [coeff']
    have val := (germ (R y) hy.1.2).eq_of_nhds
    change P.field (e.symm (e (d.symm y))) = «D».position (R y) at val
    rw [e.left_inv hy.1.1.2] at val
    exact val
  refine ⟨D',O,openU.inter openV,⟨center,centerV (Set.mem_singleton z)⟩,
    Set.inter_subset_left,rfl,rfl,rfl,(fun _ hy ↦ ⟨hy.1.2,hy.2⟩),?_,samePos,placeAnn,?_,
    NormalMeanReading.active D' Set.inter_subset_left samePos placeAnn⟩
  · intro y _ u v
    change «D».row (R y) (J y («D».stress.symm (symmetricSquareProduct (E n) u v))) = _
    rw [jPure]
  · intro u v y hy
    change χ y • «D».forcing (R y) (J y («D».stress.symm (symmetricSquareProduct (E n) u v))) = _
    rw [one hy.2,one_smul,jPure]

/-- The same finite placed normal family has genuine readings in every observing chart.
Each observation uses one common open window, including when the finite family is empty. -/
theorem exists_observer_normal_readings_of_placed
    {n cnt : ℕ} {M : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {σ : ℝ}
    (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) 2 F)
    (owner : Fin cnt → OpenPartialHomeomorph M (E n))
    (maximal : ∀ a, owner a ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (rank : Fin cnt → ℕ)
    («D» : ∀ a, NormalMeanChart S (rank a) F (owner a) σ)
    (means : Fin cnt → QuarticMeanField n M)
    (support : ∀ a, tsupport (means a).field ⊆ (owner a).symm '' («D» a).support)
    (germ : ∀ a y, y ∈ («D» a).domain →
      (means a).field ∘ ((owner a).symm : E n → M) =ᶠ[𝓝 y] («D» a).position)
    (ann : ∀ a y, y ∈ («D» a).domain →
      ∀ q ∈ ((«D» a).row y).ker, («D» a).forcing y q = 0)
    (d : OpenPartialHomeomorph M (E n))
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (z : E n) (hz : z ∈ d.target) :
    ∃ (O : Set (E n)) (read : Fin cnt → E n → E n → E n → ℝ),
      IsOpen O ∧ z ∈ O ∧ O ⊆ d.target ∧
        ∀ a, NormalMeanReading F d σ (means a) O (read a) := by
  classical
  have localRead (a : Fin cnt) :
      ∃ (U : Set (E n)) (read : E n → E n → E n → ℝ), IsOpen U ∧ z ∈ U ∧
        ∀ W ⊆ U, NormalMeanReading F d σ (means a) W read := by
    by_cases present : d.symm z ∈ tsupport (means a).field
    · obtain ⟨p, hp, hpx⟩ := support a present
      have domainMem : p ∈ («D» a).domain := («D» a).buffered hp
      have targetMem : p ∈ (owner a).target := («D» a).inside domainMem
      have ownerMem : d.symm z ∈ (owner a).source := by
        rw [← hpx]
        exact (owner a).map_target targetMem
      have activeMem : (owner a) (d.symm z) ∈ («D» a).domain := by
        rw [← hpx, (owner a).right_inv targetMem]
        exact domainMem
      obtain ⟨D', U, hU, hzU, inU, _, _, _, _, _, same, kill, _, _⟩ :=
        («D» a).exists_observer_active_reading (maximal a) hd hF (means a)
          (germ a) (ann a) z hz ownerMem activeMem
      refine ⟨U, (fun u v y ↦ D'.forcing y (D'.stress.symm
        (symmetricSquareProduct (E n) u v))), hU, hzU, ?_⟩
      intro W hW
      exact NormalMeanReading.active D' (hW.trans inU)
        (fun _ hy ↦ same (hW hy)) (fun y hy ↦ kill y (hW hy))
    · let U := d.target ∩ (d.symm : E n → M) ⁻¹' (tsupport (means a).field)ᶜ
      have hU : IsOpen U :=
        d.isOpen_inter_preimage_symm (isClosed_tsupport (means a).field).isOpen_compl
      refine ⟨U, (fun _ _ _ ↦ 0), hU, ⟨hz, present⟩, ?_⟩
      intro W hW
      exact NormalMeanReading.inactive (fun _ hy ↦ (hW hy).2)
  choose U read hOpen hMem shrink using localRead
  refine ⟨d.target ∩ ⋂ a, U a, read, d.open_target.inter (isOpen_iInter_of_finite hOpen),
    ⟨hz, Set.mem_iInter.mpr hMem⟩, Set.inter_subset_left, ?_⟩
  intro a
  exact shrink a _ (fun _ hy ↦ Set.mem_iInter.mp hy.2 a)

end ObserverRechart


private theorem placed_right_jet_in_observer
    {n cnt : ℕ} {κ «ι» M : Type*} {S : Type}
    [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (L : MixedPhysicalSite κ «ι» n M) (owner : Fin cnt → «ι») (rank : Fin cnt → ℕ)
    («D» : ∀ j, NormalMeanChart S (rank j) L.G (L.chart (owner j)) L.slope)
    (means : Fin cnt → QuarticMeanField n M)
    (support : ∀ j, tsupport (means j).field ⊆ (L.chart (owner j)).symm '' («D» j).support)
    (germ : ∀ j y, y ∈ («D» j).domain →
      (means j).field ∘ ((L.chart (owner j)).symm : E n → M) =ᶠ[𝓝 y] («D» j).position)
    (a : «ι») {z : E n} (hz : z ∈ L.obs a) (u t : E n) (continuum : E n → ℝ)
    {k : ℕ} {right : ℝ} (jet : QuarticComponentJet (fun y ↦ continuum y -
      quarticPacketComponent (L.chart a) u t (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G
        (finiteNormalMean Finset.univ means).field) y) z k L.δ right) :
    ∃ (O : Set (E n)) (read : Fin cnt → E n → E n → E n → ℝ), IsOpen O ∧ z ∈ O ∧
      (∀ j, NormalMeanReading L.G (L.chart a) L.slope (means j) O (read j)) ∧
      Nonempty (QuarticComponentJet (fun y ↦ continuum y - ∑ j, read j u t y) z k L.δ right) := by
  classical
  let projected (j : Fin cnt) := RealizedNormalMean.rowPartChart («D» j)
  have placed (j : Fin cnt) (y : E n) (hy : y ∈ («D» j).domain) :
      (means j).field ∘ ((L.chart (owner j)).symm : E n → M) =ᶠ[𝓝 y] (projected j).position :=
    (germ j y hy).trans (by
      filter_upwards [(«D» j).openDomain.mem_nhds hy] with x hx
      exact (RealizedNormalMean.rowPartChart_position («D» j) x hx).symm)
  have maximal (b : «ι») : L.chart b ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart b) (L.center b) L.scale
  have smoothG : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ L.G :=
    (show ContDiff ℝ ∞ (fun w : E (criticalDim n) ↦ (L.scale : ℝ)⁻¹ • w) from
      contDiff_id.const_smul ((L.scale : ℝ)⁻¹)).contMDiff.comp L.smooth
  have hzChart : z ∈ (L.chart a).target :=
    nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff a) (L.center a) L.scale hz
  obtain ⟨O, read, openO, memO, _, readings⟩ := exists_observer_normal_readings_of_placed
    (smoothG.of_le (by simp)) (fun j ↦ L.chart (owner j)) (fun j ↦ maximal (owner j))
    rank projected means support placed
    (fun j y _ q hq ↦ RealizedNormalMean.rowPartChart_annihilates («D» j) (z := y) q hq)
    (L.chart a) (maximal a) z hzChart
  let W := jet.window ∩ O
  have openW : IsOpen W := jet.isOpen.inter openO
  have memW : z ∈ W := ⟨jet.mem, memO⟩
  have same : EqOn (fun y ↦ continuum y - ∑ j, read j u t y)
      (fun y ↦ continuum y - quarticPacketComponent (L.chart a) u t
        (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G (finiteNormalMean Finset.univ means).field) y) W := by
    intro y hy
    have terms (j : Fin cnt) (_ : j ∈ (Finset.univ : Finset (Fin cnt))) :=
      (readings j).eq_strain smoothG (maximal a) L.slope_ne openO y hy.2 u t
    have total := (finite_normal_mean_strain Finset.univ means L.G L.slope).2 ((L.chart a).symm y)
      (inverseChartTangent (L.chart a) y u) (inverseChartTangent (L.chart a) y t)
    exact congrArg (fun q : ℝ ↦ continuum y - q) (total.trans (Finset.sum_congr rfl terms)).symm
  refine ⟨O, read, openO, memO, readings, ⟨⟨W, openW, memW, ?_, ?_⟩⟩⟩
  · exact (jet.reg.mono (show W ⊆ jet.window from Set.inter_subset_left)).congr_of_mem
      (fun _ hy ↦ same hy) memW
  · rw [same.iteratedFDerivWithin (𝕜 := ℝ) k memW]
    exact jet.restrict_bound openW memW

open scoped NNReal in
/-- The original broad normal sources and the two actual physical error jets
fill the existing material mean record with the same fields and purchased prices. -/
def _root_.CriticalEmbedding.Convergence.MaterialGridMeanData.of_broad_physical_error_jets
    {n q cnt : ℕ} {κ «ι» M BIdx F : Type*} {S : Type}
    [DecidableEq κ] [Fintype «ι»] [DecidableEq «ι»] [Fintype BIdx] [DecidableEq BIdx]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (βbasis : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis BIdx ℝ F)
    (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (U V Z : MixedPhysicalWeight κ n M) (means : Fin cnt → QuarticMeanField n M)
    (source : SpatialNormalMeanSources (q := q) stress βbasis basis site phase wave r m rates raw
      (0 : Fin 2).castSucc cnt means 0) :
    let L := site.withMaterialPhases phase wave
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let params := pricedGridParameters (κ := κ) (q := q) stress βbasis basis site.atlas win r m rates raw
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
    let C : ℝ≥0 := ((grade + 3 : ℕ) : ℝ≥0) * (raw.mean 0).coefficient
    let value : «ι» → E n → ℝ := fun _ _ ↦ (C : ℝ) * L.δ ^ (-3 / 2 : ℝ)
    let error : «ι» → E n → ℕ → ℝ := fun _ _ _ ↦
      (raw.meanError 0 : ℝ) * site.amplitude ^ (1 + 1 / 8 : ℝ)
    site.exponent = blockExponent r + 2 * params.β → (raw.mean 0).loss = 0 →
      C ≤ raw.meanMovement 0 →
      (∀ a z, z ∈ L.obs a → ∀ k ≤ grade, ∀ u t : E n,
        ∃ (continuum : E n → ℝ) (left right : ℝ),
          left + right ≤ error a z k * (‖u‖ * ‖t‖) ∧
          Nonempty (QuarticComponentJet (fun y ↦
            (mixedChartLift L U V Z (0 : Fin 2).castSucc).formalMean a (L.chart a) u t y - continuum y)
            z k L.δ left) ∧
          Nonempty (QuarticComponentJet (fun y ↦ continuum y - quarticPacketComponent (L.chart a) u t
            (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G (finiteNormalMean Finset.univ means).field) y)
            z k L.δ right)) →
      MaterialGridMeanData (q := q) stress βbasis basis site phase wave r m rates raw U V Z
        (0 : Fin 2).castSucc := by
  classical
  intro L win params grade C value error width loss0 reserve physical
  have paid := SpatialNormalMeanSources.broad_movement_bound (q := q) stress βbasis basis
    site phase wave r m rates raw means source width loss0
  have sources (l : Fin 2) (hl : l.castSucc = (0 : Fin 2).castSucc) :
      Nonempty (SpatialNormalMeanSources (q := q) stress βbasis basis site phase wave
        r m rates raw (0 : Fin 2).castSucc cnt means l) := by
    have h : l = 0 := Fin.ext (congrArg (fun i : Fin 3 => i.val) hl)
    subst l
    exact ⟨source⟩
  have comparison (a : «ι») (z : E n) (_ : z ∈ L.obs a) (k : ℕ) (_ : k ≤ grade) :
      (Real.sqrt site.amplitude)^2 * error a z k ≤
        (raw.meanError 0 : ℝ) * site.amplitude ^ (2 + 1/8 : ℝ) := by
    change (Real.sqrt site.amplitude)^2 * ((raw.meanError 0 : ℝ) *
      site.amplitude ^ (1 + 1/8 : ℝ)) ≤ _
    rw [Real.sq_sqrt site.positive.le]
    have pay : site.amplitude ^ (2 + 1/8 : ℝ) =
        site.amplitude * site.amplitude ^ (1 + 1/8 : ℝ) := by
      rw [show (2 + 1/8 : ℝ) = 1 + (1 + 1/8 : ℝ) by ring,
        Real.rpow_add site.positive, Real.rpow_one]
    rw [pay]
    exact le_of_eq (mul_left_comm _ _ _)
  have remaining (a : «ι») (z : E n) (hz : z ∈ L.obs a) (k : ℕ) (hk : k ≤ grade)
      (u t : E n) :
      ∃ (O : Set (E n)) (read : Fin cnt → E n → E n → E n → ℝ)
          (continuum : E n → ℝ) (left right : ℝ), IsOpen O ∧ z ∈ O ∧
        (∀ j ∈ Finset.univ, NormalMeanReading L.G (L.chart a) L.slope (means j) O (read j)) ∧
        left + right ≤ error a z k * (‖u‖ * ‖t‖) ∧
        Nonempty (QuarticComponentJet (fun y ↦
          (mixedChartLift L U V Z (0 : Fin 2).castSucc).formalMean a (L.chart a) u t y - continuum y)
          z k L.δ left) ∧
        Nonempty (QuarticComponentJet (fun y ↦ continuum y - ∑ j, read j u t y)
          z k L.δ right) := by
    obtain ⟨continuum, left, right, budget, leftJet, ⟨rightJet⟩⟩ := physical a z hz k hk u t
    obtain ⟨O, read, openO, memO, readings, observed⟩ :=
      CriticalEmbedding.Endpoint.placed_right_jet_in_observer L source.owner source.rank source.chart
        means source.support source.germ a hz u t continuum rightJet
    exact ⟨O, read, continuum, left, right, openO, memO, (fun j _ ↦ readings j), budget, leftJet, observed⟩
  refine MaterialGridMeanData.of_spatialNormalSources (q := q) stress βbasis basis site phase wave
    r m rates raw U V Z (0 : Fin 2).castSucc cnt means width sources value error paid.1
    remaining ?_ comparison
  intro a z hz
  convert paid.2 reserve a z hz using 1 <;> norm_num [value, C, grade, L]



/-- Enumerating every nonempty physical cut once keeps the original grid prices,
actual supports and all-order target identity without requiring material on empty cuts. -/
theorem broad_material_target_sub_placed_strain_eqOn_active_grid
    {n cnt J : ℕ} {«ι» κ M : Type*} {S : Type}
    [Fintype «ι»] [DecidableEq «ι»] [DecidableEq κ]
    [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (L : MixedPhysicalSite κ «ι» n M) (o : «ι» → E n) (b v : {w : ℝ // 0 < w})
    (box : Finset (Fin n → ℤ))
    (enough : ∀ i x, x ∈ tsupport (L.atlas.part i) →
      gridCardinalStencil (nativeChart (L.chart i) (o i) b x) ⊆ box)
    (slot : Fin cnt ↪ ↥((Finset.univ : Finset «ι») ×ˢ box))
    (covered : ∀ c : ↥((Finset.univ : Finset «ι») ×ˢ box),
      (physicalGridSourceBody L.atlas L.center L.scale o b c.val.1 c.val.2).Nonempty →
        ∃ a : Fin cnt, slot a = c)
    (rank : Fin cnt → ℕ)
    («D» : ∀ a, NormalMeanChart S (rank a) L.G (L.chart (slot a).val.1) L.slope)
    (body : ∀ a, physicalGridSourceBody L.atlas L.center L.scale o b (slot a).val.1
      (slot a).val.2 ⊆ («D» a).domain)
    (Ω : Fin cnt → Type*) [∀ a, MeasurableSpace (Ω a)]
    (A : ∀ a (z : («D» a).domain), PhysicalMeanCover («D» a) z.1 z.2 (Ω a))
    (P : ∀ a, MaterialPrimaryTable (A a)) (scalar : ℝ)
    (H : ∀ a, NormalGridMeanMaterial L o b (slot a).val.1 (slot a).val.2 («D» a) J v)
    (same : ∀ a, (H a).difference = («D» a).materialMeanDifference (A a) (P a) L.demand scalar 0)
    (small : (b : ℝ) ≤ 1) (fit : (v : ℝ) ≤ b)
    (means : Fin cnt → QuarticMeanField n M)
    (support : ∀ a, tsupport (means a).field ⊆ (L.chart (slot a).val.1).symm '' («D» a).support) :
    let mask := fun a : Fin cnt ↦ physicalGridMask L.atlas L.center L.scale o b
      (slot a).val.1 (slot a).val.2
    let tab := fun a : Fin cnt ↦ normalMean_physical_mask_jets L o b (slot a).val.1
      (slot a).val.2 (J+1) v small fit («D» a).domain («D» a).openDomain («D» a).inside
    let old := fun a : Fin cnt ↦ («D» a).withPrimaryDifference (H a).difference
      (mask a ∘ ((L.chart (slot a).val.1).symm : E n → M))
      (H a).smooth (tab a).smooth (H a).supported
    (∀ a y, y ∈ («D» a).domain → (means a).field ∘ ((L.chart (slot a).val.1).symm : E n → M)
      =ᶠ[𝓝 y] (old a).position) →
    (∀ c : ↥((Finset.univ : Finset «ι») ×ˢ box),
      (Finset.univ.filter (fun a : Fin cnt ↦ slot a = c)).card ≤ 1) ∧
    (∀ a, tsupport (means a).field ⊆ tsupport (mask a)) ∧
    ∀ (i : «ι») (O : Set (E n)), IsOpen O → O ⊆ (L.chart i).target →
    let x := ((L.chart i).symm : E n → M)
    let R := fun a : Fin cnt ↦ ((L.chart (slot a).val.1) : M → E n) ∘ x
    let lead := fun (a : Fin cnt) (y : E n) ↦
      (normalMeanStressForm («D» a).stress
        ((«D» a).primaryMeanLeadingOnChart (A a) (P a) L.demand scalar (R a y))).bilinearComp
        (fderiv ℝ (R a) y) (fderiv ℝ (R a) y)
    let lhs := fun y ↦ chartTensorField (L.chart i) L.demand.val y -
      chartTensorField (L.chart i)
        (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G (finiteNormalMean Finset.univ means).field) y
    let rhs := fun y ↦ ∑ a, mask a (x y) • lead a y
    EqOn lhs rhs O ∧ ∀ k : ℕ,
      EqOn (iteratedFDerivWithin ℝ k lhs O) (iteratedFDerivWithin ℝ k rhs O) O := by
  classical
  intro mask tab old germs
  let own := fun a : Fin cnt ↦ (slot a).val.1
  let idx := fun a : Fin cnt ↦ (slot a).val.2
  have one (c : ↥((Finset.univ : Finset «ι») ×ˢ box)) :
      (Finset.univ.filter (fun a : Fin cnt ↦ slot a = c)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact slot.injective ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have masked (a : Fin cnt) : tsupport (means a).field ⊆ tsupport (mask a) := by
    have placed := placedNormalMean_grid_support L o b (own a) (idx a) («D» a)
      (H a).difference (H a).smooth (tab a).smooth (H a).supported
      (means a) (support a) (germs a)
    exact placed.1.trans placed.2.1
  refine ⟨one, masked, ?_⟩
  intro i O hO inside x R lead lhs rhs
  let eff := fun (a : Fin cnt) (y : E n) ↦
    if x y ∈ (L.chart (own a)).source ∧ R a y ∈ («D» a).domain then mask a (x y) else 0
  have grid := physicalGrid_effective_mask_read L o b box enough slot covered
    (fun a ↦ («D» a).domain) body
  have maskEq (a : Fin cnt) (y : E n) : eff a y = mask a (x y) := grid.1 a (x y)
  have maskSum (p : M) : ∑ a, mask a p = 1 :=
    (Finset.sum_congr rfl (fun a _ ↦ (grid.1 a p).symm)).trans (grid.2.1 p)
  have general : EqOn lhs (fun y ↦
      (1 - ∑ a, eff a y) • chartTensorField (L.chart i) L.demand.val y +
        ∑ a, eff a y • lead a y) O :=
    broad_material_target_sub_placed_strain_eqOn L o b v own idx rank «D» Ω A P scalar H same
      small fit means support germs i O hO inside
  have eq : EqOn lhs rhs O := by
    intro y hy
    have hzero : (0 : ℝ) • chartTensorField (L.chart i) L.demand.val y = 0 := by
      ext u t
      simp [ContinuousLinearMap.smul_apply]
    simpa only [maskEq, maskSum (x y), sub_self, hzero, zero_add, rhs] using general hy
  exact ⟨eq, fun k ↦ eq.iteratedFDerivWithin k⟩



private theorem choose_grid_material_support_assignment
    {n : ℕ} {«ι» κ M T : Type*} {S : Type}
    [Fintype «ι»] [DecidableEq «ι»] [Fintype T]
    [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → E n) (s : {w : ℝ // 0 < w})
    (o : «ι» → E n) (b : {w : ℝ // 0 < w}) (box : Finset (Fin n → ℤ))
    (V : «ι» → T → Set (E n))
    («near» : ∀ (i : «ι») (x : E n), x ∈ (A.nativeCharts c s i) '' tsupport (A.part i) →
      ∃ t : T, Metric.ball x (2 * materialGridRadius n b) ⊆ V i t) :
        let cuts : Finset («ι» × (Fin n → ℤ)) := Finset.univ ×ˢ box
        ∃ (cnt : ℕ) (slot : Fin cnt ↪ ↥cuts) (kind : Fin cnt → T),
          (∀ a, (physicalGridSourceBody A c s o b (slot a).val.1 (slot a).val.2).Nonempty) ∧
          (∀ c' : ↥cuts, (physicalGridSourceBody A c s o b c'.val.1 c'.val.2).Nonempty →
            ∃ a : Fin cnt, slot a = c') ∧
          ∀ (L : MixedPhysicalSite κ «ι» n M), L.atlas = A → L.center = c → L.scale = s →
          ∀ (rank : Fin cnt → ℕ)
            («D» : ∀ a, NormalMeanChart S (rank a) L.G (L.chart (slot a).val.1) L.slope),
            (∀ a, ((A.nativeCharts c s (slot a).val.1) '' tsupport (A.part (slot a).val.1)) ∩
              V (slot a).val.1 (kind a) ⊆ («D» a).support) →
            ∀ a : Fin cnt,
              let i := (slot a).val.1
              let m := (slot a).val.2
              let Q := «D» a
              let B := physicalGridSourceBody L.atlas L.center L.scale o b i m
              let cut := (physicalGridMask L.atlas L.center L.scale o b i m) ∘
                ((L.chart i).symm : E n → M)
              B ⊆ Q.support ∧ B ⊆ Q.domain ∧ ∀ z ∈ Q.domain, z ∉ Q.support → cut z = 0 := by
  classical
  intro cuts
  let K (i : «ι») : Set (E n) := (A.nativeCharts c s i) '' tsupport (A.part i)
  have includeBody (i : «ι») (m : Fin n → ℤ) :
      physicalGridSourceBody A c s o b i m ⊆ K i :=
    Set.image_mono (physicalGridMask_tsupport A c s o b i m)
  let cell (j : ↥cuts) : Set (E n) := physicalGridSourceBody A c s o b j.val.1 j.val.2
  let Occ := {j : ↥cuts // (cell j).Nonempty}
  let cnt := Fintype.card Occ
  let enum : Fin cnt ≃ Occ := (Fintype.equivFin Occ).symm
  let slot : Fin cnt ↪ ↥cuts :=
    ⟨fun a ↦ (enum a).val, fun _ _ h ↦ enum.injective (Subtype.ext h)⟩
  have occupied (a : Fin cnt) : (cell (slot a)).Nonempty := (enum a).property
  have covered (j : ↥cuts) (hj : (cell j).Nonempty) : ∃ a : Fin cnt, slot a = j := by
    refine ⟨enum.symm ⟨j, hj⟩, ?_⟩
    exact congrArg (fun w : Occ ↦ (w : ↥cuts)) (enum.apply_symm_apply ⟨j, hj⟩)
  let anchor (a : Fin cnt) : E n := (occupied a).choose
  have anchorMem (a : Fin cnt) : anchor a ∈ physicalGridSourceBody A c s o b
      (slot a).val.1 (slot a).val.2 := (occupied a).choose_spec
  have hasTemplate (a : Fin cnt) : ∃ t : T,
      Metric.ball (anchor a) (2 * materialGridRadius n b) ⊆ V (slot a).val.1 t :=
    «near» (slot a).val.1 (anchor a) (includeBody _ _ (anchorMem a))
  let kind (a : Fin cnt) : T := (hasTemplate a).choose
  have chosen (a : Fin cnt) : Metric.ball (anchor a) (2 * materialGridRadius n b) ⊆
      V (slot a).val.1 (kind a) := (hasTemplate a).choose_spec
  refine ⟨cnt, slot, kind, occupied, covered, ?_⟩
  intro L sameA sameC sameS rank «D» matched a i m Q B cut
  have geo : B = physicalGridSourceBody A c s o b i m := by
    change physicalGridSourceBody L.atlas L.center L.scale o b i m = _
    rw [sameA, sameC, sameS]
  let center := nativeGridCenter (o i) b m
  have ballB : B ⊆ Metric.ball center (materialGridRadius n b) :=
    physicalGridSourceBody_ball L o b i m
  have anchorHit : anchor a ∈ B := by
    rw [geo]
    exact anchorMem a
  have back : dist center (anchor a) < materialGridRadius n b := by
    rw [dist_comm]
    exact Metric.mem_ball.mp (ballB anchorHit)
  have fits : B ⊆ Q.support := by
    intro z hz
    apply matched a
    refine ⟨includeBody i m (geo ▸ hz), chosen a (Metric.mem_ball.mpr ?_)⟩
    calc
      dist z (anchor a) ≤ dist z center + dist center (anchor a) := dist_triangle _ _ _
      _ < materialGridRadius n b + materialGridRadius n b :=
        add_lt_add (Metric.mem_ball.mp (ballB hz)) back
      _ = 2 * materialGridRadius n b := (two_mul _).symm
  refine ⟨fits, fits.trans Q.buffered, ?_⟩
  intro z hz off
  exact (physicalGridMask_native_germ_off L o b i m (Q.inside hz)
    (fun h ↦ off (fits h))).eq_of_nhds

/-- One mesh radius and one enumeration of occupied cells select the original
material templates before any later physical state or normal chart is supplied. -/
theorem exists_early_grid_material_support_assignment
    {n : ℕ} {«ι» κ M T : Type*} {S : Type}
    [Fintype «ι»] [DecidableEq «ι»] [Fintype T]
    [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (A : BufferedScalarAtlas «ι» n M) (c : «ι» → E n) (s : {w : ℝ // 0 < w})
    (V : «ι» → T → Set (E n)) (opened : ∀ i t, IsOpen (V i t))
    (cover : ∀ i, (A.nativeCharts c s i) '' tsupport (A.part i) ⊆ ⋃ t : T, V i t) :
    ∃ radius : ℝ, 0 < radius ∧
      ∀ (o : «ι» → E n) (b : {w : ℝ // 0 < w}) (box : Finset (Fin n → ℤ)),
        2 * materialGridRadius n b ≤ radius →
        let cuts : Finset («ι» × (Fin n → ℤ)) := Finset.univ ×ˢ box
        ∃ (cnt : ℕ) (slot : Fin cnt ↪ ↥cuts) (kind : Fin cnt → T),
          (∀ a, (physicalGridSourceBody A c s o b (slot a).val.1 (slot a).val.2).Nonempty) ∧
          (∀ c' : ↥cuts, (physicalGridSourceBody A c s o b c'.val.1 c'.val.2).Nonempty →
            ∃ a : Fin cnt, slot a = c') ∧
          ∀ (L : MixedPhysicalSite κ «ι» n M), L.atlas = A → L.center = c → L.scale = s →
          ∀ (rank : Fin cnt → ℕ)
            («D» : ∀ a, NormalMeanChart S (rank a) L.G (L.chart (slot a).val.1) L.slope),
            (∀ a, ((A.nativeCharts c s (slot a).val.1) '' tsupport (A.part (slot a).val.1)) ∩
              V (slot a).val.1 (kind a) ⊆ («D» a).support) →
            ∀ a : Fin cnt,
              let i := (slot a).val.1
              let m := (slot a).val.2
              let Q := «D» a
              let B := physicalGridSourceBody L.atlas L.center L.scale o b i m
              let cut := (physicalGridMask L.atlas L.center L.scale o b i m) ∘
                ((L.chart i).symm : E n → M)
              B ⊆ Q.support ∧ B ⊆ Q.domain ∧ ∀ z ∈ Q.domain, z ∉ Q.support → cut z = 0 := by
  classical
  let K (i : «ι») : Set (E n) := (A.nativeCharts c s i) '' tsupport (A.part i)
  have compactK (i : «ι») : IsCompact (K i) :=
    (isClosed_tsupport (A.part i)).isCompact.image_of_continuousOn
      ((A.nativeCharts c s i).continuousOn.mono (A.subordinate i))
  choose δ hδ labelBall using fun i : «ι» ↦
    lebesgue_number_lemma_of_metric (compactK i) (opened i) (cover i)
  have smallAll : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r < δ i :=
    eventually_all.2 fun i ↦ (eventually_lt_nhds (hδ i)).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨radius, hr, sub⟩ := (pos.and smallAll).exists
  refine ⟨radius, hr, ?_⟩
  intro o b box small
  apply choose_grid_material_support_assignment (κ := κ) (S := S) A c s o b box V
  intro i x hx
  obtain ⟨t, room⟩ := labelBall i x hx
  exact ⟨t, (Metric.ball_subset_ball (small.trans (sub i).le)).trans room⟩


open scoped NNReal in
/-- Buy the original uniform material prices, then choose the actual global
means once for both the same purchased sources and the complete grid target. -/
theorem SpatialGaussianFamily.exists_uniform_placed_physical_grid_zeroMean_sources
    {n : ℕ} {«ι» M T : Type*} {S : Type} [Fintype «ι»] [DecidableEq «ι»] [Fintype T]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (atlas : BufferedScalarAtlas «ι» n M) (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (I : T → Type uMTJLabel) [∀ t, Fintype (I t)]
    (count dim : (t : T) → I t → ℕ) (label : (t : T) → (a : I t) → Fin (count t a))
    (M₀ γ : T → ℝ) (hM₀ : ∀ t, 0 ≤ M₀ t) (hγ : ∀ t, 0 < γ t) :
    ∃ scalar : ℝ, 0 < scalar ∧
      ∀ (r m : ℕ) (slowPrice : T → ℝ), (∀ t, 1 ≤ slowPrice t) →
        let kernelGrade := Checks.outputGrade (blockExponent r)
        let Jₘ := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc + 2
        ∃ unit : ℝ≥0,
          ∀ (q : ℕ) (BIdx F : Type*) [Fintype BIdx] [DecidableEq BIdx]
            [NormedAddCommGroup F] [NormedSpace ℝ F]
            (βbasis : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (Fbasis : Module.Basis BIdx ℝ F)
            (priceBase : Fin 2 → PhysicalNormalMeanPrices) (rawBook : NativeGridSeedCosts)
            (rates : Fin 3 → MixedInverseRates) (win : MixedPriceGeometry atlas),
            let prices : Fin 2 → PhysicalNormalMeanPrices := fun l ↦
              if l = 0 then { priceBase l with unit := unit, loss := 0 } else priceBase l
            let book := rawBook.withGridNormalMeans atlas win r m prices
            let gridParams := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) stress βbasis Fbasis
              atlas win r m rates book
            ∀ (c : «ι» → E n) (s : {t : ℝ // 0 < t}) (hs : (s : ℝ) ≤ 1) (B : ℕ → TransferBlock),
              (B r).grade = kernelGrade → (B r).ε = blockExponent r / 2048 →
            ∀ (g : Reference.Draft.Metric n M) (Fstar : M → E (criticalDim n))
              (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fstar)
              (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
              (p : PhysicalIterationState (n := n) (M := M))
              (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ),
              PhysicalIterationStandard atlas c s hs B g Fstar ((s : ℝ)*μ) r p →
              2*(p.width*p.amplitude^(B r).ε) ≤ atlas.radius →
              let site := physicalMixedSite atlas win c s hs (B r) g Fstar hF μ hμ hμ₁ r gridParams.β gridParams.beta_pos.le
                gridParams.fine_width p (fun i l x ↦ phase l ((atlas.nativeCharts c s i).symm x)) (fun _ ↦ wave)
              let L := site.withMaterialPhases phase wave
              let v : {t : ℝ // 0 < t} := ⟨Real.sqrt (p.amplitude ^ blockExponent r),
                Real.sqrt_pos.2 (Real.rpow_pos_of_pos p.positive _)⟩
              ∀ (o : «ι» → E n) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ))
                (small : (b : ℝ) ≤ 1) (fit : (v : ℝ) ≤ b)
                (enough : ∀ i x, x ∈ tsupport (atlas.part i) →
                  gridCardinalStencil (nativeChart (L.chart i) (o i) b x) ⊆ box)
                (carry : ∀ i, tsupport (atlas.part i) ⊆ site.window i),
                let cuts : Finset («ι» × (Fin n → ℤ)) := Finset.univ ×ˢ box
                ∀ (cnt : ℕ) (slot : Fin cnt ↪ ↥cuts)
                  (covered : ∀ j : ↥cuts, (physicalGridSourceBody L.atlas L.center L.scale
                    o b j.val.1 j.val.2).Nonempty → ∃ a : Fin cnt, slot a = j)
                  (rank : Fin cnt → ℕ) (kind : Fin cnt → T),
                  let own := fun a : Fin cnt ↦ (slot a).val.1
                  let idx := fun a : Fin cnt ↦ (slot a).val.2
                  ∀ («D» : (a : Fin cnt) → NormalMeanChart S (rank a) L.G (L.chart (own a)) L.slope)
                    (body : ∀ a, physicalGridSourceBody L.atlas L.center L.scale o b (own a)
                      (idx a) ⊆ («D» a).domain),
                    (∀ a, («D» a).stress = stress) →
                  ∀ (J : Fin cnt → Type uMTJActualLabel) [∀ a, Fintype (J a)]
                    (names : (a : Fin cnt) → I (kind a) ≃ J a)
                    (P : Fin cnt → Type uMTJAngle) [∀ a, NormedAddCommGroup (P a)]
                    [∀ a, NormedSpace ℝ (P a)] [∀ a, FiniteDimensional ℝ (P a)]
                    [∀ a, MeasurableSpace (P a)] [∀ a, BorelSpace (P a)]
                    (Kθ : (a : Fin cnt) → Set (P a))
                    (A : (a : Fin cnt) → (z : («D» a).domain) → PhysicalMeanCover («D» a) z.1 z.2 (Kθ a))
                    (G : (a : Fin cnt) → SpatialGaussianFamily (A a) (J a))
                    (pol : (a : Fin cnt) → ∀ j : J a,
                      GaussianSourcePlan.EnergyAgreement ((G a).plan j) ((G a).measureData j))
                    (bslow : Fin cnt → {x : ℝ // 0 < x}), (∀ a, (v : ℝ) ≤ bslow a) →
                  ∀ raw : (a : Fin cnt) → E n → (u : I (kind a)) →
                      (Fin (count (kind a) u) → StrongDual ℝ S) ×
                        ((StrongDual ℝ S →L[ℝ] E (dim (kind a) u)) × (ℝ × ℝ)),
                    (∀ a, ContDiffOn ℝ ∞ (raw a) («D» a).domain) →
                    (∀ a, ∀ x ∈ («D» a).domain, ‖raw a x‖ ≤ M₀ (kind a)) →
                    (∀ a (j : ℕ), 1 ≤ j → j ≤ Jₘ+1 → ∀ x ∈ («D» a).domain,
                      (bslow a : ℝ)^j * ‖iteratedFDeriv ℝ j (raw a) x‖ ≤ slowPrice (kind a)) →
                    (∀ a, ∀ x ∈ («D» a).domain, ∀ u : I (kind a), ∀ y : E (dim (kind a) u),
                      ‖y‖ = 1 → ∃ j : Fin (count (kind a) u),
                        γ (kind a) ≤ inner ℝ ((raw a x u).2.1 ((raw a x u).1 j)) y) →
                    let flat := fun (a : Fin cnt) (z : («D» a).domain) (u : I (kind a)) ↦
                      (G a).labels z (names a u)
                    ∀ (coordinates : (a : Fin cnt) → (z : («D» a).domain) → (u : I (kind a)) →
                        ((«D» a).row z.1).ker ≃L[ℝ] E (dim (kind a) u))
                      (enumeration : (a : Fin cnt) → (z : («D» a).domain) → (u : I (kind a)) →
                        Fin (count (kind a) u) ≃ Fin (((A a z).menu (flat a z u).1).count)),
                      (∀ a z u, enumeration a z u (label (kind a) u) = (flat a z u).2) →
                      (∀ a z u (j : Fin (count (kind a) u)), (raw a z.1 u).1 j =
                        ((A a z).menu (flat a z u).1).column (enumeration a z u j)) →
                      (∀ a z u (H : StrongDual ℝ S), (raw a z.1 u).2.1 H =
                        coordinates a z u ((«D» a).projectMean z.1 z.2 H)) →
                      (∀ a z u, (raw a z.1 u).2.2.1 = (A a z).mask (flat a z u).1) →
                      (∀ a z u, (raw a z.1 u).2.2.2 = (A a z).guard (flat a z u).1) →
                      let w := fun a : Fin cnt ↦ («D» a).materialMeanDifference (A a)
                        ((G a).table (pol a)) L.demand scalar 0
                      let cut := fun a : Fin cnt ↦
                        (physicalGridMask L.atlas L.center L.scale o b (own a) (idx a)) ∘
                          (((L.chart (own a)).symm) : E n → M)
                      let mask := fun a : Fin cnt ↦ normalMean_physical_mask_jets L o b (own a) (idx a)
                        (Jₘ+1) v small fit («D» a).domain («D» a).openDomain («D» a).inside
                      let Fc := fun a : Fin cnt ↦ L.G ∘ ((L.chart (own a)).symm : E n → M)
                      let cols := fun (a : Fin cnt) (j : Fin (rank a)) (x : E n) ↦
                        («D» a).frame x (EuclideanSpace.single j 1)
                      ∀ (upper lower frame : Fin cnt → ℝ) (row : (a : Fin cnt) → Fin (rank a) → ℝ),
                        (∀ a, ∀ z ∈ («D» a).domain, z ∉ («D» a).support → cut a z = 0) →
                        (∀ a, 0 < lower a) →
                        (∀ a, JetBudget (Jₘ+1) v («D» a).domain («D» a).domain («D» a).frame (frame a)) →
                        (∀ a (j : Fin (rank a)), ContDiffOn ℝ ∞
                          (normalizedNormalShapeRow L.slope (Fc a) (cols a j)) («D» a).domain) →
                        (∀ a, ∀ z ∈ («D» a).domain, normalRowEntryMap L.slope (Fc a) (cols a) z ∈
                          FirstJetClass.firstJets (upper a) (lower a)) →
                        (∀ a (j : Fin (rank a)), WeightedJetBound (Jₘ+1) v («D» a).domain
                          (normalizedNormalShapeRow L.slope (Fc a) (cols a j)) (row a j)) →
                        (∀ a, ((prices 0).reserve : ℝ) ≤ lower a) →
                        (∀ a, (∑ j, row a j) ≤ ((prices 0).rows : ℝ)) →
                        (∀ a, frame a ≤ ((prices 0).frame : ℝ)) →
                        (∀ a, ‖normalMeanStressReader («D» a).stress‖ ≤ ((prices 0).stress : ℝ)) →
                        (∀ c' : ↥cuts, (Finset.univ.filter (fun a : Fin cnt ↦ slot a = c')).card ≤
                          (prices 0).components) →
                        ∃ H : (a : Fin cnt) →
                            NormalGridMeanMaterial L o b (own a) (idx a) («D» a) Jₘ v,
                          (∀ a, (H a).difference = w a ∧ (H a).differencePrice = (unit : ℝ) ∧
                            (H a).upper = upper a ∧ (H a).lower = lower a ∧
                            (H a).rowPrice = row a ∧ (H a).framePrice = frame a) ∧
                          (∀ (a : Fin cnt) (z : («D» a).domain), z.1 ∈ L.obs (own a) →
                            ∀ u : I (kind a), (A a z).guard (flat a z u).1 = 1 →
                              0 < (A a z).selected 0 scalar ((«D» a).readGlobalMeanTensor L.demand z.1)
                                (flat a z u).1 (flat a z u).2) ∧
                          ∃ means : Fin cnt → QuarticMeanField n M,
                            Nonempty (SpatialNormalMeanSources (q := q) stress βbasis Fbasis site
                              phase wave r m rates book (0 : Fin 2).castSucc cnt means 0) ∧
                            (∀ a, tsupport (means a).field ⊆ tsupport
                              (physicalGridMask L.atlas L.center L.scale o b (own a) (idx a))) ∧
                            ∀ (i : «ι») (O : Set (E n)), IsOpen O → O ⊆ (L.chart i).target →
                            let x := ((L.chart i).symm : E n → M)
                            let R := fun a : Fin cnt ↦ ((L.chart (own a)) : M → E n) ∘ x
                            let lead := fun (a : Fin cnt) (y : E n) ↦
                              (normalMeanStressForm («D» a).stress
                                ((«D» a).primaryMeanLeadingOnChart (A a) ((G a).table (pol a))
                                  L.demand scalar (R a y))).bilinearComp
                                (fderiv ℝ (R a) y) (fderiv ℝ (R a) y)
                            let lhs := fun y ↦ chartTensorField (L.chart i) L.demand.val y -
                              chartTensorField (L.chart i)
                                (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G
                                  (finiteNormalMean Finset.univ means).field) y
                            let rhs := fun y ↦ ∑ a, (physicalGridMask L.atlas L.center L.scale
                              o b (own a) (idx a) (x y)) • lead a y
                            EqOn lhs rhs O ∧ ∀ k : ℕ,
                              EqOn (iteratedFDerivWithin ℝ k lhs O) (iteratedFDerivWithin ℝ k rhs O) O := by
  classical
  refine (SpatialGaussianFamily.exists_uniform_physical_grid_zeroMean_sources
    atlas stress I count dim label M₀ γ hM₀ hγ).elim fun scalar ⟨scalarPos, buy⟩ ↦
    ⟨scalar, scalarPos, fun r m slowPrice slowOne ↦
      (buy r m slowPrice slowOne).elim fun unit paid ↦ ⟨unit,
        fun q BIdx F [fi : Fintype BIdx] [di : DecidableEq BIdx]
          [nf : NormedAddCommGroup F] [sf : NormedSpace ℝ F]
          βbasis Fbasis priceBase rawBook rates win ↦
          let prices : Fin 2 → PhysicalNormalMeanPrices := fun l ↦
            if l = 0 then { priceBase l with unit := unit, loss := 0 } else priceBase l
          let book := rawBook.withGridNormalMeans atlas win r m prices
          let gridParams := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) stress βbasis Fbasis
            atlas win r m rates book
          fun c s hs B hgrade exponent g Fstar hF μ hμ hμ₁ p phase wave standard buffer ↦
            let site := physicalMixedSite atlas win c s hs (B r) g Fstar hF μ hμ hμ₁ r
              gridParams.β gridParams.beta_pos.le gridParams.fine_width p
              (fun i l x ↦ phase l ((atlas.nativeCharts c s i).symm x)) (fun _ ↦ wave)
            let L := site.withMaterialPhases phase wave
            let v : {t : ℝ // 0 < t} := ⟨Real.sqrt (p.amplitude ^ blockExponent r),
              Real.sqrt_pos.2 (Real.rpow_pos_of_pos p.positive _)⟩
            fun o b box small fit enough carry cnt slot covered rank kind ↦
              let own := fun a : Fin cnt ↦ (slot a).val.1
              let idx := fun a : Fin cnt ↦ (slot a).val.2
              fun «D» body sameStress J [fj : ∀ a, Fintype (J a)] names P
                [np : ∀ a, NormedAddCommGroup (P a)] [sp : ∀ a, NormedSpace ℝ (P a)]
                [fp : ∀ a, FiniteDimensional ℝ (P a)] [mp : ∀ a, MeasurableSpace (P a)]
                [bp : ∀ a, BorelSpace (P a)] Kθ ↦
                let purchased := paid q BIdx F βbasis Fbasis priceBase rawBook rates win
                  c s hs B hgrade exponent g Fstar hF μ hμ hμ₁ p phase wave standard buffer
                  o b box small fit enough carry cnt (fun a ↦ slot a) rank kind «D» sameStress
                  J names P Kθ
                ?_⟩⟩
  intro A G pol bslow fitSlow raw rawSmooth rawNorm rawJets margin
    flat coordinates enumeration named sameColumn sameRead sameMask sameGuard
    w cut mask Fc cols upper lower frame row supported lowerPos frameJets shape classBound
    rowJets floors rowTotals frames stressCap many
  obtain ⟨H, «meta», strict, pack⟩ := purchased A G pol bslow fitSlow raw rawSmooth
    rawNorm rawJets margin coordinates enumeration named sameColumn sameRead sameMask sameGuard
    upper lower frame row supported lowerPos frameJets shape classBound rowJets floors rowTotals
    frames stressCap many
  let old (a : Fin cnt) : NormalMeanChart S (rank a) L.G (L.chart (own a)) L.slope :=
    («D» a).withPrimaryDifference (H a).difference (cut a) (H a).smooth
      (mask a).smooth (H a).supported
  have maximal (a : Fin cnt) : L.chart (own a) ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart (own a)) (L.center (own a)) L.scale
  choose means supports germs using fun a : Fin cnt ↦ (old a).exists_placed (maximal a)
  have sourcePaid := pack means supports germs
  have target := broad_material_target_sub_placed_strain_eqOn_active_grid L o b v box enough
    slot covered rank «D» body (fun a : Fin cnt ↦ ↥(Kθ a)) A (fun a ↦ (G a).table (pol a))
    scalar H (fun a ↦ («meta» a).1) small fit means supports germs
  exact ⟨H, «meta», strict, means, sourcePaid, target.2.1, target.2.2⟩

/-- A physical cover gives a single positive material-scale cap before any
native origin or mesh. The selected fields retain their actual chart supports. -/
theorem exists_physical_cover_grid_material_support_assignment
    {n : ℕ} {«ι» κ M T : Type*} {S : Type}
    [Fintype «ι»] [DecidableEq «ι»] [Fintype T]
    [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (A : BufferedScalarAtlas «ι» n M)
    (U : «ι» → T → Set (E n)) (opened : ∀ i t, IsOpen (U i t))
    (cover : ∀ i, (A.chart i) '' tsupport (A.part i) ⊆ ⋃ t : T, U i t) :
    ∃ radius : ℝ, 0 < radius ∧
      let cap := min 1 (radius / (2 * (Real.sqrt (n : ℝ) + 1)))
      0 < cap ∧ cap ≤ 1 ∧ ∀ s : {w : ℝ // 0 < w}, (s : ℝ) ≤ cap →
        ∀ (c o : «ι» → E n) (b : {w : ℝ // 0 < w}), (b : ℝ) ≤ 1 →
        ∀ box : Finset (Fin n → ℤ),
        let pull := fun (i : «ι») (y : E n) ↦ c i + (s : ℝ) • y
        let cuts : Finset («ι» × (Fin n → ℤ)) := Finset.univ ×ˢ box
        2 * (s : ℝ) * materialGridRadius n b ≤ radius ∧
        ∃ (cnt : ℕ) (slot : Fin cnt ↪ ↥cuts) (kind : Fin cnt → T),
          (∀ a, (physicalGridSourceBody A c s o b (slot a).val.1 (slot a).val.2).Nonempty) ∧
          (∀ j : ↥cuts, (physicalGridSourceBody A c s o b j.val.1 j.val.2).Nonempty →
            ∃ a : Fin cnt, slot a = j) ∧
          ∀ (L : MixedPhysicalSite κ «ι» n M), L.atlas = A → L.center = c → L.scale = s →
          ∀ (rank : Fin cnt → ℕ)
            («D» : ∀ a, NormalMeanChart S (rank a) L.G (L.chart (slot a).val.1) L.slope),
            (∀ a, ((A.nativeCharts c s (slot a).val.1) '' tsupport (A.part (slot a).val.1)) ∩
              (pull (slot a).val.1) ⁻¹' U (slot a).val.1 (kind a) ⊆ («D» a).support) →
            ∀ a : Fin cnt,
              let i := (slot a).val.1
              let m := (slot a).val.2
              let Q := «D» a
              let B := physicalGridSourceBody L.atlas L.center L.scale o b i m
              let cut := (physicalGridMask L.atlas L.center L.scale o b i m) ∘
                ((L.chart i).symm : E n → M)
              B ⊆ Q.support ∧ B ⊆ Q.domain ∧ ∀ z ∈ Q.domain, z ∉ Q.support → cut z = 0 := by
  classical
  let K (i : «ι») : Set (E n) := (A.chart i) '' tsupport (A.part i)
  have compactK (i : «ι») : IsCompact (K i) :=
    (isClosed_tsupport (A.part i)).isCompact.image_of_continuousOn
      ((A.chart i).continuousOn.mono (A.subordinate i))
  choose δ hδ labelBall using fun i : «ι» ↦
    lebesgue_number_lemma_of_metric (compactK i) (opened i) (cover i)
  have smallAll : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r < δ i :=
    eventually_all.2 fun i ↦ (eventually_lt_nhds (hδ i)).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨radius, hr, sub⟩ := (pos.and smallAll).exists
  refine ⟨radius, hr, ?_⟩
  intro cap
  have denom : 0 < 2 * (Real.sqrt (n : ℝ) + 1) := by positivity
  refine ⟨lt_min zero_lt_one (div_pos hr denom), min_le_left _ _, ?_⟩
  intro s hs c o b hb box pull cuts
  have sPrice : (s : ℝ) * (2 * (Real.sqrt (n : ℝ) + 1)) ≤ radius :=
    (le_div_iff₀ denom).mp (hs.trans (min_le_right _ _))
  have size : 2 * (s : ℝ) * materialGridRadius n b ≤ radius := by
    calc
      _ = ((s : ℝ) * (2 * (Real.sqrt (n : ℝ) + 1))) * (b : ℝ) := by
        unfold materialGridRadius
        ring
      _ ≤ (s : ℝ) * (2 * (Real.sqrt (n : ℝ) + 1)) :=
        (mul_le_mul_of_nonneg_left hb (mul_nonneg s.2.le denom.le)).trans_eq (mul_one _)
      _ ≤ radius := sPrice
  have pullK (i : «ι») (x : E n) (hx : x ∈ (A.nativeCharts c s i) '' tsupport (A.part i)) :
      pull i x ∈ K i := by
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨p, hp, ((nativeCoordinateHomeomorph (c i) s).symm_apply_apply ((A.chart i) p)).symm⟩
  have pullDist (i : «ι») (y x : E n) : dist (pull i y) (pull i x) = (s : ℝ) * dist y x := by
    have diff : pull i y - pull i x = (s : ℝ) • (y - x) := by
      change (c i + (s : ℝ) • y) - (c i + (s : ℝ) • x) = _
      rw [smul_sub]
      abel
    calc
      _ = ‖pull i y - pull i x‖ := dist_eq_norm _ _
      _ = ‖(s : ℝ) • (y - x)‖ := congrArg (fun w : E n ↦ ‖w‖) diff
      _ = (s : ℝ) * dist y x := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos s.2, dist_eq_norm]
  have window (i : «ι») (x : E n) (hx : x ∈ (A.nativeCharts c s i) '' tsupport (A.part i)) :
      ∃ t : T, Metric.ball x (2 * materialGridRadius n b) ⊆ (pull i) ⁻¹' U i t := by
    obtain ⟨t, ballIn⟩ := labelBall i (pull i x) (pullK i x hx)
    refine ⟨t, ?_⟩
    intro y hy
    change pull i y ∈ U i t
    apply ballIn
    apply Metric.mem_ball.mpr
    calc
      _ = (s : ℝ) * dist y x := pullDist i y x
      _ < (s : ℝ) * (2 * materialGridRadius n b) := mul_lt_mul_of_pos_left (Metric.mem_ball.mp hy) s.2
      _ = 2 * (s : ℝ) * materialGridRadius n b := by ring
      _ ≤ radius := size
      _ < δ i := sub i
  exact ⟨size, choose_grid_material_support_assignment (κ := κ) (S := S) A c s o b box
    (fun i t ↦ (pull i) ⁻¹' U i t) window⟩

open scoped NNReal in
/-- An early physical cover selects the actual occupied templates at the installed
scale for one family of globally placed means and its full tensor target. -/
theorem SpatialGaussianFamily.exists_uniform_covered_placed_physical_grid_zeroMean_sources
    {n : ℕ} {«ι» M T : Type*} {S : Type} [Fintype «ι»] [DecidableEq «ι»] [Fintype T]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (atlas : BufferedScalarAtlas «ι» n M) (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (I : T → Type uMTJLabel) [∀ t, Fintype (I t)]
    (count dim : (t : T) → I t → ℕ) (label : (t : T) → (a : I t) → Fin (count t a))
    (M₀ γ : T → ℝ) (hM₀ : ∀ t, 0 ≤ M₀ t) (hγ : ∀ t, 0 < γ t) :
    ∃ scalar : ℝ, 0 < scalar ∧
      ∃ units : ℕ → ℕ → {slow : T → ℝ // ∀ t, 1 ≤ slow t} → ℝ≥0,
        let bookAt (r m : ℕ) (slow : {p : T → ℝ // ∀ t, 1 ≤ p t})
            (win : MixedPriceGeometry atlas) (base : Fin 2 → PhysicalNormalMeanPrices)
            (raw : NativeGridSeedCosts) := raw.withGridNormalMeans atlas win r m
              (fun l ↦ if l = 0 then { base l with unit := units r m slow, loss := 0 } else base l)
        ∀ (B : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
          (Fstar : M → E (criticalDim n))
          (hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fstar)
          (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
          (U : «ι» → T → Set (E n)), (∀ i t, IsOpen (U i t)) →
          (∀ i, (atlas.chart i) '' tsupport (atlas.part i) ⊆ ⋃ t : T, U i t) →
          ∃ radius : ℝ, 0 < radius ∧
          let cap := min 1 (radius / (2 * (Real.sqrt (n : ℝ) + 1)))
          0 < cap ∧ cap ≤ 1 ∧
          ∀ (s : {t : ℝ // 0 < t}) (scale : (s : ℝ) ≤ cap),
          let hs : (s : ℝ) ≤ 1 := scale.trans (min_le_left _ _)
          ∀ (c : «ι» → E n) (r m : ℕ) (slow : {p : T → ℝ // ∀ t, 1 ≤ p t}),
            let slowPrice : T → ℝ := slow.1
            let unit := units r m slow
            let kernelGrade := Checks.outputGrade (blockExponent r)
            let Jₘ := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc + 2
            ∀ (q : ℕ) (BIdx F : Type*) [Fintype BIdx] [DecidableEq BIdx]
              [NormedAddCommGroup F] [NormedSpace ℝ F]
              (βbasis : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (Fbasis : Module.Basis BIdx ℝ F)
              (priceBase : Fin 2 → PhysicalNormalMeanPrices) (rawBook : NativeGridSeedCosts)
              (rates : Fin 3 → MixedInverseRates) (win : MixedPriceGeometry atlas),
              let prices : Fin 2 → PhysicalNormalMeanPrices := fun l ↦
                if l = 0 then { priceBase l with unit := unit, loss := 0 } else priceBase l
              let book := bookAt r m slow win priceBase rawBook
              let gridParams := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) stress βbasis Fbasis
                atlas win r m rates book
              (B r).grade = kernelGrade → (B r).ε = blockExponent r / 2048 →
              ∀ (p : PhysicalIterationState (n := n) (M := M))
                (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ),
              PhysicalIterationStandard atlas c s hs B g Fstar ((s : ℝ)*μ) r p →
              2*(p.width*p.amplitude^(B r).ε) ≤ atlas.radius →
              let site := physicalMixedSite atlas win c s hs (B r) g Fstar hF μ hμ hμ₁ r gridParams.β gridParams.beta_pos.le
                gridParams.fine_width p (fun i l x ↦ phase l ((atlas.nativeCharts c s i).symm x)) (fun _ ↦ wave)
              let L := site.withMaterialPhases phase wave
              let v : {t : ℝ // 0 < t} := ⟨Real.sqrt (p.amplitude ^ blockExponent r),
                Real.sqrt_pos.2 (Real.rpow_pos_of_pos p.positive _)⟩
              ∀ (o : «ι» → E n) (b : {t : ℝ // 0 < t}) (box : Finset (Fin n → ℤ))
                (small : (b : ℝ) ≤ 1) (fit : (v : ℝ) ≤ b)
                (enough : ∀ i x, x ∈ tsupport (atlas.part i) →
                  gridCardinalStencil (nativeChart (L.chart i) (o i) b x) ⊆ box)
                (carry : ∀ i, tsupport (atlas.part i) ⊆ site.window i),
                let cuts : Finset («ι» × (Fin n → ℤ)) := Finset.univ ×ˢ box
                ∃ (cnt : ℕ) (slot : Fin cnt ↪ ↥cuts) (kind : Fin cnt → T),
                  (∀ a, (physicalGridSourceBody L.atlas L.center L.scale o b
                    (slot a).val.1 (slot a).val.2).Nonempty) ∧
                  (∀ j : ↥cuts, (physicalGridSourceBody L.atlas L.center L.scale
                    o b j.val.1 j.val.2).Nonempty → ∃ a : Fin cnt, slot a = j) ∧
                  ∀ rank : Fin cnt → ℕ,
                  let own := fun a : Fin cnt ↦ (slot a).val.1
                  let idx := fun a : Fin cnt ↦ (slot a).val.2
                  ∀ («D» : (a : Fin cnt) → NormalMeanChart S (rank a) L.G (L.chart (own a)) L.slope),
                    (∀ a, ((atlas.nativeCharts c s (own a)) '' tsupport (atlas.part (own a))) ∩
                      (fun y : E n ↦ c (own a) + (s : ℝ) • y) ⁻¹' U (own a) (kind a) ⊆
                        («D» a).support) →
                    (∀ a, («D» a).stress = stress) →
                  ∀ (J : Fin cnt → Type uMTJActualLabel) [∀ a, Fintype (J a)]
                    (names : (a : Fin cnt) → I (kind a) ≃ J a)
                    (P : Fin cnt → Type uMTJAngle) [∀ a, NormedAddCommGroup (P a)]
                    [∀ a, NormedSpace ℝ (P a)] [∀ a, FiniteDimensional ℝ (P a)]
                    [∀ a, MeasurableSpace (P a)] [∀ a, BorelSpace (P a)]
                    (Kθ : (a : Fin cnt) → Set (P a))
                    (A : (a : Fin cnt) → (z : («D» a).domain) → PhysicalMeanCover («D» a) z.1 z.2 (Kθ a))
                    (G : (a : Fin cnt) → SpatialGaussianFamily (A a) (J a))
                    (pol : (a : Fin cnt) → ∀ j : J a,
                      GaussianSourcePlan.EnergyAgreement ((G a).plan j) ((G a).measureData j))
                    (bslow : Fin cnt → {x : ℝ // 0 < x}), (∀ a, (v : ℝ) ≤ bslow a) →
                  ∀ raw : (a : Fin cnt) → E n → (u : I (kind a)) →
                      (Fin (count (kind a) u) → StrongDual ℝ S) ×
                        ((StrongDual ℝ S →L[ℝ] E (dim (kind a) u)) × (ℝ × ℝ)),
                    (∀ a, ContDiffOn ℝ ∞ (raw a) («D» a).domain) →
                    (∀ a, ∀ x ∈ («D» a).domain, ‖raw a x‖ ≤ M₀ (kind a)) →
                    (∀ a (j : ℕ), 1 ≤ j → j ≤ Jₘ+1 → ∀ x ∈ («D» a).domain,
                      (bslow a : ℝ)^j * ‖iteratedFDeriv ℝ j (raw a) x‖ ≤ slowPrice (kind a)) →
                    (∀ a, ∀ x ∈ («D» a).domain, ∀ u : I (kind a), ∀ y : E (dim (kind a) u),
                      ‖y‖ = 1 → ∃ j : Fin (count (kind a) u),
                        γ (kind a) ≤ inner ℝ ((raw a x u).2.1 ((raw a x u).1 j)) y) →
                    let flat := fun (a : Fin cnt) (z : («D» a).domain) (u : I (kind a)) ↦
                      (G a).labels z (names a u)
                    ∀ (coordinates : (a : Fin cnt) → (z : («D» a).domain) → (u : I (kind a)) →
                        ((«D» a).row z.1).ker ≃L[ℝ] E (dim (kind a) u))
                      (enumeration : (a : Fin cnt) → (z : («D» a).domain) → (u : I (kind a)) →
                        Fin (count (kind a) u) ≃ Fin (((A a z).menu (flat a z u).1).count)),
                      (∀ a z u, enumeration a z u (label (kind a) u) = (flat a z u).2) →
                      (∀ a z u (j : Fin (count (kind a) u)), (raw a z.1 u).1 j =
                        ((A a z).menu (flat a z u).1).column (enumeration a z u j)) →
                      (∀ a z u (H : StrongDual ℝ S), (raw a z.1 u).2.1 H =
                        coordinates a z u ((«D» a).projectMean z.1 z.2 H)) →
                      (∀ a z u, (raw a z.1 u).2.2.1 = (A a z).mask (flat a z u).1) →
                      (∀ a z u, (raw a z.1 u).2.2.2 = (A a z).guard (flat a z u).1) →
                      let w := fun a : Fin cnt ↦ («D» a).materialMeanDifference (A a)
                        ((G a).table (pol a)) L.demand scalar 0
                      let Fc := fun a : Fin cnt ↦ L.G ∘ ((L.chart (own a)).symm : E n → M)
                      let cols := fun (a : Fin cnt) (j : Fin (rank a)) (x : E n) ↦
                        («D» a).frame x (EuclideanSpace.single j 1)
                      ∀ (upper lower frame : Fin cnt → ℝ) (row : (a : Fin cnt) → Fin (rank a) → ℝ),
                        (∀ a, 0 < lower a) →
                        (∀ a, JetBudget (Jₘ+1) v («D» a).domain («D» a).domain («D» a).frame (frame a)) →
                        (∀ a (j : Fin (rank a)), ContDiffOn ℝ ∞
                          (normalizedNormalShapeRow L.slope (Fc a) (cols a j)) («D» a).domain) →
                        (∀ a, ∀ z ∈ («D» a).domain, normalRowEntryMap L.slope (Fc a) (cols a) z ∈
                          FirstJetClass.firstJets (upper a) (lower a)) →
                        (∀ a (j : Fin (rank a)), WeightedJetBound (Jₘ+1) v («D» a).domain
                          (normalizedNormalShapeRow L.slope (Fc a) (cols a j)) (row a j)) →
                        (∀ a, ((prices 0).reserve : ℝ) ≤ lower a) →
                        (∀ a, (∑ j, row a j) ≤ ((prices 0).rows : ℝ)) →
                        (∀ a, frame a ≤ ((prices 0).frame : ℝ)) →
                        (∀ a, ‖normalMeanStressReader («D» a).stress‖ ≤ ((prices 0).stress : ℝ)) →
                        (∀ c' : ↥cuts, (Finset.univ.filter (fun a : Fin cnt ↦ slot a = c')).card ≤
                          (prices 0).components) →
                        ∃ H : (a : Fin cnt) →
                            NormalGridMeanMaterial L o b (own a) (idx a) («D» a) Jₘ v,
                          (∀ a, (H a).difference = w a ∧ (H a).differencePrice = (unit : ℝ) ∧
                            (H a).upper = upper a ∧ (H a).lower = lower a ∧
                            (H a).rowPrice = row a ∧ (H a).framePrice = frame a) ∧
                          (∀ (a : Fin cnt) (z : («D» a).domain), z.1 ∈ L.obs (own a) →
                            ∀ u : I (kind a), (A a z).guard (flat a z u).1 = 1 →
                              0 < (A a z).selected 0 scalar ((«D» a).readGlobalMeanTensor L.demand z.1)
                                (flat a z u).1 (flat a z u).2) ∧
                          ∃ means : Fin cnt → QuarticMeanField n M,
                            Nonempty (SpatialNormalMeanSources (q := q) stress βbasis Fbasis site
                              phase wave r m rates book (0 : Fin 2).castSucc cnt means 0) ∧
                            (∀ a, tsupport (means a).field ⊆ tsupport
                              (physicalGridMask L.atlas L.center L.scale o b (own a) (idx a))) ∧
                            ∀ (i : «ι») (O : Set (E n)), IsOpen O → O ⊆ (L.chart i).target →
                            let x := ((L.chart i).symm : E n → M)
                            let R := fun a : Fin cnt ↦ ((L.chart (own a)) : M → E n) ∘ x
                            let lead := fun (a : Fin cnt) (y : E n) ↦
                              (normalMeanStressForm («D» a).stress
                                ((«D» a).primaryMeanLeadingOnChart (A a) ((G a).table (pol a))
                                  L.demand scalar (R a y))).bilinearComp
                                (fderiv ℝ (R a) y) (fderiv ℝ (R a) y)
                            let lhs := fun y ↦ chartTensorField (L.chart i) L.demand.val y -
                              chartTensorField (L.chart i)
                                (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G
                                  (finiteNormalMean Finset.univ means).field) y
                            let rhs := fun y ↦ ∑ a, (physicalGridMask L.atlas L.center L.scale
                              o b (own a) (idx a) (x y)) • lead a y
                            EqOn lhs rhs O ∧ ∀ k : ℕ,
                              EqOn (iteratedFDerivWithin ℝ k lhs O) (iteratedFDerivWithin ℝ k rhs O) O := by
  classical
  refine (SpatialGaussianFamily.exists_uniform_placed_physical_grid_zeroMean_sources
    atlas stress I count dim label M₀ γ hM₀ hγ).elim fun scalar ⟨scalarPos, buy⟩ ↦
    let units (r m : ℕ) (slow : {p : T → ℝ // ∀ t, 1 ≤ p t}) : ℝ≥0 :=
      (buy r m slow.1 slow.2).choose
    ⟨scalar, scalarPos, units, fun B g Fstar hF μ hμ hμ₁ U opened cover ↦
      (exists_physical_cover_grid_material_support_assignment (κ := ℕ ⊕ ℕ) (S := S)
        atlas U opened cover).elim fun radius ⟨radiusPos, capPos, capOne, grids⟩ ↦
        ⟨radius, radiusPos, capPos, capOne, fun s scale c r m slow ↦
          let hs : (s : ℝ) ≤ 1 := scale.trans capOne
          let unit := units r m slow
          let paid := (buy r m slow.1 slow.2).choose_spec
          fun q BIdx F [fi : Fintype BIdx] [di : DecidableEq BIdx]
            [nf : NormedAddCommGroup F] [sf : NormedSpace ℝ F]
            βbasis Fbasis priceBase rawBook rates win ↦
            let prices : Fin 2 → PhysicalNormalMeanPrices := fun l ↦
              if l = 0 then { priceBase l with unit := unit, loss := 0 } else priceBase l
            let book := rawBook.withGridNormalMeans atlas win r m prices
            let gridParams := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) stress βbasis Fbasis
              atlas win r m rates book
            fun hgrade exponent p phase wave standard buffer ↦
              let site := physicalMixedSite atlas win c s hs (B r) g Fstar hF μ hμ hμ₁ r
                gridParams.β gridParams.beta_pos.le gridParams.fine_width p
                (fun i l x ↦ phase l ((atlas.nativeCharts c s i).symm x)) (fun _ ↦ wave)
              let L := site.withMaterialPhases phase wave
              fun o b box small fit enough carry ↦
                ((grids s scale c o b small box).2).elim
                  fun cnt ⟨slot, kind, occupied, covered, geometry⟩ ↦
                    ⟨cnt, slot, kind, occupied, covered, fun rank «D» trace sameStress J
                      [fj : ∀ a, Fintype (J a)] names P
                      [np : ∀ a, NormedAddCommGroup (P a)] [sp : ∀ a, NormedSpace ℝ (P a)]
                      [fp : ∀ a, FiniteDimensional ℝ (P a)] [mp : ∀ a, MeasurableSpace (P a)]
                      [bp : ∀ a, BorelSpace (P a)] Kθ ↦
                      let geom := geometry L rfl rfl rfl rank «D» trace
                      let purchased := paid q BIdx F βbasis Fbasis priceBase rawBook rates win
                        c s hs B hgrade exponent g Fstar hF μ hμ hμ₁ p phase wave standard buffer
                        o b box small fit enough carry cnt slot covered rank kind «D»
                        (fun a ↦ (geom a).2.1) sameStress J names P Kθ
                      ?_⟩⟩⟩
  intro A G pol bslow fitSlow raw rawSmooth rawNorm rawJets margin
    flat coordinates enumeration named sameColumn sameRead sameMask sameGuard
    w Fc cols upper lower frame row lowerPos frameJets shape classBound
    rowJets floors rowTotals frames stressCap many
  exact purchased A G pol bslow fitSlow raw rawSmooth rawNorm rawJets margin
    coordinates enumeration named sameColumn sameRead sameMask sameGuard
    upper lower frame row (fun a ↦ (geom a).2.2) lowerPos frameJets shape classBound
    rowJets floors rowTotals frames stressCap many

open scoped NNReal in
/-- The actual mass, positive moment rule and pair of positions at each cell determine
the registered broad mean. Both error jets refer to the same intermediate tensor. -/
def _root_.CriticalEmbedding.Convergence.MaterialGridMeanData.of_broad_registered_cell_error_jets
    {n q cnt N : ℕ} {«ι» M BIdx F C Θ V₀ : Type*} {S : Type}
    [Fintype «ι»] [DecidableEq «ι»] [Fintype BIdx] [DecidableEq BIdx] [Fintype C]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace Θ]
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (βbasis : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis BIdx ℝ F)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (phase : (ℕ ⊕ ℕ) → M → ℝ)
    (wave : (ℕ ⊕ ℕ) → ℝ) (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (means : Fin cnt → QuarticMeanField n M)
    (source : SpatialNormalMeanSources (q := q) stress βbasis basis site phase wave r m rates raw
      (0 : Fin 2).castSucc cnt means 0)
    {μ : C → Measure Θ} {moments : C → Θ → V₀}
    (rule : ∀ c, PositiveMomentRule (μ c) (moments c) N)
    (space : C → ℝ) (nonneg : ∀ c, 0 ≤ space c)
    (family : C → GlobalSamplingPrimary Θ n M) (carrierWave : C → Fin N → ℝ)
    (leading A : «ι» → E n → ChartForm (E n)) :
    let L := site.withMaterialPhases phase wave
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let params := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) stress βbasis basis site.atlas win r m rates raw
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
    let movement : ℝ≥0 := ((grade + 3 : ℕ) : ℝ≥0) * (raw.mean 0).coefficient
    let error := (raw.meanError 0 : ℝ) * site.amplitude ^ (1 + 1 / 8 : ℝ)
    let U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M :=
      ⟨spatialPrimaryWeight rule space family carrierWave, sampledPrimaryLabel⟩
    let sampled := fun (i : «ι») (y : E n) ↦ ∑ c, space c •
      (∑ h, (rule c).weight h • (family c).chartMean (L.chart i) ((rule c).node h) y)
    site.exponent = blockExponent r + 2 * params.β → (raw.mean 0).loss = 0 →
    movement ≤ raw.meanMovement 0 →
    (∀ i, EqOn (fun y ↦ chartTensorField (L.chart i) L.demand.val y -
      chartTensorField (L.chart i) (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G
        (finiteNormalMean Finset.univ means).field) y) (leading i) (L.chart i).target) →
    (∀ i z, z ∈ L.obs i → ∀ k ≤ grade, ∀ u t : E n,
      ∃ left right : ℝ, left + right ≤ error * (‖u‖ * ‖t‖) ∧
        Nonempty (QuarticComponentJet (fun y ↦ A i y u t - sampled i y u t) z k L.δ left) ∧
        Nonempty (QuarticComponentJet (fun y ↦ leading i y u t - A i y u t) z k L.δ right)) →
    MaterialGridMeanData (q := q) stress βbasis basis site phase wave r m rates raw U U U
      (0 : Fin 2).castSucc := by
  classical
  intro L win params grade movement error U sampled width loss0 reserve read costs
  refine MaterialGridMeanData.of_broad_physical_error_jets (q := q) stress βbasis basis site
    phase wave r m rates raw U U U means source width loss0 reserve ?_
  intro i z hz k hk u t
  obtain ⟨left, right, paid, leftJet, ⟨rightJet⟩⟩ := costs i z hz k hk u t
  let target (y : E n) := quarticPacketComponent (L.chart i) u t L.demand.val y
  let strain (y : E n) := quarticPacketComponent (L.chart i) u t
    (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G (finiteNormalMean Finset.univ means).field) y
  let continuum (y : E n) := target y - A i y u t
  have formal (y : E n) :
      (mixedChartLift L U U U (0 : Fin 2).castSucc).formalMean i (L.chart i) u t y =
        target y - sampled i y u t := by
    exact congrArg (fun x : ℝ ↦ target y - x)
      (spatialPrimary_registered_zero rule space nonneg family
        carrierWave (L.phase i) (L.wavelength i) (L.chart i) y u t)
  refine ⟨continuum, left, right, paid, ?_, ?_⟩
  · have same : (fun y ↦
        (mixedChartLift L U U U (0 : Fin 2).castSucc).formalMean i (L.chart i) u t y -
          continuum y) = (fun y ↦ A i y u t - sampled i y u t) := by
      funext y
      rw [formal y]
      change (target y - sampled i y u t) - (target y - A i y u t) = _
      ring
    rw [same]
    exact leftJet
  · change Nonempty (QuarticComponentJet (fun y ↦ continuum y - strain y) z k L.δ right)
    let W := rightJet.window ∩ (L.chart i).target
    have openW : IsOpen W := rightJet.isOpen.inter (L.chart i).open_target
    have memW : z ∈ W := ⟨rightJet.mem,
      nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff i) (L.center i) L.scale hz⟩
    have same : EqOn (fun y ↦ continuum y - strain y)
        (fun y ↦ leading i y u t - A i y u t) W := by
      intro y hy
      have point := congrArg (fun Q : ChartForm (E n) ↦ Q u t) (read i hy.2)
      change target y - strain y = leading i y u t at point
      change (target y - A i y u t) - strain y = _
      calc
        _ = (target y - strain y) - A i y u t := by ring
        _ = _ := congrArg (fun q : ℝ ↦ q - A i y u t) point
    refine ⟨⟨W, openW, memW, ?_, ?_⟩⟩
    · exact (rightJet.reg.mono (show W ⊆ rightJet.window from Set.inter_subset_left)).congr_of_mem
        (fun _ hy ↦ same hy) memW
    · rw [same.iteratedFDerivWithin (𝕜 := ℝ) k memW]
      exact rightJet.restrict_bound openW memW

private theorem chartMean_zero_of_position_germs
    {n : ℕ} {M Θ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    (B : GlobalSamplingPrimary Θ n M) (ob : OpenPartialHomeomorph M (E n))
    (hob : ob ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (θ : Θ) {y : E n} (hy : y ∈ ob.target)
    (vanished : B.realPosition θ =ᶠ[𝓝 (ob.symm y)] (fun _ ↦ 0) ∧
      B.imagPosition θ =ᶠ[𝓝 (ob.symm y)] (fun _ ↦ 0)) :
    B.chartMean ob θ y = 0 := by
  have killed (f : M → E (criticalDim n)) (sf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ f)
      (gone : f =ᶠ[𝓝 (ob.symm y)] (fun _ ↦ 0)) (u : E n) :
      weightChartVelocity ob f y u = 0 := by
    have localZero : (f ∘ (ob.symm : E n → M)) =ᶠ[𝓝 y] (fun _ : E n ↦ (0 : E (criticalDim n))) :=
      gone.comp_tendsto (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hy)).tendsto
    have df : fderiv ℝ (f ∘ (ob.symm : E n → M)) y = 0 :=
      (localZero.fderiv_eq (𝕜 := ℝ)).trans
        (hasFDerivAt_const (𝕜 := ℝ) (0 : E (criticalDim n)) y).fderiv
    exact (fderiv_chart_repr_apply f ob hob hy (sf.contMDiffAt.mdifferentiableAt (by simp)) u).symm.trans
      (congrArg (fun L : E n →L[ℝ] E (criticalDim n) ↦ L u) df)
  ext u v
  change (1 / 2 : ℝ) * (inner ℝ (weightChartVelocity ob (B.realPosition θ) y u)
    (weightChartVelocity ob (B.realPosition θ) y v) +
    inner ℝ (weightChartVelocity ob (B.imagPosition θ) y u)
    (weightChartVelocity ob (B.imagPosition θ) y v)) = 0
  rw [killed _ (B.realSmooth θ) vanished.1 u, killed _ (B.imagSmooth θ) vanished.2 u]
  simp

/-- A closed common support gives one observer neighborhood on which every angle's
Hermitian reading vanishes, before choosing a moment representative or integrating. -/
theorem GlobalSamplingPrimary.chartMean_eventually_zero_off
    {n : ℕ} {M Θ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    (B : GlobalSamplingPrimary Θ n M) (ob : OpenPartialHomeomorph M (E n))
    (hob : ob ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M)
    (body : Set M) (closed : IsClosed body)
    (supported : ∀ θ, tsupport (B.realPosition θ) ⊆ body ∧ tsupport (B.imagPosition θ) ⊆ body)
    {z : E n} (hz : z ∈ ob.target) (off : ob.symm z ∉ body) :
    ∀ᶠ y in 𝓝 z, ∀ θ, B.chartMean ob θ y = 0 := by
  have chart := ob.open_target.mem_nhds hz
  have exterior : ∀ᶠ y in 𝓝 z, ob.symm y ∉ body :=
    (ob.symm.continuousOn.continuousAt chart).preimage_mem_nhds (closed.isOpen_compl.mem_nhds off)
  filter_upwards [chart,exterior] with y hy outside
  intro θ
  apply chartMean_zero_of_position_germs B ob hob θ hy
  have room : ∀ᶠ p in 𝓝 (ob.symm y), p ∉ body := closed.isOpen_compl.mem_nhds outside
  exact ⟨room.mono fun p hp ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hp ((supported θ).1 h)),
    room.mono fun p hp ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hp ((supported θ).2 h))⟩

private theorem registered_sample_eq_mean_off
    {n N : ℕ} {M Θ : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [MeasurableSpace Θ] (B : GlobalSamplingPrimary Θ n M) (ob : OpenPartialHomeomorph M (E n))
    (hob : ob ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M) (μ : Measure Θ)
    (weight : Fin N → ℝ) (node : Fin N → Θ) (body : Set M) (closed : IsClosed body)
    (supported : ∀ θ, tsupport (B.realPosition θ) ⊆ body ∧ tsupport (B.imagPosition θ) ⊆ body)
    {z : E n} (hz : z ∈ ob.target) (off : ob.symm z ∉ body) (u v : E n) :
    (fun y ↦ (∑ h, weight h • B.chartMean ob (node h) y) u v) =ᶠ[𝓝 z]
      (fun y ↦ (∫ θ, B.chartMean ob θ y ∂μ) u v) := by
  filter_upwards [B.chartMean_eventually_zero_off ob hob body closed supported hz off] with y hy
  simp only [hy,smul_zero,Finset.sum_const_zero,integral_zero]

open scoped NNReal in
/-- Affine approximation of the actual angular observation jets pays the angular
part of the broad registered mean. The same positive rule supplies the original
positions and their moment identity at each active center of positive spatial mass.
Their common closed physical support supplies one exterior observation germ for all angles. -/
def _root_.CriticalEmbedding.Convergence.MaterialGridMeanData.of_broad_registered_moment_approximations
    {n q cnt N J : ℕ} {«ι» M BIdx F C Γ Θ V₀ : Type*} {S : Type}
    [Fintype «ι»] [DecidableEq «ι»] [Fintype BIdx] [DecidableEq BIdx] [Fintype C]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [PseudoMetricSpace Γ] [CompactSpace Γ]
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (βbasis : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis BIdx ℝ F)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (phase : (ℕ ⊕ ℕ) → M → ℝ)
    (wave : (ℕ ⊕ ℕ) → ℝ) (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (means : Fin cnt → QuarticMeanField n M)
    (source : SpatialNormalMeanSources (q := q) stress βbasis basis site phase wave r m rates raw
      (0 : Fin 2).castSucc cnt means 0)
    {μ : C → Measure Θ} {moments : C → Θ → V₀}
    (rule : ∀ c, PositiveMomentRule (μ c) (moments c) N)
    (space : C → ℝ) (nonneg : ∀ c, 0 ≤ space c)
    (active : «ι» → E n → Finset C)
    (obs : GlobalPrimaryObservations Γ «ι» Θ n M J) (param : C → Γ)
    (body : C → Set M) (closed : ∀ c, IsClosed (body c))
    (supported : ∀ c, 0 < space c → ∀ θ,
      tsupport ((obs.primary (param c)).realPosition θ) ⊆ body c ∧
      tsupport ((obs.primary (param c)).imagPosition θ) ⊆ body c)
    (occupied : ∀ i z, z ∈ site.obs i → ∀ c, 0 < space c →
      (site.chart i).symm z ∈ body c → c ∈ active i z)
    (chart : ∀ i, obs.chart i = site.chart i) (window : ∀ i, site.obs i ⊆ obs.window i)
    (carrierWave : C → Fin N → ℝ) (leading A : «ι» → E n → ChartForm (E n)) :
    let L := site.withMaterialPhases phase wave
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let params := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) stress βbasis basis site.atlas win r m rates raw
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
    let movement : ℝ≥0 := ((grade + 3 : ℕ) : ℝ≥0) * (raw.mean 0).coefficient
    let error := (raw.meanError 0 : ℝ) * site.amplitude ^ (1 + 1 / 8 : ℝ)
    let U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M :=
      ⟨spatialPrimaryWeight rule space (fun c ↦ obs.primary (param c)) carrierWave, sampledPrimaryLabel⟩
    let cellMean := fun (i : «ι») c ↦ obs.continuum (μ c) (param c) i
    site.exponent = blockExponent r + 2 * params.β → (raw.mean 0).loss = 0 →
    movement ≤ raw.meanMovement 0 → grade ≤ J →
    (∀ i, EqOn (fun y ↦ chartTensorField (L.chart i) L.demand.val y -
      chartTensorField (L.chart i) (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G
        (finiteNormalMean Finset.univ means).field) y) (leading i) (L.chart i).target) →
    (∀ i z, z ∈ L.obs i → ∀ k ≤ grade, ∀ u v : E n,
      ∃ spatialFee right : ℝ, ∃ η : C → ℝ,
        (spatialFee + ∑ c ∈ active i z, space c * ((L.δ^k * (2 * η c)) * (‖u‖ * ‖v‖))) + right ≤
          error * (‖u‖ * ‖v‖) ∧
        Nonempty (QuarticComponentJet (fun y ↦ A i y u v - (∑ c, space c • cellMean i c y) u v)
          z k L.δ spatialFee) ∧
        (∀ c ∈ active i z, 0 < space c → IsProbabilityMeasure (μ c) ∧
          Integrable (moments c) (μ c) ∧ 0 ≤ η c ∧
          ∃ T : V₀ →L[ℝ] ((E n) [×k]→L[ℝ] (ChartForm (E n))), ∃ b : (E n) [×k]→L[ℝ] (ChartForm (E n)),
            ∀ θ, ‖(obs.family.atInput (param c) i).jet k z θ - (b + T (moments c θ))‖ ≤ η c) ∧
        Nonempty (QuarticComponentJet (fun y ↦ leading i y u v - A i y u v) z k L.δ right)) →
    MaterialGridMeanData (q := q) stress βbasis basis site phase wave r m rates raw U U U
      (0 : Fin 2).castSucc := by
  classical
  intro L win params grade movement error U cellMean width loss reserve fits read costs
  apply MaterialGridMeanData.of_broad_registered_cell_error_jets (q := q) stress βbasis basis
    site phase wave r m rates raw means source rule space nonneg (fun c ↦ obs.primary (param c))
    carrierWave leading A width loss reserve read
  intro i z hz k hk u v
  obtain ⟨spatialFee,right,η,paid,spatial,approx,rightJet⟩ := costs i z hz k hk u v
  let fee := fun c ↦ (L.δ^k * (2 * η c)) * (‖u‖ * ‖v‖)
  let sample := fun c (y : E n) ↦ ∑ h, (rule c).weight h •
    (obs.primary (param c)).chartMean (L.chart i) ((rule c).node h) y
  have sameChart : L.chart i = obs.chart i := (chart i).symm
  have off (c : C) (miss : c ∉ active i z) (hc : 0 < space c) :
      (fun y ↦ sample c y u v) =ᶠ[𝓝 z] (fun y ↦ cellMean i c y u v) := by
    have outside : (obs.chart i).symm z ∉ body c := by
      rw [chart i]
      exact fun hx ↦ miss (occupied i z hz c hc hx)
    change (fun y ↦ (∑ h, (rule c).weight h •
      (obs.primary (param c)).chartMean (L.chart i) ((rule c).node h) y) u v) =ᶠ[𝓝 z] _
    rw [sameChart]
    exact registered_sample_eq_mean_off _ _ (obs.maximal i) (μ c) (rule c).weight (rule c).node
      (body c) (closed c) (supported c hc) (obs.inside i (window i hz)) outside u v
  have hδ : 0 ≤ L.δ := Real.rpow_nonneg L.positive.le _
  refine ⟨spatialFee + ∑ c ∈ active i z, space c * fee c,right,paid,?_,rightJet⟩
  apply registered_active_cell_quadrature_jet (active i z) space nonneg (A i) (cellMean i) sample
    u v z k hδ fee spatial off
  intro c hit hc
  obtain ⟨probability,momentsInt,hη,T,b,close⟩ := approx c hit hc
  letI := probability
  have bound := (rule c).diagonal_error_jet obs momentsInt (param c) i
    (window i hz) (hk.trans fits) hδ hη T b close u v
  have diagonal : (rule c).diagonal obs (param c) i = sample c := by
    rw [(rule c).diagonal_eq]
    change (fun y ↦ ∑ h, (rule c).weight h • (obs.primary (param c)).chartMean
      (obs.chart i) ((rule c).node h) y) = _
    rw [chart i] <;> rfl
  rw [diagonal] at bound
  exact bound

open scoped NNReal in
/-- Fix a smooth material model and compact sets before the number of nodes, the
cell laws and the registered primary are chosen. Its Taylor price is used only on
cells where the actual primary fields have the stated local model. -/
theorem _root_.CriticalEmbedding.Convergence.MaterialGridMeanData.exists_broad_registered_angular_taylor
    {n q cnt P J : ℕ} {«ι» M BIdx F C Γ Θ Axis Par : Type*} {S : Type}
    [Fintype «ι»] [DecidableEq «ι»] [Fintype BIdx] [DecidableEq BIdx] [Fintype C] [Fintype Axis]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [PseudoMetricSpace Γ] [CompactSpace Γ] [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [NormedAddCommGroup Par] [NormedSpace ℝ Par]
    (coords : Θ → Axis → ℝ) (continuousCoords : Continuous coords)
    (f : (Par × E n) × EuclideanSpace ℝ Axis → ChartForm (E n)) (smooth : ContDiff ℝ ∞ f)
    (K : Set Par) (W : Set (E n)) (centers : Set (EuclideanSpace ℝ Axis))
    (compactK : IsCompact K) (compactW : IsCompact W) (compactCenters : IsCompact centers) (cap : ℝ) :
    ∃ price > 0, ∀ (N : ℕ) (μ : C → Measure Θ)
      (rule : ∀ c, PositiveMomentRule (μ c)
        (polynomialMoments (polynomialMomentExponent (σ := Axis) P) coords) N)
      (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
      (βbasis : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis BIdx ℝ F)
      (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (phase : (ℕ ⊕ ℕ) → M → ℝ)
      (wave : (ℕ ⊕ ℕ) → ℝ) (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
      (means : Fin cnt → QuarticMeanField n M),
      SpatialNormalMeanSources (q := q) stress βbasis basis site phase wave r m rates raw
        (0 : Fin 2).castSucc cnt means 0 →
      ∀ (space : C → ℝ), (∀ c, 0 ≤ space c) →
      ∀ (active : «ι» → E n → Finset C) (obs : GlobalPrimaryObservations Γ «ι» Θ n M J) (param : C → Γ)
        (body : C → Set M), (∀ c, IsClosed (body c)) →
      (∀ c, 0 < space c → ∀ θ, tsupport ((obs.primary (param c)).realPosition θ) ⊆ body c ∧
        tsupport ((obs.primary (param c)).imagPosition θ) ⊆ body c) →
      (∀ i z, z ∈ site.obs i → ∀ c, 0 < space c → (site.chart i).symm z ∈ body c → c ∈ active i z) →
      (∀ i, obs.chart i = site.chart i) → (∀ i, site.obs i ⊆ obs.window i) →
      ∀ (radius : C → ℝ) (carrierWave : C → Fin N → ℝ) (leading A : «ι» → E n → ChartForm (E n)),
      let L := site.withMaterialPhases phase wave
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let params := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) stress βbasis basis site.atlas win r m rates raw
      let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
      let movement : ℝ≥0 := ((grade + 3 : ℕ) : ℝ≥0) * (raw.mean 0).coefficient
      let error := (raw.meanError 0 : ℝ) * site.amplitude ^ (1 + 1 / 8 : ℝ)
      let U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M :=
        ⟨spatialPrimaryWeight rule space (fun c ↦ obs.primary (param c)) carrierWave, sampledPrimaryLabel⟩
      let cellMean := fun (i : «ι») c ↦ obs.continuum (μ c) (param c) i
      site.exponent = blockExponent r + 2 * params.β → (raw.mean 0).loss = 0 →
      movement ≤ raw.meanMovement 0 → grade ≤ J →
      (∀ i, EqOn (fun y ↦ chartTensorField (L.chart i) L.demand.val y -
        chartTensorField (L.chart i) (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G
          (finiteNormalMean Finset.univ means).field) y) (leading i) (L.chart i).target) →
      (∀ i z, z ∈ L.obs i → ∀ c ∈ active i z, 0 < space c →
        IsProbabilityMeasure (μ c) ∧ z ∈ W ∧ radius c ∈ Icc 0 cap ∧
        ∃ a ∈ K, ∃ x ∈ centers, ∀ θ, (obs.primary (param c)).chartMean (obs.chart i) θ =ᶠ[𝓝 z]
          fun y ↦ f ((a,y),x + radius c • angularVector coords θ)) →
      (∀ i z, z ∈ L.obs i → ∀ k ≤ grade, ∀ u v : E n, ∃ spatialFee right : ℝ,
        (spatialFee + ∑ c ∈ active i z, space c * ((L.δ^k * (price * (radius c)^(P+1))) *
          (‖u‖ * ‖v‖))) + right ≤ error * (‖u‖ * ‖v‖) ∧
        Nonempty (QuarticComponentJet (fun y ↦ A i y u v - (∑ c, space c • cellMean i c y) u v)
          z k L.δ spatialFee) ∧
        Nonempty (QuarticComponentJet (fun y ↦ leading i y u v - A i y u v) z k L.δ right)) →
      Nonempty (MaterialGridMeanData (q := q) stress βbasis basis site phase wave r m rates raw U U U
        (0 : Fin 2).castSucc) := by
  classical
  obtain ⟨price,pos,estimate⟩ := exists_registered_native_angular_jet_price coords continuousCoords f smooth
    K W centers compactK compactW compactCenters cap P J
  refine ⟨price,pos,?_⟩
  intro N μ rule stress βbasis basis site phase wave r m rates raw means source space nonneg active obs param
    body closed supported occupied chart window radius carrierWave leading A L win params grade movement
    error U cellMean width loss reserve fits read model costs
  refine ⟨MaterialGridMeanData.of_broad_registered_cell_error_jets (q := q) stress βbasis basis
    site phase wave r m rates raw means source rule space nonneg (fun c ↦ obs.primary (param c))
    carrierWave leading A width loss reserve read ?_⟩
  intro i z hz k hk u v
  obtain ⟨spatialFee,right,paid,spatial,rightJet⟩ := costs i z hz k hk u v
  let sampled := fun c (y : E n) ↦ ∑ h, (rule c).weight h •
    (obs.primary (param c)).chartMean (L.chart i) ((rule c).node h) y
  let fee := fun c ↦ (L.δ^k * (price * (radius c)^(P+1))) * (‖u‖ * ‖v‖)
  have hδ : 0 ≤ L.δ := Real.rpow_nonneg L.positive.le _
  have sameChart : L.chart i = obs.chart i := (chart i).symm
  have seen := obs.inside i (window i hz)
  refine ⟨spatialFee + ∑ c ∈ active i z, space c * fee c,right,paid,?_,rightJet⟩
  apply registered_active_cell_quadrature_jet (active i z) space nonneg (A i) (cellMean i) sampled
    u v z k hδ fee spatial
  · intro c miss hc
    have outside : (obs.chart i).symm z ∉ body c := by
      rw [chart i]
      exact fun hx ↦ miss (occupied i z hz c hc hx)
    change (fun y ↦ (∑ h, (rule c).weight h •
      (obs.primary (param c)).chartMean (L.chart i) ((rule c).node h) y) u v) =ᶠ[𝓝 z] _
    rw [sameChart]
    exact registered_sample_eq_mean_off _ _ (obs.maximal i) (μ c) (rule c).weight (rule c).node
      (body c) (closed c) (supported c hc) seen outside u v
  · intro c hit hc
    obtain ⟨prob,member,range,a,ha,x,hx,germ⟩ := model i z hz c hit hc
    letI := prob
    have angular := estimate (μ c) N (rule c) (obs.family.atInput (param c) i)
      a ha z member seen x hx (radius c) range germ k (hk.trans fits) L.δ hδ u v
    change Nonempty (QuarticComponentJet (fun y ↦ (∑ h, (rule c).weight h •
      (obs.primary (param c)).chartMean (L.chart i) ((rule c).node h) y) u v - cellMean i c y u v)
      z k L.δ (fee c))
    rw [sameChart]
    exact angular

open scoped NNReal in
/-- The registered spatial primary and the placed broad mean use the same observed
Hermitian integral in both quadrature errors. -/
def _root_.CriticalEmbedding.Convergence.MaterialGridMeanData.of_broad_registered_primary_error_jets
    {n q cnt N : ℕ} {«ι» M BIdx F C Ξ Θ V₀ : Type*} {S : Type}
    [Fintype «ι»] [DecidableEq «ι»] [Fintype BIdx] [DecidableEq BIdx] [Fintype C]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace Ξ] [MeasurableSpace Θ]
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    (stress : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (βbasis : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis BIdx ℝ F)
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (phase : (ℕ ⊕ ℕ) → M → ℝ)
    (wave : (ℕ ⊕ ℕ) → ℝ) (r m : ℕ) (rates : Fin 3 → MixedInverseRates) (raw : NativeGridSeedCosts)
    (means : Fin cnt → QuarticMeanField n M)
    (source : SpatialNormalMeanSources (q := q) stress βbasis basis site phase wave r m rates raw
      (0 : Fin 2).castSucc cnt means 0)
    (ν : Measure Ξ) (law : Ξ → Measure Θ) (nodeX : C → Ξ)
    [∀ c : C, IsFiniteMeasure (law (nodeX c))] (moments : C → Θ → V₀)
    (rule : ∀ c, PositiveMomentRule (samplingProbability (law (nodeX c))) (moments c) N)
    (spatialMass : C → ℝ) (nonneg : ∀ c, 0 ≤ spatialMass c)
    (family : Ξ → GlobalSamplingPrimary Θ n M) (carrierWave : C → Fin N → ℝ) :
    let L := site.withMaterialPhases phase wave
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let params := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) stress βbasis basis site.atlas win r m rates raw
    let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
    let movement : ℝ≥0 := ((grade + 3 : ℕ) : ℝ≥0) * (raw.mean 0).coefficient
    let error := (raw.meanError 0 : ℝ) * site.amplitude ^ (1 + 1 / 8 : ℝ)
    let space := fun c : C ↦ spatialMass c * (law (nodeX c)).real Set.univ
    let U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M :=
      ⟨spatialPrimaryWeight rule space (fun c ↦ family (nodeX c)) carrierWave, sampledPrimaryLabel⟩
    let A := fun (i : «ι») (y : E n) ↦ ∫ p, ∫ θ,
      (family p).chartMean (L.chart i) θ y ∂(law p) ∂ν
    let sampled := fun (i : «ι») (y : E n) ↦ ∑ c, space c •
      (∑ h, (rule c).weight h • (family (nodeX c)).chartMean (L.chart i) ((rule c).node h) y)
    let placedResidual := fun (i : «ι») (y : E n) ↦ chartTensorField (L.chart i) L.demand.val y -
      chartTensorField (L.chart i) (linearStrain (I := 𝓘(ℝ,E n)) L.slope L.G
        (finiteNormalMean Finset.univ means).field) y
    site.exponent = blockExponent r + 2 * params.β → (raw.mean 0).loss = 0 →
    movement ≤ raw.meanMovement 0 →
    (∀ i z, z ∈ L.obs i → ∀ k ≤ grade, ∀ u t : E n,
      ∃ left right : ℝ, left + right ≤ error * (‖u‖ * ‖t‖) ∧
        Nonempty (QuarticComponentJet (fun y ↦ A i y u t - sampled i y u t) z k L.δ left) ∧
        Nonempty (QuarticComponentJet (fun y ↦ placedResidual i y u t - A i y u t) z k L.δ right)) →
    MaterialGridMeanData (q := q) stress βbasis basis site phase wave r m rates raw U U U
      (0 : Fin 2).castSucc := by
  classical
  intro L win params grade movement error space U A sampled placedResidual width loss0 reserve costs
  have nonnegSpace (c : C) : 0 ≤ space c := mul_nonneg (nonneg c) ENNReal.toReal_nonneg
  exact MaterialGridMeanData.of_broad_registered_cell_error_jets (q := q) stress βbasis basis
    site phase wave r m rates raw means source rule space nonnegSpace (fun c ↦ family (nodeX c))
    carrierWave placedResidual A width loss0 reserve (fun _ _ _ ↦ rfl) costs

section RegisteredPlacedGrid

open GlobalEmbedding.Continuation
open scoped NNReal

variable {n q N : ℕ} {M «ι» J₀ F Cell Ξ Θ V₀ : Type*} {S : Type}
  [Fintype «ι»] [DecidableEq «ι»] [Fintype J₀] [DecidableEq J₀] [Fintype Cell]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ξ] [MeasurableSpace Θ]
  [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}
variable (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (β : Module.Basis J₀ ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J₀ ℝ F)
  (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (r m : ℕ) (rates : Fin 3 → MixedInverseRates)
  (raw : NativeGridSeedCosts) (prices : Fin 2 → PhysicalNormalMeanPrices)
local notation "win" => (⟨site.window,site.closed,site.inside⟩ : MixedPriceGeometry site.atlas)
local notation "raw₀" => raw.withGridNormalMeans site.atlas win r m prices
local notation "P₀" => pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas win r m rates raw₀
local notation "τ" => ((P₀).β+(P₀).η)
local notation "L" => site.withMaterialPhases phase wave
local notation "v" => (⟨Real.sqrt (site.amplitude^(blockExponent r)), Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩ : Pos)
variable (o : «ι» → E n) (b : {s : ℝ // 0 < s}) (box : Finset (Fin n → ℤ))
  (enough : ∀ i z, z ∈ tsupport (site.atlas.part i) → gridCardinalStencil (nativeChart (site.chart i) (o i) b z) ⊆ box)
variable (count : ℕ)
local notation "gridGrade" => quarticFeedbackBase m (nativeGridFeedbackDepth n r) (0 : Fin 2).castSucc
local notation "J" => (gridGrade + 2)
variable (slot : Fin count → (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))) (rank : Fin count → ℕ)
local notation "own" => (fun a : Fin count ↦ (slot a).val.1)
local notation "idx" => (fun a : Fin count ↦ (slot a).val.2)
variable («D» : let material := site.withMaterialPhases phase wave
    ∀ a, NormalMeanChart S (rank a) material.G (material.chart (slot a).val.1) material.slope)
  (small : (b:ℝ) ≤ 1) (fit : Real.sqrt (site.amplitude^(blockExponent r)) ≤ b)
local notation "mask" => (fun a : Fin count ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
  («D» a).domain («D» a).openDomain («D» a).inside)
local notation "cellSet" => (fun a : Fin count ↦ physicalGridSourceBody site.atlas site.center site.scale o b (own a) (idx a))
local notation "sampleSet" => (fun a : Fin count ↦ («D» a).support ∩ cellSet a)
local notation "ownerCut" => (fun a : Fin count ↦ physicalGridMask site.atlas site.center site.scale o b (own a) (idx a) ∘
  (((L).chart (own a)).symm : X → M))
local notation "gridFc" => (fun a : Fin count ↦ (L).G ∘ (((L).chart (own a)).symm : X → M))
local notation "gridCols" => (fun (a : Fin count) (t : Fin (rank a)) (z : X) ↦ («D» a).frame z (EuclideanSpace.single t 1))

/-- Assemble the first mean record from its original placed fields and their two purchased
bounds. All observer readings in the record use the same summands. -/
def _root_.CriticalEmbedding.Convergence.MaterialGridMeanData.of_broad_placed_jets
    (width : site.exponent = blockExponent r + 2*(P₀).β)
    (means : Fin count → QuarticMeanField n M) (owner : Fin count → «ι»)
    (charts : ∀ a, NormalMeanChart S (rank a) (L).G ((L).chart (owner a)) (L).slope)
    (support : ∀ a, tsupport (means a).field ⊆ ((L).chart (owner a)).symm '' (charts a).support)
    (germ : ∀ a y, y ∈ (charts a).domain →
      (means a).field ∘ (((L).chart (owner a)).symm : X → M) =ᶠ[𝓝 y] (charts a).position)
    (jets : MaterialGridMeanJets (q := q) j β basis site phase wave r m rates raw₀ (0 : Fin 2).castSucc means)
    (position : ∀ x : M, (∑ a, ‖(means a).field x‖) ≤ (((raw₀).mean 0).coefficient:ℝ) *
      site.amplitude^(-(((raw₀).mean 0).loss:ℝ)*τ) * (L).δ^(-1:ℝ))
    (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) :
    let error := ((raw₀).meanError 0 : ℝ) * site.amplitude^(1+1/8:ℝ)
    (∀ i z, z ∈ (L).obs i → ∀ k ≤ gridGrade, ∀ u t : X,
      ∃ (continuum : X → ℝ) (left right : ℝ), left + right ≤ error * (‖u‖ * ‖t‖) ∧
        Nonempty (QuarticComponentJet (fun y ↦
          (mixedChartLift L U V Z (0 : Fin 2).castSucc).formalMean i ((L).chart i) u t y -
            continuum y) z k (L).δ left) ∧
        Nonempty (QuarticComponentJet (fun y ↦ continuum y -
          quarticPacketComponent ((L).chart i) u t (linearStrain (I := 𝓘(ℝ,E n))
            (L).slope (L).G (finiteNormalMean Finset.univ means).field) y) z k (L).δ right)) →
      MaterialGridMeanData (q := q) j β basis site phase wave r m rates raw₀ U V Z (0 : Fin 2).castSucc := by
  classical
  intro error costs
  let value := fun (_ : «ι») (_ : X) ↦
    ((((gridGrade + 3 : ℕ) : ℝ≥0) * ((raw₀).mean 0).coefficient : ℝ≥0) : ℝ) *
      site.amplitude^(-(((raw₀).mean 0).loss:ℝ)*τ) * (L).δ^(-3/2:ℝ)
  have movement := CriticalEmbedding.Endpoint.broad_movement_of_position_and_jets (q := q)
    j β basis site phase wave r m rates raw₀ means jets width
    (fun a z _ ↦ position (((L).chart a).symm z))
  refine {
    count := count
    summands := means
    value := value
    error := fun _ _ _ ↦ error
    movement := movement.1
    remaining := ?_
    paidPosition := ?_
    paidError := ?_
    jets := jets }
  · intro i z hz k hk u t
    obtain ⟨continuum, left, right, pay, leftJet, ⟨rightJet⟩⟩ := costs i z hz k hk u t
    obtain ⟨O, read, openO, memO, readings, observed⟩ :=
      CriticalEmbedding.Endpoint.placed_right_jet_in_observer L owner rank charts means
        support germ i hz u t continuum rightJet
    exact ⟨O, read, continuum, left, right, openO, memO, (fun a _ ↦ readings a),
      pay, leftJet, observed⟩
  · intro i z hz
    have reserve := NativeGridSeedCosts.withGridNormalMeans_movement0 raw site.atlas win r m prices
    convert movement.2 reserve i z hz using 1 <;> norm_num [value]
  · intro i z hz k hk
    change (Real.sqrt site.amplitude)^2 * (((raw₀).meanError 0 : ℝ)*site.amplitude^(1+1/8:ℝ)) ≤ _
    rw [Real.sq_sqrt site.positive.le]
    have pay : site.amplitude ^ (2 + 1/8 : ℝ) =
        site.amplitude * site.amplitude ^ (1 + 1/8 : ℝ) := by
      rw [show (2 + 1/8 : ℝ) = 1 + (1 + 1/8 : ℝ) by ring,
        Real.rpow_add site.positive, Real.rpow_one]
    rw [pay]
    exact le_of_eq (mul_left_comm _ _ _)

/-- Assemble the original placed summands from the leading form read in each
cell's chart and the two observer error budgets. The record uses the same
fields for the movement, the position price and the remaining readings. -/
def _root_.CriticalEmbedding.Convergence.MaterialGridMeanData.of_broad_placed_owner_jets
    (width : site.exponent = blockExponent r + 2*(P₀).β)
    (means : Fin count → QuarticMeanField n M)
    (placed : ∀ a, NormalMeanChart S (rank a) (L).G ((L).chart (own a)) (L).slope)
    (support : ∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' (placed a).support)
    (germ : ∀ a y, y ∈ (placed a).domain →
      (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (placed a).position)
    (jets : MaterialGridMeanJets (q := q) j β basis site phase wave r m rates raw₀ (0 : Fin 2).castSucc means)
    (position : ∀ x : M, (∑ a, ‖(means a).field x‖) ≤ (((raw₀).mean 0).coefficient:ℝ) *
      site.amplitude^(-(((raw₀).mean 0).loss:ℝ)*τ) * (L).δ^(-1:ℝ))
    (ownerLead : Fin count → X → ChartForm X)
    (owner : ∀ a y, y ∈ (placed a).domain → ∀ u t : X,
      quarticPacketComponent ((L).chart (own a)) u t
        (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G (means a).field) y =
      ownerCut a y * (chartTensorField ((L).chart (own a)) (L).demand.val y u t - ownerLead a y u t))
    (U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) :
    let residual := fun (i : «ι») (y : X) ↦
      let x := ((L).chart i).symm y
      let R := fun a : Fin count ↦ ((L).chart (own a) : M → X) ∘ (((L).chart i).symm : X → M)
      let mass := fun a : Fin count ↦ if x ∈ ((L).chart (own a)).source ∧ R a y ∈ (placed a).domain then
        physicalGridMask (L).atlas (L).center (L).scale o b (own a) (idx a) x else 0
      let lead := fun a : Fin count ↦ (ownerLead a (R a y)).bilinearComp (fderiv ℝ (R a) y) (fderiv ℝ (R a) y)
      (1 - ∑ a, mass a) • chartTensorField ((L).chart i) (L).demand.val y + ∑ a, mass a • lead a
    let error := ((raw₀).meanError 0 : ℝ) * site.amplitude^(1+1/8:ℝ)
    (∀ i z, z ∈ (L).obs i → ∀ k ≤ gridGrade, ∀ u t : X,
      ∃ (continuum : X → ℝ) (left right : ℝ), left + right ≤ error * (‖u‖ * ‖t‖) ∧
        Nonempty (QuarticComponentJet (fun y ↦
          (mixedChartLift L U V Z (0 : Fin 2).castSucc).formalMean i ((L).chart i) u t y -
            continuum y) z k (L).δ left) ∧
        Nonempty (QuarticComponentJet (fun y ↦ continuum y -
          quarticPacketComponent ((L).chart i) u t (L).demand.val y + residual i y u t)
          z k (L).δ right)) →
    MaterialGridMeanData (q := q) j β basis site phase wave r m rates raw₀ U V Z (0 : Fin 2).castSucc := by
  classical
  intro residual error costs
  have same (i : «ι») : EqOn (fun y ↦ chartTensorField ((L).chart i) (L).demand.val y -
      chartTensorField ((L).chart i) (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G
        (finiteNormalMean Finset.univ means).field) y) (residual i) ((L).chart i).target :=
    CriticalEmbedding.Endpoint.broad_material_target_sub_placed_owner_eqOn L o b own idx rank placed
      ownerLead means support owner i
  apply MaterialGridMeanData.of_broad_placed_jets (q := q) (j := j) (β := β) (basis := basis)
    (site := site) (phase := phase) (wave := wave) (r := r) (m := m) (rates := rates)
    (raw := raw) (prices := prices) (count := count) (rank := rank) width means own placed support germ
    jets position U V Z
  intro i z hz k hk u t
  obtain ⟨continuum, left, right, pay, leftJet, ⟨rightJet⟩⟩ := costs i z hz k hk u t
  refine ⟨continuum, left, right, pay, leftJet, ?_⟩
  let W := rightJet.window ∩ ((L).chart i).target
  have openW : IsOpen W := rightJet.isOpen.inter ((L).chart i).open_target
  have memW : z ∈ W := ⟨rightJet.mem,
    nativeOuterCutoff_support_in_chart ((L).atlas.supportCutoff i) ((L).center i) (L).scale hz⟩
  let strain := fun y ↦ quarticPacketComponent ((L).chart i) u t
    (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G (finiteNormalMean Finset.univ means).field) y
  have concord : EqOn (fun y ↦ continuum y - strain y)
      (fun y ↦ continuum y - quarticPacketComponent ((L).chart i) u t (L).demand.val y + residual i y u t) W := by
    intro y hy
    have point := congrArg (fun Q : ChartForm X ↦ Q u t) (same i hy.2)
    change quarticPacketComponent ((L).chart i) u t (L).demand.val y - strain y = residual i y u t at point
    change continuum y - strain y = continuum y - quarticPacketComponent ((L).chart i) u t (L).demand.val y + residual i y u t
    rw [← point]
    ring
  change Nonempty (QuarticComponentJet (fun y ↦ continuum y - strain y) z k (L).δ right)
  refine ⟨⟨W, openW, memW, ?_, ?_⟩⟩
  · exact (rightJet.reg.mono (show W ⊆ rightJet.window from Set.inter_subset_left)).congr_of_mem
      (fun _ hy ↦ concord hy) memW
  · rw [concord.iteratedFDerivWithin (𝕜 := ℝ) k memW]
    exact rightJet.restrict_bound openW memW

include enough in
/-- Choose the placed row means before the three physical weights. The formal mean of
those weights and the actual strain of the chosen fields are read on the same observer. -/
theorem _root_.CriticalEmbedding.Convergence.MaterialGridMeanData.exists_broad_physicalGrid_rowPart
    (width : site.exponent = blockExponent r+2*(P₀).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (w : Fin count → X → StrongDual ℝ S) (hw : ∀ a, ContDiffOn ℝ ∞ (w a) («D» a).domain)
    (off : ∀ a z, z ∈ («D» a).domain → z ∉ («D» a).support → ownerCut a z = 0)
    (upper A B : Fin count → ℝ) (row : (a : Fin count) → Fin (rank a) → ℝ)
    (guards : ∀ a z, z ∈ sampleSet a → normalRowEntryMap (L).slope (gridFc a) (gridCols a) z ∈
      FirstJetClass.firstJets (upper a) (prices 0).reserve)
    (rows : ∀ a t, WeightedJetBound (J+1) v (sampleSet a)
      (normalizedNormalShapeRow (L).slope (gridFc a) (gridCols a t)) (row a t))
    (columns : ∀ a, JetBudget (J+1) v («D» a).domain (sampleSet a) («D» a).frame (prices 0).frame)
    (source : ∀ a, WeightedJetBound (J+1) v (sampleSet a) (w a) (A a))
    (projection : ∀ a, WeightedJetBound (J+1) v (sampleSet a)
      (fun z ↦ metricKernelProjection ((«D» a).metric z) ((«D» a).row z)) (B a))
    (rowCap : ∀ a, ∑ t,row a t ≤ (prices 0).rows)
    (stress : ∀ a, ‖normalMeanStressReader («D» a).stress‖ ≤ (prices 0).stress)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ (prices 0).components)
    (primitive : ∀ a, A a+2^(J+1)*A a*B a ≤
      ((prices 0).unit:ℝ)*site.amplitude^(-((prices 0).loss:ℝ)*τ)*(L).δ^(-1:ℝ)) :
    let charts := fun a : Fin count ↦ physicalGridNormalMean L o b (own a) (idx a) («D» a)
      (w a) (hw a) (mask a).smooth (off a)
    let ownerRead := fun (a : Fin count) (u t y : X) ↦
      let ξ := («D» a).stress.symm (symmetricSquareProduct X u t);
      -(ownerCut a y*(w a y ξ-w a y (metricKernelProjection ((«D» a).metric y) ((«D» a).row y) ξ)))
    let error := ((raw₀).meanError 0 : ℝ) * site.amplitude^(1+1/8:ℝ)
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' sampleSet a ∧
        (∀ y ∈ («D» a).domain, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (charts a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) («D» a).domain (ownerRead a) ∧
        ∀ y ∈ («D» a).domain, ∀ u t : X, quarticPacketComponent ((L).chart (own a)) u t
          (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G (means a).field) y = ownerRead a u t y) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates raw₀ (0 : Fin 2).castSucc means ∧
      (∀ x : M, (∑ a, ‖(means a).field x‖) ≤ (((raw₀).mean 0).coefficient:ℝ)*site.amplitude^(-(((raw₀).mean 0).loss:ℝ)*τ)*(L).δ^(-1:ℝ)) ∧
      ∀ U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M,
        (∀ i z, z ∈ (L).obs i → ∀ k ≤ gridGrade, ∀ u t : X,
          ∃ (continuum : X → ℝ) (left right : ℝ), left + right ≤ error * (‖u‖ * ‖t‖) ∧
            Nonempty (QuarticComponentJet (fun y ↦
              (mixedChartLift L U V Z (0 : Fin 2).castSucc).formalMean i ((L).chart i) u t y -
                continuum y) z k (L).δ left) ∧
            Nonempty (QuarticComponentJet (fun y ↦ continuum y -
              quarticPacketComponent ((L).chart i) u t (linearStrain (I := 𝓘(ℝ,E n))
                (L).slope (L).G (finiteNormalMean Finset.univ means).field) y) z k (L).δ right)) →
        ∃ record : MaterialGridMeanData (q := q) j β basis site phase wave r m rates raw₀ U V Z
          (0 : Fin 2).castSucc, record.count = count ∧ HEq record.summands means := by
  classical
  intro charts ownerRead error
  have expo : (1 - 3 * (((0 : Fin 2).val+1 : ℕ) : ℝ)) / 2 = (-1 : ℝ) := by norm_num
  obtain ⟨means, placed, jets, position⟩ := exists_placed_physicalGrid_rowPart_meanJets_with_position
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (prices := prices) (o := o) (b := b)
    (box := box) (enough := enough) (l := (0 : Fin 2)) (count := count) (slot := slot) (rank := rank)
    («D» := «D») (small := small) (fit := fit) width carry w hw off upper A B row guards rows
    columns source projection rowCap stress many (by simpa only [expo] using primitive)
  have position0 (x : M) : (∑ a, ‖(means a).field x‖) ≤ (((raw₀).mean 0).coefficient:ℝ)*site.amplitude^(-(((raw₀).mean 0).loss:ℝ)*τ)*(L).δ^(-1:ℝ) := by
    simpa only [expo] using position x
  refine ⟨means, placed, jets, position0, ?_⟩
  intro U V Z costs
  exact ⟨MaterialGridMeanData.of_broad_placed_jets (q := q) (j := j) (β := β) (basis := basis)
    (site := site) (phase := phase) (wave := wave) (r := r) (m := m) (rates := rates)
    (raw := raw) (prices := prices) (count := count) (rank := rank) width means own charts
    (fun a ↦ (placed a).1) (fun a ↦ (placed a).2.1) jets position0 U V Z costs, rfl, HEq.rfl⟩

include enough in
/-- Place the normal grid once, then price the registered quadrature errors for those
same fields. The row construction provides both the position sum and the velocity jets. -/
theorem _root_.CriticalEmbedding.Convergence.MaterialGridMeanData.exists_broad_registered_physicalGrid_rowPart
    (width : site.exponent = blockExponent r+2*(P₀).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (w : Fin count → X → StrongDual ℝ S) (hw : ∀ a, ContDiffOn ℝ ∞ (w a) («D» a).domain)
    (off : ∀ a z, z ∈ («D» a).domain → z ∉ («D» a).support → ownerCut a z = 0)
    (upper A B : Fin count → ℝ) (row : (a : Fin count) → Fin (rank a) → ℝ)
    (guards : ∀ a z, z ∈ sampleSet a → normalRowEntryMap (L).slope (gridFc a) (gridCols a) z ∈
      FirstJetClass.firstJets (upper a) (prices 0).reserve)
    (rows : ∀ a t, WeightedJetBound (J+1) v (sampleSet a)
      (normalizedNormalShapeRow (L).slope (gridFc a) (gridCols a t)) (row a t))
    (columns : ∀ a, JetBudget (J+1) v («D» a).domain (sampleSet a) («D» a).frame (prices 0).frame)
    (source : ∀ a, WeightedJetBound (J+1) v (sampleSet a) (w a) (A a))
    (projection : ∀ a, WeightedJetBound (J+1) v (sampleSet a)
      (fun z ↦ metricKernelProjection ((«D» a).metric z) ((«D» a).row z)) (B a))
    (rowCap : ∀ a, ∑ t,row a t ≤ (prices 0).rows)
    (stress : ∀ a, ‖normalMeanStressReader («D» a).stress‖ ≤ (prices 0).stress)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ (prices 0).components)
    (primitive : ∀ a, A a+2^(J+1)*A a*B a ≤
      ((prices 0).unit:ℝ)*site.amplitude^(-((prices 0).loss:ℝ)*τ)*(L).δ^(-1:ℝ))
    (ν : Measure Ξ) (law : Ξ → Measure Θ) (nodeX : Cell → Ξ)
    [∀ c : Cell, IsFiniteMeasure (law (nodeX c))] (moments : Cell → Θ → V₀)
    (rule : ∀ c, PositiveMomentRule (samplingProbability (law (nodeX c))) (moments c) N)
    (spatialMass : Cell → ℝ) (nonneg : ∀ c, 0 ≤ spatialMass c)
    (family : Ξ → GlobalSamplingPrimary Θ n M) (carrierWave : Cell → Fin N → ℝ) :
    let charts := fun a : Fin count ↦ physicalGridNormalMean L o b (own a) (idx a) («D» a)
      (w a) (hw a) (mask a).smooth (off a)
    let ownerRead := fun (a : Fin count) (u t y : X) ↦
      let ξ := («D» a).stress.symm (symmetricSquareProduct X u t);
      -(ownerCut a y*(w a y ξ-w a y (metricKernelProjection ((«D» a).metric y) ((«D» a).row y) ξ)))
    let space := fun c : Cell ↦ spatialMass c * (law (nodeX c)).real Set.univ
    let U : MixedPhysicalWeight (ℕ ⊕ ℕ) n M :=
      ⟨spatialPrimaryWeight rule space (fun c ↦ family (nodeX c)) carrierWave, sampledPrimaryLabel⟩
    let integrated := fun (i : «ι») (y : X) ↦ ∫ p, ∫ θ,
      (family p).chartMean ((L).chart i) θ y ∂(law p) ∂ν
    let sampled := fun (i : «ι») (y : X) ↦ ∑ c, space c •
      (∑ h, (rule c).weight h • (family (nodeX c)).chartMean ((L).chart i) ((rule c).node h) y)
    let error := ((raw₀).meanError 0 : ℝ) * site.amplitude^(1+1/8:ℝ)
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' sampleSet a ∧
        (∀ y ∈ («D» a).domain, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (charts a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) («D» a).domain (ownerRead a) ∧
        ∀ y ∈ («D» a).domain, ∀ u t : X, quarticPacketComponent ((L).chart (own a)) u t
          (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G (means a).field) y = ownerRead a u t y) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates raw₀ (0 : Fin 2).castSucc means ∧
      (∀ x : M, (∑ a, ‖(means a).field x‖) ≤ (((raw₀).mean 0).coefficient:ℝ)*site.amplitude^(-(((raw₀).mean 0).loss:ℝ)*τ)*(L).δ^(-1:ℝ)) ∧
      ((∀ i z, z ∈ (L).obs i → ∀ k ≤ gridGrade, ∀ u t : X,
        ∃ left right : ℝ, left + right ≤ error * (‖u‖ * ‖t‖) ∧
          Nonempty (QuarticComponentJet (fun y ↦ integrated i y u t - sampled i y u t) z k (L).δ left) ∧
          Nonempty (QuarticComponentJet (fun y ↦
            (quarticPacketComponent ((L).chart i) u t (L).demand.val y -
              quarticPacketComponent ((L).chart i) u t (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G
                (finiteNormalMean Finset.univ means).field) y) - integrated i y u t) z k (L).δ right)) →
        ∃ record : MaterialGridMeanData (q := q) j β basis site phase wave r m rates raw₀ U U U
          (0 : Fin 2).castSucc, record.count = count ∧ HEq record.summands means) := by
  classical
  intro charts ownerRead space U integrated sampled error
  obtain ⟨means, placed, jets, position, assemble⟩ :=
    MaterialGridMeanData.exists_broad_physicalGrid_rowPart (q := q) (j := j) (β := β)
      (basis := basis) (site := site) (phase := phase) (wave := wave) (r := r) (m := m)
      (rates := rates) (raw := raw) (prices := prices) (o := o) (b := b) (box := box)
      (enough := enough) (count := count) (slot := slot) (rank := rank) («D» := «D»)
      (small := small) (fit := fit) width carry w hw off upper A B row guards rows columns
      source projection rowCap stress many primitive
  refine ⟨means, placed, jets, position, ?_⟩
  intro costs
  apply assemble U U U
  intro i z hz k hk u t
  obtain ⟨left, right, pay, leftJet, ⟨rightJet⟩⟩ := costs i z hz k hk u t
  let target := fun y ↦ quarticPacketComponent ((L).chart i) u t (L).demand.val y
  let strain := fun y ↦ quarticPacketComponent ((L).chart i) u t
    (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G (finiteNormalMean Finset.univ means).field) y
  let continuum := fun y ↦ target y - integrated i y u t
  have formal (y : X) :
      (mixedChartLift L U U U (0 : Fin 2).castSucc).formalMean i ((L).chart i) u t y =
        target y - sampled i y u t :=
    congrArg (fun x : ℝ ↦ target y - x)
      (spatialPrimary_registered_zero rule space (fun c ↦ mul_nonneg (nonneg c) ENNReal.toReal_nonneg)
        (fun c ↦ family (nodeX c)) carrierWave ((L).phase i) ((L).wavelength i) ((L).chart i) y u t)
  have leftEq : (fun y ↦
      (mixedChartLift L U U U (0 : Fin 2).castSucc).formalMean i ((L).chart i) u t y - continuum y) =
      (fun y ↦ integrated i y u t - sampled i y u t) := by
    funext y
    rw [formal y]
    dsimp only [continuum]
    ring
  have rightEq : (fun y ↦ continuum y - strain y) =
      (fun y ↦ (target y - strain y) - integrated i y u t) := by
    funext y
    dsimp only [continuum]
    ring
  have jet : QuarticComponentJet (fun y ↦ continuum y - strain y) z k (L).δ right := by
    rw [rightEq]
    exact rightJet
  exact ⟨continuum, left, right, pay, leftEq.symm ▸ leftJet, ⟨jet⟩⟩

section MenuPlacedGrid

open IsManifold

variable (sourceMenu : AtlasSourceMetricMenu site.atlas S)
  (α : Fin 2 → Pos) (Czero R₀ F₀ E₀ sourceUnit sourceLoss : Fin 2 → ℝ≥0) (components : Fin 2 → ℕ)
local notation "terminalPrices" => PhysicalNormalMeanPrices.of_menuSourceRows j r m sourceMenu.1
  α Czero R₀ F₀ E₀ sourceUnit sourceLoss components
local notation "purchasedCosts" => raw.withGridNormalMeans site.atlas win r m terminalPrices
local notation "purchasedParameters" => pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas win r m rates purchasedCosts
local notation "purchasedLossScale" => ((purchasedParameters).β+(purchasedParameters).η)
local notation "terminalFloor" => ((α 0 : ℝ)/4)
local notation "terminalInverse" => (physicalShapeRieszPrice j/terminalFloor)
local notation "sourceTariff" => ((sourceUnit 0 : ℝ)*site.amplitude^(-(sourceLoss 0:ℝ)*purchasedLossScale))

include enough in
private theorem prepaid_menu_placed_owner_rows
    (width : site.exponent = blockExponent r+2*(purchasedParameters).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target) (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] E (criticalDim n))
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ) (smallDelta : ∀ a, Δ a ≤ 1)
    (terminal : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
        (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ 0) terminalInverse (F₀ 0) (E₀ 0) ∧
      (∀ t : Fin (rank a), ∀ z ∈ cellSet a,
        ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ Czero 0) ∧
      ∀ z ∈ cellSet a, ∀ t : E (rank a), terminalFloor*‖t‖ ≤
        ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ components 0) :
    let charts := fun a : Fin count ↦ (physicalSourceRowMenuMeanChart L o b (own a) (idx a)
      sourceMenu j (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (terminal a).1).1
    ∀ (w : Fin count → X → StrongDual ℝ S) (smooth : ∀ a, ContDiffOn ℝ ∞ (w a) (Ω a)),
    (∀ a, WeightedJetBound (J+1) v (cellSet a) (w a) (sourceTariff * (L).δ^(-1:ℝ))) →
    ∀ ownerLead : Fin count → X → ChartForm X,
    let rawRead := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y * (w a y ξ - w a y (metricKernelProjection
        (sourceMenu.1.metric (own a) ((L).center (own a) + ((L).scale:ℝ) • y))
        (physicalMaterialShapeRow j (L).slope (gridFc a) (frame a) (strength a) y) ξ)))
    ∀ read : Fin count → X → X → X → ℝ, (∀ a, rawRead a = read a) →
    (∀ a y, y ∈ Ω a → ∀ u t : X, read a u t y =
      ownerCut a y * (chartTensorField ((L).chart (own a)) (L).demand.val y u t - ownerLead a y u t)) →
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (smooth a) (cuts a).smooth (outside a)
    let residual := fun (i : «ι») (y : X) ↦
      let x := ((L).chart i).symm y
      let R := fun a : Fin count ↦ ((L).chart (own a) : M → X) ∘ (((L).chart i).symm : X → M)
      let mass := fun a : Fin count ↦ if x ∈ ((L).chart (own a)).source ∧ R a y ∈ (charts a).domain then
        physicalGridMask (L).atlas (L).center (L).scale o b (own a) (idx a) x else 0
      let lead := fun a : Fin count ↦ (ownerLead a (R a y)).bilinearComp
          (fderiv ℝ (R a) y) (fderiv ℝ (R a) y)
      (1 - ∑ a, mass a) • chartTensorField ((L).chart i) (L).demand.val y + ∑ a, mass a • lead a
    let error := ((purchasedCosts).meanError 0 : ℝ) * site.amplitude^(1+1/8:ℝ)
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a)) ∧
      (∀ i, EqOn (fun y ↦ chartTensorField ((L).chart i) (L).demand.val y -
          chartTensorField ((L).chart i) (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G
            (finiteNormalMean Finset.univ means).field) y) (residual i) ((L).chart i).target) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates purchasedCosts (0 : Fin 2).castSucc means ∧
      (∀ x : M, (∑ a, ‖(means a).field x‖) ≤ (((purchasedCosts).mean 0).coefficient:ℝ) *
        site.amplitude^(-(((purchasedCosts).mean 0).loss:ℝ)*purchasedLossScale) * (L).δ^(-1:ℝ)) ∧
      ∀ U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M,
        (∀ i z, z ∈ (L).obs i → ∀ k ≤ gridGrade, ∀ u t : X,
          ∃ (continuum : X → ℝ) (left right : ℝ), left + right ≤ error * (‖u‖ * ‖t‖) ∧
            Nonempty (QuarticComponentJet (fun y ↦
              (mixedChartLift L U V Z (0 : Fin 2).castSucc).formalMean i ((L).chart i) u t y -
                continuum y) z k (L).δ left) ∧
            Nonempty (QuarticComponentJet (fun y ↦ continuum y -
                quarticPacketComponent ((L).chart i) u t (L).demand.val y + residual i y u t)
              z k (L).δ right)) →
        ∃ record : MaterialGridMeanData (q := q) j β basis site phase wave r m rates purchasedCosts U V Z
          (0 : Fin 2).castSucc, record.count = count ∧ HEq record.summands means := by
  classical
  intro charts w smooth price ownerLead rawRead read readEq ownerEq cuts outside C residual error
  have expo : (1 - 3 * (((0 : Fin 2).val+1 : ℕ) : ℝ)) / 2 = (-1 : ℝ) := by norm_num
  obtain ⟨means, placed, jets, rawPosition⟩ := exists_placed_prepaid_menuSourceRow_meanJets_on_samples
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (o := o) (b := b) (box := box) (enough := enough)
    (l := (0 : Fin 2)) (count := count) (slot := slot) (rank := rank) (small := small) (fit := fit)
    (sourceMenu := sourceMenu) (α := α) (Czero := Czero) (R₀ := R₀)
    (F₀ := F₀) (E₀ := E₀) (sourceUnit := sourceUnit) (sourceLoss := sourceLoss) (components := components)
    width carry Ω openDomain inside buffered frame strength Δ cG G₀
    (fun a ↦ (terminal a).1) smallDelta w smooth
    (fun a t z hz ↦ (terminal a).2.1 t z hz) (fun a ↦ (terminal a).2.2)
    (fun a ↦ by simpa only [expo] using price a) many
  have owner (a : Fin count) (y : X) (hy : y ∈ Ω a) (u t : X) :
      quarticPacketComponent ((L).chart (own a)) u t
        (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G (means a).field) y = read a u t y :=
    ((placed a).2.2.2 y hy u t).trans (congrFun (congrFun (congrFun (readEq a) u) t) y)
  have ownerLeading (a : Fin count) (y : X) (hy : y ∈ Ω a) (u t : X) :
      quarticPacketComponent ((L).chart (own a)) u t
        (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G (means a).field) y =
        ownerCut a y * (chartTensorField ((L).chart (own a)) (L).demand.val y u t - ownerLead a y u t) :=
    (owner a y hy u t).trans (ownerEq a y hy u t)
  have same (i : «ι») : EqOn (fun y ↦ chartTensorField ((L).chart i) (L).demand.val y -
      chartTensorField ((L).chart i) (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G
        (finiteNormalMean Finset.univ means).field) y) (residual i) ((L).chart i).target :=
    CriticalEmbedding.Endpoint.broad_material_target_sub_placed_owner_eqOn L o b own idx rank charts
      ownerLead means (fun a ↦ (placed a).1) ownerLeading i
  have position (x : M) : (∑ a, ‖(means a).field x‖) ≤ (((purchasedCosts).mean 0).coefficient:ℝ) *
      site.amplitude^(-(((purchasedCosts).mean 0).loss:ℝ)*purchasedLossScale) * (L).δ^(-1:ℝ) := by
    simpa only [expo] using rawPosition x
  refine ⟨means, ?_, same, jets, position, ?_⟩
  · intro a
    refine ⟨(placed a).1, (placed a).2.1, ?_⟩
    rw [← readEq a]
    exact (placed a).2.2.1
  · intro U V Z costs
    have support (a : Fin count) : tsupport (means a).field ⊆ ((L).chart (own a)).symm '' (C a).support :=
      (placed a).1.trans (Set.image_mono (by
        change cellSet a ⊆ cellSet a ∩ cellSet a
        exact fun _ hx ↦ ⟨hx, hx⟩))
    exact ⟨MaterialGridMeanData.of_broad_placed_owner_jets (q := q) (j := j) (β := β) (basis := basis)
      (site := site) (phase := phase) (wave := wave) (r := r) (m := m) (rates := rates)
      (raw := raw) (prices := terminalPrices) (o := o) (b := b) (box := box) (count := count)
      (slot := slot) (rank := rank) width means C support (fun a ↦ (placed a).2.1) jets position
      ownerLead ownerLeading U V Z costs, rfl, HEq.rfl⟩

include enough in
private theorem prepaid_menu_material_rowPart
    (width : site.exponent = blockExponent r+2*(purchasedParameters).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target) (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] E (criticalDim n))
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ) (smallDelta : ∀ a, Δ a ≤ 1)
    (terminal : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
        (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ 0) terminalInverse (F₀ 0) (E₀ 0) ∧
      (∀ t : Fin (rank a), ∀ z ∈ cellSet a,
        ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ Czero 0) ∧
      ∀ z ∈ Ω a, ∀ t : E (rank a), terminalFloor*‖t‖ ≤
        ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ components 0)
    (Angles : Fin count → Type*) [∀ a, MeasurableSpace (Angles a)] :
    let charts := fun a : Fin count ↦ (physicalSourceRowMenuMeanChart L o b (own a) (idx a)
      sourceMenu j (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (terminal a).1).1
    ∀ (cover : ∀ a (z : (charts a).domain), PhysicalMeanCover (charts a) z.1 z.2 (Angles a))
      (table : ∀ a, MaterialPrimaryTable (cover a)) (scalar : ℝ),
    let w := fun a ↦ (charts a).materialMeanDifference (cover a) (table a) (L).demand scalar 0
    ∀ (paid : ∀ a, ForcingJet (J+1) v (Ω a) (Ω a ∩ (L).obs (own a)) (w a) sourceTariff),
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (paid a).smooth (cuts a).smooth (outside a)
    let read := fun (a : Fin count) (u t y : X) ↦
      -(ownerCut a y * w a y (j.symm (symmetricSquareProduct X u t)))
    let residual := fun (i : «ι») (y : X) ↦
      let x := ((L).chart i).symm y
      let R := fun a : Fin count ↦ ((L).chart (own a) : M → X) ∘ (((L).chart i).symm : X → M)
      let mass := fun a : Fin count ↦ if x ∈ ((L).chart (own a)).source ∧ R a y ∈ (charts a).domain then
        physicalGridMask (L).atlas (L).center (L).scale o b (own a) (idx a) x else 0
      let lead := fun a : Fin count ↦ (normalMeanStressForm (charts a).stress
        ((charts a).primaryMeanLeadingOnChart (cover a) (table a) (L).demand scalar (R a y))).bilinearComp
          (fderiv ℝ (R a) y) (fderiv ℝ (R a) y)
      (1 - ∑ a, mass a) • chartTensorField ((L).chart i) (L).demand.val y + ∑ a, mass a • lead a
    let error := ((purchasedCosts).meanError 0 : ℝ) * site.amplitude^(1+1/8:ℝ)
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a)) ∧
      (∀ i, EqOn (fun y ↦ chartTensorField ((L).chart i) (L).demand.val y -
          chartTensorField ((L).chart i) (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G
            (finiteNormalMean Finset.univ means).field) y) (residual i) ((L).chart i).target) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates purchasedCosts (0 : Fin 2).castSucc means ∧
      (∀ x : M, (∑ a, ‖(means a).field x‖) ≤ (((purchasedCosts).mean 0).coefficient:ℝ) *
        site.amplitude^(-(((purchasedCosts).mean 0).loss:ℝ)*purchasedLossScale) * (L).δ^(-1:ℝ)) ∧
      ∀ U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M,
        (∀ i z, z ∈ (L).obs i → ∀ k ≤ gridGrade, ∀ u t : X,
          ∃ (continuum : X → ℝ) (left right : ℝ), left + right ≤ error * (‖u‖ * ‖t‖) ∧
            Nonempty (QuarticComponentJet (fun y ↦
              (mixedChartLift L U V Z (0 : Fin 2).castSucc).formalMean i ((L).chart i) u t y -
                continuum y) z k (L).δ left) ∧
            Nonempty (QuarticComponentJet (fun y ↦ continuum y -
                quarticPacketComponent ((L).chart i) u t (L).demand.val y + residual i y u t)
              z k (L).δ right)) →
        ∃ record : MaterialGridMeanData (q := q) j β basis site phase wave r m rates purchasedCosts U V Z
          (0 : Fin 2).castSucc, record.count = count ∧ HEq record.summands means := by
  classical
  intro charts cover table scalar w paid cuts outside C read residual error
  let unit : ℝ≥0 := ⟨sourceTariff, mul_nonneg (sourceUnit 0).property (Real.rpow_nonneg site.positive.le _)⟩
  have bill (a : Fin count) := physicalGrid_zeroMean_material_source L o b (own a) (idx a) (charts a)
    (cover a) (table a) (L).demand scalar (J+1) v unit (buffered a) (paid a)
  let ownerLead := fun (a : Fin count) (y : X) ↦ normalMeanStressForm (charts a).stress
    ((charts a).primaryMeanLeadingOnChart (cover a) (table a) (L).demand scalar y)
  refine prepaid_menu_placed_owner_rows
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (o := o) (b := b) (box := box)
    (enough := enough) (count := count) (slot := slot) (rank := rank) (small := small) (fit := fit)
    (sourceMenu := sourceMenu) (α := α) (Czero := Czero) (R₀ := R₀) (F₀ := F₀) (E₀ := E₀)
    (sourceUnit := sourceUnit) (sourceLoss := sourceLoss) (components := components)
    width carry Ω openDomain inside buffered frame strength Δ cG G₀ smallDelta
    (fun a ↦ ⟨(terminal a).1, (terminal a).2.1, fun z hz ↦ (terminal a).2.2 z (buffered a hz)⟩) many
    w (fun a ↦ (paid a).smooth) (fun a ↦ (bill a).2) ownerLead read ?_ ?_
  · intro a
    exact physicalSourceRowMenu_material_read L o b (own a) (idx a) sourceMenu j
      (Ω a) (openDomain a) (inside a) (buffered a) (frame a) (strength a)
      (terminal a).1 (cover a) (table a) (L).demand scalar 0
  · intro a y hy u t
    change -(ownerCut a y * (charts a).materialMeanDifference (cover a) (table a) (L).demand scalar 0 y
      ((charts a).stress.symm (symmetricSquareProduct X u t))) =
      ownerCut a y * (chartTensorField ((L).chart (own a)) (L).demand.val y u t -
        normalMeanStressForm (charts a).stress
          ((charts a).primaryMeanLeadingOnChart (cover a) (table a) (L).demand scalar y) u t)
    rw [← CriticalEmbedding.Endpoint.material_leading_sub_difference_slot (charts a) (cover a) (table a)
      (L).demand scalar y hy u t]
    ring

end MenuPlacedGrid

section PrescribedPlacedGrid

open IsManifold

variable (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
  (anchor : «ι» → M) (parent : ∀ h, (site.atlas.chart h).source ⊆ (chartAt (E n) (anchor h)).source)
  (α : Fin 2 → Pos) (Czero R₀ F₀ E₀ sourceUnit sourceLoss : Fin 2 → ℝ≥0) (components : Fin 2 → ℕ)
local notation "terminalPrices" => PhysicalNormalMeanPrices.of_prescribedSourceRows j r m site.atlas g anchor parent
  α Czero R₀ F₀ E₀ sourceUnit sourceLoss components
local notation "purchasedCosts" => raw.withGridNormalMeans site.atlas win r m terminalPrices
local notation "purchasedParameters" => pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas win r m rates purchasedCosts
local notation "purchasedLossScale" => ((purchasedParameters).β+(purchasedParameters).η)
local notation "terminalFloor" => ((α 0 : ℝ)/4)
local notation "terminalInverse" => (physicalShapeRieszPrice j/terminalFloor)
local notation "sourceTariff" => ((sourceUnit 0 : ℝ)*site.amplitude^(-(sourceLoss 0:ℝ)*purchasedLossScale))

include enough in
/-- Use the prescribed metric, the terminal row at the mean width and the original material
table to form a placed mean record. The right error is priced on the explicit observed
material tensor, including the uncovered target. -/
theorem _root_.CriticalEmbedding.Convergence.MaterialGridMeanData.exists_prepaid_prescribed_material_rowPart
    (width : site.exponent = blockExponent r+2*(purchasedParameters).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target) (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] E (criticalDim n))
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ) (smallDelta : ∀ a, Δ a ≤ 1)
    (terminal : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
        (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ 0) terminalInverse (F₀ 0) (E₀ 0) ∧
      (∀ t : Fin (rank a), ∀ z ∈ cellSet a,
        ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ Czero 0) ∧
      ∀ z ∈ Ω a, ∀ t : E (rank a), terminalFloor*‖t‖ ≤
        ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ components 0)
    (Angles : Fin count → Type*) [∀ a, MeasurableSpace (Angles a)] :
    let charts := fun a : Fin count ↦ (physicalSourceRowPrescribedMeanChart L o b (own a) (idx a)
      g (fun _ : «ι» ↦ j) anchor parent (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (terminal a).1).1
    ∀ (cover : ∀ a (z : (charts a).domain), PhysicalMeanCover (charts a) z.1 z.2 (Angles a))
      (table : ∀ a, MaterialPrimaryTable (cover a)) (scalar : ℝ),
    let w := fun a ↦ (charts a).materialMeanDifference (cover a) (table a) (L).demand scalar 0
    ∀ (paid : ∀ a, ForcingJet (J+1) v (Ω a) (Ω a ∩ (L).obs (own a)) (w a) sourceTariff),
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (paid a).smooth (cuts a).smooth (outside a)
    let read := fun (a : Fin count) (u t y : X) ↦
      -(ownerCut a y * w a y (j.symm (symmetricSquareProduct X u t)))
    let residual := fun (i : «ι») (y : X) ↦
      let x := ((L).chart i).symm y
      let R := fun a : Fin count ↦ ((L).chart (own a) : M → X) ∘ (((L).chart i).symm : X → M)
      let mass := fun a : Fin count ↦ if x ∈ ((L).chart (own a)).source ∧ R a y ∈ (charts a).domain then
        physicalGridMask (L).atlas (L).center (L).scale o b (own a) (idx a) x else 0
      let lead := fun a : Fin count ↦ (normalMeanStressForm (charts a).stress
        ((charts a).primaryMeanLeadingOnChart (cover a) (table a) (L).demand scalar (R a y))).bilinearComp
          (fderiv ℝ (R a) y) (fderiv ℝ (R a) y)
      (1 - ∑ a, mass a) • chartTensorField ((L).chart i) (L).demand.val y + ∑ a, mass a • lead a
    let error := ((purchasedCosts).meanError 0 : ℝ) * site.amplitude^(1+1/8:ℝ)
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a)) ∧
      (∀ i, EqOn (fun y ↦ chartTensorField ((L).chart i) (L).demand.val y -
          chartTensorField ((L).chart i) (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G
            (finiteNormalMean Finset.univ means).field) y) (residual i) ((L).chart i).target) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates purchasedCosts (0 : Fin 2).castSucc means ∧
      (∀ x : M, (∑ a, ‖(means a).field x‖) ≤ (((purchasedCosts).mean 0).coefficient:ℝ) *
        site.amplitude^(-(((purchasedCosts).mean 0).loss:ℝ)*purchasedLossScale) * (L).δ^(-1:ℝ)) ∧
      ∀ U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M,
        (∀ i z, z ∈ (L).obs i → ∀ k ≤ gridGrade, ∀ u t : X,
          ∃ (continuum : X → ℝ) (left right : ℝ), left + right ≤ error * (‖u‖ * ‖t‖) ∧
            Nonempty (QuarticComponentJet (fun y ↦
              (mixedChartLift L U V Z (0 : Fin 2).castSucc).formalMean i ((L).chart i) u t y -
                continuum y) z k (L).δ left) ∧
            Nonempty (QuarticComponentJet (fun y ↦ continuum y -
                quarticPacketComponent ((L).chart i) u t (L).demand.val y + residual i y u t)
              z k (L).δ right)) →
        ∃ record : MaterialGridMeanData (q := q) j β basis site phase wave r m rates purchasedCosts U V Z
          (0 : Fin 2).castSucc, record.count = count ∧ HEq record.summands means := by
  let menu := BufferedScalarAtlas.prescribedStressMetricMenu site.atlas g (fun _ : «ι» ↦ j) anchor parent
  exact CriticalEmbedding.Endpoint.prepaid_menu_material_rowPart
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (o := o) (b := b) (box := box)
    (enough := enough) (count := count) (slot := slot) (rank := rank) (small := small) (fit := fit)
    (sourceMenu := ⟨menu.1, menu.2.1, menu.2.2.1⟩) (α := α) (Czero := Czero) (R₀ := R₀)
    (F₀ := F₀) (E₀ := E₀) (sourceUnit := sourceUnit) (sourceLoss := sourceLoss) (components := components)
    width carry Ω openDomain inside buffered frame strength Δ cG G₀ smallDelta terminal many Angles

end PrescribedPlacedGrid

section ActualPlacedGrid

open IsManifold
open GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
attribute [local instance] mtjRelationsClosed mtjSquareNorm

variable (g : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _))
  (α : Fin 2 → Pos) (Czero R₀ F₀ E₀ sourceUnit sourceLoss : Fin 2 → ℝ≥0) (components : Fin 2 → ℕ)
local notation "terminalPrices" => PhysicalNormalMeanPrices.of_actualSourceRows j r m site.atlas g
  α Czero R₀ F₀ E₀ sourceUnit sourceLoss components
local notation "purchasedCosts" => raw.withGridNormalMeans site.atlas win r m terminalPrices
local notation "purchasedParameters" => pricedGridParameters (κ := ℕ ⊕ ℕ) (q := q) j β basis site.atlas win r m rates purchasedCosts
local notation "purchasedLossScale" => ((purchasedParameters).β+(purchasedParameters).η)
local notation "terminalFloor" => ((α 0 : ℝ)/4)
local notation "terminalInverse" => (physicalShapeRieszPrice j/terminalFloor)
local notation "sourceTariff" => ((sourceUnit 0 : ℝ)*site.amplitude^(-(sourceLoss 0:ℝ)*purchasedLossScale))

include enough in
/-- Price and place the material table on the original atlas. Its stress metric uses the
inverse chart differential at the sampled point. -/
theorem _root_.CriticalEmbedding.Convergence.MaterialGridMeanData.exists_prepaid_actual_material_rowPart
    (width : site.exponent = blockExponent r+2*(purchasedParameters).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target) (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] E (criticalDim n))
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ) (smallDelta : ∀ a, Δ a ≤ 1)
    (terminal : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
        (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ 0) terminalInverse (F₀ 0) (E₀ 0) ∧
      (∀ t : Fin (rank a), ∀ z ∈ cellSet a,
        ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ Czero 0) ∧
      ∀ z ∈ Ω a, ∀ t : E (rank a), terminalFloor*‖t‖ ≤
        ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ components 0)
    (Angles : Fin count → Type*) [∀ a, MeasurableSpace (Angles a)] :
    let charts := fun a : Fin count ↦ (physicalSourceRowActualMeanChart L o b (own a) (idx a)
      g (fun _ : «ι» ↦ j) (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (terminal a).1).1
    ∀ (cover : ∀ a (z : (charts a).domain), PhysicalMeanCover (charts a) z.1 z.2 (Angles a))
      (table : ∀ a, MaterialPrimaryTable (cover a)) (scalar : ℝ),
    let w := fun a ↦ (charts a).materialMeanDifference (cover a) (table a) (L).demand scalar 0
    ∀ (paid : ∀ a, ForcingJet (J+1) v (Ω a) (Ω a ∩ (L).obs (own a)) (w a) sourceTariff),
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (paid a).smooth (cuts a).smooth (outside a)
    let read := fun (a : Fin count) (u t y : X) ↦
      -(ownerCut a y * w a y (j.symm (symmetricSquareProduct X u t)))
    let residual := fun (i : «ι») (y : X) ↦
      let x := ((L).chart i).symm y
      let R := fun a : Fin count ↦ ((L).chart (own a) : M → X) ∘ (((L).chart i).symm : X → M)
      let mass := fun a : Fin count ↦ if x ∈ ((L).chart (own a)).source ∧ R a y ∈ (charts a).domain then
        physicalGridMask (L).atlas (L).center (L).scale o b (own a) (idx a) x else 0
      let lead := fun a : Fin count ↦ (normalMeanStressForm (charts a).stress
        ((charts a).primaryMeanLeadingOnChart (cover a) (table a) (L).demand scalar (R a y))).bilinearComp
          (fderiv ℝ (R a) y) (fderiv ℝ (R a) y)
      (1 - ∑ a, mass a) • chartTensorField ((L).chart i) (L).demand.val y + ∑ a, mass a • lead a
    let error := ((purchasedCosts).meanError 0 : ℝ) * site.amplitude^(1+1/8:ℝ)
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a)) ∧
      (∀ i, EqOn (fun y ↦ chartTensorField ((L).chart i) (L).demand.val y -
          chartTensorField ((L).chart i) (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G
            (finiteNormalMean Finset.univ means).field) y) (residual i) ((L).chart i).target) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates purchasedCosts (0 : Fin 2).castSucc means ∧
      (∀ x : M, (∑ a, ‖(means a).field x‖) ≤ (((purchasedCosts).mean 0).coefficient:ℝ) *
        site.amplitude^(-(((purchasedCosts).mean 0).loss:ℝ)*purchasedLossScale) * (L).δ^(-1:ℝ)) ∧
      ∀ U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M,
        (∀ i z, z ∈ (L).obs i → ∀ k ≤ gridGrade, ∀ u t : X,
          ∃ (continuum : X → ℝ) (left right : ℝ), left + right ≤ error * (‖u‖ * ‖t‖) ∧
            Nonempty (QuarticComponentJet (fun y ↦
              (mixedChartLift L U V Z (0 : Fin 2).castSucc).formalMean i ((L).chart i) u t y -
                continuum y) z k (L).δ left) ∧
            Nonempty (QuarticComponentJet (fun y ↦ continuum y -
                quarticPacketComponent ((L).chart i) u t (L).demand.val y + residual i y u t)
              z k (L).δ right)) →
        ∃ record : MaterialGridMeanData (q := q) j β basis site phase wave r m rates purchasedCosts U V Z
          (0 : Fin 2).castSucc, record.count = count ∧ HEq record.summands means := by
  let menu := BufferedScalarAtlas.actualChartStressMetricMenu site.atlas g (fun _ : «ι» ↦ j)
  exact CriticalEmbedding.Endpoint.prepaid_menu_material_rowPart
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (o := o) (b := b) (box := box)
    (enough := enough) (count := count) (slot := slot) (rank := rank) (small := small) (fit := fit)
    (sourceMenu := ⟨menu.1, menu.2.1, menu.2.2.1⟩) (α := α) (Czero := Czero) (R₀ := R₀)
    (F₀ := F₀) (E₀ := E₀) (sourceUnit := sourceUnit) (sourceLoss := sourceLoss) (components := components)
    width carry Ω openDomain inside buffered frame strength Δ cG G₀ smallDelta terminal many Angles

include enough in
private theorem prepaid_pulled_room_rowPart
    (transitionPrice : ℝ) (nonneg : 0 ≤ transitionPrice)
    (width : site.exponent = blockExponent r+2*(purchasedParameters).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target) (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] E (criticalDim n))
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ) (smallDelta : ∀ a, Δ a ≤ 1)
    (terminal : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
        (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ 0) terminalInverse (F₀ 0) (E₀ 0) ∧
      (∀ t : Fin (rank a), ∀ z ∈ cellSet a,
        ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ Czero 0) ∧
      ∀ z ∈ cellSet a, ∀ t : E (rank a), terminalFloor*‖t‖ ≤
        ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ components 0)
    (roomOwner : Fin count → «ι»)
    (roomD : ∀ a, NormalMeanChart S (rank a) (L).G ((L).chart (roomOwner a)) (L).slope)
    (roomStress : ∀ a, (roomD a).stress = j)
    (Angles : Fin count → Type*) [∀ a, MeasurableSpace (Angles a)]
    (cover : ∀ a (z : (roomD a).domain), PhysicalMeanCover (roomD a) z.1 z.2 (Angles a))
    (table : ∀ a, MaterialPrimaryTable (cover a)) (scalar : ℝ) :
    let charts := fun a : Fin count ↦ (physicalSourceRowActualMeanChart L o b (own a) (idx a)
      g (fun _ : «ι» ↦ j) (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (terminal a).1).1
    let back := fun a : Fin count ↦ ((L).chart (roomOwner a) : M → X) ∘ (((L).chart (own a)).symm : X → M)
    let jac := fun (a : Fin count) (y : X) ↦ fderiv ℝ (back a) y
    let transfer := fun (a : Fin count) (y : X) ↦
      (roomD a).stress.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((symmetricSquareMapL (jac a y)).comp (charts a).stress.toContinuousLinearEquiv.toContinuousLinearMap)
    (∀ a y, y ∈ Ω a → ((L).chart (own a)).symm y ∈ ((L).chart (roomOwner a)).source ∧
      back a y ∈ (roomD a).domain) →
    (∀ a y, y ∈ cellSet a → back a y ∈ (L).obs (roomOwner a)) →
    (∀ a y, y ∈ cellSet a → ∀ k, 1 ≤ k → k ≤ (J+1)+1 →
      ‖iteratedFDeriv ℝ k (back a) y‖ ≤ transitionPrice^k) →
    (∀ a y, y ∈ cellSet a → (charts a).row y = ((roomD a).row (back a y)).comp (transfer a y)) →
    let H := fun a ↦ (roomD a).materialMeanDifference (cover a) (table a) (L).demand scalar 0
    ∀ roomUnit : ℝ,
    ((site.amplitude ≤ (CriticalEmbedding.Endpoint.exists_zeroMean_pullback_source_entry j j
          r (J+1) transitionPrice nonneg).choose ∧ roomUnit ≤ sourceTariff) ∨
      (∃ positiveTariff : 0 < (sourceUnit 0 : ℝ), site.amplitude ≤
        (CriticalEmbedding.Endpoint.exists_zeroMean_pullback_source_entry_of_tariff j j r (J+1)
          transitionPrice nonneg roomUnit (sourceUnit 0) positiveTariff).choose)) →
    (∀ a, ForcingJet (J+1) v (roomD a).domain ((roomD a).domain ∩ (L).obs (roomOwner a)) (H a) roomUnit) →
    let w := fun (a : Fin count) (y : X) ↦ integerFeedbackStressRead (charts a).stress
      ((normalMeanStressForm (roomD a).stress (H a (back a y))).bilinearComp (jac a y) (jac a y))
    let ownerLead := fun (a : Fin count) (y : X) ↦
      (normalMeanStressForm (roomD a).stress
        ((roomD a).primaryMeanLeadingOnChart (cover a) (table a) (L).demand scalar (back a y))).bilinearComp
          (jac a y) (jac a y)
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y * (w a y ξ - w a y (metricKernelProjection
        ((charts a).metric y)
        ((charts a).row y) ξ)))
    ∃ charged : ∀ a, ForcingJet (J+1) v (Ω a) (cellSet a) (w a) (sourceTariff * (L).δ^(-1:ℝ)),
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (charged a).smooth (cuts a).smooth (outside a)
    let residual := fun (i : «ι») (y : X) ↦
      let x := ((L).chart i).symm y
      let R := fun a : Fin count ↦ ((L).chart (own a) : M → X) ∘ (((L).chart i).symm : X → M)
      let mass := fun a : Fin count ↦ if x ∈ ((L).chart (own a)).source ∧ R a y ∈ (charts a).domain then
        physicalGridMask (L).atlas (L).center (L).scale o b (own a) (idx a) x else 0
      let lead := fun a : Fin count ↦ (ownerLead a (R a y)).bilinearComp
          (fderiv ℝ (R a) y) (fderiv ℝ (R a) y)
      (1 - ∑ a, mass a) • chartTensorField ((L).chart i) (L).demand.val y + ∑ a, mass a • lead a
    let error := ((purchasedCosts).meanError 0 : ℝ) * site.amplitude^(1+1/8:ℝ)
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a)) ∧
      (∀ i, EqOn (fun y ↦ chartTensorField ((L).chart i) (L).demand.val y -
          chartTensorField ((L).chart i) (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G
            (finiteNormalMean Finset.univ means).field) y) (residual i) ((L).chart i).target) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates purchasedCosts (0 : Fin 2).castSucc means ∧
      (∀ x : M, (∑ a, ‖(means a).field x‖) ≤ (((purchasedCosts).mean 0).coefficient:ℝ) *
        site.amplitude^(-(((purchasedCosts).mean 0).loss:ℝ)*purchasedLossScale) * (L).δ^(-1:ℝ)) ∧
      ∀ U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M,
        (∀ i z, z ∈ (L).obs i → ∀ k ≤ gridGrade, ∀ u t : X,
          ∃ (continuum : X → ℝ) (left right : ℝ), left + right ≤ error * (‖u‖ * ‖t‖) ∧
            Nonempty (QuarticComponentJet (fun y ↦
              (mixedChartLift L U V Z (0 : Fin 2).castSucc).formalMean i ((L).chart i) u t y -
                continuum y) z k (L).δ left) ∧
            Nonempty (QuarticComponentJet (fun y ↦ continuum y -
                quarticPacketComponent ((L).chart i) u t (L).demand.val y + residual i y u t)
              z k (L).δ right)) →
        ∃ record : MaterialGridMeanData (q := q) j β basis site phase wave r m rates purchasedCosts U V Z
          (0 : Fin 2).castSucc, record.count = count ∧ HEq record.summands means := by
  classical
  intro charts back jac transfer overlap observed derivatives rows H roomUnit funding roomPaid w ownerLead read
  obtain ⟨readUnit, fitsBook, charge⟩ : ∃ readUnit : ℝ, readUnit ≤ sourceTariff ∧
      ∀ (U K O Z : Set X), IsOpen U → IsOpen O → Z ⊆ O →
      ∀ (f : X → X), ContDiffOn ℝ ∞ f O → MapsTo f O U → MapsTo f Z K →
      (∀ z ∈ Z, ∀ k, 1 ≤ k → k ≤ (J+1)+1 → ‖iteratedFDeriv ℝ k f z‖ ≤ transitionPrice^k) →
      ∀ H₀ : X → StrongDual ℝ S, ForcingJet (J+1) v U K H₀ roomUnit →
        let source := fun y ↦ integerFeedbackStressRead j
          ((normalMeanStressForm j (H₀ (f y))).bilinearComp (fderiv ℝ f y) (fderiv ℝ f y))
        ContDiffOn ℝ ∞ source O ∧
          WeightedJetBound (J+1) v Z source (readUnit * (site.amplitude^(blockExponent r+2*(purchasedParameters).β))⁻¹) := by
    rcases funding with ⟨entry, roomFits⟩ | ⟨positiveTariff, entry⟩
    · let early := CriticalEmbedding.Endpoint.exists_zeroMean_pullback_source_entry j j
        r (J+1) transitionPrice nonneg
      refine ⟨sourceTariff, le_rfl, ?_⟩
      intro U K O Z openU openO insideZ f smooth maps samples derivatives H₀ paid
      exact early.choose_spec.2.2 site.amplitude (purchasedParameters).β sourceTariff
        site.positive entry (purchasedParameters).beta_pos.le v (fit.trans small)
        U K O Z openU openO insideZ f smooth maps samples derivatives H₀ (paid.increase roomFits)
    · let early := CriticalEmbedding.Endpoint.exists_zeroMean_pullback_source_entry_of_tariff j j
        r (J+1) transitionPrice nonneg roomUnit (sourceUnit 0) positiveTariff
      have lossNonpos : -(sourceLoss 0 : ℝ) * purchasedLossScale ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sourceLoss 0).property)
          (add_nonneg (purchasedParameters).beta_pos.le (purchasedParameters).eta_pos.le)
      have factor : 1 ≤ site.amplitude^(-(sourceLoss 0 : ℝ)*purchasedLossScale) := by
        simpa only [Real.rpow_zero] using
          (Real.rpow_le_rpow_of_exponent_ge site.positive (entry.trans early.choose_spec.2.1) lossNonpos)
      have fitsBook : (sourceUnit 0 : ℝ) ≤ sourceTariff := by
        exact le_mul_of_one_le_right (sourceUnit 0).property factor
      exact ⟨(sourceUnit 0 : ℝ), fitsBook, early.choose_spec.2.2 site.amplitude
        (purchasedParameters).β site.positive entry (purchasedParameters).beta_pos.le v (fit.trans small)⟩
  have maximal (i : «ι») : (L).chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have inverseWidth : (L).δ^(-1:ℝ) = (site.amplitude^(blockExponent r+2*(purchasedParameters).β))⁻¹ := by
    rw [Real.rpow_neg_one]
    change (site.amplitude^site.exponent)⁻¹ = _
    rw [width]
  have charged (a : Fin count) :
      ForcingJet (J+1) v (Ω a) (cellSet a) (w a) (sourceTariff * (L).δ^(-1:ℝ)) := by
    have smooth : ContDiffOn ℝ ∞ (back a) (Ω a) :=
      (maximalTransition_contDiffOn (maximal (roomOwner a)) (maximal (own a))).mono
        (fun y hy ↦ ⟨inside a hy, (overlap a y hy).1⟩)
    have maps : MapsTo (back a) (Ω a) (roomD a).domain := fun y hy ↦ (overlap a y hy).2
    have samples : MapsTo (back a) (cellSet a) ((roomD a).domain ∩ (L).obs (roomOwner a)) :=
      fun y hy ↦ ⟨maps (buffered a hy), observed a y hy⟩
    have gridStress : (charts a).stress = j := rfl
    have quoted := charge (roomD a).domain ((roomD a).domain ∩ (L).obs (roomOwner a))
      (Ω a) (cellSet a) (roomD a).openDomain (openDomain a) (buffered a) (back a) smooth maps samples
      (derivatives a) (H a) (roomPaid a)
    have receipt : ContDiffOn ℝ ∞ (w a) (Ω a) ∧
        WeightedJetBound (J+1) v (cellSet a) (w a) (readUnit * (L).δ^(-1:ℝ)) := by
      simpa only [w, jac, gridStress, roomStress a, inverseWidth] using quoted
    have paid : ForcingJet (J+1) v (Ω a) (cellSet a) (w a) (readUnit * (L).δ^(-1:ℝ)) :=
      ⟨receipt.1, receipt.1.of_le (by simp), receipt.2.1, receipt.2.2⟩
    exact paid.increase (mul_le_mul_of_nonneg_right fitsBook
      (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _))
  refine ⟨charged, ?_⟩
  let menu := BufferedScalarAtlas.actualChartStressMetricMenu site.atlas g (fun _ : «ι» ↦ j)
  refine CriticalEmbedding.Endpoint.prepaid_menu_placed_owner_rows
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (o := o) (b := b) (box := box)
    (enough := enough) (count := count) (slot := slot) (rank := rank) (small := small) (fit := fit)
    (sourceMenu := ⟨menu.1, menu.2.1, menu.2.2.1⟩) (α := α) (Czero := Czero) (R₀ := R₀) (F₀ := F₀) (E₀ := E₀)
    (sourceUnit := sourceUnit) (sourceLoss := sourceLoss) (components := components)
    width carry Ω openDomain inside buffered frame strength Δ cG G₀ smallDelta terminal many
    w (fun a ↦ (charged a).smooth) (fun a ↦ ⟨(charged a).budget.2.1, (charged a).budget.2.2⟩)
    ownerLead read (fun _ ↦ rfl) ?_
  intro a y hy u t
  refine (roomD a).material_pullback_owner_strain (charts a) (cover a) (table a) (L).demand scalar
    (maximal (roomOwner a)) (maximal (own a)) y hy (ownerCut a y) ?_ u t
  intro live
  have cell : y ∈ cellSet a := by
    by_contra outside
    exact live ((physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hy) outside).eq_of_nhds)
  refine ⟨(overlap a y hy).1, (overlap a y hy).2, ?_⟩
  exact rows a y cell

include enough in
/-- On each occupied cell use its elected room's original material table and forcing quote.
The amplitude entry depends only on the fixed stress reader and transition price.
The two transported tensor slots determine the read of the single placed family. -/
theorem _root_.CriticalEmbedding.Convergence.MaterialGridMeanData.exists_prepaid_pulled_room_rowPart
    (transitionPrice : ℝ) (nonneg : 0 ≤ transitionPrice)
    (entry : site.amplitude ≤ (CriticalEmbedding.Endpoint.exists_zeroMean_pullback_source_entry j j
      r (J+1) transitionPrice nonneg).choose)
    (width : site.exponent = blockExponent r+2*(purchasedParameters).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target) (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] E (criticalDim n))
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ) (smallDelta : ∀ a, Δ a ≤ 1)
    (terminal : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
        (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ 0) terminalInverse (F₀ 0) (E₀ 0) ∧
      (∀ t : Fin (rank a), ∀ z ∈ cellSet a,
        ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ Czero 0) ∧
      ∀ z ∈ Ω a, ∀ t : E (rank a), terminalFloor*‖t‖ ≤
        ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ components 0)
    (roomOwner : Fin count → «ι»)
    (roomD : ∀ a, NormalMeanChart S (rank a) (L).G ((L).chart (roomOwner a)) (L).slope)
    (roomStress : ∀ a, (roomD a).stress = j)
    (Angles : Fin count → Type*) [∀ a, MeasurableSpace (Angles a)]
    (cover : ∀ a (z : (roomD a).domain), PhysicalMeanCover (roomD a) z.1 z.2 (Angles a))
    (table : ∀ a, MaterialPrimaryTable (cover a)) (scalar : ℝ) :
    let charts := fun a : Fin count ↦ (physicalSourceRowActualMeanChart L o b (own a) (idx a)
      g (fun _ : «ι» ↦ j) (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (terminal a).1).1
    let back := fun a : Fin count ↦ ((L).chart (roomOwner a) : M → X) ∘ (((L).chart (own a)).symm : X → M)
    let jac := fun (a : Fin count) (y : X) ↦ fderiv ℝ (back a) y
    let transfer := fun (a : Fin count) (y : X) ↦
      (roomD a).stress.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((symmetricSquareMapL (jac a y)).comp (charts a).stress.toContinuousLinearEquiv.toContinuousLinearMap)
    (∀ a y, y ∈ Ω a → ((L).chart (own a)).symm y ∈ ((L).chart (roomOwner a)).source ∧
      back a y ∈ (roomD a).domain) →
    (∀ a y, y ∈ cellSet a → back a y ∈ (L).obs (roomOwner a)) →
    (∀ a y, y ∈ cellSet a → ∀ k, 1 ≤ k → k ≤ (J+1)+1 →
      ‖iteratedFDeriv ℝ k (back a) y‖ ≤ transitionPrice^k) →
    (∀ a y, y ∈ cellSet a → (charts a).row y = ((roomD a).row (back a y)).comp (transfer a y)) →
    let H := fun a ↦ (roomD a).materialMeanDifference (cover a) (table a) (L).demand scalar 0
    ∀ roomUnit : ℝ, roomUnit ≤ sourceTariff →
    (∀ a, ForcingJet (J+1) v (roomD a).domain ((roomD a).domain ∩ (L).obs (roomOwner a)) (H a) roomUnit) →
    let w := fun (a : Fin count) (y : X) ↦ integerFeedbackStressRead (charts a).stress
      ((normalMeanStressForm (roomD a).stress (H a (back a y))).bilinearComp (jac a y) (jac a y))
    let ownerLead := fun (a : Fin count) (y : X) ↦
      (normalMeanStressForm (roomD a).stress
        ((roomD a).primaryMeanLeadingOnChart (cover a) (table a) (L).demand scalar (back a y))).bilinearComp
          (jac a y) (jac a y)
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y * (w a y ξ - w a y (metricKernelProjection
        ((charts a).metric y)
        ((charts a).row y) ξ)))
    ∃ charged : ∀ a, ForcingJet (J+1) v (Ω a) (cellSet a) (w a) (sourceTariff * (L).δ^(-1:ℝ)),
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (charged a).smooth (cuts a).smooth (outside a)
    let residual := fun (i : «ι») (y : X) ↦
      let x := ((L).chart i).symm y
      let R := fun a : Fin count ↦ ((L).chart (own a) : M → X) ∘ (((L).chart i).symm : X → M)
      let mass := fun a : Fin count ↦ if x ∈ ((L).chart (own a)).source ∧ R a y ∈ (charts a).domain then
        physicalGridMask (L).atlas (L).center (L).scale o b (own a) (idx a) x else 0
      let lead := fun a : Fin count ↦ (ownerLead a (R a y)).bilinearComp
          (fderiv ℝ (R a) y) (fderiv ℝ (R a) y)
      (1 - ∑ a, mass a) • chartTensorField ((L).chart i) (L).demand.val y + ∑ a, mass a • lead a
    let error := ((purchasedCosts).meanError 0 : ℝ) * site.amplitude^(1+1/8:ℝ)
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a)) ∧
      (∀ i, EqOn (fun y ↦ chartTensorField ((L).chart i) (L).demand.val y -
          chartTensorField ((L).chart i) (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G
            (finiteNormalMean Finset.univ means).field) y) (residual i) ((L).chart i).target) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates purchasedCosts (0 : Fin 2).castSucc means ∧
      (∀ x : M, (∑ a, ‖(means a).field x‖) ≤ (((purchasedCosts).mean 0).coefficient:ℝ) *
        site.amplitude^(-(((purchasedCosts).mean 0).loss:ℝ)*purchasedLossScale) * (L).δ^(-1:ℝ)) ∧
      ∀ U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M,
        (∀ i z, z ∈ (L).obs i → ∀ k ≤ gridGrade, ∀ u t : X,
          ∃ (continuum : X → ℝ) (left right : ℝ), left + right ≤ error * (‖u‖ * ‖t‖) ∧
            Nonempty (QuarticComponentJet (fun y ↦
              (mixedChartLift L U V Z (0 : Fin 2).castSucc).formalMean i ((L).chart i) u t y -
                continuum y) z k (L).δ left) ∧
            Nonempty (QuarticComponentJet (fun y ↦ continuum y -
                quarticPacketComponent ((L).chart i) u t (L).demand.val y + residual i y u t)
              z k (L).δ right)) →
        ∃ record : MaterialGridMeanData (q := q) j β basis site phase wave r m rates purchasedCosts U V Z
          (0 : Fin 2).castSucc, record.count = count ∧ HEq record.summands means := by
  intro charts back jac transfer overlap observed derivatives rows H roomUnit roomFits
  exact CriticalEmbedding.Endpoint.prepaid_pulled_room_rowPart
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (o := o) (b := b) (box := box)
    (enough := enough) (count := count) (slot := slot) (rank := rank) (small := small) (fit := fit)
    (g := g) (α := α) (Czero := Czero) (R₀ := R₀) (F₀ := F₀) (E₀ := E₀)
    (sourceUnit := sourceUnit) (sourceLoss := sourceLoss) (components := components)
    transitionPrice nonneg width carry Ω openDomain inside buffered frame strength Δ cG G₀ smallDelta
    (fun a ↦ ⟨(terminal a).1, (terminal a).2.1, fun z hz ↦ (terminal a).2.2 z (buffered a hz)⟩) many
    roomOwner roomD roomStress Angles cover table scalar overlap observed derivatives rows
    roomUnit (Or.inl ⟨entry, roomFits⟩)

include enough in
/-- Once the elected rooms have a common quote, a small enough amplitude pays their two-slot
pullbacks at the positive tariff in the same grid book. -/
theorem _root_.CriticalEmbedding.Convergence.MaterialGridMeanData.exists_prepaid_pulled_room_rowPart_of_tariff
    (transitionPrice : ℝ) (nonneg : 0 ≤ transitionPrice)
    (roomUnit : ℝ) (positiveTariff : 0 < (sourceUnit 0 : ℝ))
    (entry : site.amplitude ≤ (CriticalEmbedding.Endpoint.exists_zeroMean_pullback_source_entry_of_tariff
      j j r (J+1) transitionPrice nonneg roomUnit (sourceUnit 0) positiveTariff).choose)
    (width : site.exponent = blockExponent r+2*(purchasedParameters).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target) (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] E (criticalDim n))
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ) (smallDelta : ∀ a, Δ a ≤ 1)
    (terminal : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
        (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ 0) terminalInverse (F₀ 0) (E₀ 0) ∧
      (∀ t : Fin (rank a), ∀ z ∈ cellSet a,
        ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ Czero 0) ∧
      ∀ z ∈ cellSet a, ∀ t : E (rank a), terminalFloor*‖t‖ ≤
        ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (many : ∀ c, (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ components 0)
    (roomOwner : Fin count → «ι»)
    (roomD : ∀ a, NormalMeanChart S (rank a) (L).G ((L).chart (roomOwner a)) (L).slope)
    (roomStress : ∀ a, (roomD a).stress = j)
    (Angles : Fin count → Type*) [∀ a, MeasurableSpace (Angles a)]
    (cover : ∀ a (z : (roomD a).domain), PhysicalMeanCover (roomD a) z.1 z.2 (Angles a))
    (table : ∀ a, MaterialPrimaryTable (cover a)) (scalar : ℝ) :
    let charts := fun a : Fin count ↦ (physicalSourceRowActualMeanChart L o b (own a) (idx a)
      g (fun _ : «ι» ↦ j) (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (terminal a).1).1
    let back := fun a : Fin count ↦ ((L).chart (roomOwner a) : M → X) ∘ (((L).chart (own a)).symm : X → M)
    let jac := fun (a : Fin count) (y : X) ↦ fderiv ℝ (back a) y
    let transfer := fun (a : Fin count) (y : X) ↦
      (roomD a).stress.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((symmetricSquareMapL (jac a y)).comp (charts a).stress.toContinuousLinearEquiv.toContinuousLinearMap)
    (∀ a y, y ∈ Ω a → ((L).chart (own a)).symm y ∈ ((L).chart (roomOwner a)).source ∧
      back a y ∈ (roomD a).domain) →
    (∀ a y, y ∈ cellSet a → back a y ∈ (L).obs (roomOwner a)) →
    (∀ a y, y ∈ cellSet a → ∀ k, 1 ≤ k → k ≤ (J+1)+1 →
      ‖iteratedFDeriv ℝ k (back a) y‖ ≤ transitionPrice^k) →
    (∀ a y, y ∈ cellSet a → (charts a).row y = ((roomD a).row (back a y)).comp (transfer a y)) →
    let H := fun a ↦ (roomD a).materialMeanDifference (cover a) (table a) (L).demand scalar 0
    (∀ a, ForcingJet (J+1) v (roomD a).domain ((roomD a).domain ∩ (L).obs (roomOwner a)) (H a) roomUnit) →
    let w := fun (a : Fin count) (y : X) ↦ integerFeedbackStressRead (charts a).stress
      ((normalMeanStressForm (roomD a).stress (H a (back a y))).bilinearComp (jac a y) (jac a y))
    let ownerLead := fun (a : Fin count) (y : X) ↦
      (normalMeanStressForm (roomD a).stress
        ((roomD a).primaryMeanLeadingOnChart (cover a) (table a) (L).demand scalar (back a y))).bilinearComp
          (jac a y) (jac a y)
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y * (w a y ξ - w a y (metricKernelProjection
        ((charts a).metric y)
        ((charts a).row y) ξ)))
    ∃ charged : ∀ a, ForcingJet (J+1) v (Ω a) (cellSet a) (w a) (sourceTariff * (L).δ^(-1:ℝ)),
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (charged a).smooth (cuts a).smooth (outside a)
    let residual := fun (i : «ι») (y : X) ↦
      let x := ((L).chart i).symm y
      let R := fun a : Fin count ↦ ((L).chart (own a) : M → X) ∘ (((L).chart i).symm : X → M)
      let mass := fun a : Fin count ↦ if x ∈ ((L).chart (own a)).source ∧ R a y ∈ (charts a).domain then
        physicalGridMask (L).atlas (L).center (L).scale o b (own a) (idx a) x else 0
      let lead := fun a : Fin count ↦ (ownerLead a (R a y)).bilinearComp
          (fderiv ℝ (R a) y) (fderiv ℝ (R a) y)
      (1 - ∑ a, mass a) • chartTensorField ((L).chart i) (L).demand.val y + ∑ a, mass a • lead a
    let error := ((purchasedCosts).meanError 0 : ℝ) * site.amplitude^(1+1/8:ℝ)
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a)) ∧
      (∀ i, EqOn (fun y ↦ chartTensorField ((L).chart i) (L).demand.val y -
          chartTensorField ((L).chart i) (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G
            (finiteNormalMean Finset.univ means).field) y) (residual i) ((L).chart i).target) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates purchasedCosts (0 : Fin 2).castSucc means ∧
      (∀ x : M, (∑ a, ‖(means a).field x‖) ≤ (((purchasedCosts).mean 0).coefficient:ℝ) *
        site.amplitude^(-(((purchasedCosts).mean 0).loss:ℝ)*purchasedLossScale) * (L).δ^(-1:ℝ)) ∧
      ∀ U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M,
        (∀ i z, z ∈ (L).obs i → ∀ k ≤ gridGrade, ∀ u t : X,
          ∃ (continuum : X → ℝ) (left right : ℝ), left + right ≤ error * (‖u‖ * ‖t‖) ∧
            Nonempty (QuarticComponentJet (fun y ↦
              (mixedChartLift L U V Z (0 : Fin 2).castSucc).formalMean i ((L).chart i) u t y -
                continuum y) z k (L).δ left) ∧
            Nonempty (QuarticComponentJet (fun y ↦ continuum y -
                quarticPacketComponent ((L).chart i) u t (L).demand.val y + residual i y u t)
              z k (L).δ right)) →
        ∃ record : MaterialGridMeanData (q := q) j β basis site phase wave r m rates purchasedCosts U V Z
          (0 : Fin 2).castSucc, record.count = count ∧ HEq record.summands means := by
  intro charts back jac transfer overlap observed derivatives rows H
  exact CriticalEmbedding.Endpoint.prepaid_pulled_room_rowPart
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (o := o) (b := b) (box := box)
    (enough := enough) (count := count) (slot := slot) (rank := rank) (small := small) (fit := fit)
    (g := g) (α := α) (Czero := Czero) (R₀ := R₀) (F₀ := F₀) (E₀ := E₀)
    (sourceUnit := sourceUnit) (sourceLoss := sourceLoss) (components := components)
    transitionPrice nonneg width carry Ω openDomain inside buffered frame strength Δ cG G₀ smallDelta
    terminal many roomOwner roomD roomStress Angles cover table scalar overlap observed derivatives rows
    roomUnit (Or.inr ⟨positiveTariff, entry⟩)

include enough in
/-- Place the signed stress reading of a single tensor on the occupied physical cuts.
Every omitted cut has zero mask. The total strain therefore agrees with the original
tensor in every observer, using only the geometry of the enumerated cuts. -/
theorem _root_.CriticalEmbedding.Convergence.MaterialGridMeanData.exists_prepaid_global_tensor_rowPart_on_occupied
    (tensorUnit : ℝ) (positiveTariff : 0 < (sourceUnit 0 : ℝ))
    (entry : site.amplitude ≤ fixedSourceThreshold (max 0 (‖integerFeedbackStressRead j‖ * tensorUnit))
      (blockExponent r) (sourceUnit 0))
    (width : site.exponent = blockExponent r+2*(purchasedParameters).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target) (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] E (criticalDim n))
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ) (smallDelta : ∀ a, Δ a ≤ 1)
    (terminal : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
        (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ 0) terminalInverse (F₀ 0) (E₀ 0) ∧
      (∀ t : Fin (rank a), ∀ z ∈ cellSet a,
        ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ Czero 0) ∧
      ∀ z ∈ cellSet a, ∀ t : E (rank a), terminalFloor*‖t‖ ≤
        ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (oneToOne : Function.Injective slot)
    (covered : ∀ c : ↥((Finset.univ : Finset «ι») ×ˢ box),
      (physicalGridSourceBody (L).atlas (L).center (L).scale o b c.val.1 c.val.2).Nonempty →
      ∃ a : Fin count, slot a = c)
    (capacity : 1 ≤ components 0)
    (T : SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M))
    (tensor : ∀ a, ForcingJet (J+1) v (Ω a) (cellSet a)
      (chartTensorField ((L).chart (own a)) T.val) tensorUnit)
    (kills : ∀ a z, z ∈ cellSet a → ∀ Q : S,
      Q ∈ (physicalMaterialShapeRow j (L).slope (gridFc a) (frame a) (strength a) z).ker →
        integerFeedbackStressRead j (chartTensorField ((L).chart (own a)) T.val z) Q = 0) :
    let charts := fun a : Fin count ↦ (physicalSourceRowActualMeanChart L o b (own a) (idx a)
      g (fun _ : «ι» ↦ j) (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (terminal a).1).1
    let w := fun a : Fin count ↦ (-(integerFeedbackStressRead j)) ∘ chartTensorField ((L).chart (own a)) T.val
    let smooth := fun a : Fin count ↦ (-(integerFeedbackStressRead j)).contDiff.comp_contDiffOn (tensor a).smooth
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y * (w a y ξ - w a y (metricKernelProjection ((charts a).metric y) ((charts a).row y) ξ)))
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (smooth a) (cuts a).smooth (outside a)
    let error := ((purchasedCosts).meanError 0 : ℝ) * site.amplitude^(1+1/8:ℝ)
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a)) ∧
      (∀ i, EqOn (chartTensorField ((L).chart i) (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G
          (finiteNormalMean Finset.univ means).field)) (chartTensorField ((L).chart i) T.val) ((L).chart i).target) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates purchasedCosts (0 : Fin 2).castSucc means ∧
      (∀ x : M, (∑ a, ‖(means a).field x‖) ≤ (((purchasedCosts).mean 0).coefficient:ℝ) *
        site.amplitude^(-(((purchasedCosts).mean 0).loss:ℝ)*purchasedLossScale) * (L).δ^(-1:ℝ)) ∧
      ∀ U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M,
        (∀ i z, z ∈ (L).obs i → ∀ k ≤ gridGrade, ∀ u t : X,
          ∃ (continuum : X → ℝ) (left right : ℝ), left + right ≤ error * (‖u‖ * ‖t‖) ∧
            Nonempty (QuarticComponentJet (fun y ↦
              (mixedChartLift L U V Z (0 : Fin 2).castSucc).formalMean i ((L).chart i) u t y -
                continuum y) z k (L).δ left) ∧
            Nonempty (QuarticComponentJet (fun y ↦ continuum y -
                quarticPacketComponent ((L).chart i) u t T.val y)
              z k (L).δ right)) →
        ∃ record : MaterialGridMeanData (q := q) j β basis site phase wave r m rates purchasedCosts U V Z
          (0 : Fin 2).castSucc, record.count = count ∧ HEq record.summands means := by
  classical
  intro charts w smooth read cuts outside C error
  let fee := ‖integerFeedbackStressRead j‖ * tensorUnit
  have entrance := fixedSourceThreshold_spec (le_max_left 0 fee) (blockExponent_pos r) positiveTariff
  have lossNonpos : -(sourceLoss 0 : ℝ) * purchasedLossScale ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sourceLoss 0).property)
      (add_nonneg (purchasedParameters).beta_pos.le (purchasedParameters).eta_pos.le)
  have factor : 1 ≤ site.amplitude^(-(sourceLoss 0 : ℝ)*purchasedLossScale) := by
    simpa only [Real.rpow_zero] using
      (Real.rpow_le_rpow_of_exponent_ge site.positive site.small lossNonpos)
  have fitsBook : (sourceUnit 0 : ℝ) ≤ sourceTariff := by
    exact le_mul_of_one_le_right (sourceUnit 0).property factor
  have hδ : 0 < (L).δ := Real.rpow_pos_of_pos site.positive _
  have fine : (L).δ ≤ site.amplitude^(blockExponent r) := by
    change site.amplitude^site.exponent ≤ _
    rw [width]
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (by linarith only [(purchasedParameters).beta_pos])
  have atEntry : site.amplitude^(blockExponent r) * max 0 fee ≤ (sourceUnit 0 : ℝ) := by
    simpa only [one_mul, pow_one] using entrance.2.2 site.amplitude 1 site.positive entry one_pos
      le_rfl 1 le_rfl (max 0 fee) (le_max_left _ _) le_rfl
  have enoughFee : fee ≤ sourceTariff * (L).δ^(-1:ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    apply (le_div_iff₀ hδ).2
    calc
      fee * (L).δ ≤ max 0 fee * (L).δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
      _ ≤ max 0 fee * site.amplitude^(blockExponent r) :=
        mul_le_mul_of_nonneg_left fine (le_max_left _ _)
      _ ≤ _ := (mul_comm _ _).le.trans (atEntry.trans fitsBook)
  have paid (a : Fin count) : WeightedJetBound (J+1) v (cellSet a) (w a)
      (sourceTariff * (L).δ^(-1:ℝ)) := by
    have original : ForcingJet (J+1) v (Ω a) (cellSet a) (w a) fee := by
      simpa only [w, fee, norm_neg] using
        ForcingJet.linear (openDomain a) (buffered a) (-(integerFeedbackStressRead j)) (tensor a)
    exact ⟨(original.increase enoughFee).budget.2.1, (original.increase enoughFee).budget.2.2⟩
  have many (c : ↥((Finset.univ : Finset «ι») ×ˢ box)) :
      (Finset.univ.filter (fun a ↦ slot a = c)).card ≤ components 0 := by
    refine le_trans ?_ capacity
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact oneToOne ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  let ownerLead := fun (a : Fin count) (y : X) ↦
    chartTensorField ((L).chart (own a)) (L).demand.val y - chartTensorField ((L).chart (own a)) T.val y
  have ownerEq (a : Fin count) (y : X) (hy : y ∈ Ω a) (u t : X) : read a u t y =
      ownerCut a y * (chartTensorField ((L).chart (own a)) (L).demand.val y u t - ownerLead a y u t) := by
    by_cases zero : ownerCut a y = 0
    · simp only [read, zero, zero_mul, neg_zero]
    · have cell : y ∈ cellSet a := by
        by_contra off
        exact zero ((physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hy) off).eq_of_nhds)
      let ξ := j.symm (symmetricSquareProduct X u t)
      let grid := charts a
      let kernel := metricKernelProjection (grid.metric y) (grid.row y) ξ
      have annihilated : integerFeedbackStressRead j (chartTensorField ((L).chart (own a)) T.val y) kernel = 0 :=
        kills a y cell kernel (metricKernelProjection_mem (grid.metric y) (grid.positive y hy)
          (grid.row y) (grid.onto y hy) ξ)
      have value : integerFeedbackStressRead j (chartTensorField ((L).chart (own a)) T.val y) ξ =
          chartTensorField ((L).chart (own a)) T.val y u t := by
        have same := congrArg (fun f : X → StrongDual ℝ S ↦ f y ξ)
          (grid.readGlobalMeanTensor_eq_fixedStressRead T)
        exact same.symm.trans (grid.readGlobalMeanTensor_slot T y u t)
      change -(ownerCut a y * (-(integerFeedbackStressRead j (chartTensorField ((L).chart (own a)) T.val y) ξ) -
        -(integerFeedbackStressRead j (chartTensorField ((L).chart (own a)) T.val y) kernel))) =
        ownerCut a y * (chartTensorField ((L).chart (own a)) (L).demand.val y u t -
          (chartTensorField ((L).chart (own a)) (L).demand.val y u t -
            chartTensorField ((L).chart (own a)) T.val y u t))
      rw [annihilated, value]
      ring
  let menu := BufferedScalarAtlas.actualChartStressMetricMenu site.atlas g (fun _ : «ι» ↦ j)
  obtain ⟨means, placed, observed, jets, position, assemble⟩ :=
    CriticalEmbedding.Endpoint.prepaid_menu_placed_owner_rows
      (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
      (r := r) (m := m) (rates := rates) (raw := raw) (o := o) (b := b) (box := box)
      (enough := enough) (count := count) (slot := slot) (rank := rank) (small := small) (fit := fit)
      (sourceMenu := ⟨menu.1, menu.2.1, menu.2.2.1⟩) (α := α) (Czero := Czero) (R₀ := R₀)
      (F₀ := F₀) (E₀ := E₀) (sourceUnit := sourceUnit) (sourceLoss := sourceLoss) (components := components)
      width carry Ω openDomain inside buffered frame strength Δ cG G₀ smallDelta terminal many
      w smooth paid ownerLead read (fun _ ↦ rfl) ownerEq
  let residual := fun (i : «ι») (y : X) ↦
    let x := ((L).chart i).symm y
    let R := fun a : Fin count ↦ ((L).chart (own a) : M → X) ∘ (((L).chart i).symm : X → M)
    let mass := fun a : Fin count ↦ if x ∈ ((L).chart (own a)).source ∧ R a y ∈ Ω a then
      physicalGridMask (L).atlas (L).center (L).scale o b (own a) (idx a) x else 0
    let lead := fun a : Fin count ↦ (ownerLead a (R a y)).bilinearComp (fderiv ℝ (R a) y) (fderiv ℝ (R a) y)
    (1 - ∑ a, mass a) • chartTensorField ((L).chart i) (L).demand.val y + ∑ a, mass a • lead a
  have collapse (i : «ι») : EqOn (residual i) (fun y ↦ chartTensorField ((L).chart i) (L).demand.val y -
      chartTensorField ((L).chart i) T.val y) ((L).chart i).target :=
    CriticalEmbedding.Endpoint.occupied_grid_global_residual L o b box enough ⟨slot, oneToOne⟩ covered
      Ω buffered T.val i
  have same (i : «ι») : EqOn (chartTensorField ((L).chart i) (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G
      (finiteNormalMean Finset.univ means).field)) (chartTensorField ((L).chart i) T.val) ((L).chart i).target := by
    intro y hy
    have eq := (observed i hy).trans (collapse i hy)
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro t
    have point := congrArg (fun f : ChartForm X ↦ f u t) eq
    change chartTensorField ((L).chart i) (L).demand.val y u t -
      chartTensorField ((L).chart i) (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G
        (finiteNormalMean Finset.univ means).field) y u t =
      chartTensorField ((L).chart i) (L).demand.val y u t - chartTensorField ((L).chart i) T.val y u t at point
    linarith only [point]
  refine ⟨means, placed, same, jets, position, ?_⟩
  intro U V Z costs
  apply assemble U V Z
  intro i z hz k hk u t
  obtain ⟨continuum, left, right, budget, leftJet, ⟨rightJet⟩⟩ := costs i z hz k hk u t
  refine ⟨continuum, left, right, budget, leftJet, ?_⟩
  let W := rightJet.window ∩ ((L).chart i).target
  have openW : IsOpen W := rightJet.isOpen.inter ((L).chart i).open_target
  have memW : z ∈ W := ⟨rightJet.mem,
    nativeOuterCutoff_support_in_chart ((L).atlas.supportCutoff i) ((L).center i) (L).scale hz⟩
  have concord : EqOn (fun y ↦ continuum y - quarticPacketComponent ((L).chart i) u t (L).demand.val y +
      residual i y u t) (fun y ↦ continuum y - quarticPacketComponent ((L).chart i) u t T.val y) W := by
    intro y hy
    have point := congrArg (fun f : ChartForm X ↦ f u t) (collapse i hy.2)
    change residual i y u t = quarticPacketComponent ((L).chart i) u t (L).demand.val y -
      quarticPacketComponent ((L).chart i) u t T.val y at point
    change continuum y - quarticPacketComponent ((L).chart i) u t (L).demand.val y +
        residual i y u t =
      continuum y - quarticPacketComponent ((L).chart i) u t T.val y
    rw [point]
    ring
  change Nonempty (QuarticComponentJet (fun y ↦ continuum y -
    quarticPacketComponent ((L).chart i) u t (L).demand.val y + residual i y u t) z k (L).δ right)
  refine ⟨⟨W, openW, memW, ?_, ?_⟩⟩
  · exact (rightJet.reg.mono (show W ⊆ rightJet.window from Set.inter_subset_left)).congr_of_mem
      (fun _ hy ↦ concord hy) memW
  · rw [concord.iteratedFDerivWithin (𝕜 := ℝ) k memW]
    exact rightJet.restrict_bound openW memW

include enough in
/-- Place one mean on each cut of the physical partition. The signed source is the
fixed stress reading of one global symmetric tensor. The total strain recovers that
tensor on every observing chart, so the original observer jets pay the mean record. -/
theorem _root_.CriticalEmbedding.Convergence.MaterialGridMeanData.exists_prepaid_global_tensor_rowPart
    (tensorUnit : ℝ) (positiveTariff : 0 < (sourceUnit 0 : ℝ))
    (entry : site.amplitude ≤ fixedSourceThreshold (max 0 (‖integerFeedbackStressRead j‖ * tensorUnit))
      (blockExponent r) (sourceUnit 0))
    (width : site.exponent = blockExponent r+2*(purchasedParameters).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target) (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] E (criticalDim n))
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ) (smallDelta : ∀ a, Δ a ≤ 1)
    (terminal : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
        (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ 0) terminalInverse (F₀ 0) (E₀ 0) ∧
      (∀ t : Fin (rank a), ∀ z ∈ cellSet a,
        ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ Czero 0) ∧
      ∀ z ∈ cellSet a, ∀ t : E (rank a), terminalFloor*‖t‖ ≤
        ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (complete : Function.Bijective slot) (capacity : 1 ≤ components 0)
    (T : SymmetricTensorSection (I := 𝓘(ℝ,E n)) (M := M))
    (tensor : ∀ a, ForcingJet (J+1) v (Ω a) (cellSet a)
      (chartTensorField ((L).chart (own a)) T.val) tensorUnit)
    (kills : ∀ a z, z ∈ cellSet a → ∀ Q : S,
      Q ∈ (physicalMaterialShapeRow j (L).slope (gridFc a) (frame a) (strength a) z).ker →
        integerFeedbackStressRead j (chartTensorField ((L).chart (own a)) T.val z) Q = 0) :
    let charts := fun a : Fin count ↦ (physicalSourceRowActualMeanChart L o b (own a) (idx a)
      g (fun _ : «ι» ↦ j) (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (terminal a).1).1
    let w := fun a : Fin count ↦ (-(integerFeedbackStressRead j)) ∘ chartTensorField ((L).chart (own a)) T.val
    let smooth := fun a : Fin count ↦ (-(integerFeedbackStressRead j)).contDiff.comp_contDiffOn (tensor a).smooth
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y * (w a y ξ - w a y (metricKernelProjection ((charts a).metric y) ((charts a).row y) ξ)))
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (smooth a) (cuts a).smooth (outside a)
    let error := ((purchasedCosts).meanError 0 : ℝ) * site.amplitude^(1+1/8:ℝ)
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a)) ∧
      (∀ i, EqOn (chartTensorField ((L).chart i) (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G
          (finiteNormalMean Finset.univ means).field)) (chartTensorField ((L).chart i) T.val) ((L).chart i).target) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates purchasedCosts (0 : Fin 2).castSucc means ∧
      (∀ x : M, (∑ a, ‖(means a).field x‖) ≤ (((purchasedCosts).mean 0).coefficient:ℝ) *
        site.amplitude^(-(((purchasedCosts).mean 0).loss:ℝ)*purchasedLossScale) * (L).δ^(-1:ℝ)) ∧
      ∀ U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M,
        (∀ i z, z ∈ (L).obs i → ∀ k ≤ gridGrade, ∀ u t : X,
          ∃ (continuum : X → ℝ) (left right : ℝ), left + right ≤ error * (‖u‖ * ‖t‖) ∧
            Nonempty (QuarticComponentJet (fun y ↦
              (mixedChartLift L U V Z (0 : Fin 2).castSucc).formalMean i ((L).chart i) u t y -
                continuum y) z k (L).δ left) ∧
            Nonempty (QuarticComponentJet (fun y ↦ continuum y -
                quarticPacketComponent ((L).chart i) u t T.val y)
              z k (L).δ right)) →
        ∃ record : MaterialGridMeanData (q := q) j β basis site phase wave r m rates purchasedCosts U V Z
          (0 : Fin 2).castSucc, record.count = count ∧ HEq record.summands means := by
  exact MaterialGridMeanData.exists_prepaid_global_tensor_rowPart_on_occupied
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (o := o) (b := b) (box := box)
    (enough := enough) (count := count) (slot := slot) (rank := rank) (small := small) (fit := fit)
    (g := g) (α := α) (Czero := Czero) (R₀ := R₀) (F₀ := F₀) (E₀ := E₀)
    (sourceUnit := sourceUnit) (sourceLoss := sourceLoss) (components := components)
    tensorUnit positiveTariff entry width carry Ω openDomain inside buffered frame strength Δ cG G₀
    smallDelta terminal complete.1 (fun c _ ↦ complete.2 c) capacity T tensor kills

include enough in
/-- Place the actual strain of a normal field on the occupied grid. Full normal dimension
and the terminal immersion identify the sampled strengthened frame with the true normal space. -/
theorem _root_.CriticalEmbedding.Convergence.MaterialGridMeanData.exists_prepaid_normal_field_rowPart_on_occupied
    (tensorUnit : ℝ) (positiveTariff : 0 < (sourceUnit 0 : ℝ))
    (entry : site.amplitude ≤ fixedSourceThreshold (max 0 (‖integerFeedbackStressRead j‖ * tensorUnit))
      (blockExponent r) (sourceUnit 0))
    (width : site.exponent = blockExponent r+2*(purchasedParameters).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target) (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] E (criticalDim n))
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ) (smallDelta : ∀ a, Δ a ≤ 1)
    (terminal : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
        (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ 0) terminalInverse (F₀ 0) (E₀ 0) ∧
      (∀ t : Fin (rank a), ∀ z ∈ cellSet a,
        ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ Czero 0) ∧
      ∀ z ∈ cellSet a, ∀ t : E (rank a), terminalFloor*‖t‖ ≤
        ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (oneToOne : Function.Injective slot)
    (covered : ∀ c : ↥((Finset.univ : Finset «ι») ×ˢ box),
      (physicalGridSourceBody (L).atlas (L).center (L).scale o b c.val.1 c.val.2).Nonempty →
      ∃ a : Fin count, slot a = c)
    (capacity : 1 ≤ components 0)
    (W : QuarticMeanField n M)
    (dim : ∀ a : Fin count, (cellSet a).Nonempty →
      Module.finrank ℝ (E (criticalDim n)) = Module.finrank ℝ X + Module.finrank ℝ (E (rank a)))
    (normal : ∀ a z, z ∈ cellSet a → ∀ᶠ y in 𝓝 z,
      W.field (((L).chart (own a)).symm y) ∈ normalSpace (I := 𝓘(ℝ,E n)) (L).G (((L).chart (own a)).symm y))
    (tensor : ∀ a, ForcingJet (J+1) v (Ω a) (cellSet a)
      (chartTensorField ((L).chart (own a)) (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G W.field)) tensorUnit) :
    let strain := linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G W.field
    let charts := fun a : Fin count ↦ (physicalSourceRowActualMeanChart L o b (own a) (idx a)
      g (fun _ : «ι» ↦ j) (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (terminal a).1).1
    let w := fun a : Fin count ↦ (-(integerFeedbackStressRead j)) ∘ chartTensorField ((L).chart (own a)) strain
    let smooth := fun a : Fin count ↦ (-(integerFeedbackStressRead j)).contDiff.comp_contDiffOn (tensor a).smooth
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y * (w a y ξ - w a y (metricKernelProjection ((charts a).metric y) ((charts a).row y) ξ)))
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (smooth a) (cuts a).smooth (outside a)
    let error := ((purchasedCosts).meanError 0 : ℝ) * site.amplitude^(1+1/8:ℝ)
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a)) ∧
      (∀ i, EqOn (chartTensorField ((L).chart i) (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G
          (finiteNormalMean Finset.univ means).field)) (chartTensorField ((L).chart i) strain) ((L).chart i).target) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates purchasedCosts (0 : Fin 2).castSucc means ∧
      (∀ x : M, (∑ a, ‖(means a).field x‖) ≤ (((purchasedCosts).mean 0).coefficient:ℝ) *
        site.amplitude^(-(((purchasedCosts).mean 0).loss:ℝ)*purchasedLossScale) * (L).δ^(-1:ℝ)) ∧
      ∀ U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M,
        (∀ i z, z ∈ (L).obs i → ∀ k ≤ gridGrade, ∀ u t : X,
          ∃ (continuum : X → ℝ) (left right : ℝ), left + right ≤ error * (‖u‖ * ‖t‖) ∧
            Nonempty (QuarticComponentJet (fun y ↦
              (mixedChartLift L U V Z (0 : Fin 2).castSucc).formalMean i ((L).chart i) u t y -
                continuum y) z k (L).δ left) ∧
            Nonempty (QuarticComponentJet (fun y ↦ continuum y -
                quarticPacketComponent ((L).chart i) u t strain y)
              z k (L).δ right)) →
        ∃ record : MaterialGridMeanData (q := q) j β basis site phase wave r m rates purchasedCosts U V Z
          (0 : Fin 2).castSucc, record.count = count ∧ HEq record.summands means := by
  let T := CriticalEmbedding.Endpoint.packedFieldStrain (L).slope (L).G W
  have smoothG : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (L).G :=
    (show ContDiff ℝ ∞ (fun p : E (criticalDim n) ↦ ((L).scale : ℝ)⁻¹ • p) from
      contDiff_id.const_smul (((L).scale : ℝ)⁻¹)).contMDiff.comp (L).smooth
  apply MaterialGridMeanData.exists_prepaid_global_tensor_rowPart_on_occupied
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (o := o) (b := b) (box := box)
    (enough := enough) (count := count) (slot := slot) (rank := rank) (small := small) (fit := fit)
    (g := g) (α := α) (Czero := Czero) (R₀ := R₀) (F₀ := F₀) (E₀ := E₀)
    (sourceUnit := sourceUnit) (sourceLoss := sourceLoss) (components := components)
    tensorUnit positiveTariff entry width carry Ω openDomain inside buffered frame strength Δ cG G₀
    smallDelta terminal oneToOne covered capacity T tensor
  intro a z hz Q inKernel
  let e := (L).chart (own a)
  let «D» := (physicalSourceRowActualMeanChart L o b (own a) (idx a) g (fun _ : «ι» ↦ j)
    (Ω a) (openDomain a) (inside a) (buffered a) (frame a) (strength a) (terminal a).1).1
  have chart : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (own a)) (site.center (own a)) site.scale
  have active := buffered a hz
  have germ : ∀ᶠ y in 𝓝 z, W.field (e.symm y) ∈ PolarGap.firstJetNormal (fderiv ℝ (gridFc a) y) := by
    filter_upwards [e.open_target.mem_nhds (inside a active), normal a z hz] with y hy orthogonal
    rw [Installation.chart_firstJetNormal_eq (L).G e chart y hy
      ((smoothG (e.symm y)).mdifferentiableAt (by simp))]
    exact orthogonal
  exact «D».normal_strain_kills_row_kernel W chart smoothG active ((terminal a).1.immersion z active)
    (dim a ⟨z,hz⟩) germ Q inKernel

include enough in
/-- Use the actual width-power sum of the given room fields at every grade. Their original
owner-frame germs establish the normality used by the occupied-grid constructor. -/
theorem _root_.CriticalEmbedding.Convergence.MaterialGridMeanData.exists_prepaid_placed_grade_rowPart_on_occupied
    (tensorUnit : ℝ) (positiveTariff : 0 < (sourceUnit 0 : ℝ))
    (entry : site.amplitude ≤ fixedSourceThreshold (max 0 (‖integerFeedbackStressRead j‖ * tensorUnit))
      (blockExponent r) (sourceUnit 0))
    (width : site.exponent = blockExponent r+2*(purchasedParameters).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target) (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] E (criticalDim n))
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ) (smallDelta : ∀ a, Δ a ≤ 1)
    (terminal : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
        (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ 0) terminalInverse (F₀ 0) (E₀ 0) ∧
      (∀ t : Fin (rank a), ∀ z ∈ cellSet a,
        ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ Czero 0) ∧
      ∀ z ∈ cellSet a, ∀ t : E (rank a), terminalFloor*‖t‖ ≤
        ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (oneToOne : Function.Injective slot)
    (covered : ∀ c : ↥((Finset.univ : Finset «ι») ×ˢ box),
      (physicalGridSourceBody (L).atlas (L).center (L).scale o b c.val.1 c.val.2).Nonempty →
      ∃ a : Fin count, slot a = c)
    (capacity : 1 ≤ components 0)
    (dim : ∀ a : Fin count, (cellSet a).Nonempty →
      Module.finrank ℝ (E (criticalDim n)) = Module.finrank ℝ X + Module.finrank ℝ (E (rank a)))
    (Room : Type*) [Fintype Room] (p : ℕ) (d : ℝ)
    (roomOwner : Room → «ι») (roomRank : Room → ℕ)
    (D₀ : ∀ i, NormalMeanChart S (roomRank i) (L).G ((L).chart (roomOwner i)) (L).slope)
    (fields : Fin (p+1) → Room → QuarticMeanField n M)
    (coeff : Fin (p+1) → (i : Room) → X → E (roomRank i))
    (support : ∀ j i, tsupport (fields j i).field ⊆ ((L).chart (roomOwner i)).symm '' (D₀ i).domain)
    (placed : ∀ j i z, z ∈ (D₀ i).domain →
      (fields j i).field ∘ (((L).chart (roomOwner i)).symm : X → M) =ᶠ[𝓝 z]
        fun y ↦ (D₀ i).frame y (coeff j i y)) :
    let W := finiteNormalMean Finset.univ (fun j : Fin (p+1) ↦
      let stage := finiteNormalMean Finset.univ (fields j)
      (⟨d^j.val • stage.field, ((d^j.val) • ContinuousLinearMap.id ℝ (E (criticalDim n))).contMDiff.comp stage.smooth⟩ : QuarticMeanField n M))
    ∀ (tensor : ∀ a, ForcingJet (J+1) v (Ω a) (cellSet a)
      (chartTensorField ((L).chart (own a)) (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G W.field)) tensorUnit),
    let strain := linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G W.field
    let charts := fun a : Fin count ↦ (physicalSourceRowActualMeanChart L o b (own a) (idx a)
      g (fun _ : «ι» ↦ j) (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (terminal a).1).1
    let w := fun a : Fin count ↦ (-(integerFeedbackStressRead j)) ∘ chartTensorField ((L).chart (own a)) strain
    let smooth := fun a : Fin count ↦ (-(integerFeedbackStressRead j)).contDiff.comp_contDiffOn (tensor a).smooth
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y * (w a y ξ - w a y (metricKernelProjection ((charts a).metric y) ((charts a).row y) ξ)))
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (smooth a) (cuts a).smooth (outside a)
    let error := ((purchasedCosts).meanError 0 : ℝ) * site.amplitude^(1+1/8:ℝ)
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a)) ∧
      (∀ i, EqOn (chartTensorField ((L).chart i) (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G
          (finiteNormalMean Finset.univ means).field)) (chartTensorField ((L).chart i) strain) ((L).chart i).target) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates purchasedCosts (0 : Fin 2).castSucc means ∧
      (∀ x : M, (∑ a, ‖(means a).field x‖) ≤ (((purchasedCosts).mean 0).coefficient:ℝ) *
        site.amplitude^(-(((purchasedCosts).mean 0).loss:ℝ)*purchasedLossScale) * (L).δ^(-1:ℝ)) ∧
      ∀ U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M,
        (∀ i z, z ∈ (L).obs i → ∀ k ≤ gridGrade, ∀ u t : X,
          ∃ (continuum : X → ℝ) (left right : ℝ), left + right ≤ error * (‖u‖ * ‖t‖) ∧
            Nonempty (QuarticComponentJet (fun y ↦
              (mixedChartLift L U V Z (0 : Fin 2).castSucc).formalMean i ((L).chart i) u t y -
                continuum y) z k (L).δ left) ∧
            Nonempty (QuarticComponentJet (fun y ↦ continuum y -
                quarticPacketComponent ((L).chart i) u t strain y)
              z k (L).δ right)) →
        ∃ record : MaterialGridMeanData (q := q) j β basis site phase wave r m rates purchasedCosts U V Z
          (0 : Fin 2).castSucc, record.count = count ∧ HEq record.summands means := by
  classical
  intro W tensor
  have smoothG : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (L).G :=
    (show ContDiff ℝ ∞ (fun x : E (criticalDim n) ↦ ((L).scale : ℝ)⁻¹ • x) from
      contDiff_id.const_smul (((L).scale : ℝ)⁻¹)).contMDiff.comp (L).smooth
  have chart (i : Room) : (L).chart (roomOwner i) ∈ IsManifold.maximalAtlas 𝓘(ℝ,E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (roomOwner i)) (site.center (roomOwner i)) site.scale
  have normalW (x : M) : W.field x ∈ normalSpace (I := 𝓘(ℝ,E n)) (L).G x := by
    simpa only [W, finiteNormalMean, Finset.sum_apply, Pi.smul_apply] using
      CriticalEmbedding.Endpoint.finite_placed_grade_sum_mem_normalSpace smoothG
        (fun i ↦ (L).chart (roomOwner i)) chart roomRank D₀ fields coeff support placed d x
  exact MaterialGridMeanData.exists_prepaid_normal_field_rowPart_on_occupied
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (o := o) (b := b) (box := box)
    (enough := enough) (count := count) (slot := slot) (rank := rank) (small := small) (fit := fit)
    (g := g) (α := α) (Czero := Czero) (R₀ := R₀) (F₀ := F₀) (E₀ := E₀)
    (sourceUnit := sourceUnit) (sourceLoss := sourceLoss) (components := components)
    tensorUnit positiveTariff entry width carry Ω openDomain inside buffered frame strength Δ cG G₀
    smallDelta terminal oneToOne covered capacity W dim
    (fun a _ _ ↦ Filter.Eventually.of_forall (fun y ↦ normalW (((L).chart (own a)).symm y))) tensor

include enough in
/-- Price the placed strain using only the true room supports at the grid samples.
The overlap and grade fees specify the amplitude entrance before the rooms are chosen. -/
theorem _root_.CriticalEmbedding.Convergence.MaterialGridMeanData.exists_prepaid_placed_grade_rowPart_of_room_prices
    (p K : ℕ) (fee : Fin (p+1) → ℝ≥0) (positiveTariff : 0 < (sourceUnit 0 : ℝ))
    (entry : site.amplitude ≤ fixedSourceThreshold (max 0 (‖integerFeedbackStressRead j‖ * (∑ k, (K:ℝ)*(fee k:ℝ))))
      (blockExponent r) (sourceUnit 0))
    (width : site.exponent = blockExponent r+2*(purchasedParameters).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target) (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] E (criticalDim n))
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ) (smallDelta : ∀ a, Δ a ≤ 1)
    (terminal : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
        (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ 0) terminalInverse (F₀ 0) (E₀ 0) ∧
      (∀ t : Fin (rank a), ∀ z ∈ cellSet a,
        ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ Czero 0) ∧
      ∀ z ∈ cellSet a, ∀ t : E (rank a), terminalFloor*‖t‖ ≤
        ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (oneToOne : Function.Injective slot)
    (covered : ∀ c : ↥((Finset.univ : Finset «ι») ×ˢ box),
      (physicalGridSourceBody (L).atlas (L).center (L).scale o b c.val.1 c.val.2).Nonempty →
      ∃ a : Fin count, slot a = c)
    (capacity : 1 ≤ components 0)
    (dim : ∀ a : Fin count, (cellSet a).Nonempty →
      Module.finrank ℝ (E (criticalDim n)) = Module.finrank ℝ X + Module.finrank ℝ (E (rank a)))
    (Room : Type*) [Fintype Room] (roomWidth : Pos) (d : ℝ) (dpos : 0 ≤ d) (within : d ≤ (roomWidth:ℝ))
    (roomOwner : Room → «ι») (roomRank : Room → ℕ)
    (D₀ : ∀ i, NormalMeanChart S (roomRank i) (L).G ((L).chart (roomOwner i)) (L).slope)
    (fields : Fin (p+1) → Room → QuarticMeanField n M)
    (coeff : Fin (p+1) → (i : Room) → X → E (roomRank i))
    (support : ∀ j i, tsupport (fields j i).field ⊆ ((L).chart (roomOwner i)).symm '' (D₀ i).domain)
    (placed : ∀ j i z, z ∈ (D₀ i).domain →
      (fields j i).field ∘ (((L).chart (roomOwner i)).symm : X → M) =ᶠ[𝓝 z]
        fun y ↦ (D₀ i).frame y (coeff j i y))
    (overlap : ∀ a j z, z ∈ cellSet a → (Finset.univ.filter
      (fun i : Room ↦ ((L).chart (own a)).symm z ∈ tsupport (fields j i).field)).card ≤ K)
    (per : ∀ a j i, WeightedJetBound (J+1) v
      (cellSet a ∩ (((L).chart (own a)).symm : X → M) ⁻¹' tsupport (fields j i).field)
      (fun y ↦ (roomWidth:ℝ)^j.val • chartTensorField ((L).chart (own a))
        (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G (fields j i).field) y) (fee j)) :
    let W := finiteNormalMean Finset.univ (fun j : Fin (p+1) ↦
      let stage := finiteNormalMean Finset.univ (fields j)
      (⟨d^j.val • stage.field, ((d^j.val) • ContinuousLinearMap.id ℝ (E (criticalDim n))).contMDiff.comp stage.smooth⟩ : QuarticMeanField n M))
    let strain := linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G W.field
    let charts := fun a : Fin count ↦ (physicalSourceRowActualMeanChart L o b (own a) (idx a)
      g (fun _ : «ι» ↦ j) (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (terminal a).1).1
    let w := fun a : Fin count ↦ (-(integerFeedbackStressRead j)) ∘ chartTensorField ((L).chart (own a)) strain
    let hG : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (L).G :=
      (show ContDiff ℝ ∞ (fun x : E (criticalDim n) ↦ ((L).scale : ℝ)⁻¹ • x) from
        contDiff_id.const_smul (((L).scale : ℝ)⁻¹)).contMDiff.comp (L).smooth
    let smooth := fun a : Fin count ↦ (-(integerFeedbackStressRead j)).contDiff.comp_contDiffOn
      ((CriticalEmbedding.Endpoint.chart_strain_contDiffOn (L).G hG (L).slope W ((L).chart (own a))
        (nativeChart_mem_maximalAtlas (site.atlas.smoothChart (own a)) (site.center (own a)) site.scale)).mono (inside a))
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y * (w a y ξ - w a y (metricKernelProjection ((charts a).metric y) ((charts a).row y) ξ)))
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (smooth a) (cuts a).smooth (outside a)
    let error := ((purchasedCosts).meanError 0 : ℝ) * site.amplitude^(1+1/8:ℝ)
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a)) ∧
      (∀ i, EqOn (chartTensorField ((L).chart i) (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G
          (finiteNormalMean Finset.univ means).field)) (chartTensorField ((L).chart i) strain) ((L).chart i).target) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates purchasedCosts (0 : Fin 2).castSucc means ∧
      (∀ x : M, (∑ a, ‖(means a).field x‖) ≤ (((purchasedCosts).mean 0).coefficient:ℝ) *
        site.amplitude^(-(((purchasedCosts).mean 0).loss:ℝ)*purchasedLossScale) * (L).δ^(-1:ℝ)) ∧
      ∀ U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M,
        (∀ i z, z ∈ (L).obs i → ∀ k ≤ gridGrade, ∀ u t : X,
          ∃ (continuum : X → ℝ) (left right : ℝ), left + right ≤ error * (‖u‖ * ‖t‖) ∧
            Nonempty (QuarticComponentJet (fun y ↦
              (mixedChartLift L U V Z (0 : Fin 2).castSucc).formalMean i ((L).chart i) u t y -
                continuum y) z k (L).δ left) ∧
            Nonempty (QuarticComponentJet (fun y ↦ continuum y -
                quarticPacketComponent ((L).chart i) u t strain y)
              z k (L).δ right)) →
        ∃ record : MaterialGridMeanData (q := q) j β basis site phase wave r m rates purchasedCosts U V Z
          (0 : Fin 2).castSucc, record.count = count ∧ HEq record.summands means := by
  have smoothG : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (L).G :=
    (show ContDiff ℝ ∞ (fun x : E (criticalDim n) ↦ ((L).scale : ℝ)⁻¹ • x) from
      contDiff_id.const_smul (((L).scale : ℝ)⁻¹)).contMDiff.comp (L).smooth
  apply MaterialGridMeanData.exists_prepaid_placed_grade_rowPart_on_occupied
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (o := o) (b := b) (box := box)
    (enough := enough) (count := count) (slot := slot) (rank := rank) (small := small) (fit := fit)
    (g := g) (α := α) (Czero := Czero) (R₀ := R₀) (F₀ := F₀) (E₀ := E₀)
    (sourceUnit := sourceUnit) (sourceLoss := sourceLoss) (components := components)
    (∑ k, (K:ℝ)*(fee k:ℝ)) positiveTariff entry width carry Ω openDomain inside buffered
    frame strength Δ cG G₀ smallDelta terminal oneToOne covered capacity dim Room p d roomOwner roomRank
    D₀ fields coeff support placed
  intro a
  exact CriticalEmbedding.Endpoint.placed_grade_strain_forcingJet (L).G smoothG (L).slope ((L).chart (own a))
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart (own a)) (site.center (own a)) site.scale)
    (openDomain a) (buffered a) (inside a) v roomWidth d dpos within fields K fee (overlap a) (per a)

include enough in
/-- Assemble the occupied grid from the signed forcing of its original placed room fields.
The atlas transition and the fixed stress form determine the observation price before
the amplitude entrance and the finite set of rooms. -/
theorem _root_.CriticalEmbedding.Convergence.MaterialGridMeanData.exists_prepaid_placed_grade_rowPart_of_room_covectors
    (p K : ℕ) (roomFee : Fin (p+1) → ℝ≥0) (positiveTariff : 0 < (sourceUnit 0 : ℝ))
    (entry : site.amplitude ≤ fixedSourceThreshold (max 0 (‖integerFeedbackStressRead j‖ * (∑ k, (K:ℝ) * (forcingTransitionPrice
      (site.atlas.integerPacketTransitionCost site.window site.closed site.inside J) (J+1) *
        (‖normalMeanStressReader j‖ * (roomFee k:ℝ))))))
      (blockExponent r) (sourceUnit 0))
    (width : site.exponent = blockExponent r+2*(purchasedParameters).β)
    (carry : ∀ i, tsupport (site.atlas.part i) ⊆ site.window i)
    (Ω : Fin count → Set X) (openDomain : ∀ a, IsOpen (Ω a))
    (inside : ∀ a, Ω a ⊆ ((L).chart (own a)).target) (buffered : ∀ a, cellSet a ⊆ Ω a)
    (frame : (a : Fin count) → X → E (rank a) →L[ℝ] E (criticalDim n))
    (strength : (a : Fin count) → X → E (rank a) →L[ℝ] E (rank a))
    (Δ cG G₀ : Fin count → ℝ) (smallDelta : ∀ a, Δ a ≤ 1)
    (terminal : ∀ a, PhysicalSourceRowGeometry j (L).slope (gridFc a) (frame a) (strength a)
        (Ω a) (cellSet a) v (Δ a) (J+1) (cG a) (G₀ a) (R₀ 0) terminalInverse (F₀ 0) (E₀ 0) ∧
      (∀ t : Fin (rank a), ∀ z ∈ cellSet a,
        ‖normalizedNormalShapeRow (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a) t) z‖ ≤ Czero 0) ∧
      ∀ z ∈ cellSet a, ∀ t : E (rank a), terminalFloor*‖t‖ ≤
        ‖normalRowSynthesis (L).slope (gridFc a) (physicalShapeColumns (frame a) (strength a)) z t‖)
    (oneToOne : Function.Injective slot)
    (covered : ∀ c : ↥((Finset.univ : Finset «ι») ×ˢ box),
      (physicalGridSourceBody (L).atlas (L).center (L).scale o b c.val.1 c.val.2).Nonempty →
      ∃ a : Fin count, slot a = c)
    (capacity : 1 ≤ components 0)
    (dim : ∀ a : Fin count, (cellSet a).Nonempty →
      Module.finrank ℝ (E (criticalDim n)) = Module.finrank ℝ X + Module.finrank ℝ (E (rank a)))
    (Room : Type*) [Fintype Room] (roomWidth : Pos) (d : ℝ) (dpos : 0 ≤ d) (within : d ≤ (roomWidth:ℝ))
    (roomOwner : Room → «ι») (roomRank : Room → ℕ)
    (D₀ : ∀ i, NormalMeanChart S (roomRank i) (L).G ((L).chart (roomOwner i)) (L).slope)
    (fields : Fin (p+1) → Room → QuarticMeanField n M)
    (coeff : Fin (p+1) → (i : Room) → X → E (roomRank i))
    (support : ∀ j i, tsupport (fields j i).field ⊆ (((L).chart (roomOwner i)).symm '' (D₀ i).domain) ∩ (L).window (roomOwner i))
    (placed : ∀ j i z, z ∈ (D₀ i).domain →
      (fields j i).field ∘ (((L).chart (roomOwner i)).symm : X → M) =ᶠ[𝓝 z]
        fun y ↦ (D₀ i).frame y (coeff j i y))
    (overlap : ∀ a j z, z ∈ cellSet a → (Finset.univ.filter
      (fun i : Room ↦ ((L).chart (own a)).symm z ∈ tsupport (fields j i).field)).card ≤ K)
    (H : Fin (p+1) → Room → X → StrongDual ℝ S)
    (reading : ∀ k i, NormalMeanReading (L).G ((L).chart (roomOwner i)) (L).slope (fields k i)
      (D₀ i).domain (fun u t y ↦ H k i y (j.symm (symmetricSquareProduct X u t))))
    (roomPaid : ∀ k i, ForcingJet (J+1) v (D₀ i).domain (D₀ i).domain
      (fun y ↦ (roomWidth:ℝ)^k.val • H k i y) (roomFee k)) :
    let W := finiteNormalMean Finset.univ (fun j : Fin (p+1) ↦
      let stage := finiteNormalMean Finset.univ (fields j)
      (⟨d^j.val • stage.field, ((d^j.val) • ContinuousLinearMap.id ℝ (E (criticalDim n))).contMDiff.comp stage.smooth⟩ : QuarticMeanField n M))
    let strain := linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G W.field
    let charts := fun a : Fin count ↦ (physicalSourceRowActualMeanChart L o b (own a) (idx a)
      g (fun _ : «ι» ↦ j) (Ω a) (openDomain a) (inside a) (buffered a)
      (frame a) (strength a) (terminal a).1).1
    let w := fun a : Fin count ↦ (-(integerFeedbackStressRead j)) ∘ chartTensorField ((L).chart (own a)) strain
    let hG : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (L).G :=
      (show ContDiff ℝ ∞ (fun x : E (criticalDim n) ↦ ((L).scale : ℝ)⁻¹ • x) from
        contDiff_id.const_smul (((L).scale : ℝ)⁻¹)).contMDiff.comp (L).smooth
    let smooth := fun a : Fin count ↦ (-(integerFeedbackStressRead j)).contDiff.comp_contDiffOn
      ((CriticalEmbedding.Endpoint.chart_strain_contDiffOn (L).G hG (L).slope W ((L).chart (own a))
        (nativeChart_mem_maximalAtlas (site.atlas.smoothChart (own a)) (site.center (own a)) site.scale)).mono (inside a))
    let read := fun (a : Fin count) (u t y : X) ↦
      let ξ := j.symm (symmetricSquareProduct X u t);
      -(ownerCut a y * (w a y ξ - w a y (metricKernelProjection ((charts a).metric y) ((charts a).row y) ξ)))
    let cuts := fun a ↦ normalMean_physical_mask_jets L o b (own a) (idx a) (J+1) v small fit
      (Ω a) (openDomain a) (inside a)
    let outside := fun a z (hz : z ∈ Ω a) (out : z ∉ cellSet a) ↦
      (physicalGridMask_native_germ_off L o b (own a) (idx a) (inside a hz) out).eq_of_nhds
    let C := fun a ↦ physicalGridNormalMean L o b (own a) (idx a) (charts a)
      (w a) (smooth a) (cuts a).smooth (outside a)
    let error := ((purchasedCosts).meanError 0 : ℝ) * site.amplitude^(1+1/8:ℝ)
    ∃ means : Fin count → QuarticMeanField n M,
      (∀ a, tsupport (means a).field ⊆ ((L).chart (own a)).symm '' cellSet a ∧
        (∀ y ∈ Ω a, (means a).field ∘ (((L).chart (own a)).symm : X → M) =ᶠ[𝓝 y] (C a).position) ∧
        NormalMeanReading (L).G ((L).chart (own a)) (L).slope (means a) (Ω a) (read a)) ∧
      (∀ i, EqOn (chartTensorField ((L).chart i) (linearStrain (I := 𝓘(ℝ,E n)) (L).slope (L).G
          (finiteNormalMean Finset.univ means).field)) (chartTensorField ((L).chart i) strain) ((L).chart i).target) ∧
      MaterialGridMeanJets (q := q) j β basis site phase wave r m rates purchasedCosts (0 : Fin 2).castSucc means ∧
      (∀ x : M, (∑ a, ‖(means a).field x‖) ≤ (((purchasedCosts).mean 0).coefficient:ℝ) *
        site.amplitude^(-(((purchasedCosts).mean 0).loss:ℝ)*purchasedLossScale) * (L).δ^(-1:ℝ)) ∧
      ∀ U V Z : MixedPhysicalWeight (ℕ ⊕ ℕ) n M,
        (∀ i z, z ∈ (L).obs i → ∀ k ≤ gridGrade, ∀ u t : X,
          ∃ (continuum : X → ℝ) (left right : ℝ), left + right ≤ error * (‖u‖ * ‖t‖) ∧
            Nonempty (QuarticComponentJet (fun y ↦
              (mixedChartLift L U V Z (0 : Fin 2).castSucc).formalMean i ((L).chart i) u t y -
                continuum y) z k (L).δ left) ∧
            Nonempty (QuarticComponentJet (fun y ↦ continuum y -
                quarticPacketComponent ((L).chart i) u t strain y)
              z k (L).δ right)) →
        ∃ record : MaterialGridMeanData (q := q) j β basis site phase wave r m rates purchasedCosts U V Z
          (0 : Fin 2).castSucc, record.count = count ∧ HEq record.summands means := by
  have smoothG : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (L).G :=
    (show ContDiff ℝ ∞ (fun x : E (criticalDim n) ↦ ((L).scale : ℝ)⁻¹ • x) from
      contDiff_id.const_smul (((L).scale : ℝ)⁻¹)).contMDiff.comp (L).smooth
  let A := site.atlas.integerPacketTransitionCost site.window site.closed site.inside J
  have atlasPrice := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside J
  have hA : 0 ≤ A := zero_le_one.trans atlasPrice.1
  have hp : 0 ≤ forcingTransitionPrice A (J+1) := by
    unfold forcingTransitionPrice
    apply Finset.sum_nonneg
    intro k _
    unfold packetTransportPrice
    positivity
  let fee : Fin (p+1) → ℝ≥0 := fun k ↦ ⟨forcingTransitionPrice A (J+1) *
    (‖normalMeanStressReader j‖ * (roomFee k:ℝ)), mul_nonneg hp (mul_nonneg (ContinuousLinearMap.opNorm_nonneg (normalMeanStressReader j)) (roomFee k).property)⟩
  apply MaterialGridMeanData.exists_prepaid_placed_grade_rowPart_of_room_prices
    (q := q) (j := j) (β := β) (basis := basis) (site := site) (phase := phase) (wave := wave)
    (r := r) (m := m) (rates := rates) (raw := raw) (o := o) (b := b) (box := box)
    (enough := enough) (count := count) (slot := slot) (rank := rank) (small := small) (fit := fit)
    (g := g) (α := α) (Czero := Czero) (R₀ := R₀) (F₀ := F₀) (E₀ := E₀)
    (sourceUnit := sourceUnit) (sourceLoss := sourceLoss) (components := components)
    p K fee positiveTariff entry width carry Ω openDomain inside buffered
    frame strength Δ cG G₀ smallDelta terminal oneToOne covered capacity dim Room roomWidth d dpos within
    roomOwner roomRank D₀ fields coeff (fun k i x hx ↦ (support k i hx).1) placed overlap
  intro a k i
  let ob := (L).chart (own a)
  let e := (L).chart (roomOwner i)
  let Z := cellSet a ∩ (ob.symm : X → M) ⁻¹' tsupport (fields k i).field
  have landed (z : X) (hz : z ∈ Z) : ob.symm z ∈ e.source ∧ e (ob.symm z) ∈ (D₀ i).domain := by
    obtain ⟨x, hx, same⟩ := (support k i hz.2).1
    have observed : x ∈ e.target := (D₀ i).inside hx
    change e.symm x = ob.symm z at same
    rw [← same, e.right_inv observed]
    exact ⟨e.map_target observed, hx⟩
  have transPrice (z : X) (hz : z ∈ Z) (s : ℕ) (lo : 1 ≤ s) (hi : s ≤ (J+1)+1) :
      ‖iteratedFDeriv ℝ s ((e : M → X) ∘ (ob.symm : X → M)) z‖ ≤ A^s := by
    have zObs := (physicalGridSourceBody_spec site.atlas site.center site.scale o b
      (own a) (idx a) site.smallScale).2.1 hz.1
    exact atlasPrice.2 site.center site.scale site.smallScale (roomOwner i) (own a)
      z zObs (support k i hz.2).2 s lo (by omega)
  exact CriticalEmbedding.Endpoint.NormalMeanReading.weighted_chart_strain_of_owner_covector
    j (H k i) (reading k i) smoothG (L).slope_ne
    (nativeChart_mem_maximalAtlas (site.atlas.smoothChart (roomOwner i)) (site.center (roomOwner i)) site.scale)
    ob (nativeChart_mem_maximalAtlas (site.atlas.smoothChart (own a)) (site.center (own a)) site.scale)
    (D₀ i).openDomain Z (fun z hz ↦ inside a (buffered a hz.1)) landed (J+1) v (fit.trans small)
    A hA transPrice ((roomWidth:ℝ)^k.val) (roomFee k) (roomPaid k i)

end ActualPlacedGrid

end RegisteredPlacedGrid

open scoped Classical in
/-- The same positive-width primary gives its full cutoff tensor in every observer,
including the zero germ outside its source chart and the original angular integral. -/
theorem SpatialGaussianFamily.fixedWidth_chartMean_eqOn_cutSlots
    {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] {Kθ : Set P}
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»}
    {F : M → E (criticalDim n)} {σ : ℝ} {«D» : NormalMeanChart S k F (site.chart i) σ}
    {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
    (G : SpatialGaussianFamily A I)
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (a : I) (z₀ : «D».domain) {d : ℝ} (hd : d ∈ Ioc 0 (G.plan a).cap) (τ : ℝ)
    (positive : ∀ θ : Kθ, 0 ≤ τ * ((G.menu a).mark θ (d, z₀.1)).weight)
    (ob : OpenPartialHomeomorph M (E n))
    (hob : ob ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M) :
    let P₀ := G.plan a
    let menu := G.menu a
    let mother := G.mother pol a
    let ν := mother.siteLaw z₀.1
    let weight := fun θ : Kθ ↦ τ * (menu.mark θ (d, z₀.1)).weight
    let H := (P₀.family d z₀.1).reweight weight
    let R := ((site.chart i) : M → E n) ∘ (ob.symm : E n → M)
    let cov := fun (θ : Kθ) (y : E n) ↦ «D».ofNativeSlots (fun j : Fin n × Fin n ↦
      (menu.mark θ (d, z₀.1)).cutSlot menu.cutoff menu.coordinate menu.grade menu.multi
        (G.radius a d) (d⁻¹ • (R y - z₀.1))
        (nativeSlotBasis n j.1) (nativeSlotBasis n j.2))
    let kernel := fun (θ : Kθ) (y : E n) ↦
      if ob.symm y ∈ (site.chart i).source then
        τ • ((normalMeanStressForm «D».stress (cov θ y)).bilinearComp
          (fderiv ℝ R y) (fderiv ℝ R y))
      else 0
    let physicalMean := fun y : E n ↦ ∫ θ, H.chartMean ob θ y ∂ν
    let cutMean := fun y : E n ↦ ∫ θ, kernel θ y ∂ν
    (∀ θ : Kθ, EqOn (H.chartMean ob θ) (kernel θ) ob.target ∧
      ∀ j : ℕ, EqOn (iteratedFDerivWithin ℝ j (H.chartMean ob θ) ob.target)
        (iteratedFDerivWithin ℝ j (kernel θ) ob.target) ob.target) ∧
    EqOn physicalMean cutMean ob.target ∧
      ∀ j : ℕ, EqOn (iteratedFDerivWithin ℝ j physicalMean ob.target)
        (iteratedFDerivWithin ℝ j cutMean ob.target) ob.target := by
  classical
  intro P₀ menu mother ν weight H R cov kernel physicalMean cutMean
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  let B := P₀.family d z₀.1
  have active : z₀.1 ∈ P₀.tube.centerWindow :=
    (pol a).active z₀.1 z₀ (G.labels z₀ a).1 (G.labels z₀ a).2
      (spatialMaterialName_center G.labels z₀ a)
  have maximal : site.chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have angle (θ : Kθ) : EqOn (H.chartMean ob θ) (kernel θ) ob.target := by
    intro y hy
    have weighted : H.chartMean ob θ y = weight θ • B.chartMean ob θ y :=
      B.chartMean_reweight weight positive ob θ y
    rw [weighted]
    by_cases hit : ob.symm y ∈ (site.chart i).source
    · let m := menu.mark θ (d, z₀.1)
      let T := physicalHermitianMeanTensor (B.realPosition θ) (B.imagPosition θ)
      let off := d⁻¹ • (R y - z₀.1)
      have centerEq : z₀.1 + d • off = R y := by
        dsimp only [off]
        rw [smul_smul, mul_inv_cancel₀ hd.1.ne', one_smul]
        abel
      have seen : z₀.1 + d • off ∈ (site.chart i).target := by
        rw [centerEq]
        exact (site.chart i).map_source hit
      have slots : «D».nativeSlotMap (m.weight • «D».readGlobalMeanTensor T (R y)) =
          fun j : Fin n × Fin n ↦ m.cutSlot menu.cutoff menu.coordinate menu.grade menu.multi
            (G.radius a d) off (nativeSlotBasis n j.1) (nativeSlotBasis n j.2) := by
        funext j
        change m.weight * «D».readGlobalMeanTensor T (R y)
          («D».stress.symm (symmetricSquareProduct (E n) (nativeSlotBasis n j.1)
            (nativeSlotBasis n j.2))) = _
        simpa only [centerEq] using P₀.actual_slot («D» := «D») hd active off
          (nativeSlotBasis n j.1) (nativeSlotBasis n j.2) θ seen
      have covEq : cov θ y = m.weight • «D».readGlobalMeanTensor T (R y) := by
        change «D».ofNativeSlots (fun j : Fin n × Fin n ↦
          m.cutSlot menu.cutoff menu.coordinate menu.grade menu.multi (G.radius a d) off
            (nativeSlotBasis n j.1) (nativeSlotBasis n j.2)) = _
        rw [← slots, «D».ofNativeSlots_read]
      have kernelOn : kernel θ y = τ • ((normalMeanStressForm «D».stress (cov θ y)).bilinearComp
          (fderiv ℝ R y) (fderiv ℝ R y)) := if_pos hit
      rw [kernelOn, covEq]
      ext u v
      change (τ * m.weight) * quarticPacketComponent ob u v T.val y =
        τ * (m.weight * «D».readGlobalMeanTensor T (R y)
          («D».stress.symm (symmetricSquareProduct (E n) (fderiv ℝ R y u) (fderiv ℝ R y v))))
      rw [«D».readGlobalMeanTensor_slot,
        quarticPacketComponent_chart_transition (site.chart i) ob maximal hob T.val y u v hy hit]
      ring
    · let S₀ := fixedGaussianEndpointSite (P₀.selected d hd z₀.1 active θ)
      have outside : ob.symm y ∉ S₀.physicalBody := fun h ↦ hit (S₀.body_in h)
      have vanished : B.realPosition θ =ᶠ[𝓝 (ob.symm y)] (fun _ ↦ 0) ∧
          B.imagPosition θ =ᶠ[𝓝 (ob.symm y)] (fun _ ↦ 0) := by
        change (P₀.family d z₀.1).realPosition θ =ᶠ[𝓝 (ob.symm y)] (fun _ ↦ 0) ∧
          (P₀.family d z₀.1).imagPosition θ =ᶠ[𝓝 (ob.symm y)] (fun _ ↦ 0)
        rw [P₀.family_endpoint d hd z₀.1 active]
        exact S₀.source_off_germ outside
      have zero := chartMean_zero_of_position_germs B ob hob θ hy vanished
      rw [zero, smul_zero, show kernel θ y = 0 from if_neg hit]
  have mean : EqOn physicalMean cutMean ob.target := by
    intro y hy
    exact integral_congr_ae (ae_of_all ν fun θ ↦ angle θ hy)
  exact ⟨fun θ ↦ ⟨angle θ, fun j _ hy ↦ (angle θ).iteratedFDerivWithin (𝕜 := ℝ) j hy⟩,
    mean, fun j _ hy ↦ mean.iteratedFDerivWithin (𝕜 := ℝ) j hy⟩

private theorem centerIntegral_eqOn_of_source_sign
    {n k : ℕ} {«ι» M I P : Type*} {S : Type}
    [Fintype «ι»] [Fintype I] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»}
    {σ : ℝ} {F : M → E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
    {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
    (G : SpatialGaussianFamily A I)
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (a : I) (t : MeanIntensityField A) (d : {v : ℝ // 0 < v}) (O : Set (E n)) :
    let L := G.mother pol a
    let τ := fun x : E n ↦ L.siteIntensity t x * L.centerJacobian x
    let intensity := fun (x : E n) (θ : ↥Kθ) ↦ τ x * L.scalar (d : ℝ) x 0 θ
    let family := fun x : E n ↦ ((G.plan a).family (d : ℝ) x).reweight (intensity x)
    let ν : Measure (E n) := ENNReal.ofReal (((d : ℝ)^n)⁻¹) • volume
    let read : StrongDual ℝ S →L[ℝ] ChartForm (E n) :=
      (normalMeanStressReader «D».stress).comp L.transport.toContinuousLinearMap
    (∀ z ∈ O, ∀ᵐ x ∂ν, ∀ᵐ θ ∂(L.siteLaw x), 0 ≤ intensity x θ ∨
      L.physicalKernel x (siteOffset (d : ℝ) z x) θ (d : ℝ) = 0) →
      EqOn
      (fun z : E n ↦ ∫ x : E n, ∫ θ : ↥Kθ, (family x).chartMean (site.chart i) θ z
        ∂(L.siteLaw x) ∂ν)
      (fun z : E n ↦ read (∫ y : E n, (L.atNativeCenter z).physicalAmplitude t y (d : ℝ)
        ∂L.nativeMeasure)) O := by
  classical
  intro L τ intensity family ν read positive
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  have injective : Function.Injective read := by
    intro p q same
    apply L.transport.injective
    apply «D».nativeSlotMap_injective
    funext j
    exact congrArg (fun B : ChartForm (E n) ↦
      B (nativeSlotBasis n j.1) (nativeSlotBasis n j.2)) same
  obtain ⟨_, _, anti⟩ := read.toLinearMap.injective_iff_antilipschitz.mp injective
  let H := fun p : E n × E n ↦ τ p.1 •
    ∫ θ : ↥Kθ, L.physicalKernel p.1 p.2 θ (d : ℝ) ∂(L.siteLaw p.1)
  have node (z x : E n) (θ : ↥Kθ) (allowed : 0 ≤ intensity x θ ∨
      L.physicalKernel x (siteOffset (d : ℝ) z x) θ (d : ℝ) = 0) :
      (family x).chartMean (site.chart i) θ z =
        read (τ x • L.physicalKernel x (siteOffset (d : ℝ) z x) θ (d : ℝ)) := by
    let offset := siteOffset (d : ℝ) z x
    let B := (G.plan a).family (d : ℝ) x
    by_cases neg : intensity x θ < 0
    · rw [allowed.resolve_left (not_le_of_gt neg),smul_zero,map_zero]
      calc
        _ = (B.reweight (fun _ : ↥Kθ ↦ 0)).chartMean (site.chart i) θ z := by
          simp only [family,B,GlobalSamplingPrimary.chartMean,GlobalSamplingPrimary.reweight,
            Real.sqrt_eq_zero_of_nonpos neg.le,Real.sqrt_zero]
        _ = 0 := by rw [B.chartMean_reweight _ (fun _ ↦ le_rfl),zero_smul]
    have hθ : 0 ≤ intensity x θ := le_of_not_gt neg
    let T := physicalHermitianMeanTensor (B.realPosition θ) (B.imagPosition θ)
    have observed : L.observation (d : ℝ) x offset = z := by
      change x + (d : ℝ) • ((d : ℝ)⁻¹ • (z - x)) = z
      rw [smul_smul, mul_inv_cancel₀ d.property.ne', one_smul]
      abel
    have actual : B.chartMean (site.chart i) θ z =
        normalMeanStressReader «D».stress («D».readGlobalMeanTensor T z) := by
      ext u v
      exact («D».readGlobalMeanTensor_slot T z u v).symm
    have kernel : read (L.physicalKernel x offset θ (d : ℝ)) =
        L.scalar (d : ℝ) x 0 θ •
          normalMeanStressReader «D».stress («D».readGlobalMeanTensor T z) := by
      change normalMeanStressReader «D».stress (L.transport (L.transport.symm
        (L.scalar (d : ℝ) x offset θ •
          «D».readGlobalMeanTensor T (L.observation (d : ℝ) x offset)))) = _
      rw [L.transport.apply_symm_apply, observed, map_smul] <;> rfl
    calc
      _ = (B.reweight (fun _ : ↥Kθ ↦ intensity x θ)).chartMean (site.chart i) θ z := rfl
      _ = intensity x θ • B.chartMean (site.chart i) θ z :=
        B.chartMean_reweight (fun _ : ↥Kθ ↦ intensity x θ) (fun _ ↦ hθ) (site.chart i) θ z
      _ = intensity x θ • normalMeanStressReader «D».stress («D».readGlobalMeanTensor T z) := by
        rw [actual]
      _ = read (τ x • L.physicalKernel x offset θ (d : ℝ)) := by
        rw [read.map_smul, kernel, smul_smul]
  have angular (z x : E n) (hx : ∀ᵐ θ ∂(L.siteLaw x), 0 ≤ intensity x θ ∨
      L.physicalKernel x (siteOffset (d : ℝ) z x) θ (d : ℝ) = 0) :
      (∫ θ : ↥Kθ, (family x).chartMean (site.chart i) θ z ∂(L.siteLaw x)) =
        read (H (x, siteOffset (d : ℝ) z x)) := by
    calc
      _ = ∫ θ : ↥Kθ, read (τ x • L.physicalKernel x (siteOffset (d : ℝ) z x) θ
          (d : ℝ)) ∂(L.siteLaw x) := integral_congr_ae (hx.mono fun θ hθ ↦ node z x θ hθ)
      _ = read (∫ θ : ↥Kθ, τ x • L.physicalKernel x (siteOffset (d : ℝ) z x) θ
          (d : ℝ) ∂(L.siteLaw x)) := read.integral_comp_comm' anti _
      _ = read (H (x, siteOffset (d : ℝ) z x)) :=
        congrArg read (integral_smul (τ x) (fun θ : ↥Kθ ↦
          L.physicalKernel x (siteOffset (d : ℝ) z x) θ (d : ℝ)))
  intro z hz
  have native : (∫ y : E n, (L.atNativeCenter z).physicalAmplitude t y (d : ℝ)
      ∂L.nativeMeasure) = ∫ y : E n, shiftedBanachSource H (d : ℝ) z y := by
    change (∫ y : E n, (L.atNativeCenter z).physicalAmplitude t y (d : ℝ) ∂volume) = _
    apply integral_congr_ae
    filter_upwards with y
    have moved : (L.atNativeCenter z).shiftedCenter y (d : ℝ) = z - (d : ℝ) • y := by
      change z + (d : ℝ) • (-y) = z - (d : ℝ) • y
      rw [smul_neg, sub_eq_add_neg]
    simp only [MaterialPrimarySource.physicalAmplitude, moved, shiftedBanachSource, H] <;> rfl
  calc
    _ = ∫ x : E n, read (H (x, siteOffset (d : ℝ) z x)) ∂ν :=
      integral_congr_ae ((positive z hz).mono fun x hx ↦ angular z x hx)
    _ = read (∫ x : E n, H (x, siteOffset (d : ℝ) z x) ∂ν) :=
      read.integral_comp_comm' anti _
    _ = _ := by
      apply congrArg read
      rw [native, shiftedBanachSource_original_volume H d.property z]
      change (∫ x : E n, H (x, siteOffset (d : ℝ) z x)
        ∂(ENNReal.ofReal (((d : ℝ)^n)⁻¹) • (volume : Measure (E n)))) = _
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg d.property.le n))]

/-- The original native physical amplitude is the same center integral of one fixed
positive-width global family when the density is nonnegative almost everywhere for the
original center measure and its angular laws. -/
theorem SpatialGaussianFamily.mother_centerIntegral_eq_native_physicalAmplitude_of_ae_nonneg
    {n k : ℕ} {«ι» M I P : Type*} {S : Type}
    [Fintype «ι»] [Fintype I] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»}
    {σ : ℝ} {F : M → E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
    {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
    (G : SpatialGaussianFamily A I)
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (a : I) (t : MeanIntensityField A) (d : {v : ℝ // 0 < v}) :
    let L := G.mother pol a
    let τ := fun x : E n ↦ L.siteIntensity t x * L.centerJacobian x
    let intensity := fun (x : E n) (θ : ↥Kθ) ↦ τ x * L.scalar (d : ℝ) x 0 θ
    let family := fun x : E n ↦ ((G.plan a).family (d : ℝ) x).reweight (intensity x)
    let ν : Measure (E n) := ENNReal.ofReal (((d : ℝ)^n)⁻¹) • volume
    let read : StrongDual ℝ S →L[ℝ] ChartForm (E n) :=
      (normalMeanStressReader «D».stress).comp L.transport.toContinuousLinearMap
    (∀ᵐ x ∂ν, ∀ᵐ θ ∂(L.siteLaw x), 0 ≤ intensity x θ) →
      (fun z : E n ↦ ∫ x : E n, ∫ θ : ↥Kθ, (family x).chartMean (site.chart i) θ z
        ∂(L.siteLaw x) ∂ν) =
      (fun z : E n ↦ read (∫ y : E n, (L.atNativeCenter z).physicalAmplitude t y (d : ℝ)
        ∂L.nativeMeasure)) := by
  classical
  intro L τ intensity family ν read positive
  have same := centerIntegral_eqOn_of_source_sign G pol a t d Set.univ
    (fun _ _ ↦ positive.mono fun _ all ↦ all.mono fun _ h ↦ Or.inl h)
  exact funext fun z ↦ same (Set.mem_univ z)

/-- The original native physical amplitude is the same center integral of one fixed
positive-width global family, with the original angular laws and one volume factor. -/
theorem SpatialGaussianFamily.mother_centerIntegral_eq_native_physicalAmplitude
    {n k : ℕ} {«ι» M I P : Type*} {S : Type}
    [Fintype «ι»] [Fintype I] [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P]
    {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»}
    {σ : ℝ} {F : M → E (criticalDim n)} {«D» : NormalMeanChart S k F (site.chart i) σ}
    {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
    (G : SpatialGaussianFamily A I)
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (a : I) (t : MeanIntensityField A) (d : {v : ℝ // 0 < v}) :
    let L := G.mother pol a
    let τ := fun x : E n ↦ L.siteIntensity t x * L.centerJacobian x
    let intensity := fun (x : E n) (θ : ↥Kθ) ↦ τ x * L.scalar (d : ℝ) x 0 θ
    let family := fun x : E n ↦ ((G.plan a).family (d : ℝ) x).reweight (intensity x)
    let ν : Measure (E n) := ENNReal.ofReal (((d : ℝ)^n)⁻¹) • volume
    let read : StrongDual ℝ S →L[ℝ] ChartForm (E n) :=
      (normalMeanStressReader «D».stress).comp L.transport.toContinuousLinearMap
    (∀ x ∈ «D».domain, ∀ θ : ↥Kθ, 0 ≤ intensity x θ) →
      (fun z : E n ↦ ∫ x : E n, ∫ θ : ↥Kθ, (family x).chartMean (site.chart i) θ z
        ∂(L.siteLaw x) ∂ν) =
      (fun z : E n ↦ read (∫ y : E n, (L.atNativeCenter z).physicalAmplitude t y (d : ℝ)
        ∂L.nativeMeasure)) := by
  classical
  intro L τ intensity family ν read positive
  have nonneg (x : E n) (θ : ↥Kθ) : 0 ≤ intensity x θ := by
    by_cases hx : x ∈ «D».domain
    · exact positive x hx θ
    · have off : L.site x = none := by
        change spatialMaterialName G.labels a x = none
        exact dif_neg hx
      have inactive : L.siteIntensity t x = 0 := by
        simp only [MaterialPrimarySource.siteIntensity, off]
      change 0 ≤ (L.siteIntensity t x * L.centerJacobian x) * L.scalar (d : ℝ) x 0 θ
      simp only [inactive, zero_mul, le_refl]
  apply G.mother_centerIntegral_eq_native_physicalAmplitude_of_ae_nonneg pol a t d
  exact ae_of_all ν fun x ↦ ae_of_all (L.siteLaw x) (nonneg x)

section MovingCutHermitian

open GaussianPrimary

variable {n k : ℕ} {«ι» M I P : Type*} {S : Type} [Fintype «ι»] [Fintype I]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
local notation "X" => E n
variable {Kθ : Set P} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i : «ι»}
  {F : M → E (criticalDim n)} {σ : ℝ} {«D» : NormalMeanChart S k F (site.chart i) σ}
  {A : (z : «D».domain) → PhysicalMeanCover «D» z.1 z.2 Kθ}
  {G : SpatialGaussianFamily A I}
  (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
  {a : I} {t : MeanIntensityField A}

private theorem cutSlot_zero_off {J : Type*} [Fintype J] (m : PolynomialMark J n (criticalDim n))
    (χ : X → ℝ) (coord : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (multi : J → Fin n → ℕ)
    (ρ : ℝ) (y u v : X) (off : ρ • y ∉ tsupport χ) :
    m.cutSlot χ coord grade multi ρ y u v = 0 := by
  let amp := m.chartAmplitude χ coord grade multi true
  have scaleCont : Continuous (fun w : X ↦ ρ • w) := continuous_const_smul ρ
  have outside : ∀ᶠ w in 𝓝 y, ρ • w ∉ tsupport χ :=
    (scaleCont.continuousAt (x := y)).preimage_mem_nhds
      ((isClosed_tsupport χ).isOpen_compl.mem_nhds off)
  have vanish (im : Bool) : amp im ρ =ᶠ[𝓝 y] fun _ ↦ 0 := by
    filter_upwards [outside] with w hw
    simp [amp,PolynomialMark.chartAmplitude,image_eq_zero_of_notMem_tsupport hw]
  change m.weight * kernel m.frequency (amp false ρ) (amp true ρ) m.width y u v = 0
  simp [kernel,realRow,imagRow,envelopeRow,(vanish false).fderiv_eq (𝕜 := ℝ),
    (vanish true).fderiv_eq (𝕜 := ℝ),(vanish false).eq_of_nhds,(vanish true).eq_of_nhds]

/-- The positive-width mother, evaluated at its shifted physical center, reads the
two original Hermitian slots against the fixed angle law. Only offsets on the support
of the actual growing cutoff need to lie in the coefficient buffer. -/
theorem SpatialGaussianFamily.Coefficients.physicalAmplitude_cutSlot
    (E₁ : G.Coefficients a t) {d : ℝ} (hd : d ∈ Ioc 0 (G.plan a).cap)
    (z y u v : X) (hz : z ∈ (site.chart i).target)
    (covered : (G.radius a d) • y ∈ tsupport (G.menu a).cutoff → (d,z-d • y) ∈ E₁.buffer) :
    let L := G.mother pol a
    let g := G.menu a
    L.transport ((L.atNativeCenter z).physicalAmplitude t y d) («D».stress.symm (symmetricSquareProduct X u v)) =
      ∫ θ : ↥Kθ, (weightedGaussianMark (E₁.density (θ.val,(d,z-d • y))) (E₁.raw (θ.val,(d,z-d • y)))).cutSlot
        g.cutoff g.coordinate g.grade g.multi (G.radius a d) y u v ∂G.law₀ := by
  classical
  intro L g
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  let x := z-d • y
  let ρ := G.radius a d
  let q := «D».stress.symm (symmetricSquareProduct X u v)
  let W := fun θ : ↥Kθ ↦ L.transport (L.physicalKernel x y θ d)
  let τ := L.siteIntensity t x * L.centerJacobian x
  have observe : x+d • y ∈ (site.chart i).target := by simpa only [x,sub_add_cancel] using hz
  have moved : (L.atNativeCenter z).shiftedCenter y d = x := by
    change z+d • (-y) = z-d • y
    rw [smul_neg,sub_eq_add_neg]
  have source : L.transport ((L.atNativeCenter z).physicalAmplitude t y d) =
      τ • ∫ θ, W θ ∂L.siteLaw x := by
    unfold MaterialPrimarySource.physicalAmplitude
    rw [moved]
    change L.transport (τ • ∫ θ, L.physicalKernel x y θ d ∂L.siteLaw x) = _
    rw [map_smul,← L.transport.integral_comp_comm]
  have physical (active : x ∈ (G.plan a).tube.centerWindow) (θ : ↥Kθ) (u' v' : X) :
      W θ («D».stress.symm (symmetricSquareProduct X u' v')) =
        (g.mark θ (d,x)).cutSlot g.cutoff g.coordinate g.grade g.multi ρ y u' v' := by
    dsimp only [W,MaterialPrimarySource.physicalKernel]
    rw [L.transport.apply_symm_apply]
    change (if x ∈ (G.plan a).tube.centerWindow then _ else (0:ℝ)) * _ = _
    rw [if_pos active]
    exact (G.plan a).actual_slot («D» := «D») hd active y u' v' θ observe
  rw [source]
  by_cases onBody : ρ • y ∈ tsupport g.cutoff
  · have hbuf : (d,x) ∈ E₁.buffer := covered onBody
    let z₀ : «D».domain := ⟨x,E₁.inside _ hbuf⟩
    let slot := fun (p : P) (u' v' : X) ↦ (E₁.raw (p,(d,x))).cutSlot
      g.cutoff g.coordinate g.grade g.multi ρ y u' v'
    have smooth (u' v' : X) : ContDiff ℝ ∞ (fun p ↦ slot p u' v') :=
      (PolynomialMark.cutSlot_joint E₁.raw E₁.smooth g.cutoff g.regularCutoff g.coordinate g.grade
        g.multi (fun _ ↦ ρ) contDiff_const u' v').comp
          ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
    have read (θ : ↥Kθ) (u' v' : X) : W θ («D».stress.symm (symmetricSquareProduct X u' v')) =
        slot θ.val u' v' := by
      dsimp only [slot]
      rw [E₁.marks _ hbuf θ]
      exact physical (E₁.placed _ hbuf) θ u' v'
    have recon (θ : ↥Kθ) : W θ = «D».ofNativeSlots (fun j : Fin n × Fin n ↦
        slot θ.val (nativeSlotBasis n j.1) (nativeSlotBasis n j.2)) := by
      have slots : «D».nativeSlotMap (W θ) = fun j : Fin n × Fin n ↦
          slot θ.val (nativeSlotBasis n j.1) (nativeSlotBasis n j.2) :=
        funext fun j ↦ read θ _ _
      rw [← slots,«D».ofNativeSlots_read]
    have reg : Continuous W := by
      have eq := funext recon
      rw [eq]
      apply «D».ofNativeSlots.continuous.comp
      exact continuous_pi fun j ↦ ((smooth _ _).continuous.comp continuous_subtype_val)
    let law := L.siteLaw x
    have law_eq : law = G.law₀.withDensity (fun θ ↦ (G.weights a x θ : ENNReal)) := G.mother_law pol a z₀
    letI : IsFiniteMeasure law := by
      rw [law_eq]
      exact compactMaterialHaar_weight_finite G.law₀ _ (G.weightsContinuous a x)
    have int : Integrable W law := reg.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
    change τ * (∫ θ, W θ ∂law) q = _
    rw [ContinuousLinearMap.integral_apply int q,law_eq,
      integral_withDensity_eq_integral_smul₀ (G.weightsContinuous a x).aemeasurable,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with θ
    change τ * ((G.weights a x θ : ℝ) * W θ q) = _
    rw [weightedGaussianMark_slot,E₁.certified (d,x) hbuf θ]
    have val : τ = t z₀ (G.labels z₀ a).1 (G.labels z₀ a).2 * G.jacobian a x :=
      congrArg (fun b : ℝ ↦ b * G.jacobian a x) (G.mother_intensity pol a z₀ t)
    change τ * ((G.weights a x θ : ℝ) * W θ q) =
      ((t z₀ (G.labels z₀ a).1 (G.labels z₀ a).2 * G.jacobian a x) * (G.weights a x θ : ℝ)) * slot θ.val u v
    rw [← val, ← read θ u v]
    exact (mul_assoc τ (G.weights a x θ : ℝ) (W θ q)).symm
  · have zero (θ : ↥Kθ) : W θ = 0 := by
      by_cases active : x ∈ (G.plan a).tube.centerWindow
      · apply «D».nativeSlotMap_injective
        funext j
        change W θ («D».stress.symm (symmetricSquareProduct X (nativeSlotBasis n j.1) (nativeSlotBasis n j.2))) = 0
        rw [physical active]
        exact cutSlot_zero_off _ _ _ _ _ _ _ _ _ onBody
      · dsimp only [W,MaterialPrimarySource.physicalKernel]
        rw [L.transport.apply_symm_apply]
        change (if x ∈ (G.plan a).tube.centerWindow then _ else (0:ℝ)) • _ = _
        rw [if_neg active,zero_smul]
    rw [show W = fun _ ↦ 0 from funext zero,integral_zero,smul_zero]
    symm
    change (∫ θ : ↥Kθ, (weightedGaussianMark _ _).cutSlot _ _ _ _ _ _ _ _ ∂G.law₀) = 0
    exact integral_eq_zero_of_ae (ae_of_all _ fun θ ↦ cutSlot_zero_off _ _ _ _ _ _ _ _ _ onBody)

/-- Uniform placement of the same positive-width reading on a compact set of observing
centers. The flight uses the ratio of the actual width to its actual cutoff scale. -/
theorem SpatialGaussianFamily.Coefficients.exists_physicalAmplitude_cutSlot
    (E₁ : G.Coefficients a t) (centers : Set X) (compact : IsCompact centers) (inside : centers ⊆ «D».domain) :
    ∃ r > 0, r ≤ (G.plan a).cap ∧ ∃ b > 0, ∀ d ∈ Ioc (0:ℝ) r,
      G.radius a d ≠ 0 → |d / G.radius a d| ≤ b → ∀ z ∈ centers, ∀ y u v : X,
      let L := G.mother pol a
      let g := G.menu a
      L.transport ((L.atNativeCenter z).physicalAmplitude t y d) («D».stress.symm (symmetricSquareProduct X u v)) =
        ∫ θ : ↥Kθ, (weightedGaussianMark (E₁.density (θ.val,(d,z-d • y))) (E₁.raw (θ.val,(d,z-d • y)))).cutSlot
          g.cutoff g.coordinate g.grade g.multi (G.radius a d) y u v ∂G.law₀ := by
  obtain ⟨r,hr,cap,K,_,cover,buffer,_⟩ := E₁.exists_buffered_angular_menu centers compact inside
  obtain ⟨tube⟩ := exists_gaussianSourceTube centers (tsupport (G.menu a).cutoff) (interior K)
    compact (G.menu a).compactCutoff isOpen_interior cover
  refine ⟨r,hr,cap,tube.cap,tube.positive,?_⟩
  intro d hd radius flight z hz y u v
  apply E₁.physicalAmplitude_cutSlot pol ⟨hd.1,hd.2.trans cap⟩ z y u v («D».inside (inside hz))
  intro support
  have moved := tube.flight (-(d / G.radius a d)) (by simpa only [abs_neg] using flight)
    z (tube.centers hz) ((G.radius a d) • y) support
  rw [smul_smul,neg_mul,div_mul_cancel₀ _ radius,neg_smul,← sub_eq_add_neg] at moved
  exact buffer ⟨⟨by linarith [hd.1,hr],hd.2⟩,interior_subset moved⟩

/-- On the owner chart, the zeroth material grade used by the placed normal mean and
the positive-width center and angle integral give the right component jet of the
registered quadrature. All sources keep their actual cutoffs and original laws. -/
theorem SpatialGaussianFamily.exists_registered_center_mean_right_jet
    (T : SymmetricTensorSection (I := 𝓘(ℝ,X)) (M := M)) (scalar : ℝ)
    (centers : Set X) (compact : IsCompact centers) (inside : centers ⊆ «D».domain) :
    let intensity := (constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1)
      scalar (G.table pol).operator 0).2
    (∀ a : I, G.Coefficients a intensity) →
    let mother := G.mother pol
    let weight := fun (a : I) (d : ℝ) (x : X) (θ : ↥Kθ) ↦
      ((mother a).siteIntensity intensity x * (mother a).centerJacobian x) * (mother a).scalar d x 0 θ
    let family := fun (a : I) (d : ℝ) (x : X) ↦ ((G.plan a).family d x).reweight (weight a d x)
    let ν := fun d : ℝ ↦ ENNReal.ofReal ((d^n)⁻¹) • (volume : Measure X)
    let mean := fun (d : ℝ) (y : X) ↦ ∑ a : I, ∫ x : X, ∫ θ : ↥Kθ,
      (family a d x).chartMean (site.chart i) θ y ∂((mother a).siteLaw x) ∂(ν d)
    let lead := fun y : X ↦ normalMeanStressReader «D».stress
      («D».primaryMeanLeadingOnChart A (G.table pol) T scalar y)
    ∃ r > 0, (∀ a, r ≤ (G.plan a).cap) ∧ ∃ flight > 0,
      ∀ m N : ℕ, ∃ C ≥ 0, ∀ d ∈ Ioc (0:ℝ) r,
        (∀ a, G.radius a d ∈ Ioc (0:ℝ) 1 ∧ |d / G.radius a d| ≤ flight) →
        (∀ a, ∀ᵐ x ∂(ν d), ∀ᵐ θ ∂((mother a).siteLaw x), 0 ≤ weight a d x θ) →
        ∀ z ∈ centers, ∀ j ≤ m, ∀ δ ≥ 0, ∀ u v : X,
          Nonempty (QuarticComponentJet (fun y ↦ lead y u v - mean d y u v) z j δ
            ((δ^j * (C * (d + ∑ a, (G.radius a d)^N))) * (‖u‖ * ‖v‖))) := by
  classical
  intro intensity coeff mother weight family ν mean lead
  obtain ⟨r,hr,cap,flight,hflight,buy⟩ :=
    G.exists_table_mean_jet_remainder pol intensity coeff centers compact inside
  refine ⟨r,hr,cap,flight,hflight,?_⟩
  intro m N
  obtain ⟨C,hC,price⟩ := buy m N
  refine ⟨C,hC,?_⟩
  intro d hd radii positive
  let physical := fun (a : I) (y : X) ↦
    ((normalMeanStressReader «D».stress).comp (G.transport a).toContinuousLinearMap)
      (∫ off : X, ((mother a).atNativeCenter y).physicalAmplitude intensity off d ∂(mother a).nativeMeasure)
  have same (a : I) (y : X) :
      (∫ x : X, ∫ θ : ↥Kθ, (family a d x).chartMean (site.chart i) θ y
        ∂((mother a).siteLaw x) ∂(ν d)) = physical a y :=
    congrFun (G.mother_centerIntegral_eq_native_physicalAmplitude_of_ae_nonneg pol a intensity
      ⟨d,hd.1⟩ (positive a)) y
  have center : mean d = fun y ↦ ∑ a, physical a y := by
    funext y
    exact Finset.sum_congr rfl fun a _ ↦ same a y
  intro z hz j hj δ hδ u v
  obtain ⟨regular,bound⟩ := price d hd radii z hz
  rw [center]
  refine quadrature_bilinear_jet (O := Set.univ)
    (f := fun y ↦ lead y - ∑ a, physical a y) isOpen_univ (mem_univ z)
    (regular.of_le (by simp)).contDiffWithinAt hδ ?_ u v
  exact mul_le_mul_of_nonneg_left (bound j hj) (pow_nonneg hδ j)

variable (G)

/-- Center change of variables on an observation domain. A sign is needed only for
offsets in the support of the actual cutoff at the selected positive width. -/
theorem SpatialGaussianFamily.mother_centerIntegral_eqOn_native_physicalAmplitude_of_cutoff_sign
    (a : I) (t : MeanIntensityField A) (d : {s : ℝ // 0 < s}) (cap : (d : ℝ) ≤ (G.plan a).cap)
    (O : Set X) (chart : O ⊆ (site.chart i).target) :
    let L := G.mother pol a
    let weight := fun (x : X) (θ : ↥Kθ) ↦
      (L.siteIntensity t x * L.centerJacobian x) * L.scalar (d : ℝ) x 0 θ
    let family := fun x : X ↦ ((G.plan a).family (d : ℝ) x).reweight (weight x)
    let ν : Measure X := ENNReal.ofReal (((d : ℝ)^n)⁻¹) • volume
    let read := (normalMeanStressReader «D».stress).comp L.transport.toContinuousLinearMap
    (∀ z ∈ O, ∀ᵐ x ∂ν, ∀ᵐ θ ∂(L.siteLaw x),
      G.radius a d • siteOffset d z x ∈ tsupport (G.menu a).cutoff → 0 ≤ weight x θ) →
    EqOn (fun z : X ↦ ∫ x : X, ∫ θ : ↥Kθ, (family x).chartMean (site.chart i) θ z ∂(L.siteLaw x) ∂ν)
      (fun z : X ↦ read (∫ y, (L.atNativeCenter z).physicalAmplitude t y d ∂L.nativeMeasure)) O := by
  classical
  intro L weight family ν read sign
  apply centerIntegral_eqOn_of_source_sign G pol a t d O
  intro z hz
  filter_upwards [sign z hz] with x h
  filter_upwards [h] with θ paid
  let y := siteOffset (d : ℝ) z x
  by_cases active : G.radius a d • y ∈ tsupport (G.menu a).cutoff
  · exact Or.inl (paid active)
  right
  have hit : x + (d : ℝ) • y ∈ (site.chart i).target := by
    change x + (d : ℝ) • ((d : ℝ)⁻¹ • (z-x)) ∈ _
    rw [smul_smul,mul_inv_cancel₀ d.2.ne',one_smul,show x + (z-x) = z by abel]
    exact chart hz
  apply L.transport.injective
  rw [map_zero]
  apply «D».nativeSlotMap_injective
  funext j
  change L.transport (L.physicalKernel x y θ d)
    («D».stress.symm (symmetricSquareProduct X (nativeSlotBasis n j.1) (nativeSlotBasis n j.2))) = 0
  dsimp only [MaterialPrimarySource.physicalKernel]
  rw [L.transport.apply_symm_apply]
  change (if x ∈ (G.plan a).tube.centerWindow then _ else (0:ℝ)) * _ = 0
  split_ifs with placed
  · exact ((G.plan a).actual_slot («D» := «D») ⟨d.2,cap⟩ placed y (nativeSlotBasis n j.1)
      (nativeSlotBasis n j.2) θ hit).trans (cutSlot_zero_off _ _ _ _ _ _ _ _ _ active)
  · rw [zero_mul]

/-- Realize the entire finite material history as one placed normal field at the
evaluation width. The vanishing on the row kernel holds for every signed grade. -/
theorem SpatialGaussianFamily.exists_placed_history_normal_reading
    (T : SymmetricTensorSection (I := 𝓘(ℝ,X)) (M := M)) (scalar : ℝ) (degree : ℕ)
    (reg : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) «D».domain)
    (chart : site.chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M)
    (cut : X → ℝ) (hc : ContDiffOn ℝ ∞ cut «D».domain)
    (outside : ∀ x ∈ «D».domain, x ∉ «D».support → cut x = 0) :
    let tab := G.table pol
    let stages := constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) scalar tab.operator
    (∀ (j : Fin (degree+1)) (a : I), G.Coefficients a (stages (degree-j.val)).2) →
    ∀ d : ℝ,
      let w := fun x : X ↦ ∑ l ∈ Finset.range (degree+1),
        d^l • «D».materialMeanDifference A tab T scalar l x
      ContDiffOn ℝ ∞ w «D».domain ∧ ∃ V : QuarticMeanField n M, tsupport V.field ⊆ (site.chart i).symm '' «D».support ∧
        NormalMeanReading F (site.chart i) σ V «D».domain
          (fun u v x ↦ -(cut x * w x («D».stress.symm (symmetricSquareProduct X u v)))) := by
  classical
  intro tab stages coeff d w
  have data (l : ℕ) (hl : l ≤ degree) (a : I) : G.Coefficients a (stages l).2 := by
    let j : Fin (degree+1) := ⟨degree-l,by omega⟩
    have index : degree-j.val = l := by dsimp [j]; omega
    simpa only [index] using coeff j a
  have smooth (l : ℕ) (hl : l ≤ degree) :
      ContDiffOn ℝ ∞ («D».materialMeanDifference A tab T scalar l) «D».domain := by
    cases l with
    | zero => exact (G.exists_zero_difference_price_of_chartTensor pol T scalar (data 0 hl) 0 reg).1
    | succ l =>
      exact (G.exists_positive_difference_price pol T scalar l
        (fun j a ↦ data (l+1-j.val) ((Nat.sub_le _ _).trans hl) a) 0).1
  have hw : ContDiffOn ℝ ∞ w «D».domain := ContDiffOn.sum (s := Finset.range (degree+1)) fun l hl ↦
    (smooth l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).const_smul (d^l)
  let placed := «D».withPrimaryDifference w cut hw hc outside
  obtain ⟨V,support,germ⟩ := placed.exists_placed chart
  refine ⟨hw,V,support,?_⟩
  apply NormalMeanReading.active placed Subset.rfl (fun x hx ↦ (germ x hx).self_of_nhds)
  intro x hx s hs
  have vanish : w x s = 0 := by
    simp only [w,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      «D».materialMeanDifference_kills_kernel A tab T scalar _ x hx s hs,mul_zero,Finset.sum_const_zero]
  change -(cut x * w x s) = 0
  rw [vanish,mul_zero,neg_zero]

private theorem placed_mean_component_jet
    (T : SymmetricTensorSection (I := 𝓘(ℝ,X)) (M := M)) (V : QuarticMeanField n M)
    (chart : site.chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M)
    (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E (criticalDim n)) ∞ F) (slope : σ ≠ 0)
    (cut : X → ℝ) (w phys : X → StrongDual ℝ S) (mean : X → ChartForm X)
    (reading : NormalMeanReading F (site.chart i) σ V «D».domain
      (fun u v x ↦ -(cut x * w x («D».stress.symm (symmetricSquareProduct X u v)))))
    {O : Set X} (openO : IsOpen O) (center : EqOn mean (fun x ↦ normalMeanStressReader «D».stress (phys x)) O)
    {z : X} (hz : z ∈ «D».domain) (hzO : z ∈ O) (plateau : cut =ᶠ[𝓝 z] fun _ ↦ 1)
    (j : ℕ) {δ fee : ℝ} (hδ : 0 ≤ δ) (u v : X) :
    let residual := fun x : X ↦ phys x - («D».readGlobalMeanTensor T x + w x)
    ContDiffAt ℝ ∞ residual z → ‖iteratedFDeriv ℝ j residual z‖ ≤ fee →
    Nonempty (QuarticComponentJet (fun x ↦ quarticPacketComponent (site.chart i) u v T.val x -
      quarticPacketComponent (site.chart i) u v (linearStrain (I := 𝓘(ℝ,X)) σ F V.field) x - mean x u v)
      z j δ ((δ^j * (‖normalMeanStressReader «D».stress‖*fee)) * (‖u‖*‖v‖))) := by
  classical
  intro residual regResidual bound
  let read := normalMeanStressReader «D».stress
  let raw := fun x : X ↦ «D».readGlobalMeanTensor T x + w x - phys x
  let error := fun x : X ↦ chartTensorField (site.chart i) T.val x -
    chartTensorField (site.chart i) (linearStrain (I := 𝓘(ℝ,X)) σ F V.field) x - mean x
  have hit := «D».openDomain.mem_nhds hz
  have germ : error =ᶠ[𝓝 z] fun x ↦ read (raw x) := by
    filter_upwards [hit,plateau,openO.mem_nhds hzO] with x hx hcut hxO
    ext p q
    change quarticPacketComponent (site.chart i) p q T.val x -
      quarticPacketComponent (site.chart i) p q (linearStrain (I := 𝓘(ℝ,X)) σ F V.field) x -
      mean x p q = _
    rw [center hxO,reading.eq_strain smooth chart slope «D».openDomain x hx p q,hcut,one_mul,
      ← «D».readGlobalMeanTensor_slot T x p q]
    let v₀ := «D».stress.symm (symmetricSquareProduct X p q)
    change («D».readGlobalMeanTensor T x) v₀ - -(w x v₀) - phys x v₀ =
      ((«D».readGlobalMeanTensor T x) v₀ + w x v₀) - phys x v₀
    rw [sub_neg_eq_add]
  have flip : raw = fun x ↦ -residual x := funext fun _ ↦ (neg_sub _ _).symm
  rw [flip] at germ
  have smoothError : ContDiffAt ℝ ∞ error z :=
    (read.contDiff.comp_contDiffAt z regResidual.neg).congr_of_eventuallyEq germ
  have transported : ‖iteratedFDeriv ℝ j error z‖ ≤ ‖read‖*fee := by
    rw [(germ.iteratedFDeriv ℝ j).eq_of_nhds]
    change ‖iteratedFDeriv ℝ j (read ∘ (-residual)) z‖ ≤ ‖read‖ * fee
    have negReg : ContDiffAt ℝ ∞ (-residual) z := regResidual.neg
    rw [read.iteratedFDeriv_comp_left (f := -residual) negReg (i := j) (by simp)]
    apply (read.norm_compContinuousMultilinearMap_le _).trans
    rw [iteratedFDeriv_neg_apply,norm_neg]
    exact mul_le_mul_of_nonneg_left bound (ContinuousLinearMap.opNorm_nonneg read)
  exact quadrature_bilinear_jet (O := Set.univ) (f := error) isOpen_univ (mem_univ z)
    (smoothError.of_le (by simp)).contDiffWithinAt hδ
    (mul_le_mul_of_nonneg_left transported (pow_nonneg hδ j)) u v

/-- On a plateau of the placed normal, the observed target minus its actual strain
and the positive-width primary has the full finite-history remainder at each
observation order through the prescribed bound. The square root is taken only after summing the signed intensity grades. -/
theorem SpatialGaussianFamily.exists_placed_history_center_mean_jet_of_cutoff_sign
    (T : SymmetricTensorSection (I := 𝓘(ℝ,X)) (M := M)) (scalar : ℝ) (degree : ℕ)
    (reg : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) «D».domain)
    (chart : site.chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M)
    (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E (criticalDim n)) ∞ F) (slope : σ ≠ 0)
    (cut : X → ℝ) (hc : ContDiffOn ℝ ∞ cut «D».domain)
    (outside : ∀ x ∈ «D».domain, x ∉ «D».support → cut x = 0)
    (centers : Set X) (compact : IsCompact centers) (inside : centers ⊆ «D».domain)
    (O : Set X) (openO : IsOpen O) (inChart : O ⊆ (site.chart i).target) (observe : centers ⊆ O) :
    let tab := G.table pol
    let stages := constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) scalar tab.operator
    (∀ (j : Fin (degree+1)) (a : I), G.Coefficients a (stages (degree-j.val)).2) →
    let packet := fun (d : ℝ) z b l ↦ ∑ j : Fin (degree+1), d^j.val * (stages j.val).2 z b l
    let L := G.mother pol
    let weight := fun (a : I) (d : ℝ) (x : X) (θ : ↥Kθ) ↦
      ((L a).siteIntensity (packet d) x * (L a).centerJacobian x) * (L a).scalar d x 0 θ
    let family := fun (a : I) (d : ℝ) (x : X) ↦ ((G.plan a).family d x).reweight (weight a d x)
    let ν := fun d : ℝ ↦ ENNReal.ofReal ((d^n)⁻¹) • (volume : Measure X)
    let mean := fun (d : ℝ) (x : X) ↦ ∑ a : I, ∫ y : X, ∫ θ : ↥Kθ,
      (family a d y).chartMean (site.chart i) θ x ∂((L a).siteLaw y) ∂(ν d)
    ∃ V : ℝ → QuarticMeanField n M, (∀ d, tsupport (V d).field ⊆ (site.chart i).symm '' «D».support) ∧
    ∃ r > 0, (∀ a, r ≤ (G.plan a).cap) ∧ ∃ flight > 0,
      ∀ m N : ℕ, ∃ C ≥ 0, ∀ d ∈ Ioc (0:ℝ) r,
        (∀ a, G.radius a d ∈ Ioc (0:ℝ) 1 ∧ |d/G.radius a d| ≤ flight) →
        (∀ a, ∀ z ∈ O, ∀ᵐ x ∂(ν d), ∀ᵐ θ ∂((L a).siteLaw x),
          G.radius a d • siteOffset d z x ∈ tsupport (G.menu a).cutoff → 0 ≤ weight a d x θ) →
        ∀ z ∈ centers, cut =ᶠ[𝓝 z] (fun _ ↦ 1) → ∀ j ≤ m, ∀ δ ≥ 0, ∀ u v : X,
            Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart i) u v T.val y -
              quarticPacketComponent (site.chart i) u v (linearStrain (I := 𝓘(ℝ,X)) σ F (V d).field) y -
              mean d y u v) z j δ ((δ^j * (C*(d^(degree+1)+∑ a, (G.radius a d)^N)))*(‖u‖*‖v‖))) := by
  classical
  intro tab stages coeff packet L weight family ν mean
  choose V support reading using fun d : ℝ ↦
    (G.exists_placed_history_normal_reading pol T scalar degree reg chart cut hc outside coeff d).2
  refine ⟨V,support,?_⟩
  obtain ⟨r,hr,cap,s,hs,buy⟩ :=
    G.exists_constructed_history_continuum_jet_remainder pol T scalar degree coeff centers compact inside
  let read := normalMeanStressReader «D».stress
  refine ⟨r,hr,cap,s,hs,?_⟩
  intro m N
  obtain ⟨C,hC,paid⟩ := buy m N
  refine ⟨‖read‖*C,mul_nonneg (ContinuousLinearMap.opNorm_nonneg read) hC,?_⟩
  intro d hd radii positive
  let phys := fun x : X ↦ ∑ a : I, (G.transport a)
    (∫ y, ((L a).atNativeCenter x).physicalAmplitude (packet d) y d ∂(L a).nativeMeasure)
  let w := fun x : X ↦ ∑ l ∈ Finset.range (degree+1), d^l • «D».materialMeanDifference A tab T scalar l x
  have center : EqOn (mean d) (fun x ↦ read (phys x)) O := by
    intro x hx
    dsimp only [mean,phys]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact G.mother_centerIntegral_eqOn_native_physicalAmplitude_of_cutoff_sign pol a (packet d)
      ⟨d,hd.1⟩ (hd.2.trans (cap a)) O inChart (positive a) hx
  intro z hz plateau j hj δ hδ u v
  obtain ⟨_,regular,bound⟩ := paid d hd radii ⟨z,inside hz⟩ hz
  simpa only [mul_assoc] using placed_mean_component_jet («D» := «D») T (V d) chart smooth slope cut w phys (mean d)
    (reading d) openO center (inside hz) (observe hz) plateau j hδ u v regular (bound j hj)

/-- On a plateau of the placed normal, the observed target minus its actual strain
and the positive-width primary has the full finite-history remainder at observation
order zero. The square root is taken only after summing the signed intensity grades. -/
theorem SpatialGaussianFamily.exists_placed_history_center_mean_value_jet_of_cutoff_sign
    (T : SymmetricTensorSection (I := 𝓘(ℝ,X)) (M := M)) (scalar : ℝ) (degree : ℕ)
    (reg : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) «D».domain)
    (chart : site.chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M)
    (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E (criticalDim n)) ∞ F) (slope : σ ≠ 0)
    (cut : X → ℝ) (hc : ContDiffOn ℝ ∞ cut «D».domain)
    (outside : ∀ x ∈ «D».domain, x ∉ «D».support → cut x = 0)
    (centers : Set X) (compact : IsCompact centers) (inside : centers ⊆ «D».domain)
    (O : Set X) (openO : IsOpen O) (inChart : O ⊆ (site.chart i).target) (observe : centers ⊆ O) :
    let tab := G.table pol
    let stages := constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) scalar tab.operator
    (∀ (j : Fin (degree+1)) (a : I), G.Coefficients a (stages (degree-j.val)).2) →
    let packet := fun (d : ℝ) z b l ↦ ∑ j : Fin (degree+1), d^j.val * (stages j.val).2 z b l
    let L := G.mother pol
    let weight := fun (a : I) (d : ℝ) (x : X) (θ : ↥Kθ) ↦
      ((L a).siteIntensity (packet d) x * (L a).centerJacobian x) * (L a).scalar d x 0 θ
    let family := fun (a : I) (d : ℝ) (x : X) ↦ ((G.plan a).family d x).reweight (weight a d x)
    let ν := fun d : ℝ ↦ ENNReal.ofReal ((d^n)⁻¹) • (volume : Measure X)
    let mean := fun (d : ℝ) (x : X) ↦ ∑ a : I, ∫ y : X, ∫ θ : ↥Kθ,
      (family a d y).chartMean (site.chart i) θ x ∂((L a).siteLaw y) ∂(ν d)
    ∃ r > 0, (∀ a, r ≤ (G.plan a).cap) ∧ ∃ flight > 0,
      ∀ N : ℕ, ∃ C ≥ 0, ∀ d ∈ Ioc (0:ℝ) r,
        (∀ a, G.radius a d ∈ Ioc (0:ℝ) 1 ∧ |d/G.radius a d| ≤ flight) →
        (∀ a, ∀ z ∈ O, ∀ᵐ x ∂(ν d), ∀ᵐ θ ∂((L a).siteLaw x),
          G.radius a d • siteOffset d z x ∈ tsupport (G.menu a).cutoff → 0 ≤ weight a d x θ) →
        ∃ V : QuarticMeanField n M, tsupport V.field ⊆ (site.chart i).symm '' «D».support ∧
          ∀ z ∈ centers, cut =ᶠ[𝓝 z] (fun _ ↦ 1) → ∀ δ ≥ 0, ∀ u v : X,
            Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart i) u v T.val y -
              quarticPacketComponent (site.chart i) u v (linearStrain (I := 𝓘(ℝ,X)) σ F V.field) y -
              mean d y u v) z 0 δ ((C*(d^(degree+1)+∑ a, (G.radius a d)^N))*(‖u‖*‖v‖))) := by
  classical
  intro tab stages coeff packet L weight family ν mean
  obtain ⟨V,support,r,hr,cap,s,hs,buy⟩ := G.exists_placed_history_center_mean_jet_of_cutoff_sign pol T scalar degree
    reg chart smooth slope cut hc outside centers compact inside O openO inChart observe coeff
  refine ⟨r,hr,cap,s,hs,?_⟩
  intro N
  obtain ⟨C,hC,paid⟩ := buy 0 N
  refine ⟨C,hC,?_⟩
  intro d hd radii positive
  have jets := paid d hd radii positive
  refine ⟨V d,support d,?_⟩
  intro z hz plateau δ hδ u v
  simpa only [pow_zero,one_mul] using jets z hz plateau 0 le_rfl δ hδ u v

/-- The same placed history estimate for a primary whose full reweighting is
nonnegative almost everywhere on the original center and angle laws. -/
theorem SpatialGaussianFamily.exists_placed_history_center_mean_value_jet
    (T : SymmetricTensorSection (I := 𝓘(ℝ,X)) (M := M)) (scalar : ℝ) (degree : ℕ)
    (reg : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) «D».domain)
    (chart : site.chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M)
    (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E (criticalDim n)) ∞ F) (slope : σ ≠ 0)
    (cut : X → ℝ) (hc : ContDiffOn ℝ ∞ cut «D».domain)
    (outside : ∀ x ∈ «D».domain, x ∉ «D».support → cut x = 0)
    (centers : Set X) (compact : IsCompact centers) (inside : centers ⊆ «D».domain) :
    let tab := G.table pol
    let stages := constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) scalar tab.operator
    (∀ (j : Fin (degree+1)) (a : I), G.Coefficients a (stages (degree-j.val)).2) →
    let packet := fun (d : ℝ) z b l ↦ ∑ j : Fin (degree+1), d^j.val * (stages j.val).2 z b l
    let L := G.mother pol
    let weight := fun (a : I) (d : ℝ) (x : X) (θ : ↥Kθ) ↦
      ((L a).siteIntensity (packet d) x * (L a).centerJacobian x) * (L a).scalar d x 0 θ
    let family := fun (a : I) (d : ℝ) (x : X) ↦ ((G.plan a).family d x).reweight (weight a d x)
    let ν := fun d : ℝ ↦ ENNReal.ofReal ((d^n)⁻¹) • (volume : Measure X)
    let mean := fun (d : ℝ) (x : X) ↦ ∑ a : I, ∫ y : X, ∫ θ : ↥Kθ,
      (family a d y).chartMean (site.chart i) θ x ∂((L a).siteLaw y) ∂(ν d)
    ∃ r > 0, (∀ a, r ≤ (G.plan a).cap) ∧ ∃ flight > 0,
      ∀ N : ℕ, ∃ C ≥ 0, ∀ d ∈ Ioc (0:ℝ) r,
        (∀ a, G.radius a d ∈ Ioc (0:ℝ) 1 ∧ |d/G.radius a d| ≤ flight) →
        (∀ a, ∀ᵐ x ∂(ν d), ∀ᵐ θ ∂((L a).siteLaw x), 0 ≤ weight a d x θ) →
        ∃ V : QuarticMeanField n M, tsupport V.field ⊆ (site.chart i).symm '' «D».support ∧
          ∀ z ∈ centers, cut =ᶠ[𝓝 z] (fun _ ↦ 1) → ∀ δ ≥ 0, ∀ u v : X,
            Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart i) u v T.val y -
              quarticPacketComponent (site.chart i) u v (linearStrain (I := 𝓘(ℝ,X)) σ F V.field) y -
              mean d y u v) z 0 δ ((C*(d^(degree+1)+∑ a, (G.radius a d)^N))*(‖u‖*‖v‖))) := by
  classical
  intro tab stages coeff packet L weight family ν mean
  obtain ⟨r,hr,cap,s,hs,buy⟩ := G.exists_placed_history_center_mean_value_jet_of_cutoff_sign pol T
    scalar degree reg chart smooth slope cut hc outside centers compact inside (site.chart i).target
    (site.chart i).open_target Subset.rfl (inside.trans «D».inside) coeff
  refine ⟨r,hr,cap,s,hs,?_⟩
  intro N
  obtain ⟨C,hC,paid⟩ := buy N
  refine ⟨C,hC,?_⟩
  intro d hd radii positive
  exact paid d hd radii (fun a _ _ ↦ (positive a).mono fun _ hx ↦ hx.mono fun _ h _ ↦ h)

private theorem exists_collar_cutoff_sign (centers K : Set X) (compact : IsCompact centers)
    (buffer : centers ⊆ interior K) (inside : K ⊆ «D».domain) :
    ∃ O : Set X, IsOpen O ∧ O ⊆ (site.chart i).target ∧ centers ⊆ O ∧ ∃ b > 0,
      ∀ d > 0, (∀ a, G.radius a d ≠ 0 ∧ |d/G.radius a d| ≤ b) → ∀ t : MeanIntensityField A,
      (∀ a (x : «D».domain), x.val ∈ K → 0 ≤ t x (G.labels x a).1 (G.labels x a).2) →
      (∀ a (x : «D».domain), x.val ∈ K → ∀ᵐ θ ∂((G.mother pol a).siteLaw x.val),
        0 ≤ G.jacobian a x.val * ((G.menu a).mark θ (d,x.val)).weight) →
      ∀ a, ∀ z ∈ O, ∀ᵐ x ∂(ENNReal.ofReal ((d^n)⁻¹) • (volume : Measure X)), ∀ᵐ θ ∂((G.mother pol a).siteLaw x),
        G.radius a d • siteOffset d z x ∈ tsupport (G.menu a).cutoff →
        0 ≤ ((G.mother pol a).siteIntensity t x * (G.mother pol a).centerJacobian x) * (G.mother pol a).scalar d x 0 θ := by
  classical
  obtain ⟨K₀,compact₀,observe,fit⟩ := exists_compact_between compact isOpen_interior buffer
  let O := interior K₀
  have chartO : O ⊆ (site.chart i).target :=
    interior_subset.trans (fit.trans (interior_subset.trans (inside.trans «D».inside)))
  let tube := fun a : I ↦ Classical.choice (exists_gaussianSourceTube K₀ (tsupport (G.menu a).cutoff)
    (interior K) compact₀ (G.menu a).compactCutoff isOpen_interior fit)
  have small : ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ a : I, b < (tube a).cap :=
    eventually_all.2 fun a ↦ (eventually_lt_nhds (tube a).positive).filter_mono nhdsWithin_le_nhds
  have above : ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b := self_mem_nhdsWithin
  obtain ⟨b,hb,travel⟩ := (above.and small).exists
  refine ⟨O,isOpen_interior,chartO,observe,b,hb,?_⟩
  intro d hd radii t strength mark
  intro a z hz
  apply ae_of_all
  intro x
  let y := siteOffset d z x
  by_cases active : G.radius a d • y ∈ tsupport (G.menu a).cutoff
  · have step : |-(d / G.radius a d)| ≤ (tube a).cap := by
      rw [abs_neg]
      exact (radii a).2.trans (travel a).le
    have moved := (tube a).flight _ step z ((tube a).centers (interior_subset hz)) _ active
    have back : z + (-(d / G.radius a d)) • (G.radius a d • y) = x := by
      rw [smul_smul,neg_mul,div_mul_cancel₀ _ (radii a).1,neg_smul,← sub_eq_add_neg]
      change z - d • (d⁻¹ • (z-x)) = x
      rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
      abel
    rw [back] at moved
    have member : x ∈ K := interior_subset moved
    let p : «D».domain := ⟨x,inside member⟩
    filter_upwards [mark a p member] with θ hθ
    intro _
    change 0 ≤ ((G.mother pol a).siteIntensity t p.val * G.jacobian a p.val) *
      (if x ∈ (G.plan a).tube.centerWindow then ((G.menu a).mark θ (d,x)).weight else 0)
    rw [G.mother_intensity pol a p t]
    split_ifs
    · rw [mul_assoc]
      exact mul_nonneg (strength a p member) hθ
    · simp only [mul_zero,le_refl]
  · exact ae_of_all _ fun _ h ↦ (active h).elim

/-- A fixed source collar supplies the two signs for the original full intensity.
The observation neighborhood and its flight cap are chosen before the tail order.
Every contributing center is transported into that collar at the actual cutoff scale. -/
theorem SpatialGaussianFamily.exists_placed_history_center_mean_jet_of_center_collar
    (T : SymmetricTensorSection (I := 𝓘(ℝ,X)) (M := M)) (scalar : ℝ) (degree : ℕ)
    (reg : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) «D».domain)
    (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E (criticalDim n)) ∞ F) (slope : σ ≠ 0)
    (cut : X → ℝ) (hc : ContDiffOn ℝ ∞ cut «D».domain)
    (outside : ∀ x ∈ «D».domain, x ∉ «D».support → cut x = 0)
    (centers K : Set X) (compact : IsCompact centers) (buffer : centers ⊆ interior K) (inside : K ⊆ «D».domain) :
    let tab := G.table pol
    let stages := constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) scalar tab.operator
    (∀ (j : Fin (degree+1)) (a : I), G.Coefficients a (stages (degree-j.val)).2) →
    let packet := fun (d : ℝ) z b l ↦ ∑ j : Fin (degree+1), d^j.val * (stages j.val).2 z b l
    let L := G.mother pol
    let weight := fun (a : I) (d : ℝ) (x : X) (θ : ↥Kθ) ↦
      ((L a).siteIntensity (packet d) x * (L a).centerJacobian x) * (L a).scalar d x 0 θ
    let family := fun (a : I) (d : ℝ) (x : X) ↦ ((G.plan a).family d x).reweight (weight a d x)
    let ν := fun d : ℝ ↦ ENNReal.ofReal ((d^n)⁻¹) • (volume : Measure X)
    let mean := fun (d : ℝ) (x : X) ↦ ∑ a : I, ∫ y : X, ∫ θ : ↥Kθ,
      (family a d y).chartMean (site.chart i) θ x ∂((L a).siteLaw y) ∂(ν d)
    ∃ V : ℝ → QuarticMeanField n M, (∀ d, tsupport (V d).field ⊆ (site.chart i).symm '' «D».support) ∧
    ∃ r > 0, (∀ a, r ≤ (G.plan a).cap) ∧ ∃ flight > 0,
      ∀ m N : ℕ, ∃ C ≥ 0, ∀ d ∈ Ioc (0:ℝ) r,
        (∀ a, G.radius a d ∈ Ioc (0:ℝ) 1 ∧ |d/G.radius a d| ≤ flight) →
        (∀ a (x : «D».domain), x.val ∈ K → 0 ≤ packet d x (G.labels x a).1 (G.labels x a).2) →
        (∀ a (x : «D».domain), x.val ∈ K → ∀ᵐ θ ∂((L a).siteLaw x.val),
          0 ≤ G.jacobian a x.val * ((G.menu a).mark θ (d,x.val)).weight) →
        ∀ z ∈ centers, cut =ᶠ[𝓝 z] (fun _ ↦ 1) → ∀ j ≤ m, ∀ δ ≥ 0, ∀ u v : X,
            Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart i) u v T.val y -
              quarticPacketComponent (site.chart i) u v (linearStrain (I := 𝓘(ℝ,X)) σ F (V d).field) y -
              mean d y u v) z j δ ((δ^j * (C*(d^(degree+1)+∑ a, (G.radius a d)^N)))*(‖u‖*‖v‖))) := by
  classical
  have chart : site.chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  intro tab stages coeff packet L weight family ν mean
  obtain ⟨O,openO,chartO,observe,b,hb,sign⟩ := exists_collar_cutoff_sign G pol centers K compact buffer inside
  have obsDomain : centers ⊆ «D».domain := buffer.trans (interior_subset.trans inside)
  obtain ⟨V,support,r,hr,cap,s,hs,buy⟩ := G.exists_placed_history_center_mean_jet_of_cutoff_sign pol T
    scalar degree reg chart smooth slope cut hc outside centers compact obsDomain O openO
    chartO observe coeff
  refine ⟨V,support,r,hr,cap,min s b,lt_min hs hb,?_⟩
  intro m N
  obtain ⟨C,hC,paid⟩ := buy m N
  refine ⟨C,hC,?_⟩
  intro d hd radii strength mark
  apply paid d hd (fun a ↦ ⟨(radii a).1,(radii a).2.trans (min_le_left ..)⟩)
  exact sign d hd.1 (fun a ↦ ⟨(radii a).1.1.ne',(radii a).2.trans (min_le_right ..)⟩)
    (packet d) strength mark

/-- A fixed source collar supplies the two signs for the original full intensity.
The observation neighborhood and its flight cap are chosen before the tail order.
Every contributing center is transported into that collar at the actual cutoff scale. -/
theorem SpatialGaussianFamily.exists_placed_history_center_mean_value_jet_of_center_collar
    (T : SymmetricTensorSection (I := 𝓘(ℝ,X)) (M := M)) (scalar : ℝ) (degree : ℕ)
    (reg : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) «D».domain)
    (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E (criticalDim n)) ∞ F) (slope : σ ≠ 0)
    (cut : X → ℝ) (hc : ContDiffOn ℝ ∞ cut «D».domain)
    (outside : ∀ x ∈ «D».domain, x ∉ «D».support → cut x = 0)
    (centers K : Set X) (compact : IsCompact centers) (buffer : centers ⊆ interior K) (inside : K ⊆ «D».domain) :
    let tab := G.table pol
    let stages := constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) scalar tab.operator
    (∀ (j : Fin (degree+1)) (a : I), G.Coefficients a (stages (degree-j.val)).2) →
    let packet := fun (d : ℝ) z b l ↦ ∑ j : Fin (degree+1), d^j.val * (stages j.val).2 z b l
    let L := G.mother pol
    let weight := fun (a : I) (d : ℝ) (x : X) (θ : ↥Kθ) ↦
      ((L a).siteIntensity (packet d) x * (L a).centerJacobian x) * (L a).scalar d x 0 θ
    let family := fun (a : I) (d : ℝ) (x : X) ↦ ((G.plan a).family d x).reweight (weight a d x)
    let ν := fun d : ℝ ↦ ENNReal.ofReal ((d^n)⁻¹) • (volume : Measure X)
    let mean := fun (d : ℝ) (x : X) ↦ ∑ a : I, ∫ y : X, ∫ θ : ↥Kθ,
      (family a d y).chartMean (site.chart i) θ x ∂((L a).siteLaw y) ∂(ν d)
    ∃ r > 0, (∀ a, r ≤ (G.plan a).cap) ∧ ∃ flight > 0,
      ∀ N : ℕ, ∃ C ≥ 0, ∀ d ∈ Ioc (0:ℝ) r,
        (∀ a, G.radius a d ∈ Ioc (0:ℝ) 1 ∧ |d/G.radius a d| ≤ flight) →
        (∀ a (x : «D».domain), x.val ∈ K → 0 ≤ packet d x (G.labels x a).1 (G.labels x a).2) →
        (∀ a (x : «D».domain), x.val ∈ K → ∀ᵐ θ ∂((L a).siteLaw x.val),
          0 ≤ G.jacobian a x.val * ((G.menu a).mark θ (d,x.val)).weight) →
        ∃ V : QuarticMeanField n M, tsupport V.field ⊆ (site.chart i).symm '' «D».support ∧
          ∀ z ∈ centers, cut =ᶠ[𝓝 z] (fun _ ↦ 1) → ∀ δ ≥ 0, ∀ u v : X,
            Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart i) u v T.val y -
              quarticPacketComponent (site.chart i) u v (linearStrain (I := 𝓘(ℝ,X)) σ F V.field) y -
              mean d y u v) z 0 δ ((C*(d^(degree+1)+∑ a, (G.radius a d)^N))*(‖u‖*‖v‖))) := by
  classical
  intro tab stages coeff packet L weight family ν mean
  obtain ⟨V,support,r,hr,cap,s,hs,buy⟩ := G.exists_placed_history_center_mean_jet_of_center_collar pol T scalar degree
    reg smooth slope cut hc outside centers K compact buffer inside coeff
  refine ⟨r,hr,cap,s,hs,?_⟩
  intro N
  obtain ⟨C,hC,paid⟩ := buy 0 N
  refine ⟨C,hC,?_⟩
  intro d hd radii strength mark
  have jets := paid d hd radii strength mark
  refine ⟨V d,support d,?_⟩
  intro z hz plateau δ hδ u v
  simpa only [pow_zero,one_mul] using jets z hz plateau 0 le_rfl δ hδ u v

/-- For a common sublinear power cutoff the same placed field has the physical
Taylor gain on a fixed interval. Both the analytic remainder and the flight into
the center collar use the actual power law of this family. -/
theorem SpatialGaussianFamily.exists_power_placed_history_center_mean_jet
    (T : SymmetricTensorSection (I := 𝓘(ℝ,X)) (M := M)) (scalar : ℝ) (degree : ℕ)
    (reg : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T.val) «D».domain)
    (smooth : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E (criticalDim n)) ∞ F) (slope : σ ≠ 0)
    (cut : X → ℝ) (hc : ContDiffOn ℝ ∞ cut «D».domain)
    (outside : ∀ x ∈ «D».domain, x ∉ «D».support → cut x = 0)
    (centers K : Set X) (compact : IsCompact centers) (buffer : centers ⊆ interior K) (inside : K ⊆ «D».domain)
    {exponent : ℝ} (positive : 0 < exponent) (small : exponent < 1)
    (radius : ∀ a (d : ℝ), 0 < d → G.radius a d = d^exponent) :
    let tab := G.table pol
    let stages := constructedMeanGrade A (fun z ↦ «D».readGlobalMeanTensor T z.1) scalar tab.operator
    (∀ (j : Fin (degree+1)) (a : I), G.Coefficients a (stages (degree-j.val)).2) →
    let packet := fun (d : ℝ) z b l ↦ ∑ j : Fin (degree+1), d^j.val * (stages j.val).2 z b l
    let L := G.mother pol
    let weight := fun (a : I) (d : ℝ) (x : X) (θ : ↥Kθ) ↦
      ((L a).siteIntensity (packet d) x * (L a).centerJacobian x) * (L a).scalar d x 0 θ
    let family := fun (a : I) (d : ℝ) (x : X) ↦ ((G.plan a).family d x).reweight (weight a d x)
    let ν := fun d : ℝ ↦ ENNReal.ofReal ((d^n)⁻¹) • (volume : Measure X)
    let mean := fun (d : ℝ) (x : X) ↦ ∑ a : I, ∫ y : X, ∫ θ : ↥Kθ,
      (family a d y).chartMean (site.chart i) θ x ∂((L a).siteLaw y) ∂(ν d)
    ∃ V : ℝ → QuarticMeanField n M, (∀ d, tsupport (V d).field ⊆ (site.chart i).symm '' «D».support) ∧
    ∃ r > 0, (∀ a, r ≤ (G.plan a).cap) ∧
      ∀ m : ℕ, ∃ C ≥ 0, ∀ d ∈ Ioc (0:ℝ) r,
        (∀ a (x : «D».domain), x.val ∈ K → 0 ≤ packet d x (G.labels x a).1 (G.labels x a).2) →
        (∀ a (x : «D».domain), x.val ∈ K → ∀ᵐ θ ∂((L a).siteLaw x.val),
          0 ≤ G.jacobian a x.val * ((G.menu a).mark θ (d,x.val)).weight) →
        ∀ z ∈ centers, cut =ᶠ[𝓝 z] (fun _ ↦ 1) → ∀ j ≤ m, ∀ δ ≥ 0, ∀ u v : X,
            Nonempty (QuarticComponentJet (fun y ↦ quarticPacketComponent (site.chart i) u v T.val y -
              quarticPacketComponent (site.chart i) u v (linearStrain (I := 𝓘(ℝ,X)) σ F (V d).field) y -
              mean d y u v) z j δ ((δ^j * (C*d^(degree+1)))*(‖u‖*‖v‖))) := by
  classical
  have chart : site.chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  intro tab stages coeff packet L weight family ν mean
  choose V support reading using fun d : ℝ ↦
    (G.exists_placed_history_normal_reading pol T scalar degree reg chart cut hc outside coeff d).2
  have obsDomain : centers ⊆ «D».domain := buffer.trans (interior_subset.trans inside)
  obtain ⟨r,hr,cap,buy⟩ :=
    G.exists_power_history_continuum_jet_remainder pol T scalar degree positive small radius coeff centers compact obsDomain
  obtain ⟨O,openO,chartO,observe,b,hb,sign⟩ := exists_collar_cutoff_sign G pol centers K compact buffer inside
  have nonzero : ∀ᶠ d in 𝓝[>] (0:ℝ), d^exponent ≠ 0 := by
    have above : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
    exact above.mono fun d hd ↦ (Real.rpow_pos_of_pos hd exponent).ne'
  obtain ⟨η,hη,flight⟩ := exists_gaussian_radius_width (ρ := fun d : ℝ ↦ d^exponent) b hb
    (gaussian_power_effective_radius small) nonzero
  refine ⟨V,support,min r η,lt_min hr hη,fun a ↦ (min_le_left ..).trans (cap a),?_⟩
  intro m
  obtain ⟨C,hC,paid⟩ := buy m
  let read := normalMeanStressReader «D».stress
  refine ⟨‖read‖*C,mul_nonneg (ContinuousLinearMap.opNorm_nonneg read) hC,?_⟩
  intro d hd strength mark
  have hd₀ : d ∈ Ioc (0:ℝ) r := ⟨hd.1,hd.2.trans (min_le_left ..)⟩
  have reaches (a : I) : G.radius a d ≠ 0 ∧ |d/G.radius a d| ≤ b := by
    rw [radius a d hd.1]
    exact ⟨(Real.rpow_pos_of_pos hd.1 exponent).ne',(flight d ⟨hd.1,hd.2.trans (min_le_right ..)⟩).2⟩
  have active := sign d hd.1 reaches (packet d) strength mark
  let phys := fun x : X ↦ ∑ a : I, (G.transport a)
    (∫ y, ((L a).atNativeCenter x).physicalAmplitude (packet d) y d ∂(L a).nativeMeasure)
  let w := fun x : X ↦ ∑ l ∈ Finset.range (degree+1), d^l • «D».materialMeanDifference A tab T scalar l x
  have center : EqOn (mean d) (fun x ↦ read (phys x)) O := by
    intro x hx
    dsimp only [mean,phys]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact G.mother_centerIntegral_eqOn_native_physicalAmplitude_of_cutoff_sign pol a (packet d)
      ⟨d,hd.1⟩ (hd₀.2.trans (cap a)) O chartO (active a) hx
  intro z hz plateau j hj δ hδ u v
  obtain ⟨_,regular,bound⟩ := paid d hd₀ ⟨z,obsDomain hz⟩ hz
  simpa only [mul_assoc] using placed_mean_component_jet («D» := «D») T (V d) chart smooth slope cut w phys (mean d)
    (reading d) openO center (obsDomain hz) (observe hz) plateau j hδ u v regular (bound j hj)

end MovingCutHermitian


section PlacedResidualJets

variable {n : ℕ}
local notation "X" => CriticalEmbedding.E n

private theorem placed_offset_jet (g : X → ℝ) (Ω : Set X)
    (op : IsOpen Ω) (reg : ContDiffOn ℝ ∞ g Ω) (c Y : X) (d : ℝ)
    (hd : 0 < d) (hit : c + d • Y ∈ Ω) (q : ℕ) :
    ‖iteratedFDeriv ℝ q (fun y ↦ g (c + d • y)) Y‖ =
      d^q * ‖iteratedFDeriv ℝ q g (c + d • Y)‖ := by
  let x := c + d • Y
  obtain ⟨χ,B,hχ,_,supp,_,openB,body,one⟩ :=
    Smoothing.exists_buffer_cutoff (inner := ({x} : Set X)) isCompact_singleton op
      (Set.singleton_subset_iff.mpr hit)
  let f := fun p ↦ χ p * g p
  have sm : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ Ω
    · exact hχ.contDiffAt.mul (reg.contDiffAt (op.mem_nhds hp))
    have off : p ∉ tsupport χ := fun h ↦ hp (supp h)
    have zero : f =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds off] with t ht
      exact (congrArg (fun a ↦ a * g t) (image_eq_zero_of_notMem_tsupport ht)).trans (zero_mul _)
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq zero
  have same : g =ᶠ[𝓝 (c + d • Y)] f := by
    filter_upwards [openB.mem_nhds (body (Set.mem_singleton x))] with t ht
    simp only [f, one ht, one_mul]
  have aff : ContinuousAt (fun y : X ↦ c + d • y) Y := by fun_prop
  have pulled : (fun y ↦ g (c + d • y)) =ᶠ[𝓝 Y] (fun y ↦ f (c + d • y)) :=
    same.comp_tendsto aff
  rw [(pulled.iteratedFDeriv ℝ q).eq_of_nhds, (same.iteratedFDeriv ℝ q).eq_of_nhds]
  let shift := fun y : X ↦ f (c + y)
  have hfq : ContDiff ℝ q f := sm.of_le (by simp)
  have hs : ContDiff ℝ q shift := hfq.comp ((contDiff_const (c := c)).add contDiff_id)
  have scaled := congrFun (iteratedFDeriv_comp_const_smul (i := q) (f := shift) d hs) Y
  change ‖iteratedFDeriv ℝ q (fun y ↦ shift (d • y)) Y‖ = _
  rw [scaled, norm_smul, norm_pow, Real.norm_of_nonneg hd.le]
  exact congrArg (fun A ↦ d^q * ‖A‖) (iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=f) q c (d • Y))

/-- A fixed-slot error measured at the Gaussian offset is charged in the
observing chart with the actual wavelength d². Both tangent slots move with
the chart transition. The residual identity need only hold near the sample. -/
theorem observed_offset_form_jet (Ω U : Set X) (op : IsOpen Ω) (ou : IsOpen U)
    (R : X → X) (smooth : ContDiffOn ℝ ∞ R U) (maps : MapsTo R U Ω)
    («G» : X → ChartForm X) (reg : ContDiffOn ℝ ∞ «G» Ω) (res : X → X → X → ℂ)
    (z c Y : X) (hz : z ∈ U) (k : ℕ) (δ d T C : ℝ) (hδ : 0 < δ) (small : δ ≤ 1)
    (hd : 0 < d) (hT : 0 ≤ T) (hC : 0 ≤ C) (center : R z = c + d • Y)
    (same : ∀ᶠ x in 𝓝 (R z), ∀ u t, «G» x u t = (res x u t).re)
    (transition : ∀ p, 1 ≤ p → p ≤ k+1 → ‖iteratedFDeriv ℝ p R z‖ ≤ T^p)
    (offset : ∀ q ≤ k, ∀ u t : X, d^q *
      ‖iteratedFDeriv ℝ q (fun y ↦ (res (c + d • y) u t).re) Y‖ ≤ C * ‖u‖ * ‖t‖)
    (a b : X) :
    Nonempty (QuarticComponentJet
      (fun y ↦ (res (R y) (fderiv ℝ R y a) (fderiv ℝ R y b)).re) z k δ
      ((packetTransportPrice T k * (max 1 ((δ / d^2)^k) * C)) * (‖a‖*‖b‖))) := by
  let price := max 1 ((δ / d^2)^k) * C
  have hc : 0 ≤ price := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hC
  have source (q : ℕ) (hq : q ≤ k) (u t : X) :
      δ^q * ‖iteratedFDeriv ℝ q (fun x ↦ «G» x u t) (R z)‖ ≤ price * ‖u‖ * ‖t‖ := by
    have slots : ContDiffOn ℝ ∞ (fun x ↦ «G» x u t) Ω :=
      (reg.clm_apply contDiffOn_const).clm_apply contDiffOn_const
    have germ : (fun x ↦ «G» x u t) =ᶠ[𝓝 (R z)] (fun x ↦ (res x u t).re) :=
      same.mono fun _ h ↦ h u t
    have aff : Tendsto (fun y : X ↦ c + d • y) (𝓝 Y) (𝓝 (R z)) := by
      rw [center]
      exact (show ContinuousAt (fun y : X ↦ c + d • y) Y by fun_prop)
    have eq : (fun y ↦ «G» (c + d • y) u t) =ᶠ[𝓝 Y] (fun y ↦ (res (c + d • y) u t).re) :=
      germ.comp_tendsto aff
    have h := offset q hq u t
    rw [← (eq.iteratedFDeriv ℝ q).eq_of_nhds,
      placed_offset_jet _ Ω op slots c Y d hd (center ▸ maps hz), ← mul_assoc,
      ← mul_pow, ← sq, ← center] at h
    have paid := packetTransport_width_conversion (pow_pos hd 2) hδ.le
      (mul_nonneg (mul_nonneg hC (norm_nonneg u)) (norm_nonneg t)) hq h
    simpa only [price, mul_assoc] using paid
  have bound := packetTransport_chart_jet op ou R smooth maps «G» reg z hz k δ T price
    hδ small hT hc transition source a b
  have der := smooth.fderiv_of_isOpen ou (m := ∞) (by simp)
  let f := fun y ↦ «G» (R y) (fderiv ℝ R y a) (fderiv ℝ R y b)
  have hf : ContDiffOn ℝ ∞ f U :=
    ((reg.comp smooth maps).clm_apply (der.clm_apply contDiffOn_const)).clm_apply
      (der.clm_apply contDiffOn_const)
  have eq : (fun y ↦ (res (R y) (fderiv ℝ R y a) (fderiv ℝ R y b)).re) =ᶠ[𝓝 z] f := by
    filter_upwards [(smooth.continuousOn.continuousAt (ou.mem_nhds hz)).eventually same] with y hy
    exact (hy _ _).symm
  refine ⟨⟨U,ou,hz,?_,?_⟩⟩
  · have hk : ContDiffAt ℝ k f z := (hf.contDiffAt (ou.mem_nhds hz)).of_le (by simp)
    exact (hk.congr_of_eventuallyEq eq).contDiffWithinAt
  · rw [iteratedFDerivWithin_of_isOpen k ou hz, (eq.iteratedFDeriv ℝ k).eq_of_nhds]
    exact bound

/-- Convert the measured stress rows and the true real strain to a bilinear
chart error before transporting both derivative slots. The input price is
on the undivided residual in normalized offset coordinates. -/
theorem observed_placed_residual_jet {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ,E n) ∞ M] {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ M)
    (F : M → E (criticalDim n)) (hF : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E (criticalDim n)) ∞ F)
    (V : QuarticModeField n M) (σ : ℝ) (Ω U : Set X) (op : IsOpen Ω) (ou : IsOpen U)
    (inside : Ω ⊆ e.target) (R : X → X) (smooth : ContDiffOn ℝ ∞ R U) (maps : MapsTo R U Ω)
    (carrier : X → ℂ) (p r : X → StrongDual ℝ S) (res : X → X → X → ℂ)
    (wave : ContDiffOn ℝ ∞ carrier Ω) (sr : ContDiffOn ℝ ∞ p Ω) (si : ContDiffOn ℝ ∞ r Ω)
    (z c Y : X) (hz : z ∈ U) (k : ℕ) (δ d T C : ℝ) (hδ : 0 < δ) (small : δ ≤ 1)
    (hd : 0 < d) (hT : 0 ≤ T) (hC : 0 ≤ C) (center : R z = c + d • Y)
    (actual : ∀ᶠ x in 𝓝 (R z), ∀ u t : X,
      let v := j.symm (symmetricSquareProduct X u t)
      (quarticPacketComponent e u t (linearStrain (I := 𝓘(ℝ,X)) σ F V.realField) x : ℂ) +
        Complex.I * (quarticPacketComponent e u t (linearStrain (I := 𝓘(ℝ,X)) σ F V.imagField) x : ℂ) -
        carrier x * ((p x v : ℂ) + Complex.I * (r x v : ℂ)) = res x u t)
    (transition : ∀ l, 1 ≤ l → l ≤ k+1 → ‖iteratedFDeriv ℝ l R z‖ ≤ T^l)
    (offset : ∀ q ≤ k, ∀ u t : X, d^q *
      ‖iteratedFDeriv ℝ q (fun y ↦ (res (c + d • y) u t).re) Y‖ ≤ C * ‖u‖ * ‖t‖)
    (a b : X) :
    Nonempty (QuarticComponentJet
      (fun y ↦ (res (R y) (fderiv ℝ R y a) (fderiv ℝ R y b)).re) z k δ
      ((packetTransportPrice T k * (max 1 ((δ / d^2)^k) * C)) * (‖a‖*‖b‖))) := by
  let read := normalMeanStressReader j
  let strain := chartTensorField e (linearStrain (I := 𝓘(ℝ,X)) σ F V.realField)
  let err := fun x ↦ strain x - ((carrier x).re • read (p x) - (carrier x).im • read (r x))
  have hs : ContDiffOn ℝ ∞ strain Ω :=
    (chart_strain_contDiffOn F hF σ ⟨V.realField,V.realSmooth⟩ e he).mono inside
  have reg : ContDiffOn ℝ ∞ err Ω :=
    hs.sub (((Complex.reCLM.contDiff.comp_contDiffOn wave).smul
      (read.contDiff.comp_contDiffOn sr)).sub ((Complex.imCLM.contDiff.comp_contDiffOn wave).smul
      (read.contDiff.comp_contDiffOn si)))
  refine observed_offset_form_jet Ω U op ou R smooth maps err reg res z c Y hz k δ d T C hδ small
    hd hT hC center ?_ transition offset a b
  filter_upwards [actual] with x hx
  intro u t
  let v := j.symm (symmetricSquareProduct X u t)
  change quarticPacketComponent e u t (linearStrain (I := 𝓘(ℝ,X)) σ F V.realField) x -
    ((carrier x).re * p x v - (carrier x).im * r x v) = _
  simpa only [v, Complex.sub_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero,
    sub_zero, zero_add, add_zero] using congrArg Complex.re (hx u t)

end PlacedResidualJets

end CriticalEmbedding.Endpoint

