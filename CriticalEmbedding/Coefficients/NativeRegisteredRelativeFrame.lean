import CriticalEmbedding.Coefficients.NativePrepaidAffineRows

/-!
# Relative lower bounds in the original normal chart

The radius test uses the unweighted second derivative of the smoothed
map. The cost of the original held frame only enters the final floor.
The affine correction is read from its product with the frozen row,
using the calibrated metric right inverse at the same point.
-/

noncomputable section

open Set Function Filter Bundle Manifold IsManifold Matrix
open GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.FirstJetClass
open Installation.PolarGap GlobalEmbedding.NormalPolar CriticalEmbedding.NewBatch09

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem registered_closed_motion {X₀ Y₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (f : X₀ → Y₀) {O : Set X₀} (opened : IsOpen O) (smooth : ContDiffOn ℝ ∞ f O)
    {y : X₀} {d P : ℝ} (hd : 0 ≤ d) (hp : 0 ≤ P)
    (sub : Metric.closedBall y d ⊆ O)
    (slope : ∀ z ∈ Metric.closedBall y d, ‖fderiv ℝ f z‖ ≤ P)
    (z : X₀) (hz : z ∈ Metric.closedBall y d) :
    ‖f z - f y‖ ≤ P*d := by
  have line := (convex_closedBall y d).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx ↦ (smooth.contDiffAt (opened.mem_nhds (sub hx))).differentiableAt (by simp))
    slope (Metric.mem_closedBall_self hd) hz
  have dist : ‖z-y‖ ≤ d := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  exact line.trans (mul_le_mul_of_nonneg_left dist hp)

/-- The bound of order one is evaluated at scale one. It is available
before choosing the held strength, the center, and the reached state. -/
theorem registered_normal_projection_window {X₀ Y₀ : Type*}
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [FiniteDimensional ℝ X₀]
    [NormedAddCommGroup Y₀] [InnerProductSpace ℝ Y₀] [FiniteDimensional ℝ Y₀]
    (fn : X₀ → Y₀) {O : Set X₀} (opened : IsOpen O) (smooth : ContDiffOn ℝ ∞ fn O)
    {y : X₀} {d a P : ℝ} (hd : 0 ≤ d) (hp : 0 < P) (ha : 0 < a)
    (sub : Metric.closedBall y d ⊆ O)
    (lower : ∀ z ∈ O, ∀ v : X₀, a * ‖v‖ ≤ ‖fderiv ℝ fn z v‖)
    (jets : WeightedJetBound 1 ⟨1,zero_lt_one⟩ O (fderiv ℝ fn) P)
    (short : d ≤ a/(4*P)) :
    ∀ z ∈ Metric.closedBall y d,
      ‖(firstJetNormal (fderiv ℝ fn z)).starProjection -
        (firstJetNormal (fderiv ℝ fn y)).starProjection‖ ≤ (1:ℝ)/2 := by
  have derivative := smooth.fderiv_of_isOpen opened (m:=∞) (by simp)
  have fee (z : X₀) (hz : z ∈ Metric.closedBall y d) :
      ‖fderiv ℝ (fderiv ℝ fn) z‖ ≤ P := by
    simpa only [one_pow,one_mul,norm_iteratedFDeriv_one] using jets.2 1 le_rfl z (sub hz)
  have small : P*d ≤ a/4 := by
    have bound := (le_div_iff₀ (by positivity : 0 < 4*P)).mp short
    linarith only [bound]
  intro z hz
  have motion := registered_closed_motion _ opened derivative hd hp.le sub fee z hz
  have reverse : ‖fderiv ℝ fn y - fderiv ℝ fn z‖ ≤ a/4 := by
    rw [norm_sub_rev]
    exact motion.trans small
  have gap := GlobalEmbedding.Paper.frame_normal_projection_gap (fderiv ℝ fn y) (fderiv ℝ fn z)
    a a ha ha (lower y (sub (Metric.mem_closedBall_self hd))) (lower z (sub hz))
  refine gap.trans ((mul_le_mul_of_nonneg_right reverse
    (by positivity : 0 ≤ 1/a+1/a)).trans ?_)
  exact le_of_eq (by field_simp <;> ring)

/-- At this point the right inverse of the calibrated row yields a
right inverse of the affine change by composing with the frozen row.
Taking adjoints controls the gain of the changed frame. -/
theorem registered_relative_frame_at_row {S₀ T₀ V₀ : Type*}
    [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
    [NormedAddCommGroup T₀] [InnerProductSpace ℝ T₀] [FiniteDimensional ℝ T₀]
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    (U : T₀ →L[ℝ] V₀) (base step : V₀ →L[ℝ] V₀)
    (raw : S₀ →L[ℝ] T₀) (change : T₀ →L[ℝ] T₀)
    {metric : S₀ ≃L[ℝ] StrongDual ℝ S₀} {held C K : ℝ}
    (strength : 0 < held) (price : 0 < C) (paid : 0 < K)
    (floor : ∀ v, held⁻¹ * ‖v‖ ≤ ‖U v‖) (fixed : ∀ v, base (U v) = U v)
    (close : ‖step-base‖ ≤ (1:ℝ)/2) (bound : ‖raw‖ ≤ C)
    (inverse : FullMetricRowJetPrice metric 1 K (change.comp raw)) :
    ∀ v, (2*held*C*K)⁻¹ * ‖v‖ ≤ ‖((step.comp U).comp change.adjoint) v‖ := by
  let R := metricRowRightInverse metric (change.comp raw)
  let B := raw.comp R
  have right : change.comp B = ContinuousLinearMap.id ℝ T₀ :=
    ContinuousLinearMap.ext (fun v ↦ inverse.2.1 v)
  have identity : B.adjoint.comp change.adjoint = ContinuousLinearMap.id ℝ T₀ := by
    rw [← ContinuousLinearMap.adjoint_comp,right,ContinuousLinearMap.adjoint_id]
  have fee : ‖B.adjoint‖ ≤ C*K := by
    rw [show ‖B.adjoint‖ = ‖B‖ from ContinuousLinearMap.adjoint.norm_map B]
    exact (ContinuousLinearMap.opNorm_comp_le raw R).trans
      (mul_le_mul bound inverse.2.2.1 (norm_nonneg R) price.le)
  intro v
  let u := change.adjoint v
  have lower : ‖v‖ ≤ C*K*‖u‖ := calc
    ‖v‖ = ‖B.adjoint u‖ := congrArg norm
      (congrArg (fun A : T₀ →L[ℝ] T₀ ↦ A v) identity.symm)
    _ ≤ _ := (B.adjoint.le_opNorm u).trans (mul_le_mul_of_nonneg_right fee (norm_nonneg _))
  have gap : ‖step (U u) - U u‖ ≤ (1:ℝ)/2 * ‖U u‖ := by
    have h := ((step-base).le_opNorm (U u)).trans
      (mul_le_mul_of_nonneg_right close (norm_nonneg _))
    simpa only [ContinuousLinearMap.sub_apply,fixed] using h
  have twice : ‖U u‖ ≤ 2*‖step (U u)‖ := by
    have h := norm_sub_norm_le (U u) (step (U u))
    rw [norm_sub_rev] at h
    linarith only [h,gap]
  have gain := (div_le_iff₀ strength).mp
    (show ‖u‖ / held ≤ 2*‖step (U u)‖ by rw [div_eq_inv_mul]; exact (floor u).trans twice)
  change (2*held*C*K)⁻¹ * ‖v‖ ≤ ‖step (U u)‖
  rw [← div_eq_inv_mul,div_le_iff₀ (by positivity : 0 < 2*held*C*K)]
  exact (lower.trans (mul_le_mul_of_nonneg_left gain (mul_nonneg price.le paid.le))).trans_eq
    (by ring)

variable {n qFrame : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "ObsOut" => CriticalEmbedding.E qFrame

/-- The same physical row and adjoint frame are bounded throughout the
prescribed closed disk. Neither the raw first-array price nor its
radius test involves the later choice of held strength. -/
theorem registered_affine_frame_window
    (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare Model)
    (s : Scale) (μ : ℝ) (Fbar : M → Target) (e : OpenPartialHomeomorph M Model)
    (fn : Model → Target) (offset : Target) (y : Model) {O : Set Model}
    (opened : IsOpen O) (inside : O ⊆ e.target)
    {a P d value low held K : ℝ} (positive : 0 < a) (hp : 0 < P) (hd : 0 ≤ d)
    (unit : d ≤ 1) (short : d ≤ a/(4*P)) (sub : Metric.closedBall y d ⊆ O)
    (pos : 0 < value) (hl : 0 ≤ low) (hs : 0 < held) (hk : 0 < K) :
    let G := Fbar ∘ (e.symm : Model → M)
    ContDiffOn ℝ ∞ G e.target → (∀ z, fn z = (s:ℝ)⁻¹ • G z - offset) →
    (∀ z ∈ O, ∀ v : Model, a * ‖v‖ ≤ ‖fderiv ℝ fn z v‖) →
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ O (fderiv ℝ fn) P →
    ∀ U : ObsOut →L[ℝ] Target, (∀ v, held⁻¹ * ‖v‖ ≤ ‖U v‖) →
    let normRef := fun z ↦ (firstJetNormal (fderiv ℝ fn z)).starProjection.comp U
    let id₀ := fun _ : Model ↦ ContinuousLinearMap.id ℝ ObsOut
    let normRow := physicalMaterialShapeRow tensor μ fn normRef id₀
    ‖normRow y‖ ≤ value → (∀ z ∈ Metric.closedBall y d, ‖fderiv ℝ normRow z‖ ≤ low) →
    let σ := (s:ℝ)*μ
    ∀ N : NormalMeanChart Fibre qFrame Fbar e σ,
    AffineMeasuredShapeChart tensor Fbar e σ y (fun _ ↦ U) N → N.frame y = U →
    ∀ metric : Fibre ≃L[ℝ] StrongDual ℝ Fibre,
    (∀ z ∈ Metric.closedBall y d, FullMetricRowJetPrice metric 1 K (N.row z)) →
    ∀ z ∈ Metric.closedBall y d,
      ‖normRow z‖ ≤ value+low ∧
      ∀ v, (2*held*(value+low)*K)⁻¹ * ‖v‖ ≤ ‖N.frame z v‖ := by
  intro G smooth centered lower slopes U floor normRef id₀ normRow actual first σ N affine same
    metric inverse
  have reg := smooth.mono inside
  have normReg : ContDiffOn ℝ ∞ fn O := by
    rw [show fn = fun z ↦ (s:ℝ)⁻¹ • G z - offset from funext centered]
    exact (reg.const_smul _).sub contDiffOn_const
  have inj : ∀ z ∈ O, Injective (fderiv ℝ fn z) := by
    intro z hz u v heq
    by_contra hne
    have h := lower z hz (u-v)
    rw [map_sub,heq,sub_self,norm_zero] at h
    exact (not_lt_of_ge h) (mul_pos positive (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  have smoothRef : ContDiffOn ℝ ∞ normRef O :=
    (prepaid_normal_projector_smooth fn opened normReg inj).clm_comp contDiffOn_const
  have smoothNorm : ContDiffOn ℝ ∞ normRow O :=
    prepaid_physical_shape_row_smooth tensor μ fn opened normReg normRef smoothRef
      (fun z _ v ↦ (firstJetNormal (fderiv ℝ fn z)).starProjection_apply_mem _)
  have aligned := prepaid_scaled_terminal_shape_reading tensor opened G fn reg s s.property μ offset
    centered normRef id₀
  let ref := fun z ↦ (firstJetNormal (fderiv ℝ G z)).starProjection.comp U
  let rawRow := physicalMaterialShapeRow tensor σ G ref id₀
  have sameRow : EqOn normRow rawRow O := by
    intro z hz
    obtain ⟨plane,read⟩ := aligned z hz
    have here : PhysicalRowReading tensor σ G ref id₀ normRow z := by
      intro u v
      have h := read u v
      change normRow z (tensor.symm (symmetricSquareProduct Model u v)) =
        σ⁻¹ • (((normRef z).comp (id₀ z)).comp (ContinuousLinearMap.id ℝ ObsOut)).adjoint
          (nativeSecondFormArray G z u v) at h
      change normRow z (tensor.symm (symmetricSquareProduct Model u v)) =
        σ⁻¹ • ((ref z).comp (id₀ z)).adjoint (nativeSecondFormArray G z u v)
      simpa only [normRef,ref,id₀,ContinuousLinearMap.comp_id,plane] using h
    exact here.eq_material (reg.contDiffAt (opened.mem_nhds hz))
  obtain ⟨change,field,frameEq⟩ := affine
  let mat := fun z : Model ↦ ContinuousLinearMap.id ℝ ObsOut + change (z-y)
  have rowEq : EqOn N.row (fun z ↦ (mat z).comp (normRow z)) O := by
    intro z hz
    rw [field]
    change (mat z).comp (rawRow z) = (mat z).comp (normRow z)
    rw [sameRow hz]
  have frameOn : EqOn N.frame (fun z ↦ (normRef z).comp (mat z).adjoint) O := by
    intro z hz
    rw [frameEq]
    change (ref z).comp (mat z).adjoint = (normRef z).comp (mat z).adjoint
    have plane := (aligned z hz).1
    simp only [normRef,ref,plane]
  have hy := sub (Metric.mem_closedBall_self hd)
  have fixed : normRef y = U := by
    have h := (frameOn hy).symm.trans same
    simpa only [mat,sub_self,map_zero,add_zero,ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_id] using h
  have close := registered_normal_projection_window fn opened normReg hd hp positive sub lower slopes short
  intro z hz
  have raw : ‖normRow z‖ ≤ value+low := by
    have motion := registered_closed_motion normRow opened smoothNorm hd hl sub first z hz
    have moved := motion.trans (mul_le_of_le_one_right hl unit)
    have diff := norm_sub_norm_le (normRow z) (normRow y)
    linarith only [diff,moved,actual]
  refine ⟨raw,?_⟩
  have ready : FullMetricRowJetPrice metric 1 K ((mat z).comp (normRow z)) := by
    have h := inverse z hz
    rw [rowEq (sub hz)] at h
    exact h
  rw [frameOn (sub hz)]
  exact registered_relative_frame_at_row U
    (firstJetNormal (fderiv ℝ fn y)).starProjection (firstJetNormal (fderiv ℝ fn z)).starProjection
    (normRow z) (mat z) hs (add_pos_of_pos_of_nonneg pos hl) hk floor
    (fun v ↦ congrArg (fun A : ObsOut →L[ℝ] Target ↦ A v) fixed) (close z hz) raw ready

#print axioms registered_normal_projection_window
#print axioms registered_relative_frame_at_row
#print axioms registered_affine_frame_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
