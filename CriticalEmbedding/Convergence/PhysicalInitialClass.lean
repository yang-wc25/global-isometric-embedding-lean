import CriticalEmbedding.Convergence.PhysicalClassPropagation
import CriticalEmbedding.Convergence.BufferedPairMoments
import CriticalEmbedding.Installation.ActualMetricHistory
import CriticalEmbedding.Installation.NativeResidualNorm

/-!
# The original finite installation starts the physical iteration

Native metric coefficients in the manuscript use common source and target
units. The inverse coordinate map contributes s² to a covariant two-tensor.
Removing these two slot factors leaves the physical coefficient at c+s y.
Its zeroth order is therefore the original physical error, even for a very
small chart radius. Positive derivatives acquire a further factor s^k.

The zeroth-order estimate below can be obtained directly by charging the
actual terminal installation: its remaining slow debit and each realized
stage error at that stage's slope. The fixed smooth terminal map itself is
then used to select one radius for every positive order of the elected table.
-/

noncomputable section

open Filter Manifold Bundle Set GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence
open Correction.Phase1 Installation Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) initialFormSeminorm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] : SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

private theorem initial_jet_norm_smul {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}
    (r : ℝ) (L : U [×k]→L[ℝ] Z) : ‖r • L‖ = |r| * ‖L‖ := by
  rw [norm_smul, Real.norm_eq_abs]

/-- The pullback of the actual divided terminal defect has both covariant
slot factors at the same physical observation point. -/
theorem initialHistory_nativeChart (g : MetricData) (F : M → Y) (μ : ℝ)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (c : X) (s : {r : ℝ // 0 < r}) {y : X} (hy : y ∈ (nativeChart e c s).target) :
    chartHistoryTensor g μ F (nativeChart e c s) y =
      (s : ℝ) ^ 2 • chartHistoryTensor g μ F e (c + (s : ℝ) • y) := by
  simp only [chartHistoryTensor, Pi.smul_apply, chartTensorField_eq_maximalCoordinates]
  rw [maximalTensorCoordinates_nativeChart e he c s _ hy, smul_comm ((μ ^ 2)⁻¹) ((s : ℝ) ^ 2)]

/-- In equal source/target units the true physical coefficient is unchanged
in order zero. This equality holds for every positive radius. -/
theorem initialHistory_native_units (g : MetricData) (F : M → Y) (μ : ℝ)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (c : X) (s : {r : ℝ // 0 < r}) {y : X} (hy : y ∈ (nativeChart e c s).target) :
    ((s : ℝ) ^ 2)⁻¹ • chartHistoryTensor g μ F (nativeChart e c s) y =
      chartHistoryTensor g μ F e (c + (s : ℝ) • y) := by
  rw [initialHistory_nativeChart g F μ e he c s hy, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 s.property.ne'), one_smul]

/-- Exact s^k gain in the physical-units tensor. At k=0 this specializes to
the very same physical value, with no smallness gained by rescaling. -/
theorem initialHistory_native_units_jet (g : MetricData) (F : M → Y) (μ : ℝ)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (c : X) (s : {r : ℝ // 0 < r}) {y : X} (hy : y ∈ (nativeChart e c s).target) (k : ℕ) :
    iteratedFDeriv ℝ k (fun z ↦ ((s : ℝ) ^ 2)⁻¹ • chartHistoryTensor g μ F (nativeChart e c s) z) y =
      (s : ℝ) ^ k • iteratedFDeriv ℝ k (chartHistoryTensor g μ F e) (c + (s : ℝ) • y) := by
  have same : (fun z ↦ ((s : ℝ) ^ 2)⁻¹ • chartHistoryTensor g μ F (nativeChart e c s) z) =ᶠ[𝓝 y]
      (fun z ↦ chartHistoryTensor g μ F e (c + (s : ℝ) • z)) :=
    Filter.eventuallyEq_of_mem ((nativeChart e c s).open_target.mem_nhds hy)
      (fun _ hz ↦ initialHistory_native_units g F μ e he c s hz)
  rw [(same.iteratedFDeriv ℝ k).eq_of_nhds]
  simpa only [inv_inv] using GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
    (chartHistoryTensor g μ F e) c (inv_ne_zero s.property.ne') k y

/-- The actual unnormalized chart slots used by the transfer class cost at
most the physical-units tensor on a chart of scale at most one. -/
theorem initialHistory_chart_jet_le (g : MetricData) (F : M → Y) (hF : ContMDiff IM IY ∞ F)
    (μ : ℝ) (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (c : X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) {y : X}
    (hy : y ∈ (nativeChart e c s).target) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (chartHistoryTensor g μ F (nativeChart e c s)) y‖ ≤
      ‖iteratedFDeriv ℝ k (fun z ↦ chartHistoryTensor g μ F e (c + (s : ℝ) • z)) y‖ := by
  let R := fun z ↦ chartHistoryTensor g μ F e (c + (s : ℝ) • z)
  have same : chartHistoryTensor g μ F (nativeChart e c s) =ᶠ[𝓝 y] (s : ℝ) ^ 2 • R :=
    Filter.eventuallyEq_of_mem ((nativeChart e c s).open_target.mem_nhds hy)
      (fun _ hz ↦ initialHistory_nativeChart g F μ e he c s hz)
  have physical : c + (s : ℝ) • y ∈ e.target := hy
  have hf := (chartHistoryTensor_contDiffOn g μ F hF e he).contDiffAt (e.open_target.mem_nhds physical)
  have affine : ContDiff ℝ ∞ (fun z : X ↦ c + (s : ℝ) • z) :=
    contDiff_const.add (contDiff_id.const_smul (s : ℝ))
  have hR : ContDiffAt ℝ k R y := (hf.comp y affine.contDiffAt).of_le (by simp)
  rw [(same.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_const_smul_apply hR,
    initial_jet_norm_smul ((s : ℝ)^2) (iteratedFDeriv ℝ k R y), abs_of_nonneg (sq_nonneg (s : ℝ))]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ s.property.le hs)

/-- Fix the actual installed map, the physical slope and the original
zeroth-order tolerance first. Compactness produces one positive radius for
all positive derivatives, all centers and all charts in the menu. -/
theorem exists_initial_native_original_tables (A : BufferedScalarAtlas «ι» n M) (g : MetricData)
    (F : M → Y) (hF : ContMDiff IM IY ∞ F) {μ h₀ : ℝ} (hμ : 0 < μ) (hh : 0 < h₀)
    (zeroOrder : ∀ i, ∀ z ∈ tsupport (A.cutoff i), ‖chartHistoryTensor g μ F (A.chart i) z‖ ≤ h₀)
    (m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i (c : X) (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ δ →
      ∀ y : X, c + (s : ℝ) • y ∈ tsupport (A.cutoff i) →
        (∀ k ≤ m, ‖iteratedFDeriv ℝ k (fun z ↦ chartHistoryTensor g μ F (A.chart i)
          (c + (s : ℝ) • z)) y‖ ≤ h₀) ∧
        ∀ k, 2 ≤ k → k ≤ m →
          ‖iteratedFDeriv ℝ k (nativePosition (F ∘ (A.chart i).symm) c s) y‖ / μ ≤ h₀ := by
  obtain ⟨δ, hδ, legal⟩ := exists_finite_native_slow_radius F hF A.chart A.smoothChart
    (fun i ↦ chartTensorField (A.chart i) (originalResidual g F))
    (fun i ↦ chartTensorField_originalResidual_contDiffOn (A.chart i) (A.smoothChart i) g F hF)
    (fun i ↦ tsupport (A.cutoff i)) A.compactCutoff A.supportCutoff μ h₀ hμ hh m
  refine ⟨min δ 1, lt_min hδ zero_lt_one, min_le_right _ _, ?_⟩
  intro i c s hsize y hy
  obtain ⟨mapjets, positive⟩ := legal i s (hsize.trans (min_le_left _ _)) c y hy
  refine ⟨?_, mapjets⟩
  intro k hk
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact zeroOrder i _ hy
  | succ k => exact positive (k + 1) (by omega) hk

/-- The same physical-units initial bounds give the standardized class at
zero accumulated displacement and incoming width one. The chart origin may
vary independently on each patch; every smaller positive radius works. -/
theorem exists_initial_physical_class (A : BufferedScalarAtlas «ι» n M) (g : MetricData)
    (F : M → Y) (hF : ContMDiff IM IY ∞ F) {μ h₀ : ℝ} (hμ : 0 < μ) (hh : 0 < h₀)
    (zeroOrder : ∀ i, ∀ z ∈ tsupport (A.cutoff i), ‖chartHistoryTensor g μ F (A.chart i) z‖ ≤ h₀)
    (m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ δ),
      ∀ b : TransferBlock, b.grade ≤ m →
      ∀ hs1 : (s : ℝ) ≤ 1, StandardPhysicalClass (TransferAtlas.ofBufferedScalarAtlas A c s hs1)
        b g F (fun _ ↦ 0) μ h₀ 1 := by
  obtain ⟨δ, hδ, hδ1, tables⟩ := exists_initial_native_original_tables A g F hF hμ hh zeroOrder m
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro c s hs b hm hs1
  apply standardPhysicalClass_initial (TransferAtlas.ofBufferedScalarAtlas A c s hs1) b g F hF μ hh
  intro i y hy k hk
  have hcut := A.native_window_subset_cutoff c s hs1 i (subset_closure hy)
  have hphys : c i + (s : ℝ) • y ∈ tsupport (A.cutoff i) := by
    simpa only [BufferedScalarAtlas.nativeCutoffs, nativeOuterCutoff_tsupport, mem_preimage] using hcut
  have target : y ∈ (nativeChart (A.chart i) (c i) s).target := A.supportCutoff i hphys
  exact (initialHistory_chart_jet_le g F hF μ (A.chart i) (A.smoothChart i) (c i) s hs1 target k).trans
    ((tables i (c i) s hs y hphys).1 k (hk.trans hm))

/-- If the installation already fixed s, use its actual physical C^m
prices at exactly that scale. This form allows the installed map or μ to
depend on the chosen scale. The zeroth order has its own physical budget;
only the positive orders are bought with powers of s. -/
theorem initial_physical_class_at_fixed_scale (A : BufferedScalarAtlas «ι» n M)
    (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (b : TransferBlock)
    (g : MetricData) (F : M → Y) (hF : ContMDiff IM IY ∞ F) (μ : ℝ) {h₀ : ℝ} (hh : 0 < h₀)
    (C : «ι» → ℕ → ℝ)
    (zeroOrder : ∀ a, ∀ z ∈ tsupport (A.cutoff a), ‖chartHistoryTensor g μ F (A.chart a) z‖ ≤ h₀)
    (physicalJets : ∀ a, ∀ z ∈ tsupport (A.cutoff a), ∀ k, 1 ≤ k → k ≤ b.grade →
      ‖iteratedFDeriv ℝ k (chartHistoryTensor g μ F (A.chart a)) z‖ ≤ C a k)
    (paid : ∀ a k, 1 ≤ k → k ≤ b.grade → (s : ℝ) ^ k * C a k ≤ h₀) :
    StandardPhysicalClass (TransferAtlas.ofBufferedScalarAtlas A c s hs) b g F (fun _ ↦ 0) μ h₀ 1 := by
  apply standardPhysicalClass_initial (TransferAtlas.ofBufferedScalarAtlas A c s hs) b g F hF μ hh
  intro a y hy k hk
  have hcut := A.native_window_subset_cutoff c s hs a (subset_closure hy)
  have hz : c a + (s : ℝ) • y ∈ tsupport (A.cutoff a) := by
    simpa only [BufferedScalarAtlas.nativeCutoffs, nativeOuterCutoff_tsupport, mem_preimage] using hcut
  apply (initialHistory_chart_jet_le g F hF μ (A.chart a) (A.smoothChart a) (c a) s hs
    (A.supportCutoff a hz) k).trans
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact zeroOrder a _ hz
  | succ k =>
    have eq := GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
      (chartHistoryTensor g μ F (A.chart a)) (c a) (inv_ne_zero s.property.ne') (k + 1) y
    simp only [inv_inv] at eq
    rw [eq, initial_jet_norm_smul ((s : ℝ)^(k+1))
      (iteratedFDeriv ℝ (k+1) (chartHistoryTensor g μ F (A.chart a)) (c a + (s : ℝ) • y)),
      abs_of_nonneg (pow_nonneg s.property.le _)]
    exact (mul_le_mul_of_nonneg_left (physicalJets a _ hz (k + 1) (by omega) hk)
      (pow_nonneg s.property.le _)).trans (paid a (k + 1) (by omega) hk)

/-- The coefficient multiplying each actual stage error when passing from
that stage's own slope to the terminal normalized residual. -/
def installationErrorCharge (μ : ℝ) (slope error : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, (slope i / μ) ^ 2 * error i

/-- Propagate diagonal budgets through the entire original metric balance.
The first term is the residual of the starting map minus the sum of all
slow debits; each further term is the error of that actual pair of maps. -/
theorem installed_terminal_diagonal (g : MetricData) (F : ℕ → M → Y)
    (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M) (slope error : ℕ → ℝ)
    (m : ℕ) {μ d : ℝ} (hμ : 0 < μ) (hslope : ∀ i < m, 0 < slope i)
    (x : M) (p : TangentSpace IM x)
    (entry : |(originalResidual g (F 0) x p p - ∑ i ∈ Finset.range m, debit i x p p) / μ ^ 2| ≤
      d * g.inner x p p)
    (stages : ∀ i < m, |ActualMetricHistory.stageError F debit slope i x p p| ≤ error i * g.inner x p p) :
    |originalResidual g (F m) x p p / μ ^ 2| ≤
      (d + installationErrorCharge μ slope error m) * g.inner x p p := by
  let E := fun i ↦ ActualMetricHistory.stageError F debit slope i x p p
  let w := fun i ↦ (slope i / μ) ^ 2
  have err : ‖∑ i ∈ Finset.range m, w i * E i‖ ≤
      (installationErrorCharge μ slope error m) * g.inner x p p := by
    calc
      _ ≤ ∑ i ∈ Finset.range m, ‖w i * E i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range m, (w i * error i) * g.inner x p p := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (slope i / μ)), Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (stages i (Finset.mem_range.mp hi))
          (sq_nonneg (slope i / μ))).trans_eq (mul_assoc _ _ _).symm
      _ = _ := by rw [installationErrorCharge, Finset.sum_mul]
  rw [ActualMetricHistory.normalized_original_residual g F debit slope m μ hμ hslope x p p]
  rw [← Real.norm_eq_abs]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (show ‖(originalResidual g (F 0) x p p - ∑ i ∈ Finset.range m, debit i x p p) / μ ^ 2‖ ≤
      d * g.inner x p p by simpa only [Real.norm_eq_abs] using entry) err).trans_eq
  ring

/-- The physical material atlas and the prescribed metric select one chart
price B before any installation is observed. A terminal diagonal tolerance
relative to g then controls the full symmetric bilinear form on every physical
cutoff support. The price is independent of every later native radius. -/
theorem exists_initial_physical_metric_price (A : BufferedScalarAtlas «ι» n M) (g : MetricData) :
    ∃ B : ℝ, 0 < B ∧ ∀ (F : M → Y) (μ η h₀ : ℝ), 0 ≤ η → 0 ≤ h₀ → η * B ^ 2 ≤ h₀ →
      (∀ x p, |originalResidual g F x p p / μ ^ 2| ≤ η * g.inner x p p) →
      ∀ i, ∀ z ∈ tsupport (A.cutoff i), ‖chartHistoryTensor g μ F (A.chart i) z‖ ≤ h₀ := by
  obtain ⟨B, hB, _, _, metric⟩ := exists_finite_native_metric_bounds g A.chart A.smoothChart
    (fun i ↦ tsupport (A.cutoff i)) A.compactCutoff A.supportCutoff
  refine ⟨B, hB, ?_⟩
  intro F μ η h₀ hη hh paid diag i z hz
  let x := (A.chart i).symm z
  let J := inverseChartTangent (A.chart i) z
  apply norm_symmetric_bilinear_le_of_diagonal _ _ hh
  · intro p
    have hdiag := diag x (J p)
    have hmetric : g.inner x (J p) (J p) ≤ B ^ 2 * ‖p‖ ^ 2 := (metric i z hz p).2
    change |(μ ^ 2)⁻¹ * originalResidual g F x (J p) (J p)| ≤ _
    rw [← div_eq_inv_mul]
    exact (hdiag.trans (mul_le_mul_of_nonneg_left hmetric hη)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right paid (sq_nonneg _))
  · intro p q
    change (μ ^ 2)⁻¹ * (g.inner x (J p) (J q) - inducedMetric (I := IM) F x (J p) (J q)) =
      (μ ^ 2)⁻¹ * (g.inner x (J q) (J p) - inducedMetric (I := IM) F x (J q) (J p))
    rw [g.symm x (J p) (J q), (inducedMetric_isPosSemidef (I := IM) F x).isSymm.eq (J p) (J q)]

/-- The attained final map of this concrete finite installation starts the
new class, once its actual debit and stage budgets fit the original physical
tolerance. No estimate on a replacement metric, an intermediate graph or
a freely chosen smoothed residual occurs in the conclusion. -/
theorem exists_initial_physical_class_of_installation (A : BufferedScalarAtlas «ι» n M) (g : MetricData) :
    ∃ B : ℝ, 0 < B ∧ ∀ (F : ℕ → M → Y) (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
      (slope error : ℕ → ℝ) (m J : ℕ) (μ h₀ d : ℝ),
      ContMDiff IM IY ∞ (F m) → 0 < μ → 0 < h₀ → (∀ i < m, 0 < slope i) →
      0 ≤ d → (∀ i < m, 0 ≤ error i) →
      (d + installationErrorCharge μ slope error m) * B ^ 2 ≤ h₀ →
      (∀ x p, |(originalResidual g (F 0) x p p - ∑ i ∈ Finset.range m, debit i x p p) / μ ^ 2| ≤
        d * g.inner x p p) →
      (∀ i < m, ∀ x p, |ActualMetricHistory.stageError F debit slope i x p p| ≤ error i * g.inner x p p) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (c : «ι» → X) (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ δ),
        ∀ b : TransferBlock, b.grade ≤ J →
        ∀ hs1 : (s : ℝ) ≤ 1, StandardPhysicalClass (TransferAtlas.ofBufferedScalarAtlas A c s hs1)
          b g (F m) (fun _ ↦ 0) μ h₀ 1 := by
  obtain ⟨B, hB, price⟩ := exists_initial_physical_metric_price A g
  refine ⟨B, hB, ?_⟩
  intro F debit slope error m J μ h₀ d smooth hμ hh hslope hd he budget entry stages
  have charge : 0 ≤ installationErrorCharge μ slope error m := by
    exact Finset.sum_nonneg (fun i hi ↦ mul_nonneg (sq_nonneg _) (he i (Finset.mem_range.mp hi)))
  have terminal := price (F m) μ (d + installationErrorCharge μ slope error m) h₀ (add_nonneg hd charge)
    hh.le budget (fun x p ↦ installed_terminal_diagonal g F debit slope error m hμ hslope x p
      (entry x p) (fun i hi ↦ stages i hi x p))
  exact exists_initial_physical_class A g (F m) smooth hμ hh terminal J

#print axioms initialHistory_native_units_jet
#print axioms installed_terminal_diagonal
#print axioms initial_physical_class_at_fixed_scale
#print axioms exists_initial_physical_class
#print axioms exists_initial_physical_class_of_installation

end CriticalEmbedding.Convergence
