import CriticalEmbedding.Convergence.PhysicalInitialClass
import CriticalEmbedding.Convergence.UniformPhysicalThresholds

/-!
# Elect the entrance height before realizing the physical reference

The multiplier of the global displacement is sμ. On a dilated chart the
two covariant tensor slots supply s², cancelling that very factor in the
divided original residual. Its zeroth-order cost must be paid on the
physical reference. Higher derivatives of that same tensor gain s^k.

The block and its entry height are fixed before a finite installation.
After its maps and slopes have been realized, one material radius suffices
for every chart origin, every observed derivative and the actual first
scheduler state. The finite installation's geometric existence is separate.
-/

noncomputable section

open Filter Manifold Bundle Set GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) entryFormSeminorm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] : SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

/-- The chart tensor in the scheduler's physical multiplier sμ is exactly
the physical-chart tensor divided by the native slope μ² at c+s y. -/
theorem physicalMultiplier_nativeHistory (g : MetricData) (F : M → Y) (μ : ℝ)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (c : X) (s : {r : ℝ // 0 < r}) {y : X} (hy : y ∈ (nativeChart e c s).target) :
    chartHistoryTensor g ((s : ℝ) * μ) F (nativeChart e c s) y =
      chartHistoryTensor g μ F e (c + (s : ℝ) • y) := by
  rw [initialHistory_nativeChart g F ((s : ℝ) * μ) e he c s hy]
  simp only [chartHistoryTensor, Pi.smul_apply, smul_smul, mul_pow, mul_inv_rev]
  rw [mul_left_comm ((s : ℝ) ^ 2) ((μ ^ 2)⁻¹), mul_inv_cancel₀ (pow_ne_zero 2 s.property.ne'), mul_one]

/-- The identity of the two actual chart functions holds on a neighbourhood
of each observation point and therefore persists in every Fréchet order. -/
theorem physicalMultiplier_nativeHistory_jet (g : MetricData) (F : M → Y) (μ : ℝ)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (c : X) (s : {r : ℝ // 0 < r}) {y : X} (hy : y ∈ (nativeChart e c s).target) (k : ℕ) :
    iteratedFDeriv ℝ k (chartHistoryTensor g ((s : ℝ)*μ) F (nativeChart e c s)) y =
      iteratedFDeriv ℝ k (fun z ↦ chartHistoryTensor g μ F e (c + (s : ℝ) • z)) y := by
  have same : chartHistoryTensor g ((s : ℝ)*μ) F (nativeChart e c s) =ᶠ[𝓝 y]
      (fun z ↦ chartHistoryTensor g μ F e (c + (s : ℝ) • z)) :=
    Filter.eventuallyEq_of_mem ((nativeChart e c s).open_target.mem_nhds hy)
      (fun _ hz ↦ physicalMultiplier_nativeHistory g F μ e he c s hz)
  exact (same.iteratedFDeriv ℝ k).eq_of_nhds

/-- The physical residual on the two fixed unit slots pays all of order
zero; the only scale factor appearing in order k is the derivative factor s^k. -/
theorem physicalMultiplier_nativeHistory_gain (g : MetricData) (F : M → Y) (μ : ℝ)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (c : X) (s : {r : ℝ // 0 < r}) {y : X} (hy : y ∈ (nativeChart e c s).target) (k : ℕ) :
    iteratedFDeriv ℝ k (chartHistoryTensor g ((s : ℝ)*μ) F (nativeChart e c s)) y =
      (s : ℝ) ^ k • iteratedFDeriv ℝ k (chartHistoryTensor g μ F e) (c + (s : ℝ) • y) := by
  rw [physicalMultiplier_nativeHistory_jet g F μ e he c s hy k]
  simpa only [inv_inv] using GlobalEmbedding.Initialization.iteratedFDeriv_centered_rescaling
    (chartHistoryTensor g μ F e) c (inv_ne_zero s.property.ne') k y

/-- Both the first scheduler entrance and the finite source bounds at the
same realized radius. The tensor is tested on whole observation supports
with the global multiplier sμ. The position is expressed in native target
units and uses the slope μ. -/
structure PhysicalEntryAtScale (A : BufferedScalarAtlas ι n M) (c : ι → X)
    (s : {r : ℝ // 0 < r}) (hs : (s : ℝ) ≤ 1) (b : ℕ → TransferBlock)
    (g : MetricData) (F : M → Y) (μ h : ℝ) (hp : 0 < h) (hsmall : h < 1)
    (threshold : ℕ → ℝ) (ρ : ℝ) (J : ℕ) : Prop where
  entrance : BlockEntrance (PhysicalIterationStandard A c s hs b g F ((s : ℝ)*μ))
    PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0 threshold ρ 0
    (PhysicalIterationState.first h hp hsmall)
  tensor : ∀ i, ∀ y ∈ A.observationSet c s i, ∀ k ≤ J,
    ‖iteratedFDeriv ℝ k (chartHistoryTensor g ((s : ℝ)*μ) F (A.nativeCharts c s i)) y‖ ≤ h
  referencePosition : ∀ i, ∀ y ∈ A.observationSet c s i, ∀ k, 2 ≤ k → k ≤ J →
    ‖iteratedFDeriv ℝ k (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s) y‖ / μ ≤ h

/-- Once the zeroth-order physical debit is paid by an actual smooth map,
the finite positive-order prices can be met by every sufficiently small
common scale. It may additionally be bounded by any positive cap. -/
theorem exists_radius_physicalBlockEntrance (A : BufferedScalarAtlas ι n M) (b : ℕ → TransferBlock)
    (g : MetricData) (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
    (μ h : ℝ) (hμ : 0 < μ) (hp : 0 < h) (hsmall : h < 1)
    (threshold : ℕ → ℝ) (ρ : ℝ) (hentry : h ≤ threshold 0) (J : ℕ) (grade : (b 0).grade ≤ J)
    (zeroOrder : ∀ i, ∀ z ∈ tsupport (A.cutoff i), ‖chartHistoryTensor g μ F (A.chart i) z‖ ≤ h)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ cap ∧ δ ≤ 1 ∧
      ∀ (s : {r : ℝ // 0 < r}), (s : ℝ) ≤ δ → ∀ (c : ι → X) (hs : (s : ℝ) ≤ 1),
        PhysicalEntryAtScale A c s hs b g F μ h hp hsmall threshold ρ J := by
  obtain ⟨r,hr,hr1,table⟩ := exists_initial_native_original_tables A g F smooth hμ hp zeroOrder J
  refine ⟨min cap r, lt_min hcap hr, min_le_left _ _, (min_le_right _ _).trans hr1, ?_⟩
  intro s hsize c hs
  have hs' : (s : ℝ) ≤ r := hsize.trans (min_le_right _ _)
  have physical (i : ι) (y : X) (hy : y ∈ A.observationSet c s i) :
      c i + (s : ℝ) • y ∈ tsupport (A.cutoff i) := by
    change y ∈ tsupport (nativeOuterCutoff (A.cutoff i) (c i) s) at hy
    rwa [nativeOuterCutoff_tsupport] at hy
  have jets (i : ι) (y : X) (hy : y ∈ A.observationSet c s i) (k : ℕ) (hk : k ≤ J) :
      ‖iteratedFDeriv ℝ k (chartHistoryTensor g ((s : ℝ)*μ) F (A.nativeCharts c s i)) y‖ ≤ h := by
    have hz := physical i y hy
    rw [physicalMultiplier_nativeHistory_jet g F μ (A.chart i) (A.smoothChart i) (c i) s
      (A.supportCutoff i hz) k]
    exact (table i (c i) s hs' y hz).1 k hk
  refine ⟨?_,jets,fun i y hy k hk hJ ↦ (table i (c i) s hs' y (physical i y hy)).2 k hk hJ⟩
  refine ⟨?_,hp,hsmall,hentry,?_⟩
  · apply physicalIterationStandard_first A c s hs b g F ((s : ℝ)*μ) smooth h hp hsmall
    intro i y hy k hk
    exact jets i y (A.native_window_subset_cutoff c s hs i (subset_closure hy)) k (hk.trans grade)
  · rw [PhysicalIterationState.first_low]
    simp

/-- A preassigned first amplitude signs the complete block entrance for
the endpoint of a finite installation when the sum of its *actual* metric
errors meets the physical chart price. The fixed observation atlas supplies
B before h, the terminal maps, their slopes and the material radius. -/
theorem exists_installed_physicalBlockEntrance (A : BufferedScalarAtlas ι n M) (b : ℕ → TransferBlock)
    (g : MetricData) (threshold : ℕ → ℝ) (ρ : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (h : ℝ) (hp : 0 < h) (hsmall : h < 1), h ≤ threshold 0 →
      ∀ (F : ℕ → M → Y) (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
      (slope error : ℕ → ℝ) (m J : ℕ) (μ d : ℝ),
      (b 0).grade ≤ J → ContMDiff IM IY ∞ (F m) → 0 < μ → (∀ i < m, 0 < slope i) →
      0 ≤ d → (∀ i < m, 0 ≤ error i) → (d + installationErrorCharge μ slope error m) * B ^ 2 ≤ h →
      (∀ x p, |(originalResidual g (F 0) x p p - ∑ i ∈ Finset.range m, debit i x p p) / μ ^ 2| ≤
        d * g.inner x p p) →
      (∀ i < m, ∀ x p, |ActualMetricHistory.stageError F debit slope i x p p| ≤ error i * g.inner x p p) →
      ∀ cap : ℝ, 0 < cap → ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ cap ∧
        ∃ hs : (s : ℝ) ≤ 1, ∀ c : ι → X,
          PhysicalEntryAtScale A c s hs b g (F m) μ h hp hsmall threshold ρ J := by
  obtain ⟨B,hB,price⟩ := exists_initial_physical_metric_price A g
  refine ⟨B,hB,?_⟩
  intro h hp hsmall hentry F debit slope error m J μ d grade smooth hμ slopes hd herr paid start ops cap hcap
  have hsum : 0 ≤ installationErrorCharge μ slope error m :=
    Finset.sum_nonneg (fun i hi ↦ mul_nonneg (sq_nonneg _) (herr i (Finset.mem_range.mp hi)))
  have zeroOrder := price (F m) μ (d + installationErrorCharge μ slope error m) h
    (add_nonneg hd hsum) hp.le paid (fun x p ↦ installed_terminal_diagonal g F debit slope error m hμ
      slopes x p (start x p) (fun i hi ↦ ops i hi x p))
  obtain ⟨δ,hδ,hδc,hδ1,all⟩ := exists_radius_physicalBlockEntrance A b g (F m) smooth μ h
    hμ hp hsmall threshold ρ hentry J grade zeroOrder cap hcap
  exact ⟨⟨δ,hδ⟩,hδc,hδ1,fun c ↦ all ⟨δ,hδ⟩ le_rfl c hδ1⟩

/-- One common metric allowance divided among m measured operations.
An error measured in the stage slope must first be converted to the
reference slope. The unspent extra share also covers the empty history. -/
def initialStageTolerance (μ : ℝ) (slope : ℕ → ℝ) (m : ℕ) (η : ℝ) (i : ℕ) : ℝ :=
  (μ / slope i)^2 * (η / ((m : ℝ) + 1))

theorem initialStageTolerance_nonneg (μ : ℝ) (slope : ℕ → ℝ) (m : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (i : ℕ) : 0 ≤ initialStageTolerance μ slope m η i := by
  unfold initialStageTolerance
  positivity

theorem initialStageTolerance_charge {μ : ℝ} (slope : ℕ → ℝ) (m : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hμ : 0 < μ) (hslope : ∀ i < m, 0 < slope i) :
    installationErrorCharge μ slope (initialStageTolerance μ slope m η) m ≤ η := by
  have hterm (i : ℕ) (hi : i ∈ Finset.range m) :
      (slope i / μ)^2 * initialStageTolerance μ slope m η i = η / ((m : ℝ) + 1) := by
    unfold initialStageTolerance
    rw [← mul_assoc, ← mul_pow]
    have same : slope i / μ * (μ / slope i) = 1 := by
      field_simp [hμ.ne', (hslope i (Finset.mem_range.mp hi)).ne'] <;> ring
    rw [same, one_pow, one_mul]
  calc
    installationErrorCharge μ slope (initialStageTolerance μ slope m η) m =
        ∑ _i ∈ Finset.range m, η / ((m : ℝ) + 1) := Finset.sum_congr rfl hterm
    _ = (m : ℝ) * (η / ((m : ℝ) + 1)) := by simp [nsmul_eq_mul]
    _ ≤ ((m : ℝ) + 1) * (η / ((m : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = η := by
      have hm : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm] <;> ring

/-- A bound in the divided original metric gives the half-relative bound
needed by the first-array guard on the same physical map. -/
theorem physical_half_relative_of_divided (g : MetricData) (F : M → Y) {μ d : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hd : 0 ≤ d) (hhalf : d ≤ 1/2)
    (diagonal : ∀ x p, |originalResidual g F x p p / μ^2| ≤ d*g.inner x p p) :
    ∀ x p, |originalResidual g F x p p| ≤ (1/2 : ℝ)*g.inner x p p := by
  have mult : d*μ^2 ≤ 1/2 :=
    (mul_le_of_le_one_right hd (pow_le_one₀ hμ.le hμ1)).trans hhalf
  intro x p
  have nonnegative : 0 ≤ g.inner x p p := by
    by_cases hz : p = 0
    · simp [hz]
    · exact (g.pos x p hz).le
  have h := diagonal x p
  rw [abs_div, abs_of_nonneg (sq_nonneg μ)] at h
  calc
    _ ≤ (d*g.inner x p p)*μ^2 := (div_le_iff₀ (sq_pos_of_pos hμ)).mp h
    _ = (d*μ^2)*g.inner x p p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right mult nonnegative

/-- Choose the tolerance of the slow debit and every weighted installation
error before the stage count, actual source maps, terminal slope and final
scale. Its realization provides the original half-relative metric guard
and the concrete scheduler entrance simultaneously. -/
theorem exists_prepriced_physicalEntry (A : BufferedScalarAtlas ι n M) (b : ℕ → TransferBlock)
    (g : MetricData) (threshold : ℕ → ℝ) (ρ : ℝ)
    (h : ℝ) (hp : 0 < h) (hhalf : h ≤ 1/2) (hentry : h ≤ threshold 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ (F : ℕ → M → Y) (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
      (slope : ℕ → ℝ) (m J : ℕ) (μ : ℝ), (b 0).grade ≤ J → ContMDiff IM IY ∞ (F m) →
      0 < μ → μ ≤ 1 → (∀ i < m, 0 < slope i) →
      (∀ x p, |(originalResidual g (F 0) x p p - ∑ i ∈ Finset.range m, debit i x p p) / μ^2| ≤
        η*g.inner x p p) →
      (∀ i < m, ∀ x p, |ActualMetricHistory.stageError F debit slope i x p p| ≤
        initialStageTolerance μ slope m η i * g.inner x p p) →
      (∀ x p, |originalResidual g (F m) x p p| ≤ (1/2 : ℝ)*g.inner x p p) ∧
      ∀ cap : ℝ, 0 < cap → ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ cap ∧
        ∃ hs : (s : ℝ) ≤ 1, ∀ c : ι → X,
          PhysicalEntryAtScale A c s hs b g (F m) μ h hp (hhalf.trans_lt (by norm_num))
            threshold ρ J := by
  obtain ⟨B,hB,entrance⟩ := exists_installed_physicalBlockEntrance A b g threshold ρ
  let P := max 1 B
  have hP1 : 1 ≤ P := le_max_left _ _
  have hP : 0 < P := zero_lt_one.trans_le hP1
  let η := h / (2 * P^2)
  have hη : 0 < η := div_pos hp (mul_pos (by norm_num) (sq_pos_of_pos hP))
  have amount : (η + η) * P^2 = h := by
    dsimp [η]
    field_simp [hP.ne']
    <;> ring
  have doubled : η + η ≤ h := by
    calc
      _ = (η + η)*1^2 := by ring
      _ ≤ (η + η)*P^2 := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ zero_le_one hP.le).mpr hP1) (add_nonneg hη.le hη.le)
      _ = h := amount
  refine ⟨η,hη,?_⟩
  intro F debit slope m J μ grade smooth hμ hμ1 hslope start stages
  let error := initialStageTolerance μ slope m η
  have err : ∀ i < m, 0 ≤ error i := fun i _ ↦ initialStageTolerance_nonneg μ slope m hη.le i
  have cost : installationErrorCharge μ slope error m ≤ η := initialStageTolerance_charge slope m hη.le hμ hslope
  have nonneg : 0 ≤ installationErrorCharge μ slope error m :=
    Finset.sum_nonneg (fun i hi ↦ mul_nonneg (sq_nonneg _) (err i (Finset.mem_range.mp hi)))
  have pair : η + installationErrorCharge μ slope error m ≤ η + η := add_le_add (le_refl η) cost
  have paid : (η + installationErrorCharge μ slope error m) * B^2 ≤ h := by
    apply (mul_le_mul_of_nonneg_right pair (sq_nonneg B)).trans
    exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hB.le hP.le).mpr (le_max_right _ _))
      (add_nonneg hη.le hη.le)).trans_eq amount
  refine ⟨?_, entrance h hp (hhalf.trans_lt (by norm_num)) hentry F debit slope error m J μ η
    grade smooth hμ hslope hη.le err paid start stages⟩
  exact physical_half_relative_of_divided g (F m) hμ hμ1 (add_nonneg hη.le nonneg)
    (pair.trans (doubled.trans hhalf))
    (fun x p ↦ installed_terminal_diagonal g F debit slope error m hμ hslope x p (start x p)
      (fun i hi ↦ stages i hi x p))

/-- The manuscript's exact selection order. The prepaid block family and
low reserve first select h₀=min(1/2,t₀) and a positive physical tolerance η.
The realized finite installation then supplies its slope and its actual
terminal map. Finally a single material scale works for every origin, with
the already elected t_r and initial low position zero. -/
theorem exists_uniform_installed_physicalEntry (A : BufferedScalarAtlas ι n M) (b : ℕ → TransferBlock)
    (g : MetricData) (analytic : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (ha : ∀ r, 0 < analytic r) :
    let h := physicalInitialAmplitude A b analytic ρ hρ
    let threshold := physicalUniformThreshold A b analytic ρ hρ
    let hp : 0 < h := (physicalInitialAmplitude_spec A b analytic ρ hρ ha).1
    let hsmall : h < 1 := (physicalInitialAmplitude_spec A b analytic ρ hρ ha).2.1.trans_lt (by norm_num)
    ∃ η : ℝ, 0 < η ∧ ∀ (F : ℕ → M → Y)
      (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
      (slope : ℕ → ℝ) (m J : ℕ) (μ : ℝ), (b 0).grade ≤ J → ContMDiff IM IY ∞ (F m) →
      0 < μ → μ ≤ 1 → (∀ i < m, 0 < slope i) →
      (∀ x p, |(originalResidual g (F 0) x p p - ∑ i ∈ Finset.range m, debit i x p p) / μ^2| ≤
        η*g.inner x p p) →
      (∀ i < m, ∀ x p, |ActualMetricHistory.stageError F debit slope i x p p| ≤
        initialStageTolerance μ slope m η i * g.inner x p p) →
      (∀ x p, |originalResidual g (F m) x p p| ≤ (1/2 : ℝ)*g.inner x p p) ∧
      ∀ cap : ℝ, 0 < cap → ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ cap ∧
        ∃ hs : (s : ℝ) ≤ 1, ∀ c : ι → X,
          PhysicalEntryAtScale A c s hs b g (F m) μ h hp hsmall threshold ρ J := by
  intro h threshold hp hsmall
  obtain ⟨_,hhalf,hentry⟩ := physicalInitialAmplitude_spec A b analytic ρ hρ ha
  exact exists_prepriced_physicalEntry A b g threshold ρ h hp hhalf hentry

#print axioms physicalMultiplier_nativeHistory_gain
#print axioms exists_radius_physicalBlockEntrance
#print axioms initialStageTolerance_charge
#print axioms exists_uniform_installed_physicalEntry

end CriticalEmbedding.Convergence
end
