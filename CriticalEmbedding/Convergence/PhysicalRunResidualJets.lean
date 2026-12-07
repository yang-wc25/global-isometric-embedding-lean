import CriticalEmbedding.Convergence.PhysicalStandardEllipticity
import CriticalEmbedding.Convergence.PhysicalResidualDecay

/-!
# Every fixed jet of the original residual on the same physical run

The input is the actual standardized class of the attained state. Its
incoming width is h^B and B times any currently observable order is less
than one half. Removing that width therefore leaves a positive power of
the actual amplitude. No smoothed comparison tensor replaces the original
metric residual in these conclusions.

The native and physical observations use the same fixed installation
scale. A physical derivative of order k costs s^(-k); the two tensor-slot
factors have already canceled against (s mu)^2. This price is fixed for
the whole run. Every fixed order eventually becomes observable, hence
the original physical residual jets converge uniformly to zero on the
covering windows and their norms are absolutely summable at every point.
-/

noncomputable section
open Filter Manifold Bundle Set GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) runResidualFormSeminorm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] : SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype ι]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "MetricData" => Reference.Draft.Metric n M
local notation "State" => PhysicalIterationState (n := n) (M := M)

/-- Restore the original residual after taking its actual chart derivative.
Only the slope normalization is removed; the chart and actual map stay fixed. -/
theorem originalResidual_jet_norm_eq (g : MetricData) (F : M → Y)
    (hF : ContMDiff IM IY ∞ F) {μ : ℝ} (hμ : μ ≠ 0)
    (e : OpenPartialHomeomorph M X) (he : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (z : X) (hz : z ∈ e.target) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (chartTensorField e (originalResidual g F)) z‖ =
      μ^2 * ‖iteratedFDeriv ℝ k (chartHistoryTensor g μ F e) z‖ := by
  have regular : ContDiffAt ℝ k (chartTensorField e (originalResidual g F)) z :=
    ((chartTensorField_originalResidual_contDiffOn e he g F hF).contDiffAt
      (e.open_target.mem_nhds hz)).of_le (by simp)
  have same : iteratedFDeriv ℝ k (chartHistoryTensor g μ F e) z =
      (μ^2)⁻¹ • iteratedFDeriv ℝ k (chartTensorField e (originalResidual g F)) z := by
    change iteratedFDeriv ℝ k ((μ^2)⁻¹ • chartTensorField e (originalResidual g F)) z = _
    exact iteratedFDeriv_const_smul_apply regular
  rw [same,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg μ)),
    ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hμ),one_mul]

variable (A : BufferedScalarAtlas ι n M) (c : ι → X) (s : {t : ℝ // 0 < t})
  (hs : (s : ℝ) ≤ 1) (B : ℕ → TransferBlock) (g : MetricData) (Fstar : M → Y)
  (μ : ℝ)

local notation "G" => TransferAtlas.ofBufferedScalarAtlas A c s hs

/-- At an observable order, the true current class pays the entire divided
native residual. Its derivative bound is uniform over all sampling points. -/
theorem PhysicalIterationStandard.native_history_jet_le
    (hstar : ContMDiff IM IY ∞ Fstar)
    (grades : ∀ r, (B r).grade = Checks.outputGrade (blockExponent r))
    {r : ℕ} {p : State}
    (standard : PhysicalIterationStandard A c s hs B g Fstar ((s : ℝ)*μ) r p)
    (k : ℕ) (hk : k ≤ Checks.observedGrade (blockExponent r))
    (i : ι) (y : X) (hy : y ∈ atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius) :
    ‖iteratedFDeriv ℝ k
      (chartHistoryTensor g ((s : ℝ)*μ) (installedPosition Fstar p.position ((s : ℝ)*μ))
        (A.nativeCharts c s i)) y‖ ≤ p.amplitude^(1/2 : ℝ) := by
  have order : k ≤ (B r).grade := by
    rw [grades]
    exact hk.trans (observedGrade_le_output r)
  have row := standard.1.tensor i y hy k order
  have smooth : ContMDiff IM IY ∞ (installedPosition Fstar p.position ((s : ℝ)*μ)) :=
    hstar.add (contMDiff_const_rescale p.position p.smooth ((s : ℝ)*μ))
  have target : y ∈ (G.chart i).target := G.outer_window_subset_target i hy
  rw [normalizedTransferDemand_jet_eq g _ _ smooth (G.chart i) (G.maximal i)
    y target k p.width p.positive] at row
  have weighted : p.width^k * ‖iteratedFDeriv ℝ k
      (chartHistoryTensor g ((s : ℝ)*μ) (installedPosition Fstar p.position ((s : ℝ)*μ))
        (A.nativeCharts c s i)) y‖ ≤ p.amplitude :=
    ((div_le_iff₀ p.positive).mp row).trans_eq (one_mul _)
  have unweighted : ‖iteratedFDeriv ℝ k
      (chartHistoryTensor g ((s : ℝ)*μ) (installedPosition Fstar p.position ((s : ℝ)*μ))
        (A.nativeCharts c s i)) y‖ ≤ p.amplitude / p.width^k := by
    apply (le_div_iff₀ (pow_pos p.width_pos k)).mpr
    simpa only [mul_comm] using weighted
  exact unweighted.trans (incoming_width_residual_decay p.positive p.small.le
    p.nonnegativeExponent standard.2 hk)

/-- The same bound in the original physical chart, including every frame
derivative. Its k=0 price has no inverse spatial-scale factor. -/
theorem PhysicalIterationStandard.original_residual_jet_le
    (hstar : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ)
    (grades : ∀ r, (B r).grade = Checks.outputGrade (blockExponent r))
    {r : ℕ} {p : State}
    (standard : PhysicalIterationStandard A c s hs B g Fstar ((s : ℝ)*μ) r p)
    (k : ℕ) (hk : k ≤ Checks.observedGrade (blockExponent r))
    (i : ι) (y : X) (hy : y ∈ atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius) :
    ‖iteratedFDeriv ℝ k
      (chartTensorField (A.chart i) (originalResidual g (installedPosition Fstar p.position ((s : ℝ)*μ))))
      (c i + (s : ℝ) • y)‖ ≤ (μ^2 / (s : ℝ)^k) * p.amplitude^(1/2 : ℝ) := by
  let F := installedPosition Fstar p.position ((s : ℝ)*μ)
  have smooth : ContMDiff IM IY ∞ F :=
    hstar.add (contMDiff_const_rescale p.position p.smooth ((s : ℝ)*μ))
  have target : y ∈ (A.nativeCharts c s i).target := G.outer_window_subset_target i hy
  have physical : c i + (s : ℝ) • y ∈ (A.chart i).target := target
  have native := PhysicalIterationStandard.native_history_jet_le A c s hs B g Fstar μ
    hstar grades standard k hk i y hy
  rw [physicalMultiplier_nativeHistory_gain g F μ (A.chart i) (A.smoothChart i)
    (c i) s target k,norm_smul,Real.norm_of_nonneg (pow_nonneg s.property.le k)] at native
  have divided : ‖iteratedFDeriv ℝ k (chartHistoryTensor g μ F (A.chart i))
      (c i + (s : ℝ) • y)‖ ≤ p.amplitude^(1/2 : ℝ)/(s : ℝ)^k := by
    apply (le_div_iff₀ (pow_pos s.property k)).mpr
    simpa only [mul_comm] using native
  calc
    _ = μ^2 * ‖iteratedFDeriv ℝ k (chartHistoryTensor g μ F (A.chart i))
        (c i + (s : ℝ) • y)‖ :=
      originalResidual_jet_norm_eq g F smooth hμ.ne' (A.chart i) (A.smoothChart i) _ physical k
    _ ≤ μ^2 * (p.amplitude^(1/2 : ℝ)/(s : ℝ)^k) :=
      mul_le_mul_of_nonneg_left divided (sq_nonneg μ)
    _ = _ := by ring

variable (hstar : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ)
  (grades : ∀ r, (B r).grade = Checks.outputGrade (blockExponent r))
  (β threshold : ℕ → ℝ) (ρ : ℝ) (entry : ℕ → ℕ) (strict : StrictMono entry)
  (state : ℕ → State)
  (legal : ∀ j, PhysicalFiniteStep A c s hs B g Fstar ((s : ℝ)*μ) β threshold ρ
    (stageIndex entry j) (state j) (state (j+1)))

include hstar hμ grades strict legal

/-- Every fixed order is paid eventually by the classes of this specified
run. Neither the number of repetitions nor a second residual estimate is
an input. The price depends on k and the fixed s, not on the operation index. -/
theorem physical_run_original_residual_jet_bound (k : ℕ) :
    ∀ᶠ j in atTop, ∀ i : ι, ∀ y ∈ atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius,
      ‖iteratedFDeriv ℝ k
        (chartTensorField (A.chart i)
          (originalResidual g (installedPosition Fstar (state j).position ((s : ℝ)*μ))))
        (c i + (s : ℝ) • y)‖ ≤ (μ^2/(s : ℝ)^k) * (state j).amplitude^(1/2 : ℝ) := by
  have growth := tendsto_observedGrade_atTop.comp (tendsto_stageIndex_atTop entry strict)
  filter_upwards [(tendsto_atTop.1 growth) k] with j hj
  exact PhysicalIterationStandard.original_residual_jet_le A c s hs B g Fstar μ hstar hμ
    grades (legal j).input k hj

/-- Uniform convergence of every original residual jet on all the covering
physical windows. The epsilon is shared by every point and every chart. -/
theorem physical_run_original_residual_jets_uniform (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ i : ι, ∀ y ∈ atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius,
      ‖iteratedFDeriv ℝ k
        (chartTensorField (A.chart i)
          (originalResidual g (installedPosition Fstar (state j).position ((s : ℝ)*μ))))
        (c i + (s : ℝ) • y)‖ < ε := by
  have decay := tendsto_amplitude_zero (fun j ↦ (state j).amplitude)
    (state 0).positive (state 0).small (fun j ↦ (legal j).amplitude)
  have cost : Tendsto (fun j ↦ (μ^2/(s : ℝ)^k) * (state j).amplitude^(1/2 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (decay.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1/2)).const_mul (μ^2/(s : ℝ)^k)
  filter_upwards [physical_run_original_residual_jet_bound A c s hs B g Fstar μ hstar hμ
    grades β threshold ρ entry strict state legal k, cost.eventually_lt_const hε] with j bounds small
  exact fun i y hy ↦ (bounds i y hy).trans_lt small

/-- Uniform convergence in the actual multilinear operator space, on
each fixed physical sampling window of the same installation. -/
theorem physical_run_original_residual_jets_tendsto (k : ℕ) (i : ι) :
    TendstoUniformlyOn
      (fun j y ↦ iteratedFDeriv ℝ k
        (chartTensorField (A.chart i)
          (originalResidual g (installedPosition Fstar (state j).position ((s : ℝ)*μ))))
        (c i + (s : ℝ) • y))
      (fun _ ↦ 0) atTop (atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [physical_run_original_residual_jets_uniform A c s hs B g Fstar μ hstar hμ
    grades β threshold ρ entry strict state legal k ε hε] with j hj
  intro y hy
  simpa only [dist_zero_left,dist_zero_right] using hj i y hy

/-- Absolute summability of the derivatives of the actual original metric
residual. The finitely many early operations need no high-grade bound. -/
theorem physical_run_original_residual_jets_summable (k : ℕ) (i : ι) (y : X)
    (hy : y ∈ atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius) :
    Summable (fun j ↦ ‖iteratedFDeriv ℝ k
      (chartTensorField (A.chart i)
        (originalResidual g (installedPosition Fstar (state j).position ((s : ℝ)*μ))))
      (c i + (s : ℝ) • y)‖) := by
  have powers := amplitude_power_summable (fun j ↦ (state j).amplitude)
    (state 0).positive (state 0).small (fun j ↦ (legal j).amplitude)
    (1/2 : ℝ) (by norm_num)
  apply Summable.of_norm_bounded_eventually_nat (powers.mul_left (μ^2/(s : ℝ)^k))
  filter_upwards [physical_run_original_residual_jet_bound A c s hs B g Fstar μ hstar hμ
    grades β threshold ρ entry strict state legal k] with j hj
  simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hj i y hy

#print axioms PhysicalIterationStandard.native_history_jet_le
#print axioms PhysicalIterationStandard.original_residual_jet_le
#print axioms physical_run_original_residual_jet_bound
#print axioms physical_run_original_residual_jets_uniform
#print axioms physical_run_original_residual_jets_tendsto
#print axioms physical_run_original_residual_jets_summable

end CriticalEmbedding.Convergence
end
