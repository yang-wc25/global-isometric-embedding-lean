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

local instance (priority := 2300) (d : ℕ) : NormedAddCommGroup (ChartForm (E d)) :=
  inferInstanceAs (NormedAddCommGroup (E d →L[ℝ] E d →L[ℝ] ℝ))
local instance (priority := 2300) (d : ℕ) : NormedSpace ℝ (ChartForm (E d)) :=
  inferInstanceAs (NormedSpace ℝ (E d →L[ℝ] E d →L[ℝ] ℝ))

private theorem runResidual_real_jet_norm_smul {U Z : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {k : ℕ}
    (a : ℝ) (D : U [×k]→L[ℝ] Z) :
    ‖a • D‖ = |a| * ‖D‖ := by
  rw [norm_smul,Real.norm_eq_abs]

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
  rw [same,runResidual_real_jet_norm_smul,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg μ)),
    ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 hμ),one_mul]

variable (A : BufferedScalarAtlas ι n M) (c : ι → E n) (s : {t : ℝ // 0 < t})
  (hs : (s : ℝ) ≤ 1) (B : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
  (Fstar : M → E (criticalDim n)) (μ : ℝ)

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
  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
  have order : k ≤ (B r).grade := by
    rw [grades]
    exact hk.trans (observedGrade_le_output r)
  have row := standard.1.tensor i y hy k order
  have smooth : ContMDiff IM IY ∞ (installedPosition Fstar p.position ((s : ℝ)*μ)) :=
    hstar.add (contMDiff_const_rescale p.position p.smooth ((s : ℝ)*μ))
  have target : y ∈ ((G).chart i).target := (G).outer_window_subset_target i hy
  rw [normalizedTransferDemand_jet_eq g _ _ smooth ((G).chart i) ((G).maximal i)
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
  let G := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let F := installedPosition Fstar p.position ((s : ℝ)*μ)
  have smooth : ContMDiff IM IY ∞ F :=
    hstar.add (contMDiff_const_rescale p.position p.smooth ((s : ℝ)*μ))
  have target : y ∈ (A.nativeCharts c s i).target := (G).outer_window_subset_target i hy
  have physical : c i + (s : ℝ) • y ∈ (A.chart i).target := target
  have native := PhysicalIterationStandard.native_history_jet_le A c s hs B g Fstar μ
    hstar grades standard k hk i y hy
  rw [physicalMultiplier_nativeHistory_gain g F μ (A.chart i) (A.smoothChart i)
    (c i) s target k,runResidual_real_jet_norm_smul,abs_of_nonneg (pow_nonneg s.property.le k)] at native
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

variable (hstar : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fstar) (hμ : 0 < μ)
  (grades : ∀ r, (B r).grade = Checks.outputGrade (blockExponent r))
  (β threshold : ℕ → ℝ) (ρ : ℝ) (entry : ℕ → ℕ) (strict : StrictMono entry)
  (state : ℕ → PhysicalIterationState (n := n) (M := M))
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

/-- After a fixed order has become observable, every suffix of the original
residual has a quantitative absolute budget. The starting amplitude is the
amplitude of that actual suffix, and the waiting index is shared by all
points and all the covering chart windows. -/
theorem physical_run_original_residual_jets_tail (k : ℕ) :
    ∃ J : ℕ, ∀ N ≥ J,
      0 < 1 - (state N).amplitude^((1/2 : ℝ)*((65/32 : ℝ)-1)) ∧
      ∀ i : ι, ∀ y ∈ atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius,
        (∑' l : ℕ, ‖iteratedFDeriv ℝ k
          (chartTensorField (A.chart i)
            (originalResidual g (installedPosition Fstar (state (l+N)).position ((s : ℝ)*μ))))
          (c i + (s : ℝ) • y)‖) ≤
          (μ^2/(s : ℝ)^k) * ((state N).amplitude^(1/2 : ℝ) /
            (1 - (state N).amplitude^((1/2 : ℝ)*((65/32 : ℝ)-1)))) := by
  obtain ⟨J,paid⟩ := eventually_atTop.mp
    (physical_run_original_residual_jet_bound A c s hs B g Fstar μ hstar hμ
      grades β threshold ρ entry strict state legal k)
  refine ⟨J,?_⟩
  intro N hN
  have gap : 0 < 1 - (state N).amplitude^((1/2 : ℝ)*((65/32 : ℝ)-1)) :=
    sub_pos.mpr (Real.rpow_lt_one (state N).positive.le (state N).small (by norm_num))
  refine ⟨gap,?_⟩
  intro i y hy
  let h := fun j ↦ (state j).amplitude
  let C := μ^2/(s : ℝ)^k
  have positive : 0 ≤ C := div_nonneg (sq_nonneg μ) (pow_pos s.property k).le
  have hpowers : Summable (fun j ↦ h j^(1/2 : ℝ)) :=
    amplitude_power_summable h (state 0).positive (state 0).small
      (fun j ↦ (legal j).amplitude) (1/2 : ℝ) (by norm_num)
  have big : Summable (fun l ↦ h (l+N)^(1/2 : ℝ)) :=
    (summable_nat_add_iff N).mpr hpowers
  have absolute := physical_run_original_residual_jets_summable A c s hs B g Fstar μ
    hstar hμ grades β threshold ρ entry strict state legal k i y hy
  have tailSum := (summable_nat_add_iff N).mpr absolute
  calc
    _ ≤ ∑' l : ℕ, C * h (l+N)^(1/2 : ℝ) :=
      tailSum.tsum_le_tsum (fun l ↦ paid (l+N) (by omega) i y hy) (big.mul_left C)
    _ = C * ∑' l : ℕ, h (l+N)^(1/2 : ℝ) := big.tsum_mul_left C
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (amplitude_power_tail h (state 0).positive (state 0).small
        (fun j ↦ (legal j).amplitude) (1/2 : ℝ) (by norm_num) N) positive

/-- The original residual jet series itself is summable, in the same
continuous multilinear operator space used to measure each of its terms.
The vector-valued suffix is bounded by the absolute suffix above. -/
theorem physical_run_original_residual_jet_series (k : ℕ) (i : ι) (y : X)
    (hy : y ∈ atlasTaylorWindow A.part (A.nativeCharts c s) i A.radius) :
    Summable (fun j ↦ iteratedFDeriv ℝ k
      (chartTensorField (A.chart i)
        (originalResidual g (installedPosition Fstar (state j).position ((s : ℝ)*μ))))
      (c i + (s : ℝ) • y)) :=
  (physical_run_original_residual_jets_summable A c s hs B g Fstar μ hstar hμ
    grades β threshold ρ entry strict state legal k i y hy).of_norm

/-- Uniform absolute convergence over the disjoint collection of all fixed
sampling windows. The same scalar majorant controls the norm series and
the vector series, so both use one waiting index for every chart and point. -/
theorem physical_run_original_residual_jet_series_uniform (k : ℕ) :
    let jets := fun j (q : ι × X) ↦ iteratedFDeriv ℝ k
      (chartTensorField (A.chart q.1)
        (originalResidual g (installedPosition Fstar (state j).position ((s : ℝ)*μ))))
      (c q.1 + (s : ℝ) • q.2)
    let windows := {q : ι × X | q.2 ∈ atlasTaylorWindow A.part (A.nativeCharts c s) q.1 A.radius}
    TendstoUniformlyOn (fun N q ↦ ∑ j ∈ Finset.range N, jets j q)
      (fun q ↦ ∑' j, jets j q) atTop windows ∧
      TendstoUniformlyOn (fun N q ↦ ∑ j ∈ Finset.range N, ‖jets j q‖)
        (fun q ↦ ∑' j, ‖jets j q‖) atTop windows := by
  intro jets windows
  let C := μ^2/(s : ℝ)^k
  let h := fun j ↦ (state j).amplitude^(1/2 : ℝ)
  have summable : Summable h := amplitude_power_summable (fun j ↦ (state j).amplitude)
    (state 0).positive (state 0).small (fun j ↦ (legal j).amplitude) (1/2 : ℝ) (by norm_num)
  have major : ∀ᶠ j in atTop, ∀ q ∈ windows, ‖jets j q‖ ≤ C*h j := by
    filter_upwards [physical_run_original_residual_jet_bound A c s hs B g Fstar μ hstar hμ
      grades β threshold ρ entry strict state legal k] with j bound
    exact fun q hq ↦ bound q.1 q.2 hq
  refine ⟨tendstoUniformlyOn_tsum_nat_eventually (summable.mul_left C) major,?_⟩
  apply tendstoUniformlyOn_tsum_nat_eventually (summable.mul_left C)
  filter_upwards [major] with j bound
  intro q hq
  simpa only [norm_norm] using bound q hq

#print axioms originalResidual_jet_norm_eq
#print axioms PhysicalIterationStandard.native_history_jet_le
#print axioms PhysicalIterationStandard.original_residual_jet_le
#print axioms physical_run_original_residual_jet_bound
#print axioms physical_run_original_residual_jets_uniform
#print axioms physical_run_original_residual_jets_tendsto
#print axioms physical_run_original_residual_jets_summable
#print axioms physical_run_original_residual_jets_tail
#print axioms physical_run_original_residual_jet_series
#print axioms physical_run_original_residual_jet_series_uniform

end CriticalEmbedding.Convergence
end
