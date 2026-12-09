import CriticalEmbedding.Convergence.PhysicalConstructedEndpoint
import CriticalEmbedding.Convergence.PhysicalMetricSeries

/-! Absolute convergence of the original metric on a specified attained
physical run. Its own finite edges give the velocity germs, its own
entrances pay the quotas, and the current class identifies its original
residual in fixed physical charts. -/

noncomputable section
open Manifold Bundle Set Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators Topology NNReal ENNReal Manifold

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance 2100] physicalMetricFiberSeminorm
attribute [local instance 2400] physicalMetricFiberNorm physicalTangentDualContinuousAdd

variable {n : ℕ} {M ι : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype ι] [CompactSpace M] [T2Space M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "State" => PhysicalIterationState (n := n) (M := M)

/-- This price uses only the fixed physical observation atlas and the
auxiliary metric. It is common to every material scaling and every run. -/
def physicalRunMetricPrice (A : BufferedScalarAtlas ι n M) (auxiliary : Reference.Draft.Metric n M) : ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Endpoint.exists_moving_velocity_chart_price auxiliary A (criticalDim n))))

/-- The legal edges at the attained entrances suffice for the geometric
block sum. The interval lengths and the subsequent exit tests do not
enter as additional inputs to this estimate. -/
theorem physical_run_movement_budget
    (A : BufferedScalarAtlas ι n M) (B : ℕ → TransferBlock) (g : Reference.Draft.Metric n M)
    (Fstar : M → Y) (c : ι → X) (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1)
    (σ : ℝ) (β threshold : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (under : ∀ r, threshold r ≤ movementThreshold (B r).velocityPrice ρ hρ r)
    (entry : ℕ → ℕ) (hzero : entry 0 = 0) (strict : StrictMono entry)
    (state : ℕ → State) (legal : ∀ j, PhysicalFiniteStep A c s hs B g Fstar σ β threshold ρ
      (stageIndex entry j) (state j) (state (j+1))) :
    let t := fun j ↦ ((B (stageIndex entry j)).velocityPrice : ℝ) * (state j).amplitude^(1/3 : ℝ)
    0 ≤ t ∧ (∀ r, ∑ j ∈ Finset.Ico (entry r) (entry (r+1)), t j ≤ movementQuota ρ r) ∧
      Summable t ∧ (∑' j, t j) ≤ ρ/4 := by
  apply scheduled_movement_budget entry strict hzero (fun j ↦ (state j).amplitude)
    (fun r ↦ ((B r).velocityPrice : ℝ)) (state 0).positive (state 0).small
    (fun j ↦ (legal j).amplitude) (fun r ↦ (B r).velocityPrice.property) ρ hρ
  intro r
  have e := (legal (entry r)).entry
  rw [stageIndex_at_entry entry strict hzero r] at e
  exact e.trans (under r)

/-- Each original physical map is installed at `σ = s * μ`. The
`j`-th global physical increment is exactly that multiplier applied to
the difference of successive stored displacements. The chart and actual
fiber accounts keep the separate scale factors on position and slope. -/
theorem physicalMetricSeries_of_physical_run
    (A : BufferedScalarAtlas ι n M) (B : ℕ → TransferBlock) (g auxiliary : Reference.Draft.Metric n M)
    (Fstar : M → Y) (hstar : ContMDiff IM IY ∞ Fstar)
    (grades : ∀ r, (B r).grade = Checks.outputGrade (blockExponent r)) (heps : ∀ r, (B r).ε = blockExponent r/2048)
    (β threshold : ℕ → ℝ) (hβ0 : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
    (ρ : ℝ) (hρ : 0 < ρ) (under : ∀ r, threshold r ≤ movementThreshold (B r).velocityPrice ρ hρ r)
    (c : ι → X) (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (entry : ℕ → ℕ) (hzero : entry 0 = 0) (strict : StrictMono entry)
    (start : State) (state : ℕ → State) (hstart : state 0 = start)
    (legal : ∀ j, PhysicalFiniteStep A c s hs B g Fstar ((s : ℝ)*μ) β threshold ρ
      (stageIndex entry j) (state j) (state (j+1))) :
    let σ := (s : ℝ)*μ
    let F := fun j ↦ installedPosition Fstar (state j).position σ
    let U := fun j ↦ σ • PhysicalIterationState.move (state j) (state (j+1))
    let price := physicalRunMetricPrice A auxiliary
    let t := fun j ↦ ((B (stageIndex entry j)).velocityPrice : ℝ) * (state j).amplitude^(1/3 : ℝ)
    let a := fun j ↦ (price*μ*t j).toNNReal
    let value := fun j ↦ price*σ*t j
    let S := price*μ*(ρ/4)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    0 < price ∧ (∑' j, (a j : ℝ)) ≤ S ∧ (∑' j, value j) ≤ price*σ*(ρ/4) ∧
      Endpoint.AmbientIncrementBudgets auxiliary U (price*(ρ/4)) a value ∧
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ (∀ x, ‖actualVelocity (I := IM) (installedPosition Fstar start.position σ) x‖ ≤ C₀) ∧
        ∀ x, PhysicalMetricSeriesAt F U x a (C₀ + ∑' j, (a j : ℝ)) ∧
          (∑' j, ‖physicalMetricChange F x j‖) ≤ 2*(C₀+S)*S + S^2 ∧
          (∀ N, ∑ j ∈ Finset.range N, physicalMetricChange F x j = physicalGramAt (F N) x - physicalGramAt (F 0) x) ∧
          HasSum (physicalMetricChange F x) (g.inner x - physicalGramAt (F 0) x) ∧
          (∑' j, physicalCrossAt (F j) (U j) x) + (∑' j, physicalGramAt (U j) x) =
            g.inner x - physicalGramAt (F 0) x := by
  let σ := (s : ℝ)*μ
  let stage := stageIndex entry
  let h := fun j ↦ (state j).amplitude
  let C := fun r ↦ ((B r).velocityPrice : ℝ)
  let F := fun j ↦ installedPosition Fstar (state j).position σ
  let U := fun j ↦ σ • PhysicalIterationState.move (state j) (state (j+1))
  let t := fun j ↦ C (stage j)*h j^(1/3 : ℝ)
  let price := physicalRunMetricPrice A auxiliary
  let a := fun j ↦ (price*μ*t j).toNNReal
  let value := fun j ↦ price*σ*t j
  let S := price*μ*(ρ/4)
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let prices := Endpoint.exists_moving_velocity_chart_price auxiliary A (criticalDim n)
  obtain ⟨hp, operator, localPrices⟩ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec prices))
  have hprice : 0 < price := hp
  have hC (r : ℕ) : 0 ≤ C r := (B r).velocityPrice.property
  have hpos (j : ℕ) : 0 < h j := (state j).positive
  have hsmall (j : ℕ) : h j ≤ 1 := (state j).small.le
  have scaleF (j : ℕ) : installedPosition Fstar ((s : ℝ) • (state j).position) μ = F j :=
    installedPosition_change_units Fstar (state j).position (s : ℝ) μ
  have scaleU (j : ℕ) : μ • ((s : ℝ) • PhysicalIterationState.move (state j) (state (j+1))) = U j := by
    dsimp only [U, σ]
    rw [smul_smul, mul_comm μ]
  have edge (j : ℕ) := PhysicalFiniteStep.localPhysicalPairEdge (legal j) hμ.ne' grades (heps _) (hβ0 _) (hβ _)
  have germs (j : ℕ) (x : M) : Endpoint.MovingVelocityGerm A.chart A.observationBody (U j) s μ
      (stage j) (h j) (C (stage j)) (β (stage j)) x := by
    rw [← scaleU]
    exact (edge j).germs x
  have step (j : ℕ) (x : M) : F (j+1) x = F j x + U j x :=
    congrFun (installedPosition_step Fstar (fun j ↦ (state j).position)
      (fun j ↦ PhysicalIterationState.move (state j) (state (j+1))) σ
      (fun j ↦ (state j).install (state (j+1))) j) x
  have first : ContMDiff IM IY ∞ (F 0) := hstar.add (contMDiff_const_rescale _ (state 0).smooth σ)
  have smooth (j : ℕ) : ContMDiff IM IY ∞ (U j) :=
    contMDiff_const_rescale _ ((state j).move_smooth (state (j+1))) σ
  obtain ⟨ht, _, hsum, total⟩ :=
    physical_run_movement_budget A B g Fstar c s hs σ β threshold ρ hρ under entry hzero strict state legal
  have fees : Endpoint.AmbientIncrementBudgets auxiliary U (price*(ρ/4)) a value :=
    Endpoint.ambient_budgets_of_physical_chart_weights auxiliary hprice.le operator (show 0 ≤ ρ/4 by positivity) (le_refl (price*(ρ/4)))
      s.property.le hs hμ.le hμ1 t ht hsum total U
      (localPrices U s μ hμ.le stage h C β hpos hsmall hC germs)
  have derivativeTotal : (∑' j, (a j : ℝ)) ≤ S := by
    have coeff (j : ℕ) : (a j : ℝ) = price*μ*t j := Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hprice.le hμ.le) (ht j))
    calc
      (∑' j, (a j : ℝ)) = ∑' j, (price*μ)*t j := tsum_congr coeff
      _ = (price*μ)*(∑' j, t j) := (show Summable t from hsum).tsum_mul_left _
      _ ≤ S := mul_le_mul_of_nonneg_left total (mul_nonneg hprice.le hμ.le)
  have valueTotal : (∑' j, value j) ≤ price*σ*(ρ/4) := by
    rw [show (∑' j, value j) = (price*σ)*(∑' j, t j) from hsum.tsum_mul_left _]
    exact mul_le_mul_of_nonneg_left total (mul_nonneg hprice.le (mul_nonneg s.property.le hμ.le))
  have residual : Endpoint.FixedChartResidualBounds g F μ h := by
    simpa only [scaleF] using fixedChartResidual_of_standard_states A B g Fstar c s hs hμ.ne'
      stage state (fun j ↦ (legal j).input)
  have metric := physicalMetricSeries_of_paid_budgets g auxiliary F U step first smooth a value (price*(ρ/4))
    fees μ h (hpos 0) (state 0).small (fun j ↦ (legal j).amplitude)
    (original_basis_bounds_of_fixed_chart g F μ hμ h hpos residual)
  obtain ⟨C₀, nonneg, init, measured⟩ := metric
  refine ⟨hprice, derivativeTotal, valueTotal, fees, C₀, nonneg, ?_, ?_⟩
  · simpa only [F, hstart] using init
  intro x
  obtain ⟨table, _, sum, components⟩ := measured x
  let used := ∑' j, (a j : ℝ)
  have hused : 0 ≤ used := tsum_nonneg fun j ↦ (a j).property
  have hS : 0 ≤ S := hused.trans derivativeTotal
  have cap : 2*(C₀+used)*used ≤ 2*(C₀+S)*S := mul_le_mul
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl C₀) derivativeTotal) (by norm_num)) derivativeTotal hused (by positivity)
  exact ⟨table, table.variation.trans (add_le_add cap (pow_le_pow_left₀ hused derivativeTotal 2)),
    fun N ↦ physicalMetricChange_telescope F x N, sum, components⟩

#print axioms physical_run_movement_budget
#print axioms physicalMetricSeries_of_physical_run

end CriticalEmbedding.Convergence
end
