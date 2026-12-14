import CriticalEmbedding.Feedback.FirstAdvanceBudget

/-!
# First advance from the installed tensor only

The price is determined by the two fixed grades and block constants.
The installed tensor through the second grade and the zero initial
position then pay every first exit test. The genuine physical step
can move the map.
-/

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Smoothing Installation Correction.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) firstResidualFormSeminorm {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] : SeminormedAddCommGroup (ChartForm U) :=
  inferInstanceAs (SeminormedAddCommGroup (U →L[ℝ] (U →L[ℝ] ℝ)))

local instance (priority := 2300) firstResidualFormGroup (d : ℕ) : NormedAddCommGroup (ChartForm (E d)) :=
  inferInstanceAs (NormedAddCommGroup (E d →L[ℝ] E d →L[ℝ] ℝ))
local instance (priority := 2300) firstResidualFormSpace (d : ℕ) : NormedSpace ℝ (ChartForm (E d)) :=
  inferInstanceAs (NormedSpace ℝ (E d →L[ℝ] E d →L[ℝ] ℝ))

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]
  {ag : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
  {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {blocks : PhysicalTransferBlocks ag}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {σ ρ : ℝ} {hρ : 0 < ρ} {β analytic : ℕ → ℝ} {r : ℕ}


private theorem two_widths_charged {a x C V : ℝ} {k : ℕ} (ha : 0 < a)
    (paid : (a^x)^(k+2)*V ≤ C*a^(2/5:ℝ))
    (gain : a^((2/5:ℝ)-2*x) ≤ a^(1/3:ℝ))
    (bound : C*a^(1/3:ℝ) ≤ 1) (nonneg : 0 ≤ C) :
    (a^x)^k*V ≤ 1 := by
  have width : 0 < (a^x)^2 := pow_pos (Real.rpow_pos_of_pos ha _) _
  have spend : (a^x)^k*V ≤ C*a^(2/5:ℝ)/(a^x)^2 := by
    apply (le_div_iff₀ width).mpr
    rw [mul_right_comm,← pow_add]
    exact paid
  have same : C*a^(2/5:ℝ)/(a^x)^2 = C*a^((2/5:ℝ)-2*x) := by
    rw [Real.rpow_sub ha,mul_comm (2:ℝ) x,Real.rpow_mul ha.le,Real.rpow_two,mul_div_assoc]
  exact (spend.trans_eq same).trans ((mul_le_mul_of_nonneg_left gain nonneg).trans bound)

/-- No zero velocity hypothesis is needed. The two additional derivatives
in the actual physical correction pay the full placement table. -/
theorem PhysicalFiniteStep.next_placement_of_zero_input
    {p q : PhysicalIterationState (n:=n) (M:=M)}
    (step : PhysicalFiniteStep ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks analytic ρ hρ) ρ r p q)
    (nonneg : 0 ≤ β r) (fine : 2*β r ≤ blockExponent r/4096)
    (zero : p.position = 0) :
    ∀ i, ∀ z ∈ ag.observationSet c s i, ∀ k, 1 ≤ k → k ≤ (blocks.block (r+1)).grade →
      q.width^k * ‖iteratedFDeriv ℝ (3+k) (q.position ∘ (ag.nativeCharts c s i).symm) z‖ ≤ 1 := by
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  have limit := (Endpoint.finiteExitCap_le_uniform ag blocks analytic ρ hρ r).trans
    (physicalUniformThreshold_native ag blocks.block analytic ρ hρ c s hs r).1
  have spent := (classPropagationThreshold_spec atlas (blocks.block r)).2.2.2
    p.amplitude p.positive (step.entry.trans limit)
  have bound : (blocks.block r).velocityPrice*p.amplitude^(1/3:ℝ) ≤ 1 :=
    (le_add_of_nonneg_left (Real.rpow_nonneg p.positive.le _)).trans spent
  have gain := (operation_decay_powers p.positive p.small.le nonneg fine step.input.2).2.1
  have same : PhysicalIterationState.move p q = q.position := by
    rw [PhysicalIterationState.move,zero,sub_zero]
  intro i z hz k _ high
  have paid := (step.correction i z hz).2 (k+2) (Nat.add_le_add_right high 2)
  rw [step.outgoing,show k+2+1 = 3+k by omega,same] at paid
  rw [step.outgoing]
  exact two_widths_charged p.positive paid gain bound (blocks.block r).velocityPrice.property


/-- Numerical only. The nominal unit scale makes no choice of physical
center, installation or reference. The moment price ignores the atlas. -/
def measuredExitCap (ag : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks ag)
    (r : ℕ) : ℝ :=
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag (fun _ ↦ 0) ⟨1,zero_lt_one⟩ le_rfl
  let price := exitTensorPrice atlas (blocks.block r) (blocks.block (r+1)).grade 1 1 1
  (max 1 price)⁻¹ ^ ((1/64:ℝ)⁻¹)

theorem measuredExitCap_pos (ag : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks ag)
    (r : ℕ) : 0 < measuredExitCap ag blocks r := by
  unfold measuredExitCap
  exact Real.rpow_pos_of_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) _

private theorem measuredExitCap_paid {h : ℝ} (pos : 0 < h) (paid : h ≤ measuredExitCap ag blocks r)
    (c : idx → CriticalEmbedding.E n) (s : {v : ℝ // 0 < v}) (hs : (s:ℝ) ≤ 1) :
    exitTensorPrice (TransferAtlas.ofBufferedScalarAtlas ag c s hs)
      (blocks.block r) (blocks.block (r+1)).grade 1 1 1 * h^(1/64:ℝ) ≤ 1 := by
  let price := exitTensorPrice (TransferAtlas.ofBufferedScalarAtlas ag c s hs)
    (blocks.block r) (blocks.block (r+1)).grade 1 1 1
  let upper := max 1 price
  have hu : 0 < upper := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have cap : h ≤ upper⁻¹ ^ ((1/64:ℝ)⁻¹) := paid
  have reduced := Real.rpow_le_rpow pos.le cap (by norm_num : 0 ≤ (1/64:ℝ))
  rw [Real.rpow_inv_rpow (inv_nonneg.mpr hu.le) (by norm_num : (1/64:ℝ) ≠ 0)] at reduced
  exact (mul_le_mul_of_nonneg_right (le_max_right 1 price) (Real.rpow_nonneg pos.le _)).trans
    ((mul_le_mul_of_nonneg_left reduced hu.le).trans_eq (mul_inv_cancel₀ hu.ne'))

variable {comparison velocity : ℕ → ℝ≥0}

/-- Use the input's genuine weighted history at the next grade, before the
correction, to estimate the original residual at the moved destination. -/
theorem PhysicalFiniteStep.exit_from_measured_history
    {p q : PhysicalIterationState (n:=n) (M:=M)}
    (step : PhysicalFiniteStep ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks analytic ρ hρ) ρ r p q)
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fstar)
    (scale : σ ≠ 0) (cutoff : ∀ i w, |ag.cutoff i w| ≤ 1)
    (nonneg : 0 ≤ β r) (fine : 2*β r ≤ blockExponent r/4096)
    (cap : analytic r ≤ measuredExitCap ag blocks r)
    (low : ExitLowClass (TransferAtlas.ofBufferedScalarAtlas ag c s hs) g Fstar
      p.position σ p.amplitude 1)
    (i : idx) (z : CriticalEmbedding.E n) (hz : z ∈ ag.observationSet c s i)
    (observe : ExitObservation (TransferAtlas.ofBufferedScalarAtlas ag c s hs) (blocks.block r)
      (blocks.block (r+1)).grade (ag.nativeCharts c s i) z)
    (history : ∀ k ≤ (blocks.block (r+1)).grade, p.width^k * ‖iteratedFDeriv ℝ k
      (chartHistoryTensor g σ (installedPosition Fstar p.position σ) (ag.nativeCharts c s i)) z‖ ≤ 1)
    (prior : ∀ k ≤ (blocks.block (r+1)).grade, p.width^k *
      ‖iteratedFDeriv ℝ (3+k) (p.position ∘ (ag.nativeCharts c s i).symm) z‖ ≤ 1)
    (k : ℕ) (hk : k ≤ (blocks.block (r+1)).grade) :
    q.width^k * ‖iteratedFDeriv ℝ k (chartTensorField (ag.nativeCharts c s i)
      (originalTransferDemand g (installedPosition Fstar q.position σ) σ q.amplitude).val) z‖ ≤ 1 := by
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  let a := blockExponent r + 2*β r
  have grades : (blocks.block r).grade ≤ (blocks.block (r+1)).grade := by
    rw [(prices r).1,(prices (r+1)).1]
    exact physicalOutputGrade_mono r
  have limit := step.entry.trans (finiteExitCap_le_uniform ag blocks analytic ρ hρ r)
  have paid := measuredExitCap_paid (blocks:=blocks) (r:=r) p.positive (limit.trans ((min_le_left _ _).trans cap)) c s hs
  have small := limit.trans (physicalUniformThreshold_native ag blocks.block analytic ρ hρ c s hs r).2
  have powers := operation_decay_powers p.positive p.small.le nonneg fine step.input.2
  have ratio : p.amplitude^a/p.amplitude^p.incomingExponent ≤ p.amplitude^(blocks.block r).ε := by
    have shrink : p.amplitude^a / p.amplitude^p.incomingExponent ≤
        p.amplitude^(blockExponent r/2) := by
      simpa only [pow_one] using powers.1 1 le_rfl
    refine shrink.trans (Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le ?_)
    rw [(prices r).2.1]
    linarith only [blockExponent_pos r]
  have gap : 5000 < (a - p.incomingExponent - (blocks.block r).ε) *
      ((blocks.block r).grade : ℝ) := by
    have base : 10000 ≤ blockExponent r * ((blocks.block r).grade : ℝ) := by
      rw [(prices r).1]
      exact physicalOutputGrade_price r
    have order : 0 < ((blocks.block r).grade : ℝ) := Nat.cast_pos.mpr (blocks.block r).grade_pos
    have sep : (1/2:ℝ)*blockExponent r < a-p.incomingExponent-(blocks.block r).ε := by
      dsimp only [a]
      rw [(prices r).2.1]
      linarith only [step.input.2,blockExponent_pos r,nonneg]
    linarith only [mul_lt_mul_of_pos_right sep order,base]
  have ht : z ∈ (atlas.chart i).target := (atlas.regular i).2.2 hz
  have corr := step.correction i z hz
  rw [step.outgoing] at corr
  have raw := exitTensor_under_history_prices atlas (blocks.block r) (blocks.block (r+1)).grade
    grades (TransferAtlas.ofBufferedScalarAtlas_cutoff_le_one ag cutoff c s hs) g Fstar
    p.position (p.move q) smooth p.smooth (p.move_smooth q) (B:=p.incomingExponent) (α:=a)
    scale p.positive small p.width_le_one ratio gap zero_le_one zero_le_one zero_le_one
    (step.input.1.sourceTables atlas (blocks.block r)) low (atlas.chart i) (atlas.maximal i)
    z ht observe corr history prior k hk
  have updated : installedPosition Fstar q.position σ =
      installedPosition Fstar p.position σ + σ • p.move q := by
    unfold installedPosition
    rw [p.install q,smul_add,add_assoc]
  have reg := smooth.add (contMDiff_const_rescale q.position q.smooth σ)
  change q.width^k * ‖iteratedFDeriv ℝ k (chartTensorField (atlas.chart i)
      (originalTransferDemand g (installedPosition Fstar q.position σ) σ q.amplitude).val) z‖ ≤ 1
  rw [normalizedTransferDemand_jet_eq g (installedPosition Fstar q.position σ) σ reg
    (atlas.chart i) (atlas.maximal i) z ht k q.width q.positive]
  apply (div_le_iff₀ q.positive).mpr
  rw [one_mul,step.amplitude,step.outgoing,updated]
  refine raw.trans ?_
  rw [Real.rpow_add p.positive,mul_comm (p.amplitude^(65/32:ℝ)),← mul_assoc]
  exact mul_le_of_le_one_left (Real.rpow_nonneg p.positive.le _) paid

/-- Only the zeroth price is reduced. Every positive stage remains
available for subsequent installation-dependent choices. -/
def firstMeasuredBudget (ag : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks ag)
    (analytic : ℕ → ℝ) (r : ℕ) : ℝ :=
  if r = 0 then min (analytic 0) (measuredExitCap ag blocks 0) else analytic r

theorem firstMeasuredBudget_positive (positive : ∀ r, 0 < analytic r) :
    ∀ r, 0 < firstMeasuredBudget ag blocks analytic r := by
  intro i
  by_cases zero : i = 0
  · rw [firstMeasuredBudget,if_pos zero]
    exact lt_min (positive 0) (measuredExitCap_pos _ _ _)
  rw [firstMeasuredBudget,if_neg zero]
  exact positive i

theorem firstMeasuredBudget_le (ag : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks ag)
    (analytic : ℕ → ℝ) (r : ℕ) : firstMeasuredBudget ag blocks analytic r ≤ analytic r := by
  by_cases zero : r = 0
  · subst r
    exact min_le_left _ _
  simp only [firstMeasuredBudget,if_neg zero,le_refl]

variable {h : ℝ} {hp : 0 < h} {small : h < 1}

/-- No estimate on the destination is assumed. The input is the installed
map with its ordinary order-J table, where J need only cover grade one. -/
theorem first_advance_from_installed_rows
    {q : PhysicalIterationState (n:=n) (M:=M)}
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fstar)
    (scale : σ ≠ 0) (cutoff : ∀ i w, |ag.cutoff i w| ≤ 1)
    (positive : ∀ t, 0 < analytic t) (cap : analytic 0 ≤ measuredExitCap ag blocks 0)
    (nonneg : 0 ≤ β 0) (fine : 2*β 0 ≤ blockExponent 0/4096)
    (observe : ∀ i z, z ∈ ag.observationSet c s i →
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas ag c s hs) (blocks.block 0)
        (blocks.block 1).grade (ag.nativeCharts c s i) z)
    (step : PhysicalFiniteStep ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks (firstAdvanceBudget ag blocks analytic ρ hρ) ρ hρ) ρ 0
        (PhysicalIterationState.first h hp small) q)
    (installed : h ≤ installedQuarticAmplitude ag blocks
      (firstAdvanceBudget ag blocks analytic ρ hρ) ρ hρ)
    {J : ℕ} (order : (blocks.block 1).grade ≤ J)
    (rows : ∀ i, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ J,
      ‖iteratedFDeriv ℝ k (chartHistoryTensor g σ Fstar (ag.nativeCharts c s i)) z‖ ≤ h) :
    passesNextGrade (physicalIterationResidual ag c s hs blocks.block g Fstar σ 0)
      (physicalIterationPlacement ag c s hs blocks.block 0) PhysicalIterationState.amplitude
      (finiteExitCap ag blocks (firstAdvanceBudget ag blocks analytic ρ hρ) ρ hρ 1) q := by
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  let p := PhysicalIterationState.first (n:=n) (M:=M) h hp small
  have vacant (i : idx) (z : CriticalEmbedding.E n) (k : ℕ) :
      ‖iteratedFDeriv ℝ k (p.position ∘ (ag.nativeCharts c s i).symm) z‖ = 0 := by
    change ‖iteratedFDeriv ℝ k
      (fun _ : CriticalEmbedding.E n ↦ (0 : CriticalEmbedding.E (criticalDim n))) z‖ = 0
    cases k with
    | zero => rw [norm_iteratedFDeriv_zero,norm_zero]
    | succ l => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l),Pi.zero_apply,norm_zero]
  have low : ExitLowClass atlas g Fstar p.position σ h 1 :=
    step.input.1.exitLowClass atlas (blocks.block 0)
      (fun i k _ z _ ↦ (vacant i z k).le.trans zero_le_one)
  have used := (firstAdvanceBudget_le ag blocks analytic ρ hρ 0).trans cap
  have receive : physicalIterationResidual ag c s hs blocks.block g Fstar σ 0 q ≤ 1 ∧
      physicalIterationPlacement ag c s hs blocks.block 0 q ≤ 1 := by
    apply (physicalExitMeasurements_pass_iff atlas (ag.observationSet c s)
      (fun a ↦ (atlas.regular a).2.1) (fun a ↦ (atlas.regular a).2.2)
      (blocks.block 1).grade g Fstar q.position smooth q.smooth σ q.amplitude q.width q.positive).mpr
    refine ⟨?_,step.next_placement_of_zero_input nonneg fine rfl⟩
    intro i z hz
    refine step.exit_from_measured_history prices smooth scale cutoff nonneg fine used low
      i z hz (observe i z hz) ?_ ?_
    · intro k hk
      have same : installedPosition Fstar p.position σ = Fstar := by
        change Fstar + σ • (0 : M → CriticalEmbedding.E (criticalDim n)) = Fstar
        rw [smul_zero,add_zero]
      change p.width^k * ‖iteratedFDeriv ℝ k (chartHistoryTensor g σ
        (installedPosition Fstar p.position σ) (ag.nativeCharts c s i)) z‖ ≤ 1
      rw [same,show p.width = 1 from Real.rpow_zero h,one_pow,one_mul]
      exact (rows i z hz k (hk.trans order)).trans small.le
    · intro k _
      change p.width^k * ‖iteratedFDeriv ℝ (3+k)
        (p.position ∘ (ag.nativeCharts c s i).symm) z‖ ≤ 1
      rw [vacant,mul_zero]
      exact zero_le_one
  refine ⟨receive.1,receive.2,?_⟩
  change q.amplitude ≤ _
  rw [step.amplitude]
  exact (Real.rpow_le_rpow hp.le installed (by norm_num : (0:ℝ) ≤ 65/32)).trans
    (firstAdvanceBudget_next ag blocks analytic positive ρ hρ).2

#print axioms PhysicalFiniteStep.next_placement_of_zero_input
#print axioms measuredExitCap_pos
#print axioms PhysicalFiniteStep.exit_from_measured_history
#print axioms firstMeasuredBudget_positive
#print axioms firstMeasuredBudget_le
#print axioms first_advance_from_installed_rows

end CriticalEmbedding.Convergence
end
