import CriticalEmbedding.Feedback.DemandTests

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

section FundedReachedInput
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {idx M : Type*} {n : ℕ} [Fintype idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

/-- Even stage zero can have a preceding paid step. A noninitial
state retains the actual incoming standard state, its paid weights
and the width and amplitude of their output. -/
theorem funded_reached_input
    (ag : BufferedScalarAtlas idx n M) (c : idx → X) (s : {v : ℝ // 0 < v}) (hs : (s:ℝ) ≤ 1)
    (blocks : ℕ → TransferBlock) (g : Reference.Draft.Metric n M) (F : M → Y) (σ : ℝ)
    (K fee : ℕ → Fin 4 → ℝ≥0) (β cap : ℕ → ℝ) (guard h : ℝ)
    (hp : 0 < h) (small : h < 1) :
    let sys := finiteExitSystem ag c s hs blocks g F σ β cap guard
    let record := ExecutedQuarticWeights ag c s hs blocks g F σ K fee β
    let start := PhysicalIterationState.first (n:=n) (M:=M) h hp small
    ∀ (r : ℕ) (p : State), sys.Reached record start r p →
      (r = 0 ∧ p = start) ∨
      ∃ (t : ℕ) (q : State), (r = t ∨ r = t+1) ∧
        sys.Reached record start t q ∧
        PhysicalFiniteStep ag c s hs blocks g F σ β cap guard t q p ∧
        p.amplitude = q.amplitude^(65/32:ℝ) ∧
        p.width = q.amplitude^(blockExponent t + 2*β t) ∧
        ∃ W : Fin 4 → QuarticWeight n M,
          PricedQuarticWeights ag c s hs blocks g F σ t (β t) q (K t) (fee t) W ∧
          q.move p = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt q.amplitude) := by
  intro sys record start r p reached
  cases reached with
  | initial => exact Or.inl ⟨rfl,rfl⟩
  | @step t q p past raw recd =>
    have step : PhysicalFiniteStep ag c s hs blocks g F σ β cap guard t q p := raw
    exact Or.inr ⟨t,q,Or.inl rfl,past,step,step.amplitude,step.outgoing,recd⟩
  | @exit t q p past raw recd _ _ =>
    have step : PhysicalFiniteStep ag c s hs blocks g F σ β cap guard t q p := raw
    exact Or.inr ⟨t,q,Or.inr rfl,past,step,step.amplitude,step.outgoing,recd⟩

#print axioms funded_reached_input
end FundedReachedInput

section FundedInitialSlot
open CriticalEmbedding.Phase1 Installation.FirstJetClass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

variable {idx M : Type*} {n : ℕ} [Fintype idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
variable {g : Reference.Draft.Metric n M} {Fstar : M → Y}
  {a : ℕ} {height : M → E a} {project : Y →L[ℝ] E a} {L gap : ℝ}

/-- The charge uses the chosen sign on the initial balance and its
opposite on each stage error. Both entries use the same two slots. -/
def FundedInitialSlotCharge (ag : BufferedScalarAtlas idx n M)
    (I : FiniteInstallationTo g height project Fstar L gap)
    (tag : FundedSlot idx n) (y : X) (μ h level : ℝ) : Prop :=
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let x := (ag.chart tag.1).symm y
  let J := inverseChartTangent (ag.chart tag.1) y
  let v := J (e tag.2.1)
  let w := J (e tag.2.2.1)
  let S : ℝ := if tag.2.2.2 then 1 else -1
  let threshold := level * h^(2+1/8:ℝ)
  y ∈ (ag.chart tag.1).target ∧
  threshold < S * (originalResidual g (I.F I.K) x v w / μ^2) ∧
  ∀ (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
    (slope : ℕ → ℝ), (∀ i < I.K, 0 < slope i) →
    let start := (originalResidual g (I.F 0) x v w - ∑ i ∈ Finset.range I.K, debit i x v w) / μ^2
    let err := fun i ↦ ActualMetricHistory.stageError I.F debit slope i x v w
    threshold < S * start + ∑ i ∈ Finset.range I.K, (slope i / μ)^2 * (-S * err i) ∧
    ∀ (d : ℝ) (error : ℕ → ℝ), S * start ≤ d → (∀ i < I.K, -S * err i ≤ error i) →
      threshold < d + installationErrorCharge μ slope error I.K

/-- At zero displacement the installed position is literally the final
map of this finite history. No new point or tangent vector is chosen. -/
theorem funded_initial_slot_at (ag : BufferedScalarAtlas idx n M)
    (I : FiniteInstallationTo g height project Fstar L gap)
    (σ : ℝ) {μ : ℝ} (hμ : 0 < μ) (h level : ℝ)
    (tag : FundedSlot idx n) (y : X) (hit : y ∈ tsupport (ag.cutoff tag.1))
    (strict :
      let e := EuclideanSpace.basisFun (Fin n) ℝ
      let x := (ag.chart tag.1).symm y
      let J := inverseChartTangent (ag.chart tag.1) y
      let value := originalResidual g (installedPosition Fstar (0 : M → Y) σ)
        x (J (e tag.2.1)) (J (e tag.2.2.1))
      level * μ^2 * h^(2+1/8:ℝ) < if tag.2.2.2 then value else -value) :
    FundedInitialSlotCharge ag I tag y μ h level := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let x := (ag.chart tag.1).symm y
  let J := inverseChartTangent (ag.chart tag.1) y
  let v := J (e tag.2.1)
  let w := J (e tag.2.2.1)
  let S : ℝ := if tag.2.2.2 then 1 else -1
  let threshold := level * h^(2+1/8:ℝ)
  have installed : installedPosition Fstar (0 : M → Y) σ = I.F I.K := by
    rw [I.installed]
    simp only [installedPosition, smul_zero, add_zero]
  let z := originalResidual g (I.F I.K) x v w
  rw [installed] at strict
  change level * μ^2 * h^(2+1/8:ℝ) < (if tag.2.2.2 then z else -z) at strict
  have sign : (if tag.2.2.2 then z else -z) = S * z := by
    by_cases bit : tag.2.2.2 = true <;> simp [S, bit]
  have large : threshold < S * (originalResidual g (I.F I.K) x v w / μ^2) := by
    rw [← mul_div_assoc, lt_div_iff₀ (sq_pos_of_pos hμ)]
    exact (mul_right_comm level (h^(2+1/8:ℝ)) (μ^2)).trans_lt (strict.trans_eq sign)
  refine ⟨ag.supportCutoff tag.1 hit, large, ?_⟩
  intro debit slope pos start err
  rw [ActualMetricHistory.normalized_original_residual g I.F debit slope I.K μ hμ pos x v w] at large
  have paid : threshold < S * start + ∑ i ∈ Finset.range I.K, (slope i / μ)^2 * (-S * err i) := by
    apply large.trans_eq
    change S * (start - ∑ i ∈ Finset.range I.K, (slope i / μ)^2 * err i) = _
    rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    apply congrArg (fun z : ℝ ↦ S * start + z)
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  refine ⟨paid, ?_⟩
  intro d error initial stages
  apply paid.trans_le
  apply add_le_add initial
  unfold installationErrorCharge
  exact Finset.sum_le_sum fun i hi ↦
    mul_le_mul_of_nonneg_left (stages i (Finset.mem_range.mp hi)) (sq_nonneg (slope i / μ))

/-- In particular the witness of the initial signed test can be retained
for every choice of slow debits and positive stage slopes. -/
theorem FundedSlotViolation.initial [T2Space M] {ag : BufferedScalarAtlas idx n M}
    (I : FiniteInstallationTo g height project Fstar L gap)
    {μ h σ : ℝ} (hμ : 0 < μ) {m : ℕ} {cost : NativeGridSeedCosts} {tag : FundedSlot idx n}
    (violation : FundedSlotViolation ag g (installedPosition Fstar (0 : M → Y) σ) μ h 0 m cost tag) :
    ∃ y ∈ tsupport (ag.cutoff tag.1), FundedInitialSlotCharge ag I tag y μ h
      ((cost.meanError 0:ℝ) / fundedRawDemandPrice ag 0 m / fundedSlotPrice n) := by
  obtain ⟨y, hit, strict⟩ := violation
  exact ⟨y, hit, funded_initial_slot_at ag I σ hμ h
    ((cost.meanError 0:ℝ) / fundedRawDemandPrice ag 0 m / fundedSlotPrice n) tag y hit strict⟩

#print axioms funded_initial_slot_at
#print axioms FundedSlotViolation.initial
end FundedInitialSlot

section FundedPredecessor
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Installation.NativeAccelerationJets
open Endpoint.GaussianPrimary CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedPreviousFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedPreviousFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 240000

variable {idx M : Type*} {n r : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "IM" => 𝓘(ℝ,X)

local notation "IY" => 𝓘(ℝ,Y)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

/-- The zeroth smoothed position error and the zeroth smoothed tensor
error use only the atlas and the previously ordered kernel grade. -/
def fundedMomentBound (ag : BufferedScalarAtlas idx n M) (m : ℕ) : ℝ :=
  let prices := ag.exists_native_observation_prices (m+1)
  uniformMomentCost m (Fintype.card idx) prices.choose prices.choose_spec.choose 1 1

theorem fundedMomentBound_pos (ag : BufferedScalarAtlas idx n M) (m : ℕ) :
    0 < fundedMomentBound ag m := by
  let prices := ag.exists_native_observation_prices (m+1)
  exact uniformMomentCost_pos m (Fintype.card idx) prices.choose_spec.choose_spec.1
    (zero_le_one.trans prices.choose_spec.choose_spec.2.1) zero_le_one zero_le_one

private theorem funded_cross_value (e : OpenPartialHomeomorph M X)
    (he : e ∈ maximalAtlas IM ∞ M) (z : X) (hz : z ∈ e.target)
    (W U : M → Y) (sw : ContMDiff IM IY ∞ W) (su : ContMDiff IM IY ∞ U)
    {d : ℝ} (low : ‖fderiv ℝ (W ∘ (e.symm : X → M)) z‖ ≤ d)
    (speed : ‖fderiv ℝ (U ∘ (e.symm : X → M)) z‖ ≤ 1) :
    ‖chartTensorField e (metricCrossTerm (I:=IM) W U) z‖ ≤ 2*d := by
  have nn := (norm_nonneg _).trans low
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) nn)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (by norm_num) nn) (norm_nonneg _))
  intro v
  let DW := fderiv ℝ (W ∘ (e.symm : X → M)) z
  let DU := fderiv ℝ (U ∘ (e.symm : X → M)) z
  have p (w : X) : ‖DW w‖ ≤ d*‖w‖ :=
    (DW.le_opNorm w).trans (mul_le_mul_of_nonneg_right low (norm_nonneg _))
  have q (w : X) : ‖DU w‖ ≤ ‖w‖ :=
    (DU.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _) speed)
  change ‖chartBilinCoefficient e (metricCrossTerm (I:=IM) W U) u v z‖ ≤ _
  rw [Real.norm_eq_abs,metricCrossTerm_chart_eqOn e he W U sw su u v hz]
  calc
    _ ≤ ‖DW u‖ * ‖DU v‖ + ‖DU u‖ * ‖DW v‖ :=
      (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
    _ ≤ d*‖u‖*‖v‖ + ‖u‖*(d*‖v‖) :=
      add_le_add (mul_le_mul (p u) (q v) (norm_nonneg _) (mul_nonneg nn (norm_nonneg _)))
        (mul_le_mul (q u) (p v) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- At a genuine edge the actual output defect differs from the
comparison by two explicit terms. Their combined value has exponent
4.88 at the *input* amplitude, higher than the next test exponent. -/
theorem PhysicalFiniteStep.funded_comparison_gap
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {c : idx → X} {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1}
    {g : Reference.Draft.Metric n M} {Fstar : M → Y} (smooth : ContMDiff IM IY ∞ Fstar)
    {σ guard : ℝ} (hσ : σ ≠ 0) {hg : 0 < guard}
    {budget β : ℕ → ℝ} {t : ℕ} {q p : State}
    (step : PhysicalFiniteStep ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks budget guard hg) guard t q p)
    (a : idx) (z : X) (hz : z ∈ ag.observationSet c s a) :
    let b := blocks.block t
    let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
    let e := atlas.chart a
    let F := installedPosition Fstar q.position σ
    let H := installedPosition Fstar p.position σ
    let D₀ := originalTransferDemand g F σ q.amplitude
    let D₁ := originalTransferDemand g H σ p.amplitude
    let Q := smoothedCorrectionPair b.grade (q.width*q.amplitude^b.ε)
      atlas.part atlas.chart atlas.cutoff q.position D₀
    let V := q.move p
    let C := chartTensorField e (comparisonResidual (I:=IM) q.amplitude σ Q.2
      (installedPosition Fstar Q.1 σ) V) z
    let out := p.amplitude • chartTensorField e D₁.val z
    out = q.amplitude • chartTensorField e (D₀.val - Q.2.val) z + C -
      chartTensorField e (metricCrossTerm (I:=IM) (q.position - Q.1) V) z ∧
    ‖out - C‖ ≤ 3 * fundedMomentBound ag b.grade * q.amplitude^(4.88:ℝ) ∧
    ‖C‖ ≤ (b.comparisonPrice:ℝ) * q.amplitude^(2+1/8:ℝ) := by
  intro b atlas e F H D₀ D₁ Q V C out
  have input : ContMDiff IM IY ∞ F :=
    smooth.add (contMDiff_const_rescale _ q.smooth σ)
  have incoming := originalTransferDemand_spec g F σ q.amplitude q.positive
  have reg := incoming_tensor_total_contMDiff g F input q.positive.ne' D₀ incoming
  have paired := smoothedCorrectionPair_spec b.grade (q.width*q.amplitude^b.ε)
    atlas.part atlas.chart atlas.maximal atlas.subordinate atlas.cutoff
    (fun i ↦ (atlas.regular i).1) (fun i ↦ (atlas.regular i).2.1)
    (fun i ↦ (atlas.regular i).2.2) q.position q.smooth D₀ reg
  have sQ : ContMDiff IM IY ∞ Q.1 := paired.2.2.1
  have sV : ContMDiff IM IY ∞ V := q.move_smooth p
  have sF : ContMDiff IM IY ∞ (installedPosition Fstar Q.1 σ) :=
    smooth.add (contMDiff_const_rescale _ sQ σ)
  have update : H = F + σ • V := by
    change installedPosition Fstar p.position σ = _
    rw [q.install p]
    simp only [installedPosition,F,V,smul_add,add_assoc]
  let E₀ := chartTensorField e (D₀.val - Q.2.val) z
  let E₁ := chartTensorField e (metricCrossTerm (I:=IM) (q.position - Q.1) V) z
  have transfer : out = q.amplitude • E₀ + C - E₁ := by
    let x := e.symm z
    have point := actual_metric_transfer_comparisonResidual F (installedPosition Fstar Q.1 σ)
      (q.position - Q.1) V input sF (q.smooth.sub sQ) sV q.amplitude σ hσ
      (installed_map_difference Fstar q.position Q.1 σ) x (g.inner x).toLinearMap₁₂ D₀ Q.2 (incoming x)
    have changeMap : p.amplitude • D₁.val x = (σ^2)⁻¹ • originalResidual g (F + σ • V) x :=
      (originalTransferDemand_spec g H σ p.amplitude p.positive x).symm.trans
        (congrArg (fun W ↦ (σ^2)⁻¹ • originalResidual g W x) update)
    ext u v
    exact congrArg (fun T : LinearMap.BilinForm ℝ (TangentSpace IM x) ↦
      T (inverseChartTangent e z u) (inverseChartTangent e z v)) (changeMap.trans point)
  have billed := step.correction a z hz
  refine ⟨transfer,?_,by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using billed.1 0 (Nat.zero_le _)⟩
  have entry : q.amplitude ≤ classPropagationThreshold atlas b :=
    (step.entry.trans (Endpoint.finiteExitCap_le_uniform ag blocks budget guard hg t)).trans
      (physicalUniformThreshold_native ag blocks.block budget guard hg c s hs t).1
  have amp := classPropagationThreshold_spec atlas b
  have speed : ‖fderiv ℝ (V ∘ (e.symm : X → M)) z‖ ≤ 1 := by
    have velocity := billed.2 0 (Nat.zero_le _)
    simp only [pow_zero,one_mul,Nat.zero_add,norm_iteratedFDeriv_one] at velocity
    refine velocity.trans (le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge q.positive q.small.le (by norm_num : (1/3:ℝ) ≤ 2/5))
      b.velocityPrice.2) ?_)
    exact (le_add_of_nonneg_left (Real.rpow_nonneg q.positive.le _)).trans
      (amp.2.2.2 _ q.positive entry)
  have buffer : q.amplitude ≤ coupledMomentWidth atlas.radius b.ε :=
    (entry.trans amp.2.1).trans (min_le_left _ _)
  have target : z ∈ e.target := (atlas.regular a).2.2 hz
  let prices := ag.exists_native_observation_prices (b.grade+1)
  have measured := prices.choose_spec.choose_spec
  have fees := measured.2.2 c s hs a z hz
  have src := step.input.1.sourceTables atlas b
  have table := smoothedCorrectionPair_joint_moments_explicit atlas.chart atlas.maximal atlas.part
    atlas.subordinate atlas.cutoff atlas.radius_pos atlas.regular atlas.plateau b.grade
    (Fintype.card idx) prices.choose prices.choose_spec.choose 1 1 measured.1
    (zero_le_one.trans measured.2.1) zero_le_one zero_le_one b.ε b.ε_pos
    q.amplitude q.width p.width σ q.positive buffer q.width_pos q.width_le_one p.width_pos.le
    g F q.position input q.smooth D₀ incoming src.tensor src.position e (atlas.maximal a)
    z target (Finset.card_le_univ _) (fun i hi k hk ↦ (fees i hi).1 k hk)
    (fun i hi k hk hs' ↦ (fees i hi).2 k hk hs') 0 (Nat.zero_le _)
  let L := fundedMomentBound ag b.grade
  have hL : 0 < L := fundedMomentBound_pos ag b.grade
  have bound₀ : ‖E₀‖ ≤ L * q.amplitude^(4.88:ℝ) := by
    have row := table.1
    simp only [pow_zero,one_mul,mul_one,Nat.sub_zero,norm_iteratedFDeriv_zero] at row
    exact row.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge q.positive q.small.le b.grade_slack) hL.le)
  have bound₁ : ‖E₁‖ ≤ 2*(L * q.amplitude^(4.88:ℝ)) := by
    refine funded_cross_value e (atlas.maximal a) z target (q.position - Q.1) V
      (q.smooth.sub sQ) sV ?_ speed
    have row := table.2.2
    simp only [pow_zero,one_mul,mul_one,Nat.sub_zero,Nat.zero_add,norm_iteratedFDeriv_one] at row
    have grade : 4.88 ≤ b.ε * ((b.grade+2:ℕ):ℝ) :=
      b.grade_slack.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right b.grade 2)
        b.ε_pos.le)
    exact row.trans (mul_le_mul
      (mul_le_of_le_one_right hL.le (pow_le_one₀ q.width_pos.le q.width_le_one))
      (Real.rpow_le_rpow_of_exponent_ge q.positive q.small.le grade)
      (Real.rpow_nonneg q.positive.le _) hL.le)
  have diff : out - C = q.amplitude • E₀ - E₁ := by rw [transfer]; abel
  rw [diff]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos q.positive]
  exact (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) q.small.le).trans bound₀)
    bound₁).trans_eq (by dsimp only [L]; ring)

#print axioms PhysicalFiniteStep.funded_comparison_gap

/-- The two possible predecessor grades are both public. -/
def fundedEarlierLoss (ag : BufferedScalarAtlas idx n M) (r : ℕ) : ℝ :=
  3 * max (fundedMomentBound ag (Checks.outputGrade (blockExponent r)))
    (fundedMomentBound ag (Checks.outputGrade (blockExponent (r-1))))

/-- This limit is fixed before the history. It applies to both a stay
and an exit, with no bound on how many stays have already occurred. -/
def fundedEarlierLimit (ag : BufferedScalarAtlas idx n M) (r : ℕ) (ε : {x : ℝ // 0 < x}) :
    {x : ℝ // 0 < x} :=
  ⟨fixedSourceThreshold |fundedEarlierLoss ag r| (1/4) (ε:ℝ),
    (fixedSourceThreshold_spec (abs_nonneg _) (by norm_num : (0:ℝ)<1/4) ε.2).1⟩

private theorem funded_previous_width (ag : BufferedScalarAtlas idx n M) (r : ℕ)
    (ε : {x : ℝ // 0 < x}) {h a c : ℝ} (pos : 0 < a) (small : a < 1)
    (step : h = a^(65/32:ℝ)) (pay : c ≤ fundedEarlierLoss ag r)
    (limit : h ≤ (fundedEarlierLimit ag r ε:ℝ)) :
    c*a^(4.88:ℝ) ≤ (ε:ℝ)*h^(2+1/8:ℝ) := by
  let C := |fundedEarlierLoss ag r|
  have hp : 0 < h := by rw [step]; exact Real.rpow_pos_of_pos pos _
  have saved : C * h^(1/4:ℝ) ≤ (ε:ℝ) := by
    have gate := fixedSourceThreshold_spec (abs_nonneg (fundedEarlierLoss ag r))
      (by norm_num : (0:ℝ)<1/4) ε.2
    simpa only [C,one_mul,pow_one,mul_comm] using
      gate.2.2 h 1 hp limit zero_lt_one le_rfl 1 le_rfl C (abs_nonneg _) le_rfl
  have power : a^(4.88:ℝ) ≤ h^(1/4:ℝ) * h^(2+1/8:ℝ) := by
    rw [← Real.rpow_add hp,step,← Real.rpow_mul pos.le]
    exact Real.rpow_le_rpow_of_exponent_ge pos small.le (by norm_num)
  calc
    _ ≤ C * (h^(1/4:ℝ) * h^(2+1/8:ℝ)) :=
      mul_le_mul (pay.trans (le_abs_self _)) power (Real.rpow_nonneg pos.le _) (abs_nonneg _)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right saved (Real.rpow_nonneg hp.le _)

/-- Use exactly the chart, point, pair of basis vectors and sign that
detected the excess on the original physical metric. -/
def FundedPriorSlot (ag : BufferedScalarAtlas idx n M) (c : idx → X)
    (s : {v : ℝ // 0 < v}) (hs : (s:ℝ) ≤ 1) (g : Reference.Draft.Metric n M)
    (Fstar : M → Y) (μ : ℝ) (block : TransferBlock) (q p : State)
    (tag : FundedSlot idx n) (y : X) (price ε : ℝ) : Prop :=
  let a := tag.1
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let u := e tag.2.1
  let v := e tag.2.2.1
  let σ := (s:ℝ)*μ
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  let «D» := originalTransferDemand g (installedPosition Fstar q.position σ) σ q.amplitude
  let Q := smoothedCorrectionPair block.grade (q.width*q.amplitude^block.ε)
    atlas.part atlas.chart atlas.cutoff q.position «D»
  let H := installedPosition Fstar p.position σ
  y ∈ tsupport (ag.cutoff a) ∧
    let z := nativeCoordinateHomeomorph (c a) s y
    let J := inverseChartTangent (ag.chart a) y
    let value := originalResidual g H ((ag.chart a).symm y) (J u) (J v)
    let C := chartTensorField (atlas.chart a) (comparisonResidual (I:=IM) q.amplitude σ Q.2
      (installedPosition Fstar Q.1 σ) (q.move p)) z
    z ∈ ag.observationSet c s a ∧
    price * μ^2 * p.amplitude^(2+1/8:ℝ) < (if tag.2.2.2 then value else -value) ∧
    |value/μ^2 - C u v| ≤ ε*p.amplitude^(2+1/8:ℝ) ∧
    (price-ε)*p.amplitude^(2+1/8:ℝ) < (if tag.2.2.2 then C u v else -(C u v)) ∧
    ‖C‖ ≤ (block.comparisonPrice:ℝ) * q.amplitude^(2+1/8:ℝ)

private theorem funded_signed_transfer {R μ h ε v z : ℝ} {sign : Bool}
    (positive : 0 < μ) (strict : R*μ^2*h < (if sign then v else -v))
    (gap : |v/μ^2 - z| ≤ ε*h) :
    (R-ε)*h < if sign then z else -z := by
  have big := (lt_div_iff₀ (sq_pos_of_pos positive)).mpr
    (show R*h*μ^2 < (if sign then v else -v) by rwa [mul_right_comm])
  have close := abs_le.mp gap
  rw [sub_mul]
  cases sign
  · change R*h < -v/μ^2 at big
    rw [neg_div] at big
    change _ < -z
    linarith only [big,close.1]
  · change R*h < v/μ^2 at big
    change _ < z
    linarith only [big,close.2]

theorem PhysicalFiniteStep.funded_prior_slot
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {comparison velocity : ℕ → ℝ≥0} (ticket : ObservedQuarticBlockPrices blocks comparison velocity)
    {c : idx → X} {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1}
    {g : Reference.Draft.Metric n M} {Fstar : M → Y} (smooth : ContMDiff IM IY ∞ Fstar)
    {μ guard : ℝ} (hμ : 0 < μ) {hg : 0 < guard}
    {budget β : ℕ → ℝ} {t : ℕ} {q p : State} (previous : r = t ∨ r = t+1)
    (step : PhysicalFiniteStep ag c s hs blocks.block g Fstar ((s:ℝ)*μ) β
      (finiteExitCap ag blocks budget guard hg) guard t q p)
    (ε : {x : ℝ // 0 < x}) (limit : p.amplitude ≤ (fundedEarlierLimit ag r ε:ℝ))
    {m : ℕ} {cost : NativeGridSeedCosts} {tag : FundedSlot idx n}
    (witness : FundedSlotViolation ag g (installedPosition Fstar p.position ((s:ℝ)*μ))
      μ p.amplitude r m cost tag) :
    ∃ y, FundedPriorSlot ag c s hs g Fstar μ (blocks.block t) q p tag y
      ((cost.meanError 0:ℝ) / fundedRawDemandPrice ag r m / fundedSlotPrice n) ε := by
  obtain ⟨y,hit,large⟩ := witness
  refine ⟨y,?_⟩
  unfold FundedPriorSlot
  intro a e u v σ atlas «D» Q H
  refine ⟨hit,?_⟩
  intro z J value C
  have point : c a + (s:ℝ) • z = y := (nativeCoordinateHomeomorph (c a) s).symm_apply_apply y
  have seen : z ∈ ag.observationSet c s a := by
    change z ∈ tsupport (nativeOuterCutoff (ag.cutoff a) (c a) s)
    rw [nativeOuterCutoff_tsupport]
    change c a + (s:ℝ) • z ∈ tsupport (ag.cutoff a)
    rwa [point]
  obtain ⟨_,gap,paid⟩ := PhysicalFiniteStep.funded_comparison_gap
    (blocks:=blocks) (budget:=budget) (hg:=hg) smooth (mul_pos s.property hμ).ne' step a z seen
  have loss : 3 * fundedMomentBound ag (blocks.block t).grade ≤ fundedEarlierLoss ag r := by
    unfold fundedEarlierLoss
    rw [(ticket.prices t).1]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rcases previous with same | later
    · rw [same]
      exact le_max_left _ _
    · rw [later,Nat.add_sub_cancel]
      exact le_max_right _ _
  let out := p.amplitude • chartTensorField (atlas.chart a)
    (originalTransferDemand g H σ p.amplitude).val z
  have estimate : ‖out - C‖ ≤ (ε:ℝ)*p.amplitude^(2+1/8:ℝ) :=
    gap.trans (funded_previous_width ag r ε q.positive q.small step.amplitude loss limit)
  have row : out = chartHistoryTensor g μ H (ag.chart a) y := by
    have target := nativeOuterCutoff_support_in_chart (ag.supportCutoff a) (c a) s seen
    change p.amplitude • chartTensorField (atlas.chart a)
      (p.amplitude⁻¹ • ((σ^2)⁻¹ • originalResidual g H)) z = _
    rw [chartTensorField_smul,Pi.smul_apply,smul_inv_smul₀ p.positive.ne']
    change chartHistoryTensor g ((s:ℝ)*μ) H (nativeChart (ag.chart a) (c a) s) z = _
    rw [physicalMultiplier_nativeHistory g H μ (ag.chart a) (ag.smoothChart a) (c a) s target,point]
  have diff : |value/μ^2 - C u v| ≤ (ε:ℝ)*p.amplitude^(2+1/8:ℝ) := by
    have unit : ‖u‖ = 1 := e.norm_eq_one _
    have unit' : ‖v‖ = 1 := e.norm_eq_one _
    have bound := ((out-C) u).le_opNorm v
    have bound' := (out-C).le_opNorm u
    rw [unit',mul_one] at bound
    rw [unit,mul_one] at bound'
    have test := bound.trans (bound'.trans estimate)
    rw [row] at test
    rw [div_eq_inv_mul,← Real.norm_eq_abs]
    exact test
  exact ⟨seen,large,diff,funded_signed_transfer (sign:=tag.2.2.2) hμ large diff,paid⟩

#print axioms PhysicalFiniteStep.funded_prior_slot

end FundedPredecessor

section FundedPriorDegree
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Installation.NativeAccelerationJets
open Endpoint.GaussianPrimary CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedPriorFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedPriorFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 240000

variable {idx M : Type*} {n r : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "IM" => 𝓘(ℝ,X)

local notation "IY" => 𝓘(ℝ,Y)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

local notation "SymT" => SymmetricTensorSection (I:=IM) (M:=M)
local notation "Tensor" => TensorSection (I:=IM) (M:=M)

/-- The four surviving terms above the return order, with no
replacement of the actual velocities by their estimated prices. -/
def QuarticPacketFamily.fundedTail (Q : QuarticPacketFamily n M) : Fin 4 → Tensor :=
  ![metricCrossTerm (I:=IM) (Q.field 0) (Q.field 3) +
      metricCrossTerm (I:=IM) (Q.field 1) (Q.field 2),
    metricCrossTerm (I:=IM) (Q.field 1) (Q.field 3) + inducedMetric (I:=IM) (Q.field 2),
    metricCrossTerm (I:=IM) (Q.field 2) (Q.field 3), inducedMetric (I:=IM) (Q.field 3)]

theorem QuarticPacketFamily.funded_eight_degrees (Q : QuarticPacketFamily n M)
    (t σ : ℝ) (T : SymT) (F : M → Y) (x : M) (u v : TangentSpace IM x) :
    comparisonResidual (I:=IM) (t^2) σ T F (Q.displacement t) x u v =
      (∑ i : Fin 4, t^(i.val+1) *
        (Q.forcing T i x u v - linearStrain (I:=IM) σ F (Q.field i) x u v)) -
      ∑ i : Fin 4, t^(i.val+5) * Q.fundedTail i x u v := by
  unfold QuarticPacketFamily.displacement
  rw [comparisonResidual_quarticPosition (t^2) t σ F (Q.field 0) (Q.field 1) (Q.field 2)
    (Q.field 3) T (Q.field_smooth 0) (Q.field_smooth 1) (Q.field_smooth 2) (Q.field_smooth 3) x]
  simp [Fin.sum_univ_four,QuarticPacketFamily.forcing,QuarticPacketFamily.fundedTail,
    quarticLowStrain,quarticRemainder,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.neg_apply] <;> ring

#print axioms QuarticPacketFamily.funded_eight_degrees

private theorem funded_signed_degree (u v : Fin 4 → ℝ) (R S : ℝ)
    (high : R < S * ((∑ i, u i) - ∑ i, v i)) :
    (∃ i, R/8 < S * u i) ∨ ∃ i, R/8 < -S * v i := by
  by_contra bad
  have pay (w : Fin 4 → ℝ) (low : ¬ ∃ i, R/8 < w i) :
      (∑ i, w i) ≤ 4 * (R/8) := by
    calc
      _ ≤ ∑ _i : Fin 4, R/8 := Finset.sum_le_sum fun i _ ↦ le_of_not_gt (fun h ↦ low ⟨i,h⟩)
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have left := pay (fun i ↦ S * u i) (fun found ↦ bad (.inl found))
  have right := pay (fun i ↦ -S * v i) (fun found ↦ bad (.inr found))
  rw [← Finset.mul_sum] at left right
  linarith only [high,left,right]

private theorem funded_remove_power {a K S x : ℝ} (pos : 0 < a) (d : ℕ)
    (excess : K*a^(1105/256:ℝ)/8 < S * (Real.sqrt a ^ d * x)) :
    K/8*a^(1105/256-(d:ℝ)/2) < S * x := by
  rw [mul_left_comm S,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast pos.le] at excess
  by_contra miss
  apply (not_lt_of_ge (mul_le_mul_of_nonneg_left (le_of_not_gt miss)
    (Real.rpow_nonneg pos.le ((1/2:ℝ)*(d:ℝ)))))
  apply lt_of_eq_of_lt _ excess
  rw [mul_left_comm,← Real.rpow_add pos,
    show (1/2:ℝ)*(d:ℝ)+(1105/256-(d:ℝ)/2) = 1105/256 by ring]
  ring

/-- The Boolean distinguishes the quadratic tail from the four
lower degrees. All entries use the actual recorded packet family. -/
def FundedDegreeCharge (ag : BufferedScalarAtlas idx n M) (c : idx → X)
    (s : {v : ℝ // 0 < v}) (hs : (s:ℝ) ≤ 1) (g : Reference.Draft.Metric n M)
    (Fstar : M → Y) (μ : ℝ) (block : TransferBlock) (q : State)
    (tag : FundedSlot idx n) (y : X) (K : ℝ) (W : Fin 4 → QuarticWeight n M)
    (tail : Bool) (k : Fin 4) : Prop :=
  let a := tag.1
  let z := nativeCoordinateHomeomorph (c a) s y
  let σ := (s:ℝ)*μ
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  let «D» := originalTransferDemand g (installedPosition Fstar q.position σ) σ q.amplitude
  let Q := smoothedCorrectionPair block.grade (q.width*q.amplitude^block.ε)
    atlas.part atlas.chart atlas.cutoff q.position «D»
  let H := installedPosition Fstar Q.1 σ
  let P := QuarticPacketFamily.ofWeights W
  let x := (atlas.chart a).symm z
  let v := fun l : Fin n ↦ inverseChartTangent (atlas.chart a) z (EuclideanSpace.basisFun (Fin n) ℝ l)
  let i := tag.2.1
  let j := tag.2.2.1
  let S : ℝ := if tag.2.2.2 then 1 else -1
  if tail then
    K/8 * q.amplitude^(1105/256-((k.val+5:ℕ):ℝ)/2) <
      -S * P.fundedTail k x (v i) (v j)
  else
    K/8 * q.amplitude^(1105/256-((k.val+1:ℕ):ℝ)/2) <
      S * (P.forcing Q.2 k x (v i) (v j) - linearStrain (I:=IM) σ H (P.field k) x (v i) (v j))

theorem FundedPriorSlot.signed_degree
    {ag : BufferedScalarAtlas idx n M} {c : idx → X} {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1}
    {g : Reference.Draft.Metric n M} {Fstar : M → Y} {μ : ℝ} {block : TransferBlock}
    {q p : State} {tag : FundedSlot idx n} {y : X} {price ε : ℝ}
    (witness : FundedPriorSlot ag c s hs g Fstar μ block q p tag y price ε)
    (step : p.amplitude = q.amplitude^(65/32:ℝ))
    (W : Fin 4 → QuarticWeight n M)
    (actual : q.move p = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt q.amplitude)) :
    ∃ tail k, FundedDegreeCharge ag c s hs g Fstar μ block q tag y (price-ε) W tail k := by
  let a := tag.1
  let z := nativeCoordinateHomeomorph (c a) s y
  let σ := (s:ℝ)*μ
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  let «D» := originalTransferDemand g (installedPosition Fstar q.position σ) σ q.amplitude
  let Q := smoothedCorrectionPair block.grade (q.width*q.amplitude^block.ε)
    atlas.part atlas.chart atlas.cutoff q.position «D»
  let H := installedPosition Fstar Q.1 σ
  let P := QuarticPacketFamily.ofWeights W
  let x := (atlas.chart a).symm z
  let v := fun l : Fin n ↦ inverseChartTangent (atlas.chart a) z (EuclideanSpace.basisFun (Fin n) ℝ l)
  let i := tag.2.1
  let j := tag.2.2.1
  let S : ℝ := if tag.2.2.2 then 1 else -1
  let d := Real.sqrt q.amplitude
  let low := fun k : Fin 4 ↦
    P.forcing Q.2 k x (v i) (v j) - linearStrain (I:=IM) σ H (P.field k) x (v i) (v j)
  let high := fun k : Fin 4 ↦ P.fundedTail k x (v i) (v j)
  let C := comparisonResidual (I:=IM) q.amplitude σ Q.2 H (q.move p) x (v i) (v j)
  have split : C = (∑ k : Fin 4, d^(k.val+1) * low k) - ∑ k : Fin 4, d^(k.val+5) * high k := by
    dsimp only [C]
    rw [actual]
    have expansion := P.funded_eight_degrees d σ Q.2 H x (v i) (v j)
    rw [show d^2 = q.amplitude from Real.sq_sqrt q.positive.le] at expansion
    exact expansion
  obtain ⟨_,_,_,_,big,_⟩ := witness
  change (price-ε)*p.amplitude^(2+1/8:ℝ) < (if tag.2.2.2 then C else -C) at big
  have sign : (if tag.2.2.2 then C else -C) = S * C := by
    by_cases bit : tag.2.2.2 = true <;> simp [S,bit]
  have scale : p.amplitude^(2+1/8:ℝ) = q.amplitude^(1105/256:ℝ) := by
    rw [step,← Real.rpow_mul q.positive.le]
    norm_num
  rw [scale,sign,split] at big
  rcases funded_signed_degree (fun k : Fin 4 ↦ d^(k.val+1) * low k)
      (fun k : Fin 4 ↦ d^(k.val+5) * high k) _ S big with ⟨k,hk⟩ | ⟨k,hk⟩
  · exact ⟨false,k,funded_remove_power q.positive (k.val+1) hk⟩
  · exact ⟨true,k,funded_remove_power q.positive (k.val+5) hk⟩

#print axioms FundedPriorSlot.signed_degree

end FundedPriorDegree

section FundedForcedPrice
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Installation.NativeAccelerationJets
open Endpoint.GaussianPrimary CriticalEmbedding.NewBatch09 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedPriceFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedPriceFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 240000

variable {idx M : Type*} {n r : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "IM" => 𝓘(ℝ,X)

local notation "IY" => 𝓘(ℝ,Y)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)

local notation "SymT" => SymmetricTensorSection (I:=IM) (M:=M)

/-- The actual price of a low coefficient controls that coordinate of
the true comparison. It applies before any stay or exit is selected. -/
theorem funded_low_charge
    {ag : BufferedScalarAtlas idx n M} {c : idx → X} {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1}
    {b : ℕ → TransferBlock} {g : Reference.Draft.Metric n M} {Fstar : M → Y} {σ β : ℝ}
    {q : State} {K L : Fin 4 → ℝ≥0} {W : Fin 4 → QuarticWeight n M}
    (paid : PricedQuarticWeights ag c s hs b g Fstar σ r β q K L W)
    (smooth : ContMDiff IM IY ∞ Fstar) (hσ : σ ≠ 0)
    (a : idx) (z : X) (hz : z ∈ ag.observationSet c s a)
    (u v : X) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (i : Fin 4) :
    let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
    let e := atlas.chart a
    let F := installedPosition Fstar q.position σ
    let D₀ := originalTransferDemand g F σ q.amplitude
    let Q := smoothedCorrectionPair (b r).grade (q.width*q.amplitude^(b r).ε)
      atlas.part atlas.chart atlas.cutoff q.position D₀
    let H := installedPosition Fstar Q.1 σ
    let P := QuarticPacketFamily.ofWeights W
    let x := e.symm z
    let U := inverseChartTangent e z u
    let V := inverseChartTangent e z v
    |Real.sqrt q.amplitude ^ (i.val+1) *
      (P.forcing Q.2 i x U V - linearStrain (I:=IM) σ H (P.field i) x U V)| ≤
      (L i:ℝ) * q.amplitude^(2+1/8:ℝ) := by
  intro atlas e F D₀ Q H P x U V
  have input : ContMDiff IM IY ∞ F :=
    smooth.add (contMDiff_const_rescale _ q.smooth σ)
  have incoming := originalTransferDemand_spec g F σ q.amplitude q.positive
  have reg := incoming_tensor_total_contMDiff g F input q.positive.ne' D₀ incoming
  have pair := smoothedCorrectionPair_spec (b r).grade (q.width*q.amplitude^(b r).ε)
    atlas.part atlas.chart atlas.maximal atlas.subordinate atlas.cutoff
    (fun i ↦ (atlas.regular i).1) (fun i ↦ (atlas.regular i).2.1)
    (fun i ↦ (atlas.regular i).2.2) q.position q.smooth D₀ reg
  have sh : ContMDiff IM IY ∞ H :=
    smooth.add (contMDiff_const_rescale _ pair.2.2.1 σ)
  let δ := q.amplitude^(blockExponent r + 2*β)
  have target : z ∈ e.target := (atlas.regular a).2.2 hz
  obtain ⟨p⟩ := paid i a z hz
  obtain ⟨slot⟩ := p.slot 0 (Nat.zero_le _) u v
  have bound := (QuarticWeightSlot.install W Q.2 H σ δ e i u v z 0 (p.errorPrice 0) slot).bound
    sh hσ (Real.rpow_nonneg q.positive.le _) target
  rw [iteratedFDerivWithin_of_isOpen 0 e.open_target target,
    norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,one_mul,hu,hv,mul_one,mul_one] at bound
  change |quarticDefectCoefficient σ Q.2 H (P.field 0) (P.field 1) (P.field 2) (P.field 3)
    i x U V| ≤ p.errorPrice 0 at bound
  rw [P.coefficient_apply] at bound
  rw [abs_mul,abs_pow]
  exact (mul_le_mul_of_nonneg_left bound (pow_nonneg (abs_nonneg _) _)).trans
    (p.error 0 (Nat.zero_le _))

/-- Zero movement price is stronger than zero error price. On a recorded
edge it forces the whole assembled field to vanish at every point. -/
theorem funded_zero_movement
    {ag : BufferedScalarAtlas idx n M} {c : idx → X} {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1}
    {b : ℕ → TransferBlock} {g : Reference.Draft.Metric n M} {Fstar : M → Y} {σ β : ℝ}
    {q : State} {K L : Fin 4 → ℝ≥0} {W : Fin 4 → QuarticWeight n M}
    (paid : PricedQuarticWeights ag c s hs b g Fstar σ r β q K L W)
    (i : Fin 4) (nonePaid : K i = 0) :
    (QuarticPacketFamily.ofWeights W).field i = 0 := by
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  let P := QuarticPacketFamily.ofWeights W
  let δ := q.amplitude^(blockExponent r + 2*β)
  have hsqrt : 0 < |Real.sqrt q.amplitude|^(i.val+1) :=
    pow_pos (abs_pos.mpr (Real.sqrt_pos.mpr q.positive).ne') _
  funext x
  obtain ⟨a,inside,window⟩ := ag.native_windows_cover c s x
  let e := atlas.chart a
  have seen : e x ∈ ag.observationSet c s a :=
    ag.native_window_subset_cutoff c s hs a (subset_closure window)
  have target := (atlas.regular a).2.2 seen
  obtain ⟨p⟩ := paid i a (e x) seen
  have field := (P.native_bound i e (atlas.maximal a) (e x) target ((b (r+1)).grade+2)
    δ (Real.rpow_nonneg q.positive.le _) p.meanPrice p.packetPrice p.mean p.packet).1
  rw [e.left_inv inside] at field
  have charge := p.degree
  rw [nonePaid,NNReal.coe_zero,zero_mul] at charge
  have cost : p.meanPrice + ∑ j, p.packetPrice j ≤ 0 := by
    apply le_of_mul_le_mul_left _ hsqrt
    rw [mul_zero]
    exact charge
  exact norm_eq_zero.mp (le_antisymm (field.trans cost) (norm_nonneg _))

/-- A low-order hit in the fixed signed slot forces a lower bound on the
actual error fee. The exponent is the difference between 1105/256 and
17/8. In particular a zero primary fee excludes the entire first order. -/
theorem funded_degree_charge_requires_fee
    {ag : BufferedScalarAtlas idx n M} {c : idx → X} {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1}
    {b : ℕ → TransferBlock} {g : Reference.Draft.Metric n M} {Fstar : M → Y} {μ β : ℝ}
    {q : State} {K L : Fin 4 → ℝ≥0} {W : Fin 4 → QuarticWeight n M}
    (paid : PricedQuarticWeights ag c s hs b g Fstar ((s:ℝ)*μ) r β q K L W)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ)
    {tag : FundedSlot idx n} {y : X} {R : ℝ} {k : Fin 4}
    (seen : nativeCoordinateHomeomorph (c tag.1) s y ∈ ag.observationSet c s tag.1)
    (hit : FundedDegreeCharge ag c s hs g Fstar μ (b r) q tag y R W false k) :
    R/8 * q.amplitude^(561/256:ℝ) < (L k:ℝ) ∧
      (0 ≤ R → L 0 = 0 → k ≠ 0) := by
  let a := tag.1
  let z := nativeCoordinateHomeomorph (c a) s y
  let σ := (s:ℝ)*μ
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  let «D» := originalTransferDemand g (installedPosition Fstar q.position σ) σ q.amplitude
  let Q := smoothedCorrectionPair (b r).grade (q.width*q.amplitude^(b r).ε)
    atlas.part atlas.chart atlas.cutoff q.position «D»
  let H := installedPosition Fstar Q.1 σ
  let P := QuarticPacketFamily.ofWeights W
  let x := (atlas.chart a).symm z
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let u := e tag.2.1
  let v := e tag.2.2.1
  let J := inverseChartTangent (atlas.chart a) z
  let err := P.forcing Q.2 k x (J u) (J v) -
    linearStrain (I:=IM) σ H (P.field k) x (J u) (J v)
  let d := k.val+1
  change R/8 * q.amplitude^(1105/256-(d:ℝ)/2) <
    (if tag.2.2.2 then (1:ℝ) else -1) * err at hit
  have large : R/8 * q.amplitude^(1105/256-(d:ℝ)/2) < |err| := by
    refine hit.trans_le ?_
    split
    · rw [one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  have bound : |Real.sqrt q.amplitude ^ d * err| ≤ (L k:ℝ) * q.amplitude^(2+1/8:ℝ) :=
    funded_low_charge paid smooth (mul_pos s.property hμ).ne' a z seen u v
      (e.norm_eq_one _) (e.norm_eq_one _) k
  rw [abs_mul,abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _),
    Real.sqrt_eq_rpow,← Real.rpow_mul_natCast q.positive.le] at bound
  have positive := Real.rpow_pos_of_pos q.positive ((1/2:ℝ)*(d:ℝ))
  have eqn : q.amplitude^((1/2:ℝ)*(d:ℝ)) * (R/8 * q.amplitude^(1105/256-(d:ℝ)/2)) =
      R/8 * q.amplitude^(561/256:ℝ) * q.amplitude^(2+1/8:ℝ) := by
    rw [mul_left_comm,mul_assoc (R/8) _ (q.amplitude^(2+1/8:ℝ)),
      ← Real.rpow_add q.positive,← Real.rpow_add q.positive,
      show (1/2:ℝ)*(d:ℝ)+(1105/256-(d:ℝ)/2) = 561/256+(2+1/8) by ring]
  have needed : R/8 * q.amplitude^(561/256:ℝ) < (L k:ℝ) := by
    apply lt_of_mul_lt_mul_right _ (Real.rpow_nonneg q.positive.le (2+1/8:ℝ))
    rw [← eqn]
    exact (mul_lt_mul_of_pos_left large positive).trans_le bound
  refine ⟨needed,?_⟩
  intro nn zero eq
  rw [eq,zero,NNReal.coe_zero] at needed
  exact (not_lt_of_ge (mul_nonneg (div_nonneg nn (by norm_num))
    (Real.rpow_nonneg q.positive.le _))) needed

#print axioms funded_low_charge
#print axioms funded_degree_charge_requires_fee
#print axioms funded_zero_movement
end FundedForcedPrice

section FundedPriorSource
open CriticalEmbedding.Phase1 Installation.FirstJetClass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 190000
variable {idx M : Type*} {n r a : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "State" => PhysicalIterationState (n:=n) (M:=M)
variable {g : Reference.Draft.Metric n M} {Fstar : M → Y}
  {height : M → E a} {project : Y →L[ℝ] E a} {L gap : ℝ}

/-- None records the installed state. Otherwise retain whether the step
advanced, whether the degree is in the quadratic tail and its index. -/
abbrev FundedOrigin := Option (Bool × Bool × Fin 4)

def FundedEntrySource (ag : BufferedScalarAtlas idx n M)
    (I : FiniteInstallationTo g height project Fstar L gap)
    (c : idx → X) (s : {v : ℝ // 0 < v}) (hs : (s:ℝ) ≤ 1)
    (blocks : PhysicalTransferBlocks ag) (μ guard : ℝ) (hg : 0 < guard) (budget β : ℕ → ℝ)
    (K fee : ℕ → Fin 4 → ℝ≥0) (h : ℝ) (hp : 0 < h) (small : h < 1)
    (r : ℕ) (p : State) (tag : FundedSlot idx n) (price ε : ℝ) (origin : FundedOrigin) : Prop :=
  let σ := (s:ℝ)*μ
  let cap := finiteExitCap ag blocks budget guard hg
  let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β cap guard
  let record := ExecutedQuarticWeights ag c s hs blocks.block g Fstar σ K fee β
  let start := PhysicalIterationState.first (n:=n) (M:=M) h hp small
  (origin = none ∧ r = 0 ∧ p = start ∧
    ∃ y ∈ tsupport (ag.cutoff tag.1), FundedInitialSlotCharge ag I tag y μ h price) ∨
  ∃ (t : ℕ) (q : State) (advanced tail : Bool) (k : Fin 4),
    origin = some (advanced,tail,k) ∧ (if advanced then r = t+1 else r = t) ∧
    sys.Reached record start t q ∧
    PhysicalFiniteStep ag c s hs blocks.block g Fstar σ β cap guard t q p ∧
    p.amplitude = q.amplitude^(65/32:ℝ) ∧ p.width = q.amplitude^(blockExponent t + 2*β t) ∧
    ∃ W : Fin 4 → QuarticWeight n M,
      PricedQuarticWeights ag c s hs blocks.block g Fstar σ t (β t) q (K t) (fee t) W ∧
      q.move p = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt q.amplitude) ∧
      ∃ y, FundedPriorSlot ag c s hs g Fstar μ (blocks.block t) q p tag y price ε ∧
        FundedDegreeCharge ag c s hs g Fstar μ (blocks.block t) q tag y (price-ε) W tail k ∧
        (tail = false → (price-ε)/8*q.amplitude^(561/256:ℝ) < (fee t k:ℝ) ∧
          (0 ≤ price-ε → fee t 0 = 0 → k ≠ 0)) ∧
        (∀ i, K t i = 0 → (QuarticPacketFamily.ofWeights W).field i = 0)

theorem funded_entry_source
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {comparison velocity : ℕ → ℝ≥0} (ticket : ObservedQuarticBlockPrices blocks comparison velocity)
    (I : FiniteInstallationTo g height project Fstar L gap)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    (c : idx → X) (s : {v : ℝ // 0 < v}) (hs : (s:ℝ) ≤ 1)
    {μ guard : ℝ} (hμ : 0 < μ) (hg : 0 < guard)
    (budget β : ℕ → ℝ) (K fee : ℕ → Fin 4 → ℝ≥0) {h : ℝ} (hp : 0 < h) (small : h < 1)
    {p : State} {m : ℕ} {cost : NativeGridSeedCosts} {tag : FundedSlot idx n}
    (ε : {x : ℝ // 0 < x}) (limit : p.amplitude ≤ (fundedEarlierLimit ag r ε:ℝ))
    (witness : FundedSlotViolation ag g (installedPosition Fstar p.position ((s:ℝ)*μ))
      μ p.amplitude r m cost tag) :
    let σ := (s:ℝ)*μ
    let cap := finiteExitCap ag blocks budget guard hg
    let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β cap guard
    let record := ExecutedQuarticWeights ag c s hs blocks.block g Fstar σ K fee β
    sys.Reached record (PhysicalIterationState.first h hp small) r p →
      ∃ origin, FundedEntrySource ag I c s hs blocks μ guard hg budget β K fee h hp small r p tag
        ((cost.meanError 0:ℝ) / fundedRawDemandPrice ag r m / fundedSlotPrice n) ε origin := by
  intro σ cap sys record reached
  rcases funded_reached_input ag c s hs blocks.block g Fstar σ K fee β cap guard h hp small r p reached with
    ⟨rfl,rfl⟩ | ⟨t,q,whereAt,earlier,step,scale,width,W,paid,actual⟩
  · exact ⟨none,Or.inl ⟨rfl,rfl,rfl,FundedSlotViolation.initial (σ:=σ) I hμ witness⟩⟩
  obtain ⟨y,entry⟩ := PhysicalFiniteStep.funded_prior_slot (p:=p) (budget:=budget)
    (hg:=hg) (hs:=hs) (q:=q) ticket smooth hμ whereAt step ε limit witness
  obtain ⟨tail,k,degree⟩ := FundedPriorSlot.signed_degree entry scale W actual
  obtain ⟨advanced,atStep⟩ : ∃ advanced : Bool, if advanced then r = t+1 else r = t := by
    rcases whereAt with same | nextStage
    · exact ⟨false,same⟩
    · exact ⟨true,nextStage⟩
  refine ⟨some (advanced,tail,k),Or.inr ⟨t,q,advanced,tail,k,rfl,atStep,earlier,step,
    scale,width,W,paid,actual,y,entry,degree,?_,fun i ↦ funded_zero_movement paid i⟩⟩
  intro noneTail
  subst tail
  obtain ⟨_,seen,_⟩ := entry
  exact funded_degree_charge_requires_fee (tag:=tag) (y:=y) paid smooth hμ seen degree

#print axioms funded_entry_source
end FundedPriorSource

end CriticalEmbedding.Convergence
end
