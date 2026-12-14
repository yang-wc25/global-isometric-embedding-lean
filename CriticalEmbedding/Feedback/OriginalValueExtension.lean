import CriticalEmbedding.Feedback.RecordedDemandValue
import CriticalEmbedding.Feedback.FirstRecordedBlockage
import CriticalEmbedding.Convergence.PhysicalEntryScale

/-!
# An executed correction from values of the original installed residual

Compare the input and smoothed tensors on the same native chart at the
same point. Both the moment loss and the derivative recovery have
thresholds fixed by the atlas, stage and reserved second fee. The final
extension uses the component weights for its price and displacement.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance originalValueFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance originalValueFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n r : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M]

local notation "Key" => (ℕ ⊕ ℕ)
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}

variable {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
  {c : idx → CriticalEmbedding.E n} {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {μ guard : ℝ} {hg : 0 < guard} {budget : ℕ → ℝ}
  {comparison velocity : ℕ → ℝ≥0}

/-- The two possible uses of the budget are the error of the first
smoothing and the residual itself. -/
def originalValueAllowance (ag : BufferedScalarAtlas idx n M) (r : ℕ) (ε : Pos) : Pos :=
  ⟨(demandValueAllowance ag r ε:ℝ)/2,half_pos (demandValueAllowance ag r ε).property⟩

private def valueMomentPrice (ag : BufferedScalarAtlas idx n M) (m : ℕ) : ℝ :=
  let prices := ag.exists_native_observation_prices (m+1)
  uniformMomentCost m (Fintype.card idx) prices.choose prices.choose_spec.choose 1 1

private theorem valueMomentPrice_pos (ag : BufferedScalarAtlas idx n M) (m : ℕ) :
    0 < valueMomentPrice ag m := by
  let prices := ag.exists_native_observation_prices (m+1)
  exact uniformMomentCost_pos m (Fintype.card idx) prices.choose_spec.choose_spec.1
    (zero_le_one.trans prices.choose_spec.choose_spec.2.1) zero_le_one zero_le_one

/-- This cap uses neither a state nor a transfer family. -/
def originalValueEntry (ag : BufferedScalarAtlas idx n M) (r : ℕ) (ε : Pos) : Pos :=
  let m := Checks.outputGrade (blockExponent r)
  let value := originalValueAllowance ag r ε
  ⟨min (demandValueEntry ag r ε:ℝ)
      (fixedSourceThreshold (valueMomentPrice ag m) 1 (value:ℝ)),
    lt_min (demandValueEntry ag r ε).property
      (fixedSourceThreshold_spec (valueMomentPrice_pos ag m).le zero_lt_one value.property).1⟩

private theorem value_moment_paid (ag : BufferedScalarAtlas idx n M) (r : ℕ) (ε : Pos)
    (b : TransferBlock) (grade : b.grade = Checks.outputGrade (blockExponent r))
    {h : ℝ} (pos : 0 < h) (unit : h ≤ 1) (small : h ≤ (originalValueEntry ag r ε:ℝ)) :
    valueMomentPrice ag b.grade * h^(b.ε * (b.grade:ℝ)) ≤
      (originalValueAllowance ag r ε:ℝ)*h^(9/8:ℝ) := by
  have limit : h ≤ fixedSourceThreshold (valueMomentPrice ag b.grade) 1
      (originalValueAllowance ag r ε:ℝ) := by
    rw [grade]
    exact small.trans (min_le_right _ _)
  have nn := (valueMomentPrice_pos ag b.grade).le
  have gate := fixedSourceThreshold_spec nn zero_lt_one (originalValueAllowance ag r ε).property
  have paid : valueMomentPrice ag b.grade * h^(1:ℝ) ≤ (originalValueAllowance ag r ε:ℝ) := by
    simpa only [one_mul,pow_one,mul_comm] using
      gate.2.2 h 1 pos limit zero_lt_one le_rfl 1 le_rfl (valueMomentPrice ag b.grade) nn le_rfl
  have extra : h^(b.ε * (b.grade:ℝ)) ≤ h^((1:ℝ)+9/8) :=
    Real.rpow_le_rpow_of_exponent_ge pos unit
      ((by norm_num : (1:ℝ)+9/8 ≤ 4.88).trans b.grade_slack)
  refine (mul_le_mul_of_nonneg_left extra nn).trans ?_
  rw [Real.rpow_add pos,← mul_assoc]
  exact mul_le_mul_of_nonneg_right paid (Real.rpow_nonneg pos.le _)

/-- The two covariant slots remove the spatial dilation from the
zeroth-order price at the original point. -/
theorem original_tensor_at_native_point
    (ag : BufferedScalarAtlas idx n M) (c : idx → CriticalEmbedding.E n)
    (s : Pos) (hs : (s:ℝ) ≤ 1) (g : Reference.Draft.Metric n M)
    (H : M → CriticalEmbedding.E (criticalDim n)) {μ h : ℝ} (hμ : 0 < μ) (hp : 0 < h)
    (i : idx) (z : CriticalEmbedding.E n) (hz : z ∈ ag.observationSet c s i) :
    let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
    let Din := originalTransferDemand g H ((s:ℝ)*μ) h
    chartTensorField (ag.chart i) (originalResidual g H) (c i + (s:ℝ) • z) =
      μ^2 • (h • chartTensorField (atlas.chart i) Din.val z) := by
  intro atlas Din
  have target : z ∈ (nativeChart (ag.chart i) (c i) s).target := (atlas.regular i).2.2 hz
  have row : h • chartTensorField (atlas.chart i) Din.val z =
      chartHistoryTensor g μ H (ag.chart i) (c i + (s:ℝ) • z) := by
    change h • chartTensorField (atlas.chart i)
      (h⁻¹ • ((((s:ℝ)*μ)^2)⁻¹ • originalResidual g H)) z = _
    rw [chartTensorField_smul,Pi.smul_apply,smul_inv_smul₀ hp.ne']
    change chartTensorField (atlas.chart i) ((((s:ℝ)*μ)^2)⁻¹ • originalResidual g H) z = _
    rw [chartTensorField_smul]
    exact physicalMultiplier_nativeHistory g H μ (ag.chart i) (ag.smoothChart i) (c i) s target
  rw [row,chartHistoryTensor,Pi.smul_apply,smul_inv_smul₀ (pow_ne_zero 2 hμ.ne')]

theorem original_value_at_native_point
    (ag : BufferedScalarAtlas idx n M) (c : idx → CriticalEmbedding.E n)
    (s : Pos) (hs : (s:ℝ) ≤ 1) (g : Reference.Draft.Metric n M)
    (H : M → CriticalEmbedding.E (criticalDim n)) {μ h : ℝ} (hμ : 0 < μ) (hp : 0 < h)
    (i : idx) (z : CriticalEmbedding.E n) (hz : z ∈ ag.observationSet c s i) :
    let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
    let Din := originalTransferDemand g H ((s:ℝ)*μ) h
    ‖chartTensorField (ag.chart i) (originalResidual g H) (c i + (s:ℝ) • z)‖ =
      μ^2 * h * ‖chartTensorField (atlas.chart i) Din.val z‖ := by
  intro atlas Din
  rw [original_tensor_at_native_point ag c s hs g H hμ hp i z hz,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg μ),abs_of_pos hp,mul_assoc]

/-- On the whole observation support the discrepancy between the true
normalized residual and the actual demand is paid by half the allowance. -/
theorem PhysicalIterationStandard.demand_gap_at_native_point
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent r/4096)
    (windows : FeedbackMaterialWindows ag Key)
    (ε : Pos) (small : p.amplitude ≤ (originalValueEntry ag r ε:ℝ)) :
    let σ := (s:ℝ)*μ
    let Din := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
    let site := physicalMixedSite ag windows.geometry c s hs (blocks.block r) g Fstar smooth μ hμ hμ₁
      r β positive fine p windows.phase windows.wavelength
    ∀ i z, z ∈ ag.observationSet c s i →
      ‖chartTensorField (site.chart i) Din.val z -
        chartTensorField (site.chart i) site.demand.val z‖ ≤
          (originalValueAllowance ag r ε:ℝ)*p.amplitude^(9/8:ℝ) := by
  intro σ Din site i z hz
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  let b := blocks.block r
  let H := installedPosition Fstar p.position σ
  have regular : ContMDiff IM IY ∞ H :=
    smooth.add (contMDiff_const_rescale p.position p.smooth σ)
  have cap : p.amplitude ≤ classPropagationThreshold atlas b :=
    (entry.trans (Endpoint.finiteExitCap_le_uniform ag blocks budget guard hg r)).trans
      (physicalUniformThreshold_native ag blocks.block budget guard hg c s hs r).1
  have buffered : p.amplitude ≤ coupledMomentWidth atlas.radius b.ε :=
    (cap.trans (classPropagationThreshold_spec atlas b).2.1).trans (min_le_left _ _)
  let debit := ag.exists_native_observation_prices (b.grade+1)
  have rates := debit.choose_spec.choose_spec
  have active := rates.2.2 c s hs i z hz
  have src := std.1.sourceTables atlas b
  have target : z ∈ (atlas.chart i).target := (atlas.regular i).2.2 hz
  have joint := smoothedCorrectionPair_joint_moments_explicit atlas.chart atlas.maximal
    atlas.part atlas.subordinate atlas.cutoff atlas.radius_pos atlas.regular atlas.plateau b.grade
    (Fintype.card idx) debit.choose debit.choose_spec.choose 1 1 rates.1
    (zero_le_one.trans rates.2.1) zero_le_one zero_le_one b.ε b.ε_pos
    p.amplitude p.width 1 σ p.positive buffered p.width_pos p.width_le_one zero_le_one
    g H p.position regular p.smooth Din (originalTransferDemand_spec g H σ p.amplitude p.positive)
    src.tensor src.position (atlas.chart i) (atlas.maximal i) z target (Finset.card_le_univ _)
    (fun j hj k hk ↦ (active j hj).1 k hk)
    (fun j hj k hk hk' ↦ (active j hj).2 k hk hk') 0 (Nat.zero_le _)
  have row := joint.1
  simp only [pow_zero,one_mul,mul_one,Nat.sub_zero,norm_iteratedFDeriv_zero,
    chartTensorField_sub,Pi.sub_apply] at row
  exact row.trans (value_moment_paid ag r ε b (prices r).1 p.positive p.small.le small)

private theorem demand_value_of_original_at
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent r/4096)
    (windows : FeedbackMaterialWindows ag Key)
    (ε : Pos) (small : p.amplitude ≤ (originalValueEntry ag r ε:ℝ))
    (i : idx) (z : CriticalEmbedding.E n) (seen : z ∈ ag.observationSet c s i) :
    let H := installedPosition Fstar p.position ((s:ℝ)*μ)
    let site := physicalMixedSite ag windows.geometry c s hs (blocks.block r) g Fstar smooth μ hμ hμ₁
      r β positive fine p windows.phase windows.wavelength
    ‖chartTensorField (ag.chart i) (originalResidual g H) (c i + (s:ℝ) • z)‖ ≤
        (originalValueAllowance ag r ε:ℝ) * μ^2 * p.amplitude^(2+1/8:ℝ) →
    ‖chartTensorField (site.chart i) site.demand.val z‖ ≤
        (demandValueAllowance ag r ε:ℝ) * p.amplitude^(9/8:ℝ) := by
  intro H site boundAt
  let Din := originalTransferDemand g H ((s:ℝ)*μ) p.amplitude
  let raw := chartTensorField (site.chart i) Din.val z
  let value := (originalValueAllowance ag r ε:ℝ)*p.amplitude^(9/8:ℝ)
  have before : ‖raw‖ ≤ value := by
    apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos hμ) p.positive)
    calc
      _ = ‖chartTensorField (ag.chart i) (originalResidual g H) (c i + (s:ℝ) • z)‖ :=
        (original_value_at_native_point ag c s hs g H hμ p.positive i z seen).symm
      _ ≤ (originalValueAllowance ag r ε:ℝ) * μ^2 * p.amplitude^(2+1/8:ℝ) := boundAt
      _ = μ^2 * p.amplitude * value := by
        dsimp only [value]
        rw [show (2+1/8:ℝ) = 1+9/8 by norm_num,Real.rpow_add p.positive,Real.rpow_one]
        ring
  have gap : ‖raw - chartTensorField (site.chart i) site.demand.val z‖ ≤ value :=
    PhysicalIterationStandard.demand_gap_at_native_point (budget:=budget) (hg:=hg)
      prices smooth hμ hμ₁ std entry β positive fine windows ε small i z seen
  have bound := norm_le_norm_sub_add (chartTensorField (site.chart i) site.demand.val z) raw
  rw [norm_sub_rev] at bound
  refine (bound.trans (add_le_add gap before)).trans_eq ?_
  change (demandValueAllowance ag r ε:ℝ)/2*p.amplitude^(9/8:ℝ) +
    (demandValueAllowance ag r ε:ℝ)/2*p.amplitude^(9/8:ℝ) = _
  ring

/-- Produce component prices at any admitted feedback width when the
installed, unsmoothed residual is small on the physical input windows. -/
theorem PhysicalIterationStandard.prices_of_original_values
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent r/4096)
    (windows : FeedbackMaterialWindows ag Key)
    (ε : Pos) (small : p.amplitude ≤ (originalValueEntry ag r ε:ℝ))
    (K fee : Fin 4 → ℝ≥0) (paid : (ε:ℝ) ≤ (fee 1:ℝ)) :
    let H := installedPosition Fstar p.position ((s:ℝ)*μ)
    let site := physicalMixedSite ag windows.geometry c s hs (blocks.block r) g Fstar smooth μ hμ hμ₁
      r β positive fine p windows.phase windows.wavelength
    (∀ i, ∀ z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius,
      ‖chartTensorField (ag.chart i) (originalResidual g H) (c i + (s:ℝ) • z)‖ ≤
        (originalValueAllowance ag r ε:ℝ) * μ^2 * p.amplitude^(2+1/8:ℝ)) →
    ∃ parts : FeedbackComponentWeights site (blocks.block (r+1)).grade K fee,
      PricedQuarticWeights ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r β p K fee parts.weights := by
  intro H site values
  have eligible : p.amplitude ≤ (demandValueEntry ag r ε:ℝ) := small.trans (min_le_left _ _)
  apply PhysicalIterationStandard.components_of_demand_values (budget:=budget) (hg:=hg)
    prices smooth hμ hμ₁ std entry β positive fine windows ε eligible K fee paid
  intro i z hz
  exact demand_value_of_original_at (budget:=budget) (hg:=hg) prices smooth hμ hμ₁ std entry
    β positive fine windows ε small i z (ag.native_window_subset_cutoff c s hs i (subset_closure hz))
    (values i z hz)

private theorem strict_value_pair {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (raw smoothed : F →L[ℝ] F →L[ℝ] ℝ) {R : ℝ} (nn : 0 ≤ R)
    (gap : ‖raw-smoothed‖ ≤ R) (large : R+R < ‖smoothed‖) :
    ∃ u v, (R+R) * ‖u‖ * ‖v‖ < |smoothed u v| ∧ R * ‖u‖ * ‖v‖ < |raw u v| := by
  classical
  have test : ∃ u v, (R+R)*‖u‖*‖v‖ < |smoothed u v| := by
    by_contra! none
    apply large.not_ge
    apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg nn nn)
    intro u
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (add_nonneg nn nn) (norm_nonneg _))
    intro v
    rw [Real.norm_eq_abs]
    exact none u v
  obtain ⟨u,v,excess⟩ := test
  have err : |raw u v - smoothed u v| ≤ R*‖u‖*‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact (((raw-smoothed) u).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (((raw-smoothed).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right gap (norm_nonneg u))) (norm_nonneg v))
  have triangle := norm_le_norm_sub_add (smoothed u v) (raw u v)
  rw [norm_sub_rev,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs] at triangle
  refine ⟨u,v,excess,?_⟩
  rw [add_mul,add_mul] at excess
  linarith only [err,triangle,excess]

/-- The actual outgoing record, or a single pair that is too large both
before and after smoothing. The original metric is read in physical
coordinates at exactly the point that produced this pair. -/
theorem PhysicalIterationStandard.recorded_or_original_pair
    [CompactSpace M] {p : PhysicalIterationState (n:=n) (M:=M)}
    (K fee : ℕ → Fin 4 → ℝ≥0)
    (prices : QuarticBlockPrices blocks
      (fun j ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (j+1))) (K j) (fee j))
      (fun j ↦ quarticBlockVelocityPrice (K j)))
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (low : ‖p.low ag c s‖ < guard)
    (sampling : (i : ℕ) → PhysicalFeedbackParameters n i)
    (windows : FeedbackMaterialWindows ag Key)
    (ε : Pos) (small : p.amplitude ≤ (originalValueEntry ag r ε:ℝ))
    (paid : (ε:ℝ) ≤ (fee r 1:ℝ)) :
    let σ := (s:ℝ)*μ
    let β := fun j ↦ (sampling j).β
    let cap := finiteExitCap ag blocks budget guard hg
    let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β cap guard
    let record := ExecutedQuarticWeights ag c s hs blocks.block g Fstar σ K fee β
    let H := installedPosition Fstar p.position σ
    let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁
      r (sampling r) p windows
    (∃ q, sys.raw r p q ∧ record r p q ∧
      ∃ parts : FeedbackComponentWeights site (blocks.block (r+1)).grade (K r) (fee r),
        PricedQuarticWeights ag c s hs blocks.block g Fstar σ r (β r) p (K r) (fee r) parts.weights ∧
        p.move q = (QuarticPacketFamily.ofWeights parts.weights).displacement (Real.sqrt p.amplitude)) ∨
    ∃ i, ∃ z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius,
      let y := c i + (s:ℝ) • z
      let J := inverseChartTangent (ag.chart i) y
      ∃ u v : CriticalEmbedding.E n,
        (demandValueAllowance ag r ε:ℝ)*p.amplitude^(9/8:ℝ)*‖u‖*‖v‖ <
          |chartTensorField (site.chart i) site.demand.val z u v| ∧
        (originalValueAllowance ag r ε:ℝ)*μ^2*p.amplitude^(2+1/8:ℝ)*‖u‖*‖v‖ <
          |originalResidual g H ((ag.chart i).symm y) (J u) (J v)| := by
  classical
  intro σ β cap sys record H site
  let P := sampling r
  let test := (demandValueAllowance ag r ε:ℝ)*p.amplitude^(9/8:ℝ)
  by_cases quiet : ∀ i, ∀ z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius,
      ‖chartTensorField (site.chart i) site.demand.val z‖ ≤ test
  · have eligible : p.amplitude ≤ (demandValueEntry ag r ε:ℝ) := small.trans (min_le_left _ _)
    obtain ⟨parts,priced⟩ := PhysicalIterationStandard.components_of_demand_values
      (budget:=budget) (hg:=hg) prices smooth hμ hμ₁ std entry P.β P.beta_pos.le P.fine_width
      windows ε eligible (K r) (fee r) paid quiet
    obtain ⟨q,raw,executed,move⟩ := PricedQuarticWeights.recorded_extension
      (A:=ag) (B:=blocks) (c:=c) (s:=s) (hs:=hs) (g:=g) (cap:=cap) (ρ:=guard) (p:=p)
      prices smooth hμ sampling std entry low priced
    exact Or.inl ⟨q,raw,executed,parts,priced,move⟩
  obtain ⟨i,atChart⟩ := not_forall.mp quiet
  obtain ⟨z,atPoint⟩ := not_forall.mp atChart
  obtain ⟨hz,excess⟩ := not_imp.mp atPoint
  have large := lt_of_not_ge excess
  have seen := ag.native_window_subset_cutoff c s hs i (subset_closure hz)
  let Din := originalTransferDemand g H σ p.amplitude
  let raw := chartTensorField (site.chart i) Din.val z
  let value := (originalValueAllowance ag r ε:ℝ)*p.amplitude^(9/8:ℝ)
  have gap : ‖raw - chartTensorField (site.chart i) site.demand.val z‖ ≤ value :=
    PhysicalIterationStandard.demand_gap_at_native_point (budget:=budget) (hg:=hg)
      prices smooth hμ hμ₁ std entry P.β P.beta_pos.le P.fine_width windows ε small i z seen
  have split : value+value = test := by
    change (demandValueAllowance ag r ε:ℝ)/2*p.amplitude^(9/8:ℝ) +
      (demandValueAllowance ag r ε:ℝ)/2*p.amplitude^(9/8:ℝ) =
        (demandValueAllowance ag r ε:ℝ)*p.amplitude^(9/8:ℝ)
    ring
  have nn : 0 ≤ value := mul_nonneg (originalValueAllowance ag r ε).property.le
    (Real.rpow_nonneg p.positive.le _)
  obtain ⟨u,v,smoothed,direct⟩ := strict_value_pair raw
    (chartTensorField (site.chart i) site.demand.val z) nn gap (split.trans_lt large)
  rw [split] at smoothed
  refine Or.inr ⟨i,z,hz,u,v,smoothed,?_⟩
  change _ < |chartTensorField (ag.chart i) (originalResidual g H) (c i + (s:ℝ) • z) u v|
  rw [original_tensor_at_native_point ag c s hs g H hμ p.positive i z seen]
  change _ < |μ^2 * (p.amplitude * raw u v)|
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg μ),abs_of_pos p.positive]
  calc
    _ = μ^2 * (p.amplitude * (value*‖u‖*‖v‖)) := by
      dsimp only [value]
      rw [show (2+1/8:ℝ) = 1+9/8 by norm_num,Real.rpow_add p.positive,Real.rpow_one]
      ring
    _ < _ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left direct p.positive) (sq_pos_of_pos hμ)

#print axioms originalValueAllowance
#print axioms originalValueEntry
#print axioms original_tensor_at_native_point
#print axioms original_value_at_native_point
#print axioms PhysicalIterationStandard.demand_gap_at_native_point
#print axioms PhysicalIterationStandard.prices_of_original_values
#print axioms PhysicalIterationStandard.recorded_or_original_pair

end CriticalEmbedding.Convergence
end
