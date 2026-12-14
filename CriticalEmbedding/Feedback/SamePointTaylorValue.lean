import CriticalEmbedding.Feedback.FailedPacketTaylorValue
import CriticalEmbedding.Installation.NativeResidualNorm

/-!
# Original and smoothed values at the same failed point

The entrance allowance and the already purchased transfer price pay the
zeroth moment error. No new state, chart, center or smoothing parameter is
selected. Polarization is applied to the smoothed tensor first; the same
direction then reads the original tensor of the failed installed map.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance samePointFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance samePointFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n r : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}

/-- The added one in the actual source price also pays a scalar gain,
including when the sampled source price is zero. -/
theorem demandValueEntry_controls (ag : BufferedScalarAtlas idx n M) (r : ℕ) (ε : Pos)
    {h : ℝ} (positive : 0 < h) (small : h ≤ (demandValueEntry ag r ε:ℝ)) :
    h ≤ 1/2 ∧ h^(1/8:ℝ) ≤ (demandValueAllowance ag r ε:ℝ) := by
  let N := Checks.outputGrade (blockExponent (r+1))
  let top := exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ ⊕ ℕ)
    ag (Checks.outputGrade (blockExponent r)) N
  let allowance := demandValueAllowance ag r ε
  have nonneg : 0 ≤ top.choose := top.choose_spec.1
  have den : 0 < top.choose+1 := by linarith
  change h ≤ fixedSourceThreshold top.choose (1/8) (allowance:ℝ) at small
  refine ⟨small.trans (min_le_left _ _),?_⟩
  have gain := Real.rpow_le_rpow positive.le (small.trans (min_le_right _ _))
    (by norm_num : (0:ℝ) ≤ 1/8)
  rw [Real.rpow_inv_rpow (div_nonneg allowance.property.le den.le)
    (by norm_num : (1/8:ℝ) ≠ 0)] at gain
  exact gain.trans (div_le_self allowance.property.le (by linarith))

private theorem same_point_moment_paid {h C allowance q : ℝ}
    (positive : 0 < h) (half : h ≤ 1/2) (nonneg : 0 ≤ C)
    (paid : C*h^(1/64:ℝ) ≤ 1) (gain : h^(1/8:ℝ) ≤ allowance) (grade : 4.88 ≤ q) :
    C*h^q ≤ (allowance/2)*h^(9/8:ℝ) := by
  have unit : h ≤ 1 := half.trans (by norm_num)
  have power : h^q ≤ h^(1/64+1+1/8+9/8:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge positive unit (by linarith only [grade])
  have first : (C*h^(1/64:ℝ))*h ≤ 1/2 :=
    (mul_le_of_le_one_left positive.le paid).trans half
  calc
    C*h^q ≤ C*h^(1/64+1+1/8+9/8:ℝ) := mul_le_mul_of_nonneg_left power nonneg
    _ = ((C*h^(1/64:ℝ))*h)*h^(1/8:ℝ)*h^(9/8:ℝ) := by
      simp only [Real.rpow_add positive,Real.rpow_one]
      ring
    _ ≤ ((1/2)*allowance)*h^(9/8:ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_mul first gain (Real.rpow_nonneg positive.le _) (by norm_num))
      (Real.rpow_nonneg positive.le _)
    _ = _ := by ring

variable {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
  {c : idx → CriticalEmbedding.E n} {s : Pos} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {μ guard : ℝ} {hg : 0 < guard} {budget : ℕ → ℝ}
  {comparison velocity : ℕ → ℝ≥0}

/-- The true original tensor and the true smoothed tensor differ by at
most half of the value threshold, at each original Taylor point. -/
theorem PhysicalIterationStandard.same_point_taylor_difference
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (prices : QuarticBlockPrices blocks comparison velocity)
    (observe : ∀ i z, z ∈ ag.observationSet c s i →
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas ag c s hs) (blocks.block r)
        (blocks.block (r+1)).grade (ag.nativeCharts c s i) z)
    (smooth : ContMDiff IM IY ∞ Fstar)
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (ε : Pos) (small : p.amplitude ≤ (demandValueEntry ag r ε:ℝ)) :
    let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
    let b := blocks.block r
    let σ := (s:ℝ)*μ
    let Fn := installedPosition Fstar p.position σ
    let Din := originalTransferDemand g Fn σ p.amplitude
    let pair := smoothedCorrectionPair b.grade (p.width*p.amplitude^b.ε)
      atlas.part atlas.chart atlas.cutoff p.position Din
    ∀ i z, z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius →
      ‖chartTensorField (ag.nativeCharts c s i) Din.val z -
        chartTensorField (ag.nativeCharts c s i) pair.2.val z‖ ≤
        ((demandValueAllowance ag r ε:ℝ)/2)*p.amplitude^(9/8:ℝ) := by
  intro atlas b σ Fn Din pair i z inside
  have current : ContMDiff IM IY ∞ Fn :=
    smooth.add (contMDiff_const_rescale p.position p.smooth σ)
  have relation (x : M) : (σ^2)⁻¹ • originalResidual g Fn x = p.amplitude • Din.val x :=
    originalTransferDemand_spec g Fn σ p.amplitude p.positive x
  have entrance : p.amplitude ≤ unsmoothedTransferThreshold atlas b :=
    entry.trans ((finiteExitCap_le_uniform ag blocks budget guard hg r).trans
      ((physicalUniformThreshold_native ag blocks.block budget guard hg c s hs r).2.trans
        (min_le_left _ _)))
  have src := StandardPhysicalClass.sourceTables atlas b std.1
  have monotone : (blocks.block r).grade ≤ (blocks.block (r+1)).grade := by
    rw [(prices r).1,(prices (r+1)).1]
    exact physicalOutputGrade_mono r
  have hit := ag.native_window_subset_cutoff c s hs i (subset_closure inside)
  have obs := ExitObservation.current atlas b (observe i z hit) monotone
  have target := atlas.outer_window_subset_target i inside
  have moments := smoothedCorrectionPair_joint_moments_explicit atlas.chart atlas.maximal
    atlas.part atlas.subordinate atlas.cutoff atlas.radius_pos atlas.regular atlas.plateau
    b.grade b.overlap b.partitionPrice b.transitionPrice 1 1
    b.partitionPrice.property b.transitionPrice.property zero_le_one zero_le_one b.ε b.ε_pos
    p.amplitude p.width 1 σ p.positive (entrance.trans (min_le_left _ _))
    p.width_pos p.width_le_one zero_le_one g Fn p.position current p.smooth Din relation
    src.tensor src.position (atlas.chart i) (atlas.maximal i) z target
    obs.overlap obs.partition obs.transition
  have error : ‖chartTensorField (ag.nativeCharts c s i) Din.val z -
      chartTensorField (ag.nativeCharts c s i) pair.2.val z‖ ≤
      transferMomentPrice atlas b * p.amplitude^(b.ε*(b.grade:ℝ)) := by
    have raw := (moments 0 (Nat.zero_le _)).1
    simp only [pow_zero,mul_one,one_mul,Nat.sub_zero,norm_iteratedFDeriv_zero,
      chartTensorField_sub,Pi.sub_apply] at raw
    exact raw
  have price : transferMomentPrice atlas b ≤ unsmoothedTransferPrice atlas b := by
    have C := (transferMomentPrice_pos atlas b).le
    have R := b.comparisonPrice.property
    have V := b.velocityPrice.property
    unfold unsmoothedTransferPrice
    exact (le_add_of_nonneg_right R).trans (le_add_of_nonneg_right (by positivity))
  have paid : transferMomentPrice atlas b*p.amplitude^(1/64:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right price (Real.rpow_nonneg p.positive.le _)).trans
      (transferPrice_paid atlas b p.positive entrance)
  have allowance := demandValueEntry_controls ag r ε p.positive small
  exact error.trans (same_point_moment_paid p.positive allowance.1
    (transferMomentPrice_pos atlas b).le paid allowance.2 b.grade_slack)

private theorem same_point_diagonal {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (Q S : X →L[ℝ] X →L[ℝ] ℝ) (symmetric : ∀ v w, S v w = S w v)
    {B : ℝ} (nonneg : 0 ≤ B) (heavy : B < ‖S‖) (error : ‖Q-S‖ ≤ B/2) :
    ∃ v : X, v ≠ 0 ∧ B*‖v‖^2 < |S v v| ∧ (B/2)*‖v‖^2 < |Q v v| := by
  classical
  have witness : ∃ v : X, B*‖v‖^2 < |S v v| := by
    by_contra none
    have quiet (v : X) : |S v v| ≤ B*‖v‖^2 :=
      le_of_not_gt (fun h ↦ none ⟨v,h⟩)
    exact (not_lt_of_ge (norm_symmetric_bilinear_le_of_diagonal S symmetric nonneg quiet)) heavy
  obtain ⟨v,loud⟩ := witness
  have live : v ≠ 0 := by
    intro zero
    subst v
    simpa only [map_zero,ContinuousLinearMap.zero_apply,norm_zero,
      show (0:ℝ)^2 = 0 by norm_num,mul_zero,abs_zero,lt_self_iff_false] using loud
  refine ⟨v,live,loud,?_⟩
  have diff : |Q v v-S v v| ≤ (B/2)*‖v‖^2 := by
    calc
      _ = ‖(Q-S) v v‖ := by simp only [ContinuousLinearMap.sub_apply,Real.norm_eq_abs]
      _ ≤ ‖Q-S‖*‖v‖*‖v‖ := (Q-S).le_opNorm₂ v v
      _ ≤ (B/2)*‖v‖*‖v‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right error (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  have triangle : |S v v| ≤ |Q v v| + |Q v v-S v v| := by
    calc
      _ = |Q v v-(Q v v-S v v)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  linarith only [loud,diff,triangle]

/-- A failed weight purchase provides one point and one direction for
both demands. The original map remains the failed installed position. -/
theorem PhysicalIterationStandard.same_point_direction_of_unpriced_weights
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (prices : QuarticBlockPrices blocks comparison velocity)
    (observe : ∀ i z, z ∈ ag.observationSet c s i →
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas ag c s hs) (blocks.block r)
        (blocks.block (r+1)).grade (ag.nativeCharts c s i) z)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent r/4096)
    (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (ε : Pos) (small : p.amplitude ≤ (demandValueEntry ag r ε:ℝ))
    (K fee : Fin 4 → ℝ≥0) (slot : (ε:ℝ) ≤ (fee 1:ℝ))
    (missing : ¬ ∃ W : Fin 4 → QuarticWeight n M,
      PricedQuarticWeights ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r β p K fee W) :
    let site := physicalMixedSite ag windows.geometry c s hs (blocks.block r) g Fstar smooth μ hμ hμ₁
      r β positive fine p windows.phase windows.wavelength
    let Din := originalTransferDemand g (installedPosition Fstar p.position ((s:ℝ)*μ))
      ((s:ℝ)*μ) p.amplitude
    let B := (demandValueAllowance ag r ε:ℝ)*p.amplitude^(9/8:ℝ)
    ∃ i z v, z ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius ∧ v ≠ 0 ∧
      B*‖v‖^2 < |chartTensorField (site.chart i) site.demand.val z v v| ∧
      (B/2)*‖v‖^2 < |chartTensorField (site.chart i) Din.val z v v| := by
  intro site Din B
  obtain ⟨i,z,inside,heavy⟩ := PhysicalIterationStandard.taylor_value_of_unpriced_weights
    (budget:=budget) (hg:=hg) prices smooth hμ hμ₁ std entry β positive fine
    windows ε small K fee slot missing
  let Q := chartTensorField (site.chart i) Din.val z
  let S := chartTensorField (site.chart i) site.demand.val z
  have symmetric (v w : CriticalEmbedding.E n) : S v w = S w v :=
    (site.demand.property ((site.chart i).symm z)).eq
      (inverseChartTangent (site.chart i) z v) (inverseChartTangent (site.chart i) z w)
  have error : ‖Q-S‖ ≤ B/2 := by
    have bound := PhysicalIterationStandard.same_point_taylor_difference
      (budget:=budget) (hg:=hg) prices observe smooth std entry ε small i z inside
    change ‖Q-S‖ ≤ ((demandValueAllowance ag r ε:ℝ)/2)*p.amplitude^(9/8:ℝ) at bound
    exact bound.trans_eq (by dsimp only [B]; ring)
  have nonneg : 0 ≤ B := mul_nonneg (demandValueAllowance ag r ε).property.le
    (Real.rpow_nonneg p.positive.le _)
  obtain ⟨v,live,loud,raw⟩ := same_point_diagonal Q S symmetric nonneg heavy error
  exact ⟨i,z,v,inside,live,loud,raw⟩

#print axioms demandValueEntry_controls
#print axioms PhysicalIterationStandard.same_point_taylor_difference
#print axioms PhysicalIterationStandard.same_point_direction_of_unpriced_weights

end CriticalEmbedding.Convergence
end
