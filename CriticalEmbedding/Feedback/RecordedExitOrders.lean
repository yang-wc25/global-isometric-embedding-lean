import CriticalEmbedding.Convergence.PhysicalTransferDecay
import CriticalEmbedding.Endpoint.ReferenceWeightEndpoint

/-!
# Exit tests on a recorded positive or repeated stage

The current higher-position estimates hold on the entire observed
cutoff, including points outside the Taylor windows. They propagate
on a repeat and come directly from the last exit on an advance.
Together with the original tensor decay, this leaves precisely the
new orders in the next pair of exit tests.
-/

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Smoothing Installation Correction.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) recordedOrderFormSeminorm {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] : SeminormedAddCommGroup (ChartForm U) :=
  inferInstanceAs (SeminormedAddCommGroup (U →L[ℝ] (U →L[ℝ] ℝ)))

local instance (priority := 2300) recordedOrderFormGroup (d : ℕ) : NormedAddCommGroup (ChartForm (E d)) :=
  inferInstanceAs (NormedAddCommGroup (E d →L[ℝ] E d →L[ℝ] ℝ))
local instance (priority := 2300) recordedOrderFormSpace (d : ℕ) : NormedSpace ℝ (ChartForm (E d)) :=
  inferInstanceAs (NormedSpace ℝ (E d →L[ℝ] E d →L[ℝ] ℝ))

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]
  {ag : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
  {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {blocks : PhysicalTransferBlocks ag}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {σ ρ : ℝ} {hρ : 0 < ρ} {β analytic : ℕ → ℝ} {r : ℕ}

local notation "State" => PhysicalIterationState (n:=n) (M:=M)

def ObservedPositionAt (ag : BufferedScalarAtlas idx n M) (c : idx → CriticalEmbedding.E n)
    (s : {v : ℝ // 0 < v}) (m : ℕ) (p : State) : Prop :=
  ∀ i, ∀ z ∈ ag.observationSet c s i, ∀ k, 1 ≤ k → k ≤ m →
    p.width^k * ‖iteratedFDeriv ℝ (3+k) (p.position ∘ (ag.nativeCharts c s i).symm) z‖ ≤ 1

/-- Propagate a measured position table at all its original points. -/
theorem PhysicalFiniteStep.preserve_observed_position
    {p q : PhysicalIterationState (n:=n) (M:=M)}
    (step : PhysicalFiniteStep ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks analytic ρ hρ) ρ r p q)
    (exp : (blocks.block r).ε = blockExponent r/2048)
    (grades : (blocks.block r).grade ≤ (blocks.block (r+1)).grade)
    (nonneg : 0 ≤ β r) (fine : 2*β r ≤ blockExponent r/4096)
    (prior : ObservedPositionAt ag c s (blocks.block r).grade p) :
    ObservedPositionAt ag c s (blocks.block r).grade q := by
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  have limit := (Endpoint.finiteExitCap_le_uniform ag blocks analytic ρ hρ r).trans
    (physicalUniformThreshold_native ag blocks.block analytic ρ hρ c s hs r).1
  have spent := (classPropagationThreshold_spec atlas (blocks.block r)).2.2.2
    p.amplitude p.positive (step.entry.trans limit)
  let a := blockExponent r+2*β r
  have powers := operation_decay_powers p.positive p.small.le nonneg fine step.input.2
  have ratio : p.amplitude^a / p.amplitude^p.incomingExponent ≤
      p.amplitude^(blocks.block r).ε := by
    have shrink : p.amplitude^a / p.amplitude^p.incomingExponent ≤
        p.amplitude^(blockExponent r/2) := by
      simpa only [pow_one] using powers.1 1 le_rfl
    refine shrink.trans (Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le ?_)
    rw [exp]
    linarith only [blockExponent_pos r]
  intro i z hz k h₁ hk
  let e := ag.nativeCharts c s i
  have ht : z ∈ e.target := (atlas.regular i).2.2 hz
  have chart := contMDiffOn_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (ag.smoothChart i) (c i) s)
  have left := (p.smooth.comp_contMDiffOn chart).contDiffOn.contDiffAt
    (e.open_target.mem_nhds ht)
  have right := ((p.move_smooth q).comp_contMDiffOn chart).contDiffOn.contDiffAt
    (e.open_target.mem_nhds ht)
  have velocity (j : ℕ) (hj : j ≤ (blocks.block r).grade+2) :
      (p.amplitude^a)^j * ‖iteratedFDeriv ℝ (j+1)
        (PhysicalIterationState.move p q ∘ e.symm) z‖ ≤
        (blocks.block r).velocityPrice*p.amplitude^(2/5:ℝ) := by
    have paid := (step.correction i z hz).2 j (hj.trans (Nat.add_le_add_right grades 2))
    rwa [step.outgoing] at paid
  have placed := exitPosition_under_history_price (p.position ∘ e.symm)
    (PhysicalIterationState.move p q ∘ e.symm) z (blocks.block r).grade k h₁ hk
    (left.of_le (by simp)) (right.of_le (by simp)) p.positive p.small.le
    (blocks.block r).ε_pos.le zero_le_one ratio (prior i z hz k h₁ hk) velocity
  have installed : q.position ∘ e.symm =
      p.position ∘ e.symm + PhysicalIterationState.move p q ∘ e.symm := by
    funext y
    exact congrFun (p.install q) (e.symm y)
  change q.width^k * ‖iteratedFDeriv ℝ (3+k) (q.position ∘ e.symm) z‖ ≤ 1
  rw [installed,step.outgoing]
  apply placed.trans
  rw [one_mul]
  exact (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left powers.2.1 (blocks.block r).velocityPrice.property)).trans spent

variable {comparison velocity : ℕ → ℝ≥0}
  {h : ℝ} {hp : 0 < h} {small : h < 1}

/-- Read the whole observed placement table. A repeat uses the immediately
preceding physical correction, while an advance uses the actual exit test. -/
theorem recorded_observed_position
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fstar)
    (nonneg : ∀ t, 0 ≤ β t) (fine : ∀ t, 2*β t ≤ blockExponent t/4096)
    {record : ℕ → PhysicalIterationState (n:=n) (M:=M) →
      PhysicalIterationState (n:=n) (M:=M) → Prop}
    (trace : (finiteExitSystem ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks analytic ρ hρ) ρ).Reached record
        (PhysicalIterationState.first h hp small) r p) :
    ObservedPositionAt ag c s (blocks.block r).grade p := by
  induction trace with
  | initial =>
    intro i z _ k _ _
    change (PhysicalIterationState.first (n:=n) (M:=M) h hp small).width^k *
      ‖iteratedFDeriv ℝ (3+k)
      (fun _ : CriticalEmbedding.E n ↦ (0 : CriticalEmbedding.E (criticalDim n))) z‖ ≤ 1
    rw [iteratedFDeriv_const_of_ne (by omega : 3+k ≠ 0),Pi.zero_apply,norm_zero,mul_zero]
    exact zero_le_one
  | @step t u v _ edge _ ih =>
    have grades : (blocks.block t).grade ≤ (blocks.block (t+1)).grade := by
      rw [(prices t).1,(prices (t+1)).1]
      exact physicalOutputGrade_mono t
    exact PhysicalFiniteStep.preserve_observed_position edge (prices t).2.1 grades
      (nonneg t) (fine t) ih
  | @exit t u v _ _ _ residual placement _ =>
    let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
    exact ((physicalExitMeasurements_pass_iff atlas (ag.observationSet c s)
      (fun a ↦ (atlas.regular a).2.1) (fun a ↦ (atlas.regular a).2.2)
      (blocks.block (t+1)).grade g Fstar v.position smooth v.smooth σ
      v.amplitude v.width v.positive).mp ⟨residual,placement⟩).2

/-- Both measurements on just those orders that have entered the tests
since the previous grade. These are the original metric and physical
position, at the same points and with the same width. -/
def NewExitRows (ag : BufferedScalarAtlas idx n M) (c : idx → CriticalEmbedding.E n)
    (s : {v : ℝ // 0 < v}) (g : Reference.Draft.Metric n M)
    (Fstar : M → CriticalEmbedding.E (criticalDim n)) (σ : ℝ) (first last : ℕ)
    (q : State) : Prop :=
  ∀ i, ∀ z ∈ ag.observationSet c s i, ∀ k, first < k → k ≤ last →
    q.width^k * ‖iteratedFDeriv ℝ k
      (chartTensorField (ag.nativeCharts c s i)
        (originalTransferDemand g (installedPosition Fstar q.position σ) σ q.amplitude).val) z‖ ≤ 1 ∧
    q.width^k * ‖iteratedFDeriv ℝ (3+k) (q.position ∘ (ag.nativeCharts c s i).symm) z‖ ≤ 1

/-- An executed edge has both full exit measurements exactly when the
new rows pass. There is no assumed estimate on its destination. -/
theorem PhysicalFiniteStep.tests_iff_new_rows
    {p q : PhysicalIterationState (n:=n) (M:=M)}
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fstar)
    (scale : σ ≠ 0) (nonneg : ∀ t, 0 ≤ β t) (fine : ∀ t, 2*β t ≤ blockExponent t/4096)
    (observe : ∀ i z, z ∈ ag.observationSet c s i →
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas ag c s hs) (blocks.block r)
        (blocks.block (r+1)).grade (ag.nativeCharts c s i) z)
    {record : ℕ → PhysicalIterationState (n:=n) (M:=M) →
      PhysicalIterationState (n:=n) (M:=M) → Prop}
    (trace : (finiteExitSystem ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks analytic ρ hρ) ρ).Reached record
        (PhysicalIterationState.first h hp small) r p)
    (step : PhysicalFiniteStep ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks analytic ρ hρ) ρ r p q) :
    (physicalIterationResidual ag c s hs blocks.block g Fstar σ r q ≤ 1 ∧
      physicalIterationPlacement ag c s hs blocks.block r q ≤ 1) ↔
      NewExitRows ag c s g Fstar σ (blocks.block r).grade (blocks.block (r+1)).grade q := by
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  have full := physicalExitMeasurements_pass_iff atlas (ag.observationSet c s)
    (fun a ↦ (atlas.regular a).2.1) (fun a ↦ (atlas.regular a).2.2)
    (blocks.block (r+1)).grade g Fstar q.position smooth q.smooth σ q.amplitude q.width q.positive
  refine full.trans ?_
  constructor
  · intro passed i z hz k high upper
    exact ⟨passed.1 i z hz k upper,passed.2 i z hz k (by omega) upper⟩
  intro extra
  have grades : (blocks.block r).grade ≤ (blocks.block (r+1)).grade := by
    rw [(prices r).1,(prices (r+1)).1]
    exact physicalOutputGrade_mono r
  have limit := (Endpoint.finiteExitCap_le_uniform ag blocks analytic ρ hρ r).trans
    (physicalUniformThreshold_native ag blocks.block analytic ρ hρ c s hs r).1
  constructor
  · intro i z hz k upper
    rcases le_or_gt k (blocks.block r).grade with old | new
    · have paid := step.original_decay smooth scale (prices r).2.1 (nonneg r) (fine r)
        grades limit i z hz (observe i z hz) k old
      exact paid.trans (Real.rpow_le_one q.positive.le q.small.le (by norm_num))
    exact (extra i z hz k new upper).1
  · intro i z hz k hk upper
    rcases le_or_gt k (blocks.block r).grade with old | new
    · have prior := recorded_observed_position prices smooth nonneg fine trace
      exact step.preserve_observed_position (prices r).2.1 grades (nonneg r) (fine r)
        prior i z hz k hk old
    exact (extra i z hz k new upper).2

#print axioms ObservedPositionAt
#print axioms PhysicalFiniteStep.preserve_observed_position
#print axioms recorded_observed_position
#print axioms NewExitRows
#print axioms PhysicalFiniteStep.tests_iff_new_rows

end CriticalEmbedding.Convergence
end
