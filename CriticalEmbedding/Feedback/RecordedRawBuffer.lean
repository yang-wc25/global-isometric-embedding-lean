import CriticalEmbedding.Convergence.PhysicalTransferDecay
import CriticalEmbedding.Endpoint.ReferenceWeightEndpoint

/-!
# The actual incoming tensor on the smoothing buffer

On a repeat the full tensor is small through the current grade. Upon
advancing, only the newly admitted rows use the measured next-grade
test. The buffer already pays more than four powers on that interval.
The same stage exponent times the executed amplitude exponent only
increases along the recorded path.
-/

noncomputable section

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Smoothing Installation Correction.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) recordedRawFormSeminorm {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] : SeminormedAddCommGroup (ChartForm U) :=
  inferInstanceAs (SeminormedAddCommGroup (U →L[ℝ] (U →L[ℝ] ℝ)))

local instance (priority := 2300) recordedRawFormGroup (d : ℕ) : NormedAddCommGroup (ChartForm (E d)) :=
  inferInstanceAs (NormedAddCommGroup (E d →L[ℝ] E d →L[ℝ] ℝ))
local instance (priority := 2300) recordedRawFormSpace (d : ℕ) : NormedSpace ℝ (ChartForm (E d)) :=
  inferInstanceAs (NormedSpace ℝ (E d →L[ℝ] E d →L[ℝ] ℝ))

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]
  {ag : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
  {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {blocks : PhysicalTransferBlocks ag}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {σ ρ : ℝ} {hρ : 0 < ρ} {β analytic : ℕ → ℝ} {r : ℕ}

private theorem next_width_power {x y : ℝ} {t u : ℕ}
    (positive : 0 < x) (unit : x < 1) (edge : y = x^(65/32:ℝ))
    (whereAt : u = t ∨ u = t+1) :
    y^(blockExponent u) ≤ x^(blockExponent t) := by
  rw [edge,← Real.rpow_mul positive.le]
  apply Real.rpow_le_rpow_of_exponent_ge positive unit.le
  rcases whereAt with stay | advance
  · rw [stay]
    linarith only [blockExponent_pos t]
  rw [advance,blockExponent_succ]
  linarith only [blockExponent_pos t]

/-- Uniform across the true length of every repeated block. -/
theorem recorded_width_power
    {start p : PhysicalIterationState (n:=n) (M:=M)}
    {record : ℕ → PhysicalIterationState (n:=n) (M:=M) →
      PhysicalIterationState (n:=n) (M:=M) → Prop}
    (trace : (finiteExitSystem ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks analytic ρ hρ) ρ).Reached record start r p) :
    p.amplitude^(blockExponent r) ≤ start.amplitude^(blockExponent 0) := by
  induction trace with
  | initial => exact le_rfl
  | @step t x y _ step _ past =>
    have physical : PhysicalFiniteStep ag c s hs blocks.block g Fstar σ β
        (finiteExitCap ag blocks analytic ρ hρ) ρ t x y := step
    exact (next_width_power (t:=t) (u:=t) x.positive x.small physical.amplitude
      (Or.inl rfl)).trans past
  | @exit t x y _ step _ _ _ past =>
    have physical : PhysicalFiniteStep ag c s hs blocks.block g Fstar σ β
        (finiteExitCap ag blocks analytic ρ hρ) ρ t x y := step
    exact (next_width_power (t:=t) (u:=t+1) x.positive x.small physical.amplitude
      (Or.inr rfl)).trans past

/-- Any newly added row sees a gain of four powers at the new buffer.
This calculation only concerns the grade passed in the incoming test. -/
private theorem added_row_power {t k : ℕ} {x : ℝ}
    (positive : 0 < x) (small : x < 1)
    (higher : Checks.outputGrade (blockExponent t) < k) :
    (x^(blockExponent (t+1)/2048))^k ≤ x^(4:ℝ) := by
  have price := (physicalOutputGrade_price t).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr higher.le) (blockExponent_pos t).le)
  rw [show (x^(blockExponent (t+1)/2048))^k = x^((blockExponent (t+1)/2048)*(k:ℝ)) by
    rw [Real.rpow_mul positive.le,Real.rpow_natCast]]
  apply Real.rpow_le_rpow_of_exponent_ge positive small.le
  rw [blockExponent_succ]
  linarith only [price]

variable {comparison velocity : ℕ → ℝ≥0}

/-- The bound is for the unsmoothed normalized tensor from the actual
incoming edge. It includes every newly accepted order, on all observed
cutoff supports, without requiring any source bound at the next grade. -/
theorem recorded_raw_buffer
    {start p : PhysicalIterationState (n:=n) (M:=M)}
    {record : ℕ → PhysicalIterationState (n:=n) (M:=M) →
      PhysicalIterationState (n:=n) (M:=M) → Prop}
    (trace : (finiteExitSystem ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks analytic ρ hρ) ρ).Reached record start r p)
    (positive : 0 < r)
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fstar)
    (scale : σ ≠ 0) (nonneg : ∀ t, 0 ≤ β t) (fine : ∀ t, 2*β t ≤ blockExponent t/4096)
    (observe : ∀ t i z, z ∈ ag.observationSet c s i →
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas ag c s hs) (blocks.block t)
        (blocks.block (t+1)).grade (ag.nativeCharts c s i) z)
    (i : idx) (z : CriticalEmbedding.E n) (hz : z ∈ ag.observationSet c s i)
    (k : ℕ) (hk : k ≤ (blocks.block r).grade) :
    let buffer := p.width*p.amplitude^(blocks.block r).ε
    let T := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
    buffer^k * ‖iteratedFDeriv ℝ k (chartTensorField (ag.nativeCharts c s i) T.val) z‖ ≤
      p.amplitude^(1/26:ℝ) := by
  intro buffer T
  let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β
    (finiteExitCap ag blocks analytic ρ hρ) ρ
  have parent : ∃ t q, PhysicalFiniteStep ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks analytic ρ hρ) ρ t q p ∧
      (r = t ∨ (r = t+1 ∧ sys.residual t p ≤ 1 ∧ sys.placement t p ≤ 1)) := by
    cases trace with
    | initial => exact (Nat.lt_irrefl _ positive).elim
    | @step _ q _ _ edge _ => exact ⟨_,q,edge,Or.inl rfl⟩
    | @exit t q _ _ edge _ tensor placement =>
      exact ⟨t,q,edge,Or.inr ⟨rfl,tensor,placement⟩⟩
  obtain ⟨t,q,edge,index⟩ := parent
  have grow : (blocks.block t).grade ≤ (blocks.block (t+1)).grade := by
    rw [(prices t).1,(prices (t+1)).1]
    exact physicalOutputGrade_mono t
  by_cases old : k ≤ (blocks.block t).grade
  · have entered := (finiteExitCap_le_uniform ag blocks analytic ρ hρ t).trans
      (physicalUniformThreshold_native ag blocks.block analytic ρ hρ c s hs t).1
    have decay := edge.original_decay smooth scale (prices t).2.1 (nonneg t) (fine t)
      grow entered i z hz (observe t i z hz) k old
    have fit : buffer ≤ p.width :=
      mul_le_of_le_one_right p.width_pos.le
        (Real.rpow_le_one p.positive.le p.small.le (blocks.block r).ε_pos.le)
    have width : 0 ≤ buffer :=
      mul_nonneg p.width_pos.le (Real.rpow_nonneg p.positive.le _)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ width fit k) (norm_nonneg _)).trans decay
  rcases index with same | ⟨next,tensor,placement⟩
  · exact (old (same ▸ hk)).elim
  let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  have both := (physicalExitMeasurements_pass_iff atlas (ag.observationSet c s)
    (fun a ↦ (atlas.regular a).2.1) (fun a ↦ (atlas.regular a).2.2)
    (blocks.block (t+1)).grade g Fstar p.position smooth p.smooth σ
    p.amplitude p.width p.positive).mp ⟨tensor,placement⟩
  have upper : k ≤ (blocks.block (t+1)).grade := next ▸ hk
  have actual : p.width^k *
      ‖iteratedFDeriv ℝ k (chartTensorField (ag.nativeCharts c s i) T.val) z‖ ≤ 1 :=
    both.1 i z hz k upper
  have higher : Checks.outputGrade (blockExponent t) < k := by
    rw [← (prices t).1]
    exact Nat.lt_of_not_ge old
  have gain : (p.amplitude^(blocks.block r).ε)^k ≤ p.amplitude^(1/26:ℝ) := by
    rw [(prices r).2.1,next]
    exact (added_row_power p.positive p.small higher).trans
      (Real.rpow_le_rpow_of_exponent_ge p.positive p.small.le (by norm_num))
  dsimp only [buffer]
  rw [mul_pow,mul_comm (p.width^k),mul_assoc]
  exact (mul_le_of_le_one_right (pow_nonneg (Real.rpow_nonneg p.positive.le _) k) actual).trans gain

#print axioms recorded_width_power
#print axioms recorded_raw_buffer

end CriticalEmbedding.Convergence
end
