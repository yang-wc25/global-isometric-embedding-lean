import CriticalEmbedding.Feedback.RecordedRawBuffer
import CriticalEmbedding.Feedback.RecordedExitOrders
import CriticalEmbedding.Feedback.RecordedPositionJets
import CriticalEmbedding.Feedback.RecordedExitJets

/-!
# Uniform smallness of all admitted position rows on the actual buffer

The first and second grade orders are summed along the true weighted
velocity history. Higher orders only have their measured placement
bound. Each such order gains four powers of the initial amplitude
when read on the smaller smoothing buffer.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Smoothing Installation Correction.Phase1

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]
  {ag : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
  {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {blocks : PhysicalTransferBlocks ag}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {σ ρ : ℝ} {hρ : 0 < ρ} {β analytic : ℕ → ℝ} {r : ℕ}

  {comparison velocity : ℕ → ℝ≥0}
  {h : ℝ} {hp : 0 < h} {small : h < 1}
  {p : PhysicalIterationState (n:=n) (M:=M)}
  {record : ℕ → PhysicalIterationState (n:=n) (M:=M) →
    PhysicalIterationState (n:=n) (M:=M) → Prop}

private theorem raised_order_small {a : ℝ} {k : ℕ}
    (positive : 0 < a) (initial : 0 < h) (tiny : h < 1)
    (clock : a^(blockExponent r) ≤ h^(blockExponent 0))
    (high : Checks.outputGrade (blockExponent 1) < k) :
    (a^(blockExponent r/2048))^k ≤ h^(4:ℝ) := by
  have low : blockExponent 1 ≤ blockExponent 0 := by
    rw [blockExponent_zero]
    exact blockExponent_le 1
  have price := (physicalOutputGrade_price 1).trans
    (mul_le_mul low (Nat.cast_le.mpr high.le) (Nat.cast_nonneg _) (blockExponent_pos 0).le)
  have reduced : (a^(blockExponent r/2048))^k = (a^(blockExponent r))^((k:ℝ)/2048) := by
    rw [← Real.rpow_mul positive.le,
      show (a^(blockExponent r/2048))^k = a^((blockExponent r/2048)*(k:ℝ)) by
        rw [Real.rpow_mul positive.le,Real.rpow_natCast]]
    exact congrArg (fun v : ℝ ↦ a^v) (by ring)
  rw [reduced]
  refine (Real.rpow_le_rpow (Real.rpow_nonneg positive.le _) clock
    (div_nonneg (Nat.cast_nonneg k) (by norm_num : (0:ℝ) ≤ 2048))).trans ?_
  rw [← Real.rpow_mul initial.le]
  exact Real.rpow_le_rpow_of_exponent_ge initial tiny.le (by linarith only [price])

/-- No uniform absolute stage bound appears here. Only orders within
the current measured grade may be read. -/
theorem recorded_position_buffer
    (trace : (finiteExitSystem ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks analytic ρ hρ) ρ).Reached record
        (PhysicalIterationState.first h hp small) r p)
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fstar)
    (nonneg : ∀ t, 0 ≤ β t) (fine : ∀ t, 2*β t ≤ blockExponent t/4096)
    (i : idx) (z : CriticalEmbedding.E n) (hz : z ∈ ag.observationSet c s i)
    (k : ℕ) (order : k ≤ (blocks.block r).grade) :
    (p.width*p.amplitude^(blocks.block r).ε)^k *
      ‖iteratedFDeriv ℝ (3+k) (p.position ∘ (ag.nativeCharts c s i).symm) z‖ ≤
        max (h^(1/16:ℝ)*(ρ/4)) (h^(4:ℝ)) := by
  by_cases original : k ≤ (blocks.block 1).grade
  · have bound := recorded_weighted_position trace (fun j ↦ (prices j).1)
      nonneg fine i z hz k original
    have fit : p.width*p.amplitude^(blocks.block r).ε ≤ p.width :=
      mul_le_of_le_one_right p.width_pos.le
        (Real.rpow_le_one p.positive.le p.small.le (blocks.block r).ε_pos.le)
    have nn : 0 ≤ p.width*p.amplitude^(blocks.block r).ε :=
      mul_nonneg p.width_pos.le (Real.rpow_nonneg p.positive.le _)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nn fit k) (norm_nonneg _)).trans
      (bound.le.trans (le_max_left _ _))
  have higher : Checks.outputGrade (blockExponent 1) < k := by
    rw [← (prices 1).1]
    exact Nat.lt_of_not_ge original
  have active : 1 ≤ k := by omega
  have actual := recorded_observed_position prices smooth nonneg fine trace i z hz k active order
  have gain : (p.amplitude^(blocks.block r).ε)^k ≤ h^(4:ℝ) := by
    rw [(prices r).2.1]
    exact raised_order_small p.positive hp small (recorded_width_power trace) higher
  rw [mul_pow,mul_comm (p.width^k),mul_assoc]
  exact (mul_le_of_le_one_right (pow_nonneg (Real.rpow_nonneg p.positive.le _) k) actual).trans
    (gain.trans (le_max_right _ _))

/-- The cutoff is on the original physical chart. These are all the
actual derivatives of the displacement, with the first three derivatives
unweighted. -/
theorem recorded_position_chart
    (trace : (finiteExitSystem ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks analytic ρ hρ) ρ).Reached record
        (PhysicalIterationState.first h hp small) r p)
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fstar)
    (nonneg : ∀ t, 0 ≤ β t) (fine : ∀ t, 2*β t ≤ blockExponent t/4096)
    (i : idx) (z : CriticalEmbedding.E n) (hz : z ∈ ag.observationSet c s i)
    (k : ℕ) (order : k ≤ (blocks.block r).grade+3) :
    (p.width*p.amplitude^(blocks.block r).ε)^(k-3) *
      ‖iteratedFDeriv ℝ k (p.position ∘ (ag.nativeCharts c s i).symm) z‖ ≤
        max (h^(1/16:ℝ)*(ρ/4)) (h^(4:ℝ)) := by
  rcases le_or_gt k 3 with low | high
  · rw [Nat.sub_eq_zero_of_le low,pow_zero,one_mul]
    exact (recorded_position_jets trace (fun j ↦ (prices j).1) fine i z hz k
      (by omega)).le.trans (le_max_left _ _)
  have bound := recorded_position_buffer trace prices smooth nonneg fine i z hz
    (k-3) (by omega)
  rwa [show 3+(k-3) = k by omega] at bound

/-- The actual drift of the installed map in native reference units,
with the physical scale cancelled and the true slope still present. -/
theorem recorded_native_reference_drift
    {μ : ℝ} (positive : 0 < μ)
    (trace : (finiteExitSystem ag c s hs blocks.block g Fstar ((s:ℝ)*μ) β
      (finiteExitCap ag blocks analytic ρ hρ) ρ).Reached record
        (PhysicalIterationState.first h hp small) r p)
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fstar)
    (nonneg : ∀ t, 0 ≤ β t) (fine : ∀ t, 2*β t ≤ blockExponent t/4096)
    (i : idx) (z : CriticalEmbedding.E n) (hz : z ∈ ag.observationSet c s i)
    (k : ℕ) (order : k ≤ (blocks.block r).grade+3) :
    let current := installedPosition Fstar p.position ((s:ℝ)*μ)
    (p.width*p.amplitude^(blocks.block r).ε)^(k-3) *
      ‖iteratedFDeriv ℝ k (nativeReferenceMap ag c s current i) z -
        iteratedFDeriv ℝ k (nativeReferenceMap ag c s Fstar i) z‖ ≤
      μ * max (h^(1/16:ℝ)*(ρ/4)) (h^(4:ℝ)) := by
  intro current
  let e := ag.nativeCharts c s i
  have same : nativeReferenceMap ag c s current i =
      nativeReferenceMap ag c s Fstar i + μ • (p.position ∘ e.symm) := by
    funext x
    change (s:ℝ)⁻¹ • (Fstar (e.symm x) + ((s:ℝ)*μ) • p.position (e.symm x)) =
      (s:ℝ)⁻¹ • Fstar (e.symm x) + μ • p.position (e.symm x)
    rw [smul_add,smul_smul,← mul_assoc,inv_mul_cancel₀ s.property.ne',one_mul]
  have seen : z ∈ e.target := nativeOuterCutoff_support_in_chart (ag.supportCutoff i) (c i) s hz
  have chart := contMDiffOn_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (ag.smoothChart i) (c i) s)
  have left := nativeReferenceMap_smooth ag c s Fstar smooth i z hz
  have reg : ContDiffAt ℝ k (p.position ∘ e.symm) z :=
    ((p.smooth.comp_contMDiffOn chart).contDiffOn.contDiffAt (e.open_target.mem_nhds seen)).of_le
      (by simp)
  have sectionReg : ContDiffAt ℝ k (μ • (p.position ∘ e.symm)) z := reg.const_smul μ
  have scale : ‖μ • iteratedFDeriv ℝ k (p.position ∘ e.symm) z‖ =
      μ * ‖iteratedFDeriv ℝ k (p.position ∘ e.symm) z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos positive]
  rw [same,iteratedFDeriv_add_apply (left.of_le (by simp)) sectionReg,add_sub_cancel_left,
    iteratedFDeriv_const_smul_apply reg,scale,mul_left_comm _ μ]
  exact mul_le_mul_of_nonneg_left
    (recorded_position_chart trace prices smooth nonneg fine i z hz k order) positive.le

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) recordedPositionFormSeminorm {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] : SeminormedAddCommGroup (ChartForm U) :=
  inferInstanceAs (SeminormedAddCommGroup (U →L[ℝ] (U →L[ℝ] ℝ)))

local instance (priority := 2300) recordedPositionFormGroup (d : ℕ) :
    NormedAddCommGroup (ChartForm (E d)) :=
  inferInstanceAs (NormedAddCommGroup (E d →L[ℝ] E d →L[ℝ] ℝ))
local instance (priority := 2300) recordedPositionFormSpace (d : ℕ) :
    NormedSpace ℝ (ChartForm (E d)) :=
  inferInstanceAs (NormedSpace ℝ (E d →L[ℝ] E d →L[ℝ] ℝ))

/-- True jets of the original, unnormalized residual and physical
motion. Neither bound asks for a test at a grade above the current
one. Repetitions are included alongside actual advances. -/
theorem recorded_original_buffer
    {μ : ℝ} (positive : 0 < μ)
    (trace : (finiteExitSystem ag c s hs blocks.block g Fstar ((s:ℝ)*μ) β
      (finiteExitCap ag blocks analytic ρ hρ) ρ).Reached record
        (PhysicalIterationState.first h hp small) r p)
    (advanced : 0 < r)
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fstar)
    (nonneg : ∀ t, 0 ≤ β t) (fine : ∀ t, 2*β t ≤ blockExponent t/4096)
    (observe : ∀ t i z, z ∈ ag.observationSet c s i →
      ExitObservation (TransferAtlas.ofBufferedScalarAtlas ag c s hs) (blocks.block t)
        (blocks.block (t+1)).grade (ag.nativeCharts c s i) z) :
    let H := installedPosition Fstar p.position ((s:ℝ)*μ)
    let b := p.width*p.amplitude^(blocks.block r).ε
    let drift := max (h^(1/16:ℝ)*(ρ/4)) (h^(4:ℝ))
    ∀ a, ∀ y ∈ tsupport (ag.cutoff a),
      (∀ k ≤ (blocks.block r).grade, ((s:ℝ)*b)^k *
        ‖iteratedFDeriv ℝ k (chartTensorField (ag.chart a) (originalResidual g H)) y‖ ≤
          μ^2 * p.amplitude^(27/26:ℝ)) ∧
      ∀ k ≤ (blocks.block r).grade,
        (s:ℝ)^3 * ((s:ℝ)*b)^k *
          ‖iteratedFDeriv ℝ (3+k) (p.position ∘ (ag.chart a).symm) y‖ ≤ drift ∧
        (s:ℝ)^3 * ((s:ℝ)*b)^k *
          ‖iteratedFDeriv ℝ (3+k) ((H-Fstar) ∘ (ag.chart a).symm) y‖ ≤ ((s:ℝ)*μ)*drift := by
  intro H b drift
  have full := original_rows_of_native_bounds (ag:=ag) (c:=c) (g:=g) (p:=p) (s:=s)
    (m:=(blocks.block r).grade) smooth positive hs b (p.amplitude^(1/26:ℝ)) drift 0
    (fun i z hz k hk ↦ recorded_raw_buffer trace advanced prices smooth
      (mul_pos s.2 positive).ne' nonneg fine observe i z hz k hk)
    (fun i z hz k _ hk ↦ recorded_position_buffer trace prices smooth nonneg fine i z hz k hk)
  intro a y seen
  refine ⟨?_,fun k hk ↦ (full a y seen).2 k (Nat.zero_le k) hk⟩
  intro k hk
  rw [show (27/26:ℝ) = 1/26+1 by norm_num,Real.rpow_add p.positive,Real.rpow_one]
  exact (full a y seen).1 k hk

#print axioms recorded_original_buffer
#print axioms recorded_position_buffer
#print axioms recorded_position_chart
#print axioms recorded_native_reference_drift

end CriticalEmbedding.Convergence
end
