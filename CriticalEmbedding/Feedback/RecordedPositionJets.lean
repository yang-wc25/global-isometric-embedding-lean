import CriticalEmbedding.Feedback.RecordedPositionBudget

/-!
# Uniform physical chart displacement on the entire recorded history

All first 128 derivative orders fit inside the inherited output grades.
Their common power gain survives every repeated step and every advance.
The resulting low bound concerns the installed chart atlas itself.
-/

noncomputable section
open Set Manifold Bundle Filter Topology GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff NNReal

namespace CriticalEmbedding.Endpoint
open Convergence Convergence.Smoothing Installation Correction.Phase1

private theorem physical_order_room (i : ℕ) :
    128 ≤ Checks.outputGrade (blockExponent (i+1)) := by
  have pos := blockExponent_pos (i+1)
  have price := physicalOutputGrade_price (i+1)
  have high : (128:ℝ) ≤ (Checks.outputGrade (blockExponent (i+1)):ℝ) := by
    apply (mul_le_mul_iff_right₀ pos).mp
    linarith only [price,blockExponent_le (i+1)]
  exact_mod_cast high

private theorem physical_chart_power {i k : ℕ} {a β C V : ℝ}
    (pos : 0 < a) (small : a < 1) (hC : 0 ≤ C) (fine : 2*β ≤ blockExponent i/4096)
    (order : k ≤ 127)
    (paid : (a^(blockExponent i+2*β))^k * V ≤ C*a^(2/5:ℝ)) :
    V ≤ C*a^((1/3:ℝ)+1/16) := by
  let b := blockExponent i+2*β
  have low : b*(k:ℝ) ≤ ((1/32768:ℝ)+(1/32768)/4096)*127 := by
    have rate : b ≤ (1/32768:ℝ)+(1/32768)/4096 := by
      dsimp only [b]
      linarith only [fine,blockExponent_le i]
    exact (mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg k)).trans
      (mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ 127 by exact_mod_cast order) (by norm_num))
  have width : 0 < (a^b)^k := pow_pos (Real.rpow_pos_of_pos pos _) _
  have reduced : V ≤ C*a^(2/5:ℝ)/(a^b)^k :=
    (le_div_iff₀ width).mpr ((mul_comm _ _).trans_le paid)
  refine reduced.trans ?_
  rw [show C*a^(2/5:ℝ)/(a^b)^k = C*a^((2/5:ℝ)-b*k) by
    rw [Real.rpow_sub pos,Real.rpow_mul pos.le,Real.rpow_natCast,mul_div_assoc]]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge pos small.le (by linarith only [low])) hC

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]
  {ag : BufferedScalarAtlas idx n M} {c : idx → CriticalEmbedding.E n}
  {s : {v : ℝ // 0 < v}} {hs : (s:ℝ) ≤ 1} {blocks : PhysicalTransferBlocks ag}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {σ ρ : ℝ} {hρ : 0 < ρ} {β analytic : ℕ → ℝ} {r : ℕ}

local notation "State" => PhysicalIterationState (n:=n) (M:=M)

/-- The correction estimates in the actual transfer charts control the
entire low array and a larger fixed range at the same rate. -/
theorem recorded_move_jet
    {u v : PhysicalIterationState (n:=n) (M:=M)} {cap : ℕ → ℝ}
    (step : PhysicalFiniteStep ag c s hs blocks.block g Fstar σ β cap ρ r u v)
    (grade : (blocks.block (r+1)).grade = Checks.outputGrade (blockExponent (r+1)))
    (fine : 2*β r ≤ blockExponent r/4096)
    (i : idx) (z : CriticalEmbedding.E n) (hz : z ∈ ag.observationSet c s i)
    (k : ℕ) (order : k ≤ 128) :
    ‖iteratedFDeriv ℝ k (PhysicalIterationState.move u v ∘ (ag.nativeCharts c s i).symm) z‖ ≤
      (blocks.block r).velocityPrice*u.amplitude^((1/3:ℝ)+1/16) := by
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero,Function.comp_apply]
    exact (step.value _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge u.positive u.small.le (by norm_num))
      (blocks.block r).velocityPrice.property)
  | succ k =>
    have high : k ≤ (blocks.block (r+1)).grade + 2 := by
      rw [grade]
      have := physical_order_room r
      omega
    have paid := (step.correction i z hz).2 k high
    rw [step.outgoing] at paid
    exact physical_chart_power u.positive u.small (blocks.block r).velocityPrice.property
      fine (by omega : k ≤ 127) paid

private theorem position_jet_change (u v : PhysicalIterationState (n:=n) (M:=M))
    (i : idx) (z : CriticalEmbedding.E n) (hz : z ∈ ag.observationSet c s i) (k : ℕ) :
    let e := ag.nativeCharts c s i
    ‖iteratedFDeriv ℝ k (v.position ∘ e.symm) z‖ ≤
      ‖iteratedFDeriv ℝ k (u.position ∘ e.symm) z‖ +
      ‖iteratedFDeriv ℝ k (PhysicalIterationState.move u v ∘ e.symm) z‖ := by
  intro e
  have domain : z ∈ e.target :=
    nativeOuterCutoff_support_in_chart (ag.supportCutoff i) (c i) s hz
  have chart := contMDiffOn_symm_of_mem_maximalAtlas
    (nativeChart_mem_maximalAtlas (ag.smoothChart i) (c i) s)
  have left := (u.smooth.comp_contMDiffOn chart).contDiffOn.contDiffAt
    (e.open_target.mem_nhds domain)
  have right := ((u.move_smooth v).comp_contMDiffOn chart).contDiffOn.contDiffAt
    (e.open_target.mem_nhds domain)
  have same : v.position ∘ e.symm =
      u.position ∘ e.symm + PhysicalIterationState.move u v ∘ e.symm := by
    funext y
    exact congrFun (u.install v) (e.symm y)
  rw [same,iteratedFDeriv_add_apply (left.of_le (by simp)) (right.of_le (by simp))]
  exact norm_add_le _ _

variable {p : PhysicalIterationState (n:=n) (M:=M)} {h : ℝ} {hp : 0 < h} {small : h < 1}

/-- At the original observation point in every chart, one gain holds for
all orders through 128 and for every possible length of the prefix. -/
theorem recorded_position_jets
    {record : ℕ → PhysicalIterationState (n:=n) (M:=M) →
      PhysicalIterationState (n:=n) (M:=M) → Prop}
    (trace : (finiteExitSystem ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks analytic ρ hρ) ρ).Reached record
        (PhysicalIterationState.first h hp small) r p)
    (grades : ∀ j, (blocks.block j).grade = Checks.outputGrade (blockExponent j))
    (fine : ∀ j, 2*β j ≤ blockExponent j/4096)
    (i : idx) (z : CriticalEmbedding.E n) (hz : z ∈ ag.observationSet c s i)
    (k : ℕ) (order : k ≤ 128) :
    ‖iteratedFDeriv ℝ k (p.position ∘ (ag.nativeCharts c s i).symm) z‖ <
      h^(1/16:ℝ)*(ρ/4) := by
  let e := ag.nativeCharts c s i
  let Q := fun w : State ↦ ‖iteratedFDeriv ℝ k (w.position ∘ e.symm) z‖
  have init : Q (PhysicalIterationState.first h hp small) = 0 := by
    change ‖iteratedFDeriv ℝ k
      (fun _ : CriticalEmbedding.E n ↦ (0 : CriticalEmbedding.E (criticalDim n))) z‖ = 0
    cases k with
    | zero => rw [norm_iteratedFDeriv_zero,norm_zero]
    | succ l => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l),Pi.zero_apply,norm_zero]
  refine recorded_prefix_budget trace Q init.le (show (0:ℝ) ≤ 1/16 by norm_num) ?_
  intro j u v edge
  exact (position_jet_change (ag:=ag) (c:=c) (s:=s) u v i z hz k).trans (add_le_add le_rfl
    (recorded_move_jet edge (grades (j+1)) (fine j) i z hz k order))

/-- Weighting by the true incoming width extends the estimate to every
index funded since stage zero. The exponent loss is only two widths,
independently of how many times the index has been carried forward. -/
theorem recorded_weighted_position
    {record : ℕ → PhysicalIterationState (n:=n) (M:=M) →
      PhysicalIterationState (n:=n) (M:=M) → Prop}
    (trace : (finiteExitSystem ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks analytic ρ hρ) ρ).Reached record
        (PhysicalIterationState.first h hp small) r p)
    (grades : ∀ j, (blocks.block j).grade = Checks.outputGrade (blockExponent j))
    (nonneg : ∀ j, 0 ≤ β j) (fine : ∀ j, 2*β j ≤ blockExponent j/4096)
    (i : idx) (z : CriticalEmbedding.E n) (hz : z ∈ ag.observationSet c s i)
    (k : ℕ) (order : k ≤ (blocks.block 1).grade) :
    p.width^k * ‖iteratedFDeriv ℝ (3+k) (p.position ∘ (ag.nativeCharts c s i).symm) z‖ <
      h^(1/16:ℝ)*(ρ/4) := by
  let e := ag.nativeCharts c s i
  let size := fun f : M → CriticalEmbedding.E (criticalDim n) ↦
    ‖iteratedFDeriv ℝ (3+k) (f ∘ e.symm) z‖
  let Q := fun w : State ↦ w.width^k * size w.position
  have init : Q (PhysicalIterationState.first h hp small) = 0 := by
    change (PhysicalIterationState.first (n:=n) (M:=M) h hp small).width^k *
      ‖iteratedFDeriv ℝ (3+k) (fun _ : CriticalEmbedding.E n ↦
        (0 : CriticalEmbedding.E (criticalDim n))) z‖ = 0
    rw [iteratedFDeriv_const_of_ne (by omega : 3+k ≠ 0),Pi.zero_apply,norm_zero,mul_zero]
  have allGrades : Monotone (fun j ↦ (blocks.block j).grade) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [grades j,grades (j+1)]
    exact physicalOutputGrade_mono j
  refine recorded_prefix_budget trace Q init.le (show (0:ℝ) ≤ 1/16 by norm_num) ?_
  intro j u v edge
  have inherited := edge.input.2
  have narrow : v.width ≤ u.width := by
    rw [edge.outgoing,PhysicalIterationState.width]
    exact Real.rpow_le_rpow_of_exponent_ge u.positive u.small.le
      (by linarith only [inherited,nonneg j,blockExponent_pos j])
  have room : k ≤ (blocks.block (j+1)).grade :=
    order.trans (allGrades (by omega : 1 ≤ j+1))
  let U := PhysicalIterationState.move u v
  have measured : v.width^(k+2) * size U ≤
      (blocks.block j).velocityPrice*u.amplitude^(2/5:ℝ) := by
    have paid := (edge.correction i z hz).2 (k+2) (Nat.add_le_add_right room 2)
    rw [show k+2+1 = 3+k by omega] at paid
    exact paid
  have reduced : (u.amplitude^(blockExponent j+2*β j))^2 * (v.width^k * size U) ≤
      (blocks.block j).velocityPrice*u.amplitude^(2/5:ℝ) := by
    rw [← edge.outgoing,← mul_assoc,← pow_add,Nat.add_comm 2 k]
    exact measured
  have recent := physical_chart_power u.positive u.small (blocks.block j).velocityPrice.property
    (fine j) (by norm_num : 2 ≤ 127) reduced
  have triangle : size v.position ≤ size u.position + size U :=
    position_jet_change (ag:=ag) (c:=c) (s:=s) u v i z hz (3+k)
  have paid := mul_le_mul_of_nonneg_left triangle (pow_nonneg v.width_pos.le k)
  rw [mul_add] at paid
  exact paid.trans (add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.width_pos.le narrow k)
      (show 0 ≤ size u.position from norm_nonneg _)) recent)

/-- The low threshold follows from the recorded history, including
destinations just admitted to the next stage. -/
theorem recorded_low_gain
    {record : ℕ → PhysicalIterationState (n:=n) (M:=M) →
      PhysicalIterationState (n:=n) (M:=M) → Prop}
    (trace : (finiteExitSystem ag c s hs blocks.block g Fstar σ β
      (finiteExitCap ag blocks analytic ρ hρ) ρ).Reached record
        (PhysicalIterationState.first h hp small) r p)
    (grades : ∀ j, (blocks.block j).grade = Checks.outputGrade (blockExponent j))
    (fine : ∀ j, 2*β j ≤ blockExponent j/4096) :
    ‖p.low ag c s‖ ≤ h^(1/16:ℝ)*(ρ/4) ∧ ‖p.low ag c s‖ < ρ := by
  have bound : ‖p.low ag c s‖ ≤ h^(1/16:ℝ)*(ρ/4) := by
    apply (ag.lowPosition_norm_le_iff c s p.position p.smooth
      (mul_nonneg (Real.rpow_nonneg hp.le _) (div_nonneg hρ.le (by norm_num)))).mpr
    intro i k hk z hz
    exact (recorded_position_jets trace grades fine i z hz k (by omega)).le
  have one : h^(1/16:ℝ) ≤ 1 := Real.rpow_le_one hp.le small.le (by norm_num)
  exact ⟨bound,(bound.trans (mul_le_of_le_one_left (by positivity) one)).trans_lt
    (by linarith only [hρ])⟩

#print axioms recorded_move_jet
#print axioms recorded_position_jets
#print axioms recorded_weighted_position
#print axioms recorded_low_gain

end CriticalEmbedding.Endpoint
end
