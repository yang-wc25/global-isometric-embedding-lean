import CriticalEmbedding.Convergence.PhysicalRunMetricSeries
import CriticalEmbedding.Convergence.PhysicalGuardedEndpoint
import CriticalEmbedding.Convergence.PhysicalForcingSourceJets
import CriticalEmbedding.Endpoint.FiniteExitAssembly
import CriticalEmbedding.Endpoint.FiniteInstallationAssembly
import CriticalEmbedding.Endpoint.InstalledHeight
import CriticalEmbedding.Reference.CriticalSeed
import CriticalEmbedding.Reference.C1Realization
import GlobalEmbedding.Offline.ChartSeriesLimit

/-! All-order convergence and remaining height margins on a specified
physical run. The tail starts at the named attained operation, including
any remaining operations in its current block. -/

noncomputable section
open Manifold IsManifold Bundle Set Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators Topology NNReal ENNReal Manifold

namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

/-- The remaining charge after the first `N` operations. -/
def physicalRunTail (t : ℕ → ℝ) (N : ℕ) : ℝ := ∑' j, t (j+N)

private theorem tsum_truncated_cost (f : ℕ → ℝ) (hf : Summable f) (hn : ∀ j, 0 ≤ f j) (N : ℕ) :
    (∑' j, if N ≤ j then f j else 0) = physicalRunTail f N := by
  let g := fun j ↦ if N ≤ j then f j else 0
  have h0 (j : ℕ) : 0 ≤ g j := by dsimp [g]; split <;> simp [hn]
  have hle (j : ℕ) : g j ≤ f j := by dsimp [g]; split <;> simp [hn]
  have hg := hf.of_nonneg_of_le h0 hle
  change (∑' j, g j) = _
  rw [← hg.sum_add_tsum_nat_add N]
  have vanish : ∑ j ∈ Finset.range N, g j = 0 := Finset.sum_eq_zero fun j hj ↦
    if_neg (not_le.mpr (Finset.mem_range.mp hj))
  rw [vanish, zero_add]
  exact tsum_congr fun j ↦ if_pos (by omega : N ≤ j+N)

/-- The unspent part of the current finite block and all subsequent
blocks fit inside the dyadic suffix starting at the current block. -/
theorem physicalRunTail_le_dyadic (entry : ℕ → ℕ) (strict : StrictMono entry) (hz : entry 0 = 0)
    (t : ℕ → ℝ) (ht : 0 ≤ t) (hs : Summable t) {ρ : ℝ} (hρ : 0 < ρ)
    (blocks : ∀ r, ∑ j ∈ Finset.Ico (entry r) (entry (r+1)), t j ≤ movementQuota ρ r) (N : ℕ) :
    physicalRunTail t N ≤ (1/2 : ℝ)^(stageIndex entry N) * (ρ/4) := by
  let R := stageIndex entry N
  let f (j : ℕ) := if N ≤ j then t j else 0
  let q (r : ℕ) := if R ≤ r then movementQuota ρ r else 0
  have qp (r : ℕ) : 0 ≤ movementQuota ρ r := by unfold movementQuota; positivity
  have fp (j : ℕ) : 0 ≤ f j := by
    dsimp only [f]
    split
    · exact ht j
    · exact le_rfl
  have q0 (j : ℕ) : 0 ≤ q j := by dsimp [q]; split <;> simp [qp]
  have qle (j : ℕ) : q j ≤ movementQuota ρ j := by dsimp [q]; split <;> simp [qp]
  have hq := (hasSum_movementQuota ρ).summable.of_nonneg_of_le q0 qle
  have book (r : ℕ) : ∑ j ∈ Finset.Ico (entry r) (entry (r+1)), f j ≤ q r := by
    by_cases hr : R ≤ r
    · rw [show q r = movementQuota ρ r from if_pos hr]
      refine le_trans ?_ (blocks r)
      apply Finset.sum_le_sum
      intro j _
      dsimp only [f]
      split
      · exact le_rfl
      · exact ht j
    · rw [show q r = 0 from if_neg hr]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro j hj
      have hstop : entry (r+1) ≤ entry R := strict.monotone (by omega)
      have hbefore : j < N := (Finset.mem_Ico.mp hj).2.trans_le
        (hstop.trans (stageIndex_entered entry hz N))
      exact if_neg (not_le.mpr hbefore)
  have bound := (Endpoint.tsum_le_of_finite_block_quotas f q
    (fun r ↦ Finset.Ico (entry r) (entry (r+1))) fp hq
    (Endpoint.scheduled_block_cover entry strict hz) book).2
  have split (j : ℕ) : movementQuota ρ (j+R) = (1/2 : ℝ)^R * movementQuota ρ j := by
    unfold movementQuota
    rw [pow_add]
    ring
  have sumQ : (∑' j, q j) = (1/2 : ℝ)^R * (ρ/4) := by
    rw [tsum_truncated_cost (movementQuota ρ) (hasSum_movementQuota ρ).summable qp R]
    unfold physicalRunTail
    simp only [split, (hasSum_movementQuota ρ).summable.tsum_mul_left, (hasSum_movementQuota ρ).tsum_eq]
  exact (tsum_truncated_cost t hs ht N) ▸ (bound.trans_eq sumQ)

section Chart
variable {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- All derivative orders on this one open neighborhood concern the same
pointwise sum and the same actual map at every finite operation index. -/
def PhysicalChartPrefixConvergence (O : Set Z) (F U : ℕ → Z → V) (t : ℕ → ℝ) : Prop :=
    let P := fun z ↦ F 0 z + ∑' j, U j z
    ContDiffOn ℝ ∞ P O ∧ ∀ k,
      (∀ z ∈ O, Summable (fun j ↦ ‖iteratedFDerivWithin ℝ k (U j) O z‖)) ∧
      TendstoUniformlyOn (fun N z ↦ ∑ j ∈ Finset.range N, ‖iteratedFDerivWithin ℝ k (U j) O z‖)
        (fun z ↦ ∑' j, ‖iteratedFDerivWithin ℝ k (U j) O z‖) atTop O ∧
      (∀ z ∈ O, iteratedFDerivWithin ℝ k P O z =
        iteratedFDerivWithin ℝ k (F 0) O z + ∑' j, iteratedFDerivWithin ℝ k (U j) O z) ∧
      TendstoUniformlyOn (fun N ↦ iteratedFDerivWithin ℝ k (F N) O) (iteratedFDerivWithin ℝ k P O) atTop O ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ J, ∀ N ≥ J, ∀ z ∈ O,
        ‖iteratedFDerivWithin ℝ k P O z - iteratedFDerivWithin ℝ k (F N) O z‖ ≤ C*physicalRunTail t N

/-- A fixed initial map may be added to the same smooth displacement
series. The order-dependent waiting time is only needed for the
quantitative remainder. The series of norms also converges uniformly. -/
theorem physical_chart_prefix_series {O : Set Z} (hO : IsOpen O)
    (F U : ℕ → Z → V) (step : ∀ j z, F (j+1) z = F j z + U j z)
    (first : ContDiffOn ℝ ∞ (F 0) O) (reg : ∀ j, ContDiffOn ℝ ∞ (U j) O)
    (t : ℕ → ℝ) (ht : 0 ≤ t) (hs : Summable t)
    (est : ∀ k, ∃ C : ℝ, ∃ J : ℕ, ∀ j ≥ J, ∀ z ∈ O, ‖iteratedFDerivWithin ℝ k (U j) O z‖ ≤ C*t j) :
    PhysicalChartPrefixConvergence O F U t := by
  let P := fun z ↦ F 0 z + ∑' j, U j z
  obtain ⟨smooth, identity, _⟩ := smooth_series_on_of_eventual_scaled_bound hO U t reg hs est
  refine ⟨first.add smooth, ?_⟩
  intro k
  let derivativeTerm := fun j ↦ iteratedFDerivWithin ℝ k (U j) O
  obtain ⟨C,J,late⟩ := est k
  let K := max 0 C
  have bound (j : ℕ) (hj : J ≤ j) (z : Z) (hz : z ∈ O) : ‖derivativeTerm j z‖ ≤ K*t j :=
    (late j hj z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (ht j))
  have normBound : ∀ᶠ j in atTop, ∀ z ∈ O, ‖‖derivativeTerm j z‖‖ ≤ K*t j :=
    eventually_atTop.mpr ⟨J, fun j hj z hz ↦ by simpa only [norm_norm] using bound j hj z hz⟩
  have absSum (z : Z) (hz : z ∈ O) : Summable (fun j ↦ ‖derivativeTerm j z‖) :=
    Summable.of_norm_bounded_eventually_nat (hs.mul_left K) (normBound.mono fun j hj ↦ hj z hz)
  have final (z : Z) (hz : z ∈ O) : iteratedFDerivWithin ℝ k P O z =
      iteratedFDerivWithin ℝ k (F 0) O z + ∑' j, derivativeTerm j z := by
    rw [show P = F 0 + (fun y ↦ ∑' j, U j y) from rfl,
      iteratedFDerivWithin_add_apply ((first z hz).of_le (by simp)) ((smooth z hz).of_le (by simp)) hO.uniqueDiffOn hz,
      identity k z hz]
  have partialJet (N : ℕ) (z : Z) (hz : z ∈ O) : iteratedFDerivWithin ℝ k (F N) O z =
      iteratedFDerivWithin ℝ k (F 0) O z + ∑ j ∈ Finset.range N, derivativeTerm j z := by
    have hpartial : ContDiffWithinAt ℝ k (fun y ↦ ∑ j ∈ Finset.range N, U j y) O z :=
      ContDiffWithinAt.sum (s := Finset.range N) (f := U) (fun j _ ↦ (reg j z hz).of_le (by simp))
    have repr : F N = F 0 + (fun y ↦ ∑ j ∈ Finset.range N, U j y) :=
      Endpoint.actualIterate_eq_partialSum F U step N
    rw [repr, iteratedFDerivWithin_add_apply ((first z hz).of_le (by simp)) hpartial hO.uniqueDiffOn hz,
      iteratedFDerivWithin_fun_sum_apply hO.uniqueDiffOn hz (fun j _ ↦ (reg j z hz).of_le (by simp))]
  have jetUniform : TendstoUniformlyOn (fun N z ↦ ∑ j ∈ Finset.range N, derivativeTerm j z)
      (fun z ↦ ∑' j, derivativeTerm j z) atTop O :=
    tendstoUniformlyOn_tsum_nat_eventually (hs.mul_left K) (eventually_atTop.mpr ⟨J, bound⟩)
  refine ⟨absSum, tendstoUniformlyOn_tsum_nat_eventually (hs.mul_left K) normBound, final, ?_, K,
    le_max_left _ _, J, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff] at jetUniform ⊢
    intro ε hε
    filter_upwards [jetUniform ε hε] with N hn
    intro z hz
    change dist (iteratedFDerivWithin ℝ k P O z) (iteratedFDerivWithin ℝ k (F N) O z) < ε
    rw [final z hz, partialJet N z hz]
    simpa only [dist_eq_norm, add_sub_add_left_eq_sub] using hn z hz
  · intro N hN z hz
    have split := (absSum z hz).of_norm.sum_add_tsum_nat_add N
    have diff : iteratedFDerivWithin ℝ k P O z - iteratedFDerivWithin ℝ k (F N) O z =
        ∑' l, derivativeTerm (l+N) z := by rw [final z hz, partialJet N z hz, ← split]; abel
    rw [diff]
    have tails := (summable_nat_add_iff N).mpr (absSum z hz)
    have big := (summable_nat_add_iff N).mpr hs
    exact (norm_tsum_le_tsum_norm tails).trans
      ((tails.tsum_le_tsum (fun l ↦ bound (l+N) (by omega) z hz) (big.mul_left K)).trans_eq (big.tsum_mul_left K))

end Chart

private theorem norm_limit_sub_prefix {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    (f u : ℕ → V) (v : V) (step : ∀ j, f (j+1) = f j + u j) (limit : Tendsto f atTop (𝓝 v))
    (t : ℕ → ℝ) (hs : Summable t) (K : ℝ) (cost : ∀ j, ‖u j‖ ≤ K*t j) (N : ℕ) :
    ‖v - f N‖ ≤ K*physicalRunTail t N := by
  have hu : Summable u := (hs.mul_left K).of_norm_bounded cost
  have absSum : Summable (fun j ↦ ‖u j‖) := (hs.mul_left K).of_nonneg_of_le (fun j ↦ norm_nonneg _) cost
  have finiteSum (n : ℕ) : f n = f 0 + ∑ j ∈ Finset.range n, u j := by
    induction n with
    | zero => simp
    | succ n ih => rw [step, ih, Finset.sum_range_succ, add_assoc]
  have actual : v = f 0 + ∑' j, u j := tendsto_nhds_unique limit
    ((hu.hasSum.tendsto_sum_nat.const_add (f 0)).congr' (Eventually.of_forall fun n ↦ (finiteSum n).symm))
  have diff : v - f N = ∑' l, u (l+N) := by
    rw [actual, finiteSum N, ← hu.sum_add_tsum_nat_add N]
    abel
  rw [diff]
  have tails := (summable_nat_add_iff N).mpr absSum
  have big := (summable_nat_add_iff N).mpr hs
  exact (norm_tsum_le_tsum_norm tails).trans ((tails.tsum_le_tsum (fun j ↦ cost (j+N))
    (big.mul_left K)).trans_eq (big.tsum_mul_left K))

/-- Retain the same quantitative margins at every actual prefix and at
the limiting projection. The tail inequalities measure the difference
from the specified prefix, with the unspent multiplier at its own index. -/
structure PhysicalRunHeightConvergence {M : Type*} [TopologicalSpace M] {a : ℕ}
    (H : ℕ → M → E a) (P : M → E a) (d : M → M → ℝ) (tail : ℕ → ℝ)
    (chord value budget cb db : ℝ) : Prop where
  prefixes : ∀ N, Reference.Draft.heightMargins (H N) d (cb-chord*budget) (db-2*(value*budget))
  limit : Reference.Draft.heightMargins P d (cb-chord*budget) (db-2*(value*budget))
  tailValue : ∀ N x, ‖P x - H N x‖ ≤ value*tail N
  tailChord : ∀ N x y, y ∈ connectedComponent x →
    ‖(P x-H N x) - (P y-H N y)‖ ≤ chord*tail N*d x y

private theorem physical_height_prefix_and_tail {M : Type*} [TopologicalSpace M] {a : ℕ}
    (H W : ℕ → M → E a) (P : M → E a) (step : ∀ j x, H (j+1) x = H j x + W j x)
    (limit : ∀ x, Tendsto (fun j ↦ H j x) atTop (𝓝 (P x)))
    (t : ℕ → ℝ) (ht : 0 ≤ t) (hs : Summable t) {budget : ℝ} (total : ∑' j, t j ≤ budget)
    (tail : ℕ → ℝ) (htail : ∀ N, physicalRunTail t N ≤ tail N)
    (d : M → M → ℝ) (hd : ∀ x y, 0 ≤ d x y) {chord value cb db : ℝ} (hc : 0 ≤ chord) (hv : 0 ≤ value)
    (ch : ∀ j x y, y ∈ connectedComponent x → ‖W j x - W j y‖ ≤ chord*t j*d x y)
    (val : ∀ j x, ‖W j x‖ ≤ value*t j) (initial : Reference.Draft.heightMargins (H 0) d cb db)
    (hr : chord*budget < cb) (hdist : 2*(value*budget) < db) :
    PhysicalRunHeightConvergence H P d tail chord value budget cb db := by
  have vp (N : ℕ) (x : M) : ‖P x - H N x‖ ≤ value*physicalRunTail t N :=
    norm_limit_sub_prefix (fun j ↦ H j x) (fun j ↦ W j x) (P x) (fun j ↦ step j x) (limit x)
      t hs value (fun j ↦ val j x) N
  have cp (N : ℕ) (x y : M) (hy : y ∈ connectedComponent x) :
      ‖(P x-H N x)-(P y-H N y)‖ ≤ chord*physicalRunTail t N*d x y := by
    have pairStep (j : ℕ) : H (j+1) x-H (j+1) y = (H j x-H j y) + (W j x-W j y) := by
      rw [step, step]; abel
    have paid (j : ℕ) : ‖W j x-W j y‖ ≤ (chord*d x y)*t j := by
      simpa only [mul_right_comm chord] using ch j x y hy
    have h := norm_limit_sub_prefix (fun j ↦ H j x-H j y) (fun j ↦ W j x-W j y)
      (P x-P y) pairStep ((limit x).sub (limit y)) t hs (chord*d x y) paid N
    rwa [show (P x - P y) - (H N x - H N y) = (P x - H N x) - (P y - H N y) by abel,
      mul_right_comm chord] at h
  have finiteCost (K : ℝ) (hK : 0 ≤ K) (N : ℕ) : ∑ j ∈ Finset.range N, K*t j ≤ K*budget := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((hs.sum_le_tsum _ (fun j _ ↦ ht j)).trans total) hK
  have lips := Endpoint.finiteHeightBudgets H (fun x y ↦ y ∈ connectedComponent x) d
    (fun j ↦ chord*t j) (fun j ↦ value*t j) (fun x y _ ↦ hd x y)
    (fun j x y hy ↦ by simpa only [step, add_sub_cancel_left] using ch j x y hy)
    (fun j x ↦ by simpa only [step, add_sub_cancel_left] using val j x) (finiteCost chord hc) (finiteCost value hv)
  have z : physicalRunTail t 0 ≤ budget := by simpa only [physicalRunTail, Nat.add_zero] using total
  refine ⟨fun N ↦ Endpoint.heightMargins_of_perturbation _ _ d initial hr hdist (lips.1 N) (lips.2 N),
    Endpoint.heightMargins_of_perturbation _ _ d initial hr hdist
      (fun x y hy ↦ (cp 0 x y hy).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z hc) (hd x y)))
      (fun x ↦ (vp 0 x).trans (mul_le_mul_of_nonneg_left z hv)), ?_, ?_⟩
  · intro N x
    exact (vp N x).trans (mul_le_mul_of_nonneg_left (htail N) hv)
  · intro N x y hy
    exact (cp N x y hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (htail N) hc) (hd x y))

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [Fintype «ι»] [CompactSpace M] [T2Space M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "State" => PhysicalIterationState (n := n) (M := M)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup physicalMetricFiberSeminorm
attribute [local instance 2400] physicalMetricFiberNorm physicalTangentDualContinuousAdd

private local instance (priority := 2450) runTangentGroup
    [bundle : RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    NormedAddCommGroup (TangentSpace IM x) :=
  (bundle.g.toCore x).toNormedAddCommGroupOfTopology
    (bundle.g.continuousAt x) (bundle.g.isVonNBounded x)

private local instance (priority := 2450) runTangentInner
    [bundle : RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    InnerProductSpace ℝ (TangentSpace IM x) :=
  .ofCoreOfTopology (bundle.g.toCore x) (bundle.g.continuousAt x) (bundle.g.isVonNBounded x)

private local instance (priority := 2450) runTangentENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) : ENorm (TangentSpace IM x) :=
  (show ESeminormedAddMonoid (TangentSpace IM x) from
    SeminormedAddGroup.toESeminormedAddMonoid).toENorm

/-- Restrict each analytic budget by the installed amplitude. The cap at grade zero
still pays this same amplitude, and every subsequent request meets both bounds
used by the material producer on the installed map. -/
theorem quarticReturnAvailable_at_installed_amplitude (A : BufferedScalarAtlas «ι» n M)
    (B : Endpoint.PhysicalTransferBlocks A) (c : «ι» → X) (s : {v : ℝ // 0 < v})
    (hs : (s : ℝ) ≤ 1) (g : Reference.Draft.Metric n M) (F : M → Y) (σ : ℝ)
    (β budget : ℕ → ℝ) (paid : ∀ r, 0 < budget r) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ℝ) (positive : 0 < h) (entered : h ≤ Endpoint.finiteExitCap A B budget ρ hρ 0)
    (packets : ∀ r (p : State), PhysicalIterationStandard A c s hs B.block g F σ r p →
      p.amplitude ≤ h → p.amplitude ≤ Endpoint.finiteExitCap A B budget ρ hρ r →
      ‖p.low A c s‖ < ρ → PhysicalQuarticPacketSolve A c s hs B.block g F σ r (β r) p) :
    let clipped := fun r ↦ min (budget r) h
    (∀ r, 0 < clipped r) ∧ h ≤ Endpoint.finiteExitCap A B clipped ρ hρ 0 ∧
      Endpoint.QuarticReturnAvailable A c s hs B.block g F σ β (Endpoint.finiteExitCap A B clipped ρ hρ) ρ := by
  intro clipped
  have pull (a b c d : ℝ) :
      min (min (min (min a h) b) c) d = min (min (min (min a b) c) d) h := by
    simp only [min_assoc, min_left_comm, min_comm]
  have cap (r : ℕ) : Endpoint.finiteExitCap A B clipped ρ hρ r =
      min (Endpoint.finiteExitCap A B budget ρ hρ r) h := by
    dsimp only [clipped, Endpoint.finiteExitCap, Endpoint.localConstructionCap,
      Endpoint.PhysicalTransferBlocks.analyticCap, physicalUniformThreshold]
    exact pull (budget r) _ _ _
  refine ⟨fun r ↦ lt_min (paid r) positive, ?_, ?_⟩
  · rw [cap]
    exact le_min entered le_rfl
  · intro r p standard fits low
    rw [cap] at fits
    exact packets r p standard (le_min_iff.mp fits).2 (le_min_iff.mp fits).1 low

/-- Every derivative order uses the same receiving chart window and the
same physical limit. Its explicit geometric tail depends on the stage
which actually contains the chosen operation. -/
def PhysicalRunChartConvergence (F U : ℕ → M → Y) (t tail : ℕ → ℝ) : Prop :=
  ∀ x : M, ∃ O : Set X, IsOpen O ∧ extChartAt IM x x ∈ O ∧
    let d := (extChartAt IM x).symm
    let P := fun y ↦ F 0 y + ∑' j, U j y
    PhysicalChartPrefixConvergence O (fun j ↦ F j ∘ d) (fun j ↦ U j ∘ d) t ∧
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ J : ℕ, ∀ N ≥ J, ∀ z ∈ O,
      ‖iteratedFDerivWithin ℝ k (P ∘ d) O z - iteratedFDerivWithin ℝ k (F N ∘ d) O z‖ ≤ C*tail N

private theorem run_charts_of_block_jets (F U : ℕ → M → Y) (step : ∀ j x, F (j+1) x = F j x + U j x)
    (hF : ContMDiff IM IY ∞ (F 0)) (entry : ℕ → ℕ) (strict : StrictMono entry) (hz : entry 0 = 0)
    (t : ℕ → ℝ) (ht : 0 ≤ t) (ρ : ℝ) (hρ : 0 < ρ)
    (blocks : ∀ r, ∑ j ∈ Finset.Ico (entry r) (entry (r+1)), t j ≤ movementQuota ρ r)
    (jets : ∀ x : M, ∃ W : Set X, IsOpen W ∧ extChartAt IM x x ∈ W ∧
      (∀ j, ContDiffOn ℝ ∞ (U j ∘ (extChartAt IM x).symm) W) ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ r, k ≤ Checks.observedGrade (blockExponent r) →
        ∀ j ∈ Finset.Ico (entry r) (entry (r+1)), ∀ z ∈ W,
        ‖iteratedFDerivWithin ℝ k (U j ∘ (extChartAt IM x).symm) W z‖ ≤ C*t j)) :
    PhysicalRunChartConvergence F U t (fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)) := by
  obtain ⟨hs, control⟩ := Endpoint.chartControl_of_finiteBlocks U t (movementQuota ρ)
    (fun r ↦ Finset.Ico (entry r) (entry (r+1))) (fun r ↦ Checks.observedGrade (blockExponent r))
    (Endpoint.observedGrade_tendsto_of_blockScale blockExponent blockExponent_zero blockExponent_succ)
    ht (hasSum_movementQuota ρ).summable (Endpoint.scheduled_block_cover entry strict hz) blocks jets
  intro x
  obtain ⟨W, hopen, hx, smooth, costs⟩ := control x
  let e := chartAt X x
  let d := (extChartAt IM x).symm
  let O := W ∩ e.target
  have ho : IsOpen O := hopen.inter e.open_target
  have center : extChartAt IM x x ∈ O := ⟨hx, e.map_source (mem_chart_source X x)⟩
  have base : ContDiffOn ℝ ∞ (F 0 ∘ d) O := ((hF.comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x))).contDiffOn).mono inter_subset_right
  have hcost (k : ℕ) : ∃ C : ℝ, ∃ J : ℕ, ∀ j ≥ J, ∀ z ∈ O,
      ‖iteratedFDerivWithin ℝ k (U j ∘ d) O z‖ ≤ C*t j := by
    obtain ⟨C,J,hJ⟩ := costs k
    refine ⟨C,J,?_⟩
    intro j hj z hm
    rw [iteratedFDerivWithin_of_isOpen k ho hm, ← iteratedFDerivWithin_of_isOpen k hopen hm.1]
    exact hJ j hj z hm.1
  have out := physical_chart_prefix_series ho (fun j ↦ F j ∘ d) (fun j ↦ U j ∘ d)
    (fun j z ↦ step j (d z)) base (fun j ↦ (smooth j).mono inter_subset_left) t ht hs hcost
  refine ⟨O, ho, center, out, ?_⟩
  intro k
  obtain ⟨C,hC,J,hJ⟩ := (out.2 k).2.2.2.2
  exact ⟨C,hC,J,fun N hN z hm ↦ (hJ N hN z hm).trans
    (mul_le_mul_of_nonneg_left (physicalRunTail_le_dyadic entry strict hz t ht hs hρ blocks N) hC)⟩

/-- The sum of this run induces the prescribed metric and is an embedding.
All orders converge to its derivatives on each preferred chart. Its finite
prefixes and the limit retain the height margins with the stated tail costs. -/
theorem physicalRunConvergence_of_physical_run_with_metric
    (A : BufferedScalarAtlas «ι» n M) (B : ℕ → TransferBlock) (g auxiliary : Reference.Draft.Metric n M)
    (Fstar : M → Y) (hstar : ContMDiff IM IY ∞ Fstar)
    (grades : ∀ r, (B r).grade = Checks.outputGrade (blockExponent r)) (heps : ∀ r, (B r).ε = blockExponent r/2048)
    (β threshold : ℕ → ℝ) (hβ0 : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
    (ρ : ℝ) (hρ : 0 < ρ) (under : ∀ r, threshold r ≤ movementThreshold (B r).velocityPrice ρ hρ r)
    (c : «ι» → X) (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (entry : ℕ → ℕ) (hzero : entry 0 = 0) (strict : StrictMono entry)
    (start : State) (state : ℕ → State) (hstart : state 0 = start)
    (legal : ∀ j, PhysicalFiniteStep A c s hs B g Fstar ((s : ℝ)*μ) β threshold ρ
      (stageIndex entry j) (state j) (state (j+1))) {a : ℕ} (project : Y →L[ℝ] E a) {cb db : ℝ} :
    let σ := (s : ℝ)*μ
    let F := fun j ↦ installedPosition Fstar (state j).position σ
    let U := fun j ↦ σ • PhysicalIterationState.move (state j) (state (j+1))
    let P := fun x ↦ F 0 x + ∑' j, U j x
    let price := physicalRunMetricPrice A auxiliary
    let chord := ‖project‖*(price*μ)
    let value := ‖project‖*(price*σ)
    let t := fun j ↦ ((B (stageIndex entry j)).velocityPrice : ℝ)*(state j).amplitude^(1/3 : ℝ)
    let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    Reference.Draft.heightMargins (project ∘ installedPosition Fstar start.position σ) d cb db →
    chord*(ρ/4) < cb → 2*(value*(ρ/4)) < db →
      Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence F U t tail ∧
      PhysicalRunHeightConvergence (fun j ↦ project ∘ F j) (project ∘ P) d tail chord value (ρ/4) cb db := by
  let σ := (s : ℝ)*μ
  let stage := stageIndex entry
  let C := fun r ↦ ((B r).velocityPrice : ℝ)
  let h := fun j ↦ (state j).amplitude
  let F := fun j ↦ installedPosition Fstar (state j).position σ
  let U := fun j ↦ σ • PhysicalIterationState.move (state j) (state (j+1))
  let P := fun x ↦ F 0 x + ∑' j, U j x
  let price := physicalRunMetricPrice A auxiliary
  let t := fun j ↦ C (stage j)*h j^(1/3 : ℝ)
  let tail := fun N ↦ (1/2 : ℝ)^(stage N)*(ρ/4)
  let chord := ‖project‖*(price*μ)
  let value := ‖project‖*(price*σ)
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle X (TangentSpace IM : M → Type _) :=
    ⟨⟨auxiliary.inner, auxiliary.contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
  refine fun height reserve separation ↦ ?_
  obtain ⟨hp,derivativeTotal,valueTotal,fees,_⟩ := physicalMetricSeries_of_physical_run A B g auxiliary Fstar hstar grades heps β threshold
    hβ0 hβ ρ hρ under c s hs μ hμ hμ1 entry hzero strict start state hstart legal
  have hprice : 0 < price := hp
  have hC (r : ℕ) : 0 ≤ C r := (B r).velocityPrice.property
  have hpos (j : ℕ) : 0 < h j := (state j).positive
  have hsmall (j : ℕ) : h j ≤ 1 := (state j).small.le
  have step (j : ℕ) (x : M) : F (j+1) x = F j x + U j x :=
    congrFun (installedPosition_step Fstar (fun i ↦ (state i).position)
      (fun i ↦ PhysicalIterationState.move (state i) (state (i+1))) σ
      (fun i ↦ (state i).install (state (i+1))) j) x
  have first : ContMDiff IM IY ∞ (F 0) := hstar.add (contMDiff_const_rescale _ (state 0).smooth σ)
  have smooth (j : ℕ) : ContMDiff IM IY ∞ (U j) :=
    contMDiff_const_rescale _ ((state j).move_smooth (state (j+1))) σ
  have germs (j : ℕ) (x : M) : Endpoint.MovingVelocityGerm A.chart A.observationBody (U j) s μ
      (stage j) (h j) (C (stage j)) (β (stage j)) x := by
    have ueq : U j = μ • ((s : ℝ) • PhysicalIterationState.move (state j) (state (j+1))) := by
      dsimp only [U, σ]
      rw [smul_smul, mul_comm μ]
    rw [ueq]
    exact ((legal j).localPhysicalPairEdge hμ.ne' grades (heps _) (hβ0 _) (hβ _)).germs x
  have jets := Endpoint.chart_jets_of_moving_velocity A.chart A.smoothChart A.observationBody
    (fun i ↦ (A.compact_observationBody i).isClosed) A.observationBody_subset_source U s μ hμ.le
    entry strict hzero h C β hpos hsmall hC hβ0 hβ germs
  obtain ⟨ht,books,summable,total⟩ := physical_run_movement_budget A B g Fstar c s hs σ β threshold ρ hρ
    under entry hzero strict state legal
  have charts : PhysicalRunChartConvergence F U t tail :=
    run_charts_of_block_jets F U step first entry strict hzero t ht ρ hρ books jets
  have scaleF (j : ℕ) : installedPosition Fstar ((s : ℝ) • (state j).position) μ = F j :=
    installedPosition_change_units Fstar (state j).position (s : ℝ) μ
  have residual : Endpoint.FixedChartResidualBounds g F μ h := by
    simpa only [scaleF] using fixedChartResidual_of_standard_states A B g Fstar c s hs hμ.ne'
      stage state (fun j ↦ (legal j).input)
  have derivativeBudget : ‖project‖*(∑' j, ((price*μ*t j).toNNReal : ℝ)) ≤ chord*(ρ/4) :=
    (mul_le_mul_of_nonneg_left derivativeTotal (norm_nonneg project)).trans_eq
      (mul_assoc ‖project‖ (price*μ) (ρ/4)).symm
  have valueBudget : ‖project‖*(∑' j, price*σ*t j) ≤ value*(ρ/4) :=
    (mul_le_mul_of_nonneg_left valueTotal (norm_nonneg project)).trans_eq
      (mul_assoc ‖project‖ (price*σ) (ρ/4)).symm
  have witness : Endpoint.PrescribedMetricWitness g P :=
    Endpoint.physicalSeries_embedding_of_derivative_budgets g auxiliary F U step first
      t (movementQuota ρ) (fun r ↦ Finset.Ico (entry r) (entry (r+1)))
      blockExponent blockExponent_zero blockExponent_succ ht (hasSum_movementQuota ρ).summable
      (Endpoint.scheduled_block_cover entry strict hzero) books jets μ hμ h (hpos 0) (state 0).small
      (fun j ↦ (legal j).amplitude) (original_basis_bounds_of_fixed_chart g F μ hμ h hpos residual)
      project _ _ fees.valueNonneg fees.derivativeSummable fees.valueSummable derivativeBudget valueBudget
      fees.valueStep (by
        simp only [Function.comp_def,F,hstart] at height ⊢
        with_unfolding_all exact height) reserve separation fees.derivativeStep
  refine ⟨witness,charts,?_⟩
  have hσ : 0 ≤ σ := mul_nonneg s.property.le hμ.le
  have hv : 0 ≤ value := mul_nonneg (norm_nonneg project) (mul_nonneg hprice.le hσ)
  have hc : 0 ≤ chord := mul_nonneg (norm_nonneg project) (mul_nonneg hprice.le hμ.le)
  have summ (x : M) : Summable (fun j ↦ U j x) := fees.valueSummable.of_norm_bounded fun j ↦ fees.valueStep j x
  have endMap (x : M) : Tendsto (fun j ↦ project (F j x)) atTop (𝓝 (project (P x))) :=
    (project.continuous.tendsto _).comp (Endpoint.actualIterate_tendsto_series F U step x (summ x))
  have cost (j : ℕ) : ((price*μ*t j).toNNReal : ℝ) = price*μ*t j :=
    Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hprice.le hμ.le) (ht j))
  refine physical_height_prefix_and_tail (fun j ↦ project ∘ F j) (fun j ↦ project ∘ U j) (project ∘ P)
    (fun j x ↦ by
      change project (F (j+1) x) = project (F j x) + project (U j x)
      rw [step, map_add]) endMap t ht summable total tail
    (physicalRunTail_le_dyadic entry strict hzero t ht summable hρ books) d (fun _ _ ↦ ENNReal.toReal_nonneg)
    hc hv ?_ ?_ ?_ reserve separation
  · intro j x y hy
    have pair := Endpoint.projectedIncrement_chord_of_derivative U project _
      (fun j ↦ (smooth j).of_le (by simp)) fees.derivativeStep j x y hy
    change ‖project (U j x) - project (U j y)‖ ≤
      ‖project‖ * ((price * μ * t j).toNNReal : ℝ) * d x y at pair
    rw [cost] at pair
    calc
      _ ≤ (‖project‖*(price*μ*t j))*d x y := pair
      _ = _ := by
        change (‖project‖ * (price * μ * t j)) * d x y =
          (‖project‖ * (price * μ)) * t j * d x y
        ring
  · intro j x
    exact (project.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (fees.valueStep j x) (norm_nonneg project)).trans_eq (by dsimp [value, σ]; ring))
  · simpa only [Function.comp_def, F, hstart] using height

/-- The chart and height conclusions of the same prescribed-metric run. -/
theorem physicalRunConvergence_of_physical_run
    (A : BufferedScalarAtlas «ι» n M) (B : ℕ → TransferBlock) (g auxiliary : Reference.Draft.Metric n M)
    (Fstar : M → Y) (hstar : ContMDiff IM IY ∞ Fstar)
    (grades : ∀ r, (B r).grade = Checks.outputGrade (blockExponent r)) (heps : ∀ r, (B r).ε = blockExponent r/2048)
    (β threshold : ℕ → ℝ) (hβ0 : ∀ r, 0 ≤ β r) (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
    (ρ : ℝ) (hρ : 0 < ρ) (under : ∀ r, threshold r ≤ movementThreshold (B r).velocityPrice ρ hρ r)
    (c : «ι» → X) (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1) (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (entry : ℕ → ℕ) (hzero : entry 0 = 0) (strict : StrictMono entry)
    (start : State) (state : ℕ → State) (hstart : state 0 = start)
    (legal : ∀ j, PhysicalFiniteStep A c s hs B g Fstar ((s : ℝ)*μ) β threshold ρ
      (stageIndex entry j) (state j) (state (j+1))) {a : ℕ} (project : Y →L[ℝ] E a) {cb db : ℝ} :
    let σ := (s : ℝ)*μ
    let F := fun j ↦ installedPosition Fstar (state j).position σ
    let U := fun j ↦ σ • PhysicalIterationState.move (state j) (state (j+1))
    let P := fun x ↦ F 0 x + ∑' j, U j x
    let price := physicalRunMetricPrice A auxiliary
    let chord := ‖project‖*(price*μ)
    let value := ‖project‖*(price*σ)
    let t := fun j ↦ ((B (stageIndex entry j)).velocityPrice : ℝ)*(state j).amplitude^(1/3 : ℝ)
    let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    Reference.Draft.heightMargins (project ∘ installedPosition Fstar start.position σ) d cb db →
    chord*(ρ/4) < cb → 2*(value*(ρ/4)) < db →
      ContMDiff IM IY ∞ P ∧ PhysicalRunChartConvergence F U t tail ∧
      PhysicalRunHeightConvergence (fun j ↦ project ∘ F j) (project ∘ P) d tail chord value (ρ/4) cb db := by
  refine fun height reserve separation ↦ ?_
  obtain ⟨witness,charts,margins⟩ := physicalRunConvergence_of_physical_run_with_metric
    A B g auxiliary Fstar hstar grades heps β threshold hβ0 hβ ρ hρ under c s hs μ hμ hμ1
    entry hzero strict start state hstart legal project height reserve separation
  exact ⟨witness.1,charts,margins⟩

/-- Choose the movement radius before the blocks and realize the guarded quartic solve.
The metric, all chart derivatives and the height tails belong to the resulting history. -/
theorem exists_guarded_quartic_run_with_metric {a : ℕ}
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) (project : Y →L[ℝ] E a) (H : M → E a)
    (hH : ContMDiff IM 𝓘(ℝ,E a) 1 H) (injective : Function.Injective H)
    (immersion : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,E a) H x)) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins H d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ (B : ℕ → TransferBlock) (grades : ∀ r, (B r).grade = Checks.outputGrade (blockExponent r))
        (heps : ∀ r, (B r).ε = blockExponent r/2048)
        (β analytic : ℕ → ℝ) (ha : ∀ r, 0 < analytic r) (hβ0 : ∀ r, 0 ≤ β r)
        (hβ : ∀ r, 2*β r ≤ blockExponent r/4096)
        (c : «ι» → X) (s : {v : ℝ // 0 < v}) (hs : (s : ℝ) ≤ 1)
        (observe : ∀ r i z, z ∈ A.observationSet c s i → ExitObservation
          (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B r) (B (r+1)).grade (A.nativeCharts c s i) z)
        (μ : ℝ) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (Fstar : M → Y) (smooth : ContMDiff IM IY ∞ Fstar)
        (installed : Endpoint.FiniteInstallationTo auxiliary H project Fstar (cb/2) (db/4))
        (relative : ∀ x v, |originalResidual g Fstar x v v| ≤ (1/2 : ℝ)*g.inner x v v),
        let σ := (s : ℝ)*μ
        let threshold := physicalUniformThreshold A B analytic ρ hρ
        ∀ (h : ℝ) (hp : 0 < h) (hsmall : h < 1),
          let start : State := PhysicalIterationState.first h hp hsmall
          BlockEntrance (PhysicalIterationStandard A c s hs B g Fstar σ)
            PhysicalIterationState.amplitude (PhysicalIterationState.low A c s) 0 threshold ρ 0 start →
          GuardedPhysicalQuarticPackets A c s hs B g Fstar μ β threshold ρ upper floor project d
            ((cb/2)/2) ((db/2)/2) →
          ∃ (entry : ℕ → ℕ) (state : ℕ → State), entry 0 = 0 ∧ StrictMono entry ∧ state 0 = start ∧
            (∀ j, PhysicalFiniteStep A c s hs B g Fstar σ β threshold ρ
              (stageIndex entry j) (state j) (state (j+1))) ∧
            (∀ j, ‖(state j).low A c s‖ < ρ/4) ∧
            let F := fun j ↦ installedPosition Fstar (state j).position σ
            let U := fun j ↦ σ • PhysicalIterationState.move (state j) (state (j+1))
            let P := fun x ↦ F 0 x + ∑' j, U j x
            let t := fun j ↦ ((B (stageIndex entry j)).velocityPrice : ℝ)*(state j).amplitude^(1/3 : ℝ)
            let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
            let price := physicalRunMetricPrice A auxiliary
            Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence F U t tail ∧
              PhysicalRunHeightConvergence (fun j ↦ project ∘ F j) (project ∘ P) d tail
                (‖project‖*(price*μ)) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
  obtain ⟨cb,db,upper,floor,cap,raw,hu,hf,hcap,capSmall,generate⟩ :=
    exists_guarded_quartic_physical_endpoint A hA g auxiliary project H hH injective immersion
  let price := physicalRunMetricPrice A auxiliary
  have hprice : 0 < price :=
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Endpoint.exists_moving_velocity_chart_price auxiliary A (criticalDim n))))).1
  obtain ⟨allowance,positive,chord,separation⟩ := Endpoint.exists_projected_height_allowance
    (mul_nonneg (norm_nonneg project) hprice.le) (half_pos raw.1) (half_pos raw.2.1)
  let ρ := min cap allowance
  have hρ : 0 < ρ := lt_min hcap positive
  have allowed : ρ ≤ cap := min_le_left _ _
  refine ⟨cb,db,upper,floor,ρ,(by with_unfolding_all exact raw),hu,hf,hρ,allowed.trans capSmall,?_⟩
  refine fun B grades heps β analytic ha hβ0 hβ c s hs observe μ hμ hμ1 Fstar smooth installed relative
    h hp hsmall entrance solve ↦ ?_
  let σ := (s : ℝ)*μ
  let threshold := physicalUniformThreshold A B analytic ρ hρ
  let start : State := PhysicalIterationState.first h hp hsmall
  obtain ⟨entry,state,zero,strict,initial,legal,lowBound,_⟩ :=
    generate ρ hρ allowed B grades heps β analytic ha hβ0 hβ c s hs observe μ hμ hμ1 Fstar smooth
      installed relative h hp hsmall entrance (by with_unfolding_all exact solve)
  have under (r : ℕ) : threshold r ≤ movementThreshold (B r).velocityPrice ρ hρ r :=
    (physicalUniformThreshold_spec A B analytic ρ hρ ha r).2.2.2
  have paid (u : ℝ) (small : u ≤ 1) : ‖project‖*(price*u)*(ρ/4) ≤ (‖project‖*price)*allowance := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hprice.le small) (norm_nonneg project))
      ((show ρ/4 ≤ ρ by linarith).trans (min_le_right cap allowance)) (by positivity) (mul_nonneg (norm_nonneg project) hprice.le)
  have height : Reference.Draft.heightMargins (project ∘ installedPosition Fstar start.position σ) d (cb/2) (db/2) := by
    have held := installed.heightMargins raw (half_lt_self raw.1) (show 2*(db/4) < db by linarith [raw.2.1])
    simp only [start,PhysicalIterationState.first,installedPosition,smul_zero,add_zero,Function.comp_def,
      show cb-cb/2 = cb/2 by ring,show db-2*(db/4) = db/2 by ring] at held ⊢
    dsimp only [d]
    with_unfolding_all exact held
  refine ⟨entry,state,zero,strict,initial,legal,lowBound,?_⟩
  exact physicalRunConvergence_of_physical_run_with_metric A B g auxiliary Fstar smooth grades heps
    β threshold hβ0 hβ ρ hρ under c s hs μ hμ hμ1 entry zero strict start state initial legal project
    height ((paid μ hμ1).trans_lt chord)
    ((mul_le_mul_of_nonneg_left (paid σ ((mul_le_of_le_one_left hμ.le hs).trans hμ1))
      (by norm_num : (0 : ℝ) ≤ 2)).trans_lt separation)

/-- Buy the tolerance before the finite installation. Its actual prescribed
metric debit and stage errors determine the first amplitude class and one
material scale for every center. The guarded corrections then give a single
history with the metric, chart convergence and remaining height margins. -/
theorem exists_original_installation_guarded_quartic_run_with_metric {a : ℕ}
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) (project : Y →L[ℝ] E a) (H : M → E a)
    (hH : ContMDiff IM 𝓘(ℝ,E a) 1 H) (injective : Function.Injective H)
    (immersion : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,E a) H x)) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins H d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ (B : ℕ → TransferBlock) (grades : ∀ r, (B r).grade = Checks.outputGrade (blockExponent r))
        (heps : ∀ r, (B r).ε = blockExponent r/2048)
        (β analytic : ℕ → ℝ) (ha : ∀ r, 0 < analytic r) (hβ0 : ∀ r, 0 ≤ β r)
        (hβ : ∀ r, 2*β r ≤ blockExponent r/4096),
        let threshold := physicalUniformThreshold A B analytic ρ hρ
        let h := physicalInitialAmplitude A B analytic ρ hρ
        let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
        let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (by norm_num)
        ∃ η : ℝ, 0 < η ∧ ∀ (F : ℕ → M → Y)
          (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
          (slope : ℕ → ℝ) (m J : ℕ) (μ : ℝ), (B 0).grade ≤ J → ContMDiff IM IY ∞ (F m) →
          0 < μ → μ ≤ 1 → (∀ i < m, 0 < slope i) →
          (∀ x p, |(originalResidual g (F 0) x p p - ∑ i ∈ Finset.range m, debit i x p p)/μ^2| ≤
            η*g.inner x p p) →
          (∀ i < m, ∀ x p, |ActualMetricHistory.stageError F debit slope i x p p| ≤
            initialStageTolerance μ slope m η i*g.inner x p p) →
          Endpoint.FiniteInstallationTo auxiliary H project (F m) (cb/2) (db/4) →
          ∀ cap : ℝ, 0 < cap → ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
            ∀ c : «ι» → X,
            (∀ r i z, z ∈ A.observationSet c s i → ExitObservation
              (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B r) (B (r+1)).grade (A.nativeCharts c s i) z) →
            GuardedPhysicalQuarticPackets A c s hs B g (F m) μ β threshold ρ upper floor project d
              ((cb/2)/2) ((db/2)/2) →
            let σ := (s : ℝ)*μ
            ∃ (entry : ℕ → ℕ) (state : ℕ → State), entry 0 = 0 ∧ StrictMono entry ∧
              state 0 = PhysicalIterationState.first h hp hsmall ∧
              (∀ j, PhysicalFiniteStep A c s hs B g (F m) σ β threshold ρ
                (stageIndex entry j) (state j) (state (j+1))) ∧
              (∀ j, ‖(state j).low A c s‖ < ρ/4) ∧
              let maps := fun j ↦ installedPosition (F m) (state j).position σ
              let moves := fun j ↦ σ • PhysicalIterationState.move (state j) (state (j+1))
              let P := fun x ↦ maps 0 x + ∑' j, moves j x
              let t := fun j ↦ ((B (stageIndex entry j)).velocityPrice : ℝ)*(state j).amplitude^(1/3 : ℝ)
              let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
              let price := physicalRunMetricPrice A auxiliary
              Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                PhysicalRunHeightConvergence (fun j ↦ project ∘ maps j) (project ∘ P) d tail
                  (‖project‖*(price*μ)) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,run⟩ :=
    exists_guarded_quartic_run_with_metric A hA g auxiliary project H hH injective immersion
  refine ⟨cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,?_⟩
  intro B grades heps β analytic ha hβ0 hβ threshold h hp hsmall
  obtain ⟨η,hη,realize⟩ := exists_uniform_installed_physicalEntry A B g analytic ρ hρ ha
  refine ⟨η,hη,?_⟩
  intro F debit slope m J μ grade smooth hμ hμ1 hslope source errors installed cap hcap
  obtain ⟨relative,scales⟩ := realize F debit slope m J μ grade smooth hμ hμ1 hslope source errors
  obtain ⟨s,scap,hs,initial⟩ := scales cap hcap
  refine ⟨s,scap,hs,?_⟩
  intro c observe packets
  exact run B grades heps β analytic ha hβ0 hβ c s hs observe μ hμ hμ1 (F m) smooth installed
    relative h hp hsmall (initial c).entrance packets

/-- When each map of a performed prefix has the same projected height,
the actual increments have identically zero projected values and
derivatives, regardless of their size in the other coordinates. -/
theorem exists_physicalInstallationTo_of_preserved_height {a : ℕ}
    (auxiliary : Reference.Draft.Metric n M) (project : Y →L[ℝ] E a)
    (H : M → E a) (F : ℕ → M → Y) (m : ℕ) {L η : ℝ} (hL : 0 ≤ L) (hη : 0 ≤ η)
    (held : ∀ j ≤ m, project ∘ F j = H) :
    ∃ I : Endpoint.FiniteInstallationTo auxiliary H project (F m) L η,
      I.K = m ∧ I.F = F ∧ I.U = (fun j ↦ F (j+1)-F j) ∧ I.lip = 0 ∧ I.value = 0 := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let U := fun j ↦ F (j+1)-F j
  have zero (j : ℕ) (hj : j < m) : project ∘ U j = fun _ : M ↦ (0 : E a) := by
    funext x
    change project (F (j+1) x - F j x) = 0
    rw [map_sub,sub_eq_zero]
    exact (congrFun (held (j+1) (by omega)) x).trans (congrFun (held j hj.le) x).symm
  let I : Endpoint.FiniteInstallationTo auxiliary H project (F m) L η := {
    K := m, F := F, U := U, lip := 0, value := 0
    rawHeight := congrFun (held 0 (Nat.zero_le _))
    installed := rfl
    step := fun j _ x ↦ by
      change F (j+1) x = F j x + (F (j+1) x - F j x)
      abel
    regular := by
      intro j hj
      change ContMDiff IM 𝓘(ℝ,E a) 1 (project ∘ U j)
      rw [zero j hj]
      exact contMDiff_const
    derivativeBound := by
      intro j hj x
      change ‖mfderiv IM 𝓘(ℝ,E a) (project ∘ U j) x‖ ≤ ((0 : ℕ → ℝ≥0) j : ℝ)
      rw [zero j hj]
      simp only [mfderiv_const,Pi.zero_apply,NNReal.coe_zero]
      exact le_of_eq ContinuousLinearMap.opNorm_zero
    valueBound := by
      intro j hj x
      have eq : project (U j x) = 0 := congrFun (zero j hj) x
      simp only [eq,norm_zero,Pi.zero_apply,le_refl]
    derivativeBudget := by simpa using hL
    valueBudget := by simpa using hη }
  exact ⟨I,rfl,rfl,rfl,rfl,rfl⟩

/-- The horizontal maps of a reference graph can move at every stage.
Its fixed vertical coordinates produce a zero-cost height installation
for the complete critical-dimensional graph path. -/
theorem exists_criticalGraph_height_installation (hn : 7 ≤ n) (auxiliary : Reference.Draft.Metric n M)
    (horizontal : ℕ → M → E (2*n-1)) (vertical : M → E ((n-2)*(n-1)/2)) (δ : ℝ) (m : ℕ) :
    let project := Reference.criticalHeightReadout n hn
    let F := fun j x ↦ Reference.criticalGraphCoordinates n hn (Reference.referenceGraph (horizontal j) vertical δ x)
    ∃ I : Endpoint.FiniteInstallationTo auxiliary (fun x ↦ δ • vertical x) project (F m) 0 0,
      I.K = m ∧ I.F = F ∧ I.U = (fun j ↦ F (j+1)-F j) ∧ I.lip = 0 ∧ I.value = 0 := by
  intro project F
  apply exists_physicalInstallationTo_of_preserved_height auxiliary project _ F m le_rfl le_rfl
  intro j _
  funext x
  exact Reference.criticalHeightReadout_graph hn (horizontal j) vertical δ x

/-- A height-preserving finite path enters the guarded physical run
without a bound on its full displacement. The prescribed-metric
entrance still uses the debit and stage errors of that path. -/
theorem exists_height_preserving_installation_guarded_quartic_run_with_metric {a : ℕ}
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) (project : Y →L[ℝ] E a) (H : M → E a)
    (hH : ContMDiff IM 𝓘(ℝ,E a) 1 H) (injective : Function.Injective H)
    (immersion : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,E a) H x)) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins H d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ comparison velocity : ℕ → ℝ≥0, ∃ B : ℕ → TransferBlock,
        (∀ r, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
          (B r).comparisonPrice = comparison r ∧ (B r).velocityPrice = velocity r) ∧
        ∀ (β analytic : ℕ → ℝ) (ha : ∀ r, 0 < analytic r) (hβ0 : ∀ r, 0 ≤ β r)
        (hβ : ∀ r, 2*β r ≤ blockExponent r/4096),
        let threshold := physicalUniformThreshold A B analytic ρ hρ
        let h := physicalInitialAmplitude A B analytic ρ hρ
        let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
        let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (by norm_num)
        ∃ η : ℝ, 0 < η ∧ ∀ (F : ℕ → M → Y)
          (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
          (slope : ℕ → ℝ) (m J : ℕ) (μ : ℝ), (B 0).grade ≤ J → ContMDiff IM IY ∞ (F m) →
          0 < μ → μ ≤ 1 → (∀ i < m, 0 < slope i) →
          (∀ x p, |(originalResidual g (F 0) x p p - ∑ i ∈ Finset.range m, debit i x p p)/μ^2| ≤
            η*g.inner x p p) →
          (∀ i < m, ∀ x p, |ActualMetricHistory.stageError F debit slope i x p p| ≤
            initialStageTolerance μ slope m η i*g.inner x p p) →
          (∀ j ≤ m, project ∘ F j = H) →
          ∃ I : Endpoint.FiniteInstallationTo auxiliary H project (F m) (cb/2) (db/4),
          I.K = m ∧ I.F = F ∧ I.U = (fun j ↦ F (j+1)-F j) ∧ I.lip = 0 ∧ I.value = 0 ∧
          ∀ cap : ℝ, 0 < cap → ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
            ∀ c : «ι» → X,
            GuardedPhysicalQuarticPackets A c s hs B g (F m) μ β threshold ρ upper floor project d
              ((cb/2)/2) ((db/2)/2) →
            let σ := (s : ℝ)*μ
            ∃ (entry : ℕ → ℕ) (state : ℕ → State), entry 0 = 0 ∧ StrictMono entry ∧
              state 0 = PhysicalIterationState.first h hp hsmall ∧
              (∀ j, PhysicalFiniteStep A c s hs B g (F m) σ β threshold ρ
                (stageIndex entry j) (state j) (state (j+1))) ∧
              (∀ j, ‖(state j).low A c s‖ < ρ/4) ∧
              let maps := fun j ↦ installedPosition (F m) (state j).position σ
              let moves := fun j ↦ σ • PhysicalIterationState.move (state j) (state (j+1))
              let P := fun x ↦ maps 0 x + ∑' j, moves j x
              let t := fun j ↦ ((B (stageIndex entry j)).velocityPrice : ℝ)*(state j).amplitude^(1/3 : ℝ)
              let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
              let price := physicalRunMetricPrice A auxiliary
              Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                PhysicalRunHeightConvergence (fun j ↦ project ∘ maps j) (project ∘ P) d tail
                  (‖project‖*(price*μ)) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,run⟩ :=
    exists_original_installation_guarded_quartic_run_with_metric A hA g auxiliary project H hH injective immersion
  refine ⟨cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,?_⟩
  intro comparison velocity
  obtain ⟨B,prices,observe⟩ := exists_physicalBlockFamily A comparison velocity
  refine ⟨B,prices,?_⟩
  intro β analytic ha hβ0 hβ threshold h hp hsmall
  obtain ⟨η,hη,install⟩ := run B (fun r ↦ (prices r).1) (fun r ↦ (prices r).2.1) β analytic ha hβ0 hβ
  refine ⟨η,hη,?_⟩
  intro F debit slope m J μ grade smooth hμ hμ1 slopes source errors held
  obtain ⟨I,length,path,moves,lip,value⟩ :=
    exists_physicalInstallationTo_of_preserved_height auxiliary project H F m
      (half_pos margins.1).le (div_nonneg margins.2.1.le (by norm_num : (0:ℝ) ≤ 4)) held
  refine ⟨I,length,path,moves,lip,value,?_⟩
  intro cap positive
  obtain ⟨s,scap,hs,atCenter⟩ := install F debit slope m J μ grade smooth hμ hμ1 slopes source errors I cap positive
  exact ⟨s,scap,hs,fun c ↦ atCenter c (observe c s hs)⟩

/-- A smooth map with the prescribed height and the purchased residual
tolerance enters the iteration directly. The constant finite path has
length zero, so it uses no debit, stage error or height allowance. -/
theorem exists_small_residual_guarded_quartic_run_with_metric {a : ℕ}
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) (project : Y →L[ℝ] E a) (H : M → E a)
    (hH : ContMDiff IM 𝓘(ℝ,E a) 1 H) (injective : Function.Injective H)
    (immersion : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,E a) H x)) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins H d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ comparison velocity : ℕ → ℝ≥0, ∃ B : ℕ → TransferBlock,
        (∀ r, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
          (B r).comparisonPrice = comparison r ∧ (B r).velocityPrice = velocity r) ∧
        ∀ (β analytic : ℕ → ℝ) (ha : ∀ r, 0 < analytic r) (hβ0 : ∀ r, 0 ≤ β r)
        (hβ : ∀ r, 2*β r ≤ blockExponent r/4096),
        let threshold := physicalUniformThreshold A B analytic ρ hρ
        let h := physicalInitialAmplitude A B analytic ρ hρ
        let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
        let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (by norm_num)
        ∃ η : ℝ, 0 < η ∧ ∀ Fstar : M → Y, ContMDiff IM IY ∞ Fstar → project ∘ Fstar = H →
          (∀ x v, |originalResidual g Fstar x v v| ≤ η*g.inner x v v) →
          ∀ cap : ℝ, 0 < cap → ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
            ∀ c : «ι» → X,
            GuardedPhysicalQuarticPackets A c s hs B g Fstar 1 β threshold ρ upper floor project d
              ((cb/2)/2) ((db/2)/2) →
            let σ := (s : ℝ)
            ∃ (entry : ℕ → ℕ) (state : ℕ → State), entry 0 = 0 ∧ StrictMono entry ∧
              state 0 = PhysicalIterationState.first h hp hsmall ∧
              (∀ j, PhysicalFiniteStep A c s hs B g Fstar σ β threshold ρ
                (stageIndex entry j) (state j) (state (j+1))) ∧
              (∀ j, ‖(state j).low A c s‖ < ρ/4) ∧
              let maps := fun j ↦ installedPosition Fstar (state j).position σ
              let moves := fun j ↦ σ • PhysicalIterationState.move (state j) (state (j+1))
              let P := fun x ↦ maps 0 x + ∑' j, moves j x
              let t := fun j ↦ ((B (stageIndex entry j)).velocityPrice : ℝ)*(state j).amplitude^(1/3 : ℝ)
              let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
              let price := physicalRunMetricPrice A auxiliary
              Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                PhysicalRunHeightConvergence (fun j ↦ project ∘ maps j) (project ∘ P) d tail
                  (‖project‖*price) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,run⟩ :=
    exists_height_preserving_installation_guarded_quartic_run_with_metric A hA g auxiliary project H hH injective immersion
  refine ⟨cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,?_⟩
  intro comparison velocity
  obtain ⟨B,prices,buy⟩ := run comparison velocity
  refine ⟨B,prices,?_⟩
  intro β analytic ha hβ0 hβ threshold h hp hsmall
  obtain ⟨η,hη,install⟩ := buy β analytic ha hβ0 hβ
  refine ⟨η,hη,?_⟩
  intro Fstar smooth height accurate
  let F : ℕ → M → Y := fun _ ↦ Fstar
  let debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M := fun _ _ ↦ 0
  obtain ⟨_,_,_,_,_,_,scales⟩ :=
    install F debit (fun _ ↦ 1) 0 (B 0).grade 1 le_rfl smooth zero_lt_one le_rfl
      (fun j hj ↦ (Nat.not_lt_zero j hj).elim)
      (fun x v ↦ by simpa only [F,Finset.range_zero,Finset.sum_empty,sub_zero,one_pow,div_one] using accurate x v)
      (fun j hj ↦ (Nat.not_lt_zero j hj).elim)
      (fun _ _ ↦ height)
  intro cap pos
  simpa only [F,mul_one] using scales cap pos

/-- The finite height account and the entrance come from the same installed
prefix. The finite displacement germs and their total derivative cost pay
for its projected height, and the original tensor errors pay for its metric
entrance. The later packet solve uses the terminal map of that prefix. -/
theorem exists_native_installation_guarded_quartic_run_with_metric {a : ℕ}
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) (project : Y →L[ℝ] E a) (H : M → E a)
    (hH : ContMDiff IM 𝓘(ℝ,E a) 1 H) (injective : Function.Injective H)
    (immersion : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,E a) H x)) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins H d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ (B : ℕ → TransferBlock) (grades : ∀ r, (B r).grade = Checks.outputGrade (blockExponent r))
        (heps : ∀ r, (B r).ε = blockExponent r/2048)
        (β analytic : ℕ → ℝ) (ha : ∀ r, 0 < analytic r) (hβ0 : ∀ r, 0 ≤ β r)
        (hβ : ∀ r, 2*β r ≤ blockExponent r/4096),
        let threshold := physicalUniformThreshold A B analytic ρ hρ
        let h := physicalInitialAmplitude A B analytic ρ hρ
        let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
        let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (by norm_num)
        ∃ η allowance : ℝ, 0 < η ∧ 0 < allowance ∧ ∀ (F : ℕ → M → Y)
          (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
          (width : ℕ → {r : ℝ // 0 < r}) (slope cost : ℕ → ℝ) (m J : ℕ) (μ : ℝ),
          project ∘ F 0 = H → ContMDiff IM IY ∞ (F 0) → (B 0).grade ≤ J →
          0 < μ → μ ≤ 1 → (∀ i < m, 0 < slope i) → (∀ i < m, (width i : ℝ) ≤ 1) →
          Endpoint.FiniteInstallationNativeSteps A F m width slope cost →
          Endpoint.installationDerivativeCost slope cost m ≤ allowance →
          (∀ x p, |(originalResidual g (F 0) x p p - ∑ i ∈ Finset.range m, debit i x p p)/μ^2| ≤
            η*g.inner x p p) →
          (∀ i < m, ∀ x p, |ActualMetricHistory.stageError F debit slope i x p p| ≤
            initialStageTolerance μ slope m η i*g.inner x p p) →
          ∃ I : Endpoint.FiniteInstallationTo auxiliary (project ∘ F 0) project (F m) (cb/2) (db/4),
            I.K = m ∧ I.F = F ∧ I.U = (fun j ↦ F (j+1) - F j) ∧
            ∀ cap : ℝ, 0 < cap → ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
              ∀ c : «ι» → X,
              (∀ r i z, z ∈ A.observationSet c s i → ExitObservation
                (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B r) (B (r+1)).grade (A.nativeCharts c s i) z) →
              GuardedPhysicalQuarticPackets A c s hs B g (F m) μ β threshold ρ upper floor project d
                ((cb/2)/2) ((db/2)/2) →
              let σ := (s : ℝ)*μ
              ∃ (entry : ℕ → ℕ) (state : ℕ → State), entry 0 = 0 ∧ StrictMono entry ∧
                state 0 = PhysicalIterationState.first h hp hsmall ∧
                (∀ j, PhysicalFiniteStep A c s hs B g (F m) σ β threshold ρ
                  (stageIndex entry j) (state j) (state (j+1))) ∧
                (∀ j, ‖(state j).low A c s‖ < ρ/4) ∧
                let maps := fun j ↦ installedPosition (F m) (state j).position σ
                let moves := fun j ↦ σ • PhysicalIterationState.move (state j) (state (j+1))
                let P := fun x ↦ maps 0 x + ∑' j, moves j x
                let t := fun j ↦ ((B (stageIndex entry j)).velocityPrice : ℝ)*(state j).amplitude^(1/3 : ℝ)
                let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
                let price := physicalRunMetricPrice A auxiliary
                Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                  PhysicalRunHeightConvergence (fun j ↦ project ∘ maps j) (project ∘ P) d tail
                    (‖project‖*(price*μ)) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
  obtain ⟨cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,run⟩ :=
    exists_guarded_quartic_run_with_metric A hA g auxiliary project H hH injective immersion
  refine ⟨cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,?_⟩
  intro B grades heps β analytic ha hβ0 hβ threshold h hp hsmall
  obtain ⟨C,η,_,hη,prepare⟩ :=
    Endpoint.exists_finite_installation_height_and_entry g auxiliary A B analytic ρ hρ ha a
  obtain ⟨allowance,positive,_,_,buy⟩ := prepare project cb db margins.1 margins.2.1
  refine ⟨η,allowance,hη,positive,?_⟩
  intro F debit width slope cost m J μ firstHeight rawSmooth grade hμ hμ1 slopes widths steps paid source errors
  have initialHeight : Reference.Draft.heightMargins (project ∘ F 0) d cb db := by
    rw [firstHeight]
    exact margins
  obtain ⟨I,length,path,moves,smooth,relative,scales⟩ :=
    buy F debit width slope cost m J μ rawSmooth (by with_unfolding_all exact initialHeight)
      grade hμ hμ1 slopes widths steps paid source errors
  have installed : Endpoint.FiniteInstallationTo auxiliary H project (F m) (cb/2) (db/4) := by
    rw [← firstHeight]
    exact I
  refine ⟨I,length,path,moves,?_⟩
  intro cap hcap
  obtain ⟨s,scap,hs,_,initial⟩ := scales cap hcap
  refine ⟨s,scap,hs,?_⟩
  intro c observe packets
  exact run B grades heps β analytic ha hβ0 hβ c s hs observe μ hμ hμ1 (F m) smooth installed
    relative h hp hsmall (initial c).entrance packets

/-- Elect the block family from the two price schedules before the finite
installation. Its observations at every later scale and center apply to
the same blocks that govern the guarded physical run. -/
theorem exists_priced_native_installation_guarded_quartic_run_with_metric {a : ℕ}
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) (project : Y →L[ℝ] E a) (H : M → E a)
    (hH : ContMDiff IM 𝓘(ℝ,E a) 1 H) (injective : Function.Injective H)
    (immersion : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,E a) H x)) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins H d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ comparison velocity : ℕ → ℝ≥0, ∃ B : ℕ → TransferBlock,
        (∀ r, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
          (B r).comparisonPrice = comparison r ∧ (B r).velocityPrice = velocity r) ∧
        ∀ (β analytic : ℕ → ℝ) (ha : ∀ r, 0 < analytic r) (hβ0 : ∀ r, 0 ≤ β r)
        (hβ : ∀ r, 2*β r ≤ blockExponent r/4096),
        let threshold := physicalUniformThreshold A B analytic ρ hρ
        let h := physicalInitialAmplitude A B analytic ρ hρ
        let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
        let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (by norm_num)
        ∃ η allowance : ℝ, 0 < η ∧ 0 < allowance ∧ ∀ (F : ℕ → M → Y)
          (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
          (width : ℕ → {r : ℝ // 0 < r}) (slope cost : ℕ → ℝ) (m J : ℕ) (μ : ℝ),
          project ∘ F 0 = H → ContMDiff IM IY ∞ (F 0) → (B 0).grade ≤ J →
          0 < μ → μ ≤ 1 → (∀ i < m, 0 < slope i) → (∀ i < m, (width i : ℝ) ≤ 1) →
          Endpoint.FiniteInstallationNativeSteps A F m width slope cost →
          Endpoint.installationDerivativeCost slope cost m ≤ allowance →
          (∀ x p, |(originalResidual g (F 0) x p p - ∑ i ∈ Finset.range m, debit i x p p)/μ^2| ≤
            η*g.inner x p p) →
          (∀ i < m, ∀ x p, |ActualMetricHistory.stageError F debit slope i x p p| ≤
            initialStageTolerance μ slope m η i*g.inner x p p) →
          ∃ I : Endpoint.FiniteInstallationTo auxiliary (project ∘ F 0) project (F m) (cb/2) (db/4),
            I.K = m ∧ I.F = F ∧ I.U = (fun j ↦ F (j+1) - F j) ∧
            ∀ cap : ℝ, 0 < cap → ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
              ∀ c : «ι» → X,
              GuardedPhysicalQuarticPackets A c s hs B g (F m) μ β threshold ρ upper floor project d
                ((cb/2)/2) ((db/2)/2) →
              let σ := (s : ℝ)*μ
              ∃ (entry : ℕ → ℕ) (state : ℕ → State), entry 0 = 0 ∧ StrictMono entry ∧
                state 0 = PhysicalIterationState.first h hp hsmall ∧
                (∀ j, PhysicalFiniteStep A c s hs B g (F m) σ β threshold ρ
                  (stageIndex entry j) (state j) (state (j+1))) ∧
                (∀ j, ‖(state j).low A c s‖ < ρ/4) ∧
                let maps := fun j ↦ installedPosition (F m) (state j).position σ
                let moves := fun j ↦ σ • PhysicalIterationState.move (state j) (state (j+1))
                let P := fun x ↦ maps 0 x + ∑' j, moves j x
                let t := fun j ↦ ((B (stageIndex entry j)).velocityPrice : ℝ)*(state j).amplitude^(1/3 : ℝ)
                let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
                let price := physicalRunMetricPrice A auxiliary
                Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                  PhysicalRunHeightConvergence (fun j ↦ project ∘ maps j) (project ∘ P) d tail
                    (‖project‖*(price*μ)) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,run⟩ :=
    exists_native_installation_guarded_quartic_run_with_metric A hA g auxiliary project H hH injective immersion
  refine ⟨cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,?_⟩
  intro comparison velocity
  obtain ⟨B,prices,observe⟩ := exists_physicalBlockFamily A comparison velocity
  refine ⟨B,prices,?_⟩
  intro β analytic ha hβ0 hβ threshold h hp hsmall
  obtain ⟨η,allowance,hη,positive,install⟩ :=
    run B (fun r ↦ (prices r).1) (fun r ↦ (prices r).2.1) β analytic ha hβ0 hβ
  refine ⟨η,allowance,hη,positive,?_⟩
  intro F debit width slope cost m J μ firstHeight smooth grade hμ hμ1 slopes widths steps paid source errors
  obtain ⟨I,length,path,moves,scales⟩ :=
    install F debit width slope cost m J μ firstHeight smooth grade hμ hμ1 slopes widths steps paid source errors
  refine ⟨I,length,path,moves,?_⟩
  intro cap hcap
  obtain ⟨s,scap,hs,atCenter⟩ := scales cap hcap
  exact ⟨s,scap,hs,fun c ↦ atCenter c (observe c s hs)⟩

/-- The first-derivative cost of an actual finite installation increment,
measured at its own width and slope over the fixed compact chart buffers. -/
def physicalInstallationNativeCost (A : BufferedScalarAtlas «ι» n M) (f : M → Y)
    (s : {r : ℝ // 0 < r}) (slope : ℝ) : ℝ :=
  let u := fun i ↦ Endpoint.nativeInstallationDisplacement f (A.chart i) 0 s slope
  let charge := fun i z ↦ max ‖u i ((s : ℝ)⁻¹ • z)‖ ‖fderiv ℝ (u i) ((s : ℝ)⁻¹ • z)‖
  sSup (insert 0 (⋃ i : «ι», charge i '' tsupport (A.cutoff i)))

/-- Original chart values pay the inverse width once. In the derivative
the affine change of variables cancels that width before the supremum
over the cutoff supports is taken. -/
theorem physicalInstallationNativeCost_le_of_chart_bounds (A : BufferedScalarAtlas «ι» n M)
    (f : M → Y) (smooth : ContMDiff IM IY ∞ f) (s : {r : ℝ // 0 < r})
    {slope : ℝ} (positive : 0 < slope) (value deriv : ℝ≥0)
    (measured : ∀ i z, z ∈ tsupport (A.cutoff i) →
      ‖f ((A.chart i).symm z)‖ ≤ value ∧
      ‖fderiv ℝ (f ∘ ((A.chart i).symm : X → M)) z‖ ≤ deriv) :
    physicalInstallationNativeCost A f s slope ≤ max ((value:ℝ) / (s:ℝ)) (deriv:ℝ) / slope := by
  let fee := max ((value:ℝ) / (s:ℝ)) (deriv:ℝ)
  have nonneg : 0 ≤ fee := deriv.property.trans (le_max_right _ _)
  unfold physicalInstallationNativeCost
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  intro r hr
  rcases Set.mem_insert_iff.mp hr with h | h
  · subst r
    exact div_nonneg nonneg positive.le
  obtain ⟨i,z,hz,rfl⟩ := Set.mem_iUnion.mp h
  let e := A.chart i
  let G := f ∘ (e.symm : X → M)
  let w := (s:ℝ)⁻¹ • z
  let scale : X →L[ℝ] X := (s:ℝ) • ContinuousLinearMap.id ℝ X
  have back : scale w = z := by
    change (s:ℝ) • ((s:ℝ)⁻¹ • z) = z
    rw [smul_smul,mul_inv_cancel₀ s.property.ne',one_smul]
  have chart : ContDiffAt ℝ ∞ G z :=
    (smooth.contMDiffAt.comp _ (contMDiffAt_symm_of_mem_maximalAtlas
      (A.smoothChart i) (A.supportCutoff i hz))).contDiffAt
  have outer : HasFDerivAt G (fderiv ℝ G z) (scale w) := by
    rw [back]
    exact (chart.differentiableAt (by simp)).hasFDerivAt
  have chain := ((outer.comp w scale.hasFDerivAt).const_smul (((s:ℝ)*slope)⁻¹)).fderiv
  have derivative : fderiv ℝ (Endpoint.nativeInstallationDisplacement f e 0 s slope) w =
      slope⁻¹ • fderiv ℝ G z := by
    calc
      _ = ((s:ℝ)*slope)⁻¹ • (fderiv ℝ G z).comp scale := by
        have same : Endpoint.nativeInstallationDisplacement f e 0 s slope =
            ((s:ℝ)*slope)⁻¹ • (G ∘ (scale : X → X)) := by
          funext y
          change ((s:ℝ)*slope)⁻¹ • f (e.symm ((0:X)+(s:ℝ) • y)) =
            ((s:ℝ)*slope)⁻¹ • f (e.symm ((s:ℝ) • y))
          rw [zero_add]
        rw [same]
        exact chain
      _ = _ := by
        apply ContinuousLinearMap.ext
        intro v
        change ((s:ℝ)*slope)⁻¹ • (fderiv ℝ G z ((s:ℝ) • v)) = slope⁻¹ • (fderiv ℝ G z v)
        rw [map_smul,smul_smul,show ((s:ℝ)*slope)⁻¹*(s:ℝ) = slope⁻¹ by
          field_simp [s.property.ne',positive.ne'] <;> ring]
  have position : Endpoint.nativeInstallationDisplacement f e 0 s slope w =
      ((s:ℝ)*slope)⁻¹ • f (e.symm z) := by
    unfold Endpoint.nativeInstallationDisplacement
    rw [zero_add,show (s:ℝ) • w = z from back]
  have hp := mul_pos s.property positive
  change max ‖Endpoint.nativeInstallationDisplacement f e 0 s slope w‖
    ‖fderiv ℝ (Endpoint.nativeInstallationDisplacement f e 0 s slope) w‖ ≤ fee / slope
  simp only [position,derivative,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp),abs_of_pos (inv_pos.mpr positive)]
  apply max_le
  · calc
      _ ≤ ((s:ℝ)*slope)⁻¹ * (value:ℝ) :=
        mul_le_mul_of_nonneg_left (measured i z hz).1 (inv_pos.mpr hp).le
      _ = ((value:ℝ)/(s:ℝ)) / slope := by field_simp [s.property.ne',positive.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_left _ _) positive.le
  · calc
      _ ≤ slope⁻¹ * (deriv:ℝ) := mul_le_mul_of_nonneg_left (measured i z hz).2 (inv_pos.mpr positive).le
      _ = (deriv:ℝ) / slope := by rw [div_eq_mul_inv,mul_comm]
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) positive.le

/-- An original value and first-derivative price schedule pays the
canonical derivative account of the very same finite installation.
The stage slopes cancel separately, including on an empty prefix. -/
theorem physicalInstallationDerivativeCost_le_of_chart_bounds (A : BufferedScalarAtlas «ι» n M)
    (F : ℕ → M → Y) (m : ℕ) (width : ℕ → {r : ℝ // 0 < r}) (slope : ℕ → ℝ)
    (value deriv : ℕ → ℝ≥0) (smooth : ∀ j ≤ m, ContMDiff IM IY ∞ (F j))
    (positive : ∀ j < m, 0 < slope j)
    (measured : ∀ j < m, ∀ i z, z ∈ tsupport (A.cutoff i) →
      ‖(F (j+1)-F j) ((A.chart i).symm z)‖ ≤ value j ∧
      ‖fderiv ℝ ((F (j+1)-F j) ∘ ((A.chart i).symm : X → M)) z‖ ≤ deriv j) :
    Endpoint.installationDerivativeCost slope
      (fun j ↦ physicalInstallationNativeCost A (F (j+1)-F j) (width j) (slope j)) m ≤
      ∑ j ∈ Finset.range m, max ((value j:ℝ)/(width j:ℝ)) (deriv j:ℝ) := by
  apply Finset.sum_le_sum
  intro j hj
  have inPrefix := Finset.mem_range.mp hj
  have cost := physicalInstallationNativeCost_le_of_chart_bounds A (F (j+1)-F j)
    ((smooth (j+1) (by omega)).sub (smooth j inPrefix.le)) (width j) (positive j inPrefix)
    (value j) (deriv j) (measured j inPrefix)
  rw [mul_comm]
  exact (le_div_iff₀ (positive j inPrefix)).mp cost

/-- Buy an amplitude from the finite raw chart rates and the height
allowance before seeing the physical path, its widths or its slopes. -/
theorem exists_physicalInstallation_chart_amplitude (A : BufferedScalarAtlas «ι» n M)
    (m : ℕ) (rate : ℕ → ℝ≥0) {allowance : ℝ} (allow : 0 < allowance) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ a : ℝ≥0, (a:ℝ) ≤ cap →
      ∀ (F : ℕ → M → Y) (width : ℕ → {r : ℝ // 0 < r}) (slope : ℕ → ℝ),
        (∀ j ≤ m, ContMDiff IM IY ∞ (F j)) → (∀ j < m, 0 < slope j) →
        (∀ j < m, ∀ i z, z ∈ tsupport (A.cutoff i) →
          ‖(F (j+1)-F j) ((A.chart i).symm z)‖ ≤ (width j:ℝ) * ((a:ℝ) * rate j) ∧
          ‖fderiv ℝ ((F (j+1)-F j) ∘ ((A.chart i).symm : X → M)) z‖ ≤ (a:ℝ) * rate j) →
        Endpoint.installationDerivativeCost slope
          (fun j ↦ physicalInstallationNativeCost A (F (j+1)-F j) (width j) (slope j)) m ≤ allowance := by
  let total := ∑ j ∈ Finset.range m, (rate j:ℝ)
  have nonneg : 0 ≤ total := Finset.sum_nonneg (fun j _ ↦ (rate j).property)
  have den : 0 < 1+total := by linarith
  refine ⟨allowance/(1+total),div_pos allow den,?_⟩
  intro a small F width slope smooth pos raw
  let deriv : ℕ → NNReal := fun j ↦ a * rate j
  let value : ℕ → NNReal := fun j ↦
    ⟨(width j:ℝ)*(deriv j:ℝ), mul_nonneg (width j).property.le (deriv j).property⟩
  have estimate := physicalInstallationDerivativeCost_le_of_chart_bounds A F m width slope value deriv
    smooth pos raw
  have cancel (j : ℕ) : max ((value j:ℝ)/(width j:ℝ)) (deriv j:ℝ) = (a:ℝ) * rate j := by
    change max (((width j:ℝ)*((a:ℝ)*rate j))/(width j:ℝ)) ((a:ℝ)*rate j) = (a:ℝ)*rate j
    rw [show ((width j:ℝ)*((a:ℝ)*rate j))/(width j:ℝ) = (a:ℝ)*rate j by
      field_simp [(width j).property.ne'] <;> ring,max_self]
  calc
    _ ≤ _ := estimate
    _ = (a:ℝ)*total := by
      simp only [cancel,total,Finset.mul_sum]
    _ ≤ (a:ℝ)*(1+total) := mul_le_mul_of_nonneg_left (by linarith) a.property
    _ ≤ allowance := (le_div_iff₀ den).mp small

/-- Smoothness of the actual finite path supplies its native displacement
germs at the measured costs. Every germ uses the chart of a positive
partition summand and the very same increment as the finite history. -/
theorem physicalInstallationNativeSteps_of_smooth_prefix (A : BufferedScalarAtlas «ι» n M)
    (F : ℕ → M → Y) (m : ℕ) (width : ℕ → {r : ℝ // 0 < r}) (slope : ℕ → ℝ)
    (smooth : ∀ i ≤ m, ContMDiff IM IY ∞ (F i)) (nonzero : ∀ i < m, slope i ≠ 0) :
    Endpoint.FiniteInstallationNativeSteps A F m width slope
      (fun i ↦ physicalInstallationNativeCost A (F (i+1)-F i) (width i) (slope i)) := by
  classical
  intro j hj
  let f := F (j+1)-F j
  let s := width j
  let u := fun i ↦ Endpoint.nativeInstallationDisplacement f (A.chart i) 0 s (slope j)
  let scale := fun z : X ↦ (s:ℝ) • z
  let rescale := fun z : X ↦ (s:ℝ)⁻¹ • z
  let charge := fun i z ↦ max ‖u i (rescale z)‖ ‖fderiv ℝ (u i) (rescale z)‖
  let prices : Set ℝ := insert 0 (⋃ i : «ι», charge i '' tsupport (A.cutoff i))
  have hf : ContMDiff IM IY ∞ f := (smooth (j+1) (by omega)).sub (smooth j hj.le)
  have ds : ContDiff ℝ ∞ scale := ContDiff.const_smul (s:ℝ) contDiff_id
  have dr : Continuous rescale := (ContDiff.const_smul (s:ℝ)⁻¹ (contDiff_id : ContDiff ℝ ∞ (id : X → X))).continuous
  have compact : IsCompact prices := by
    apply IsCompact.insert
    apply isCompact_iUnion
    intro i
    let domain := scale ⁻¹' (A.chart i).target
    have op : IsOpen domain := (A.chart i).open_target.preimage ds.continuous
    have chart : ContDiffOn ℝ ∞ (f ∘ ((A.chart i).symm : X → M)) (A.chart i).target :=
      (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (A.smoothChart i))).contDiffOn
    have composed : ContDiffOn ℝ ∞ ((f ∘ ((A.chart i).symm : X → M)) ∘ scale) domain :=
      chart.comp ds.contDiffOn (fun _ h ↦ h)
    have hu : ContDiffOn ℝ ∞ (u i) domain := by
      have same : u i = fun y ↦ ((s:ℝ)*slope j)⁻¹ • ((f ∘ ((A.chart i).symm : X → M)) ∘ scale) y := by
        funext y
        change ((s:ℝ)*slope j)⁻¹ • f ((A.chart i).symm ((0:X)+(s:ℝ) • y)) =
          ((s:ℝ)*slope j)⁻¹ • f ((A.chart i).symm ((s:ℝ) • y))
        rw [zero_add]
      rw [same]
      exact composed.const_smul (((s:ℝ)*slope j)⁻¹)
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ (u i)) domain := hu.fderiv_of_isOpen op (by simp)
    have lands : MapsTo rescale (tsupport (A.cutoff i)) domain := by
      intro z hz
      change (s:ℝ) • ((s:ℝ)⁻¹ • z) ∈ (A.chart i).target
      simpa only [smul_smul,mul_inv_cancel₀ s.property.ne',one_smul] using A.supportCutoff i hz
    apply (A.compactCutoff i).image_of_continuousOn
    intro z hz
    exact Filter.Tendsto.max ((hu.continuousOn.comp dr.continuousOn lands).norm z hz)
      ((hd.continuousOn.comp dr.continuousOn lands).norm z hz)
  have paid : ∀ v ∈ prices, v ≤ sSup prices := fun _ hv ↦ le_csSup compact.bddAbove hv
  refine ⟨paid 0 (Set.mem_insert _ _),?_⟩
  intro x
  obtain ⟨i,hi⟩ := A.part.exists_pos_of_mem (Set.mem_univ x)
  have active : x ∈ tsupport (A.part i) := subset_tsupport _ hi.ne'
  have measured : A.chart i x ∈ tsupport (A.cutoff i) := by
    apply subset_tsupport
    change A.cutoff i (A.chart i x) ≠ 0
    have on : A.cutoff i (A.chart i x) = 1 := A.plateau i x active (Metric.mem_ball_self A.radius_pos)
    rw [on]
    exact one_ne_zero
  have member : x ∈ A.observationBody i := ⟨_,measured,(A.chart i).left_inv (A.subordinate i active)⟩
  have bound : charge i (A.chart i x) ≤ sSup prices :=
    paid _ (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i,⟨_,measured,rfl⟩⟩))
  refine ⟨Endpoint.installationDisplacementGerm_of_coordinates A f hf s (slope j) (sSup prices)
    (nonzero j hj) x i member 0 ?_ ?_⟩
  · simpa only [sub_zero] using (le_max_left _ _).trans bound
  · simpa only [sub_zero] using (le_max_right _ _).trans bound

/-- Construct a short embedding in the critical target with a fixed vertical
height. Both maps have injective differentials and the fixed readout of the
embedding agrees with that height at every point. -/
theorem exists_short_critical_seed_with_height (hn : 7 ≤ n) (g : Reference.Draft.Metric n M) :
    ∃ (seed : M → Y) (height : M → E ((n-2)*(n-1)/2)),
      Reference.criticalHeightReadout n hn ∘ seed = height ∧
      ContMDiff IM IY ∞ seed ∧ Topology.IsClosedEmbedding seed ∧
      (∀ x, Function.Injective (mfderiv IM IY seed x)) ∧
      (∀ x v, (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) seed x v v) ∧
      ContMDiff IM 𝓘(ℝ,E ((n-2)*(n-1)/2)) ∞ height ∧ Function.Injective height ∧
      ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,E ((n-2)*(n-1)/2)) height x) := by
  let project := Reference.criticalHeightReadout n hn
  obtain ⟨b,hb,embed,rank⟩ := Reference.heightExists_of_compact (n := n) (M := M)
  obtain ⟨t,ht,scaledSmooth,scaledRank,short⟩ := Reference.exists_scaled_short_immersion g b hb rank
  let scaled : M → E (2*n+1) := fun x ↦ t • b x
  let vertical := Reference.verticalHeightInclusion (Reference.Phase1Check.reference_inventory n hn).2.2.1
  let ambient := (Reference.criticalGraphCoordinates n hn).toLinearIsometry.comp
    ((Reference.graphRight (2*n-1) ((n-2)*(n-1)/2)).comp vertical)
  let seed := ambient ∘ scaled
  let height := vertical ∘ scaled
  have inject : Function.Injective scaled := fun x y h ↦ embed.injective ((smul_right_inj ht.ne').mp h)
  have smoothSeed : ContMDiff IM 𝓘(ℝ,Y) ∞ seed :=
    ambient.toContinuousLinearMap.contMDiff.comp scaledSmooth
  have smoothHeight : ContMDiff IM 𝓘(ℝ,E ((n-2)*(n-1)/2)) ∞ height :=
    vertical.toContinuousLinearMap.contMDiff.comp scaledSmooth
  have heightRank (x : M) : Function.Injective (mfderiv IM 𝓘(ℝ,E ((n-2)*(n-1)/2)) height x) :=
    Reference.injective_mfderiv_linear_isometry vertical (scaledSmooth.mdifferentiableAt (by simp)) (scaledRank x)
  have seedRank (x : M) : Function.Injective (mfderiv IM 𝓘(ℝ,Y) seed x) :=
    Reference.injective_mfderiv_linear_isometry ambient (scaledSmooth.mdifferentiableAt (by simp)) (scaledRank x)
  have reserve (x : M) (v : TangentSpace IM x) :
      (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) seed x v v := by
    change (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) (ambient ∘ scaled) x v v
    rw [Reference.inducedMetric_linear_isometry ambient (scaledSmooth.mdifferentiableAt (by simp))]
    exact short x v
  have read : project ∘ seed = height := by
    funext x
    change Reference.criticalHeightReadout n hn (Reference.criticalGraphCoordinates n hn
      (Reference.graphRight (2*n-1) ((n-2)*(n-1)/2) (vertical (scaled x)))) = vertical (scaled x)
    simp [Reference.criticalHeightReadout]
  exact ⟨seed,height,read,smoothSeed,smoothSeed.continuous.isClosedEmbedding (ambient.injective.comp inject),
    seedRank,reserve,smoothHeight,vertical.injective.comp inject,heightRank⟩

/-- Approximate the remaining horizontal metric from below while preserving
the prescribed height and at least half of the original metric. -/
theorem exists_small_residual_graph_with_metric_bounds (hn : 7 ≤ n) (g : Reference.Draft.Metric n M)
    (seed : M → Y) (H : M → E ((n-2)*(n-1)/2))
    (read : Reference.criticalHeightReadout n hn ∘ seed = H)
    (smooth : ContMDiff IM IY ∞ seed)
    (short : ∀ x v, (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) seed x v v)
    (heightSmooth : ContMDiff IM 𝓘(ℝ,E ((n-2)*(n-1)/2)) ∞ H) :
    ∀ η : ℝ, 0 < η → ∃ Fstar : M → Y, ContMDiff IM IY ∞ Fstar ∧
      Reference.criticalHeightReadout n hn ∘ Fstar = H ∧
      ∀ x v, |originalResidual g Fstar x v v| ≤ η*g.inner x v v ∧
        (1/2:ℝ)*g.inner x v v ≤ inducedMetric (I := IM) Fstar x v v ∧
        inducedMetric (I := IM) Fstar x v v ≤ g.inner x v v := by
  let project := Reference.criticalHeightReadout n hn
  obtain ⟨B,hB,gram⟩ := Reference.exists_smooth_height_gram H heightSmooth
  have upper (x : M) (v : TangentSpace IM x) : B x v v ≤ (1/2:ℝ)*g.inner x v v := by
    have hgrad : mvfderiv IM H x v = project (mvfderiv IM seed x v) := by
      rw [← read, Reference.mvfderiv_linear_postcomp project (smooth.mdifferentiableAt (by simp))] <;> rfl
    have hnorm : ‖mvfderiv IM H x v‖ ≤ ‖mvfderiv IM seed x v‖ := by
      rw [hgrad]
      exact (project.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (Reference.criticalHeightReadout_norm_le n hn))
    have hgram : inducedMetric (I := IM) H x v v ≤ inducedMetric (I := IM) seed x v v := by
      change inner ℝ (mvfderiv IM H x v) (mvfderiv IM H x v) ≤
        inner ℝ (mvfderiv IM seed x v) (mvfderiv IM seed x v)
      simpa only [real_inner_self_eq_norm_sq] using
        (show ‖mvfderiv IM H x v‖^2 ≤ ‖mvfderiv IM seed x v‖^2 from
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    rw [gram x v v]
    linarith only [hgram,short x v]
  let reserved := Reference.subtractMetricDebit g B hB (by norm_num : (1/2:ℝ) < 1) upper
  have below (x : M) (v : TangentSpace IM x) : reserved.inner x v v ≤ g.inner x v v := by
    change g.inner x v v - B x v v ≤ g.inner x v v
    apply sub_le_self
    rw [gram x v v]
    change 0 ≤ inner ℝ (mvfderiv IM H x v) (mvfderiv IM H x v)
    rw [real_inner_self_eq_norm_sq]
    positivity
  obtain ⟨_,_,approx⟩ := Reference.exists_c1_reference (by omega : 3 ≤ n) reserved
  obtain ⟨A₀,C,hA₀,_,buy⟩ := approx 0 le_rfl
  intro η hη
  let tol := min η (1/2:ℝ)
  have tol_pos : 0 < tol := lt_min hη (by norm_num)
  obtain ⟨u,hu,_,gap,_,_⟩ := buy (A₀/2) (half_pos hA₀) (half_lt_self hA₀) reserved
    (fun x v ↦ by simp) tol tol_pos
  let graph := Reference.referenceGraph u H 1
  let coordinates := (Reference.criticalGraphCoordinates n hn).toLinearIsometry
  let Fstar := coordinates ∘ graph
  have smoothGraph := Reference.contMDiff_referenceGraph hu heightSmooth (1:ℝ)
  refine ⟨Fstar,coordinates.toContinuousLinearMap.contMDiff.comp smoothGraph,?_,?_⟩
  · funext x
    change (Reference.criticalHeightReadout n hn)
      ((Reference.criticalGraphCoordinates n hn) (Reference.referenceGraph u H 1 x)) = H x
    simpa only [one_smul] using Reference.criticalHeightReadout_graph hn u H 1 x
  · intro x v
    have added : inducedMetric (I := IM) Fstar x v v =
        inducedMetric (I := IM) u x v v + B x v v := by
      rw [gram x v v]
      calc
        _ = inducedMetric (I := IM) graph x v v :=
          Reference.inducedMetric_linear_isometry coordinates (smoothGraph.mdifferentiableAt (by simp)) v v
        _ = _ := by
          simpa only [one_pow,one_mul] using
            (Reference.inducedMetric_referenceGraph (hu.mdifferentiableAt (by simp))
              (heightSmooth.mdifferentiableAt (by simp)) (1:ℝ) v v)
    have residual : originalResidual g Fstar x v v =
        reserved.inner x v v - inducedMetric (I := IM) u x v v := by
      change g.inner x v v - inducedMetric (I := IM) Fstar x v v =
        (g.inner x v v - B x v v) - inducedMetric (I := IM) u x v v
      rw [added]
      ring
    have defect : 0 ≤ originalResidual g Fstar x v v ∧
        originalResidual g Fstar x v v ≤ tol*g.inner x v v := by
      rw [residual]
      by_cases hv : v = 0
      · subst v
        simp [inducedMetric]
      · obtain ⟨positive,small⟩ := gap x v hv
        exact ⟨positive.le,small.le.trans (mul_le_mul_of_nonneg_left (below x v) tol_pos.le)⟩
    have hg : 0 ≤ g.inner x v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (g.pos x v hv).le
    rw [abs_of_nonneg defect.1]
    refine ⟨defect.2.trans (mul_le_mul_of_nonneg_right (show tol ≤ η from min_le_left _ _) hg),?_⟩
    have half := defect.2.trans
      (mul_le_mul_of_nonneg_right (show tol ≤ (1/2:ℝ) from min_le_right _ _) hg)
    have nonnegative := defect.1
    change g.inner x v v - inducedMetric (I := IM) Fstar x v v ≤ (1/2:ℝ)*g.inner x v v at half
    change 0 ≤ g.inner x v v - inducedMetric (I := IM) Fstar x v v at nonnegative
    constructor <;> linarith only [half,nonnegative]

/-- Keep the specified height of a short seed and approximate the remaining
metric in the horizontal coordinates to any purchased positive tolerance. -/
theorem exists_small_residual_graph_of_short_seed (hn : 7 ≤ n) (g : Reference.Draft.Metric n M)
    (seed : M → Y) (H : M → E ((n-2)*(n-1)/2))
    (read : Reference.criticalHeightReadout n hn ∘ seed = H)
    (smooth : ContMDiff IM IY ∞ seed)
    (short : ∀ x v, (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) seed x v v)
    (heightSmooth : ContMDiff IM 𝓘(ℝ,E ((n-2)*(n-1)/2)) ∞ H) :
    ∀ η : ℝ, 0 < η → ∃ Fstar : M → Y, ContMDiff IM IY ∞ Fstar ∧
      Reference.criticalHeightReadout n hn ∘ Fstar = H ∧
      ∀ x v, |originalResidual g Fstar x v v| ≤ η*g.inner x v v := by
  intro η hη
  obtain ⟨Fstar,regular,height,prices⟩ :=
    exists_small_residual_graph_with_metric_bounds hn g seed H read smooth short heightSmooth η hη
  exact ⟨Fstar,regular,height,fun x v ↦ (prices x v).1⟩

section InitialReferenceJets

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) runInitialFormSeminorm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] : SeminormedAddCommGroup (ChartForm V) :=
  inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] (V →L[ℝ] ℝ)))

/-- The entrance tensor pays the normalized original demand of the same
map on its native observation set, at every receiving width at most one. -/
theorem PhysicalEntryAtScale.originalTransferDemand_jet {A : BufferedScalarAtlas «ι» n M}
    {c : «ι» → X} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1} {B : ℕ → TransferBlock}
    {g : Reference.Draft.Metric n M} {Fstar : M → Y} {μ h : ℝ} {hp : 0 < h} {hsmall : h < 1}
    {threshold : ℕ → ℝ} {ρ : ℝ} {J N : ℕ}
    (entry : PhysicalEntryAtScale A c s hs B g Fstar μ h hp hsmall threshold ρ J)
    (smooth : ContMDiff IM IY ∞ Fstar) (i : «ι») (v : {r : ℝ // 0 < r}) (hv : (v : ℝ) ≤ 1)
    (order : N ≤ J) :
    let e := A.nativeCharts c s i
    ForcingJet N v e.target (A.observationSet c s i)
      (chartTensorField e (originalTransferDemand g Fstar ((s : ℝ)*μ) h).val) 1 := by
  intro e
  have maximal : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    (TransferAtlas.ofBufferedScalarAtlas A c s hs).maximal i
  have regular : ContDiffOn ℝ ∞
      (chartTensorField e (originalTransferDemand g Fstar ((s : ℝ)*μ) h).val) e.target := by
    change ContDiffOn ℝ ∞ (chartTensorField e (h⁻¹ • ((((s : ℝ)*μ)^2)⁻¹ • originalResidual g Fstar))) e.target
    rw [chartTensorField_smul,chartTensorField_smul]
    exact ((chartTensorField_originalResidual_contDiffOn e maximal g Fstar smooth).const_smul
      ((((s : ℝ)*μ)^2)⁻¹)).const_smul (h⁻¹ : ℝ)
  refine ⟨regular,regular.of_le (by simp),zero_le_one,?_⟩
  intro k hk y hy
  have physical : c i + (s:ℝ) • y ∈ tsupport (A.cutoff i) := by
    change y ∈ tsupport (nativeOuterCutoff (A.cutoff i) (c i) s) at hy
    rwa [nativeOuterCutoff_tsupport] at hy
  have target : y ∈ e.target := A.supportCutoff i physical
  rw [normalizedTransferDemand_jet_eq g Fstar ((s : ℝ)*μ) smooth e maximal y target k (v : ℝ) hp]
  apply (div_le_iff₀ hp).2
  rw [one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ v.property.le hv)).trans
    (entry.tensor i y hy k (hk.trans order))

/-- The actual first block and its analytic cap buy the initial graph. Every
completion with that same block uses the same graph, entrance and material
radius. The completion and its later prices may depend on those choices. -/
theorem exists_short_seed_guarded_run_with_late_blocks (hn : 7 ≤ n)
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let project := Reference.criticalHeightReadout n hn
    ∃ refUpper refFloor : ℝ, 0 < refUpper ∧ 0 < refFloor ∧
    ∃ (seed : M → Y) (H : M → E ((n-2)*(n-1)/2)), project ∘ seed = H ∧
      ContMDiff IM IY ∞ seed ∧ Topology.IsClosedEmbedding seed ∧
      (∀ x, Function.Injective (mfderiv IM IY seed x)) ∧
      (∀ x v, (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) seed x v v) ∧
      ContMDiff IM 𝓘(ℝ,E ((n-2)*(n-1)/2)) ∞ H ∧ Function.Injective H ∧
      (∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,E ((n-2)*(n-1)/2)) H x)) ∧
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins H d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ (firstBlock : TransferBlock) (firstCap : ℝ) (positive : 0 < firstCap),
        let h := physicalInitialAmplitude A (fun _ ↦ firstBlock) (fun _ ↦ firstCap) ρ hρ
        let hp : 0 < h := (physicalInitialAmplitude_spec A (fun _ ↦ firstBlock) (fun _ ↦ firstCap) ρ hρ
          (fun _ ↦ positive)).1
        let hsmall : h < 1 := (physicalInitialAmplitude_spec A (fun _ ↦ firstBlock) (fun _ ↦ firstCap)
          ρ hρ (fun _ ↦ positive)).2.1.trans_lt (by norm_num)
        ∃ η : ℝ, 0 < η ∧ ∃ Fstar : M → Y, ContMDiff IM IY ∞ Fstar ∧ project ∘ Fstar = H ∧
          (∀ x v, |originalResidual g Fstar x v v| ≤ η*g.inner x v v) ∧
          (∀ x v, (1/2:ℝ)*g.inner x v v ≤ inducedMetric (I := IM) Fstar x v v ∧
            inducedMetric (I := IM) Fstar x v v ≤ g.inner x v v) ∧
          ∀ J : ℕ, ∀ cap : ℝ, 0 < cap → ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
            ∀ c : «ι» → X,
            (∀ i, ∀ y ∈ A.observationSet c s i,
              let native := nativePosition (Fstar ∘ ((A.chart i).symm : X → M)) (c i) s
              fderiv ℝ native y ∈ FirstJetClass.firstJets refUpper refFloor ∧
                (∀ k, 2 ≤ k → k ≤ max J firstBlock.grade → ‖iteratedFDeriv ℝ k native y‖ ≤ h) ∧
                ∀ k, 1 ≤ k → k ≤ max J firstBlock.grade →
                  ‖iteratedFDeriv ℝ k (fun z ↦ chartTensorField (A.chart i) (originalResidual g Fstar)
                    (c i + (s:ℝ) • z)) y‖ ≤ h) ∧
            ∀ (B : ℕ → TransferBlock) (analytic : ℕ → ℝ), B 0 = firstBlock → analytic 0 = firstCap →
            let threshold := physicalUniformThreshold A B analytic ρ hρ
            physicalInitialAmplitude A B analytic ρ hρ = h ∧
            PhysicalEntryAtScale A c s hs B g Fstar 1 h hp hsmall threshold ρ (max J firstBlock.grade) ∧
            ∀ (β : ℕ → ℝ), (∀ r, (B r).grade = Checks.outputGrade (blockExponent r)) →
            (∀ r, (B r).ε = blockExponent r/2048) → (∀ r, 0 < analytic r) →
            (∀ r, 0 ≤ β r) → (∀ r, 2*β r ≤ blockExponent r/4096) →
            (∀ r i z, z ∈ A.observationSet c s i → ExitObservation
              (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B r) (B (r+1)).grade (A.nativeCharts c s i) z) →
            GuardedPhysicalQuarticPackets A c s hs B g Fstar 1 β threshold ρ upper floor project d
              ((cb/2)/2) ((db/2)/2) →
            let σ := (s : ℝ)
            ∃ (entry : ℕ → ℕ) (state : ℕ → State), entry 0 = 0 ∧ StrictMono entry ∧
              state 0 = PhysicalIterationState.first h hp hsmall ∧
              (∀ j, PhysicalFiniteStep A c s hs B g Fstar σ β threshold ρ
                (stageIndex entry j) (state j) (state (j+1))) ∧
              (∀ j, ‖(state j).low A c s‖ < ρ/4) ∧
              let maps := fun j ↦ installedPosition Fstar (state j).position σ
              let moves := fun j ↦ σ • PhysicalIterationState.move (state j) (state (j+1))
              let P := fun x ↦ maps 0 x + ∑' j, moves j x
              let t := fun j ↦ ((B (stageIndex entry j)).velocityPrice : ℝ)*(state j).amplitude^(1/3 : ℝ)
              let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
              let price := physicalRunMetricPrice A auxiliary
              Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                PhysicalRunHeightConvergence (fun j ↦ project ∘ maps j) (project ∘ P) d tail
                  (‖project‖*price) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let project := Reference.criticalHeightReadout n hn
  obtain ⟨refUpper,hUpper,refFloor,hFloor,first⟩ :=
    NativeEllipticity.exists_finite_native_firstJetClass g A.chart A.smoothChart
      (fun i ↦ tsupport (A.cutoff i)) A.compactCutoff A.supportCutoff
  obtain ⟨seed,H,read,smoothSeed,embed,rank,short,heightSmooth,injective,immersion⟩ :=
    exists_short_critical_seed_with_height hn g
  obtain ⟨cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,run⟩ :=
    exists_guarded_quartic_run_with_metric A hA g auxiliary project H
      (heightSmooth.of_le (by simp)) injective immersion
  obtain ⟨C,hC,chartPrice⟩ := exists_initial_physical_metric_price A g
  refine ⟨refUpper,refFloor,hUpper,hFloor,seed,H,read,smoothSeed,embed,rank,short,heightSmooth,injective,immersion,
    cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,?_⟩
  intro firstBlock firstCap positive h hp hsmall
  let P := max 1 C
  have hP : 0 < P := zero_lt_one.trans_le (le_max_left _ _)
  have denom : 0 < 2*P^2 := mul_pos (by norm_num) (sq_pos_of_pos hP)
  let η := h / (2*P^2)
  have hη : 0 < η := div_pos hp denom
  obtain ⟨Fstar,smooth,height,metric⟩ :=
    exists_small_residual_graph_with_metric_bounds hn g seed H read smoothSeed short heightSmooth η hη
  have accurate := fun x v ↦ (metric x v).1
  have relative (x : M) (v : TangentSpace IM x) :
      |originalResidual g Fstar x v v| ≤ (1/2:ℝ)*g.inner x v v := by
    obtain ⟨lower,upper⟩ := (metric x v).2
    change |g.inner x v v - inducedMetric (I := IM) Fstar x v v| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr upper)]
    linarith only [lower]
  have squareBound : C ^ 2 ≤ P ^ 2 := (sq_le_sq₀ hC.le hP.le).mpr (le_max_right _ _)
  have paid : η * C ^ 2 ≤ h := calc
    η * C ^ 2 ≤ η*(2*P^2) := mul_le_mul_of_nonneg_left (by linarith only [squareBound,sq_nonneg P]) hη.le
    _ = h := div_mul_cancel₀ h denom.ne'
  have zeroOrder := chartPrice Fstar 1 η h hη.le hp.le paid
    (fun x v ↦ by simpa only [one_pow,div_one] using accurate x v)
  obtain ⟨installed,_,_,_,_,_⟩ := exists_physicalInstallationTo_of_preserved_height auxiliary project H
    (fun _ ↦ Fstar) 0 (half_pos margins.1).le (show 0 ≤ db/4 by linarith [margins.2.1]) (fun _ _ ↦ height)
  refine ⟨η,hη,Fstar,smooth,height,accurate,fun x v ↦ (metric x v).2,?_⟩
  intro J cap hcap
  let early := physicalUniformThreshold A (fun _ ↦ firstBlock) (fun _ ↦ firstCap) ρ hρ
  have fits : h ≤ early 0 :=
    (physicalInitialAmplitude_spec A (fun _ ↦ firstBlock) (fun _ ↦ firstCap) ρ hρ (fun _ ↦ positive)).2.2
  obtain ⟨δ,hδ,size,unit,entrances⟩ := exists_radius_physicalBlockEntrance A (fun _ ↦ firstBlock)
    g Fstar smooth 1 h zero_lt_one hp hsmall early ρ fits (max J firstBlock.grade)
    (le_max_right _ _) zeroOrder cap hcap
  let s : {r : ℝ // 0 < r} := ⟨δ,hδ⟩
  refine ⟨s,size,unit,?_⟩
  intro c
  have observed := entrances s le_rfl c unit
  constructor
  · intro i y hy native
    have physical : c i + (s:ℝ) • y ∈ tsupport (A.cutoff i) := by
      change y ∈ tsupport (nativeOuterCutoff (A.cutoff i) (c i) s) at hy
      rwa [nativeOuterCutoff_tsupport] at hy
    refine ⟨first Fstar smooth relative i (c i) s y physical,?_,?_⟩
    · intro k hk hJ
      simpa only [div_one] using observed.referencePosition i y hy k hk hJ
    · intro k _ hJ
      have jet := observed.tensor i y hy k hJ
      change ‖iteratedFDeriv ℝ k (chartHistoryTensor g ((s:ℝ)*1) Fstar
        (nativeChart (A.chart i) (c i) s)) y‖ ≤ h at jet
      rw [physicalMultiplier_nativeHistory_jet g Fstar 1 (A.chart i) (A.smoothChart i) (c i) s
        (A.supportCutoff i physical) k] at jet
      simpa only [chartHistoryTensor,one_pow,inv_one,one_smul] using jet
  · intro B analytic sameBlock sameCap threshold
    have sameHeight : physicalInitialAmplitude A B analytic ρ hρ = h :=
      physicalInitialAmplitude_initial_congr A B (fun _ ↦ firstBlock) analytic (fun _ ↦ firstCap) ρ hρ
        sameBlock sameCap
    have transported : PhysicalEntryAtScale A c s unit B g Fstar 1 h hp hsmall threshold ρ
        (max J firstBlock.grade) := by
      refine ⟨?_,observed.tensor,observed.referencePosition⟩
      simpa only [BlockEntrance,PhysicalIterationStandard,threshold,early,physicalUniformThreshold,
        sameBlock,sameCap] using observed.entrance
    refine ⟨sameHeight,transported,?_⟩
    intro β grades exponents ha hβ0 hβ observe packets
    simpa only [mul_one] using
      run B grades exponents β analytic ha hβ0 hβ c s unit observe 1 zero_lt_one le_rfl Fstar smooth
        installed relative h hp hsmall transported.entrance packets

/-- The first derivative class is fixed by the metric and atlas. After the
graph and a finite order are known, one smaller radius pays its higher
derivatives on every observed chart and is used in the guarded run. -/
theorem exists_short_seed_guarded_run_with_initial_jet_bounds (hn : 7 ≤ n)
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let project := Reference.criticalHeightReadout n hn
    ∃ refUpper refFloor : ℝ, 0 < refUpper ∧ 0 < refFloor ∧
    ∃ (seed : M → Y) (H : M → E ((n-2)*(n-1)/2)), project ∘ seed = H ∧
      ContMDiff IM IY ∞ seed ∧ Topology.IsClosedEmbedding seed ∧
      (∀ x, Function.Injective (mfderiv IM IY seed x)) ∧
      (∀ x v, (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) seed x v v) ∧
      ContMDiff IM 𝓘(ℝ,E ((n-2)*(n-1)/2)) ∞ H ∧ Function.Injective H ∧
      (∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,E ((n-2)*(n-1)/2)) H x)) ∧
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins H d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ comparison velocity : ℕ → ℝ≥0, ∃ B : ℕ → TransferBlock,
        (∀ r, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
          (B r).comparisonPrice = comparison r ∧ (B r).velocityPrice = velocity r) ∧
        ∀ (β analytic : ℕ → ℝ) (ha : ∀ r, 0 < analytic r) (hβ0 : ∀ r, 0 ≤ β r)
        (hβ : ∀ r, 2*β r ≤ blockExponent r/4096),
        let threshold := physicalUniformThreshold A B analytic ρ hρ
        let h := physicalInitialAmplitude A B analytic ρ hρ
        let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
        let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (by norm_num)
        ∃ η : ℝ, 0 < η ∧ ∃ Fstar : M → Y, ContMDiff IM IY ∞ Fstar ∧ project ∘ Fstar = H ∧
          (∀ x v, |originalResidual g Fstar x v v| ≤ η*g.inner x v v) ∧
          (∀ x v, (1/2:ℝ)*g.inner x v v ≤ inducedMetric (I := IM) Fstar x v v ∧
            inducedMetric (I := IM) Fstar x v v ≤ g.inner x v v) ∧
          ∀ J : ℕ, ∀ cap : ℝ, 0 < cap → ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
            ∀ c : «ι» → X,
            (∀ i, ∀ y ∈ A.observationSet c s i,
              let native := nativePosition (Fstar ∘ ((A.chart i).symm : X → M)) (c i) s
              fderiv ℝ native y ∈ FirstJetClass.firstJets refUpper refFloor ∧
                (∀ k, 2 ≤ k → k ≤ max J (B 0).grade → ‖iteratedFDeriv ℝ k native y‖ ≤ h) ∧
                ∀ k, 1 ≤ k → k ≤ max J (B 0).grade →
                  ‖iteratedFDeriv ℝ k (fun z ↦ chartTensorField (A.chart i) (originalResidual g Fstar)
                    (c i + (s:ℝ) • z)) y‖ ≤ h) ∧
            (GuardedPhysicalQuarticPackets A c s hs B g Fstar 1 β threshold ρ upper floor project d
              ((cb/2)/2) ((db/2)/2) →
            let σ := (s : ℝ)
            ∃ (entry : ℕ → ℕ) (state : ℕ → State), entry 0 = 0 ∧ StrictMono entry ∧
              state 0 = PhysicalIterationState.first h hp hsmall ∧
              (∀ j, PhysicalFiniteStep A c s hs B g Fstar σ β threshold ρ
                (stageIndex entry j) (state j) (state (j+1))) ∧
              (∀ j, ‖(state j).low A c s‖ < ρ/4) ∧
              let maps := fun j ↦ installedPosition Fstar (state j).position σ
              let moves := fun j ↦ σ • PhysicalIterationState.move (state j) (state (j+1))
              let P := fun x ↦ maps 0 x + ∑' j, moves j x
              let t := fun j ↦ ((B (stageIndex entry j)).velocityPrice : ℝ)*(state j).amplitude^(1/3 : ℝ)
              let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
              let price := physicalRunMetricPrice A auxiliary
              Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                PhysicalRunHeightConvergence (fun j ↦ project ∘ maps j) (project ∘ P) d tail
                  (‖project‖*price) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2)) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨refUpper,refFloor,hUpper,hFloor,seed,H,read,smoothSeed,embed,rank,short,heightSmooth,injective,
    immersion,cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,prepare⟩ :=
    exists_short_seed_guarded_run_with_late_blocks hn A hA g auxiliary
  refine ⟨refUpper,refFloor,hUpper,hFloor,seed,H,read,smoothSeed,embed,rank,short,heightSmooth,injective,immersion,
    cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,?_⟩
  intro comparison velocity
  obtain ⟨B,prices,observe⟩ := exists_physicalBlockFamily A comparison velocity
  refine ⟨B,prices,?_⟩
  intro β analytic ha hβ0 hβ threshold h hp hsmall
  obtain ⟨η,hη,Fstar,smooth,height,accurate,metric,scales⟩ := prepare (B 0) (analytic 0) (ha 0)
  refine ⟨η,hη,Fstar,smooth,height,accurate,metric,?_⟩
  intro J cap hcap
  obtain ⟨s,hsCap,hs,centers⟩ := scales J cap hcap
  refine ⟨s,hsCap,hs,?_⟩
  intro c
  obtain ⟨jets,tails⟩ := centers c
  obtain ⟨_,_,run⟩ := tails B analytic rfl rfl
  exact ⟨jets,run β (fun r ↦ (prices r).1) (fun r ↦ (prices r).2.1) ha hβ0 hβ (observe c s hs)⟩

end InitialReferenceJets

/-- The guarded run uses the radius of its initial block and the same smooth graph. -/
theorem exists_short_seed_small_residual_guarded_quartic_run_with_metric (hn : 7 ≤ n)
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let project := Reference.criticalHeightReadout n hn
    ∃ (seed : M → Y) (H : M → E ((n-2)*(n-1)/2)), project ∘ seed = H ∧
      ContMDiff IM IY ∞ seed ∧ Topology.IsClosedEmbedding seed ∧
      (∀ x, Function.Injective (mfderiv IM IY seed x)) ∧
      (∀ x v, (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) seed x v v) ∧
      ContMDiff IM 𝓘(ℝ,E ((n-2)*(n-1)/2)) ∞ H ∧ Function.Injective H ∧
      (∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,E ((n-2)*(n-1)/2)) H x)) ∧
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins H d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ comparison velocity : ℕ → ℝ≥0, ∃ B : ℕ → TransferBlock,
        (∀ r, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
          (B r).comparisonPrice = comparison r ∧ (B r).velocityPrice = velocity r) ∧
        ∀ (β analytic : ℕ → ℝ) (ha : ∀ r, 0 < analytic r) (hβ0 : ∀ r, 0 ≤ β r)
        (hβ : ∀ r, 2*β r ≤ blockExponent r/4096),
        let threshold := physicalUniformThreshold A B analytic ρ hρ
        let h := physicalInitialAmplitude A B analytic ρ hρ
        let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
        let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (by norm_num)
        ∃ η : ℝ, 0 < η ∧ ∃ Fstar : M → Y, ContMDiff IM IY ∞ Fstar ∧ project ∘ Fstar = H ∧
          (∀ x v, |originalResidual g Fstar x v v| ≤ η*g.inner x v v) ∧
          ∀ cap : ℝ, 0 < cap → ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
            ∀ c : «ι» → X,
            GuardedPhysicalQuarticPackets A c s hs B g Fstar 1 β threshold ρ upper floor project d
              ((cb/2)/2) ((db/2)/2) →
            let σ := (s : ℝ)
            ∃ (entry : ℕ → ℕ) (state : ℕ → State), entry 0 = 0 ∧ StrictMono entry ∧
              state 0 = PhysicalIterationState.first h hp hsmall ∧
              (∀ j, PhysicalFiniteStep A c s hs B g Fstar σ β threshold ρ
                (stageIndex entry j) (state j) (state (j+1))) ∧
              (∀ j, ‖(state j).low A c s‖ < ρ/4) ∧
              let maps := fun j ↦ installedPosition Fstar (state j).position σ
              let moves := fun j ↦ σ • PhysicalIterationState.move (state j) (state (j+1))
              let P := fun x ↦ maps 0 x + ∑' j, moves j x
              let t := fun j ↦ ((B (stageIndex entry j)).velocityPrice : ℝ)*(state j).amplitude^(1/3 : ℝ)
              let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
              let price := physicalRunMetricPrice A auxiliary
              Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                PhysicalRunHeightConvergence (fun j ↦ project ∘ maps j) (project ∘ P) d tail
                  (‖project‖*price) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨_,_,_,_,seed,H,read,smoothSeed,embed,rank,short,heightSmooth,injective,immersion,
    cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,prices⟩ :=
    exists_short_seed_guarded_run_with_initial_jet_bounds hn A hA g auxiliary
  refine ⟨seed,H,read,smoothSeed,embed,rank,short,heightSmooth,injective,immersion,
    cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,?_⟩
  intro comparison velocity
  obtain ⟨B,shape,blocks⟩ := prices comparison velocity
  refine ⟨B,shape,?_⟩
  intro β analytic ha hβ0 hβ threshold h hp hsmall
  obtain ⟨η,hη,Fstar,smooth,height,accurate,_,run⟩ := blocks β analytic ha hβ0 hβ
  refine ⟨η,hη,Fstar,smooth,height,accurate,?_⟩
  intro cap hcap
  obtain ⟨s,hcap',hs,atCenter⟩ := run (B 0).grade cap hcap
  exact ⟨s,hcap',hs,fun c ↦ (atCenter c).2⟩

private def seededInstallationPath {V : Type*} (seed : M → V) (later : ℕ → M → V) : ℕ → M → V
  | 0 => seed
  | i + 1 => later i

/-- Run the guarded iteration from the actual short critical seed. The
finite path supplies only its later smooth maps, and the measured costs
of their actual differences supply every native displacement germ. -/
theorem exists_short_seed_native_installation_run_with_metric (hn : 7 ≤ n)
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let project := Reference.criticalHeightReadout n hn
    ∃ seed : M → Y, ContMDiff IM IY ∞ seed ∧ Topology.IsClosedEmbedding seed ∧
      (∀ x, Function.Injective (mfderiv IM IY seed x)) ∧
      (∀ x v, (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) seed x v v) ∧
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins (project ∘ seed) d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ (B : ℕ → TransferBlock) (grades : ∀ r, (B r).grade = Checks.outputGrade (blockExponent r))
        (heps : ∀ r, (B r).ε = blockExponent r/2048)
        (β analytic : ℕ → ℝ) (ha : ∀ r, 0 < analytic r) (hβ0 : ∀ r, 0 ≤ β r)
        (hβ : ∀ r, 2*β r ≤ blockExponent r/4096),
        let threshold := physicalUniformThreshold A B analytic ρ hρ
        let h := physicalInitialAmplitude A B analytic ρ hρ
        let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
        let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (by norm_num)
        ∃ η allowance : ℝ, 0 < η ∧ 0 < allowance ∧ ∀ (later : ℕ → M → Y)
          (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
          (width : ℕ → {r : ℝ // 0 < r}) (slope : ℕ → ℝ) (m J : ℕ) (μ : ℝ),
          (∀ i < m, ContMDiff IM IY ∞ (later i)) → (B 0).grade ≤ J →
          0 < μ → μ ≤ 1 → (∀ i < m, 0 < slope i) → (∀ i < m, (width i : ℝ) ≤ 1) →
          Endpoint.installationDerivativeCost slope
            (fun i ↦ physicalInstallationNativeCost A
              (seededInstallationPath seed later (i+1) - seededInstallationPath seed later i) (width i) (slope i))
            m ≤ allowance →
          (∀ x p, |(originalResidual g (seededInstallationPath seed later 0) x p p -
              ∑ i ∈ Finset.range m, debit i x p p)/μ^2| ≤ η*g.inner x p p) →
          (∀ i < m, ∀ x p, |ActualMetricHistory.stageError (seededInstallationPath seed later) debit slope i x p p| ≤
            initialStageTolerance μ slope m η i*g.inner x p p) →
          ∃ I : Endpoint.FiniteInstallationTo auxiliary (project ∘ seededInstallationPath seed later 0)
              project (seededInstallationPath seed later m) (cb/2) (db/4),
            I.K = m ∧ I.F = seededInstallationPath seed later ∧
            I.U = (fun j ↦ seededInstallationPath seed later (j+1) - seededInstallationPath seed later j) ∧
            ∀ cap : ℝ, 0 < cap → ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
              ∀ c : «ι» → X,
              (∀ r i z, z ∈ A.observationSet c s i → ExitObservation
                (TransferAtlas.ofBufferedScalarAtlas A c s hs) (B r) (B (r+1)).grade (A.nativeCharts c s i) z) →
              GuardedPhysicalQuarticPackets A c s hs B g (seededInstallationPath seed later m)
                μ β threshold ρ upper floor project d ((cb/2)/2) ((db/2)/2) →
              let σ := (s : ℝ)*μ
              ∃ (entry : ℕ → ℕ) (state : ℕ → State), entry 0 = 0 ∧ StrictMono entry ∧
                state 0 = PhysicalIterationState.first h hp hsmall ∧
                (∀ j, PhysicalFiniteStep A c s hs B g (seededInstallationPath seed later m) σ β threshold ρ
                  (stageIndex entry j) (state j) (state (j+1))) ∧
                (∀ j, ‖(state j).low A c s‖ < ρ/4) ∧
                let maps := fun j ↦ installedPosition (seededInstallationPath seed later m) (state j).position σ
                let moves := fun j ↦ σ • PhysicalIterationState.move (state j) (state (j+1))
                let P := fun x ↦ maps 0 x + ∑' j, moves j x
                let t := fun j ↦ ((B (stageIndex entry j)).velocityPrice : ℝ)*(state j).amplitude^(1/3 : ℝ)
                let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
                let price := physicalRunMetricPrice A auxiliary
                Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                  PhysicalRunHeightConvergence (fun j ↦ project ∘ maps j) (project ∘ P) d tail
                    (‖project‖*(price*μ)) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  let project := Reference.criticalHeightReadout n hn
  obtain ⟨seed,height,read,smoothSeed,embedded,rank,short,smoothHeight,injective,immersion⟩ :=
    exists_short_critical_seed_with_height hn g
  obtain ⟨cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,run⟩ :=
    exists_native_installation_guarded_quartic_run_with_metric A hA g auxiliary project height
      (smoothHeight.of_le (by simp)) injective immersion
  refine ⟨seed,smoothSeed,embedded,rank,short,cb,db,upper,floor,ρ,?_,hu,hf,hρ,hρ1,?_⟩
  · rw [read]
    exact margins
  intro B grades heps β analytic ha hβ0 hβ threshold h hp hsmall
  obtain ⟨η,allowance,hη,allow,install⟩ := run B grades heps β analytic ha hβ0 hβ
  refine ⟨η,allowance,hη,allow,?_⟩
  intro later debit width slope m J μ
  dsimp only
  intro regular grade hμ hμ1 slopes widths paid source errors
  let F : ℕ → M → Y := seededInstallationPath seed later
  let cost := fun i ↦ physicalInstallationNativeCost A (F (i+1)-F i) (width i) (slope i)
  have prefixSmooth : ∀ i ≤ m, ContMDiff IM IY ∞ (F i) := fun i hi ↦
    Nat.casesOn (motive := fun i ↦ i ≤ m → ContMDiff IM IY ∞ (F i)) i
      (fun _ ↦ smoothSeed) (fun k hk ↦ regular k (Nat.lt_of_succ_le hk)) hi
  have steps := physicalInstallationNativeSteps_of_smooth_prefix A F m width slope prefixSmooth
    (fun j hj ↦ (slopes j hj).ne')
  exact install F debit width slope cost m J μ read smoothSeed grade hμ hμ1 slopes widths steps paid source errors

/-- Choose the blocks from their two prices and the installation amplitude
from the finite chart rates. The physical increments then pay the short
seed's height account before the guarded run is started at the endpoint
of that same finite path. -/
theorem exists_short_seed_chart_priced_run_with_metric (hn : 7 ≤ n)
    (A : BufferedScalarAtlas «ι» n M) (hA : ∀ i w, |A.cutoff i w| ≤ 1)
    (g auxiliary : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
    let d := fun x y : M ↦ (riemannianEDist IM x y).toReal
    let project := Reference.criticalHeightReadout n hn
    ∃ seed : M → Y, ContMDiff IM IY ∞ seed ∧ Topology.IsClosedEmbedding seed ∧
      (∀ x, Function.Injective (mfderiv IM IY seed x)) ∧
      (∀ x v, (1/2:ℝ)*g.inner x v v ≤ g.inner x v v - inducedMetric (I := IM) seed x v v) ∧
    ∃ cb db upper floor ρ : ℝ, Reference.Draft.heightMargins (project ∘ seed) d cb db ∧ 0 < upper ∧ 0 < floor ∧
      ∃ hρ : 0 < ρ, ρ ≤ 1 ∧
      ∀ comparison velocity : ℕ → ℝ≥0, ∃ B : ℕ → TransferBlock,
        (∀ r, (B r).grade = Checks.outputGrade (blockExponent r) ∧ (B r).ε = blockExponent r/2048 ∧
          (B r).comparisonPrice = comparison r ∧ (B r).velocityPrice = velocity r) ∧
        ∀ (β analytic : ℕ → ℝ) (ha : ∀ r, 0 < analytic r) (hβ0 : ∀ r, 0 ≤ β r)
        (hβ : ∀ r, 2*β r ≤ blockExponent r/4096),
        let threshold := physicalUniformThreshold A B analytic ρ hρ
        let h := physicalInitialAmplitude A B analytic ρ hρ
        let hp : 0 < h := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).1
        let hsmall : h < 1 := (physicalInitialAmplitude_spec A B analytic ρ hρ ha).2.1.trans_lt (by norm_num)
        ∃ η : ℝ, 0 < η ∧ ∀ (m : ℕ) (rate : ℕ → ℝ≥0), ∃ ampCap : ℝ, 0 < ampCap ∧
          ∀ a : ℝ≥0, (a:ℝ) ≤ ampCap → ∀ (later : ℕ → M → Y)
          (debit : ℕ → CriticalEmbedding.Phase1.CovariantTwoTensorField n M)
          (width : ℕ → {r : ℝ // 0 < r}) (slope : ℕ → ℝ) (J : ℕ) (μ : ℝ),
          (∀ i < m, ContMDiff IM IY ∞ (later i)) → (B 0).grade ≤ J →
          0 < μ → μ ≤ 1 → (∀ i < m, 0 < slope i) → (∀ i < m, (width i : ℝ) ≤ 1) →
          (∀ j < m, ∀ i z, z ∈ tsupport (A.cutoff i) →
            ‖(seededInstallationPath seed later (j+1) - seededInstallationPath seed later j) ((A.chart i).symm z)‖ ≤
              (width j:ℝ) * ((a:ℝ) * rate j) ∧
            ‖fderiv ℝ ((seededInstallationPath seed later (j+1) - seededInstallationPath seed later j) ∘
              ((A.chart i).symm : X → M)) z‖ ≤ (a:ℝ) * rate j) →
          (∀ x p, |(originalResidual g (seededInstallationPath seed later 0) x p p -
              ∑ i ∈ Finset.range m, debit i x p p)/μ^2| ≤ η*g.inner x p p) →
          (∀ i < m, ∀ x p, |ActualMetricHistory.stageError (seededInstallationPath seed later) debit slope i x p p| ≤
            initialStageTolerance μ slope m η i*g.inner x p p) →
          ∃ I : Endpoint.FiniteInstallationTo auxiliary (project ∘ seededInstallationPath seed later 0)
              project (seededInstallationPath seed later m) (cb/2) (db/4),
            I.K = m ∧ I.F = seededInstallationPath seed later ∧
            I.U = (fun j ↦ seededInstallationPath seed later (j+1) - seededInstallationPath seed later j) ∧
            ∀ cap : ℝ, 0 < cap → ∃ s : {r : ℝ // 0 < r}, (s : ℝ) ≤ cap ∧ ∃ hs : (s : ℝ) ≤ 1,
              ∀ c : «ι» → X, GuardedPhysicalQuarticPackets A c s hs B g (seededInstallationPath seed later m)
                μ β threshold ρ upper floor project d ((cb/2)/2) ((db/2)/2) →
              let σ := (s : ℝ)*μ
              ∃ (entry : ℕ → ℕ) (state : ℕ → State), entry 0 = 0 ∧ StrictMono entry ∧
                state 0 = PhysicalIterationState.first h hp hsmall ∧
                (∀ j, PhysicalFiniteStep A c s hs B g (seededInstallationPath seed later m) σ β threshold ρ
                  (stageIndex entry j) (state j) (state (j+1))) ∧
                (∀ j, ‖(state j).low A c s‖ < ρ/4) ∧
                let maps := fun j ↦ installedPosition (seededInstallationPath seed later m) (state j).position σ
                let moves := fun j ↦ σ • PhysicalIterationState.move (state j) (state (j+1))
                let P := fun x ↦ maps 0 x + ∑' j, moves j x
                let t := fun j ↦ ((B (stageIndex entry j)).velocityPrice : ℝ)*(state j).amplitude^(1/3 : ℝ)
                let tail := fun N ↦ (1/2 : ℝ)^(stageIndex entry N)*(ρ/4)
                let price := physicalRunMetricPrice A auxiliary
                Endpoint.PrescribedMetricWitness g P ∧ PhysicalRunChartConvergence maps moves t tail ∧
                  PhysicalRunHeightConvergence (fun j ↦ project ∘ maps j) (project ∘ P) d tail
                    (‖project‖*(price*μ)) (‖project‖*(price*σ)) (ρ/4) (cb/2) (db/2) := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  obtain ⟨seed,smooth,embedded,rank,short,cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,run⟩ :=
    exists_short_seed_native_installation_run_with_metric hn A hA g auxiliary
  refine ⟨seed,smooth,embedded,rank,short,cb,db,upper,floor,ρ,margins,hu,hf,hρ,hρ1,?_⟩
  intro comparison velocity
  obtain ⟨B,prices,observe⟩ := exists_physicalBlockFamily A comparison velocity
  refine ⟨B,prices,?_⟩
  intro β analytic ha hβ0 hβ threshold h hp hsmall
  obtain ⟨η,allowance,hη,allow,install⟩ := run B (fun r ↦ (prices r).1) (fun r ↦ (prices r).2.1)
    β analytic ha hβ0 hβ
  refine ⟨η,hη,?_⟩
  intro m rate
  obtain ⟨ampCap,hcap,buy⟩ := exists_physicalInstallation_chart_amplitude A m rate allow
  refine ⟨ampCap,hcap,?_⟩
  intro a small later debit width slope J μ
  dsimp only
  intro regular grade hμ hμ1 slopes widths measured source errors
  let F : ℕ → M → Y := seededInstallationPath seed later
  have prefixSmooth : ∀ i ≤ m, ContMDiff IM IY ∞ (F i) := fun i hi ↦
    Nat.casesOn (motive := fun i ↦ i ≤ m → ContMDiff IM IY ∞ (F i)) i
      (fun _ ↦ smooth) (fun k hk ↦ regular k (Nat.lt_of_succ_le hk)) hi
  have paid := buy a small F width slope prefixSmooth slopes measured
  obtain ⟨I,length,path,moves,scales⟩ :=
    install later debit width slope m J μ regular grade hμ hμ1 slopes widths paid source errors
  refine ⟨I,length,path,moves,?_⟩
  intro cap positive
  obtain ⟨s,scap,hs,atCenter⟩ := scales cap positive
  exact ⟨s,scap,hs,fun c ↦ atCenter c (observe c s hs)⟩

#print axioms exists_short_seed_chart_priced_run_with_metric
#print axioms exists_physicalInstallationTo_of_preserved_height
#print axioms exists_criticalGraph_height_installation
#print axioms exists_height_preserving_installation_guarded_quartic_run_with_metric
#print axioms exists_small_residual_guarded_quartic_run_with_metric
#print axioms exists_small_residual_graph_with_metric_bounds
#print axioms exists_small_residual_graph_of_short_seed
#print axioms PhysicalEntryAtScale.originalTransferDemand_jet
#print axioms quarticReturnAvailable_at_installed_amplitude
#print axioms exists_short_seed_guarded_run_with_late_blocks
#print axioms exists_short_seed_guarded_run_with_initial_jet_bounds
#print axioms exists_short_seed_small_residual_guarded_quartic_run_with_metric
#print axioms physicalInstallationNativeCost_le_of_chart_bounds
#print axioms physicalInstallationDerivativeCost_le_of_chart_bounds
#print axioms exists_physicalInstallation_chart_amplitude
#print axioms physicalInstallationNativeSteps_of_smooth_prefix
#print axioms exists_short_seed_native_installation_run_with_metric
#print axioms exists_short_critical_seed_with_height
#print axioms physicalRunTail_le_dyadic
#print axioms physical_chart_prefix_series
#print axioms physicalRunConvergence_of_physical_run
#print axioms physicalRunConvergence_of_physical_run_with_metric
#print axioms exists_guarded_quartic_run_with_metric
#print axioms exists_original_installation_guarded_quartic_run_with_metric
#print axioms exists_native_installation_guarded_quartic_run_with_metric
#print axioms exists_priced_native_installation_guarded_quartic_run_with_metric

end CriticalEmbedding.Convergence
end

