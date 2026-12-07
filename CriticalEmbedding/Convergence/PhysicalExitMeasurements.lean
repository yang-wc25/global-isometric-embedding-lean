import CriticalEmbedding.Convergence.SmoothedPhysicalExit
import CriticalEmbedding.Convergence.GlobalBlockContinuation

/-!
# Actual exit measurements along finite legal histories

The two scalar tests sample the original normalized tensor and the higher
derivatives of the installed position on the compact regions of the observing
atlas. A zero sample covers an empty manifold, an empty region and an empty
range of derivative orders. Any finite continuation can be read as an array of
actual states and their actual corrections, up to and including the tested step.
-/

noncomputable section

open Manifold Bundle Set Filter GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Correction.Phase1 Installation Smoothing
open Checks (Continuing)

section Measurements

variable {ι Z : Type*}

/-- Include the zero sample and the actual observed values on every chart. -/
def observedTableSamples (T : ι → Set Z) (lo hi : ℕ) (f : ι → ℕ → Z → ℝ) : Set ℝ :=
  insert 0 {t | ∃ a k z, z ∈ T a ∧ lo ≤ k ∧ k ≤ hi ∧ t = f a k z}

/-- A real price for the whole table, including an empty observation family. -/
def observedTableMaximum (T : ι → Set Z) (lo hi : ℕ) (f : ι → ℕ → Z → ℝ) : ℝ :=
  sSup (observedTableSamples T lo hi f)

private theorem observedTable_upperBound {T : ι → Set Z} {lo hi : ℕ} {f : ι → ℕ → Z → ℝ}
    {K : ℝ} (hK : 0 ≤ K) (price : ∀ a k z, z ∈ T a → lo ≤ k → k ≤ hi → f a k z ≤ K) :
    K ∈ upperBounds (observedTableSamples T lo hi f) := by
  intro t ht
  rcases ht with rfl | ⟨a, k, z, hz, hk₁, hk₂, rfl⟩
  · exact hK
  · exact price a k z hz hk₁ hk₂

theorem observedTableMaximum_le {T : ι → Set Z} {lo hi : ℕ} {f : ι → ℕ → Z → ℝ}
    {K : ℝ} (hK : 0 ≤ K) (price : ∀ a k z, z ∈ T a → lo ≤ k → k ≤ hi → f a k z ≤ K) :
    observedTableMaximum T lo hi f ≤ K :=
  csSup_le ⟨0, Or.inl rfl⟩ (observedTable_upperBound hK price)

/-- A finite a priori price gives boundedness before reading a passing
test backwards. Thus every observed derivative really does pass the scalar
test, including when the elected starting price exceeds the test threshold. -/
theorem observedTableMaximum_le_iff {T : ι → Set Z} {lo hi : ℕ} {f : ι → ℕ → Z → ℝ}
    {K S : ℝ} (hK : 0 ≤ K) (hS : 0 ≤ S)
    (price : ∀ a k z, z ∈ T a → lo ≤ k → k ≤ hi → f a k z ≤ S) :
    observedTableMaximum T lo hi f ≤ K ↔
      ∀ a k z, z ∈ T a → lo ≤ k → k ≤ hi → f a k z ≤ K := by
  constructor
  · intro all a k z hz hk₁ hk₂
    have bd : BddAbove (observedTableSamples T lo hi f) := ⟨S, observedTable_upperBound hS price⟩
    apply le_trans _ all
    apply le_csSup bd
    exact Or.inr ⟨a, k, z, hz, hk₁, hk₂, rfl⟩
  · exact observedTableMaximum_le hK

end Measurements

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local instance (priority := 2100) measurementFormSeminorm {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] : SeminormedAddCommGroup (ChartForm X) :=
  inferInstanceAs (SeminormedAddCommGroup (X →L[ℝ] (X →L[ℝ] ℝ)))

variable {n : ℕ} {M ι S : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype ι]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "MetricData" => ContMDiffRiemannianMetric IM ∞ X (TangentSpace IM : M → Type _)

variable (A : TransferAtlas n M ι) (b : TransferBlock)

/-- Actual outgoing tensor with its own amplitude and its own incoming
width at the next state, tested in all orders from zero through m. -/
def physicalResidualMeasurement (T : ι → Set X) (m : ℕ) (g : MetricData) (Fstar W : M → Y)
    (μ h u : ℝ) : ℝ :=
  observedTableMaximum T 0 m fun a k z ↦ u ^ k * ‖iteratedFDeriv ℝ k (chartTensorField
    (A.chart a) (originalTransferDemand g (installedPosition Fstar W μ) μ h).val) z‖

/-- Higher position orders are tested from one through m, since the
undifferentiated C³ cost belongs to the common low movement reserve. -/
def physicalPositionMeasurement (T : ι → Set X) (m : ℕ) (W : M → Y) (u : ℝ) : ℝ :=
  observedTableMaximum T 1 m fun a i z ↦ u ^ i *
    ‖iteratedFDeriv ℝ (3 + i) (W ∘ (A.chart a).symm) z‖

/-- The finite inputs on one realized step. Its incoming source and low
tables are measured at x. Its comparison and velocity concern the same U(x,y).
The width at y is the outgoing width of that operation. -/
structure PhysicalExitOperation (T : ι → Set X) (r m : ℕ) (g : MetricData) (Fstar : M → Y)
    (μ β L : ℝ) (W : S → M → Y) (U : S → S → M → Y) (amp width : S → ℝ) (x y : S) : Prop where
  install : W y = W x + U x y
  smooth : ContMDiff IM IY ∞ (U x y)
  amplitude : amp y = amp x ^ (65 / 32 : ℝ)
  outgoing : width y = amp x ^ (blockExponent r + 2 * β)
  source : TransferSourceTables A b g Fstar (W x) μ (amp x) (width x)
  low : ExitLowClass A g Fstar (W x) μ (amp x) L
  observationLow : ∀ a, ∀ z ∈ T a, ∀ k ≤ 2,
    ‖iteratedFDeriv ℝ (k + 1) (W x ∘ (A.chart a).symm) z‖ ≤ L
  chart : ∀ a, ∀ z ∈ T a, ExitObservation A b m (A.chart a) z
  correction : ∀ a, ∀ z ∈ T a, ExitCorrectionAt A b m g Fstar (W x) (U x y)
    μ (amp x) (width x) (width y) (A.chart a) z

private theorem measuredContinuation_prefix {step : S → S → Prop} {test : S → Prop}
    {start x : S} {N : ℕ} (hist : Continuing step test start N x) :
    ∃ s : ℕ → S, s 0 = start ∧ s N = x ∧ ∀ l < N, step (s l) (s (l + 1)) := by
  induction hist with
  | zero => exact ⟨fun _ ↦ start, rfl, rfl, by simp⟩
  | @next n y z _ hop _ ih =>
    obtain ⟨t, h₀, hn, before⟩ := ih
    let s (l : ℕ) := if l ≤ n then t l else z
    refine ⟨s, by simp [s, h₀], by simp [s], ?_⟩
    intro l hl
    by_cases hlt : l < n
    · simpa [s, hlt.le, Nat.succ_le_of_lt hlt] using before l hlt
    · have eq : l = n := by omega
      subst l
      simpa [s, hn] using hop

/-- An actual finite array up to and including the proposed final step.
No choices of subsequent legal steps enter the construction. -/
theorem measuredContinuation_trace {step : S → S → Prop} {test : S → Prop}
    {start x y : S} {N : ℕ} (hist : Continuing step test start N x) (last : step x y) :
    ∃ s : ℕ → S, s 0 = start ∧ s N = x ∧ s (N + 1) = y ∧
      ∀ l ≤ N, step (s l) (s (l + 1)) := by
  obtain ⟨t, h₀, hn, before⟩ := measuredContinuation_prefix hist
  let s (l : ℕ) := if l ≤ N then t l else y
  refine ⟨s, by simp [s, h₀], by simp [s, hn], by simp [s], ?_⟩
  intro l hl
  by_cases hlt : l < N
  · simpa [s, hl, Nat.succ_le_of_lt hlt] using before l hlt
  · have eq : l = N := by omega
    subst l
    simpa [s, hn] using last

private theorem measuredTrace_scales (s : ℕ → S) (amp width : S → ℝ) (N r : ℕ)
    {x β B₀ : ℝ} (hx : 0 < x) (hamp : amp (s 0) = x) (hwidth : width (s 0) = x ^ B₀)
    (next : ∀ l ≤ N, amp (s (l + 1)) = amp (s l) ^ (65 / 32 : ℝ))
    (out : ∀ l ≤ N, width (s (l + 1)) = amp (s l) ^ (blockExponent r + 2 * β)) :
    ∀ l ≤ N + 1, amp (s l) = prolongationAmplitude x l ∧
      width (s l) = prolongationIncomingWidth x r β (x ^ B₀) l := by
  intro l hl
  induction l with
  | zero => simpa only [prolongationAmplitude, pow_zero, Real.rpow_one, prolongationIncomingWidth]
      using And.intro hamp hwidth
  | succ l ih =>
    have hprev := (ih (by omega)).1
    refine ⟨?_, ?_⟩
    · rw [next l (by omega), hprev]
      simp only [prolongationAmplitude, pow_succ, Real.rpow_mul hx.le]
    · change width (s (l + 1)) = prolongationAmplitude x l ^ (blockExponent r + 2 * β)
      rw [out l (by omega), hprev]

/-- The two high estimates required by the scheduler follow from finite
operations on its actual states. The history price is selected from the
attained smooth start, and works simultaneously for every possible finite
continuation. The operation predicate can in particular be the scheduler's
`PricedBlockStep`, with its original test for continuing. -/
theorem physicalExitMeasurements_higher (T : ι → Set X) (hT : ∀ a, IsCompact (T a))
    (hTe : ∀ a, T a ⊆ (A.chart a).target) (hcut : ∀ i w, |A.cutoff i w| ≤ 1)
    (r m : ℕ) (hm : b.grade ≤ m) (heps : b.ε = blockExponent r / 2048)
    (hgrade : 10000 ≤ blockExponent r * (b.grade : ℝ)) (g : MetricData)
    (Fstar : M → Y) (hstar : ContMDiff IM IY ∞ Fstar) {μ β L : ℝ}
    (hμ : μ ≠ 0) (hβ₀ : 0 ≤ β) (hβ : 2 * β ≤ blockExponent r / 4096) (hL : 0 ≤ L)
    (W : S → M → Y) (U : S → S → M → Y) (amp width : S → ℝ)
    (step : S → S → Prop) (test : S → Prop) (start : S)
    (hW : ContMDiff IM IY ∞ (W start)) (hx : 0 < amp start) (hx1 : amp start < 1)
    (hentry : amp start ≤ physicalExitThreshold A b) {B₀ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : B₀ ≤ blockExponent r * ((64 / 129) * (1 + 1 / 4096)))
    (hwidth : width start = amp start ^ B₀)
    (produce : ∀ x y, step x y → PhysicalExitOperation A b T r m g Fstar μ β L W U amp width x y) :
    ∃ Cstart Cnext δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ {N x y},
      Continuing step test start N x → step x y →
      physicalResidualMeasurement A T m g Fstar (W y) μ (amp y) (width y) ≤
        Cstart * amp x ^ (1 / 64 : ℝ) ∧
      physicalPositionMeasurement A T m (W y) (width y) ≤
        Cstart * amp x ^ δ + Cnext * amp x ^ κ := by
  obtain ⟨K, hK, price⟩ := exists_uniform_smoothed_exit_prices A b g hμ Fstar (W start) hstar hW
    T hT hTe hcut r m hm heps hgrade hx hx1 hentry hβ₀ hβ hL
  refine ⟨K, b.velocityPrice, b.ε, 1 / 3, b.ε_pos, by norm_num, ?_⟩
  intro N x y hist last
  obtain ⟨s, s₀, sx, sy, legal⟩ := measuredContinuation_trace hist last
  let P := fun l ↦ W (s l)
  let V := fun l ↦ U (s l) (s (l + 1))
  have op (l : ℕ) (hl : l ≤ N) := produce _ _ (legal l hl)
  have scales := measuredTrace_scales s amp width N r hx (congrArg amp s₀)
    ((congrArg width s₀).trans hwidth) (fun l hl ↦ (op l hl).amplitude) (fun l hl ↦ (op l hl).outgoing)
  have velocity (l : ℕ) (hl : l < N) (a : ι) (z : X) (hz : z ∈ T a) (i : ℕ) (hi : i ≤ m) :
      prolongationOutgoingWidth (amp start) r β l ^ (i + 2) *
        ‖iteratedFDeriv ℝ (i + 2) (fderiv ℝ (V l ∘ (A.chart a).symm)) z‖ ≤
          (b.velocityPrice : ℝ) * prolongationAmplitude (amp start) l ^ (2 / 5 : ℝ) := by
    have bound := ((op l hl.le).correction a z hz).2 (i + 2) (by omega)
    rw [(op l hl.le).outgoing, (scales l (by omega)).1] at bound
    rw [norm_iteratedFDeriv_fderiv]
    exact bound
  have paid := price P V 0 N B₀ hB₀ hB₁ (congrArg W s₀)
    (fun l hl ↦ by simpa only [Nat.zero_add] using (op l hl).install)
    (fun l hl ↦ by simpa only [Nat.zero_add] using (op l hl).smooth)
    (by simpa only [Nat.zero_add] using (op N le_rfl).observationLow)
    (by simpa only [Nat.zero_add] using velocity)
  simp only [Nat.zero_add] at paid
  have hcur : amp (s N) = prolongationAmplitude (amp start) N := (scales N (by omega)).1
  have win : width (s N) = prolongationIncomingWidth (amp start) r β (amp start ^ B₀) N :=
    (scales N (by omega)).2
  have wout : width (s (N + 1)) = prolongationOutgoingWidth (amp start) r β N := by
    change width (s (N + 1)) = prolongationAmplitude (amp start) N ^ (blockExponent r + 2 * β)
    rw [(op N le_rfl).outgoing, hcur]
  have next : amp (s (N + 1)) = prolongationAmplitude (amp start) N ^ (65 / 32 : ℝ) := by
    rw [(op N le_rfl).amplitude, hcur]
  have inc := (op N le_rfl).source
  have low := (op N le_rfl).low
  rw [hcur, win] at inc
  rw [hcur] at low
  have rows (a : ι) (z : X) (hz : z ∈ T a) :
      (∀ k ≤ m, width y ^ k * ‖iteratedFDeriv ℝ k (chartTensorField (A.chart a)
        (originalTransferDemand g (installedPosition Fstar (W y) μ) μ (amp y)).val) z‖ ≤
          K * amp x ^ (1 / 64 : ℝ)) ∧
      ∀ i, 1 ≤ i → i ≤ m → width y ^ i * ‖iteratedFDeriv ℝ (3 + i) (W y ∘ (A.chart a).symm) z‖ ≤
        K * amp x ^ b.ε + (b.velocityPrice : ℝ) * amp x ^ (1 / 3 : ℝ) := by
    have corr := (op N le_rfl).correction a z hz
    rw [hcur, win, wout] at corr
    have now := paid inc low a z hz ((op N le_rfl).chart a z hz) corr
    rw [← sx, ← sy, hcur, wout, next]
    exact now
  have hpx : 0 < amp x := by
    rw [← sx, hcur]
    exact Real.rpow_pos_of_pos hx _
  exact ⟨observedTableMaximum_le (mul_nonneg hK (Real.rpow_nonneg hpx.le _))
      (fun a k z hz _ hk ↦ (rows a z hz).1 k hk),
    observedTableMaximum_le (add_nonneg (mul_nonneg hK (Real.rpow_nonneg hpx.le _))
      (mul_nonneg b.velocityPrice.property (Real.rpow_nonneg hpx.le _)))
      (fun a i z hz hi hm' ↦ (rows a z hz).2 i hi hm')⟩

/-- Boundedness of finitely many continuous scalar tables on their own
compact regions. The constant may depend on this attained state. -/
private theorem compactTable_has_price {Z : Type*} [TopologicalSpace Z]
    (T : ι → Set Z) (compact : ∀ a, IsCompact (T a)) (m : ℕ) (f : ι → ℕ → Z → ℝ)
    (reg : ∀ a k, k ≤ m → ContinuousOn (f a k) (T a)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a k z, z ∈ T a → k ≤ m → f a k z ≤ K := by
  classical
  have each (a : ι) (i : Fin (m + 1)) : ∃ c : ℝ, ∀ z ∈ T a, f a i z ≤ c := by
    have compactImage := (compact a).image_of_continuousOn (reg a i (by omega))
    obtain ⟨c, hc⟩ := compactImage.bddAbove
    exact ⟨c, fun z hz ↦ hc ⟨z, hz, rfl⟩⟩
  choose c hc using each
  let cost (p : ι × Fin (m + 1)) := max 0 (c p.1 p.2)
  refine ⟨∑ p, cost p, Finset.sum_nonneg (fun p _ ↦ le_max_left _ _), ?_⟩
  intro a k z hz hk
  let i : Fin (m + 1) := ⟨k, by omega⟩
  exact ((hc a i z hz).trans (le_max_right _ _)).trans
    (Finset.single_le_sum (s := Finset.univ) (f := cost) (fun p _ ↦ le_max_left _ _)
      (Finset.mem_univ (a, i)))

/-- A passing tensor or position measurement gives the exact two normalized
input tables for the next grade. Compactness and the smooth attained map
supply boundedness of the sampled reals. In particular one can use the
test backwards independently of the constants used to reach it. -/
theorem physicalExitMeasurements_pass_iff (T : ι → Set X) (hT : ∀ a, IsCompact (T a))
    (hTe : ∀ a, T a ⊆ (A.chart a).target) (m : ℕ) (g : MetricData) (Fstar W : M → Y)
    (hstar : ContMDiff IM IY ∞ Fstar) (hW : ContMDiff IM IY ∞ W) (μ h u : ℝ) (hh : 0 < h) :
    (physicalResidualMeasurement A T m g Fstar W μ h u ≤ 1 ∧
      physicalPositionMeasurement A T m W u ≤ 1) ↔
    (∀ a, ∀ z ∈ T a, ∀ k ≤ m, u ^ k * ‖iteratedFDeriv ℝ k (chartTensorField (A.chart a)
      (originalTransferDemand g (installedPosition Fstar W μ) μ h).val) z‖ ≤ 1) ∧
    ∀ a, ∀ z ∈ T a, ∀ i, 1 ≤ i → i ≤ m →
      u ^ i * ‖iteratedFDeriv ℝ (3 + i) (W ∘ (A.chart a).symm) z‖ ≤ 1 := by
  let F := installedPosition Fstar W μ
  let D := originalTransferDemand g F μ h
  have hF : ContMDiff IM IY ∞ F := hstar.add (contMDiff_const_rescale W hW μ)
  have hD := incoming_tensor_total_contMDiff g F hF hh.ne' D
    (fun p ↦ originalTransferDemand_spec g F μ h hh p)
  let residual (a : ι) (k : ℕ) (z : X) := u ^ k * ‖iteratedFDeriv ℝ k
    (chartTensorField (A.chart a) D.val) z‖
  let position (a : ι) (k : ℕ) (z : X) := u ^ k * ‖iteratedFDeriv ℝ (3 + k)
    (W ∘ (A.chart a).symm) z‖
  have hR (a : ι) (k : ℕ) (_ : k ≤ m) : ContinuousOn (residual a k) (T a) := by
    intro z hz
    have smooth := (chartTensorField_contDiffOn (A.chart a) (A.maximal a) D.val hD).contDiffAt
      ((A.chart a).open_target.mem_nhds (hTe a hz))
    have jet : ContinuousAt (iteratedFDeriv ℝ k (chartTensorField (A.chart a) D.val)) z :=
      (smooth.iteratedFDeriv_right (m := 0) (by simp)).continuousAt
    exact (continuousAt_const.mul jet.norm).continuousWithinAt
  have hP (a : ι) (k : ℕ) (_ : k ≤ m) : ContinuousOn (position a k) (T a) := by
    intro z hz
    have smooth : ContDiffAt ℝ ∞ (W ∘ (A.chart a).symm) z :=
      (hW.contMDiffAt.comp z (contMDiffAt_symm_of_mem_maximalAtlas (A.maximal a) (hTe a hz))).contDiffAt
    have jet : ContinuousAt (iteratedFDeriv ℝ (3 + k) (W ∘ (A.chart a).symm)) z :=
      (smooth.iteratedFDeriv_right (m := 0) (by simp)).continuousAt
    exact (continuousAt_const.mul jet.norm).continuousWithinAt
  obtain ⟨R, hR₀, r⟩ := compactTable_has_price T hT m residual hR
  obtain ⟨P, hP₀, p⟩ := compactTable_has_price T hT m position hP
  have hr := observedTableMaximum_le_iff (T := T) (lo := 0) (hi := m) (f := residual)
    zero_le_one hR₀ (fun a k z hz _ hk ↦ r a k z hz hk)
  have hp := observedTableMaximum_le_iff (T := T) (lo := 1) (hi := m) (f := position)
    zero_le_one hP₀ (fun a k z hz _ hk ↦ p a k z hz hk)
  constructor
  · rintro ⟨hr', hp'⟩
    exact ⟨fun a z hz k hk ↦ hr.1 hr' a k z hz (Nat.zero_le _) hk,
      fun a z hz i hi hm' ↦ hp.1 hp' a i z hz hi hm'⟩
  · rintro ⟨hr', hp'⟩
    exact ⟨hr.2 (fun a k z hz _ hk ↦ hr' a z hz k hk),
      hp.2 (fun a i z hz hi hm' ↦ hp' a z hz i hi hm')⟩

/-- A waiting length shared by all continuations from this smooth start,
for the actual two measurements and the positive next block threshold. -/
theorem physicalExitMeasurements_forced (T : ι → Set X) (hT : ∀ a, IsCompact (T a))
    (hTe : ∀ a, T a ⊆ (A.chart a).target) (hcut : ∀ i w, |A.cutoff i w| ≤ 1)
    (r m : ℕ) (hm : b.grade ≤ m) (heps : b.ε = blockExponent r / 2048)
    (hgrade : 10000 ≤ blockExponent r * (b.grade : ℝ)) (g : MetricData)
    (Fstar : M → Y) (hstar : ContMDiff IM IY ∞ Fstar) {μ β L : ℝ}
    (hμ : μ ≠ 0) (hβ₀ : 0 ≤ β) (hβ : 2 * β ≤ blockExponent r / 4096) (hL : 0 ≤ L)
    (W : S → M → Y) (U : S → S → M → Y) (amp width : S → ℝ)
    (step : S → S → Prop) (start : S) {nextThreshold : ℝ} (ht : 0 < nextThreshold)
    (hW : ContMDiff IM IY ∞ (W start)) (hx : 0 < amp start) (hx1 : amp start < 1)
    (hentry : amp start ≤ physicalExitThreshold A b) {B₀ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : B₀ ≤ blockExponent r * ((64 / 129) * (1 + 1 / 4096)))
    (hwidth : width start = amp start ^ B₀)
    (produce : ∀ x y, step x y → PhysicalExitOperation A b T r m g Fstar μ β L W U amp width x y) :
    let residual := fun s ↦ physicalResidualMeasurement A T m g Fstar (W s) μ (amp s) (width s)
    let position := fun s ↦ physicalPositionMeasurement A T m (W s) (width s)
    let test := passesNextGrade residual position amp nextThreshold
    ∃ N : ℕ, ∀ {x y}, Continuing step test start N x → step x y → test y := by
  intro residual position test
  obtain ⟨K, C, δ, κ, hδ, hκ, bound⟩ := physicalExitMeasurements_higher A b T hT hTe hcut
    r m hm heps hgrade g Fstar hstar hμ hβ₀ hβ hL W U amp width step test start hW hx hx1
    hentry hB₀ hB₁ hwidth produce
  exact forced_exit_of_high_estimates step residual position amp start ht hδ hκ K C hx hx1
    (fun x y h ↦ (produce x y h).amplitude) bound

#print axioms measuredContinuation_trace
#print axioms physicalExitMeasurements_higher
#print axioms physicalExitMeasurements_pass_iff
#print axioms physicalExitMeasurements_forced

end CriticalEmbedding.Convergence
