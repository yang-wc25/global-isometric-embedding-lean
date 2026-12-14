import CriticalEmbedding.Feedback.RecordedRadialShift
import CriticalEmbedding.Feedback.FixedSourceWeightedReference

/-!
# The measured curvature table at all material orders

The original radius and first successor allowance are chosen before
the map and slope. Later widths use the installed smooth map on its
fixed compact physical cutoffs. No late choice changes either of the
first two purchased allowances. The full executed smoothing width
is available. Only the zeroth row needs the old Hessian price.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

private theorem material_unweighted_increment {V : Type*} [NormedAddCommGroup V]
    {d B ε : ℝ} {k : ℕ} (low : k ≤ 1) {old current : V}
    (paid : ‖old‖ ≤ B) (close : d^(k-1)*‖current-old‖ ≤ ε) :
    ‖current‖ ≤ B + ε := by
  rw [Nat.sub_eq_zero_of_le low,pow_zero,one_mul] at close
  have bound := norm_add_le (current-old) old
  rw [sub_add_cancel,add_comm] at bound
  exact bound.trans (add_le_add paid close)

/-- Reading a compact source table at the square root of a width saves
one power of the width for every row from order two onwards. -/
private theorem root_width_gain {v : ℝ} {k : ℕ} (positive : 0 < v) (unit : v ≤ 1)
    (high : 2 ≤ k) :
    v^(k-1) ≤ (Real.sqrt v)^k := by
  have small : Real.sqrt v ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt unit
  calc
    _ = ((Real.sqrt v)^2)^(k-1) :=
      congrArg (fun w : ℝ ↦ w^(k-1)) (Real.sq_sqrt positive.le).symm
    _ = (Real.sqrt v)^(2*(k-1)) := (pow_mul (Real.sqrt v) 2 (k-1)).symm
    _ ≤ _ := pow_le_pow_of_le_one (Real.sqrt_nonneg v) small (by omega)

private theorem material_weighted_increment {V : Type*} [NormedAddCommGroup V]
    {v B ε : ℝ} {k : ℕ} (positive : 0 < v) {old current : V}
    (paid : v^k * ‖old‖ ≤ B) (close : v^k * ‖current-old‖ ≤ ε) :
    v^k * ‖current‖ ≤ B + ε := by
  have bound := norm_add_le (current-old) old
  rw [sub_add_cancel,add_comm] at bound
  apply (mul_le_mul_of_nonneg_left bound (pow_nonneg positive.le k)).trans
  rw [mul_add]
  exact add_le_add paid close

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance 2300] radialShiftLinearSeminorm radialShiftSecondSeminorm

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype idx]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {u : ℝ // 0 < u}

/-- A single finite first purchase and the prescribed later orders.
The raw curvature receipt concerns this very reference in this chart.
The first two caps are protected, including the full first flight. -/
theorem exists_recorded_material_jets (ag : BufferedScalarAtlas idx n M)
    (ρ : ℝ) (hρ : 0 < ρ) (target : ℝ) (ht : 0 < target) :
    ∃ initial : ℝ, 0 < initial ∧ ∀ order₁ : ℕ, ∃ first : ℝ, 0 < first ∧
    ∀ (Fstar : M → Target), ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,Target) ∞ Fstar →
    ∀ μ : ℝ, 0 < μ → ∀ orders : ℕ → ℕ, orders 1 = order₁ →
    ∀ request : ℕ → ℝ, (∀ j, 0 < request j) → request 1 ≤ first →
    ∃ reserve : ℕ → ℝ, (∀ r, 0 < reserve r ∧ reserve r ≤ request r) ∧
      (∀ r, r ≤ 1 → reserve r = request r) ∧
    ∀ (blocks : PhysicalTransferBlocks ag) (comparison velocity : ℕ → ℝ≥0),
    QuarticBlockPrices blocks comparison velocity →
    ∀ (c : idx → Model) (s : Pos) (hs : (s:ℝ) ≤ 1) (early late : ℝ), 0 ≤ early →
    (∀ i : idx, ∀ z ∈ ag.observationSet c s i, ∀ k ≤ max 1 (orders 1),
      ‖μ⁻¹ • iteratedFDeriv ℝ (k+2)
        (nativePosition (Fstar ∘ ((ag.chart i).symm : Model → M)) (c i) s) z‖ ≤
          early+1+(if k = 0 then late else 1)) →
    ∀ (g : Reference.Draft.Metric n M) (β analytic : ℕ → ℝ),
      (∀ t, 2*β t ≤ blockExponent t/4096) →
    ∀ (h : ℝ) (hp : 0 < h) (small : h < 1), h ≤ initial →
    ∀ (record : ℕ → PhysicalIterationState (n:=n) (M:=M) →
        PhysicalIterationState (n:=n) (M:=M) → Prop)
      (r : ℕ) (p : PhysicalIterationState (n:=n) (M:=M)), 0 < r →
    (finiteExitSystem ag c s hs blocks.block g Fstar ((s:ℝ)*μ) β
      (finiteExitCap ag blocks analytic ρ hρ) ρ).Reached record
        (PhysicalIterationState.first h hp small) r p → p.amplitude ≤ reserve r →
    let b := p.width*p.amplitude^(blocks.block r).ε
    let d := 33*p.amplitude^(blockExponent r/2-blockExponent r/640)
    let demand := originalTransferDemand g (installedPosition Fstar p.position ((s:ℝ)*μ))
      ((s:ℝ)*μ) p.amplitude
    let native := TransferAtlas.ofBufferedScalarAtlas ag c s hs
    let pair := smoothedCorrectionPair (blocks.block r).grade b
      native.part native.chart native.cutoff p.position demand
    let Fbar := installedPosition Fstar pair.1 ((s:ℝ)*μ)
    d ≤ b ∧ b ≤ 1 ∧ ∀ i : idx,
    let fbar := nativePosition (Fbar ∘ ((ag.chart i).symm : Model → M)) (c i) s
    ∀ z ∈ ag.observationSet c s i,
      (∀ k ≤ 1, ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) fbar z‖ ≤
        early+1+(if k = 0 then late else 1)+target) ∧
      ∀ k, 0 < k → k ≤ orders r → ∀ v : ℝ, 0 < v → v ≤ b →
        v^(k-1) * ‖μ⁻¹ • iteratedFDeriv ℝ (k+2) fbar z‖ ≤ early+2+target := by
  obtain ⟨initial,hinit,prices⟩ := exists_recorded_radial_shift ag ρ hρ target ht
  refine ⟨initial,hinit,?_⟩
  intro order₁
  choose charge liveCharge read using prices
  refine ⟨charge 1 (max 1 order₁),liveCharge 1 (max 1 order₁),?_⟩
  intro Fstar smooth μ hμ orders firstOrder request positive first
  let cap := fun r : ℕ ↦ charge r (max 1 (orders r))
  have hcap (r : ℕ) : 0 < cap r := liveCharge r (max 1 (orders r))
  have firstPaid : request 1 ≤ cap 1 := by
    dsimp only [cap]
    rw [firstOrder]
    exact first
  obtain ⟨bound,fits,_,supply⟩ := exists_late_weighted_reference_widths ag Fstar smooth
    orders μ hμ (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
  let gate := fun r : ℕ ↦ fixedSourceThreshold 1 (blockExponent r/2048) ((bound r)^2)
  have paidGate (r : ℕ) := fixedSourceThreshold_spec zero_le_one
    (div_pos (blockExponent_pos r) (by norm_num : (0:ℝ) < 2048)) (pow_pos (fits r).1 2)
  let reserve := fun r : ℕ ↦ if r ≤ 1 then request r else min (request r) (min (cap r) (gate r))
  have preserved (r : ℕ) (low : r ≤ 1) : reserve r = request r := if_pos low
  refine ⟨reserve,?_,preserved,?_⟩
  · intro r
    by_cases low : r ≤ 1
    · rw [preserved r low]
      exact ⟨positive r,le_rfl⟩
    dsimp only [reserve]
    rw [if_neg low]
    exact ⟨lt_min (positive r) (lt_min (hcap r) (paidGate r).1),min_le_left _ _⟩
  intro blocks comparison velocity price c s hs early late hEarly raw g β analytic fine
    h hp small hbound record r p live trace admitted b d demand native pair Fbar
  have coupon (later : 2 ≤ r) : p.amplitude ≤ min (cap r) (gate r) := by
    have quote : reserve r = min (request r) (min (cap r) (gate r)) :=
      if_neg (by omega : ¬ r ≤ 1)
    exact (admitted.trans quote.le).trans (min_le_right _ _)
  have entry : p.amplitude ≤ cap r := by
    by_cases atFirst : r = 1
    · rw [atFirst] at admitted ⊢
      exact (admitted.trans (preserved 1 le_rfl).le).trans firstPaid
    exact (coupon (by omega)).trans (min_le_left _ _)
  have allRows := read r (max 1 (orders r)) blocks comparison velocity price c s hs g Fstar μ hμ β analytic fine
    h hp small hbound record p live trace entry
  refine ⟨allRows.1,allRows.2.1,?_⟩
  intro i fbar z hz
  have actual := allRows.2.2 i z hz
  have width : 0 < b := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  refine ⟨?_,?_⟩
  · intro k hk
    have old := raw i z hz k (hk.trans (le_max_left _ _))
    have close := ((actual.2 k (hk.trans (le_max_left _ _))).2 smooth b width le_rfl).1
    exact material_unweighted_increment hk old close
  intro k pos limit v hv under
  let prior := nativePosition (Fstar ∘ ((ag.chart i).symm : Model → M)) (c i) s
  have unit : v ≤ 1 := under.trans allRows.2.1
  have previous : v^(k-1)*‖μ⁻¹ • iteratedFDeriv ℝ (k+2) prior z‖ ≤ early+2 := by
    by_cases oldEnough : k ≤ max 1 (orders 1)
    · have old := raw i z hz k oldEnough
      rw [if_neg pos.ne'] at old
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hv.le unit)).trans
        (old.trans (by linarith only [hEarly]))
    have high : 2 ≤ k := by omega
    have later : 2 ≤ r := by
      have distinct : r ≠ 1 := by
        intro same
        rw [same] at limit
        exact oldEnough (limit.trans (le_max_right _ _))
      omega
    have below : p.amplitude ≤ gate r := (coupon later).trans (min_le_right _ _)
    have gain : p.amplitude^(blockExponent r/2048) ≤ (bound r)^2 := by
      simpa only [one_mul,pow_one,mul_one] using
        (paidGate r).2.2 p.amplitude 1 p.positive below zero_lt_one le_rfl 1 le_rfl 1
          zero_le_one le_rfl
    have narrow : b ≤ p.amplitude^(blockExponent r/2048) := by
      rw [← (price r).2.1]
      exact mul_le_of_le_one_left (Real.rpow_nonneg p.positive.le _) p.width_le_one
    have within : Real.sqrt v ≤ bound r :=
      (Real.sqrt_le_sqrt ((under.trans narrow).trans gain)).trans_eq
        (Real.sqrt_sq (fits r).1.le)
    have row := (supply r later).2 c s hs i (ag.observationSet c s i)
      ⟨Real.sqrt v,Real.sqrt_pos.mpr hv⟩ (Set.Subset.rfl) within k pos limit z hz
    exact (mul_le_mul_of_nonneg_right (root_width_gain hv unit high) (norm_nonneg _)).trans
      (row.trans (by linarith only [hEarly]))
  have inc := ((actual.2 k (limit.trans (le_max_right _ _))).2 smooth v hv under).1
  exact material_weighted_increment hv previous inc

#print axioms exists_recorded_material_jets
end CriticalEmbedding.Convergence
end
