import CriticalEmbedding.Feedback.PhysicalCompactBook
import CriticalEmbedding.Feedback.GridSecondPrimaryMenu
import CriticalEmbedding.Feedback.HistoryCompleteSplit
import CriticalEmbedding.Feedback.HistoryFineReturnGrowth
import CriticalEmbedding.Feedback.HistoryFineReturnTables
import CriticalEmbedding.Feedback.HistoryFineReturnGate
import CriticalEmbedding.Feedback.HistoryFineReturnRead
import CriticalEmbedding.Feedback.HistoryGridPurchase
import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly

/-!
# Unified pre-state budget bridge to the same-state fourth-order estimate

Resolves the concrete budget conflicts between:
- `SpatialGridPriceBook` / `MenuReceipt` (`MeanReserve`, `SamplingEntry`, `PaidModes`),
- `PhysicalCompactBook` / `HistoryGridPurchase` (`compactPhysicalBook`, `historyFirstBook`),
- `HistoryCompleteSplit` / `HistoryFineReturnTables` / `HistoryFineReturnGate` (`5`-book
  `RegisteredSplitStage` chain on `base → middle → last`),
- the normalized fourth-order zero-frequency tensor `A₀⁻¹ • mixedFourthZeroTensor` on the
  harmonic-upgraded `last` book (upgraded from fine width `√(h^(e + 2β))` to coarse width
  `√(h^e)` with unit jet bound `≤ 1`), and
- root-level `QuarticBlockPrices` for uniform, general-price, and two-scale
  `![X, Y + P, Z + R, U_4]` superpositions.

All amplitude caps and block prices are fixed strictly before the failed state `(r, p)`.
-/

noncomputable section

open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical

namespace CriticalEmbedding.Feedback.Neon2UnifiedBudget

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ ⊕ ℕ)

/-! ## Section 1: Parameter-stripped scalar, exponent, and block-price helpers -/

section PureHelpers

private theorem pow_gate_le {C B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ cap : Pos, (cap : ℝ) < 1 ∧ ∀ h : ℝ, 0 < h → h ≤ (cap : ℝ) → C * h ^ ε ≤ B := by
  let M : ℝ := max 1 C
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hBM : 0 < B / M := div_pos hB hM
  let lim : ℝ := min (1 / 2) ((B / M) ^ ε⁻¹)
  have hlim : 0 < lim := lt_min (by norm_num) (Real.rpow_pos_of_pos hBM _)
  refine ⟨⟨lim, hlim⟩, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro h hp hle
  have hpow : h ^ ε ≤ B / M := by
    have hle' := Real.rpow_le_rpow hp.le (hle.trans (min_le_right _ _)) hε.le
    rwa [Real.rpow_inv_rpow hBM.le hε.ne'] at hle'
  calc
    C * h ^ ε ≤ M * h ^ ε := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp.le _)
    _ ≤ M * (B / M) := mul_le_mul_of_nonneg_left hpow hM.le
    _ = B := by field_simp [hM.ne']

private theorem split_payment_general {A : Type*} [Fintype A] (f : A → ℝ) (p : A → Prop)
    [DecidablePred p] {K a t r : ℝ} (mean : t * a ≤ K * r)
    (single : t * (∑ j with p j, f j) ≤ r) (mixed : t * (∑ j with ¬ p j, f j) ≤ r) :
    t * (a + ∑ j, f j) ≤ (K + 2) * r := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p f, mul_add, mul_add]
  linarith only [mean, single, mixed]

private theorem quartic_block_bounds_of_total {m : ℕ} {K fee : Fin 4 → ℝ≥0}
    {K_tot E_tot : ℝ≥0} (hK : K_tot ≤ ∑ i, K i) (hE : E_tot ≤ ∑ i, fee i) :
    4 * (K_tot : ℝ) ≤ (quarticBlockVelocityPrice K : ℝ) ∧
    4 * (E_tot : ℝ) + (2 : ℝ) ^ m * (10 * (K_tot : ℝ) ^ 2) ≤
      (quarticBlockComparisonPrice m K fee : ℝ) := by
  have hK' : (K_tot : ℝ) ≤ ∑ i, (K i : ℝ) := by exact_mod_cast hK
  have hE' : (E_tot : ℝ) ≤ ∑ i, (fee i : ℝ) := by exact_mod_cast hE
  constructor
  · unfold quarticBlockVelocityPrice
    push_cast
    linarith only [hK']
  · unfold quarticBlockComparisonPrice
    push_cast
    have hsq : (K_tot : ℝ) ^ 2 ≤ (∑ i, (K i : ℝ)) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (K_tot : ℝ) := K_tot.property
      nlinarith only [h0, hK']
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
    nlinarith only [hE', hsq, hpow]

private theorem fine_to_coarse_fourth_exponent {e β η L N : ℝ}
    (he : 0 < e) (hβ : 0 ≤ β) (hη : 0 ≤ η) (hN : 0 ≤ N) (hfine : 2 * β ≤ e / 4096)
    (hL : L * (β + η) ≤ e / 160) (hNL : N ≤ L) :
    e / 64 ≤ e / 32 - L * (β + η) - 3 * (2 * β) - N * β := by
  have hL0 : 0 ≤ L := hN.trans hNL
  have hNβ : N * β ≤ L * (β + η) := by
    calc
      N * β ≤ L * β := mul_le_mul_of_nonneg_right hNL hβ
      _ ≤ L * (β + η) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hη) hL0
  linarith only [he, hfine, hL, hNβ]

private theorem coarse_le_mul_fine {h e β : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hβ : 0 ≤ β) :
    1 ≤ h ^ (-β) ∧ Real.sqrt (h ^ e) ≤ h ^ (-β) * Real.sqrt (h ^ (e + 2 * β)) := by
  have h1le : 1 ≤ h ^ (-β) := by
    rw [Real.rpow_neg hh.le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos hh β) |>.mpr (Real.rpow_le_one hh.le h1 hβ)
  refine ⟨h1le, le_of_eq ?_⟩
  have hpos : 0 < h ^ (-β) := Real.rpow_pos_of_pos hh (-β)
  rw [← Real.sqrt_sq hpos.le, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  rw [sq, ← Real.rpow_add hh, ← Real.rpow_add hh]
  congr 1
  ring

private theorem rpow_neg_nat_mul_rpow {h β a : ℝ} (hh : 0 < h) (N : ℕ) :
    (h ^ (-β)) ^ N * h ^ a = h ^ (a - (N : ℝ) * β) := by
  rw [← Real.rpow_natCast (h ^ (-β)) N, ← Real.rpow_mul hh.le, ← Real.rpow_add hh]
  congr 1
  ring

end PureHelpers

/-! ## Section 2: Conflict A — `compactSplitBook`, `compactLaterBook`, and general-price split solves -/

section CompactSplitBook

/-- Compact ALL three mean-movement and mean-error entries to `3`, leaving `mask`,
`primary`, `primaryCount`, `mean`, `chart`, and `determinant` identical. -/
def compactSplitBook (cost : NativeGridSeedCosts) : NativeGridSeedCosts :=
  { cost with
    meanMovement := fun _ ↦ ⟨3, by norm_num⟩
    meanError := fun _ ↦ ⟨3, by norm_num⟩ }

/-- Compact the later movement entries (`i = 1, 2`) and all three error entries (`i = 0, 1, 2`)
to `3`, keeping `meanMovement 0` intact so `historyFirstBook` / `first_mean_by_refinement_at`
can consume the first-mean reserve before `compactPhysicalBook` turns it into `compactSplitBook`. -/
def compactLaterBook (cost : NativeGridSeedCosts) : NativeGridSeedCosts :=
  { cost with
    meanMovement := fun i ↦ if i = 0 then cost.meanMovement 0 else ⟨3, by norm_num⟩
    meanError := fun _ ↦ ⟨3, by norm_num⟩ }

theorem compactSplitBook_fields (cost : NativeGridSeedCosts) :
    (∀ i, ((compactSplitBook cost).meanMovement i : ℝ) = 3 ∧
      ((compactSplitBook cost).meanMovement i : ℝ) ≤ 3) ∧
    (∀ i, ((compactSplitBook cost).meanError i : ℝ) = 3 ∧
      ((compactSplitBook cost).meanError i : ℝ) ≤ 3) ∧
    (compactSplitBook cost).mask = cost.mask ∧
    (compactSplitBook cost).primary = cost.primary ∧
    (compactSplitBook cost).primaryCount = cost.primaryCount ∧
    (compactSplitBook cost).mean = cost.mean ∧
    (compactSplitBook cost).chart = cost.chart ∧
    (compactSplitBook cost).determinant = cost.determinant ∧
    (compactSplitBook cost).det = cost.det := by
  refine ⟨fun _ ↦ ⟨rfl, le_rfl⟩, fun _ ↦ ⟨rfl, le_rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `compactPhysicalBook` applied to `compactLaterBook cost` is literally `compactSplitBook cost`. -/
theorem compactPhysicalBook_compactLaterBook_eq (cost : NativeGridSeedCosts) :
    compactPhysicalBook (compactLaterBook cost) = compactSplitBook cost := by
  dsimp only [compactPhysicalBook, compactLaterBook, compactSplitBook]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- When `cost` already satisfies the first-mean zero-loss, unit-coefficient, and movement
reserve invariants (as every `MenuReceipt` with `1 ≤ k` does), `historyFirstBook` is a no-op
on `compactLaterBook cost`, so `installed_grid_mean_at` lands directly on `compactSplitBook cost`. -/
theorem historyFirstBook_compactLaterBook_eq (N : ℕ) (cost : NativeGridSeedCosts)
    (hzero : (cost.mean 0).loss = 0)
    (hunit : (1 : ℝ≥0) ≤ (cost.mean 0).coefficient)
    (hmove : ((N + 3 : ℕ) : ℝ≥0) * (cost.mean 0).coefficient ≤ cost.meanMovement 0) :
    historyFirstBook N (compactLaterBook cost) = compactLaterBook cost ∧
    compactPhysicalBook (historyFirstBook N (compactLaterBook cost)) = compactSplitBook cost := by
  have hfirst : historyFirstBook N (compactLaterBook cost) = compactLaterBook cost := by
    have hcoeff : max (1 : ℝ≥0) (cost.mean 0).coefficient = (cost.mean 0).coefficient :=
      max_eq_right hunit
    have hmean0 : ForcingSeedRate.fixed (max (1 : ℝ≥0) (cost.mean 0).coefficient) = cost.mean 0 := by
      cases h : cost.mean 0 with
      | mk c l =>
        have hl : l = 0 := by simpa [h] using hzero
        subst hl
        have hc : max (1 : ℝ≥0) c = c := by simpa [h] using hcoeff
        simp [ForcingSeedRate.fixed, hc]
    have hmov0 :
        max (cost.meanMovement 0) (((N + 3 : ℕ) : ℝ≥0) * max (1 : ℝ≥0) (cost.mean 0).coefficient) =
          cost.meanMovement 0 := by
      rw [hcoeff]
      exact max_eq_left hmove
    have herr0 : max (1 : ℝ≥0) ⟨3, by norm_num⟩ = (⟨3, by norm_num⟩ : ℝ≥0) := by
      apply max_eq_right
      change (1 : ℝ) ≤ 3
      norm_num
    cases cost
    dsimp only [historyFirstBook, compactLaterBook] at hmean0 hmov0 ⊢
    congr 1
    · funext i
      fin_cases i
      · exact hmean0
      · rfl
    · funext i
      fin_cases i
      · exact hmov0
      · rfl
      · rfl
    · funext i
      fin_cases i
      · exact herr0
      · rfl
      · rfl
  exact ⟨hfirst, by rw [hfirst, compactPhysicalBook_compactLaterBook_eq]⟩

/-- Pre-state amplitude gate simultaneously compressing all three movement coefficients
by `h ^ ε_pos` and all three error coefficients by `h ^ ε_err` down to `≤ 3`. -/
theorem compactSplitBook_gate (cost : NativeGridSeedCosts) (ε_pos ε_err : Pos) :
    ∃ cap : Pos, (cap : ℝ) < 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ (cap : ℝ) →
        ∀ i : Fin 3,
          (cost.meanMovement i : ℝ) * h ^ (ε_pos : ℝ) ≤ 3 ∧
          (cost.meanError i : ℝ) * h ^ (ε_err : ℝ) ≤ 3 := by
  let M_pos : ℝ := max (cost.meanMovement 0 : ℝ) (max (cost.meanMovement 1 : ℝ) (cost.meanMovement 2 : ℝ))
  let M_err : ℝ := max (cost.meanError 0 : ℝ) (max (cost.meanError 1 : ℝ) (cost.meanError 2 : ℝ))
  obtain ⟨c₁, hc₁, hpaid₁⟩ := pow_gate_le (C := M_pos) (by norm_num : (0 : ℝ) < 3) ε_pos.property
  obtain ⟨c₂, hc₂, hpaid₂⟩ := pow_gate_le (C := M_err) (by norm_num : (0 : ℝ) < 3) ε_err.property
  refine ⟨⟨min (c₁ : ℝ) (c₂ : ℝ), lt_min c₁.property c₂.property⟩,
    (min_le_left _ _).trans_lt hc₁, ?_⟩
  intro h hp hle i
  have hle₁ : (cost.meanMovement i : ℝ) ≤ M_pos := by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hle₂ : (cost.meanError i : ℝ) ≤ M_err := by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨(mul_le_mul_of_nonneg_right hle₁ (Real.rpow_nonneg hp.le _)).trans
      (hpaid₁ h hp (hle.trans (min_le_left _ _))),
    (mul_le_mul_of_nonneg_right hle₂ (Real.rpow_nonneg hp.le _)).trans
      (hpaid₂ h hp (hle.trans (min_le_right _ _)))⟩

section Invariants

variable {n q : ℕ} {M idx κ J S F : Type*} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  [DecidableEq κ] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F)

omit [CompactSpace M] in
/-- `compactSplitBook` preserves `pricedGridParameters`, `prepaidGridBook`,
`pricedGridAmplitudeCap`, `installedSpatialGramRate`, `installedSpatialCollarLimit`,
`fundedBandLimit`, and the `≤ 3` bounds across all `historyFineReturnBook` upgrades. -/
theorem compactSplitBook_invariants
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (r m : ℕ) (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (fraction : Pos) :
    let d := nativeGridFeedbackDepth n r
    let R := fun i : Fin 3 ↦ (raw i).buffered
    let P_orig := pricedGridParameters (κ := κ) (q := q) j dual basis atlas win r m raw cost
    let P_comp := pricedGridParameters (κ := κ) (q := q) j dual basis atlas win r m raw (compactSplitBook cost)
    P_comp = P_orig ∧
    prepaidGridBook (κ := κ) («ι» := idx) (q := q) (M := M) j dual basis m d R
      ((compactSplitBook cost).physicalAtlasPrices atlas win.window win.closed win.inside r m)
      (nativeGridCountRate idx n) =
    prepaidGridBook (κ := κ) («ι» := idx) (q := q) (M := M) j dual basis m d R
      (cost.physicalAtlasPrices atlas win.window win.closed win.inside r m)
      (nativeGridCountRate idx n) ∧
    pricedGridAmplitudeCap (κ := κ) (q := q) j dual basis atlas win r m raw (compactSplitBook cost) fraction =
      pricedGridAmplitudeCap (κ := κ) (q := q) j dual basis atlas win r m raw cost fraction ∧
    (∀ inv : Fin 3 → MixedInverseRates,
      installedSpatialGramRate (q := q) j dual basis atlas win r m inv (compactSplitBook cost) =
        installedSpatialGramRate (q := q) j dual basis atlas win r m inv cost) ∧
    installedSpatialCollarLimit P_comp (compactSplitBook cost) =
      installedSpatialCollarLimit P_orig cost ∧
    (∀ tol : Pos,
      fundedBandLimit r (compactSplitBook cost).buffered tol = fundedBandLimit r cost.buffered tol) ∧
    (∀ extra₀ extra₁ : ℝ≥0,
      let mid := historyFineReturnBook (compactSplitBook cost) 0 extra₀
      let last := historyFineReturnBook mid 1 extra₁
      ∀ i : Fin 3,
        (mid.meanMovement i : ℝ) ≤ 3 ∧ (mid.meanError i : ℝ) ≤ 3 ∧
        (last.meanMovement i : ℝ) ≤ 3 ∧ (last.meanError i : ℝ) ≤ 3) := by
  intro d R P_orig P_comp
  have hP : P_comp = P_orig := by
    dsimp only [P_comp, P_orig, pricedGridParameters]
    apply original_native_grid_parameters_of_losses
      (Key₁ := κ) (Atlas₁ := idx) (codim₁ := q) (Manifold₁ := M) j dual basis r m
    · intro _; rfl
    · rfl
    · rfl
    · intro _; rfl
  refine ⟨hP, rfl, rfl, fun _ ↦ rfl, ?_, fun _ ↦ rfl, fun _ _ _ ↦ ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩⟩
  rw [hP]
  rfl

/-- Transfer `MaterialGridMeanData` from `cost` to `compactSplitBook cost` directly when the
actual movement and error values already satisfy the `3`-bounds (no spare power needed, e.g.
stage `1` zero cubic mean or stage `0` with `r^depth ≤ h^(9/8)`). -/
def materialGridMeanData_to_compactSplitBook_direct
    (site : MixedPhysicalSite κ idx n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (r m : ℕ) (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (old : MaterialGridMeanData (q := q) j dual basis site phase wave r m raw cost U V Z i)
    (hpos : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      (Real.sqrt site.amplitude) ^ (i.succ.val + 1) * old.value a z ≤
        3 * (site.amplitude ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) *
          (site.withMaterialPhases phase wave).δ ^ (-3 * (i.succ.val : ℝ) / 2)))
    (herr : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) i,
        (Real.sqrt site.amplitude) ^ (i.succ.val + 1) * old.error a z k ≤
          3 * site.amplitude ^ (2 + 1 / 8 : ℝ)) :
    MaterialGridMeanData (q := q) j dual basis site phase wave r m raw (compactSplitBook cost)
      U V Z i := by
  let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
  have hP : pricedGridParameters (κ := κ) (q := q) j dual basis site.atlas win r m raw
      (compactSplitBook cost) =
      pricedGridParameters (κ := κ) (q := q) j dual basis site.atlas win r m raw cost :=
    (compactSplitBook_invariants (κ := κ) (q := q) j dual basis site.atlas win r m raw cost
      ⟨1, zero_lt_one⟩).1
  refine ⟨old.count, old.summands, old.value, old.error, old.movement, old.remaining,
    hpos, herr, ?_⟩
  intro l hl a z hz
  obtain ⟨fee, hpaid, hreg⟩ := old.jets l hl a z hz
  refine ⟨fee, ?_, hreg⟩
  change (cost.mean l).Pays site.amplitude (site.withMaterialPhases phase wave).δ
    ((pricedGridParameters (κ := κ) (q := q) j dual basis site.atlas win r m raw (compactSplitBook cost)).β +
      (pricedGridParameters (κ := κ) (q := q) j dual basis site.atlas win r m raw (compactSplitBook cost)).η)
    (l.val + 1) (∑ u, fee u)
  rw [hP]
  exact hpaid

/-- Transfer `MaterialGridMeanData` from `cost` to `compactSplitBook cost` whenever the actual
movement and error bounds carry spare amplitude powers `h ^ ε_pos` and `h ^ ε_err` that pay
`(cost.meanMovement i : ℝ) * h ^ ε_pos ≤ 3` and `(cost.meanError i : ℝ) * h ^ ε_err ≤ 3`. -/
def materialGridMeanData_to_compactSplitBook
    (site : MixedPhysicalSite κ idx n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (r m : ℕ) (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (old : MaterialGridMeanData (q := q) j dual basis site phase wave r m raw cost U V Z i)
    {ε_pos ε_err : ℝ}
    (hsparePos : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      (Real.sqrt site.amplitude) ^ (i.succ.val + 1) * old.value a z ≤
        (cost.meanMovement i : ℝ) *
          (site.amplitude ^ (((i.succ.val : ℝ) + 1) / 2 - (1 / 40 - ε_pos)) *
            (site.withMaterialPhases phase wave).δ ^ (-3 * (i.succ.val : ℝ) / 2)))
    (hspareErr : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) i,
        (Real.sqrt site.amplitude) ^ (i.succ.val + 1) * old.error a z k ≤
          (cost.meanError i : ℝ) * site.amplitude ^ (2 + 1 / 8 + ε_err : ℝ))
    (hgatePos : (cost.meanMovement i : ℝ) * site.amplitude ^ ε_pos ≤ 3)
    (hgateErr : (cost.meanError i : ℝ) * site.amplitude ^ ε_err ≤ 3) :
    MaterialGridMeanData (q := q) j dual basis site phase wave r m raw (compactSplitBook cost)
      U V Z i := by
  refine materialGridMeanData_to_compactSplitBook_direct (q := q) j dual basis site phase wave
    r m raw cost old ?_ ?_
  · intro a z hz
    have h1 := hsparePos a z hz
    have hsplit : site.amplitude ^ (((i.succ.val : ℝ) + 1) / 2 - (1 / 40 - ε_pos)) =
        site.amplitude ^ ε_pos * site.amplitude ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) := by
      rw [← Real.rpow_add site.positive]
      congr 1
      ring
    rw [hsplit] at h1
    have hnonneg : 0 ≤ site.amplitude ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) *
        (site.withMaterialPhases phase wave).δ ^ (-3 * (i.succ.val : ℝ) / 2) :=
      mul_nonneg (Real.rpow_nonneg site.positive.le _)
        (Real.rpow_nonneg (Real.rpow_nonneg site.positive.le _) _)
    calc
      (Real.sqrt site.amplitude) ^ (i.succ.val + 1) * old.value a z
          ≤ ((cost.meanMovement i : ℝ) * site.amplitude ^ ε_pos) *
              (site.amplitude ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) *
                (site.withMaterialPhases phase wave).δ ^ (-3 * (i.succ.val : ℝ) / 2)) := by
            linarith only [h1]
      _ ≤ 3 * (site.amplitude ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) *
            (site.withMaterialPhases phase wave).δ ^ (-3 * (i.succ.val : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hgatePos hnonneg
  · intro a z hz k hk
    have h1 := hspareErr a z hz k hk
    have hsplit : site.amplitude ^ (2 + 1 / 8 + ε_err : ℝ) =
        site.amplitude ^ ε_err * site.amplitude ^ (2 + 1 / 8 : ℝ) := by
      rw [← Real.rpow_add site.positive]
      congr 1
      ring
    rw [hsplit] at h1
    calc
      (Real.sqrt site.amplitude) ^ (i.succ.val + 1) * old.error a z k
          ≤ ((cost.meanError i : ℝ) * site.amplitude ^ ε_err) *
              site.amplitude ^ (2 + 1 / 8 : ℝ) := by linarith only [h1]
      _ ≤ 3 * site.amplitude ^ (2 + 1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right hgateErr (Real.rpow_nonneg site.positive.le _)

/-- General-price split-mode solve WITHOUT hardcoding `(cost.meanMovement i : ℝ) ≤ 3` or
`(cost.meanError i : ℝ) ≤ 3`: carries arbitrary pre-state mean prices `(K_mean, E_mean)`
directly into `QuarticComponentSolve ... (K_mean + 2) (E_mean + 2)`. -/
theorem solve_of_split_modes_general
    {Cut : Type*} [Fintype Cut] [DecidableEq Cut]
    (site : MixedPhysicalSite κ idx n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (r m : ℕ) (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (mean : MaterialGridMeanData (q := q) j dual basis site phase wave r m raw cost U V Z i)
    («D» : QuarticComponentData n idx G.count)
    (modes : Fin G.count → QuarticModeField n M)
    (read : ∀ a, G.reads «D» a) (value : «D».meanValue = mean.value)
    (error : «D».meanError = mean.error)
    {K_mean E_mean : ℝ}
    (hmove : (cost.meanMovement i : ℝ) ≤ K_mean) (hlast : (cost.meanError i : ℝ) ≤ E_mean)
    (pureModes : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      «D».ModeReady (site.withMaterialPhases phase wave).chart
        (site.withMaterialPhases phase wave).obs (site.withMaterialPhases phase wave).reference
        (site.withMaterialPhases phase wave).σ (site.withMaterialPhases phase wave).δ
        (quarticFeedbackBase m (nativeGridFeedbackDepth n r) i) a (modes a))
    (mixedModes : ∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
      «D».ModeReady (site.withMaterialPhases phase wave).chart
        (site.withMaterialPhases phase wave).obs (site.withMaterialPhases phase wave).reference
        (site.withMaterialPhases phase wave).σ (site.withMaterialPhases phase wave).δ
        (quarticFeedbackBase m (nativeGridFeedbackDepth n r) i) a (modes a))
    (one : quarticModeBill (site.withMaterialPhases phase wave) i.succ
      (quarticFeedbackBase m (nativeGridFeedbackDepth n r) i) «D»
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1))
    (many : quarticModeBill (site.withMaterialPhases phase wave) i.succ
      (quarticFeedbackBase m (nativeGridFeedbackDepth n r) i) «D»
      (fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card)) :
    let live := site.withMaterialPhases phase wave
    let P := finiteNormalMean Finset.univ mean.summands
    QuarticComponentSolve live.chart live.obs i.succ
      (mixedLowerForcing live.demand U.weight V.weight Z.weight i)
      live.reference m (Real.sqrt live.amplitude) live.σ live.amplitude live.δ
      (K_mean + 2) (E_mean + 2) {QuarticWeight.fromComponents «D».wavelength P modes} := by
  intro live P
  let grade := quarticFeedbackBase m (nativeGridFeedbackDepth n r) i
  have full := RegisteredGridSpectrum.physical_mean (q := q) site phase wave G j dual basis
    r m raw cost mean «D» read value error
  have width : 0 ≤ live.δ := Real.rpow_nonneg site.positive.le _
  have eq : (Finset.univ.filter fun a ↦ ¬ (mixedGridLabel G.labels a).support.card ≤ 1) =
      (Finset.univ.filter fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  refine quarticComponentSolve_retain_field (N := grade) (K := K_mean + 2) (fee := E_mean + 2)
    (W := QuarticWeight.fromComponents «D».wavelength P modes) ?_
    (quarticFeedbackBase_ge m (nativeGridFeedbackDepth n r) i)
    site.positive.le width le_rfl le_rfl rfl
  refine ⟨G.count, «D», {P}, fun _ a ↦ {modes a}, ?_, ?_, ?_, ⟨P, rfl, full⟩, ?_⟩
  · rintro W ⟨P', hp, V', hv, hW⟩
    have ep : P' = P := hp
    have ev : V' = modes := funext fun a ↦ hv a
    subst P' V'
    exact hW
  · intro b z hz
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine split_payment_general («D».packetValue b z)
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) ?_ (one b z hz).1 ?_
    · rw [value]
      exact (mean.paidPosition b z hz).trans (mul_le_mul_of_nonneg_right hmove
        (mul_nonneg (Real.rpow_nonneg site.positive.le _) (Real.rpow_nonneg width _)))
    · rw [eq]
      exact (many b z hz).1
  · intro b z hz k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine split_payment_general («D».packetError b z k)
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) ?_ ((one b z hz).2 k hk) ?_
    · rw [error]
      exact (mean.paidError b z hz k hk).trans
        (mul_le_mul_of_nonneg_right hlast (Real.rpow_nonneg site.positive.le _))
    · rw [eq]
      exact (many b z hz).2 k hk
  · intro _ _ _ a
    refine ⟨modes a, rfl, ?_⟩
    by_cases small : (mixedGridLabel G.labels a).support.card ≤ 1
    · exact pureModes a small
    · exact mixedModes a (by omega)

private theorem unit_mode_sums_of_discount {h A g B K E₀ S₀ velocity error loss : ℝ} {L r : ℕ}
    (hh : 0 < h) (h1 : h ≤ 1) (hA : 0 ≤ A) (smallA : A ≤ 1 / 100)
    (hr : r ≤ 2) (hB : 0 ≤ B) (hK : 0 ≤ K) (hE : 0 ≤ E₀)
    (reserve : loss ≤ 1 / 160) (depth : 3 ≤ g * ((L + 1 : ℕ) : ℝ))
    (move : K * B * h ^ (3 / 160 : ℝ) ≤ 1) (last : E₀ * B * h ^ (3 / 160 : ℝ) ≤ 1) :
    let v := h ^ A
    let i := r + 1
    S₀ ≤ B * h ^ (-loss) * v ^ (-3 * (r : ℝ) / 2) →
    velocity ≤ K * v ^ (-3 / 2 : ℝ) * S₀ →
    error ≤ E₀ * h ^ (g * ((L + 1 : ℕ) : ℝ)) * S₀ →
    (Real.sqrt h) ^ (i + 1) * velocity ≤ 1 * (h ^ (((i : ℝ) + 1) / 2 - 1 / 40) * v ^ (-3 * (i : ℝ) / 2)) ∧
    (Real.sqrt h) ^ (i + 1) * error ≤ 1 * h ^ (2 + 1 / 8 : ℝ) := by
  intro v i active movement residual
  have charged : S₀ ≤ (B * h ^ (3 / 160 : ℝ)) * h ^ (-(loss + 3 / 160)) * v ^ (-3 * (r : ℝ) / 2) := by
    rw [mul_assoc B, ← Real.rpow_add hh, show (3 : ℝ) / 160 + -(loss + 3 / 160) = -loss by ring]
    exact active
  have entered : loss + 3 / 160 ≤ 1 / 40 := by linarith only [reserve]
  have paid := integerReturn_quartic_purchase (r := r) (L := L) hh h1 hA smallA hr
    (mul_nonneg hB (Real.rpow_nonneg hh.le _)) hK hE entered depth charged movement residual
  rw [mul_assoc] at move last
  have vv : 0 < v := Real.rpow_pos_of_pos hh _
  exact ⟨paid.1.trans (mul_le_mul_of_nonneg_right move
      (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg vv.le _))),
    paid.2.trans (mul_le_mul_of_nonneg_right last (Real.rpow_nonneg hh.le _))⟩

/-- General-price discounted-return solve directly from `mixedModeFitsFour` (without requiring
`(c.meanMovement : ℝ) ≤ 3` or `(c.meanError : ℝ) ≤ 3`!), returning
`QuarticComponentSolve ... ((c.meanMovement : ℝ) + 1) ((c.meanError : ℝ) + 1)`. -/
theorem componentSolve_of_mixedModeFitsFour
    {Cut : Type*} [DecidableEq Cut]
    {L : MixedPhysicalSite κ idx n M} {R : MixedInverseRates} {c : MixedStageRates}
    {m depth : ℕ} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    {cover : MixedPrimaryCover L U}
    (S₀ : MixedStageInput (Cut := Cut) (q := q) j dual basis L R c m depth U V Z i cover)
    (paid : mixedModeFitsFour (q := q) j dual basis L R c m depth i cover.countRate cover.loss)
    (priorB : 1 ≤ i.val → L.uses V (L.forcing U U U 0))
    (priorC : 2 ≤ i.val → L.uses Z (L.forcing U V U 1)) :
    QuarticComponentSolve L.chart L.obs i.succ (mixedLowerForcing L.demand U.weight V.weight Z.weight i)
      L.reference m (Real.sqrt L.amplitude) L.σ L.amplitude L.δ
      ((c.meanMovement : ℝ) + 1) ((c.meanError : ℝ) + 1) {(S₀.output j dual basis).weight} := by
  obtain ⟨tight, discount⟩ := paid
  let fees := mixedUnitFees (κ := κ) («ι» := idx) (q := q) (M := M) j dual basis R m depth
  let «D» := S₀.data j dual basis
  let H := mixedLowerForcing L.demand U.weight V.weight Z.weight i
  let P := finiteNormalMean Finset.univ S₀.summands
  let modes := fun a ↦ (S₀.piece j dual basis a).paid.mode
  have physicalMean := QuarticComponentData.MeanReady.of_normalized_reference «D» L.chart L.obs H
    L.scale L.reference L.smooth L.slope L.δ m P (S₀.paidMean j dual basis)
  have sums (b : idx) (z : CriticalEmbedding.E n) (hz : z ∈ L.obs b) (k : ℕ) (hk : k ≤ m) := by
    have spec := mixedUnitFees_spec (κ := κ) («ι» := idx) (q := q) (M := M) j dual basis R m depth
    have C₀ : 0 ≤ fees.1 := zero_le_one.trans spec.1
    have K₀ : 0 ≤ fees.2 := spec.2.1
    have hT : 0 ≤ L.transition m :=
      zero_le_one.trans (L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside m).1
    have hv : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
    have nonnegM : 0 ≤ mixedMovementPrice (L.transition m) c.determinant fees.2 m depth := by
      dsimp only [mixedMovementPrice, packetTransitionPrice]; positivity
    have nonnegE : 0 ≤ mixedLastPrice (L.transition m) fees.1 c.determinant fees.2 m depth := by
      dsimp only [mixedLastPrice, packetTransportPrice]; positivity
    have bound := mixedComponentData_charges S₀.words j L.chart depth m L.positive L.slope_le hv
      spec.1 K₀ c.determinant.2 hT S₀.smallGain (fun a ↦ (S₀.geometry a).seed_pos.le)
      S₀.band S₀.meanValue S₀.meanError b z
    let B := (c.cut : ℝ) * (1 + 2 * (cover.countRate : ℝ)) ^ (i.val + 2) * c.seed
    have discounted (a x : ℝ) (ha : 0 ≤ a) (hf : (a + x) * L.amplitude ^ (3 / 160 : ℝ) ≤ 1) :
        x * L.amplitude ^ (3 / 160 : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha)
        (Real.rpow_nonneg L.positive.le _)).trans hf
    exact unit_mode_sums_of_discount (r := i.val) (L := depth) L.positive L.small
      L.exponent_nonneg L.exponent_small (by omega)
      (show 0 ≤ B by dsimp only [B]; positivity)
      nonnegM nonnegE tight S₀.depthGain
      (discounted _ _ c.meanMovement.property discount.1)
      (discounted _ _ c.meanError.property discount.2)
      (S₀.seedSum j dual basis b z hz priorB priorC) bound.1 (bound.2 k hk)
  refine ⟨S₀.count, «D», {P}, fun _ a ↦ {modes a}, ?_, ?_, ?_, ⟨P, rfl, physicalMean⟩, ?_⟩
  · rintro W ⟨P', hp, V', hv', eq⟩
    have ep : P' = P := hp
    have ev : V' = modes := funext fun a ↦ hv' a
    subst P' V'
    exact eq
  · intro b z hz
    rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_add]
    exact (add_le_add (S₀.meanMovement b z hz) (sums b z hz 0 (Nat.zero_le m)).1).trans_eq
      (by simp only [Fin.val_succ]; ring)
  · intro b z hz k hk
    rw [abs_of_nonneg (Real.sqrt_nonneg _), mul_add]
    exact (add_le_add (S₀.meanLast b z hz k hk) (sums b z hz k hk).2).trans_eq
      (by ring)
  · intro _ _ _ a
    exact ⟨modes a, rfl, (S₀.paidModes j dual basis a).1⟩

omit [CompactSpace M] in
/-- `PaidModes` on a book with `3 ≤ meanMovement i` and `3 ≤ meanError i` (automatic for
`MenuReceipt` whenever `3 ≤ k`) automatically transfers to `compactSplitBook`, where it upgrades
directly to `mixedReturnFitsFour` at the exact same amplitude ceiling. -/
theorem paidModes_to_compactSplitBook
    (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag)
    {r m : ℕ} {inverse : Fin 3 → MixedInverseRates} {seed : NativeGridSeedCosts} {limit : ℝ}
    (paid : PaidModes (q := q) j dual basis ag geometry r m inverse seed limit)
    (hmove : ∀ i : Fin 3, (3 : ℝ≥0) ≤ seed.meanMovement i)
    (herr : ∀ i : Fin 3, (3 : ℝ≥0) ≤ seed.meanError i) :
    PaidModes (q := q) j dual basis ag geometry r m inverse (compactSplitBook seed) limit := by
  intro L hatlas hwin hamp i rate loss hmany hlow
  let d := nativeGridFeedbackDepth n r
  let R := fun t ↦ (MaterialGridKernelCosts.rates basis (inverse t)).buffered
  let raw := fun t ↦ MaterialGridKernelCosts.rates basis (inverse t)
  have hcomp := compactSplitBook_invariants (κ := Key) (q := q) j dual basis ag geometry r m raw seed
    ⟨1, zero_lt_one⟩
  have hP : nativeGridFeedbackParameters (κ := Key) («ι» := idx) (q := q) (M := M) j dual basis r m R
      ((compactSplitBook seed).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m)
      (nativeGridCountRate idx n) =
      nativeGridFeedbackParameters (κ := Key) («ι» := idx) (q := q) (M := M) j dual basis r m R
      (seed.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m)
      (nativeGridCountRate idx n) := hcomp.1
  have hB : prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M) j dual basis m d R
      ((compactSplitBook seed).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m)
      (nativeGridCountRate idx n) =
      prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M) j dual basis m d R
      (seed.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m)
      (nativeGridCountRate idx n) := hcomp.2.1
  have hlow' : (loss : ℝ) ≤ (seed.primaryCount.loss : ℝ) *
      ((nativeGridFeedbackParameters (κ := Key) («ι» := idx) (q := q) (M := M) j dual basis r m R
        (seed.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m)
        (nativeGridCountRate idx n)).β +
       (nativeGridFeedbackParameters (κ := Key) («ι» := idx) (q := q) (M := M) j dual basis r m R
        (seed.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m)
        (nativeGridCountRate idx n)).η) := by
    rwa [hP] at hlow
  obtain ⟨⟨hres, hbill1, hbill2⟩, hinv⟩ := paid L hatlas hwin hamp i rate loss hmany hlow'
  have hgain : 0 ≤ L.amplitude ^ (3 / 160 : ℝ) := Real.rpow_nonneg L.positive.le _
  have hm3 : ((3 : ℝ≥0) : ℝ) ≤ (seed.meanMovement i : ℝ) := by exact_mod_cast hmove i
  have he3 : ((3 : ℝ≥0) : ℝ) ≤ (seed.meanError i : ℝ) := by exact_mod_cast herr i
  refine ⟨⟨?_, ?_, ?_⟩, hinv⟩
  · change 0 + ((i.val + 2 : ℕ) : ℝ) * (loss : ℝ) +
      (((prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M) j dual basis m d R
        ((compactSplitBook seed).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m)
        (nativeGridCountRate idx n)).1 i).loss : ℝ) *
      ((nativeGridFeedbackParameters (κ := Key) («ι» := idx) (q := q) (M := M) j dual basis r m R
        ((compactSplitBook seed).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m)
        (nativeGridCountRate idx n)).β +
       (nativeGridFeedbackParameters (κ := Key) («ι» := idx) (q := q) (M := M) j dual basis r m R
        ((compactSplitBook seed).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m)
        (nativeGridCountRate idx n)).η) ≤ 1 / 160
    rw [hP, hB]
    exact hres
  · refine (mul_le_mul_of_nonneg_right ?_ hgain).trans hbill1
    change (3 : ℝ) + _ ≤ (seed.meanMovement i : ℝ) + _
    exact add_le_add (by simpa only [NNReal.coe_ofNat] using hm3) le_rfl
  · refine (mul_le_mul_of_nonneg_right ?_ hgain).trans hbill2
    change (3 : ℝ) + _ ≤ (seed.meanError i : ℝ) + _
    exact add_le_add (by simpa only [NNReal.coe_ofNat] using he3) le_rfl

end Invariants

end CompactSplitBook

/-! ## Section 3: Conflict B — `MenuReceipt` loss & reserve invariants for `history_fine_return_loss` -/

section MenuReserveInvariants

variable {Test : Type*} [Fintype Test] {n q : ℕ}
  {M idx S F J : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)

omit [DecidableEq J] in
/-- `MaterialGridKernelCosts.rates basis` is definitionally idempotent, discharging the
`stable` hypothesis of `history_mixed_blanks` automatically for `plan.inverse r`. -/
theorem materialGridKernelCosts_rates_idempotent (R : MixedInverseRates) :
    MaterialGridKernelCosts.rates basis (MaterialGridKernelCosts.rates basis R) =
      MaterialGridKernelCosts.rates basis R := rfl

omit [CompactSpace M] [DecidableEq idx] in
/-- Any `sampledSeed` (and its `compactSplitBook`) automatically satisfies all three
`history_fine_return_loss` preconditions whenever `loss.secondLoss` covers the stage-0
cubic reserve `8 * (quarticFeedbackBase m depth 0 + 3)`. -/
theorem sampledSeed_history_return_invariants
    (r : ℕ) (loss : SamplingLosses Test) (price : SamplingPrices Test)
    (hsec : ((8 * (quarticFeedbackBase (samplingGrade r) (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0) ≤
      loss.secondLoss) :
    let m := samplingGrade r
    let depth := nativeGridFeedbackDepth n r
    let cost := sampledSeed ag geometry r loss price
    let base := compactSplitBook cost
    (cost.mean 0).loss = 0 ∧
    cost.primary.loss = cost.primaryCount.loss + ((quarticFeedbackOrder m depth : ℕ) : ℝ≥0) ∧
    ((8 * (quarticFeedbackBase m depth 0 + 3) : ℕ) : ℝ≥0) ≤ (cost.mean 1).loss ∧
    (base.mean 0).loss = 0 ∧
    base.primary.loss = base.primaryCount.loss + ((quarticFeedbackOrder m depth : ℕ) : ℝ≥0) ∧
    ((8 * (quarticFeedbackBase m depth 0 + 3) : ℕ) : ℝ≥0) ≤ (base.mean 1).loss := by
  intro m depth cost base
  have hcal := calibratedSpatialMomentGaussianSeedCosts_losses
    (Atlas₁ := idx) (dim₁ := n) (Manifold₁ := M)
    (normalPurchase n r loss price) ag geometry r m price.multiplicity price.nodes
    loss.dimension loss.exponent price.mass price.intensity price.shape price.frequency
  have hnorm := normalPurchase_paid n r loss price
  have hm0 : (cost.mean 0).loss = 0 := (hcal.2.2 0).trans hnorm.1
  have hm1 : (cost.mean 1).loss = loss.secondLoss := (hcal.2.2 1).trans hnorm.2.1
  have hprim : cost.primary.loss = cost.primaryCount.loss + ((quarticFeedbackOrder m depth : ℕ) : ℝ≥0) :=
    hcal.2.1.trans (congrArg (· + _) hcal.1.symm)
  have hres : ((8 * (quarticFeedbackBase m depth 0 + 3) : ℕ) : ℝ≥0) ≤ (cost.mean 1).loss := by
    rw [hm1]
    exact hsec
  exact ⟨hm0, hprim, hres, hm0, hprim, hres⟩

/-- Every `MenuReceipt` with `8 * (quarticFeedbackBase m depth 0 + 3) ≤ (loss r).secondLoss`
automatically certifies all `history_fine_return_loss` preconditions, `≤ 3` split bounds,
parameter/book preservation, and (for `1 ≤ k`) exact `historyFirstBook` / `compactPhysicalBook`
identity on `compactSplitBook (plan.seed r)`. -/
theorem menuReceipt_compactSplitBook_invariants
    {Tag : Type*} [Fintype Tag]
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
    {raw : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test} {required : HistoryFloor}
    {r k : ℕ} {plan : SpatialGridPriceBook}
    (receipt : MenuReceipt (q := q) j dual basis ag geometry collar orders loss minimum raw metric
      menu required r k plan)
    (hsec : ((8 * (quarticFeedbackBase (samplingGrade r) (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0) ≤
      (loss r).secondLoss) :
    let m := samplingGrade r
    let depth := nativeGridFeedbackDepth n r
    let rawRates := fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let R := fun i : Fin 3 ↦ (rawRates i).buffered
    let base := compactSplitBook (plan.seed r)
    (base.mean 0).loss = 0 ∧
    base.primary.loss = base.primaryCount.loss + ((quarticFeedbackOrder m depth : ℕ) : ℝ≥0) ∧
    ((8 * (quarticFeedbackBase m depth 0 + 3) : ℕ) : ℝ≥0) ≤ (base.mean 1).loss ∧
    (∀ i : Fin 3, (base.meanMovement i : ℝ) ≤ 3 ∧ (base.meanError i : ℝ) ≤ 3) ∧
    pricedGridParameters (κ := Key) (q := q) j dual basis ag geometry r m rawRates base =
      samplingAt (q := q) j dual basis ag geometry plan r ∧
    prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M) j dual basis m depth R
      (base.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m)
      (nativeGridCountRate idx n) =
    prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M) j dual basis m depth R
      ((plan.seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m)
      (nativeGridCountRate idx n) ∧
    (1 ≤ k → compactPhysicalBook (historyFirstBook (firstMeanOrder n r) (compactLaterBook (plan.seed r))) = base) := by
  intro m depth rawRates R base
  have hseed := receipt.2.2.2.1
  have hmeanRes := receipt.2.2.2.2.1
  have hinv := sampledSeed_history_return_invariants ag geometry r (loss r)
    ((HistoryMenu.tariff menu r (plan.quoteHistory r) k).reserve n r k (raw r) metric) hsec
  have hm0 : (base.mean 0).loss = 0 := by
    change ((compactSplitBook (plan.seed r)).mean 0).loss = 0
    rw [hseed]
    exact hinv.2.2.2.1
  have hprim : base.primary.loss = base.primaryCount.loss + ((quarticFeedbackOrder m depth : ℕ) : ℝ≥0) := by
    change (compactSplitBook (plan.seed r)).primary.loss =
      (compactSplitBook (plan.seed r)).primaryCount.loss + _
    rw [hseed]
    exact hinv.2.2.2.2.1
  have hres : ((8 * (quarticFeedbackBase m depth 0 + 3) : ℕ) : ℝ≥0) ≤ (base.mean 1).loss := by
    change _ ≤ ((compactSplitBook (plan.seed r)).mean 1).loss
    rw [hseed]
    exact hinv.2.2.2.2.2
  have hcomp := compactSplitBook_invariants (κ := Key) (q := q) j dual basis ag geometry r m rawRates
    (plan.seed r) ⟨1, zero_lt_one⟩
  refine ⟨hm0, hprim, hres, fun _ ↦ ⟨le_rfl, le_rfl⟩, hcomp.1, hcomp.2.1, ?_⟩
  intro hk1
  have hunit : (1 : ℝ≥0) ≤ ((plan.seed r).mean 0).coefficient := by
    have hk : (1 : ℝ≥0) ≤ (k : ℝ≥0) := by exact_mod_cast hk1
    exact hk.trans (hmeanRes.2.2.2.1 0)
  exact (historyFirstBook_compactLaterBook_eq (firstMeanOrder n r) (plan.seed r) hm0 hunit
    hmeanRes.2.2.1).2

/-- Companion to `MenuReceipt.primary_grid`: `compactSplitBook (plan.seed r)` also retains the
exact `sampledPrimarySeedRate` identity for `(bookₛ base).2 0`. -/
theorem menuReceipt_primary_grid_compactSplitBook
    {Tag : Type*} [Fintype Tag]
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
    {raw : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test} {required : HistoryFloor}
    {r k : ℕ} {plan : SpatialGridPriceBook}
    (receipt : MenuReceipt (q := q) j dual basis ag geometry collar orders loss minimum raw metric
      (HistoryMenu.withPrimaryUnit menu) required r k plan) :
    let history := plan.quoteHistory r
    let common := HistoryMenu.tariff (HistoryMenu.withPrimaryUnit menu) r history k
    let m := samplingGrade r
    let depth := nativeGridFeedbackDepth n r
    let chart := returnedVelocityAtlasBudget ag geometry.window geometry.closed geometry.inside m depth
    let R := fun i ↦ (MaterialGridKernelCosts.rates basis (plan.inverse r i)).buffered
    let base := compactSplitBook (plan.seed r)
    let cost := base.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
    let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m depth R cost (nativeGridCountRate idx n)
    1 ≤ common.mass ∧ 1 ≤ common.intensity ∧ 1 ≤ common.shape ∧
    base.primaryCount = samplingGridCountRate n (common.multiplicity * common.nodes)
      2 (loss r).dimension (loss r).exponent ∧
    book.2 0 = sampledPrimarySeedRate base.primaryCount
      (common.mass * common.intensity) common.shape common.frequency chart
      (quarticFeedbackOrder m depth) := by
  have pg := MenuReceipt.primary_grid (q := q) j dual basis ag geometry collar receipt
  exact ⟨pg.1, pg.2.1, pg.2.2.1, pg.2.2.2.1, pg.2.2.2.2.1⟩

end MenuReserveInvariants

/-! ## Section 4: Conflict C — Unified pre-state cap + connection to the fourth-order tensor on `last` -/

section UnifiedFourthBudget

variable {Test : Type*} [Fintype Test] {n q : ℕ}
  {M idx : Type*} {S : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (ag : BufferedScalarAtlas idx n M) (geometry : MixedPriceGeometry ag)

/-- Exact chart-tariff harmonic return surcharge added to `cost.mean t` before observing the state. -/
def unifiedHarmonicExtra (r m : ℕ) (raw : Fin 3 → MixedInverseRates)
    (cost : NativeGridSeedCosts) (t : Fin 2) (fixed growth : ℝ≥0) : ℝ≥0 :=
  let depth := nativeGridFeedbackDepth n r
  let rates := fun a : Fin 3 ↦ (raw a).buffered
  let prices := cost.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
  let cuts := nativeGridCountRate idx n
  let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
    j dual basis m depth rates prices cuts
  let src := (book.1 t.castSucc).positiveRate
  let grade := quarticFeedbackBase m depth t.castSucc
  let cnt := historyFineCellRate idx n prices.primaryCount
  let rate := historyFineSingleRate src grade fixed growth
  prices.chart t * (cnt.times rate).coefficient

/-- Stage-1 (`middle`) upgraded seed cost book from `base := compactSplitBook (plan.seed r)`. -/
def unifiedMiddleBook (r m : ℕ) (raw : Fin 3 → MixedInverseRates)
    (base : NativeGridSeedCosts) (fixed₀ growth₀ : ℝ≥0) : NativeGridSeedCosts :=
  historyFineReturnBook base 0
    (unifiedHarmonicExtra (q := q) j dual basis ag geometry r m raw base 0 fixed₀ growth₀)

/-- Stage-2 (`last`) upgraded seed cost book from `base → middle → last`. -/
def unifiedLastBook (r m : ℕ) (raw : Fin 3 → MixedInverseRates)
    (base : NativeGridSeedCosts) (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0) : NativeGridSeedCosts :=
  let middle := unifiedMiddleBook (q := q) j dual basis ag geometry r m raw base fixed₀ growth₀
  historyFineReturnBook middle 1
    (unifiedHarmonicExtra (q := q) j dual basis ag geometry r m raw middle 1 fixed₁ growth₁)

private theorem harmonic_return_loss_bound
    (r m : ℕ) (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (hzero : (cost.mean 0).loss = 0)
    (hprim : cost.primary.loss =
      cost.primaryCount.loss + ((quarticFeedbackOrder m (nativeGridFeedbackDepth n r) : ℕ) : ℝ≥0))
    (hres : ((8 * (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0) ≤
      (cost.mean 1).loss)
    (t : Fin 2) (fixed growth : ℝ≥0)
    (hgrowth : growth ≤ ((2 * nativeGridFeedbackDepth n r + 2 + 1 : ℕ) : ℝ≥0)) :
    let depth := nativeGridFeedbackDepth n r
    let rates := fun a : Fin 3 ↦ (raw a).buffered
    let prices := cost.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
    let cuts := nativeGridCountRate idx n
    let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m depth rates prices cuts
    let word := (prepaidGridReturn (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis (rates t.castSucc) (quarticFeedbackBase m depth t.castSucc) depth
      (prices.det t.castSucc)).2
    let src := (book.1 t.castSucc).positiveRate
    let many := mixedActiveSeedRate (t.val + 2) prices.primaryCount (ForcingSeedRate.fixed cuts)
      (src.times word)
    let cnt := historyFineCellRate idx n prices.primaryCount
    let rate := historyFineSingleRate src (quarticFeedbackBase m depth t.castSucc) fixed growth
    (cnt.times rate).loss ≤ max (cost.mean t).loss many.loss := by
  intro depth rates prices cuts book word src many cnt rate
  have hloss := history_fine_return_loss (q := q) j dual basis ag geometry r m raw cost
    hzero hprim hres t (s := 2 * nativeGridFeedbackDepth n r + 2) le_rfl
  dsimp only [depth, rates, prices, cuts, book, word, src, many, cnt, rate] at hloss ⊢
  have hcnt : (historyFineCellRate idx n prices.primaryCount).loss = prices.primaryCount.loss := by
    change 0 + prices.primaryCount.loss = prices.primaryCount.loss
    exact zero_add _
  have hprod : (cnt.times rate).loss = prices.primaryCount.loss + (src.loss + growth) := by
    change cnt.loss + rate.loss = _
    rw [hcnt]
    rfl
  rw [hprod]
  exact (add_le_add le_rfl (add_le_add le_rfl hgrowth)).trans hloss

/-- **Conflict C — Unified Single Pre-State Amplitude Cap.**
Given a `MenuReceipt` at `(plan, r, k)` with stage-0 cubic reserve in `(loss r).secondLoss`,
pre-state harmonic bounds `(fixed₀, growth₀)`, `(fixed₁, growth₁)`, and spare error exponent
`ε_err : Pos`, produces ONE pre-state `cap : Pos` (independent of any failed state `(r, p)`)
that simultaneously funds:
1. `fundedCap` of `plan` (all `SamplingEntry` bounds, `samplingBounds`, collar & band limits),
2. `pricedGridAmplitudeCap` for all four books `plan.seed r`, `base`, `middle`, `last`,
3. `history_fine_return_gate` across `(base, middle, last)`,
4. `meanMovement i * h^(1/40) ≤ 3` and `meanError i * h^ε_err ≤ 3` for all `i : Fin 3`,
5. `((quarticGramSeedRate (order 2) ((bookₛ last).2 0) ((bookₛ last).2 1) ((bookₛ last).2 2) 2).coefficient : ℝ) * h^(blockExponent r / 64) ≤ 1`
on the harmonic-upgraded `last` book! -/
theorem exists_unified_fourth_budget_cap
    (collar : MaterialPhaseCollar ag geometry.window)
    {Tag : Type*} [Fintype Tag]
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
    {rawPos : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test} {required : HistoryFloor}
    {r k : ℕ} {plan : SpatialGridPriceBook}
    (receipt : MenuReceipt (q := q) j dual basis ag geometry collar orders loss minimum rawPos metric
      menu required r k plan)
    (hsec : ((8 * (quarticFeedbackBase (samplingGrade r) (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0) ≤
      (loss r).secondLoss)
    (fixed₀ growth₀ fixed₁ growth₁ : ℝ≥0)
    (hgrowth₀ : growth₀ ≤ ((2 * nativeGridFeedbackDepth n r + 2 + 1 : ℕ) : ℝ≥0))
    (hgrowth₁ : growth₁ ≤ ((2 * nativeGridFeedbackDepth n r + 2 + 1 : ℕ) : ℝ≥0))
    (ε_err : Pos) :
    let m := samplingGrade r
    let depth := nativeGridFeedbackDepth n r
    let rawRates := fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let R := fun i : Fin 3 ↦ (rawRates i).buffered
    let base := compactSplitBook (plan.seed r)
    let middle := unifiedMiddleBook (q := q) j dual basis ag geometry r m rawRates base fixed₀ growth₀
    let last := unifiedLastBook (q := q) j dual basis ag geometry r m rawRates base fixed₀ growth₀ fixed₁ growth₁
    let par := fun K : NativeGridSeedCosts ↦
      pricedGridParameters (κ := Key) (q := q) j dual basis ag geometry r m rawRates K
    let book := fun K : NativeGridSeedCosts ↦
      prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M) j dual basis m depth R
        (K.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m)
        (nativeGridCountRate idx n)
    let fraction := fundedFraction j dual basis ag geometry collar plan r
    let amount := historyFineWeightQuote (q := q) j dual basis ag geometry r m rawRates
    let quote := max 1 (max (amount base) (max (amount middle) (amount last)))
    let fourthRate := quarticGramSeedRate (quarticFeedbackSourceOrder m depth 2)
      ((book last).2 0) ((book last).2 1) ((book last).2 2) 2
    -- Parameter, loss, and book equalities across all four books
    par last = samplingAt (q := q) j dual basis ag geometry plan r ∧
    par middle = samplingAt (q := q) j dual basis ag geometry plan r ∧
    par base = samplingAt (q := q) j dual basis ag geometry plan r ∧
    (book middle).2 0 = (book (plan.seed r)).2 0 ∧
    (book last).2 0 = (book (plan.seed r)).2 0 ∧
    (book last).2 1 = (book middle).2 1 ∧
    (∀ i, ((book last).1 i).loss = ((book (plan.seed r)).1 i).loss ∧
      ((book last).2 i).loss = ((book (plan.seed r)).2 i).loss) ∧
    (∀ K, K = base ∨ K = middle ∨ K = last →
      (K.mean 0).loss = 0 ∧
      K.primary.loss = K.primaryCount.loss + ((quarticFeedbackOrder m depth : ℕ) : ℝ≥0) ∧
      ((8 * (quarticFeedbackBase m depth 0 + 3) : ℕ) : ℝ≥0) ≤ (K.mean 1).loss ∧
      ∀ i : Fin 3, (K.meanMovement i : ℝ) ≤ 3 ∧ (K.meanError i : ℝ) ≤ 3) ∧
    -- Outgoing harmonic return book identities for middle and last
    (let prices₀ := base.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
     let word₀ := (prepaidGridReturn (κ := Key) («ι» := idx) (q := q) (M := M)
       j dual basis (R 0) (quarticFeedbackBase m depth 0) depth (prices₀.det 0)).2
     let src₀ := ((book base).1 0).positiveRate
     let many₀ := mixedActiveSeedRate 2 prices₀.primaryCount (ForcingSeedRate.fixed (nativeGridCountRate idx n))
       (src₀.times word₀)
     let cnt₀ := historyFineCellRate idx n prices₀.primaryCount
     let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m depth 0) fixed₀ growth₀
     (book middle).2 1 =
       (base.mean 0).plus ((ForcingSeedRate.fixed (prices₀.chart 0)).times ((cnt₀.times rate₀).plus many₀))) ∧
    (let prices₁ := middle.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
     let word₁ := (prepaidGridReturn (κ := Key) («ι» := idx) (q := q) (M := M)
       j dual basis (R 1) (quarticFeedbackBase m depth 1) depth (prices₁.det 1)).2
     let src₁ := ((book middle).1 1).positiveRate
     let many₁ := mixedActiveSeedRate 3 prices₁.primaryCount (ForcingSeedRate.fixed (nativeGridCountRate idx n))
       (src₁.times word₁)
     let cnt₁ := historyFineCellRate idx n prices₁.primaryCount
     let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m depth 1) fixed₁ growth₁
     (book last).2 2 =
       (middle.mean 1).plus ((ForcingSeedRate.fixed (prices₁.chart 1)).times ((cnt₁.times rate₁).plus many₁))) ∧
    -- Single pre-state amplitude cap
    ∃ cap : Pos, (cap : ℝ) < 1 ∧
      (cap : ℝ) ≤ fundedCap (q := q) j dual basis ag geometry collar plan r ∧
      (∀ K, K = plan.seed r ∨ K = base ∨ K = middle ∨ K = last →
        (cap : ℝ) ≤ pricedGridAmplitudeCap (κ := Key) (q := q) j dual basis ag geometry r m rawRates K fraction) ∧
      amount base ≤ quote ∧ amount middle ≤ quote ∧ amount last ≤ quote ∧
      ∀ h : ℝ, 0 < h → h ≤ (cap : ℝ) →
        h ≤ fundedCap (q := q) j dual basis ag geometry collar plan r ∧
        (∀ coeff gain : ℝ, coeff ≤ quote → 1 / 40 ≤ gain → coeff * h ^ gain ≤ 1) ∧
        (∀ i : Fin 3,
          ((plan.seed r).meanMovement i : ℝ) * h ^ (1 / 40 : ℝ) ≤ 3 ∧
          ((plan.seed r).meanError i : ℝ) * h ^ (ε_err : ℝ) ≤ 3) ∧
        (fourthRate.coefficient : ℝ) * h ^ (blockExponent r / 64) ≤ 1 := by
  intro m depth rawRates R base middle last par book fraction amount quote fourthRate
  obtain ⟨hm0, hprim, hres, h3base, hparBase, hbookBase, _⟩ :=
    menuReceipt_compactSplitBook_invariants (q := q) j dual basis ag geometry collar receipt hsec
  have htab := history_fine_return_tables (q := q) j dual basis ag geometry r m rawRates base
    (unifiedHarmonicExtra (q := q) j dual basis ag geometry r m rawRates base 0 fixed₀ growth₀)
    (unifiedHarmonicExtra (q := q) j dual basis ag geometry r m rawRates middle 1 fixed₁ growth₁)
  have hparMid : par middle = samplingAt (q := q) j dual basis ag geometry plan r :=
    htab.1.trans hparBase
  have hparLast : par last = samplingAt (q := q) j dual basis ag geometry plan r :=
    htab.2.1.trans hparBase
  have hbookMid0 : (book middle).2 0 = (book (plan.seed r)).2 0 :=
    htab.2.2.1.trans (congrArg (fun x ↦ x.2 0) hbookBase)
  have hbookLast0 : (book last).2 0 = (book (plan.seed r)).2 0 :=
    htab.2.2.2.1.trans (congrArg (fun x ↦ x.2 0) hbookBase)
  have hbookLast1 : (book last).2 1 = (book middle).2 1 := htab.2.2.2.2.1
  have hlossLast : ∀ i, ((book last).1 i).loss = ((book (plan.seed r)).1 i).loss ∧
      ((book last).2 i).loss = ((book (plan.seed r)).2 i).loss := by
    intro i
    have hl := htab.2.2.2.2.2.2.2.2 i
    exact ⟨hl.1.trans (congrArg (fun x ↦ (x.1 i).loss) hbookBase),
      hl.2.trans (congrArg (fun x ↦ (x.2 i).loss) hbookBase)⟩
  have hmidInvar : (middle.mean 0).loss = 0 ∧
      middle.primary.loss = middle.primaryCount.loss + ((quarticFeedbackOrder m depth : ℕ) : ℝ≥0) ∧
      ((8 * (quarticFeedbackBase m depth 0 + 3) : ℕ) : ℝ≥0) ≤ (middle.mean 1).loss :=
    ⟨hm0, hprim, hres⟩
  have hlastInvar : (last.mean 0).loss = 0 ∧
      last.primary.loss = last.primaryCount.loss + ((quarticFeedbackOrder m depth : ℕ) : ℝ≥0) ∧
      ((8 * (quarticFeedbackBase m depth 0 + 3) : ℕ) : ℝ≥0) ≤ (last.mean 1).loss :=
    ⟨hmidInvar.1, hmidInvar.2.1, hmidInvar.2.2⟩
  have hallInvar : ∀ K, K = base ∨ K = middle ∨ K = last →
      (K.mean 0).loss = 0 ∧
      K.primary.loss = K.primaryCount.loss + ((quarticFeedbackOrder m depth : ℕ) : ℝ≥0) ∧
      ((8 * (quarticFeedbackBase m depth 0 + 3) : ℕ) : ℝ≥0) ≤ (K.mean 1).loss ∧
      ∀ i : Fin 3, (K.meanMovement i : ℝ) ≤ 3 ∧ (K.meanError i : ℝ) ≤ 3 := by
    intro K hK
    rcases hK with rfl | rfl | rfl
    · exact ⟨hm0, hprim, hres, h3base⟩
    · exact ⟨hmidInvar.1, hmidInvar.2.1, hmidInvar.2.2, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
    · exact ⟨hlastInvar.1, hlastInvar.2.1, hlastInvar.2.2, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hmidOut :
      let prices₀ := base.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
      let word₀ := (prepaidGridReturn (κ := Key) («ι» := idx) (q := q) (M := M)
        j dual basis (R 0) (quarticFeedbackBase m depth 0) depth (prices₀.det 0)).2
      let src₀ := ((book base).1 0).positiveRate
      let many₀ := mixedActiveSeedRate 2 prices₀.primaryCount (ForcingSeedRate.fixed (nativeGridCountRate idx n))
        (src₀.times word₀)
      let cnt₀ := historyFineCellRate idx n prices₀.primaryCount
      let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m depth 0) fixed₀ growth₀
      (book middle).2 1 =
        (base.mean 0).plus ((ForcingSeedRate.fixed (prices₀.chart 0)).times ((cnt₀.times rate₀).plus many₀)) := by
    have hb0 := history_fine_return_book (q := q) j dual basis ag geometry r m rawRates base 0
      (historyFineCellRate idx n (base.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m).primaryCount)
      (historyFineSingleRate ((book base).1 0).positiveRate (quarticFeedbackBase m depth 0) fixed₀ growth₀)
    exact hb0.2.2.2 (harmonic_return_loss_bound (q := q) j dual basis ag geometry r m rawRates base
      hm0 hprim hres 0 fixed₀ growth₀ hgrowth₀)
  have hlastOut :
      let prices₁ := middle.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
      let word₁ := (prepaidGridReturn (κ := Key) («ι» := idx) (q := q) (M := M)
        j dual basis (R 1) (quarticFeedbackBase m depth 1) depth (prices₁.det 1)).2
      let src₁ := ((book middle).1 1).positiveRate
      let many₁ := mixedActiveSeedRate 3 prices₁.primaryCount (ForcingSeedRate.fixed (nativeGridCountRate idx n))
        (src₁.times word₁)
      let cnt₁ := historyFineCellRate idx n prices₁.primaryCount
      let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m depth 1) fixed₁ growth₁
      (book last).2 2 =
        (middle.mean 1).plus ((ForcingSeedRate.fixed (prices₁.chart 1)).times ((cnt₁.times rate₁).plus many₁)) := by
    have hb1 := history_fine_return_book (q := q) j dual basis ag geometry r m rawRates middle 1
      (historyFineCellRate idx n (middle.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m).primaryCount)
      (historyFineSingleRate ((book middle).1 1).positiveRate (quarticFeedbackBase m depth 1) fixed₁ growth₁)
    exact hb1.2.2.2 (harmonic_return_loss_bound (q := q) j dual basis ag geometry r m rawRates middle
      hmidInvar.1 hmidInvar.2.1 hmidInvar.2.2 1 fixed₁ growth₁ hgrowth₁)
  -- Construct the single pre-state amplitude cap
  let uOne : Pos := ⟨1, zero_lt_one⟩
  obtain ⟨limGate, hEbase, hEmid, hElast, hAbase, hAmid, hAlast, hGate⟩ :=
    history_fine_return_gate (q := q) j dual basis ag geometry r m rawRates base middle last fraction uOne
  obtain ⟨limComp, hCompLt1, hCompPaid⟩ :=
    compactSplitBook_gate (plan.seed r) ⟨1 / 40, by norm_num⟩ ε_err
  let limGram : Pos := installedSpatialGramLimit r fourthRate 1 zero_lt_one
  have hfundPos : 0 < fundedCap (q := q) j dual basis ag geometry collar plan r :=
    fundedCap_pos (q := q) j dual basis ag geometry collar plan r
  let capVal : ℝ := min (fundedCap (q := q) j dual basis ag geometry collar plan r)
    (min (limGate : ℝ) (min (limComp : ℝ) (limGram : ℝ)))
  have hcapPos : 0 < capVal :=
    lt_min hfundPos (lt_min limGate.property (lt_min limComp.property limGram.property))
  let cap : Pos := ⟨capVal, hcapPos⟩
  have hleFund : (cap : ℝ) ≤ fundedCap (q := q) j dual basis ag geometry collar plan r :=
    min_le_left _ _
  have hleGate : (cap : ℝ) ≤ (limGate : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hleComp : (cap : ℝ) ≤ (limComp : ℝ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hleGram : (cap : ℝ) ≤ (limGram : ℝ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hparLast, hparMid, hparBase, hbookMid0, hbookLast0, hbookLast1, hlossLast,
    hallInvar, hmidOut, hlastOut, cap, hleComp.trans_lt hCompLt1, hleFund, ?_,
    hAbase, hAmid, hAlast, ?_⟩
  · intro K hK
    rcases hK with rfl | rfl | rfl | rfl
    · exact hleFund
    · exact hleGate.trans hEbase
    · exact hleGate.trans hEmid
    · exact hleGate.trans hElast
  · intro h hp hle
    refine ⟨hle.trans hleFund, hGate h hp (hle.trans hleGate),
      hCompPaid h hp (hle.trans hleComp), ?_⟩
    have hg := installedSpatialGramLimit_spec r fourthRate 1 zero_lt_one hp (hle.trans hleGram)
    exact hg.trans (min_le_right _ _)

/-- Any seed book satisfying `K.primary.loss = K.primaryCount.loss + quarticFeedbackOrder m depth`
(automatic for `base`, `middle`, and `last` from every `MenuReceipt`) automatically covers the
stage-2 source order `quarticFeedbackSourceOrder m depth 2 ≤ K.primary.loss`. -/
theorem quarticFeedbackSourceOrder_le_primary_loss (r m : ℕ) (K : NativeGridSeedCosts)
    (hprim : K.primary.loss =
      K.primaryCount.loss + ((quarticFeedbackOrder m (nativeGridFeedbackDepth n r) : ℕ) : ℝ≥0)) :
    ((quarticFeedbackSourceOrder m (nativeGridFeedbackDepth n r) 2 : ℕ) : ℝ≥0) ≤ K.primary.loss := by
  rw [hprim]
  have hle : ((quarticFeedbackSourceOrder m (nativeGridFeedbackDepth n r) 2 : ℕ) : ℝ≥0) ≤
      ((quarticFeedbackOrder m (nativeGridFeedbackDepth n r) : ℕ) : ℝ≥0) := by
    exact_mod_cast quarticFeedbackSourceOrder_le m (nativeGridFeedbackDepth n r) 2
  exact hle.trans (le_add_of_nonneg_left zero_le)

/-- **Direct Same-State Fourth-Order Tensor Estimate from the Unified `last` Book.**
At ANY site `site` (in particular `reachedMixedPhysicalSite` at the failed state `(r, p)`)
whose amplitude satisfies the single pre-state cap `exists_unified_fourth_budget_cap`:
given three `observedVelocityWindow` receipts for `U, V, Z` paid by `(bookₛ last).2 0, 1, 2`
at `N := quarticFeedbackSourceOrder m depth 2` and **fine** width `fineMesh = √(h^(e + 2β))`
(the exact output of `history_fine_return_read` + `history_fine_return_book` for
`U, A₀.output, A₁.output`), we obtain BOTH:
1. the fine-width unit jet bound `ForcingJet N fineMesh O {z} (A₀⁻¹ • mixedFourthZeroTensor) 1`,
2. the **coarse-width** unit jet bound `ForcingJet N coarseMesh O {z} (A₀⁻¹ • mixedFourthZeroTensor) 1`
   (upgraded automatically from `fineMesh` to `coarseMesh = √(h^e)` via `1/80 + 3/4096 < 1/64`!),
3. global smoothness on EVERY maximal chart `ob`. -/
theorem unified_last_book_normalized_fourth_tensor_jet
    {r m : ℕ} (raw : Fin 3 → MixedInverseRates) (last : NativeGridSeedCosts)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (U V Z : MixedPhysicalWeight Key n M)
    (hprimLoss : ((quarticFeedbackSourceOrder m (nativeGridFeedbackDepth n r) 2 : ℕ) : ℝ≥0) ≤
      last.primary.loss) :
    let live := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let N := quarticFeedbackSourceOrder m depth 2
    let R := fun i : Fin 3 ↦ (raw i).buffered
    let prices := last.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
    let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m depth R prices (nativeGridCountRate idx n)
    let P := pricedGridParameters (κ := Key) (q := q) j dual basis ag geometry r m raw last
    let τ := P.β + P.η
    let e := blockExponent r
    let fineMesh : Pos := ⟨Real.sqrt (site.amplitude ^ (e + 2 * P.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let coarseMesh : Pos := ⟨Real.sqrt (site.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (site.amplitude ^ e) ^ (-3 : ℝ) * site.amplitude ^ (-(e / 32))
    let rate := quarticGramSeedRate N (book.2 0) (book.2 1) (book.2 2) 2
    site.exponent = e + 2 * P.β →
    (rate.coefficient : ℝ) * site.amplitude ^ (e / 64) ≤ 1 →
    (∀ a z, z ∈ live.obs a → live.observedVelocityWindow U a N fineMesh (book.2 0) τ 0 z) →
    (∀ a z, z ∈ live.obs a → live.observedVelocityWindow V a N fineMesh (book.2 1) τ 1 z) →
    (∀ a z, z ∈ live.obs a → live.observedVelocityWindow Z a N fineMesh (book.2 2) τ 2 z) →
    (∀ a z, z ∈ live.obs a →
      ∃ O : Set (CriticalEmbedding.E n), IsOpen O ∧ z ∈ O ∧ O ⊆ (live.chart a).target ∧
        ForcingJet N fineMesh O {z}
          (A₀⁻¹ • chartTensorField (live.chart a) (mixedFourthZeroTensor live U V Z).val) 1 ∧
        ForcingJet N coarseMesh O {z}
          (A₀⁻¹ • chartTensorField (live.chart a) (mixedFourthZeroTensor live U V Z).val) 1) ∧
    (∀ ob : OpenPartialHomeomorph M (CriticalEmbedding.E n),
      ob ∈ maximalAtlas 𝓘(ℝ, CriticalEmbedding.E n) ∞ M →
      ContDiffOn ℝ ∞
        (A₀⁻¹ • chartTensorField ob (mixedFourthZeroTensor live U V Z).val) ob.target) := by
  intro live depth N R prices book P τ e fineMesh coarseMesh A₀ rate hwidth hgram hvelU hvelV hvelZ
  have hτ : 0 ≤ τ := add_nonneg P.beta_pos.le P.eta_pos.le
  -- Bound rate.loss * τ ≤ e / 160 and N ≤ rate.loss
  let inv := nativeGridParameterLoss (κ := Key) («ι» := idx) (q := q) (M := M)
    j dual basis r m R prices (nativeGridCountRate idx n)
  let Ktot := feedbackLossTotal Finset.univ inv
  have hK0 : 0 ≤ Ktot := feedbackLossTotal_nonneg _ _
  have hstage : book.1 2 = foldedPhysicalSeedRate j (quarticFeedbackSourceOrder m depth 2) 1
      (prices.mask 2) (book.2 0) (book.2 1) (book.2 2) 2 :=
    prepaidGridBook_stage (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m depth R prices (nativeGridCountRate idx n) 2
  have hfold : rate.loss ≤ (book.1 2).loss := by
    rw [hstage]
    change rate.loss ≤ (0 + (prices.mask 2).loss) + max rate.loss rate.loss
    rw [zero_add, max_self]
    exact le_add_of_nonneg_left bot_le
  have hrateLeK : (rate.loss : ℝ) ≤ Ktot := by
    apply le_trans _ (feedbackLossTotal_term Finset.univ inv (Finset.mem_univ (2 : Fin 3)))
    dsimp only [inv, nativeGridParameterLoss]
    have hb : (rate.loss : ℝ) ≤ ((book.1 2).loss : ℝ) := by exact_mod_cast hfold
    have h4 : (0 : ℝ) ≤ (((2 : Fin 3).val + 2 : ℕ) : ℝ) * (prices.primaryCount.loss : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) prices.primaryCount.loss.property
    linarith only [hb, h4]
  have hrateFee : (rate.loss : ℝ) * τ ≤ e / 160 :=
    (mul_le_mul_of_nonneg_right hrateLeK hτ).trans
      (physicalSamplingParameters_stage_total_fee n r Ktot hK0)
  have hNleRate : (N : ℝ) ≤ (rate.loss : ℝ) := by
    have h0 : last.primary.loss ≤ (book.2 0).loss := le_rfl
    have h1 : (book.2 0).loss ≤ rate.loss := by
      change (book.2 0).loss ≤
        max (max (0 + (book.2 0).loss + (book.2 2).loss) (0 + (book.2 2).loss + (book.2 0).loss))
          (0 + (book.2 1).loss + (book.2 1).loss)
      rw [zero_add]
      exact (le_add_of_nonneg_right zero_le).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    exact_mod_cast (hprimLoss.trans (h0.trans h1))
  have hexpCoarse : e / 64 ≤ e / 32 - (rate.loss : ℝ) * τ - 3 * (2 * P.β) - (N : ℝ) * P.β :=
    fine_to_coarse_fourth_exponent (blockExponent_pos r) P.beta_pos.le P.eta_pos.le
      (Nat.cast_nonneg N) P.fine_width hrateFee hNleRate
  have hexpFine : e / 64 ≤ e / 32 - (rate.loss : ℝ) * τ - 3 * (2 * P.β) := by
    have hNb : 0 ≤ (N : ℝ) * P.β := mul_nonneg (Nat.cast_nonneg N) P.beta_pos.le
    linarith only [hexpCoarse, hNb]
  have hpts : ∀ a z, z ∈ live.obs a →
      ∃ O : Set (CriticalEmbedding.E n), IsOpen O ∧ z ∈ O ∧ O ⊆ (live.chart a).target ∧
        ForcingJet N fineMesh O {z}
          (A₀⁻¹ • chartTensorField (live.chart a) (mixedFourthZeroTensor live U V Z).val) 1 ∧
        ForcingJet N coarseMesh O {z}
          (A₀⁻¹ • chartTensorField (live.chart a) (mixedFourthZeroTensor live U V Z).val) 1 := by
    intro a z hz
    obtain ⟨O₁, f₁, op₁, in₁, tgt₁, j₁, p₁⟩ := hvelU a z hz
    obtain ⟨O₂, f₂, op₂, in₂, _, j₂, p₂⟩ := hvelV a z hz
    obtain ⟨O₃, f₃, op₃, in₃, _, j₃, p₃⟩ := hvelZ a z hz
    let O := (O₁ ∩ O₂) ∩ O₃
    have opO : IsOpen O := (op₁.inter op₂).inter op₃
    have inO : z ∈ O := ⟨⟨in₁, in₂⟩, in₃⟩
    have sub₁ : O ⊆ O₁ := fun _ hy ↦ hy.1.1
    have sub₂ : O ⊆ O₂ := fun _ hy ↦ hy.1.2
    have sub₃ : O ⊆ O₃ := fun _ hy ↦ hy.2
    have tgtO : O ⊆ (live.chart a).target := sub₁.trans tgt₁
    have hδ : live.δ = site.amplitude ^ (e + 2 * P.β) := congrArg (fun x : ℝ ↦ site.amplitude ^ x) hwidth
    rw [hδ] at p₁ p₂ p₃
    let k := fun W : MixedPhysicalWeight Key n M ↦ W.carriers (live.phase a) (live.wavelength a)
    have hraw := mixed_fourth_zero_tensor_chart_jet site phase wave U V Z a N fineMesh O {z}
      opO (Set.singleton_subset_iff.mpr inO) tgtO f₁ f₂ f₃
      (fullVelocityJetTable_restrict_domain j₁ sub₁)
      (fullVelocityJetTable_restrict_domain j₂ sub₂)
      (fullVelocityJetTable_restrict_domain j₃ sub₃)
    have hpaid : rate.Pays site.amplitude (site.amplitude ^ (e + 2 * P.β)) τ 2
        (quarticSourcePrice (k U) (k V) (k Z) N f₁ f₂ f₃ 0 2) :=
      quarticSourcePrice_pays (k U) (k V) (k Z) N 2 0 f₁ f₂ f₃
        site.positive site.small (Real.rpow_pos_of_pos site.positive _) hτ
        ⟨fun l ↦ (j₁ l).1.budget.2.1, p₁⟩
        (fun _ ↦ ⟨fun l ↦ (j₂ l).1.budget.2.1, p₂⟩)
        (fun _ ↦ ⟨fun l ↦ (j₃ l).1.budget.2.1, p₃⟩)
    have htensor : ForcingJet N fineMesh O {z}
        (A₀⁻¹ • chartTensorField (live.chart a) (mixedFourthZeroTensor live U V Z).val)
        ((rate.coefficient : ℝ) * site.amplitude ^ (e / 32 - (rate.loss : ℝ) * τ - 3 * (2 * P.β))) := by
      have hamp : A₀ = site.amplitude ^ (e * (-3 : ℝ) + -(e / 32)) := by
        change (site.amplitude ^ e) ^ (-3 : ℝ) * site.amplitude ^ (-(e / 32)) = _
        rw [← Real.rpow_mul site.positive.le, ← Real.rpow_add site.positive]
      have hampPos : 0 < A₀ := by
        rw [hamp]
        exact Real.rpow_pos_of_pos site.positive _
      have hinvA : A₀⁻¹ = site.amplitude ^ (-(e * (-3 : ℝ) + -(e / 32))) :=
        (congrArg Inv.inv hamp).trans (Real.rpow_neg site.positive.le _).symm
      have hwpow : (site.amplitude ^ (e + 2 * P.β)) ^ (-3 * (2 : ℝ) / 2) =
          site.amplitude ^ ((e + 2 * P.β) * (-3 : ℝ)) := by
        rw [show (-3 * (2 : ℝ) / 2) = -3 by norm_num, ← Real.rpow_mul site.positive.le]
      refine (ForcingJet.scale opO (Set.singleton_subset_iff.mpr inO) A₀⁻¹ hraw).increase ?_
      rw [abs_of_pos (inv_pos.mpr hampPos)]
      refine (mul_le_mul_of_nonneg_left hpaid.bound (inv_nonneg.mpr hampPos.le)).trans_eq ?_
      change A₀⁻¹ * ((rate.coefficient : ℝ) * site.amplitude ^ (-(rate.loss : ℝ) * τ) *
        (site.amplitude ^ (e + 2 * P.β)) ^ (-3 * (2 : ℝ) / 2)) = _
      calc
        _ = (rate.coefficient : ℝ) *
              ((site.amplitude ^ (-(e * (-3 : ℝ) + -(e / 32))) *
                site.amplitude ^ (-(rate.loss : ℝ) * τ)) *
                site.amplitude ^ ((e + 2 * P.β) * (-3 : ℝ))) := by
              rw [hinvA, hwpow]
              ring
        _ = (rate.coefficient : ℝ) *
              site.amplitude ^ (e / 32 - (rate.loss : ℝ) * τ - 3 * (2 * P.β)) := by
              rw [← Real.rpow_add site.positive, ← Real.rpow_add site.positive]
              congr 2
              ring
    have hfineOne : ForcingJet N fineMesh O {z}
        (A₀⁻¹ • chartTensorField (live.chart a) (mixedFourthZeroTensor live U V Z).val) 1 := by
      refine htensor.increase ?_
      calc
        (rate.coefficient : ℝ) * site.amplitude ^ (e / 32 - (rate.loss : ℝ) * τ - 3 * (2 * P.β))
            ≤ (rate.coefficient : ℝ) * site.amplitude ^ (e / 64) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_ge site.positive site.small hexpFine)
                rate.coefficient.property
        _ ≤ 1 := hgram
    obtain ⟨hB1, hBmul⟩ := coarse_le_mul_fine (e := e) site.positive site.small P.beta_pos.le
    have hcoarseRaw := ForcingJet.change_width_of_le_mul (delta := coarseMesh) htensor hB1 hBmul
    have hcoarseOne : ForcingJet N coarseMesh O {z}
        (A₀⁻¹ • chartTensorField (live.chart a) (mixedFourthZeroTensor live U V Z).val) 1 := by
      refine hcoarseRaw.increase ?_
      calc
        (site.amplitude ^ (-P.β)) ^ N *
            ((rate.coefficient : ℝ) * site.amplitude ^ (e / 32 - (rate.loss : ℝ) * τ - 3 * (2 * P.β)))
            = (rate.coefficient : ℝ) *
                ((site.amplitude ^ (-P.β)) ^ N *
                  site.amplitude ^ (e / 32 - (rate.loss : ℝ) * τ - 3 * (2 * P.β))) := by ring
        _ = (rate.coefficient : ℝ) *
              site.amplitude ^ (e / 32 - (rate.loss : ℝ) * τ - 3 * (2 * P.β) - (N : ℝ) * P.β) := by
            rw [rpow_neg_nat_mul_rpow site.positive]
        _ ≤ (rate.coefficient : ℝ) * site.amplitude ^ (e / 64) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge site.positive site.small hexpCoarse)
              rate.coefficient.property
        _ ≤ 1 := hgram
    exact ⟨O, opO, inO, tgtO, hfineOne, hcoarseOne⟩
  refine ⟨hpts, ?_⟩
  intro ob hob
  refine mixed_fourth_zero_tensor_regular live U V Z A₀⁻¹ ?_ ob hob
  intro a z hz
  obtain ⟨O, opO, inO, _, hfineOne, _⟩ := hpts a z hz
  exact ⟨O, opO, inO, hfineOne.smooth⟩

end UnifiedFourthBudget

/-! ## Section 5: Conflict D — Root-level `QuarticBlockPrices` compatibility for unified & two-scale budgets -/

section RootBlockCompatibility

variable {n : ℕ} {idx M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [Fintype idx]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))

/-- Any pre-state total price schedule `(K_tot, E_tot)` covered by `∑ i, K r i` and
`∑ i, fee r i` automatically satisfies the `PhysicalTransferBlocks` velocity and comparison
inequalities of `QuarticBlockPrices` (including `5`-book, `16`-book, general uncompacted
`cost.meanMovement i + 2`, and two-scale `5 + K_P + K_R`). -/
theorem quarticBlockPrices_of_unified_totals
    {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
    {K fee : ℕ → Fin 4 → ℝ≥0} {K_tot E_tot : ℕ → ℝ≥0}
    (prices : QuarticBlockPrices blocks
      (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r + 1)))
        (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r)))
    (hK : ∀ r, K_tot r ≤ ∑ i, K r i) (hE : ∀ r, E_tot r ≤ ∑ i, fee r i) (r : ℕ) :
    4 * (K_tot r : ℝ) ≤ (blocks.block r).velocityPrice ∧
    4 * (E_tot r : ℝ) + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * (K_tot r : ℝ) ^ 2) ≤
      (blocks.block r).comparisonPrice := by
  rw [(prices (r + 1)).1, (prices r).2.2.2, (prices r).2.2.1]
  exact quartic_block_bounds_of_total (hK r) (hE r)

/-- Any four-weight family `W : Fin 4 → QuarticWeight n M` (e.g. `![X, Y + P, Z + R, U_4]`)
whose pointwise `QuarticWeightPrices` at `(r, β, p)` fit within slot bounds `K_slot i ≤ K_tot r`
and `E_slot i ≤ E_tot r` directly yields `PhysicalQuarticPacketSolve` from `QuarticBlockPrices`. -/
theorem physicalQuarticPacketSolve_of_unified_totals
    (ag : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks ag)
    (c : idx → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Y)
    (μ : ℝ) (r : ℕ) (β : ℝ) (p : PhysicalIterationState (n := n) (M := M))
    {K fee : ℕ → Fin 4 → ℝ≥0} {K_tot E_tot : ℕ → ℝ≥0}
    (prices : QuarticBlockPrices blocks
      (fun j ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (j + 1)))
        (K j) (fee j))
      (fun j ↦ quarticBlockVelocityPrice (K j)))
    (hK : K_tot r ≤ ∑ i, K r i) (hE : E_tot r ≤ ∑ i, fee r i)
    (W : Fin 4 → QuarticWeight n M) (K_slot E_slot : Fin 4 → ℝ≥0)
    (hKslot : ∀ i, K_slot i ≤ K_tot r) (hEslot : ∀ i, E_slot i ≤ E_tot r)
    (hweights :
      let ta := TransferAtlas.ofBufferedScalarAtlas ag c s hs
      let d := originalTransferDemand g (installedPosition Fstar p.position ((s : ℝ) * μ))
        ((s : ℝ) * μ) p.amplitude
      let pair := smoothedCorrectionPair (blocks.block r).grade
        (p.width * p.amplitude ^ (blocks.block r).ε) ta.part ta.chart ta.cutoff p.position d
      let v := p.amplitude ^ (blockExponent r + 2 * β)
      ∀ i a, ∀ z ∈ ag.observationSet c s a,
        Nonempty (QuarticWeightPrices i ((QuarticPacketFamily.ofWeights W).forcing pair.2 i)
          (W i) (installedPosition Fstar pair.1 ((s : ℝ) * μ)) (ta.chart a) z
          (blocks.block (r + 1)).grade (Real.sqrt p.amplitude) ((s : ℝ) * μ) p.amplitude v
          (K_slot i) (E_slot i))) :
    PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s : ℝ) * μ) r β p := by
  have hb : 4 * (K_tot r : ℝ) ≤ (blocks.block r).velocityPrice ∧
      4 * (E_tot r : ℝ) + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * (K_tot r : ℝ) ^ 2) ≤
        (blocks.block r).comparisonPrice := by
    rw [(prices (r + 1)).1, (prices r).2.2.2, (prices r).2.2.1]
    exact quartic_block_bounds_of_total hK hE
  have hvel : 4 * (K_tot r : ℝ) ≤ (blocks.block r).velocityPrice := hb.1
  have hcmp : 4 * (E_tot r : ℝ) + (2 : ℝ) ^ (blocks.block (r + 1)).grade * (10 * (K_tot r : ℝ) ^ 2) ≤
      (blocks.block r).comparisonPrice := hb.2
  refine ⟨QuarticPacketFamily.ofWeights W, ?_⟩
  intro a z hz
  let ta := TransferAtlas.ofBufferedScalarAtlas ag c s hs
  let d := originalTransferDemand g (installedPosition Fstar p.position ((s : ℝ) * μ))
    ((s : ℝ) * μ) p.amplitude
  let pair := smoothedCorrectionPair (blocks.block r).grade
    (p.width * p.amplitude ^ (blocks.block r).ε) ta.part ta.chart ta.cutoff p.position d
  let v := p.amplitude ^ (blockExponent r + 2 * β)
  refine ⟨quarticPacketPrices_of_weightPrices W pair.2
    (installedPosition Fstar pair.1 ((s : ℝ) * μ)) (ta.chart a) z (blocks.block r)
    (blocks.block (r + 1)).grade (Real.sqrt p.amplitude) ((s : ℝ) * μ) p.amplitude v
    (K_tot r : ℝ) (E_tot r : ℝ) (K_tot r).property hvel hcmp ?_⟩
  intro i
  exact (hweights i a z hz).some.enlarge p.positive.le (Real.rpow_nonneg p.positive.le _)
    (by exact_mod_cast hKslot i) (by exact_mod_cast hEslot i)

/-- Specialized two-scale `![X, Y + P, Z + R, U_4]` packet solve at `K_tot = 5 + K_P + K_R`,
`E_tot = 5 + L_P + L_R`:
- When `K_P = L_P = K_R = L_R = 0`, recovers the `5`-book.
- When `K_P, K_R, L_P, L_R ≤ 5` (in particular discounted `≤ 1`), `5 + K_P + K_R ≤ 15 ≤ 16`,
  so the canonical `16`-book (`K = fee = 4`) already funds two-scale superpositions without
  changing a single block price! -/
theorem physicalQuarticPacketSolve_of_twoScale_superposition
    (ag : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks ag)
    (c : idx → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Y)
    (μ : ℝ) (r : ℕ) (β : ℝ) (p : PhysicalIterationState (n := n) (M := M))
    {K fee : ℕ → Fin 4 → ℝ≥0}
    (prices : QuarticBlockPrices blocks
      (fun j ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (j + 1)))
        (K j) (fee j))
      (fun j ↦ quarticBlockVelocityPrice (K j)))
    (K_P K_R L_P L_R : ℝ≥0)
    (hK : 5 + K_P + K_R ≤ ∑ i, K r i) (hE : 5 + L_P + L_R ≤ ∑ i, fee r i)
    (W : Fin 4 → QuarticWeight n M)
    (hweights :
      let ta := TransferAtlas.ofBufferedScalarAtlas ag c s hs
      let d := originalTransferDemand g (installedPosition Fstar p.position ((s : ℝ) * μ))
        ((s : ℝ) * μ) p.amplitude
      let pair := smoothedCorrectionPair (blocks.block r).grade
        (p.width * p.amplitude ^ (blocks.block r).ε) ta.part ta.chart ta.cutoff p.position d
      let v := p.amplitude ^ (blockExponent r + 2 * β)
      let K_slot : Fin 4 → ℝ≥0 := ![1, 5 + K_P, 5 + K_R, 5]
      let E_slot : Fin 4 → ℝ≥0 := ![1, 5 + L_P, 5 + L_R, 5]
      ∀ i a, ∀ z ∈ ag.observationSet c s a,
        Nonempty (QuarticWeightPrices i ((QuarticPacketFamily.ofWeights W).forcing pair.2 i)
          (W i) (installedPosition Fstar pair.1 ((s : ℝ) * μ)) (ta.chart a) z
          (blocks.block (r + 1)).grade (Real.sqrt p.amplitude) ((s : ℝ) * μ) p.amplitude v
          (K_slot i) (E_slot i))) :
    PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s : ℝ) * μ) r β p := by
  let K_slot : Fin 4 → ℝ≥0 := ![1, 5 + K_P, 5 + K_R, 5]
  let E_slot : Fin 4 → ℝ≥0 := ![1, 5 + L_P, 5 + L_R, 5]
  refine physicalQuarticPacketSolve_of_unified_totals ag blocks c s hs g Fstar μ r β p
    prices (K_tot := fun _ ↦ 5 + K_P + K_R) (E_tot := fun _ ↦ 5 + L_P + L_R)
    hK hE W K_slot E_slot ?_ ?_ hweights
  · intro i
    fin_cases i <;> dsimp only [K_slot, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    · exact (show (1 : ℝ≥0) ≤ 5 by change (1 : ℝ) ≤ 5; norm_num).trans
        ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le))
    · exact le_add_of_nonneg_right zero_le
    · exact add_le_add (le_add_of_nonneg_right zero_le) le_rfl
    · exact (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
  · intro i
    fin_cases i <;> dsimp only [E_slot, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    · exact (show (1 : ℝ≥0) ≤ 5 by change (1 : ℝ) ≤ 5; norm_num).trans
        ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le))
    · exact le_add_of_nonneg_right zero_le
    · exact add_le_add (le_add_of_nonneg_right zero_le) le_rfl
    · exact (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)

end RootBlockCompatibility

#print axioms compactSplitBook
#print axioms compactLaterBook
#print axioms compactSplitBook_fields
#print axioms compactPhysicalBook_compactLaterBook_eq
#print axioms historyFirstBook_compactLaterBook_eq
#print axioms compactSplitBook_gate
#print axioms compactSplitBook_invariants
#print axioms materialGridMeanData_to_compactSplitBook_direct
#print axioms materialGridMeanData_to_compactSplitBook
#print axioms solve_of_split_modes_general
#print axioms componentSolve_of_mixedModeFitsFour
#print axioms paidModes_to_compactSplitBook
#print axioms materialGridKernelCosts_rates_idempotent
#print axioms sampledSeed_history_return_invariants
#print axioms menuReceipt_compactSplitBook_invariants
#print axioms menuReceipt_primary_grid_compactSplitBook
#print axioms exists_unified_fourth_budget_cap
#print axioms quarticFeedbackSourceOrder_le_primary_loss
#print axioms unified_last_book_normalized_fourth_tensor_jet
#print axioms quarticBlockPrices_of_unified_totals
#print axioms physicalQuarticPacketSolve_of_unified_totals
#print axioms physicalQuarticPacketSolve_of_twoScale_superposition

end CriticalEmbedding.Feedback.Neon2UnifiedBudget
end
