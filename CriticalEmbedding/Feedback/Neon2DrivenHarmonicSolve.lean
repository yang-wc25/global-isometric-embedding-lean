import CriticalEmbedding.Feedback.Neon2UnifiedFourthClosure
import CriticalEmbedding.Feedback.Neon2SingleLetterHarmonicBridge
import CriticalEmbedding.Feedback.SlowSynthesis
import CriticalEmbedding.Feedback.ActualTerminalFirstSplit
import CriticalEmbedding.Feedback.ActualTerminalDelayed
import CriticalEmbedding.Feedback.ActualTerminalInjection
import CriticalEmbedding.Feedback.ActualTerminalLatePower

/-!
# Driven single-letter harmonic solve: closing both local owner-chart PDE leaves (`i : Fin 3`)

Closes Round 3 on top of `CriticalEmbedding.Feedback.Neon2SingleLetterHarmonicBridge` (without
modifying it and without importing `AbsoluteEndpointThreshold`):

1. **Leaf 1 — Driven Forced Edge-0 `SlowPair` Producer (`i : Fin 3`)**:
   - Splits edge `0` via `ActualTerminalFirstSplit.registered_terminal_first_split` (`E₁ = 0, E₂ = 0`,
     `T₁ = R, T₂ = I`) into the homogeneous edge-0 fields `(u₀, v₀)` plus the zero-covector forced
     normal fields `(w₀, z₀)`.
   - Proves `forced_normal_zero_covector_slowPair` via `registered_fine_position_normal` (both
     raw/unscaled with `1 / u^2` and `u^2`-scaled with zero `u`-loss), and
     `homogeneous_edge_slowPair_of_arbitrary_bill` wrapping `SlowSynthesis.registered_fine_slow_fields`
     for arbitrary driven edge bills.
   - Combines them with `ActualTerminalDrive.registered_terminal_driven_balance` (`h^(-3 par.η)`)
     into `driven_terminal_sum_slowPair_scaled` (plugging straight into Round 2's
     `SingleLetterOwnerSolve.slowEnvelope`) AND `driven_terminal_sum_slowPair_unscaled` (handling
     the raw unscaled folded source `quarticFoldedSourceRows` with NO `u^2` factor in `R, I` and
     only `u` in `RegisteredProfileCosts`!).

2. **Leaf 2 — Stage-Agnostic `owner_retuned_strain_stage` (`i : Fin 3`) & Delayed-Balance `dst` → `ownerStrainError`**:
   - Generalizes `SpatialProjectedRetune.owner_retuned_strain` verbatim from stage `0` (`U, U, U, 0`)
     to arbitrary `(U, V, Z, i : Fin 3)` and arbitrary `RegisteredGridSpectrum live U V Z i Cut`
     (consuming `historyMixedSpectrum` at stages `0, 1` AND `twoScaleStage2Spectrum` at stage `2`).
   - Connects `ActualTerminalTable.registered_terminal_paid_table` + `registered_delayed_last_remainder`
     + `registered_terminal_injection` + `MaterialHaarRoom.registered_actual_delayed_terminal_placement`
     → `owner_retuned_strain_stage` in `delayed_placement_to_ownerStrainError_stage`, producing both
     the actual placed edge fields `(U_edge, V_edge)` and the `ownerStrainError` `ForcingJet` with
     `γ = registeredTerminalLateExponent par depth`.
   - Proves `terminal_late_exponent_beats_error_bill`: from `RegisteredHermiteBudget.terminal_late_gap`,
     `9 / 8 + primaryCount.loss * (par.β + par.η) < γ` holds unconditionally, automatically
     discharging `hγ` in `exists_unified_single_letter_fourth_budget_cap`.

3. **Real Downstream Consumer Connections (BOTH Scaled Regime A & Unscaled Raw-Source Regime B)**:
   - **Regime A** (`driven_slot_to_singleLetterOwnerSolve`, `driven_harmonic_complete_split_and_receipts`):
     instantiates Round 2's `SingleLetterOwnerSolve` directly from Leaves 1 + 2 with zero external
     `slowEnvelope` / `ownerStrainError` premises, producing `(harm, p)` for `history_complete_split`
     (`i = 0, 1, 2`) and `HistoryHarmonicReceipts ... (prestateHarmonicFixed ...) 3` (`t = 0, 1`).
   - **Regime B** (`unscaled_driven_harmonic_complete_split_package`,
     `unscaled_driven_harmonic_receipts`): proves that EVEN for raw unscaled folded sources
     (`M_row = C_row * src.value`, NO `u^2` factor; `profiles ~ u * edgeBill`, NO `u^3` factor),
     `(u : ℝ)^(-2) ≤ 2 * δ⁻¹ ≤ 2 * δ^(-3/2)` still pays `quarticModeBill` at stages `i = 0, 1, 2`
     AND `(u : ℝ)^3 * (fee / u^2) = u * fee ≤ fee` STILL satisfies `HistoryHarmonicReceipts` with
     the EXACT same concrete `(prestateHarmonicFixed ..., prestateDrivenGrowth = 3)` (compatible
     with both `Neon2UnifiedBudget` and `Neon2TwoTierUnifiedBudget`).
-/

noncomputable section

open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical

namespace CriticalEmbedding.Feedback.Neon2DrivenHarmonicSolve

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Feedback.Neon2UnifiedBudget
open CriticalEmbedding.Feedback.Neon2SingleLetterHarmonic
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open CriticalEmbedding.SignedPencils.P04
open GlobalEmbedding.Paper.SymmetricSquareNorms

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ ⊕ ℕ)

/-! ## Section 1: Pre-state forced-row lift prices, `SlowPair` sums, & unscaled movement/error margins -/

section PrestatePricesAndAlgebra

/-- Pre-state normal-row lift price from `registered_fine_position_normal` for a forced edge-0
normal row `-(1 / 2) • R` (completely independent of `(r, p)` and `(site, phase, wave, box)`). -/
def forcedNormalLiftPrice (dim J : ℕ) (B₁ invoice : ℝ) : ℝ :=
  (2 : ℝ) ^ J * 2 * (‖registeredRiesz dim‖ * ((2 : ℝ) ^ J * (1 / 2) * registeredCompFee J (max 1 B₁) invoice))

theorem forcedNormalLiftPrice_nonneg (dim J : ℕ) (B₁ invoice : ℝ) :
    0 ≤ forcedNormalLiftPrice dim J B₁ invoice := by
  have hcomp : 0 ≤ registeredCompFee J (max 1 B₁) invoice := registered_comp_nn J (max 1 B₁) invoice
  unfold forcedNormalLiftPrice
  positivity

/-- Total pre-state slow-envelope constant combining the driven homogeneous sum
(`prestateDrivenSlowPrice`) and the forced edge-0 normal row (`forcedNormalLiftPrice * C_row`). -/
def prestateTotalDrivenSlowPrice {n : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dim r m₀ : ℕ) (t : Fin 3)
    (cG G₀ Cχ freq Bβ B₁ invoice C_row : ℝ)
    (L : ℕ) (cost feed : Fin (L + 1) → ℝ) : ℝ≥0 :=
  let grade₀ := quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) t
  prestateDrivenSlowPrice stress dim r m₀ t cG G₀ Cχ freq Bβ B₁ invoice L cost feed +
    (max 0 (forcedNormalLiftPrice dim (grade₀ + 3) B₁ invoice * C_row)).toNNReal

/-- Sum of two `SlowPair`s at the same width `d`, center `c`, and frequency `ξ`. -/
theorem slowPair_add {n J : ℕ} {d : Pos} {c : CriticalEmbedding.E n}
    {ξ : StrongDual ℝ (CriticalEmbedding.E n)} {O : Set (CriticalEmbedding.E n)}
    (op : IsOpen O) {F₁ H₁ F₂ H₂ : CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n)}
    {K₁ K₂ : ℝ}
    (p₁ : SlowPair J d c ξ O F₁ H₁ K₁) (p₂ : SlowPair J d c ξ O F₂ H₂ K₂) :
    SlowPair J d c ξ O (F₁ + F₂) (H₁ + H₂) (K₁ + K₂) := by
  obtain ⟨A₁, B₁, hA₁, hB₁, hrep₁⟩ := p₁
  obtain ⟨A₂, B₂, hA₂, hB₂, hrep₂⟩ := p₂
  have hsum_eq : (d : ℝ) ^ 2 * K₁ + (d : ℝ) ^ 2 * K₂ = (d : ℝ) ^ 2 * (K₁ + K₂) := by ring
  refine ⟨A₁ + A₂, B₁ + B₂,
    (ForcingJet.add op Subset.rfl hA₁ hA₂).increase (le_of_eq hsum_eq),
    (ForcingJet.add op Subset.rfl hB₁ hB₂).increase (le_of_eq hsum_eq), ?_⟩
  intro x hx
  obtain ⟨hF₁, hH₁⟩ := hrep₁ x hx
  obtain ⟨hF₂, hH₂⟩ := hrep₂ x hx
  constructor
  · change F₁ x + F₂ x = _
    rw [hF₁, hF₂]
    simp only [Pi.add_apply, smul_add]
    abel
  · change H₁ x + H₂ x = _
    rw [hH₁, hH₂]
    simp only [Pi.add_apply, smul_add]
    abel

/-- Finite sum of `SlowPair`s over any `Finset Idx` at the same width `d`, center `c`, frequency `ξ`. -/
theorem slowPair_finset_sum {n J : ℕ} {Idx : Type*} [DecidableEq Idx]
    {d : Pos} {c : CriticalEmbedding.E n} {ξ : StrongDual ℝ (CriticalEmbedding.E n)}
    {O : Set (CriticalEmbedding.E n)} (op : IsOpen O)
    (s : Finset Idx)
    (F H : Idx → CriticalEmbedding.E n → CriticalEmbedding.E (criticalDim n))
    (K : Idx → ℝ)
    (hK : ∀ m ∈ s, SlowPair J d c ξ O (F m) (H m) (K m)) :
    SlowPair J d c ξ O (∑ m ∈ s, F m) (∑ m ∈ s, H m) (∑ m ∈ s, K m) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact SlowPair.absent le_rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact slowPair_add op (hK a (Finset.mem_insert_self a s))
      (ih fun m hm ↦ hK m (Finset.mem_insert_of_mem hm))

private theorem movement_bill_from_width
    {h δ ampl factor τ L_cnt L_src g C_cnt C_mov C_src : ℝ} {i : Fin 3}
    (hh : 0 < h) (h1 : h ≤ 1) (hδ : 0 < δ)
    (hfactor : 0 ≤ factor)
    (hδpow : δ ^ (-3 * (i.val : ℝ) / 2) * ampl ≤ factor * δ ^ (-3 * (i.succ.val : ℝ) / 2))
    (hcnt0 : 0 ≤ C_cnt) (hmov0 : 0 ≤ C_mov) (hsrc0 : 0 ≤ C_src)
    (hmargin : (1 / 80 : ℝ) ≤ 1 / 40 - (L_cnt + L_src + g) * τ)
    (hcap : (factor * C_cnt * C_mov * C_src) * h ^ (1 / 80 : ℝ) ≤ 1) :
    (Real.sqrt h) ^ (i.succ.val + 1) *
      ((C_cnt * h ^ (-L_cnt * τ)) *
        (C_mov * (h ^ (-g * τ) * (C_src * h ^ (-L_src * τ) * δ ^ (-3 * (i.val : ℝ) / 2)) * ampl))) ≤
      h ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) * δ ^ (-3 * (i.succ.val : ℝ) / 2) := by
  have hsqrt : (Real.sqrt h) ^ (i.succ.val + 1) = h ^ (((i.succ.val : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hh.le]
    congr 1
    push_cast
    ring
  have hpow : h ^ (-(L_cnt + L_src + g) * τ) ≤ h ^ ((1 / 80 : ℝ) - 1 / 40) :=
    Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith only [hmargin])
  have hC0 : 0 ≤ factor * C_cnt * C_mov * C_src := by positivity
  have hcore : (factor * C_cnt * C_mov * C_src) * h ^ (-(L_cnt + L_src + g) * τ) ≤ h ^ (-1 / 40 : ℝ) := by
    calc
      (factor * C_cnt * C_mov * C_src) * h ^ (-(L_cnt + L_src + g) * τ)
          ≤ (factor * C_cnt * C_mov * C_src) * h ^ ((1 / 80 : ℝ) - 1 / 40) :=
            mul_le_mul_of_nonneg_left hpow hC0
      _ = ((factor * C_cnt * C_mov * C_src) * h ^ (1 / 80 : ℝ)) * h ^ (-1 / 40 : ℝ) := by
            rw [sub_eq_add_neg, Real.rpow_add hh, mul_assoc]
            ring_nf
      _ ≤ 1 * h ^ (-1 / 40 : ℝ) := mul_le_mul_of_nonneg_right hcap (Real.rpow_nonneg hh.le _)
      _ = h ^ (-1 / 40 : ℝ) := one_mul _
  have hrhs_split : h ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) =
      h ^ (((i.succ.val : ℝ) + 1) / 2) * h ^ (-1 / 40 : ℝ) := by
    rw [sub_eq_add_neg, Real.rpow_add hh]
    congr 2
    ring
  have hadd : h ^ (-L_cnt * τ) * (h ^ (-g * τ) * h ^ (-L_src * τ)) =
      h ^ (-(L_cnt + L_src + g) * τ) := by
    rw [← Real.rpow_add hh, ← Real.rpow_add hh]
    congr 1
    ring
  have hlhs_eq :
      (C_cnt * h ^ (-L_cnt * τ)) *
        (C_mov * (h ^ (-g * τ) * (C_src * h ^ (-L_src * τ) * δ ^ (-3 * (i.val : ℝ) / 2)) * ampl)) =
      ((C_cnt * C_mov * C_src) * h ^ (-(L_cnt + L_src + g) * τ)) *
        (δ ^ (-3 * (i.val : ℝ) / 2) * ampl) := by
    rw [← hadd]
    ring
  have hC1 : 0 ≤ (C_cnt * C_mov * C_src) * h ^ (-(L_cnt + L_src + g) * τ) := by
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hh.le _)
  rw [hsqrt, hrhs_split, hlhs_eq, mul_assoc (h ^ (((i.succ.val : ℝ) + 1) / 2)) (h ^ (-1 / 40 : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh.le _)
  calc
    ((C_cnt * C_mov * C_src) * h ^ (-(L_cnt + L_src + g) * τ)) *
        (δ ^ (-3 * (i.val : ℝ) / 2) * ampl)
        ≤ ((C_cnt * C_mov * C_src) * h ^ (-(L_cnt + L_src + g) * τ)) *
            (factor * δ ^ (-3 * (i.succ.val : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hδpow hC1
    _ = ((factor * C_cnt * C_mov * C_src) * h ^ (-(L_cnt + L_src + g) * τ)) *
          δ ^ (-3 * (i.succ.val : ℝ) / 2) := by ring
    _ ≤ h ^ (-1 / 40 : ℝ) * δ ^ (-3 * (i.succ.val : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hcore (Real.rpow_nonneg hδ.le _)

/-- **Unscaled Movement-Bill Algebra (Regime B)**:
Even when the slow-envelope cost carries an explicit `(u : ℝ)^(-2)` factor (as happens for a raw
unscaled folded source `quarticFoldedSourceRows` with NO `u^2` factor!), the clock bound
`δ ≤ 2 * u^2` gives `(u : ℝ)^(-2) ≤ 2 * δ⁻¹ ≤ 2 * δ^(-3/2)`, which STILL fits inside the
`δ^(-3 * i.succ / 2)` movement budget of `quarticModeBill` with ZERO extra loss in `h` or `δ`! -/
theorem unscaled_movement_bill_of_margin
    {h δ u τ L_cnt L_src g C_cnt C_mov C_src : ℝ} {i : Fin 3}
    (hh : 0 < h) (h1 : h ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hu : 0 < u) (hclock : δ ≤ 2 * u ^ 2)
    (hcnt0 : 0 ≤ C_cnt) (hmov0 : 0 ≤ C_mov) (hsrc0 : 0 ≤ C_src)
    (hmargin : (1 / 80 : ℝ) ≤ 1 / 40 - (L_cnt + L_src + g) * τ)
    (hcap : (2 * C_cnt * C_mov * C_src) * h ^ (1 / 80 : ℝ) ≤ 1) :
    (Real.sqrt h) ^ (i.succ.val + 1) *
      ((C_cnt * h ^ (-L_cnt * τ)) *
        (C_mov * (h ^ (-g * τ) * (C_src * h ^ (-L_src * τ) * δ ^ (-3 * (i.val : ℝ) / 2)) / u ^ 2))) ≤
      h ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) * δ ^ (-3 * (i.succ.val : ℝ) / 2) := by
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
  have hinv_u : (u ^ 2)⁻¹ ≤ 2 * δ ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    have hmul : (u ^ 2)⁻¹ * δ ≤ 2 := by
      rw [mul_comm, ← div_eq_mul_inv]
      exact (div_le_iff₀ hu2).mpr hclock
    exact (le_div_iff₀ hδ).mpr hmul
  have hδpow : δ ^ (-3 * (i.val : ℝ) / 2) * (u ^ 2)⁻¹ ≤ 2 * δ ^ (-3 * (i.succ.val : ℝ) / 2) := by
    calc
      δ ^ (-3 * (i.val : ℝ) / 2) * (u ^ 2)⁻¹
          ≤ δ ^ (-3 * (i.val : ℝ) / 2) * (2 * δ ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv_u (Real.rpow_nonneg hδ.le _)
      _ = 2 * (δ ^ (-3 * (i.val : ℝ) / 2) * δ ^ (-1 : ℝ)) := by ring
      _ = 2 * δ ^ (-3 * (i.val : ℝ) / 2 + (-1 : ℝ)) := by rw [← Real.rpow_add hδ]
      _ ≤ 2 * δ ^ (-3 * (i.succ.val : ℝ) / 2) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 ?_) (by norm_num)
            simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
            linarith
  rw [div_eq_mul_inv _ (u ^ 2)]
  exact movement_bill_from_width (i := i) (factor := 2) hh h1 hδ (by norm_num) hδpow hcnt0 hmov0 hsrc0 hmargin hcap

/-- **Automatic Discharge of `hγ` in `exists_unified_single_letter_fourth_budget_cap`**:
On any purchased Hermite schedule with `depth = 2 * nativeGridFeedbackDepth n stage + 1`,
`RegisteredHermiteBudget.terminal_late_gap` (`17/5 < γ`) combined with ANY primary-count loss
satisfying `L_cnt * (par.β + par.η) ≤ blockExponent stage / 160` automatically gives
`9 / 8 + L_cnt * (par.β + par.η) < registeredTerminalLateExponent par depth`! -/
theorem terminal_late_exponent_beats_error_bill
    {n stage depth : ℕ} {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {J dim a material degree : ℕ}
    {par : PhysicalFeedbackParameters n stage} {power : Pos}
    (paid : RegisteredHermiteBudget ids 7 J depth par dim power a material degree)
    (schedule : depth = 2 * nativeGridFeedbackDepth n stage + 1)
    {L_cnt : ℝ} (hL : L_cnt * (par.β + par.η) ≤ blockExponent stage / 160) :
    9 / 8 + L_cnt * (par.β + par.η) < registeredTerminalLateExponent par depth := by
  have hgap := (paid.terminal_late_gap schedule).2
  have he : blockExponent stage ≤ 1 := by linarith only [blockExponent_le stage]
  linarith only [hgap, hL, he]

end PrestatePricesAndAlgebra

/-! ## Section 2: Leaf 1 — Forced edge-0 `SlowPair` producer & driven multi-edge sum -/

section Leaf1ForcedSlowPair

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 220000

variable {n : ℕ} {M idx : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [Fintype idx] [DecidableEq idx]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))

omit [T2Space M] [CompactSpace M] [ChartedSpace X M] [IsManifold IM ∞ M]
  [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx] in
/-- Replacing `actual` by `doubleVisitPhase u c ξ` on an open subset `U₀ ⊆ Ω` where they agree
preserves `RegisteredSlotRepresentatives` (since `homogeneousStress` depends only on the germ!). -/
theorem registeredSlotRepresentatives_congr_carrier
    {dim : ℕ} (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ : ℝ) (G : X → Y) (frame : X → CriticalEmbedding.E dim →L[ℝ] Y)
    (strength : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim)
    (e : OpenPartialHomeomorph M X) {Ω U₀ : Set X} (op : IsOpen U₀) (sub : U₀ ⊆ Ω)
    (c : X) (d : ℝ) (β : Fin 2 → StrongDual ℝ X)
    (χ : X → ℝ) (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    (carrier₁ carrier₂ : X → ℂ) (heq : EqOn carrier₁ carrier₂ U₀)
    (T₁ T₂ : X → StrongDual ℝ S) (U V : M → Y)
    (reps : RegisteredSlotRepresentatives j met μ G frame strength e Ω χ
      (ordinaryReturnCovectors c d β carrier₁ A B a b) carrier₁ T₁ T₂ U V) :
    RegisteredSlotRepresentatives j met μ G frame strength e U₀ χ
      (ordinaryReturnCovectors c d β carrier₂ A B a b) carrier₂ T₁ T₂ U V := by
  have hcov_ev : ∀ x ∈ U₀,
      (fun z ↦ χ z • (ordinaryReturnCovectors c d β carrier₁ A B a b z).1) =ᶠ[𝓝 x]
        (fun z ↦ χ z • (ordinaryReturnCovectors c d β carrier₂ A B a b z).1) ∧
      (fun z ↦ χ z • (ordinaryReturnCovectors c d β carrier₁ A B a b z).2) =ᶠ[𝓝 x]
        (fun z ↦ χ z • (ordinaryReturnCovectors c d β carrier₂ A B a b z).2) := by
    intro x hx
    constructor <;>
    · filter_upwards [op.mem_nhds hx] with z hz
      simp only [ordinaryReturnCovectors, heq hz]
  constructor
  · intro x hx
    have h1 := reps.1 (sub hx)
    have hev := (hcov_ev x hx).1
    have hhom : homogeneousStress j G (fun z ↦ χ z • (ordinaryReturnCovectors c d β carrier₁ A B a b z).1) x =
        homogeneousStress j G (fun z ↦ χ z • (ordinaryReturnCovectors c d β carrier₂ A B a b z).1) x := by
      unfold homogeneousStress packetLeviCivitaForm
      simp only [hev.fderiv_eq, hev.eq_of_nhds]
    refine h1.trans ?_
    dsimp only [registeredSlotVector]
    rw [hhom, hev.eq_of_nhds, heq hx]
  · intro x hx
    have h2 := reps.2 (sub hx)
    have hev := (hcov_ev x hx).2
    have hhom : homogeneousStress j G (fun z ↦ χ z • (ordinaryReturnCovectors c d β carrier₁ A B a b z).2) x =
        homogeneousStress j G (fun z ↦ χ z • (ordinaryReturnCovectors c d β carrier₂ A B a b z).2) x := by
      unfold homogeneousStress packetLeviCivitaForm
      simp only [hev.fderiv_eq, hev.eq_of_nhds]
    refine h2.trans ?_
    dsimp only [registeredSlotVector]
    rw [hhom, hev.eq_of_nhds, heq hx]

omit [T2Space M] [CompactSpace M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx] in
/-- **Forced Normal Edge-0 `SlowPair` (General Unscaled Form)**:
For the zero-covector forced normal fields `(w₀, z₀)` split off edge `0` by
`ActualTerminalFirstSplit.registered_terminal_first_split`, produces an explicit `SlowPair`
directly from `ForcingJet (J + 1) u U₀ U₀ R M_row` and `ForcingJet (J + 1) u U₀ U₀ I M_row`
via `NormalReaderJets.registered_fine_position_normal`! -/
theorem forced_normal_zero_covector_slowPair
    {dim J ord : ℕ} {site : MixedPhysicalSite Key idx n M} {o : idx}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S) (c : X) (hc : c ∈ N₁.domain) (metric : N₁.metric c = met)
    {Ω U₀ window : Set X} {u : Pos} {τ B₁ invoice M_row : ℝ}
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (dom : U₀ ⊆ N₁.domain) (room : U₀ ⊆ window)
    (fit : (u : ℝ) ≤ 2 * τ) (order : J + 1 ≤ ord)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (hGsm : ContDiffOn ℝ ∞ (site.reference ∘ ((site.chart o).symm : X → M)) U₀)
    (β : Fin 2 → StrongDual ℝ X) (ξ : StrongDual ℝ X) (gate : X → ℝ)
    (R I : X → StrongDual ℝ S) (w₀ z₀ : M → Y)
    (hR : ForcingJet (J + 1) u U₀ U₀ R M_row)
    (hI : ForcingJet (J + 1) u U₀ U₀ I M_row)
    (reps : RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ
      (site.reference ∘ ((site.chart o).symm : X → M)) N₁.frame
      (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      (site.chart o) Ω gate
      (ordinaryReturnCovectors c u β (doubleVisitPhase u c ξ) 0 0 0 0)
      (doubleVisitPhase u c ξ) R I w₀ z₀) :
    SlowPair J u c ξ U₀
      (w₀ ∘ ((site.chart o).symm : X → M))
      (z₀ ∘ ((site.chart o).symm : X → M))
      (forcedNormalLiftPrice dim (J + 1) B₁ invoice * M_row / (u : ℝ) ^ 2) := by
  let G := site.reference ∘ ((site.chart o).symm : X → M)
  let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)
  let carrier := doubleVisitPhase u c ξ
  have hpos : ∀ p : S, p ≠ 0 → 0 < met p p := by
    rw [← metric]
    exact N₁.positive c hc
  have hR_half : ForcingJet (J + 1) u U₀ U₀ ((-(1 / 2 : ℝ)) • R) ((1 / 2 : ℝ) * M_row) := by
    have hs := ForcingJet.scale op Subset.rfl (-(1 / 2 : ℝ)) hR
    have habs : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rwa [habs] at hs
  have hI_half : ForcingJet (J + 1) u U₀ U₀ ((-(1 / 2 : ℝ)) • I) ((1 / 2 : ℝ) * M_row) := by
    have hs := ForcingJet.scale op Subset.rfl (-(1 / 2 : ℝ)) hI
    have habs : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rwa [habs] at hs
  let A := fun x ↦ N₁.frame x (registeredRiesz dim (metricRowCoefficient met (N₁.row x) (((-(1 / 2 : ℝ)) • R) x)))
  let B := fun x ↦ N₁.frame x (registeredRiesz dim (metricRowCoefficient met (N₁.row x) (((-(1 / 2 : ℝ)) • I) x)))
  have hA_raw := registered_fine_position_normal N₁ met op dom room fit order rows hpos _ hR_half
  have hB_raw := registered_fine_position_normal N₁ met op dom room fit order rows hpos _ hI_half
  have hcost_eq :
      (2 : ℝ) ^ (J + 1) * 2 * (‖registeredRiesz dim‖ *
        ((2 : ℝ) ^ (J + 1) * ((1 / 2 : ℝ) * M_row) * registeredCompFee (J + 1) (max 1 B₁) invoice)) =
      (u : ℝ) ^ 2 * (forcedNormalLiftPrice dim (J + 1) B₁ invoice * M_row / (u : ℝ) ^ 2) := by
    unfold forcedNormalLiftPrice
    field_simp [u.property.ne']
  have hzero_cov : ∀ y : X, ordinaryReturnCovectors c u β carrier 0 0 0 0 y = (0, 0) := fun y ↦ by
    have hs0 : ∀ z : X, (0 : SchwartzMap X ℂ) z = 0 := fun _ ↦ rfl
    have hd0 : ∀ z : X, (0 : SchwartzMap X (StrongDual ℝ X)) z = 0 := fun _ ↦ rfl
    simp [ordinaryReturnCovectors, hs0, hd0]
  refine ⟨A, B, hA_raw.increase (le_of_eq hcost_eq), hB_raw.increase (le_of_eq hcost_eq), ?_⟩
  intro x hx
  have hrow : physicalMaterialShapeRow N₁.stress site.σ G N₁.frame str x = N₁.row x :=
    (normalChart_physical_shape N₁ x (dom hx) (hGsm.contDiffAt (op.mem_nhds hx))).symm
  have hcut1 : (fun y ↦ gate y • (ordinaryReturnCovectors c u β carrier 0 0 0 0 y).1) = fun _ ↦ 0 := by
    funext y; simp [hzero_cov y]
  have hcut2 : (fun y ↦ gate y • (ordinaryReturnCovectors c u β carrier 0 0 0 0 y).2) = fun _ ↦ 0 := by
    funext y; simp [hzero_cov y]
  have hlin (a b : ℝ) (T₁ T₂ : StrongDual ℝ S) :
      N₁.frame x (registeredRiesz dim (metricRowCoefficient met (N₁.row x)
        (0 - (1 / 2 : ℝ) • (a • T₁ + b • T₂)))) =
      a • N₁.frame x (registeredRiesz dim (metricRowCoefficient met (N₁.row x) ((-(1 / 2 : ℝ)) • T₁))) +
      b • N₁.frame x (registeredRiesz dim (metricRowCoefficient met (N₁.row x) ((-(1 / 2 : ℝ)) • T₂))) := by
    have hcomb : (0 : StrongDual ℝ S) - (1 / 2 : ℝ) • (a • T₁ + b • T₂) =
        a • ((-(1 / 2 : ℝ)) • T₁) + b • ((-(1 / 2 : ℝ)) • T₂) := by
      ext v
      simp only [sub_apply, zero_apply, smul_apply, add_apply, smul_eq_mul]
      ring
    have hmrc : metricRowCoefficient met (N₁.row x)
        (a • ((-(1 / 2 : ℝ)) • T₁) + b • ((-(1 / 2 : ℝ)) • T₂)) =
        a • metricRowCoefficient met (N₁.row x) ((-(1 / 2 : ℝ)) • T₁) +
        b • metricRowCoefficient met (N₁.row x) ((-(1 / 2 : ℝ)) • T₂) := by
      ext v
      simp only [metricRowCoefficient, ContinuousLinearMap.comp_apply,
        add_apply, smul_apply, smul_eq_mul]
    rw [hcomb, hmrc, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  constructor
  · have h1 := reps.1 (inside hx)
    refine h1.trans ?_
    rw [hcut1]
    dsimp only [registeredSlotVector]
    rw [hrow, metric, homogeneousStress_zero, smul_zero, map_zero, zero_add]
    have hsub : (carrier x).re • R x - (carrier x).im • I x =
        (carrier x).re • R x + (-(carrier x).im) • I x := by
      ext v
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hsub]
    exact hlin (carrier x).re (-(carrier x).im) (R x) (I x)
  · have h2 := reps.2 (inside hx)
    refine h2.trans ?_
    rw [hcut2]
    dsimp only [registeredSlotVector]
    rw [hrow, metric, homogeneousStress_zero, smul_zero, map_zero, zero_add]
    exact hlin (carrier x).im (carrier x).re (R x) (I x)

omit [T2Space M] [CompactSpace M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx] in
/-- **Forced Normal Edge-0 `SlowPair` (Scaled Form)**:
When `R, I` already carry `(u : ℝ)^2 * S_row`, `(u : ℝ)^2` cancels cleanly with zero `u`-loss! -/
theorem forced_normal_zero_covector_slowPair_scaled
    {dim J ord : ℕ} {site : MixedPhysicalSite Key idx n M} {o : idx}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (met : S ≃L[ℝ] StrongDual ℝ S) (c : X) (hc : c ∈ N₁.domain) (metric : N₁.metric c = met)
    {Ω U₀ window : Set X} {u : Pos} {τ B₁ invoice S_row : ℝ}
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (dom : U₀ ⊆ N₁.domain) (room : U₀ ⊆ window)
    (fit : (u : ℝ) ≤ 2 * τ) (order : J + 1 ≤ ord)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (hGsm : ContDiffOn ℝ ∞ (site.reference ∘ ((site.chart o).symm : X → M)) U₀)
    (β : Fin 2 → StrongDual ℝ X) (ξ : StrongDual ℝ X) (gate : X → ℝ)
    (R I : X → StrongDual ℝ S) (w₀ z₀ : M → Y)
    (hR : ForcingJet (J + 1) u U₀ U₀ R ((u : ℝ) ^ 2 * S_row))
    (hI : ForcingJet (J + 1) u U₀ U₀ I ((u : ℝ) ^ 2 * S_row))
    (reps : RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ
      (site.reference ∘ ((site.chart o).symm : X → M)) N₁.frame
      (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      (site.chart o) Ω gate
      (ordinaryReturnCovectors c u β (doubleVisitPhase u c ξ) 0 0 0 0)
      (doubleVisitPhase u c ξ) R I w₀ z₀) :
    SlowPair J u c ξ U₀
      (w₀ ∘ ((site.chart o).symm : X → M))
      (z₀ ∘ ((site.chart o).symm : X → M))
      (forcedNormalLiftPrice dim (J + 1) B₁ invoice * S_row) := by
  have hraw := forced_normal_zero_covector_slowPair N₁ met c hc metric op inside dom room fit order
    rows hGsm β ξ gate R I w₀ z₀ hR hI reps
  have hcancel :
      forcedNormalLiftPrice dim (J + 1) B₁ invoice * ((u : ℝ) ^ 2 * S_row) / (u : ℝ) ^ 2 =
      forcedNormalLiftPrice dim (J + 1) B₁ invoice * S_row := by
    field_simp [u.property.ne']
  rwa [hcancel] at hraw

omit [T2Space M] [CompactSpace M] [BoundarylessManifold IM M] [DecidableEq idx] in
/-- **Homogeneous Edge `SlowPair` for ANY Arbitrary Driven Bill**:
Wraps `SlowSynthesis.registered_fine_slow_fields` with `solution = 1, h₀ = 1, η = 0, vals = bill`,
reusing it directly as a black box for any driven edge bill `bill ≥ 0`! -/
theorem homogeneous_edge_slowPair_of_arbitrary_bill
    {dim J ord grade : ℕ} {site : MixedPhysicalSite Key idx n M} {o : idx}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X) (hc : c ∈ N₁.domain) (tensor : N₁.stress = j) (metric : N₁.metric c = met)
    {Ω Z U₀ window : Set X} {u mesh : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ bill : ℝ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z)
    (dom : U₀ ⊆ N₁.domain) (room : U₀ ⊆ window) (order : J + 2 ≤ ord)
    (fits : (u : ℝ) ≤ mesh) (narrow : (u : ℝ) ≤ ℓ) (small : (u : ℝ) ≤ 1) (fit : ℓ ≤ 2 * τ)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (β : Fin 2 → StrongDual ℝ X) (ξ : StrongDual ℝ X)
    (right : ‖β‖ ≤ Bβ) (hf : ‖ξ‖ ≤ freq)
    (A B : SchwartzMap X ℂ) (a b : SchwartzMap X (StrongDual ℝ X))
    (χ : X → ℝ) (hi : J + 1 ≤ grade)
    (cut : ForcingJet (grade + 1) mesh U₀ U₀ χ Cχ)
    (profiles : ∀ k ≤ grade, RegisteredProfileCosts grade k A B a b ((u : ℝ) ^ 3 * bill))
    (U V : M → Y)
    (reps : RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ
      (site.reference ∘ ((site.chart o).symm : X → M)) N₁.frame
      (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      (site.chart o) Ω χ
      (ordinaryReturnCovectors c u β (doubleVisitPhase u c ξ) A B a b)
      (doubleVisitPhase u c ξ) 0 0 U V) :
    SlowPair J u c ξ U₀
      (U ∘ ((site.chart o).symm : X → M))
      (V ∘ ((site.chart o).symm : X → M))
      (registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice * bill) := by
  have hprof : ∀ k ≤ grade, RegisteredProfileCosts grade k A B a b
      ((1 : ℝ) * (1 : ℝ) ^ (-(0 : ℝ)) * ((u : ℝ) ^ 3 * bill)) := by
    intro k hk
    simpa only [neg_zero, Real.rpow_zero, mul_one, one_mul] using profiles k hk
  obtain ⟨re, im, hre, him, hrot⟩ :=
    registered_fine_slow_fields (J := J + 1) (L₀ := 0) (h₀ := 1) (η := 0)
      N₁ j met c hc tensor metric geo op inside sample dom room order
      fits narrow small fit cg hg rows β ξ right hf
      (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ χ) (fun _ ↦ grade)
      (fun _ ↦ 1) (fun _ ↦ bill) (0 : Fin 1) hi cut hprof U V reps
  have hfee :
      registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice * (u : ℝ) ^ 2 *
        ((1 : ℝ) * (1 : ℝ) ^ (-(0 : ℝ)) * bill) =
      (u : ℝ) ^ 2 * (registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice * bill) := by
    simp only [neg_zero, Real.rpow_zero, mul_one, one_mul]
    ring
  exact ⟨re, im, hre.increase (le_of_eq hfee), him.increase (le_of_eq hfee), hrot⟩

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx] in
private theorem physicalSourceRowGeometry_mono_domain
    {dim ord : ℕ} {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ : ℝ} {G : X → Y}
    {frame : X → CriticalEmbedding.E dim →L[ℝ] Y}
    {strength : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim}
    {Ω U₀ Z : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ}
    (geo : PhysicalSourceRowGeometry j μ G frame strength Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (sub : U₀ ⊆ Ω) :
    PhysicalSourceRowGeometry j μ G frame strength U₀ Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ where
  smooth := geo.smooth.mono sub
  immersion := fun x hx ↦ geo.immersion x (sub hx)
  gram := geo.gram
  position := geo.position
  rowSmooth := geo.rowSmooth.mono sub
  onto := fun x hx ↦ geo.onto x (sub hx)
  reading := fun x hx ↦ geo.reading x (sub hx)
  normal := fun x hx ↦ geo.normal x (sub hx)
  components := fun i ↦ (geo.components i).mono sub
  rows := geo.rows
  frameSmooth := geo.frameSmooth.mono sub
  strengthSmooth := geo.strengthSmooth.mono sub
  inverse := geo.inverse
  frameJets := geo.frameJets

omit [DecidableEq idx] in
/-- **LEAF 1 MAIN THEOREM A (Scaled Driven Forced-Edge-0 `SlowPair`)**:
Splits edge `0` via `ActualTerminalFirstSplit.registered_terminal_first_split` into homogeneous
`(u₀, v₀)` + forced normal `(w₀, z₀)`, applies `forced_normal_zero_covector_slowPair_scaled` to
`(w₀, z₀)` and `homogeneous_edge_slowPair_of_arbitrary_bill` to `(u₀, v₀)` and all `m ≠ 0`, and
sums with `ActualTerminalDrive.registered_terminal_driven_balance` (`h^(-3 par.η) ≤ h^(-3 τ)`),
producing the EXACT `SlowPair` bound required by Round 2's `SingleLetterOwnerSolve.slowEnvelope`! -/
theorem driven_terminal_sum_slowPair_scaled
    {dim J ord depth stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    {site : MixedPhysicalSite Key idx n M} {o : idx}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X) (hc : c ∈ N₁.domain) (tensor : N₁.stress = j) (metric : N₁.metric c = met)
    {Ω Z U₀ window : Set X} {u mesh : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ C_row src_val : ℝ}
    {ℓ_ref Δ_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref : ℝ} {ord_ref : ℕ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (geoRef : PhysicalSourceRowGeometry N₁.stress site.σ (site.reference ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ_ref Δ_ref ord_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref)
    (opΩ : IsOpen Ω) (insideTarget : Ω ⊆ (site.chart o).target)
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z)
    (dom : U₀ ⊆ N₁.domain) (room : U₀ ⊆ window) (order : J + 2 ≤ ord)
    (fits : (u : ℝ) ≤ mesh) (narrow : (u : ℝ) ≤ ℓ) (small : (u : ℝ) ≤ 1) (fit : ℓ ≤ 2 * τ)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (β : Fin 2 → StrongDual ℝ X) (ξ : StrongDual ℝ X)
    (right : ‖β‖ ≤ Bβ) (hf : ‖ξ‖ ≤ freq)
    (actual : X → ℂ) (hphaseSm : ContDiffOn ℝ ∞ actual Ω)
    (hphaseEq : EqOn actual (doubleVisitPhase u c ξ) U₀)
    (R I : X → StrongDual ℝ S) (hRsm : ContDiffOn ℝ ∞ R Ω) (hIsm : ContDiffOn ℝ ∞ I Ω)
    (gate : ℕ → X → ℝ) (hgateComp : HasCompactSupport (gate 0))
    (hgateHeld : tsupport (gate 0) ⊆ Ω) (hgateSm : ContDiffOn ℝ ∞ (gate 0) Ω)
    (hoff : ∀ x ∈ Ω, x ∉ tsupport (gate 0) → R x = 0 ∧ I x = 0)
    (grade : ℕ → ℕ) (hgrade : ∀ m : Fin (depth + 1), J + 1 ≤ grade m.val)
    (hcut : ∀ m : Fin (depth + 1), ForcingJet (grade m.val + 1) mesh U₀ U₀ (gate m.val) Cχ)
    (A B : Fin (depth + 1) → SchwartzMap X ℂ)
    (a b : Fin (depth + 1) → SchwartzMap X (StrongDual ℝ X))
    (cost feed : Fin (depth + 1) → ℝ) (nc : ∀ m, 0 ≤ cost m) (nf : ∀ m, 0 ≤ feed m)
    (hsrc0 : 0 ≤ src_val) (hCrow0 : 0 ≤ C_row)
    (hRjet : ForcingJet (J + 1) u U₀ U₀ R ((u : ℝ) ^ 2 * (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val))))
    (hIjet : ForcingJet (J + 1) u U₀ U₀ I ((u : ℝ) ^ 2 * (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val))))
    (edgeBill : Fin (depth + 1) → ℝ)
    (hedgeLe : ∀ m : Fin (depth + 1),
      edgeBill m ≤ (registeredTerminalDrive cost feed m.val + feed m) *
        site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)
    (hprof : ∀ m : Fin (depth + 1), ∀ k ≤ grade m.val,
      RegisteredProfileCosts (grade m.val) k (A m) (B m) (a m) (b m) ((u : ℝ) ^ 3 * edgeBill m))
    (U_edge V_edge : Fin (depth + 1) → M → Y)
    (hUsm : ∀ m, ContMDiff IM IY ∞ (U_edge m))
    (hVsm : ∀ m, ContMDiff IM IY ∞ (V_edge m))
    (hUsupp : tsupport (U_edge 0) ⊆ (site.chart o).symm '' tsupport (gate 0))
    (hVsupp : tsupport (V_edge 0) ⊆ (site.chart o).symm '' tsupport (gate 0))
    (hreps : ∀ m : Fin (depth + 1),
      let first := fun (T : X → StrongDual ℝ S) (i : Fin (depth + 1)) ↦ if i = 0 then T else 0
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ
        (site.reference ∘ ((site.chart o).symm : X → M)) N₁.frame
        (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
        (site.chart o) Ω (gate m.val)
        (ordinaryReturnCovectors c u β actual (A m) (B m) (a m) (b m))
        actual (first R m) (first I m) (U_edge m) (V_edge m)) :
    let lift := registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice
    let driveSum := ∑ m : Fin (depth + 1), (registeredTerminalDrive cost feed m.val + feed m)
    let K_tot := lift * driveSum + forcedNormalLiftPrice dim (J + 1) B₁ invoice * C_row
    SlowPair J u c ξ U₀
      ((∑ m : Fin (depth + 1), U_edge m) ∘ ((site.chart o).symm : X → M))
      ((∑ m : Fin (depth + 1), V_edge m) ∘ ((site.chart o).symm : X → M))
      (K_tot * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val)) := by
  intro lift driveSum K_tot
  have he : site.chart o ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have hmet_pos : ∀ p : S, p ≠ 0 → 0 < N₁.metric c p p := N₁.positive c hc
  have hσ_ne : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have hrep0 : RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ
      (site.reference ∘ ((site.chart o).symm : X → M)) N₁.frame
      (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      (site.chart o) Ω (gate 0)
      (ordinaryReturnCovectors c u β actual (A 0) (B 0) (a 0) (b 0))
      actual R I (U_edge 0) (V_edge 0) := by
    simpa only [ite_true, Fin.val_zero] using hreps 0
  -- Split edge 0 into homogeneous (u₀, v₀) + zero-covector forced normal (w₀, z₀)
  obtain ⟨u₀, v₀, w₀, z₀, hU0_eq, hV0_eq, _, _, _, _, _, _, _, _, hrep_hom0, hrep_forced⟩ :=
    registered_terminal_first_split site.reference site.smooth (site.chart o) he
      N₁.stress (N₁.metric c) hmet_pos hσ_ne c u β actual N₁.frame
      (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim)) (gate 0)
      (ordinaryReturnCovectors c u β actual (A 0) (B 0) (a 0) (b 0))
      R I 0 0 R I opΩ insideTarget hgateComp hgateHeld
      (fun x _ ↦ ⟨(zero_add (R x)).symm, (zero_add (I x)).symm⟩)
      hoff hphaseSm hgateSm hRsm hIsm (U_edge 0) (V_edge 0) (hUsm 0) (hVsm 0)
      hUsupp hVsupp geoRef hrep0
  -- 1. Forced edge-0 piece `(w₀, z₀)`
  have hrep_forced_dbl := registeredSlotRepresentatives_congr_carrier
    N₁.stress (N₁.metric c) site.σ (site.reference ∘ ((site.chart o).symm : X → M)) N₁.frame
    (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
    (site.chart o) op inside c u β (gate 0) 0 0 0 0 actual (doubleVisitPhase u c ξ) hphaseEq
    R I w₀ z₀ hrep_forced
  have hGsm : ContDiffOn ℝ ∞ (site.reference ∘ ((site.chart o).symm : X → M)) U₀ :=
    geoRef.smooth.mono inside
  have hforced_sp := forced_normal_zero_covector_slowPair_scaled N₁ met c hc metric op Subset.rfl
    dom room (narrow.trans fit) ((Nat.le_succ _).trans order) rows hGsm β ξ (gate 0)
    R I w₀ z₀ hRjet hIjet hrep_forced_dbl
  -- 2. Homogeneous pieces for all `m : Fin (depth + 1)` (using `(u₀, v₀)` at `m = 0` and `(U_edge m, V_edge m)` at `m ≠ 0`)
  let homU : Fin (depth + 1) → M → Y := fun m ↦ if m = 0 then u₀ else U_edge m
  let homV : Fin (depth + 1) → M → Y := fun m ↦ if m = 0 then v₀ else V_edge m
  have hlift0 : 0 ≤ lift := abs_nonneg _
  have hhom_sp : ∀ m : Fin (depth + 1),
      SlowPair J u c ξ U₀ (homU m ∘ ((site.chart o).symm : X → M))
        (homV m ∘ ((site.chart o).symm : X → M))
        (lift * ((registeredTerminalDrive cost feed m.val + feed m) *
          site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) := by
    intro m
    have hrep_m : RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ
        (site.reference ∘ ((site.chart o).symm : X → M)) N₁.frame
        (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
        (site.chart o) U₀ (gate m.val)
        (ordinaryReturnCovectors c u β (doubleVisitPhase u c ξ) (A m) (B m) (a m) (b m))
        (doubleVisitPhase u c ξ) 0 0 (homU m) (homV m) := by
      by_cases hm : m = 0
      · subst hm
        simpa only [homU, homV, ite_true, Fin.val_zero] using
          registeredSlotRepresentatives_congr_carrier N₁.stress (N₁.metric c) site.σ
            (site.reference ∘ ((site.chart o).symm : X → M)) N₁.frame
            (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
            (site.chart o) op inside c u β (gate 0) (A 0) (B 0) (a 0) (b 0)
            actual (doubleVisitPhase u c ξ) hphaseEq 0 0 u₀ v₀ hrep_hom0
      · have hrm := hreps m
        simp only [ite_eq_right hm] at hrm
        simpa only [homU, homV, ite_eq_right hm] using
          registeredSlotRepresentatives_congr_carrier N₁.stress (N₁.metric c) site.σ
            (site.reference ∘ ((site.chart o).symm : X → M)) N₁.frame
            (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
            (site.chart o) op inside c u β (gate m.val) (A m) (B m) (a m) (b m)
            actual (doubleVisitPhase u c ξ) hphaseEq 0 0 (U_edge m) (V_edge m) hrm
    have hsp := homogeneous_edge_slowPair_of_arbitrary_bill N₁ j met c hc tensor metric
      (physicalSourceRowGeometry_mono_domain geo inside) op Subset.rfl sample dom room order
      fits narrow small fit cg hg rows β ξ right hf
      (A m) (B m) (a m) (b m) (gate m.val) (hgrade m) (hcut m) (hprof m) (homU m) (homV m) hrep_m
    exact hsp.increase (mul_le_mul_of_nonneg_left (hedgeLe m) hlift0)
  -- Sum homogeneous pieces and add forced edge-0 piece
  have hsum_hom := slowPair_finset_sum op Finset.univ
    (fun m ↦ homU m ∘ ((site.chart o).symm : X → M))
    (fun m ↦ homV m ∘ ((site.chart o).symm : X → M))
    (fun m ↦ lift * ((registeredTerminalDrive cost feed m.val + feed m) *
      site.amplitude ^ (-(3 : ℝ) * par.η) * src_val))
    (fun m _ ↦ hhom_sp m)
  have htot := slowPair_add op hsum_hom hforced_sp
  have hU_eq : (∑ m : Fin (depth + 1), U_edge m) ∘ ((site.chart o).symm : X → M) =
      (∑ m : Fin (depth + 1), homU m ∘ ((site.chart o).symm : X → M)) +
      (w₀ ∘ ((site.chart o).symm : X → M)) := by
    funext x
    simp only [Function.comp_apply, Pi.add_apply, Finset.sum_apply]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [homU, ite_true, Fin.succ_ne_zero, ite_false, hU0_eq, Pi.add_apply]
    abel
  have hV_eq : (∑ m : Fin (depth + 1), V_edge m) ∘ ((site.chart o).symm : X → M) =
      (∑ m : Fin (depth + 1), homV m ∘ ((site.chart o).symm : X → M)) +
      (z₀ ∘ ((site.chart o).symm : X → M)) := by
    funext x
    simp only [Function.comp_apply, Pi.add_apply, Finset.sum_apply]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [homV, ite_true, Fin.succ_ne_zero, ite_false, hV0_eq, Pi.add_apply]
    abel
  rw [hU_eq, hV_eq]
  have hdrive_nn : 0 ≤ driveSum := Finset.sum_nonneg fun m _ ↦
    add_nonneg ((registered_terminal_driven_balance par cost feed nc nf).1 m.val) (nf m)
  have hKtot_nn : 0 ≤ K_tot :=
    add_nonneg (mul_nonneg hlift0 hdrive_nn)
      (mul_nonneg (forcedNormalLiftPrice_nonneg dim (J + 1) B₁ invoice) hCrow0)
  have hpow_le : site.amplitude ^ (-(3 : ℝ) * par.η) ≤ site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) := by
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    linarith only [par.beta_pos]
  have hbound :
      (∑ m : Fin (depth + 1), lift * ((registeredTerminalDrive cost feed m.val + feed m) *
          site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) +
        forcedNormalLiftPrice dim (J + 1) B₁ invoice *
          (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) ≤
      K_tot * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) := by
    have hfactor :
        (∑ m : Fin (depth + 1), lift * ((registeredTerminalDrive cost feed m.val + feed m) *
            site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) +
          forcedNormalLiftPrice dim (J + 1) B₁ invoice *
            (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) =
        K_tot * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val) := by
      have hpull : (∑ m : Fin (depth + 1), lift * ((registeredTerminalDrive cost feed m.val + feed m) *
          site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) =
          lift * driveSum * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val) := by
        unfold driveSum
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hpull]
      unfold K_tot
      ring
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le hsrc0) hKtot_nn
  exact htot.increase hbound

omit [DecidableEq idx] in
/-- **LEAF 1 MAIN THEOREM B (Unscaled Raw-Source Driven Forced-Edge-0 `SlowPair`)**:
Handles the **REAL unscaled folded source** `quarticFoldedSourceRows` (with NO `(u : ℝ)^2` factor in
`R, I` and ONLY `(u : ℝ)` in `RegisteredProfileCosts` — NO `(u : ℝ)^3` factor!):
produces `SlowPair J u c ξ U₀ ... ((K_tot * (h^(-3 * (par.β + par.η)) * src_val)) / (u : ℝ)^2)`. -/
theorem driven_terminal_sum_slowPair_unscaled
    {dim J ord depth stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    {site : MixedPhysicalSite Key idx n M} {o : idx}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X) (hc : c ∈ N₁.domain) (tensor : N₁.stress = j) (metric : N₁.metric c = met)
    {Ω Z U₀ window : Set X} {u mesh : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ C_row src_val : ℝ}
    {ℓ_ref Δ_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref : ℝ} {ord_ref : ℕ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (geoRef : PhysicalSourceRowGeometry N₁.stress site.σ (site.reference ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ_ref Δ_ref ord_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref)
    (opΩ : IsOpen Ω) (insideTarget : Ω ⊆ (site.chart o).target)
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z)
    (dom : U₀ ⊆ N₁.domain) (room : U₀ ⊆ window) (order : J + 2 ≤ ord)
    (fits : (u : ℝ) ≤ mesh) (narrow : (u : ℝ) ≤ ℓ) (small : (u : ℝ) ≤ 1) (fit : ℓ ≤ 2 * τ)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (β : Fin 2 → StrongDual ℝ X) (ξ : StrongDual ℝ X)
    (right : ‖β‖ ≤ Bβ) (hf : ‖ξ‖ ≤ freq)
    (actual : X → ℂ) (hphaseSm : ContDiffOn ℝ ∞ actual Ω)
    (hphaseEq : EqOn actual (doubleVisitPhase u c ξ) U₀)
    (R I : X → StrongDual ℝ S) (hRsm : ContDiffOn ℝ ∞ R Ω) (hIsm : ContDiffOn ℝ ∞ I Ω)
    (gate : ℕ → X → ℝ) (hgateComp : HasCompactSupport (gate 0))
    (hgateHeld : tsupport (gate 0) ⊆ Ω) (hgateSm : ContDiffOn ℝ ∞ (gate 0) Ω)
    (hoff : ∀ x ∈ Ω, x ∉ tsupport (gate 0) → R x = 0 ∧ I x = 0)
    (grade : ℕ → ℕ) (hgrade : ∀ m : Fin (depth + 1), J + 1 ≤ grade m.val)
    (hcut : ∀ m : Fin (depth + 1), ForcingJet (grade m.val + 1) mesh U₀ U₀ (gate m.val) Cχ)
    (A B : Fin (depth + 1) → SchwartzMap X ℂ)
    (a b : Fin (depth + 1) → SchwartzMap X (StrongDual ℝ X))
    (cost feed : Fin (depth + 1) → ℝ) (nc : ∀ m, 0 ≤ cost m) (nf : ∀ m, 0 ≤ feed m)
    (hsrc0 : 0 ≤ src_val) (hCrow0 : 0 ≤ C_row)
    (hRjet : ForcingJet (J + 1) u U₀ U₀ R (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)))
    (hIjet : ForcingJet (J + 1) u U₀ U₀ I (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)))
    (edgeBill : Fin (depth + 1) → ℝ)
    (hedgeLe : ∀ m : Fin (depth + 1),
      edgeBill m ≤ (registeredTerminalDrive cost feed m.val + feed m) *
        site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)
    (hprof : ∀ m : Fin (depth + 1), ∀ k ≤ grade m.val,
      RegisteredProfileCosts (grade m.val) k (A m) (B m) (a m) (b m) ((u : ℝ) * edgeBill m))
    (U_edge V_edge : Fin (depth + 1) → M → Y)
    (hUsm : ∀ m, ContMDiff IM IY ∞ (U_edge m))
    (hVsm : ∀ m, ContMDiff IM IY ∞ (V_edge m))
    (hUsupp : tsupport (U_edge 0) ⊆ (site.chart o).symm '' tsupport (gate 0))
    (hVsupp : tsupport (V_edge 0) ⊆ (site.chart o).symm '' tsupport (gate 0))
    (hreps : ∀ m : Fin (depth + 1),
      let first := fun (T : X → StrongDual ℝ S) (i : Fin (depth + 1)) ↦ if i = 0 then T else 0
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ
        (site.reference ∘ ((site.chart o).symm : X → M)) N₁.frame
        (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
        (site.chart o) Ω (gate m.val)
        (ordinaryReturnCovectors c u β actual (A m) (B m) (a m) (b m))
        actual (first R m) (first I m) (U_edge m) (V_edge m)) :
    let lift := registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice
    let driveSum := ∑ m : Fin (depth + 1), (registeredTerminalDrive cost feed m.val + feed m)
    let K_tot := lift * driveSum + forcedNormalLiftPrice dim (J + 1) B₁ invoice * C_row
    SlowPair J u c ξ U₀
      ((∑ m : Fin (depth + 1), U_edge m) ∘ ((site.chart o).symm : X → M))
      ((∑ m : Fin (depth + 1), V_edge m) ∘ ((site.chart o).symm : X → M))
      (K_tot * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) / (u : ℝ) ^ 2) := by
  intro lift driveSum K_tot
  have hR_scaled : ForcingJet (J + 1) u U₀ U₀ R
      ((u : ℝ) ^ 2 * (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * (src_val / (u : ℝ) ^ 2)))) := by
    refine hRjet.increase (le_of_eq ?_)
    field_simp [u.property.ne']
  have hI_scaled : ForcingJet (J + 1) u U₀ U₀ I
      ((u : ℝ) ^ 2 * (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * (src_val / (u : ℝ) ^ 2)))) := by
    refine hIjet.increase (le_of_eq ?_)
    field_simp [u.property.ne']
  have hedge_scaled : ∀ m : Fin (depth + 1),
      edgeBill m / (u : ℝ) ^ 2 ≤
        (registeredTerminalDrive cost feed m.val + feed m) *
          site.amplitude ^ (-(3 : ℝ) * par.η) * (src_val / (u : ℝ) ^ 2) := by
    intro m
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hedgeLe m) (sq_nonneg _)
  have hprof_scaled : ∀ m : Fin (depth + 1), ∀ k ≤ grade m.val,
      RegisteredProfileCosts (grade m.val) k (A m) (B m) (a m) (b m)
        ((u : ℝ) ^ 3 * (edgeBill m / (u : ℝ) ^ 2)) := by
    intro m k hk
    have heq : (u : ℝ) ^ 3 * (edgeBill m / (u : ℝ) ^ 2) = (u : ℝ) * edgeBill m := by
      field_simp [u.property.ne']
    rw [heq]
    exact hprof m k hk
  have hmain := driven_terminal_sum_slowPair_scaled par N₁ j met c hc tensor metric
    geo geoRef opΩ insideTarget op inside sample dom room order fits narrow small fit cg hg
    rows β ξ right hf actual hphaseSm hphaseEq R I hRsm hIsm gate hgateComp hgateHeld hgateSm
    hoff grade hgrade hcut A B a b cost feed nc nf
    (div_nonneg hsrc0 (sq_nonneg _)) hCrow0 hR_scaled hI_scaled
    (fun m ↦ edgeBill m / (u : ℝ) ^ 2) hedge_scaled hprof_scaled
    U_edge V_edge hUsm hVsm hUsupp hVsupp hreps
  refine hmain.increase (le_of_eq ?_)
  dsimp only [K_tot, lift, driveSum]
  ring

omit [DecidableEq idx] in
/-- The same terminal positions with a full, not width-weighted, profile invoice.
Only the scalar upper bounds supplied to the preceding theorem are changed. -/
theorem driven_terminal_sum_slowPair_cubic
    {dim J ord depth stage : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    {site : MixedPhysicalSite Key idx n M} {o : idx}
    (N₁ : NormalMeanChart S dim site.reference (site.chart o) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X) (hc : c ∈ N₁.domain) (tensor : N₁.stress = j) (metric : N₁.metric c = met)
    {Ω Z U₀ window : Set X} {u mesh : Pos}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ τ B₁ invoice Cχ freq Bβ C_row src_val : ℝ}
    {ℓ_ref Δ_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref : ℝ} {ord_ref : ℕ}
    (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (geoRef : PhysicalSourceRowGeometry N₁.stress site.σ (site.reference ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
      Ω Z ℓ_ref Δ_ref ord_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref)
    (opΩ : IsOpen Ω) (insideTarget : Ω ⊆ (site.chart o).target)
    (op : IsOpen U₀) (inside : U₀ ⊆ Ω) (sample : U₀ ⊆ Z)
    (dom : U₀ ⊆ N₁.domain) (room : U₀ ⊆ window) (order : J + 2 ≤ ord)
    (fits : (u : ℝ) ≤ mesh) (narrow : (u : ℝ) ≤ ℓ) (small : (u : ℝ) ≤ 1) (fit : ℓ ≤ 2 * τ)
    (cg : 0 < cG) (hg : 0 ≤ G₀)
    (rows : PurchasedNormalRowBounds N₁ met ord window τ B₁ invoice)
    (β : Fin 2 → StrongDual ℝ X) (ξ : StrongDual ℝ X)
    (right : ‖β‖ ≤ Bβ) (hf : ‖ξ‖ ≤ freq)
    (actual : X → ℂ) (hphaseSm : ContDiffOn ℝ ∞ actual Ω)
    (hphaseEq : EqOn actual (doubleVisitPhase u c ξ) U₀)
    (R I : X → StrongDual ℝ S) (hRsm : ContDiffOn ℝ ∞ R Ω) (hIsm : ContDiffOn ℝ ∞ I Ω)
    (gate : ℕ → X → ℝ) (hgateComp : HasCompactSupport (gate 0))
    (hgateHeld : tsupport (gate 0) ⊆ Ω) (hgateSm : ContDiffOn ℝ ∞ (gate 0) Ω)
    (hoff : ∀ x ∈ Ω, x ∉ tsupport (gate 0) → R x = 0 ∧ I x = 0)
    (grade : ℕ → ℕ) (hgrade : ∀ m : Fin (depth + 1), J + 1 ≤ grade m.val)
    (hcut : ∀ m : Fin (depth + 1), ForcingJet (grade m.val + 1) mesh U₀ U₀ (gate m.val) Cχ)
    (A B : Fin (depth + 1) → SchwartzMap X ℂ)
    (a b : Fin (depth + 1) → SchwartzMap X (StrongDual ℝ X))
    (cost feed : Fin (depth + 1) → ℝ) (nc : ∀ m, 0 ≤ cost m) (nf : ∀ m, 0 ≤ feed m)
    (hsrc0 : 0 ≤ src_val) (hCrow0 : 0 ≤ C_row)
    (hRjet : ForcingJet (J + 1) u U₀ U₀ R (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)))
    (hIjet : ForcingJet (J + 1) u U₀ U₀ I (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)))
    (edgeBill : Fin (depth + 1) → ℝ)
    (hedgeLe : ∀ m : Fin (depth + 1),
      edgeBill m ≤ (registeredTerminalDrive cost feed m.val + feed m) *
        site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)
    (hprof : ∀ m : Fin (depth + 1), ∀ k ≤ grade m.val,
      RegisteredProfileCosts (grade m.val) k (A m) (B m) (a m) (b m) (edgeBill m))
    (U_edge V_edge : Fin (depth + 1) → M → Y)
    (hUsm : ∀ m, ContMDiff IM IY ∞ (U_edge m))
    (hVsm : ∀ m, ContMDiff IM IY ∞ (V_edge m))
    (hUsupp : tsupport (U_edge 0) ⊆ (site.chart o).symm '' tsupport (gate 0))
    (hVsupp : tsupport (V_edge 0) ⊆ (site.chart o).symm '' tsupport (gate 0))
    (hreps : ∀ m : Fin (depth + 1),
      let first := fun (T : X → StrongDual ℝ S) (i : Fin (depth + 1)) ↦ if i = 0 then T else 0
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ
        (site.reference ∘ ((site.chart o).symm : X → M)) N₁.frame
        (fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E dim))
        (site.chart o) Ω (gate m.val)
        (ordinaryReturnCovectors c u β actual (A m) (B m) (a m) (b m))
        actual (first R m) (first I m) (U_edge m) (V_edge m)) :
    let lift := registeredFineSlowLiftPrice j dim (J + 1) cG G₀ Cχ freq Bβ B₁ invoice
    let driveSum := ∑ m : Fin (depth + 1), (registeredTerminalDrive cost feed m.val + feed m)
    let K_tot := lift * driveSum + forcedNormalLiftPrice dim (J + 1) B₁ invoice * C_row
    SlowPair J u c ξ U₀
      ((∑ m : Fin (depth + 1), U_edge m) ∘ ((site.chart o).symm : X → M))
      ((∑ m : Fin (depth + 1), V_edge m) ∘ ((site.chart o).symm : X → M))
      (K_tot * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) / (u : ℝ) ^ 3) := by
  intro lift driveSum K_tot
  have widen : src_val ≤ src_val / (u : ℝ) :=
    (le_div_iff₀ u.property).mpr ((mul_le_mul_of_nonneg_left small hsrc0).trans (mul_one _).le)
  have hsource := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left widen
      (Real.rpow_nonneg site.positive.le (-(3 : ℝ) * par.η))) hCrow0
  have hcharge (m : Fin (depth + 1)) : edgeBill m / (u : ℝ) ≤
      (registeredTerminalDrive cost feed m.val + feed m) *
        site.amplitude ^ (-(3 : ℝ) * par.η) * (src_val / (u : ℝ)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hedgeLe m) u.property.le
  have hprofiles (m : Fin (depth + 1)) (k : ℕ) (hk : k ≤ grade m.val) :
      RegisteredProfileCosts (grade m.val) k (A m) (B m) (a m) (b m)
        ((u : ℝ) * (edgeBill m / (u : ℝ))) := by
    have heq : (u : ℝ) * (edgeBill m / (u : ℝ)) = edgeBill m := by
      field_simp [u.property.ne']
    rw [heq]
    exact hprof m k hk
  have live := driven_terminal_sum_slowPair_unscaled (J := J) par N₁ j met c hc tensor metric
    geo geoRef opΩ insideTarget op inside sample dom room order fits narrow small fit cg hg
    rows β ξ right hf actual hphaseSm hphaseEq R I hRsm hIsm gate hgateComp hgateHeld hgateSm
    hoff grade hgrade hcut A B a b cost feed nc nf (div_nonneg hsrc0 u.property.le) hCrow0
    (hRjet.increase hsource) (hIjet.increase hsource)
    (fun m ↦ edgeBill m / (u : ℝ)) hcharge hprofiles
    U_edge V_edge hUsm hVsm hUsupp hVsupp hreps
  refine live.increase (le_of_eq ?_)
  dsimp only [K_tot, lift, driveSum]
  field_simp [u.property.ne'] <;> ring

end Leaf1ForcedSlowPair

/-! ## Section 3: Leaf 2 — Stage-agnostic `owner_retuned_strain_stage` (`i : Fin 3`) & delayed balance → `ownerStrainError` -/

section Leaf2StageAgnosticRetune

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 800000

variable {idx M Cut : Type*} {n stage : ℕ} [Fintype idx] [DecidableEq idx] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  {Host : Type*} {law : Host → ∀ k, MeasureTheory.Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : CriticalEmbedding.E n}

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)

/-- **LEAF 2A: Stage-Agnostic `owner_retuned_strain_stage` for ALL `i : Fin 3` and arbitrary `(U, V, Z)`**.
Generalizes `SpatialProjectedRetune.owner_retuned_strain` cleanly from `(U, U, U, 0)` to arbitrary
`G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut` (consuming
`historyMixedSpectrum` at stages `0, 1` AND `twoScaleStage2Spectrum` at stage `2` directly!). -/
theorem owner_retuned_strain_stage
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare X)
    (site : MixedPhysicalSite Key idx n M) (par : PhysicalFeedbackParameters n stage)
    (rim : MaterialPhaseCollar site.atlas site.window) (o : idx)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc)
    (metricEq : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (stress : N₁.stress = j)
    {ord : ℕ} {t B I cap : ℝ}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t B I)
    (J : ℕ) (order : J + 1 ≤ ord) (w : Pos) (fit : (w : ℝ) ≤ 2 * t)
    (scale : (w : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    {x : ℝ} {c z : X}
    (moment : RegisteredActualSlotMomentBound site par 1 x c z)
    (band : Real.sqrt (site.amplitude ^ x) ≤ Real.sqrt (site.amplitude ^ blockExponent stage))
    {ownerPt : X} {space : ℝ}
    (center : c ∈ closedBall ownerPt space) (buffer : closedBall ownerPt space ⊆ P.window)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (key : Key)
    (ξ : StrongDual ℝ X) (bounded : ‖ξ‖ ≤ cap)
    (registered : phase key = (rim.affine site.center site.scale o ξ (-(ξ c))).phase)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (cell : Cut) (k : ℤ) (hp : 0 < k) (hi : k ≤ 4) (u : Pos) :
    let e := site.chart o
    let L := site.withMaterialPhases phase wave
    let geo : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let h := site.amplitude
    let mesh := Real.sqrt (h ^ blockExponent stage)
    let A₀ := (original_charged_chart_displacement_near site.atlas geo).choose_spec.2.choose
    let O := ball z (2 * (A₀ * ((2 * ((n : ℝ) + 1)) * mesh)))
    let d : Pos := ⟨Real.sqrt (h ^ x), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let δ : Pos := ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.2⟩
    let row := Finsupp.single key k
    let carrier := materialIntegerPhase row (L.phase o) (L.wavelength o)
    let kU := U.carriers (L.phase o) (L.wavelength o)
    let kV := V.carriers (L.phase o) (L.wavelength o)
    let kZ := Z.carriers (L.phase o) (L.wavelength o)
    let pair := fun f ↦ quarticFoldedSourceRows j kU kV kZ e e row i f
    let rows := pair (fun y ↦ G.partition cell (e.symm y))
    let extended := pair (G.ownerMask cell o)
    let proj := fun y ↦ metricKernelProjection (N₁.metric y) (N₁.row y)
    let price := ownerResidualPrice n J B I cap
    h ≤ (ownerRetunedEntry site.atlas geo par J B I : ℝ) →
    O ⊆ closedBall ownerPt space →
    wave key = (d : ℝ) ^ 2 → (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2 →
    tsupport (G.partition cell) ⊆ e.source →
    ∀ gate : X → ℝ, tsupport gate ⊆ e.target →
      e.symm '' tsupport gate ⊆ rim.body o →
    ∀ (m : ℕ), J ≤ m →
    ∀ (dst : X → (N₁.row c).ker →L[ℝ] ℂ) (E₀ : ℝ),
    (∀ y, gate (c + (u : ℝ) • y) • dst y = dst y) →
    ForcingJet m u univ univ (fun y ↦ dst ((u : ℝ)⁻¹ • (y - c))) E₀ →
    ∀ V_mode : QuarticModeField n M,
    let strain := fun a b f ↦ quarticPacketComponent e a b
      (linearStrain (I := IM) site.σ site.reference f)
    let total := registeredTerminalReaderPrice j price * E₀
    (∀ y ∈ P.window ∩ e.target, ∀ a b : X,
      let v := N₁.stress.symm (symmetricSquareProduct X a b)
      ∀ q : (N₁.row c).ker, proj y q.val = proj y v →
        (strain a b V_mode.realField y : ℂ) + Complex.I * (strain a b V_mode.imagField y : ℂ) -
          carrier y * ((extended.1 y v : ℂ) + Complex.I * (extended.2 y v : ℂ)) =
          -(2 * (carrier y * dst ((u : ℝ)⁻¹ • (y - c)) q))) →
    0 ≤ total ∧ ∃ err : X → ChartForm X,
      ContDiffOn ℝ ∞ err O ∧
      (∀ y ∈ O, ∀ a b, strain a b V_mode.realField y -
        (carrier y * integerReturnPrincipal j rows a b y).re = err y a b) ∧
      (∀ ℓ ≤ J, ∀ a b, ForcingJet ℓ δ O O (fun y ↦ err y a b) (total * ‖a‖ * ‖b‖)) ∧
      ForcingJet J δ O O err total := by
  intro e L geo h mesh A₀ O d δ row carrier kU kV kZ pair rows extended proj price enter inside
    period pulse source gate target covered m grade dst E₀ kept jet V_mode strain total identity
  have harmonic := owner_harmonic_on_gates site rim phase wave o key ξ c d registered period
    k hp u pulse J bounded
  have model := harmonic.2.1 O
  have same := (harmonic.2.2 gate target covered).1
  obtain ⟨nonneg, _, invoice⟩ := registered_actual_terminal_retuned_strain site par o P metricEq
    paid J order w fit scale moment band center buffer (ownerPhaseBudget J cap) model.budget.2.1
  have test := invoice inside enter k hi u pulse m grade dst E₀ carrier _ gate kept same jet model
  have mask := (G.ownerMask_geometry cell o source).2.2.2
  apply registered_terminal_real_strain j e site.σ site.reference V_mode.realField V_mode.imagField
    (O := O) isOpen_ball rows carrier (J := J) d nonneg jet.budget.2.1
  intro a b v
  apply test v
  intro y hy q eq
  have win := buffer (inside hy)
  have ok := N₁.inside (P.inDomain win)
  have agree : G.ownerMask cell o y = G.partition cell (e.symm y) := (mask y ok).eq_of_nhds
  have read := identity y ⟨win, ok⟩ a b
  rw [stress] at read
  have left : extended.1 y = rows.1 y := by
    simp only [extended, rows, pair, quarticFoldedSourceRows, agree]
  have right : extended.2 y = rows.2 y := by
    simp only [extended, rows, pair, quarticFoldedSourceRows, agree]
  rw [left, right] at read
  exact read q eq

omit [Fintype idx] [DecidableEq idx] [Fintype Cut] [TopologicalSpace M]
  [ChartedSpace X M] [IsManifold IM ∞ M] [T2Space M] [CompactSpace M] [BoundarylessManifold IM M] in
/-- **LEAF 2B: Delayed Terminal Table → Gate-Invariant `ForcingJet` for `registeredDelayedRemainder`**:
Combines `ActualTerminalTable.registered_terminal_paid_table`, `registered_delayed_last_remainder`,
and `ActualTerminalInjection.registered_terminal_injection` in one clean theorem! -/
theorem delayed_terminal_last_remainder_jet
    {depth : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (par : PhysicalFeedbackParameters n stage) (hdepth : 1 ≤ depth)
    (cost feed : Fin (depth + 1) → ℝ) (nc : ∀ m, 0 ≤ cost m) (nf : ∀ m, 0 ≤ feed m)
    (grid : ℕ → ℕ → Finset (ℕ × ℕ)) (N G_ord m_ord : ℕ) (hord : m_ord ≤ G_ord)
    {h : ℝ} (hp : 0 < h) (h1 : h ≤ 1)
    (c : X) (u : Pos)
    (source : X → ℝ) (gate : ℕ → X → ℝ)
    (hflat : ∀ i, ∀ z ∈ tsupport source, gate i z = 1)
    (hnext : ∀ i < depth + 1, ∀ z ∈ tsupport (gate i), gate (i + 1) z = 1)
    (tests : Fin 2 → V)
    (seed : SchwartzMap X (V →L[ℝ] ℂ))
    (inc : ℕ → SchwartzMap X (V →L[ℝ] ℂ))
    (balance : Fin (depth + 1 + 1) → SchwartzMap X (V →L[ℝ] ℂ))
    (hseed_sum : seed = ∑ k ∈ Finset.range (depth + 1), inc k)
    (hbal0 : balance 0 = 0)
    (hfoot : ∀ y, source (c + (u : ℝ) • y) = 0 →
      seed y = 0 ∧ ∀ m : Fin (depth + 1 + 1), registeredDelayedPrefix inc m.val y = 0)
    (houtputs : ∀ m : Fin (depth + 1),
      tsupport (balance m.succ : X → V →L[ℝ] ℂ) ⊆ (fun y ↦ c + (u : ℝ) • y) ⁻¹' tsupport (gate m.val))
    (hinject : ∀ m : Fin (depth + 1),
      let rect := registeredPrimaryRectangles grid N G_ord (depth + 1)
      let delta := registeredDelayedPrefix inc m.succ.val - registeredDelayedPrefix inc m.castSucc.val
      RegisteredFineReading (rect m.castSucc) tests delta
        (feed m * h ^ (registeredTerminalDriveExponent par m.val)))
    (hvisit : ∀ m : Fin (depth + 1), ∀ value : ℝ,
      let rect := registeredPrimaryRectangles grid N G_ord (depth + 1)
      let delta := registeredDelayedPrefix inc m.succ.val - registeredDelayedPrefix inc m.castSucc.val
      RegisteredFineReading (rect m.castSucc) tests (balance m.castSucc + delta) value →
      RegisteredFineReading (rect m.succ) tests (balance m.succ)
        (cost m * h ^ (-par.η) * h ^ (7 * (blockExponent stage / 5120)) * value))
    {B_tail₁ B_tail₂ : ℝ}
    (htail₁ : ForcingJet m_ord u univ univ
      (fun z ↦ inc (depth - 1) ((u : ℝ)⁻¹ • (z - c)))
      (B_tail₁ * h ^ (registeredTerminalLateExponent par depth)))
    (htail₂ : ForcingJet m_ord u univ univ
      (fun z ↦ inc depth ((u : ℝ)⁻¹ • (z - c)))
      (B_tail₂ * h ^ (registeredTerminalLateExponent par depth))) :
    let pref := fun m : Fin (depth + 1 + 1) ↦ registeredDelayedPrefix inc m.val
    let atEnd := Fin.last (depth + 1)
    let last := registeredDelayedRemainder seed balance pref atEnd
    let unit := registeredTerminalDrive cost feed
    let γ := registeredTerminalLateExponent par depth
    let rect := registeredPrimaryRectangles grid N G_ord (depth + 1)
    -- 1. Driven edge readings bounded by `(unit m + feed m) * h^(-3 * par.η)`
    (∀ m : Fin (depth + 1), ∃ value : ℝ,
      RegisteredFineReading (rect m.castSucc) tests (balance m.castSucc + (pref m.succ - pref m.castSucc)) value ∧
      h ^ (-par.η) * value ≤ (unit m.val + feed m) * h ^ (-(3 : ℝ) * par.η)) ∧
    -- 2. Gate invariance at `gate (depth + 1)`
    (∀ y, gate (depth + 1) (c + (u : ℝ) • y) • last y = last y) ∧
    -- 3. Terminal `ForcingJet` for `last` at exponent `γ`
    ForcingJet m_ord u univ univ (fun z ↦ last ((u : ℝ)⁻¹ • (z - c)))
      ((2 * unit (depth + 1) + B_tail₁ + B_tail₂) * h ^ γ) := by
  intro pref atEnd last unit γ rect
  have hpref0 : pref 0 = 0 := registered_delayed_prefix_zero inc
  have hstart : balance 0 = pref 0 := hbal0.trans hpref0.symm
  obtain ⟨_, htable⟩ := registered_terminal_paid_table (V := V) par cost feed nc nf grid N G_ord m_ord hord
  obtain ⟨hedges, hbalJet⟩ := htable h hp h1 tests balance
    (fun m ↦ pref m.succ - pref m.castSucc) hbal0 hinject hvisit
  have hkept := (registered_terminal_injection (fun y ↦ c + (u : ℝ) • y) source gate
    hflat hnext seed balance pref hstart hfoot houtputs).2
  have hlast_eq : last = balance atEnd + inc (depth - 1) + inc depth :=
    registered_delayed_last_remainder seed inc balance hdepth hseed_sum
  have hbal_u := hbalJet c u
  have hsum_jet := ForcingJet.add isOpen_univ Subset.rfl
    (ForcingJet.add isOpen_univ Subset.rfl hbal_u htail₁) htail₂
  have hcost_eq :
      2 * unit (depth + 1) * h ^ γ + B_tail₁ * h ^ γ + B_tail₂ * h ^ γ =
      (2 * unit (depth + 1) + B_tail₁ + B_tail₂) * h ^ γ := by ring
  refine ⟨hedges, hkept, ?_⟩
  refine ForcingJet.congr isOpen_univ Subset.rfl (hsum_jet.increase (le_of_eq hcost_eq)) ?_
  intro z _
  have heval := congrArg (fun f : SchwartzMap X (V →L[ℝ] ℂ) ↦ f ((u : ℝ)⁻¹ • (z - c))) hlast_eq
  simpa only [add_apply, Pi.add_apply] using heval

/-- **LEAF 2C (End-to-End Delayed Placement → `ownerStrainError` across ALL stages `i : Fin 3`)**:
Connects `MaterialHaarRoom.registered_actual_delayed_terminal_placement` +
`delayed_terminal_last_remainder_jet` + `owner_retuned_strain_stage` in one unified theorem!
Simultaneously constructs the actual placed fields `(U_edge, V_edge)` (ready for Leaf 1!) AND
proves the exact `ownerStrainError` `ForcingJet` required by `SingleLetterOwnerSolve` at ANY stage
`i : Fin 3`! -/
theorem delayed_placement_to_ownerStrainError_stage
    {depth : ℕ}
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare X)
    (site : MixedPhysicalSite Key idx n M) (par : PhysicalFeedbackParameters n stage)
    (hdepth : 1 ≤ depth)
    (rim : MaterialPhaseCollar site.atlas site.window) (o : idx)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc)
    (metricEq : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (stress : N₁.stress = j)
    {ord : ℕ} {t B_row I_row cap : ℝ}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t B_row I_row)
    (J : ℕ) (order : J + 1 ≤ ord) (w : Pos) (fit : (w : ℝ) ≤ 2 * t)
    (scale : (w : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    {x : ℝ} {c z : X}
    (moment : RegisteredActualSlotMomentBound site par 1 x c z)
    (band : Real.sqrt (site.amplitude ^ x) ≤ Real.sqrt (site.amplitude ^ blockExponent stage))
    {ownerPt : X} {space : ℝ}
    (center : c ∈ closedBall ownerPt space) (buffer : closedBall ownerPt space ⊆ P.window)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (key : Key)
    (ξ : StrongDual ℝ X) (bounded : ‖ξ‖ ≤ cap)
    (registered : phase key = (rim.affine site.center site.scale o ξ (-(ξ c))).phase)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (cell : Cut) (k : ℤ) (hp : 0 < k) (hi : k ≤ 4) (u : Pos) (room : Set M)
    (β : Fin 2 → StrongDual ℝ X)
    (gate : ℕ → X → ℝ)
    (hgateReg : ∀ m, ContDiff ℝ ∞ (gate m))
    (hgateComp : ∀ m, HasCompactSupport (gate m))
    (hgateHeld : ∀ m, tsupport (gate m) ⊆ P.window ∩ (site.chart o).target)
    (hgateFlat0 : ∀ y ∈ (site.chart o).target, (site.chart o).symm y ∈ tsupport (G.partition cell) → gate 0 y = 1)
    (hgateNested : ∀ m, ∀ y ∈ tsupport (gate m), gate (m + 1) y = 1)
    (hgateRim : (site.chart o).symm '' tsupport (gate (depth + 1)) ⊆ rim.body o)
    (A B : Fin (depth + 1) → SchwartzMap X ℂ)
    (a b : Fin (depth + 1) → SchwartzMap X (StrongDual ℝ X))
    (cost feed : Fin (depth + 1) → ℝ) (nc : ∀ m, 0 ≤ cost m) (nf : ∀ m, 0 ≤ feed m)
    (grid : ℕ → ℕ → Finset (ℕ × ℕ)) (N_ord G_ord m_ord : ℕ) (hJm : J ≤ m_ord) (hmG : m_ord ≤ G_ord)
    (tests : Fin 2 → (N₁.row c).ker)
    (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (inc : ℕ → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (balance : Fin (depth + 1 + 1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    {Z_geo : Set X} {ℓ_ref Δ_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref : ℝ} {ord_ref : ℕ}
    {B_tail₁ B_tail₂ : ℝ} :
    let e := site.chart o
    let L := site.withMaterialPhases phase wave
    let geo : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let h := site.amplitude
    let mesh := Real.sqrt (h ^ blockExponent stage)
    let A₀ := (original_charged_chart_displacement_near site.atlas geo).choose_spec.2.choose
    let O := ball z (2 * (A₀ * ((2 * ((n : ℝ) + 1)) * mesh)))
    let d : Pos := ⟨Real.sqrt (h ^ x), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let δ : Pos := ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.2⟩
    let row := Finsupp.single key k
    let carrier := materialIntegerPhase row (L.phase o) (L.wavelength o)
    let kU := U.carriers (L.phase o) (L.wavelength o)
    let kV := V.carriers (L.phase o) (L.wavelength o)
    let kZ := Z.carriers (L.phase o) (L.wavelength o)
    let pair := fun f ↦ quarticFoldedSourceRows j kU kV kZ e e row i f
    let rows := pair (fun y ↦ G.partition cell (e.symm y))
    let extended := pair (G.ownerMask cell o)
    let extRow := fun y v ↦ (extended.1 y v : ℂ) + Complex.I * (extended.2 y v : ℂ)
    let G_map := site.reference ∘ (e.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n))
    let cov := fun m ↦ ordinaryReturnCovectors c u β carrier (A m) (B m) (a m) (b m)
    let proj := fun y ↦ metricKernelProjection (N₁.metric y) (N₁.row y)
    let hom := fun (m : Fin (depth + 1)) y qv ↦
      (homogeneousStress N₁.stress G_map (fun t ↦ gate m.val t • (cov m t).1) y qv : ℂ) +
      Complex.I * (homogeneousStress N₁.stress G_map (fun t ↦ gate m.val t • (cov m t).2) y qv : ℂ)
    let pref := fun m : Fin (depth + 1 + 1) ↦ registeredDelayedPrefix inc m.val
    let rect := registeredPrimaryRectangles grid N_ord G_ord (depth + 1)
    let unit := registeredTerminalDrive cost feed
    let γ := registeredTerminalLateExponent par depth
    let price := ownerResidualPrice n J B_row I_row cap
    let total := registeredTerminalReaderPrice j price * ((2 * unit (depth + 1) + B_tail₁ + B_tail₂) * h ^ γ)
    h ≤ (ownerRetunedEntry site.atlas geo par J B_row I_row : ℝ) →
    O ⊆ closedBall ownerPt space →
    e '' room ⊆ O →
    wave key = (d : ℝ) ^ 2 → (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2 →
    tsupport (G.partition cell) ⊆ e.source →
    PhysicalSourceRowGeometry N₁.stress site.σ G_map N₁.frame str
      (P.window ∩ e.target) Z_geo ℓ_ref Δ_ref ord_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref →
    ContDiffOn ℝ ∞ carrier (P.window ∩ e.target) →
    ContDiffOn ℝ ∞ extended.1 (P.window ∩ e.target) →
    ContDiffOn ℝ ∞ extended.2 (P.window ∩ e.target) →
    seed = ∑ m ∈ Finset.range (depth + 1), inc m →
    balance 0 = 0 →
    (∀ y (q : (N₁.row c).ker), seed y q = extRow (c + (u : ℝ) • y) (proj (c + (u : ℝ) • y) q.val) / 2) →
    (∀ y, G.ownerMask cell o (c + (u : ℝ) • y) = 0 → ∀ m : Fin (depth + 1 + 1), pref m y = 0) →
    (∀ m : Fin (depth + 1),
      tsupport (balance m.succ : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆
        (fun y ↦ c + (u : ℝ) • y) ⁻¹' tsupport (gate m.val)) →
    (∀ m : Fin (depth + 1), ∀ y (q : (N₁.row c).ker),
      hom m (c + (u : ℝ) • y) (proj (c + (u : ℝ) • y) q.val) =
        carrier (c + (u : ℝ) • y) *
          (balance m.castSucc y q + (pref m.succ y q - pref m.castSucc y q) - balance m.succ y q)) →
    (∀ m : Fin (depth + 1),
      RegisteredFineReading (rect m.castSucc) tests (pref m.succ - pref m.castSucc)
        (feed m * h ^ (registeredTerminalDriveExponent par m.val))) →
    (∀ m : Fin (depth + 1), ∀ value : ℝ,
      RegisteredFineReading (rect m.castSucc) tests (balance m.castSucc + (pref m.succ - pref m.castSucc)) value →
      RegisteredFineReading (rect m.succ) tests (balance m.succ)
        (cost m * h ^ (-par.η) * h ^ (7 * (blockExponent stage / 5120)) * value)) →
    ForcingJet m_ord u univ univ (fun y ↦ inc (depth - 1) ((u : ℝ)⁻¹ • (y - c))) (B_tail₁ * h ^ γ) →
    ForcingJet m_ord u univ univ (fun y ↦ inc depth ((u : ℝ)⁻¹ • (y - c))) (B_tail₂ * h ^ γ) →
    ∃ (U_edge V_edge : Fin (depth + 1) → M → Y),
      (∀ m, ContMDiff IM 𝓘(ℝ, Y) ∞ (U_edge m)) ∧
      (∀ m, ContMDiff IM 𝓘(ℝ, Y) ∞ (V_edge m)) ∧
      (∀ m, tsupport (U_edge m) ⊆ e.symm '' tsupport (gate m.val)) ∧
      (∀ m, tsupport (V_edge m) ⊆ e.symm '' tsupport (gate m.val)) ∧
      (∀ m,
        let first := fun (T : X → StrongDual ℝ (StressCoordinateModel n)) (l : Fin (depth + 1)) ↦
          if l = 0 then T else 0
        RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ G_map N₁.frame str e
          (P.window ∩ e.target) (gate m.val) (cov m) carrier
          (first extended.1 m) (first extended.2 m) (U_edge m) (V_edge m)) ∧
      tsupport (∑ m, U_edge m) ⊆ e.symm '' tsupport (gate depth) ∧
      tsupport (∑ m, V_edge m) ⊆ e.symm '' tsupport (gate depth) ∧
      ContMDiff IM 𝓘(ℝ, Y) ∞ (∑ m, U_edge m) ∧
      ContMDiff IM 𝓘(ℝ, Y) ∞ (∑ m, V_edge m) ∧
      (∀ m : Fin (depth + 1), ∃ value : ℝ,
        RegisteredFineReading (rect m.castSucc) tests
          (balance m.castSucc + (pref m.succ - pref m.castSucc)) value ∧
        h ^ (-par.η) * value ≤ (unit m.val + feed m) * h ^ (-(3 : ℝ) * par.η)) ∧
      ∃ err : X → ChartForm X,
        (∀ y ∈ O, ∀ v₁ v₂ : X,
          quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) site.σ site.reference (∑ m, U_edge m)) y -
            (carrier y * integerReturnPrincipal j rows v₁ v₂ y).re = err y v₁ v₂) ∧
        ForcingJet J δ O (e '' room) err total := by
  intro e L geo h mesh A₀ O d δ row carrier kU kV kZ pair rows extended extRow G_map str cov
    proj hom pref rect unit γ price total
    henter hOin hroom hwave hpulse hpartSrc hgeoRef hcarSm hext1Sm hext2Sm hseedSum hbal0
    hseedEq hprefZero hbalOut hlink hinject hvisit htail₁ htail₂
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have hσ_ne : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have hcenterWin : c ∈ P.window := buffer center
  have hmetConst : ∀ y ∈ P.window ∩ e.target, N₁.metric y = N₁.metric c := fun y _ ↦ by
    rw [metricEq]
  obtain ⟨hflatMask, hmaskZero, _⟩ :=
    G.owner_masked_pair j cell o row gate hpartSrc hgateFlat0 hgateNested
  have hoff0 : ∀ y ∈ P.window ∩ e.target, y ∉ tsupport (gate 0) → extended.1 y = 0 ∧ extended.2 y = 0 := by
    intro y _ hout
    have hmz : G.ownerMask cell o y = 0 := by
      by_contra hne
      have hmem : y ∈ tsupport (G.ownerMask cell o) := subset_tsupport _ hne
      exact hout (subset_tsupport (gate 0) ((hflatMask 0 y hmem).trans_ne one_ne_zero))
    exact hmaskZero y hmz
  have hstart : balance 0 = pref 0 := hbal0.trans (registered_delayed_prefix_zero inc).symm
  -- 1. Place the actual delayed terminal fields `(U_edge, V_edge)`
  obtain ⟨U_edge, V_edge, hUsm, hVsm, hUsupp, hVsupp, hreps, hUsumSupp, hVsumSupp,
      hUsumSm, hVsumSm, hstrainId⟩ :=
    P.registered_actual_delayed_terminal_placement (depth := depth) c hcenterWin u β he
      site.smooth hσ_ne gate hgateReg hgateComp hgateHeld
      (fun m _ ↦ hgateNested m) seed balance pref hstart A B a b carrier extended.1 extended.2
      hmetConst hgeoRef hcarSm hext1Sm hext2Sm hoff0 hseedEq hlink
  -- 2. Obtain the gate-invariant terminal remainder jet via `delayed_terminal_last_remainder_jet`
  have hfoot : ∀ y, G.ownerMask cell o (c + (u : ℝ) • y) = 0 →
      seed y = 0 ∧ ∀ m : Fin (depth + 1 + 1), pref m y = 0 := by
    intro y hy
    refine ⟨?_, hprefZero y hy⟩
    ext q
    rw [hseedEq y q]
    obtain ⟨h1, h2⟩ := hmaskZero (c + (u : ℝ) • y) hy
    change extended.1 (c + (u : ℝ) • y) = 0 at h1
    change extended.2 (c + (u : ℝ) • y) = 0 at h2
    dsimp only [extRow]
    rw [h1, h2]
    simp
  obtain ⟨hedges, hkept, hlastJet⟩ :=
    delayed_terminal_last_remainder_jet (V := (N₁.row c).ker) par hdepth cost feed nc nf
      grid N_ord G_ord m_ord hmG site.positive site.small c u (G.ownerMask cell o) gate
      hflatMask (fun m _ ↦ hgateNested m) tests seed inc balance hseedSum hbal0 hfoot hbalOut
      hinject hvisit htail₁ htail₂
  -- 3. Apply stage-agnostic `owner_retuned_strain_stage` to `V_mode := ⟨∑ m, U_edge m, ∑ m, V_edge m, hUsumSm⟩`
  let V_mode : QuarticModeField n M := ⟨∑ m, U_edge m, ∑ m, V_edge m, hUsumSm⟩
  have hgateTgt : tsupport (gate (depth + 1)) ⊆ e.target :=
    (hgateHeld (depth + 1)).trans inter_subset_right
  have hident : ∀ y ∈ P.window ∩ e.target, ∀ a₁ b₁ : X,
      let v := N₁.stress.symm (symmetricSquareProduct X a₁ b₁)
      ∀ q : (N₁.row c).ker, proj y q.val = proj y v →
        (quarticPacketComponent e a₁ b₁ (linearStrain (I := IM) site.σ site.reference V_mode.realField) y : ℂ) +
          Complex.I * (quarticPacketComponent e a₁ b₁ (linearStrain (I := IM) site.σ site.reference V_mode.imagField) y : ℂ) -
          carrier y * ((extended.1 y v : ℂ) + Complex.I * (extended.2 y v : ℂ)) =
          -(2 * (carrier y * registeredDelayedRemainder seed balance pref (Fin.last (depth + 1))
            ((u : ℝ)⁻¹ • (y - c)) q)) := by
    intro y hy a₁ b₁ v q hq
    have hread := hstrainId y hy a₁ b₁ q hq
    simpa only [V_mode, extRow, registeredDelayedRemainder, add_apply, sub_apply] using hread
  obtain ⟨_, err, _, hdef, _, herrJet⟩ :=
    owner_retuned_strain_stage j site par rim o P metricEq stress paid J order w fit scale
      moment band center buffer phase wave key ξ bounded registered G cell k hp hi u
      henter hOin hwave hpulse hpartSrc (gate (depth + 1)) hgateTgt hgateRim
      m_ord hJm (registeredDelayedRemainder seed balance pref (Fin.last (depth + 1)))
      ((2 * unit (depth + 1) + B_tail₁ + B_tail₂) * h ^ γ) hkept hlastJet V_mode hident
  have hdiv1 : (δ : ℝ) / (Real.sqrt (site.amplitude ^ x)) ^ 2 = 1 :=
    div_self (sq_pos_of_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))).ne'
  have herrRoom : ForcingJet J δ O (e '' room) err total := by
    simpa only [hdiv1, max_self, one_pow, one_mul] using
      herrJet.change_width (v := δ) le_rfl Subset.rfl hroom
  exact ⟨U_edge, V_edge, hUsm, hVsm, hUsupp, hVsupp, hreps, hUsumSupp, hVsumSupp,
    hUsumSm, hVsumSm, hedges, err, hdef, herrRoom⟩

end Leaf2StageAgnosticRetune

/-! ## Section 4: Direct Instantiation of `SingleLetterOwnerSolve` (Regime A) & Unscaled Producer (Regime B) -/

section DownstreamConsumers

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 220000

variable {n q : ℕ} {M idx Cut : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [Fintype idx] [DecidableEq idx] [Fintype Cut] [DecidableEq Cut]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))

omit [DecidableEq Cut] in
/-- **Regime A Consumer**: Directly instantiates Round 2's `SingleLetterOwnerSolve` from Leaves 1 + 2
(ZERO external `slowEnvelope` or `ownerStrainError` hypotheses!) for ANY stage `i : Fin 3`. -/
theorem driven_slot_to_singleLetterOwnerSolve
    {depth : ℕ}
    {Host : Type*} {law : Host → ∀ k, MeasureTheory.Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : X}
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
    (origin : idx → X) (meshGrid : Pos) (cellIdx : Cut → Fin n → ℤ)
    (a : Fin G.count)
    (hdepth : 1 ≤ depth)
    (rim : MaterialPhaseCollar site.atlas site.window) (o : idx)
    (key : Key) (k : ℤ) (hk_pos : 0 < k) (hk_le : k ≤ 4)
    (horient : mixedGridLabel G.labels a = Finsupp.single key k ∨
      mixedGridLabel G.labels a = -Finsupp.single key k)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc)
    (metricEq : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (stress : N₁.stress = j)
    {ord : ℕ} {t_row B_row I_row : ℝ} {freq : ℝ≥0}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
    (order : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i + 4 ≤ ord)
    (w : Pos) (fitW : (w : ℝ) ≤ 2 * t_row)
    (scaleW : (w : ℝ) = 33 * site.amplitude ^ (blockExponent r / 2 - blockExponent r / 640) / 128)
    {x_exp : ℝ} {c z_pt : X}
    (moment : RegisteredActualSlotMomentBound site
      (pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates costBook) 1 x_exp c z_pt)
    (band : Real.sqrt (site.amplitude ^ x_exp) ≤ Real.sqrt (site.amplitude ^ blockExponent r))
    {ownerPt : X} {space : ℝ}
    (center : c ∈ closedBall ownerPt space) (buffer : closedBall ownerPt space ⊆ P.window)
    (ξ : StrongDual ℝ X) (hfreq : ‖ξ‖ ≤ (freq : ℝ))
    (registered : phase key = (rim.affine site.center site.scale o ξ (-(ξ c))).phase)
    (u meshMask : Pos) (hu1 : (u : ℝ) ≤ 1)
    (hclock : site.δ ≤ 2 * (u : ℝ) ^ 2)
    (hdelta : site.δ ≤ (Real.sqrt (site.amplitude ^ x_exp)) ^ 2)
    (hwave : wave key = (Real.sqrt (site.amplitude ^ x_exp)) ^ 2)
    (hpulse : (k : ℝ) * (u : ℝ) ^ 2 = 2 * (Real.sqrt (site.amplitude ^ x_exp)) ^ 2)
    (sample : Set X) (room : Set M)
    (β : Fin 2 → StrongDual ℝ X) {Bβ Cχ cG G₀ R₀ R_B F₀ E₀ ℓ Δ C_row B_tail₁ B_tail₂ : ℝ}
    {Z_geo : Set X} {ℓ_ref Δ_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref : ℝ} {ord_ref : ℕ}
    (hright : ‖β‖ ≤ Bβ) (hcg : 0 < cG) (hhg : 0 ≤ G₀) (hCrow0 : 0 ≤ C_row)
    (hfits : (u : ℝ) ≤ meshMask) (hnarrow : (u : ℝ) ≤ ℓ) (hfitEll : ℓ ≤ 2 * t_row)
    (gate : ℕ → X → ℝ)
    (hgateReg : ∀ m, ContDiff ℝ ∞ (gate m))
    (hgateComp : ∀ m, HasCompactSupport (gate m))
    (hgateHeld : ∀ m, tsupport (gate m) ⊆ P.window ∩ (site.chart o).target)
    (hgateFlat0 : ∀ y ∈ (site.chart o).target,
      (site.chart o).symm y ∈ tsupport (G.partition (mixedGridCell G.labels a)) → gate 0 y = 1)
    (hgateNested : ∀ m, ∀ y ∈ tsupport (gate m), gate (m + 1) y = 1)
    (hgateRim : (site.chart o).symm '' tsupport (gate (depth + 1)) ⊆ rim.body o)
    (hgateRoom : (site.chart o).symm '' tsupport (gate depth) ⊆ room)
    (hgradeGate : ℕ → ℕ)
    (hgradeGe : ∀ m : Fin (depth + 1),
      quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i + 3 ≤ hgradeGate m.val)
    (A B : Fin (depth + 1) → SchwartzMap X ℂ)
    (a_cov b_cov : Fin (depth + 1) → SchwartzMap X (StrongDual ℝ X))
    (cost_d feed_d : Fin (depth + 1) → ℝ) (nc : ∀ m, 0 ≤ cost_d m) (nf : ∀ m, 0 ≤ feed_d m)
    (grid : ℕ → ℕ → Finset (ℕ × ℕ)) (N_ord G_ord m_ord : ℕ)
    (hJm : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i ≤ m_ord) (hmG : m_ord ≤ G_ord)
    (tests : Fin 2 → (N₁.row c).ker)
    (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (inc : ℕ → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (balance : Fin (depth + 1 + 1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (edgeBill : Fin (depth + 1) → ℝ) :
    let e := site.chart o
    let L := site.withMaterialPhases phase wave
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates costBook
    let depthG := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depthG i
    let rates := fun t : Fin 3 ↦ (rawRates t).buffered
    let prices := costBook.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m₀ depthG rates prices (nativeGridCountRate idx n)
    let src := (book.1 i).positiveRate
    let src_val := src.value site.amplitude site.δ (par.β + par.η) i.val
    let mesh := Real.sqrt (site.amplitude ^ blockExponent r)
    let A₀ := (original_charged_chart_displacement_near site.atlas win).choose_spec.2.choose
    let O := ball z_pt (2 * (A₀ * ((2 * ((n : ℝ) + 1)) * mesh)))
    let row := Finsupp.single key k
    let carrier := materialIntegerPhase row (L.phase o) (L.wavelength o)
    let kU := U.carriers (L.phase o) (L.wavelength o)
    let kV := V.carriers (L.phase o) (L.wavelength o)
    let kZ := Z.carriers (L.phase o) (L.wavelength o)
    let extended := quarticFoldedSourceRows j kU kV kZ e e row i (G.ownerMask (mixedGridCell G.labels a) o)
    let extRow := fun y v ↦ (extended.1 y v : ℂ) + Complex.I * (extended.2 y v : ℂ)
    let G_map := site.reference ∘ (e.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n))
    let cov := fun m ↦ ordinaryReturnCovectors c u β carrier (A m) (B m) (a_cov m) (b_cov m)
    let proj := fun y ↦ metricKernelProjection (N₁.metric y) (N₁.row y)
    let hom := fun (m : Fin (depth + 1)) y qv ↦
      (homogeneousStress N₁.stress G_map (fun t ↦ gate m.val t • (cov m t).1) y qv : ℂ) +
      Complex.I * (homogeneousStress N₁.stress G_map (fun t ↦ gate m.val t • (cov m t).2) y qv : ℂ)
    let pref := fun m : Fin (depth + 1 + 1) ↦ registeredDelayedPrefix inc m.val
    let rect := registeredPrimaryRectangles grid N_ord G_ord (depth + 1)
    let unit := registeredTerminalDrive cost_d feed_d
    let γ := registeredTerminalLateExponent par depth
    let K_slow := prestateTotalDrivenSlowPrice j (criticalDim n - n) r m₀ i
      cG G₀ Cχ (freq : ℝ) Bβ B_row I_row C_row depth cost_d feed_d
    let C_err : ℝ≥0 := (max 0 (registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
      (2 * unit (depth + 1) + B_tail₁ + B_tail₂))).toNNReal
    -- Geometric containment
    site.amplitude ≤ (ownerRetunedEntry site.atlas win par grade₀ B_row I_row : ℝ) →
    O ⊆ closedBall ownerPt space →
    sample ⊆ O →
    O ⊆ e.target →
    O ⊆ Z_geo →
    IsCompact room →
    tsupport (G.partition (mixedGridCell G.labels a)) ⊆ room →
    room ⊆ e.symm '' sample →
    e.symm '' O ⊆ site.window o →
    (∀ y ∈ room,
      site.chart (G.origin (mixedGridCell G.labels a)) y ∈
        closedBall (nativeGridCenter (origin (G.origin (mixedGridCell G.labels a))) meshGrid
          (cellIdx (mixedGridCell G.labels a))) (materialGridRadius n meshGrid)) →
    (∀ y ∈ O, L.phase o key y = ξ (y - c)) →
    -- Owner-chart geometry & delayed terminal placement receipts
    PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ (e.symm : X → M)) N₁.frame str
      (P.window ∩ e.target) Z_geo ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    PhysicalSourceRowGeometry N₁.stress site.σ G_map N₁.frame str
      (P.window ∩ e.target) Z_geo ℓ_ref Δ_ref ord_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref →
    ContDiffOn ℝ ∞ carrier (P.window ∩ e.target) →
    ContDiffOn ℝ ∞ extended.1 (P.window ∩ e.target) →
    ContDiffOn ℝ ∞ extended.2 (P.window ∩ e.target) →
    (∀ m : Fin (depth + 1), ForcingJet (hgradeGate m.val + 1) meshMask O O (gate m.val) Cχ) →
    ForcingJet (grade₀ + 3) u O O extended.1
      ((u : ℝ) ^ 2 * (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val))) →
    ForcingJet (grade₀ + 3) u O O extended.2
      ((u : ℝ) ^ 2 * (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val))) →
    (∀ m : Fin (depth + 1), edgeBill m ≤ (unit m.val + feed_d m) * site.amplitude ^ (-(3 : ℝ) * par.η) * src_val) →
    (∀ m : Fin (depth + 1), ∀ deg ≤ hgradeGate m.val,
      RegisteredProfileCosts (hgradeGate m.val) deg (A m) (B m) (a_cov m) (b_cov m) ((u : ℝ) ^ 3 * edgeBill m)) →
    seed = ∑ m ∈ Finset.range (depth + 1), inc m →
    balance 0 = 0 →
    (∀ y (q : (N₁.row c).ker), seed y q = extRow (c + (u : ℝ) • y) (proj (c + (u : ℝ) • y) q.val) / 2) →
    (∀ y, G.ownerMask (mixedGridCell G.labels a) o (c + (u : ℝ) • y) = 0 →
      ∀ m : Fin (depth + 1 + 1), pref m y = 0) →
    (∀ m : Fin (depth + 1),
      tsupport (balance m.succ : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆
        (fun y ↦ c + (u : ℝ) • y) ⁻¹' tsupport (gate m.val)) →
    (∀ m : Fin (depth + 1), ∀ y (q : (N₁.row c).ker),
      hom m (c + (u : ℝ) • y) (proj (c + (u : ℝ) • y) q.val) =
        carrier (c + (u : ℝ) • y) *
          (balance m.castSucc y q + (pref m.succ y q - pref m.castSucc y q) - balance m.succ y q)) →
    (∀ m : Fin (depth + 1),
      RegisteredFineReading (rect m.castSucc) tests (pref m.succ - pref m.castSucc)
        (feed_d m * site.amplitude ^ (registeredTerminalDriveExponent par m.val))) →
    (∀ m : Fin (depth + 1), ∀ value : ℝ,
      RegisteredFineReading (rect m.castSucc) tests
        (balance m.castSucc + (pref m.succ - pref m.castSucc)) value →
      RegisteredFineReading (rect m.succ) tests (balance m.succ)
        (cost_d m * site.amplitude ^ (-par.η) * site.amplitude ^ (7 * (blockExponent r / 5120)) * value)) →
    ForcingJet m_ord u univ univ (fun y ↦ inc (depth - 1) ((u : ℝ)⁻¹ • (y - c)))
      (B_tail₁ * site.amplitude ^ γ) →
    ForcingJet m_ord u univ univ (fun y ↦ inc depth ((u : ℝ)⁻¹ • (y - c)))
      (B_tail₂ * site.amplitude ^ γ) →
    Nonempty (SingleLetterOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates costBook
      origin meshGrid cellIdx freq K_slow C_err γ a) := by
  intro e L win par depthG grade₀ rates prices book src src_val mesh A₀ O row carrier kU kV kZ
    extended extRow G_map str cov proj hom pref rect unit γ K_slow C_err
    henter hOin hsampleSub hOtgt hOZ hcompRoom hpartRoom hroomSample hOwin hroomBall haff
    hgeo hgeoRef hcarSm hext1Sm hext2Sm hcut hRjet hIjet hedgeLe hprof hseedSum hbal0
    hseedEq hprefZero hbalOut hlink hinject hvisit htail₁ htail₂
  have hd_pos : 0 < Real.sqrt (site.amplitude ^ x_exp) :=
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)
  let d : Pos := ⟨Real.sqrt (site.amplitude ^ x_exp), hd_pos⟩
  have hd1 : (d : ℝ) ≤ 1 :=
    band.trans (Real.sqrt_le_one.mpr (Real.rpow_le_one site.positive.le site.small (blockExponent_pos r).le))
  have hroom_in_O : e '' room ⊆ O := by
    rintro _ ⟨pt, hpt, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hroomSample hpt
    have hyO : y ∈ O := hsampleSub hy
    rwa [e.right_inv (hOtgt hyO)]
  have hpartSrc : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ e.source :=
    hpartRoom.trans (hroomSample.trans ((Set.image_mono hsampleSub).trans (hOwin.trans (site.inside o))))
  -- Leaf 2: delayed placement + stage-agnostic `owner_retuned_strain_stage`
  obtain ⟨U_edge, V_edge, hUsm, hVsm, hUsupp, hVsupp, hreps, hUsumSupp, hVsumSupp,
      hUsumSm, hVsumSm, _, err, hdef, herrJet⟩ :=
    delayed_placement_to_ownerStrainError_stage (depth := depth) j site par hdepth rim o P
      metricEq stress paid grade₀ (by dsimp only [grade₀, depthG]; omega) w fitW scaleW moment band center buffer phase wave
      key ξ hfreq registered G (mixedGridCell G.labels a) k hk_pos hk_le u room β gate
      hgateReg hgateComp hgateHeld hgateFlat0 hgateNested hgateRim A B a_cov b_cov cost_d feed_d
      nc nf grid N_ord G_ord m_ord hJm hmG tests seed inc balance
      henter hOin hroom_in_O hwave hpulse hpartSrc hgeoRef hcarSm hext1Sm hext2Sm
      hseedSum hbal0 hseedEq hprefZero hbalOut hlink hinject hvisit htail₁ htail₂
  -- Leaf 1: forced edge-0 + homogeneous sum `SlowPair`
  have hO_in_win : O ⊆ P.window := hOin.trans buffer
  have hO_in_Ω : O ⊆ P.window ∩ e.target := Set.subset_inter hO_in_win hOtgt
  have hO_dom : O ⊆ N₁.domain := hO_in_win.trans P.inDomain
  have hc_dom : c ∈ N₁.domain := P.inDomain (buffer center)
  have hmet_c : N₁.metric c = registeredStressCoordinateMetric n := congrFun metricEq c
  have hphaseEq : EqOn carrier (doubleVisitPhase u c ξ) O :=
    (materialIntegerPhase_single_orientations key k hk_pos (L.phase o) (L.wavelength o) u c ξ
      (by rw [show L.wavelength o key = wave key from rfl, hwave]; exact hpulse) haff).1
  obtain ⟨hflatMask, hmaskZero, _⟩ :=
    G.owner_masked_pair j (mixedGridCell G.labels a) o row gate hpartSrc hgateFlat0 hgateNested
  have hoff0 : ∀ y ∈ P.window ∩ e.target, y ∉ tsupport (gate 0) → extended.1 y = 0 ∧ extended.2 y = 0 := by
    intro y _ hout
    have hmz : G.ownerMask (mixedGridCell G.labels a) o y = 0 := by
      by_contra hne
      exact hout (subset_tsupport (gate 0) ((hflatMask 0 y (subset_tsupport _ hne)).trans_ne one_ne_zero))
    exact hmaskZero y hmz
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hsrc0 : 0 ≤ src_val := src.value_nonneg site.positive.le hδpos.le _ i.val
  have hslow_raw := driven_terminal_sum_slowPair_scaled (J := grade₀ + 2) par N₁ j
    (registeredStressCoordinateMetric n) c hc_dom stress hmet_c hgeo hgeoRef
    (P.openWindow.inter e.open_target) inter_subset_right isOpen_ball hO_in_Ω hOZ hO_dom hO_in_win
    order hfits hnarrow hu1 hfitEll hcg hhg paid β ξ hright hfreq carrier hcarSm hphaseEq
    extended.1 extended.2 hext1Sm hext2Sm gate (hgateComp 0) (hgateHeld 0) (hgateReg 0).contDiffOn
    hoff0 hgradeGate hgradeGe hcut A B a_cov b_cov cost_d feed_d nc nf hsrc0 hCrow0
    hRjet hIjet edgeBill hedgeLe hprof U_edge V_edge hUsm hVsm (hUsupp 0) (hVsupp 0) hreps
  have hKtot_le :
      registeredFineSlowLiftPrice j (criticalDim n - n) (grade₀ + 3) cG G₀ Cχ (freq : ℝ) Bβ B_row I_row *
          (∑ m : Fin (depth + 1), (unit m.val + feed_d m)) +
        forcedNormalLiftPrice (criticalDim n - n) (grade₀ + 3) B_row I_row * C_row ≤
      (K_slow : ℝ) := by
    dsimp only [K_slow, prestateTotalDrivenSlowPrice, prestateDrivenSlowPrice, unit, grade₀, depthG]
    push_cast
    rw [Real.coe_toNNReal _ (le_max_left 0 _), Real.coe_toNNReal _ (le_max_left 0 _)]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)
  have hslow : SlowPair (grade₀ + 2) u c ξ O
      ((∑ m, U_edge m) ∘ (e.symm : X → M))
      ((∑ m, V_edge m) ∘ (e.symm : X → M))
      ((K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val)) :=
    hslow_raw.increase (mul_le_mul_of_nonneg_right hKtot_le
      (mul_nonneg (Real.rpow_nonneg site.positive.le _) hsrc0))
  have herr_le :
      registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
          ((2 * unit (depth + 1) + B_tail₁ + B_tail₂) * site.amplitude ^ γ) ≤
      (C_err : ℝ) * site.amplitude ^ γ := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg site.positive.le _)
    dsimp only [C_err]
    rw [Real.coe_toNNReal _ (le_max_left 0 _)]
    exact le_max_right _ _
  refine ⟨{
    owner := o
    key := key
    k := k
    hk_pos := hk_pos
    hk_le := hk_le
    orient := horient
    d := d
    u := u
    hd1 := hd1
    hu1 := hu1
    hwave := hwave
    hdelta := hdelta
    hpulse := hpulse
    hclock := hclock
    center := c
    ξ := ξ
    hfreq := hfreq
    domain := O
    sample := sample
    room := room
    openDomain := isOpen_ball
    sampleSub := hsampleSub
    targetSub := hOtgt
    compactRoom := hcompRoom
    partInRoom := hpartRoom
    roomInSample := hroomSample
    domainInWindow := hOwin
    roomInBall := hroomBall
    affinePhase := haff
    posMode := ⟨∑ m, U_edge m, ∑ m, V_edge m, hUsumSm⟩
    imagSmooth := hVsumSm
    modeSupp := union_subset (hUsumSupp.trans hgateRoom) (hVsumSupp.trans hgateRoom)
    slowEnvelope := hslow
    ownerStrainError := ⟨err, hdef, herrJet.increase herr_le⟩
  }⟩

/-- **Regime B Structure (`UnscaledDrivenOwnerSolve`)**:
Identical to `SingleLetterOwnerSolve`, EXCEPT `slowEnvelope` carries the **unscaled** `(u : ℝ)^(-2)`
factor produced by `driven_terminal_sum_slowPair_unscaled` for raw folded sources `quarticFoldedSourceRows`
(NO `(u : ℝ)^2` factor on `R, I` and NO `(u : ℝ)^3` factor on `RegisteredProfileCosts`!). -/
structure UnscaledDrivenOwnerSolve
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (origin : idx → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (a : Fin G.count) where
  owner : idx
  key : Key
  k : ℤ
  hk_pos : 0 < k
  hk_le : k ≤ 4
  orient : mixedGridLabel G.labels a = Finsupp.single key k ∨
    mixedGridLabel G.labels a = -Finsupp.single key k
  d : Pos
  u : Pos
  hd1 : (d : ℝ) ≤ 1
  hu1 : (u : ℝ) ≤ 1
  hwave : wave key = (d : ℝ) ^ 2
  hdelta : site.δ ≤ (d : ℝ) ^ 2
  hpulse : (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2
  hclock : site.δ ≤ 2 * (u : ℝ) ^ 2
  center : X
  ξ : StrongDual ℝ X
  hfreq : ‖ξ‖ ≤ (freq : ℝ)
  domain : Set X
  sample : Set X
  room : Set M
  openDomain : IsOpen domain
  sampleSub : sample ⊆ domain
  targetSub : domain ⊆ (site.chart owner).target
  compactRoom : IsCompact room
  partInRoom : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ room
  roomInSample : room ⊆ (site.chart owner).symm '' sample
  domainInWindow : (site.chart owner).symm '' domain ⊆ site.window owner
  roomInBall : ∀ y ∈ room,
    site.chart (G.origin (mixedGridCell G.labels a)) y ∈
      closedBall (nativeGridCenter (origin (G.origin (mixedGridCell G.labels a))) mesh
        (cellIdx (mixedGridCell G.labels a))) (materialGridRadius n mesh)
  affinePhase : ∀ x ∈ domain,
    (site.withMaterialPhases phase wave).phase owner key x = ξ (x - center)
  posMode : QuarticModeField n M
  imagSmooth : ContMDiff IM IY ∞ posMode.imagField
  modeSupp : tsupport posMode.realField ∪ tsupport posMode.imagField ⊆ room
  /-- Unscaled raw-source `SlowPair` (direct output of `driven_terminal_sum_slowPair_unscaled`!). -/
  slowEnvelope :
    let depth := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depth i
    let rates := fun t : Fin 3 ↦ (rawRates t).buffered
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
    let tau := par.β + par.η
    let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m₀ depth rates prices (nativeGridCountRate idx n)
    let src := (book.1 i).positiveRate
    let speed := (K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
      src.value site.amplitude site.δ tau i.val) / (u : ℝ) ^ 2
    SlowPair (grade₀ + 2) u center ξ domain
      (posMode.realField ∘ ((site.chart owner).symm : X → M))
      (posMode.imagField ∘ ((site.chart owner).symm : X → M)) speed
  /-- Owner-chart real strain defect jet (direct output of `delayed_placement_to_ownerStrainError_stage`!). -/
  ownerStrainError :
    let live := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depth i
    let e := live.chart owner
    let c := mixedGridCell G.labels a
    let mask := fun y : X ↦ G.partition c (e.symm y)
    let row := Finsupp.single key k
    let carrier := materialIntegerPhase row (live.phase owner) (live.wavelength owner)
    let car := fun W : MixedPhysicalWeight Key n M ↦ W.carriers (live.phase owner) (live.wavelength owner)
    let rows := quarticFoldedSourceRows j (car U) (car V) (car Z) e e row i mask
    ∃ err : X → ChartForm X,
      (∀ y ∈ domain, ∀ v₁ v₂ : X,
        quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) site.σ site.reference posMode.realField) y -
          (carrier y * integerReturnPrincipal j rows v₁ v₂ y).re = err y v₁ v₂) ∧
      ForcingJet grade₀ ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.property⟩ domain (e '' room) err
        ((C_err : ℝ) * site.amplitude ^ γ_err)

def UnscaledDrivenOwnerSolve.orientedMode
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)}
    {basis : Module.Basis (Fin n) ℝ X}
    {site : MixedPhysicalSite Key idx n M} {phase : Key → M → ℝ} {wave : Key → ℝ}
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    {G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut}
    {r m₀ : ℕ} {rawRates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {origin : idx → X} {mesh : Pos} {cellIdx : Cut → Fin n → ℤ}
    {freq K_slow C_err : ℝ≥0} {γ_err : ℝ} {a : Fin G.count}
    (S₀ : UnscaledDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx freq K_slow C_err γ_err a) : QuarticModeField n M :=
  if mixedGridLabel G.labels a = Finsupp.single S₀.key S₀.k then S₀.posMode
  else ⟨S₀.posMode.realField, -S₀.posMode.imagField, S₀.posMode.realSmooth⟩

omit [CompactSpace M] [BoundarylessManifold IM M] [DecidableEq Cut] in
theorem UnscaledDrivenOwnerSolve.orientedMode_fields
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)}
    {basis : Module.Basis (Fin n) ℝ X}
    {site : MixedPhysicalSite Key idx n M} {phase : Key → M → ℝ} {wave : Key → ℝ}
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    {G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut}
    {r m₀ : ℕ} {rawRates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {origin : idx → X} {mesh : Pos} {cellIdx : Cut → Fin n → ℤ}
    {freq K_slow C_err : ℝ≥0} {γ_err : ℝ} {a : Fin G.count}
    (S₀ : UnscaledDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx freq K_slow C_err γ_err a) :
    S₀.orientedMode.realField = S₀.posMode.realField ∧
    S₀.orientedMode.imagField =
      (if mixedGridLabel G.labels a = Finsupp.single S₀.key S₀.k
        then S₀.posMode.imagField else -S₀.posMode.imagField) ∧
    ContMDiff IM IY ∞ S₀.orientedMode.imagField ∧
    tsupport S₀.orientedMode.realField ∪ tsupport S₀.orientedMode.imagField ⊆ S₀.room := by
  unfold UnscaledDrivenOwnerSolve.orientedMode
  split_ifs with h
  · exact ⟨rfl, rfl, S₀.imagSmooth, S₀.modeSupp⟩
  · refine ⟨rfl, rfl, S₀.imagSmooth.neg, ?_⟩
    simpa only [tsupport_neg] using S₀.modeSupp

omit [DecidableEq Cut] in
/-- **Regime B Instantiation**: Directly builds `UnscaledDrivenOwnerSolve` from Leaves 1 + 2 with
RAW UNSCALED folded sources `extended.1, extended.2` (NO `(u : ℝ)^2` factor!) and RAW UNSCALED
profiles `(u : ℝ) * edgeBill m` (NO `(u : ℝ)^3` factor!). -/
theorem unscaled_driven_slot_to_ownerSolve
    {depth : ℕ}
    {Host : Type*} {law : Host → ∀ k, MeasureTheory.Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : X}
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
    (origin : idx → X) (meshGrid : Pos) (cellIdx : Cut → Fin n → ℤ)
    (a : Fin G.count)
    (hdepth : 1 ≤ depth)
    (rim : MaterialPhaseCollar site.atlas site.window) (o : idx)
    (key : Key) (k : ℤ) (hk_pos : 0 < k) (hk_le : k ≤ 4)
    (horient : mixedGridLabel G.labels a = Finsupp.single key k ∨
      mixedGridLabel G.labels a = -Finsupp.single key k)
    {N₁ : NormalMeanChart (StressCoordinateModel n) (criticalDim n - n)
      site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc)
    (metricEq : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (stress : N₁.stress = j)
    {ord : ℕ} {t_row B_row I_row : ℝ} {freq : ℝ≥0}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
    (order : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i + 4 ≤ ord)
    (w : Pos) (fitW : (w : ℝ) ≤ 2 * t_row)
    (scaleW : (w : ℝ) = 33 * site.amplitude ^ (blockExponent r / 2 - blockExponent r / 640) / 128)
    {x_exp : ℝ} {c z_pt : X}
    (moment : RegisteredActualSlotMomentBound site
      (pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates costBook) 1 x_exp c z_pt)
    (band : Real.sqrt (site.amplitude ^ x_exp) ≤ Real.sqrt (site.amplitude ^ blockExponent r))
    {ownerPt : X} {space : ℝ}
    (center : c ∈ closedBall ownerPt space) (buffer : closedBall ownerPt space ⊆ P.window)
    (ξ : StrongDual ℝ X) (hfreq : ‖ξ‖ ≤ (freq : ℝ))
    (registered : phase key = (rim.affine site.center site.scale o ξ (-(ξ c))).phase)
    (u meshMask : Pos) (hu1 : (u : ℝ) ≤ 1)
    (hclock : site.δ ≤ 2 * (u : ℝ) ^ 2)
    (hdelta : site.δ ≤ (Real.sqrt (site.amplitude ^ x_exp)) ^ 2)
    (hwave : wave key = (Real.sqrt (site.amplitude ^ x_exp)) ^ 2)
    (hpulse : (k : ℝ) * (u : ℝ) ^ 2 = 2 * (Real.sqrt (site.amplitude ^ x_exp)) ^ 2)
    (sample : Set X) (room : Set M)
    (β : Fin 2 → StrongDual ℝ X) {Bβ Cχ cG G₀ R₀ R_B F₀ E₀ ℓ Δ C_row B_tail₁ B_tail₂ : ℝ}
    {Z_geo : Set X} {ℓ_ref Δ_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref : ℝ} {ord_ref : ℕ}
    (hright : ‖β‖ ≤ Bβ) (hcg : 0 < cG) (hhg : 0 ≤ G₀) (hCrow0 : 0 ≤ C_row)
    (hfits : (u : ℝ) ≤ meshMask) (hnarrow : (u : ℝ) ≤ ℓ) (hfitEll : ℓ ≤ 2 * t_row)
    (gate : ℕ → X → ℝ)
    (hgateReg : ∀ m, ContDiff ℝ ∞ (gate m))
    (hgateComp : ∀ m, HasCompactSupport (gate m))
    (hgateHeld : ∀ m, tsupport (gate m) ⊆ P.window ∩ (site.chart o).target)
    (hgateFlat0 : ∀ y ∈ (site.chart o).target,
      (site.chart o).symm y ∈ tsupport (G.partition (mixedGridCell G.labels a)) → gate 0 y = 1)
    (hgateNested : ∀ m, ∀ y ∈ tsupport (gate m), gate (m + 1) y = 1)
    (hgateRim : (site.chart o).symm '' tsupport (gate (depth + 1)) ⊆ rim.body o)
    (hgateRoom : (site.chart o).symm '' tsupport (gate depth) ⊆ room)
    (hgradeGate : ℕ → ℕ)
    (hgradeGe : ∀ m : Fin (depth + 1),
      quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i + 3 ≤ hgradeGate m.val)
    (A B : Fin (depth + 1) → SchwartzMap X ℂ)
    (a_cov b_cov : Fin (depth + 1) → SchwartzMap X (StrongDual ℝ X))
    (cost_d feed_d : Fin (depth + 1) → ℝ) (nc : ∀ m, 0 ≤ cost_d m) (nf : ∀ m, 0 ≤ feed_d m)
    (grid : ℕ → ℕ → Finset (ℕ × ℕ)) (N_ord G_ord m_ord : ℕ)
    (hJm : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i ≤ m_ord) (hmG : m_ord ≤ G_ord)
    (tests : Fin 2 → (N₁.row c).ker)
    (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (inc : ℕ → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (balance : Fin (depth + 1 + 1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
    (edgeBill : Fin (depth + 1) → ℝ) :
    let e := site.chart o
    let L := site.withMaterialPhases phase wave
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates costBook
    let depthG := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depthG i
    let rates := fun t : Fin 3 ↦ (rawRates t).buffered
    let prices := costBook.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m₀ depthG rates prices (nativeGridCountRate idx n)
    let src := (book.1 i).positiveRate
    let src_val := src.value site.amplitude site.δ (par.β + par.η) i.val
    let mesh := Real.sqrt (site.amplitude ^ blockExponent r)
    let A₀ := (original_charged_chart_displacement_near site.atlas win).choose_spec.2.choose
    let O := ball z_pt (2 * (A₀ * ((2 * ((n : ℝ) + 1)) * mesh)))
    let row := Finsupp.single key k
    let carrier := materialIntegerPhase row (L.phase o) (L.wavelength o)
    let kU := U.carriers (L.phase o) (L.wavelength o)
    let kV := V.carriers (L.phase o) (L.wavelength o)
    let kZ := Z.carriers (L.phase o) (L.wavelength o)
    let extended := quarticFoldedSourceRows j kU kV kZ e e row i (G.ownerMask (mixedGridCell G.labels a) o)
    let extRow := fun y v ↦ (extended.1 y v : ℂ) + Complex.I * (extended.2 y v : ℂ)
    let G_map := site.reference ∘ (e.symm : X → M)
    let str := fun _ : X ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n))
    let cov := fun m ↦ ordinaryReturnCovectors c u β carrier (A m) (B m) (a_cov m) (b_cov m)
    let proj := fun y ↦ metricKernelProjection (N₁.metric y) (N₁.row y)
    let hom := fun (m : Fin (depth + 1)) y qv ↦
      (homogeneousStress N₁.stress G_map (fun t ↦ gate m.val t • (cov m t).1) y qv : ℂ) +
      Complex.I * (homogeneousStress N₁.stress G_map (fun t ↦ gate m.val t • (cov m t).2) y qv : ℂ)
    let pref := fun m : Fin (depth + 1 + 1) ↦ registeredDelayedPrefix inc m.val
    let rect := registeredPrimaryRectangles grid N_ord G_ord (depth + 1)
    let unit := registeredTerminalDrive cost_d feed_d
    let γ := registeredTerminalLateExponent par depth
    let K_slow := prestateTotalDrivenSlowPrice j (criticalDim n - n) r m₀ i
      cG G₀ Cχ (freq : ℝ) Bβ B_row I_row C_row depth cost_d feed_d
    let C_err : ℝ≥0 := (max 0 (registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
      (2 * unit (depth + 1) + B_tail₁ + B_tail₂))).toNNReal
    site.amplitude ≤ (ownerRetunedEntry site.atlas win par grade₀ B_row I_row : ℝ) →
    O ⊆ closedBall ownerPt space →
    sample ⊆ O →
    O ⊆ e.target →
    O ⊆ Z_geo →
    IsCompact room →
    tsupport (G.partition (mixedGridCell G.labels a)) ⊆ room →
    room ⊆ e.symm '' sample →
    e.symm '' O ⊆ site.window o →
    (∀ y ∈ room,
      site.chart (G.origin (mixedGridCell G.labels a)) y ∈
        closedBall (nativeGridCenter (origin (G.origin (mixedGridCell G.labels a))) meshGrid
          (cellIdx (mixedGridCell G.labels a))) (materialGridRadius n meshGrid)) →
    (∀ y ∈ O, L.phase o key y = ξ (y - c)) →
    PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ (e.symm : X → M)) N₁.frame str
      (P.window ∩ e.target) Z_geo ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    PhysicalSourceRowGeometry N₁.stress site.σ G_map N₁.frame str
      (P.window ∩ e.target) Z_geo ℓ_ref Δ_ref ord_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref →
    ContDiffOn ℝ ∞ carrier (P.window ∩ e.target) →
    ContDiffOn ℝ ∞ extended.1 (P.window ∩ e.target) →
    ContDiffOn ℝ ∞ extended.2 (P.window ∩ e.target) →
    (∀ m : Fin (depth + 1), ForcingJet (hgradeGate m.val + 1) meshMask O O (gate m.val) Cχ) →
    -- RAW UNSCALED folded source rows (NO `u^2` factor!)
    ForcingJet (grade₀ + 3) u O O extended.1 (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) →
    ForcingJet (grade₀ + 3) u O O extended.2 (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) →
    (∀ m : Fin (depth + 1), edgeBill m ≤ (unit m.val + feed_d m) * site.amplitude ^ (-(3 : ℝ) * par.η) * src_val) →
    -- RAW UNSCALED profile costs `(u : ℝ) * edgeBill m` (NO `u^3` factor!)
    (∀ m : Fin (depth + 1), ∀ deg ≤ hgradeGate m.val,
      RegisteredProfileCosts (hgradeGate m.val) deg (A m) (B m) (a_cov m) (b_cov m) ((u : ℝ) * edgeBill m)) →
    seed = ∑ m ∈ Finset.range (depth + 1), inc m →
    balance 0 = 0 →
    (∀ y (q : (N₁.row c).ker), seed y q = extRow (c + (u : ℝ) • y) (proj (c + (u : ℝ) • y) q.val) / 2) →
    (∀ y, G.ownerMask (mixedGridCell G.labels a) o (c + (u : ℝ) • y) = 0 →
      ∀ m : Fin (depth + 1 + 1), pref m y = 0) →
    (∀ m : Fin (depth + 1),
      tsupport (balance m.succ : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆
        (fun y ↦ c + (u : ℝ) • y) ⁻¹' tsupport (gate m.val)) →
    (∀ m : Fin (depth + 1), ∀ y (q : (N₁.row c).ker),
      hom m (c + (u : ℝ) • y) (proj (c + (u : ℝ) • y) q.val) =
        carrier (c + (u : ℝ) • y) *
          (balance m.castSucc y q + (pref m.succ y q - pref m.castSucc y q) - balance m.succ y q)) →
    (∀ m : Fin (depth + 1),
      RegisteredFineReading (rect m.castSucc) tests (pref m.succ - pref m.castSucc)
        (feed_d m * site.amplitude ^ (registeredTerminalDriveExponent par m.val))) →
    (∀ m : Fin (depth + 1), ∀ value : ℝ,
      RegisteredFineReading (rect m.castSucc) tests
        (balance m.castSucc + (pref m.succ - pref m.castSucc)) value →
      RegisteredFineReading (rect m.succ) tests (balance m.succ)
        (cost_d m * site.amplitude ^ (-par.η) * site.amplitude ^ (7 * (blockExponent r / 5120)) * value)) →
    ForcingJet m_ord u univ univ (fun y ↦ inc (depth - 1) ((u : ℝ)⁻¹ • (y - c)))
      (B_tail₁ * site.amplitude ^ γ) →
    ForcingJet m_ord u univ univ (fun y ↦ inc depth ((u : ℝ)⁻¹ • (y - c)))
      (B_tail₂ * site.amplitude ^ γ) →
    Nonempty (UnscaledDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates costBook
      origin meshGrid cellIdx freq K_slow C_err γ a) := by
  intro e L win par depthG grade₀ rates prices book src src_val mesh A₀ O row carrier kU kV kZ
    extended extRow G_map str cov proj hom pref rect unit γ K_slow C_err
    henter hOin hsampleSub hOtgt hOZ hcompRoom hpartRoom hroomSample hOwin hroomBall haff
    hgeo hgeoRef hcarSm hext1Sm hext2Sm hcut hRjet hIjet hedgeLe hprof hseedSum hbal0
    hseedEq hprefZero hbalOut hlink hinject hvisit htail₁ htail₂
  have hd_pos : 0 < Real.sqrt (site.amplitude ^ x_exp) :=
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)
  let d : Pos := ⟨Real.sqrt (site.amplitude ^ x_exp), hd_pos⟩
  have hd1 : (d : ℝ) ≤ 1 :=
    band.trans (Real.sqrt_le_one.mpr (Real.rpow_le_one site.positive.le site.small (blockExponent_pos r).le))
  have hroom_in_O : e '' room ⊆ O := by
    rintro _ ⟨pt, hpt, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hroomSample hpt
    have hyO : y ∈ O := hsampleSub hy
    rwa [e.right_inv (hOtgt hyO)]
  have hpartSrc : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ e.source :=
    hpartRoom.trans (hroomSample.trans ((Set.image_mono hsampleSub).trans (hOwin.trans (site.inside o))))
  obtain ⟨U_edge, V_edge, hUsm, hVsm, hUsupp, hVsupp, hreps, hUsumSupp, hVsumSupp,
      hUsumSm, hVsumSm, _, err, hdef, herrJet⟩ :=
    delayed_placement_to_ownerStrainError_stage (depth := depth) j site par hdepth rim o P
      metricEq stress paid grade₀ (by dsimp only [grade₀, depthG]; omega) w fitW scaleW moment band center buffer phase wave
      key ξ hfreq registered G (mixedGridCell G.labels a) k hk_pos hk_le u room β gate
      hgateReg hgateComp hgateHeld hgateFlat0 hgateNested hgateRim A B a_cov b_cov cost_d feed_d
      nc nf grid N_ord G_ord m_ord hJm hmG tests seed inc balance
      henter hOin hroom_in_O hwave hpulse hpartSrc hgeoRef hcarSm hext1Sm hext2Sm
      hseedSum hbal0 hseedEq hprefZero hbalOut hlink hinject hvisit htail₁ htail₂
  have hO_in_win : O ⊆ P.window := hOin.trans buffer
  have hO_in_Ω : O ⊆ P.window ∩ e.target := Set.subset_inter hO_in_win hOtgt
  have hO_dom : O ⊆ N₁.domain := hO_in_win.trans P.inDomain
  have hc_dom : c ∈ N₁.domain := P.inDomain (buffer center)
  have hmet_c : N₁.metric c = registeredStressCoordinateMetric n := congrFun metricEq c
  have hphaseEq : EqOn carrier (doubleVisitPhase u c ξ) O :=
    (materialIntegerPhase_single_orientations key k hk_pos (L.phase o) (L.wavelength o) u c ξ
      (by rw [show L.wavelength o key = wave key from rfl, hwave]; exact hpulse) haff).1
  obtain ⟨hflatMask, hmaskZero, _⟩ :=
    G.owner_masked_pair j (mixedGridCell G.labels a) o row gate hpartSrc hgateFlat0 hgateNested
  have hoff0 : ∀ y ∈ P.window ∩ e.target, y ∉ tsupport (gate 0) → extended.1 y = 0 ∧ extended.2 y = 0 := by
    intro y _ hout
    have hmz : G.ownerMask (mixedGridCell G.labels a) o y = 0 := by
      by_contra hne
      exact hout (subset_tsupport (gate 0) ((hflatMask 0 y (subset_tsupport _ hne)).trans_ne one_ne_zero))
    exact hmaskZero y hmz
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hsrc0 : 0 ≤ src_val := src.value_nonneg site.positive.le hδpos.le _ i.val
  have hslow_raw := driven_terminal_sum_slowPair_unscaled (J := grade₀ + 2) par N₁ j
    (registeredStressCoordinateMetric n) c hc_dom stress hmet_c hgeo hgeoRef
    (P.openWindow.inter e.open_target) inter_subset_right isOpen_ball hO_in_Ω hOZ hO_dom hO_in_win
    order hfits hnarrow hu1 hfitEll hcg hhg paid β ξ hright hfreq carrier hcarSm hphaseEq
    extended.1 extended.2 hext1Sm hext2Sm gate (hgateComp 0) (hgateHeld 0) (hgateReg 0).contDiffOn
    hoff0 hgradeGate hgradeGe hcut A B a_cov b_cov cost_d feed_d nc nf hsrc0 hCrow0
    hRjet hIjet edgeBill hedgeLe hprof U_edge V_edge hUsm hVsm (hUsupp 0) (hVsupp 0) hreps
  have hKtot_le :
      registeredFineSlowLiftPrice j (criticalDim n - n) (grade₀ + 3) cG G₀ Cχ (freq : ℝ) Bβ B_row I_row *
          (∑ m : Fin (depth + 1), (unit m.val + feed_d m)) +
        forcedNormalLiftPrice (criticalDim n - n) (grade₀ + 3) B_row I_row * C_row ≤
      (K_slow : ℝ) := by
    dsimp only [K_slow, prestateTotalDrivenSlowPrice, prestateDrivenSlowPrice, unit, grade₀, depthG]
    push_cast
    rw [Real.coe_toNNReal _ (le_max_left 0 _), Real.coe_toNNReal _ (le_max_left 0 _)]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)
  have hslow : SlowPair (grade₀ + 2) u c ξ O
      ((∑ m, U_edge m) ∘ (e.symm : X → M))
      ((∑ m, V_edge m) ∘ (e.symm : X → M))
      ((K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) / (u : ℝ) ^ 2) :=
    hslow_raw.increase (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKtot_le (mul_nonneg (Real.rpow_nonneg site.positive.le _) hsrc0))
      (sq_nonneg _))
  have herr_le :
      registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
          ((2 * unit (depth + 1) + B_tail₁ + B_tail₂) * site.amplitude ^ γ) ≤
      (C_err : ℝ) * site.amplitude ^ γ := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg site.positive.le _)
    dsimp only [C_err]
    rw [Real.coe_toNNReal _ (le_max_left 0 _)]
    exact le_max_right _ _
  refine ⟨{
    owner := o
    key := key
    k := k
    hk_pos := hk_pos
    hk_le := hk_le
    orient := horient
    d := d
    u := u
    hd1 := hd1
    hu1 := hu1
    hwave := hwave
    hdelta := hdelta
    hpulse := hpulse
    hclock := hclock
    center := c
    ξ := ξ
    hfreq := hfreq
    domain := O
    sample := sample
    room := room
    openDomain := isOpen_ball
    sampleSub := hsampleSub
    targetSub := hOtgt
    compactRoom := hcompRoom
    partInRoom := hpartRoom
    roomInSample := hroomSample
    domainInWindow := hOwin
    roomInBall := hroomBall
    affinePhase := haff
    posMode := ⟨∑ m, U_edge m, ∑ m, V_edge m, hUsumSm⟩
    imagSmooth := hVsumSm
    modeSupp := union_subset (hUsumSupp.trans hgateRoom) (hVsumSupp.trans hgateRoom)
    slowEnvelope := hslow
    ownerStrainError := ⟨err, hdef, herrJet.increase herr_le⟩
  }⟩

/-! ### Cubic slow envelopes

No change to the clock or to the quadratic-envelope construction.  Here a
profile need not have a small prefactor; charge the full inverse cube and
use the factor three bought in the common entrance limit.
-/
theorem cubic_clock_strict {δ u : ℝ} (hd : 0 < δ) (hu : 0 < u) (hw : δ ≤ 2 * u ^ 2) :
    (u ^ 3)⁻¹ ≤ (2 * Real.sqrt 2) * δ ^ (-(3 / 2) : ℝ) ∧ 2 * Real.sqrt 2 < 3 := by
  have sq := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  have small : 2 * Real.sqrt 2 < 3 := by nlinarith [sq_nonneg (2 * Real.sqrt 2 - 3)]
  have halve : Real.sqrt δ ≤ Real.sqrt 2 * u := by
    calc
      Real.sqrt δ ≤ Real.sqrt (2 * u ^ 2) := Real.sqrt_le_sqrt hw
      _ = _ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hu.le]
  have upper : δ ^ ((3 : ℝ) / 2) ≤ 2 * Real.sqrt 2 * u ^ 3 := by
    calc
      δ ^ ((3 : ℝ) / 2) = (Real.sqrt δ)^3 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hd.le]
        congr 1
        norm_num
      _ ≤ (Real.sqrt 2 * u)^3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) halve 3
      _ = _ := by rw [mul_pow, pow_succ (Real.sqrt 2) 2, sq]
  refine ⟨?_, small⟩
  rw [Real.rpow_neg hd.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hd _)).mpr
  rw [mul_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ (pow_pos hu 3)).mpr upper

theorem cubic_clock_fee {δ u f : ℝ} (hd : 0 < δ) (hu : 0 < u) (hw : δ ≤ 2 * u ^ 2)
    (hf : 0 ≤ f) : f / u ^ 3 ≤ 3 * f * δ ^ (-(3 / 2) : ℝ) := by
  obtain ⟨clock, strict⟩ := cubic_clock_strict hd hu hw
  calc
    f / u ^ 3 = f * (u ^ 3)⁻¹ := div_eq_mul_inv _ _
    _ ≤ f * (3 * δ ^ (-(3 / 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (clock.trans (mul_le_mul_of_nonneg_right strict.le (Real.rpow_nonneg hd.le _))) hf
    _ = _ := by ring

private theorem quadratic_clock_fee {δ u f : ℝ} (hd : 0 < δ) (h1 : δ ≤ 1)
    (hu : 0 < u) (hw : δ ≤ 2 * u ^ 2) (hf : 0 ≤ f) :
    f / u ^ 2 ≤ 2 * f * δ ^ (-(3 / 2) : ℝ) := by
  have inv : (u ^ 2)⁻¹ ≤ 2 * δ ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ (sq_pos_of_pos hu)).mpr hw
  calc
    f / u ^ 2 = f * (u ^ 2)⁻¹ := div_eq_mul_inv _ _
    _ ≤ f * (2 * δ ^ (-(3 / 2) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hf
      exact inv.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hd h1 (by norm_num)) (by norm_num))
    _ = _ := by ring

private theorem cubic_quoted_velocity {δ u K price : ℝ}
    (hd : 0 < δ) (hu : 0 < u) (hw : δ ≤ 2 * u ^ 2) (hK : 0 ≤ K)
    (paid : price * u = K) :
    price / u ^ 2 ≤ 3 * K * δ ^ (-(3 / 2) : ℝ) := by
  refine le_trans (le_of_eq ?_) (cubic_clock_fee hd hu hw hK)
  rw [← paid]
  field_simp [hu.ne'] <;> ring

private theorem charged_history_invoice {u K price gain coeff : ℝ} (hu : 0 < u)
    (hp : price * u ≤ K) (hg : 0 ≤ gain) (hc : 0 ≤ coeff) :
    u ^ 3 * (coeff * (price * gain / u ^ 2)) ≤ K * gain * coeff := by
  calc
    _ = price * u * gain * coeff := by field_simp [hu.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hg) hc


def cubicBid (K : ℝ≥0) (u : Pos) : ℝ≥0 :=
  ⟨(K : ℝ) / (u : ℝ), div_nonneg K.property u.property.le⟩

theorem cubicBid_paid (K : ℝ≥0) (u : Pos) :
    (cubicBid K u : ℝ) * (u : ℝ) = (K : ℝ) :=
  div_mul_cancel₀ _ u.property.ne'

theorem cubicBid_speed (K : ℝ≥0) (u : Pos) {L f : ℝ} (hL : L ≤ (K : ℝ)) (hf : 0 ≤ f) :
    L * f / (u : ℝ) ^ 3 ≤ (cubicBid K u : ℝ) * f / (u : ℝ) ^ 2 := by
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL hf)
    (pow_nonneg u.property.le 3)).trans (le_of_eq ?_)
  change (K : ℝ) * f / (u : ℝ) ^ 3 = ((K : ℝ) / (u : ℝ)) * f / (u : ℝ) ^ 2
  field_simp [u.property.ne'] <;> ring

/-- The original owner, at a local price whose product with the actual
pulse width is the fixed quote.  No field, clock or strain is changed. -/
structure CubicDrivenOwnerSolve
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (origin : idx → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (a : Fin G.count) where
  slotPrice : ℝ≥0
  base : UnscaledDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
    origin mesh cellIdx freq slotPrice C_err γ_err a
  paid : (slotPrice : ℝ) * (base.u : ℝ) = (K_slow : ℝ)

omit [BoundarylessManifold IM M] in
private theorem priced_owner_package
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave G cover)
    (origin : idx → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (uniqueCell : Injective (fun c ↦ (G.origin c, cellIdx c)))
    (sourceBody : ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c))
    (charged : cover.countRate ≤
      (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.coefficient)
    (lossBound :
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      (cover.loss : ℝ) ≤
        ((cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.loss : ℝ) *
          (par.β + par.η))
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (factor : ℝ) (hfactor : 0 ≤ factor)
    (hmovGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let rates := fun t : Fin 3 ↦ (rawRates t).buffered
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
        j dual basis m₀ depth rates prices (nativeGridCountRate idx n)
      let src := (book.1 i).positiveRate
      let cntRate := historyFineCellRate idx n prices.primaryCount
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      (factor * (cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herrGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      let cntRate := historyFineCellRate idx n prices.primaryCount
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      ((cntRate.coefficient : ℝ) * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (par.β + par.η)) ≤ 1)
    (bids : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 → ℝ≥0)
    (solves : ∀ (a : Fin G.count) (ha : (mixedGridLabel G.labels a).support.card ≤ 1),
      UnscaledDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx freq (bids a ha) C_err γ_err a)
    (hpay : ∀ (a : Fin G.count) (ha : (mixedGridLabel G.labels a).support.card ≤ 1),
      (bids a ha : ℝ) / ((solves a ha).u : ℝ) ^ 2 ≤
        factor * (K_slow : ℝ) * site.δ ^ (-(3 / 2) : ℝ)) :
    let live := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depth i
    let single := fun a : Fin G.count ↦ (mixedGridLabel G.labels a).support.card ≤ 1
    ∃ (harm : QuarticComponentData n idx G.count) (p : Fin G.count → QuarticModeField n M),
      (∀ a (ha : single a), p a = (solves a ha).orientedMode) ∧
      (∀ a, single a →
        G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a)) ∧
      quarticModeBill live i.succ grade₀ harm single ∧
      (∃ W : Cut → Set M, (∀ c, IsClosed (W c)) ∧ (∀ c, tsupport (G.partition c) ⊆ W c) ∧
        ∀ a, single a → tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ W (mixedGridCell G.labels a)) ∧
      (∀ a, single a → ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).imagField (harm.packetValue b z a)) ∧
      ((∀ a (ha : single a), (solves a ha).room ⊆ closure (localSourceSet site phase wave G a)) →
        ∀ a, single a →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
            closure (localSourceSet site phase wave G a)) := by
  intro live depth grade₀ single
  let rates := fun t : Fin 3 ↦ (rawRates t).buffered
  let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
  let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
  let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
  let tau := par.β + par.η
  let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
    j dual basis m₀ depth rates prices (nativeGridCountRate idx n)
  let src := (book.1 i).positiveRate
  let cntRate := historyFineCellRate idx n prices.primaryCount
  let speedRaw : ℝ := (K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
    src.value site.amplitude site.δ tau i.val)
  let priceMov : ℝ := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq *
    (factor * speedRaw * site.δ ^ (-(3 / 2) : ℝ))
  let priceErr : ℝ := forcingTransitionPrice (site.transition grade₀) grade₀ *
    ((C_err : ℝ) * site.amplitude ^ γ_err)
  have hT_ge : 1 ≤ site.transition grade₀ :=
    (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside grade₀).1
  have hT0 : 0 ≤ site.transition grade₀ := zero_le_one.trans hT_ge
  have hCmov0 : 0 ≤ harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ) :=
    mul_nonneg (harmonicObservedMovementFactor_nonneg grade₀ hT0 freq) (NNReal.coe_nonneg K_slow)
  have hCtr0 : 0 ≤ forcingTransitionPrice (site.transition grade₀) grade₀ :=
    transport_price_nn site grade₀
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hτ0 : 0 ≤ tau := add_nonneg par.beta_pos.le par.eta_pos.le
  have hspeedRaw0 : 0 ≤ speedRaw :=
    mul_nonneg (NNReal.coe_nonneg K_slow) (mul_nonneg (Real.rpow_nonneg site.positive.le _)
      (src.value_nonneg site.positive.le hδpos.le tau i.val))
  have hpm0 : 0 ≤ priceMov :=
    mul_nonneg (harmonicObservedMovementFactor_nonneg grade₀ hT0 freq)
      (mul_nonneg (mul_nonneg hfactor hspeedRaw0) (Real.rpow_nonneg hδpos.le _))
  have hpe0 : 0 ≤ priceErr :=
    mul_nonneg hCtr0 (mul_nonneg (NNReal.coe_nonneg C_err) (Real.rpow_nonneg site.positive.le _))
  -- Build `(p, harm)` using the uniform movement price `priceMov`
  let p : Fin G.count → QuarticModeField n M := fun a ↦
    if ha : single a then (solves a ha).orientedMode
    else ⟨0, 0, contMDiff_const⟩
  let carrierFn : idx → Fin G.count → X → ℂ := fun b a ↦
    if ha : single a then
      materialIntegerPhase (Finsupp.single (solves a ha).key (solves a ha).k)
        (live.phase b) (live.wavelength b)
    else fun _ ↦ 1
  let principalFn : idx → Fin G.count → X → X → X → ℂ := fun b a v₁ v₂ z ↦
    if ha : single a then
      let S₀ := solves a ha
      let row := Finsupp.single S₀.key S₀.k
      let e := live.chart S₀.owner
      let ob := live.chart b
      let c := mixedGridCell G.labels a
      let mask := fun y : X ↦ G.partition c (e.symm y)
      let car := fun W : MixedPhysicalWeight Key n M ↦
        W.carriers (live.phase S₀.owner) (live.wavelength S₀.owner)
      let rows := quarticFoldedSourceRows j (car U) (car V) (car Z) e e row i mask
      let ownCarrier := materialIntegerPhase row (live.phase S₀.owner) (live.wavelength S₀.owner)
      (carrierFn b a z)⁻¹ *
        (observedIntegerCarrier e ob e.target ownCarrier z *
          observedIntegerPrincipal e ob e.target (integerReturnPrincipal j rows) v₁ v₂ z)
    else 0
  let harm : QuarticComponentData n idx G.count :=
    { wavelength := fun a ↦ if ha : single a then ((solves a ha).u : ℝ) ^ 2 else 1
      carrier := carrierFn
      principal := principalFn
      meanValue := fun _ _ ↦ 0
      packetValue := fun b z a ↦
        if ha : single a then
          if (site.chart b).symm z ∈ (solves a ha).room then priceMov else 0
        else 0
      meanError := fun _ _ _ ↦ 0
      packetError := fun b z _ a ↦
        if ha : single a then
          if (site.chart b).symm z ∈ (solves a ha).room then priceErr else 0
        else 0 }
  have hroom_geo : ∀ (a : Fin G.count) (ha : single a),
      let S₀ := solves a ha
      S₀.room ⊆ site.window S₀.owner ∧
      S₀.room ⊆ (site.chart S₀.owner).source ∧
      (site.chart S₀.owner) '' S₀.room ⊆ S₀.domain := by
    intro a ha S₀
    have hwin : S₀.room ⊆ site.window S₀.owner :=
      S₀.roomInSample.trans ((Set.image_mono S₀.sampleSub).trans S₀.domainInWindow)
    have hsrc : S₀.room ⊆ (site.chart S₀.owner).source := hwin.trans (site.inside S₀.owner)
    have hdom : (site.chart S₀.owner) '' S₀.room ⊆ S₀.domain := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := S₀.roomInSample hy
      have hxDom : x ∈ S₀.domain := S₀.sampleSub hx
      rwa [(site.chart S₀.owner).right_inv (S₀.targetSub hxDom)]
    exact ⟨hwin, hsrc, hdom⟩
  -- 1 & 4. `single` and `imagNative`
  have hsingle_and_imag : ∀ (a : Fin G.count) (ha : single a),
      G.reads harm a ∧
      harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a) ∧
      ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).imagField (harm.packetValue b z a) := by
    intro a ha
    let S₀ := solves a ha
    let row := Finsupp.single S₀.key S₀.k
    obtain ⟨hwin, hsrc, hdom⟩ := hroom_geo a ha
    obtain ⟨hre_eq, him_eq, _, _⟩ := S₀.orientedMode_fields
    have hp_eq : p a = S₀.orientedMode := dite_eq_left ha
    have hc_nz : ∀ b z, harm.carrier b a z ≠ 0 := by
      intro b z
      simp only [harm, carrierFn, dite_eq_left ha]
      exact norm_ne_zero_iff.mp
        ((materialIntegerPhase_unit row (live.phase b) (live.wavelength b) z).trans_ne one_ne_zero)
    have hread : G.reads harm a := by
      intro b z hz v₁ v₂
      have hsr := (signed_receiver_principal j site phase wave G a S₀.owner row S₀.orient S₀.room
        S₀.partInRoom hsrc).2 b z hz v₁ v₂
      have hmul : harm.carrier b a z * harm.principal b a v₁ v₂ z =
          observedIntegerCarrier (live.chart S₀.owner) (live.chart b) (live.chart S₀.owner).target
            (materialIntegerPhase row (live.phase S₀.owner) (live.wavelength S₀.owner)) z *
          observedIntegerPrincipal (live.chart S₀.owner) (live.chart b) (live.chart S₀.owner).target
            (integerReturnPrincipal j
              (quarticFoldedSourceRows j
                (U.carriers (live.phase S₀.owner) (live.wavelength S₀.owner))
                (V.carriers (live.phase S₀.owner) (live.wavelength S₀.owner))
                (Z.carriers (live.phase S₀.owner) (live.wavelength S₀.owner))
                (live.chart S₀.owner) (live.chart S₀.owner) row i
                (fun y ↦ G.partition (mixedGridCell G.labels a) ((live.chart S₀.owner).symm y))))
            v₁ v₂ z := by
        simp only [harm, principalFn, dite_eq_left ha]
        rw [← mul_assoc, mul_inv_cancel₀ (hc_nz b z), one_mul]
      rw [hmul]
      exact hsr
    let gain := site.amplitude ^ (-(3 : ℝ) * tau) * src.value site.amplitude site.δ tau i.val
    have hgain : 0 ≤ gain := mul_nonneg (Real.rpow_nonneg site.positive.le _)
      (src.value_nonneg site.positive.le hδpos.le tau i.val)
    have hspeed_le : (bids a ha : ℝ) * gain / (S₀.u : ℝ) ^ 2 ≤
        factor * speedRaw * site.δ ^ (-(3 / 2) : ℝ) := by
      calc
        _ = (bids a ha : ℝ) / (S₀.u : ℝ) ^ 2 * gain := by ring
        _ ≤ factor * (K_slow : ℝ) * site.δ ^ (-(3 / 2) : ℝ) * gain :=
          mul_le_mul_of_nonneg_right (hpay a ha) hgain
        _ = _ := by dsimp only [speedRaw, gain]; ring
    have hslow_up := S₀.slowEnvelope.increase hspeed_le
    have hnat_pos := slowPair_to_observed_native site S₀.owner S₀.posMode S₀.imagSmooth
      S₀.hu1 S₀.hclock S₀.hfreq S₀.openDomain S₀.modeSupp hwin hdom
      (mul_nonneg (mul_nonneg hfactor hspeedRaw0) (Real.rpow_nonneg hδpos.le _)) hslow_up
    have hnat : ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).realField (harm.packetValue b z a) ∧
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).imagField (harm.packetValue b z a) := by
      intro b z hz
      obtain ⟨hR, hI⟩ := hnat_pos b z hz
      have hpv : harm.packetValue b z a =
          if (site.chart b).symm z ∈ S₀.room then priceMov else 0 := by
        dsimp only [harm, S₀]
        rw [dite_eq_left ha]
      rw [hpv, hp_eq, hre_eq]
      refine ⟨hR, ?_⟩
      rw [him_eq]
      by_cases hpos : mixedGridLabel G.labels a = Finsupp.single S₀.key S₀.k
      · rw [ite_eq_left hpos]
        exact hI
      · rw [ite_eq_right hpos]
        exact hI.registered_neg (nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz)
    obtain ⟨err, hdef, herrJet⟩ := S₀.ownerStrainError
    have hready : harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a) := by
      intro b z hz
      refine ⟨(hnat b z hz).1, ?_⟩
      intro deg hdeg v₁ v₂
      have hw_ne : harm.wavelength a ≠ 0 := by
        simp only [harm, dite_eq_left ha]
        exact pow_ne_zero 2 S₀.u.property.ne'
      by_cases hmem : (site.chart b).symm z ∈ S₀.room
      · have hpe : harm.packetError b z deg a = priceErr := by
          dsimp only [harm, S₀]
          rw [dite_eq_left ha, ite_eq_left hmem]
        have hgerm_pos := owner_strain_pullback_to_modeGerm j site phase wave (i := i)
          S₀.owner row (fun y ↦ G.partition (mixedGridCell G.labels a) ((site.chart S₀.owner).symm y))
          S₀.posMode S₀.hd1 S₀.hdelta hw_ne S₀.openDomain S₀.targetSub hwin hdom
          err hdef herrJet b z hz hmem deg hdeg v₁ v₂
        rw [hpe]
        have hc_eq : harm.carrier b a = materialIntegerPhase row (live.phase b) (live.wavelength b) := by
          funext y
          dsimp only [harm, carrierFn, row, S₀]
          rw [dite_eq_left ha]
        have hpr_eq : harm.principal b a v₁ v₂ = fun y ↦
            (materialIntegerPhase row (live.phase b) (live.wavelength b) y)⁻¹ *
              (observedIntegerCarrier (live.chart S₀.owner) (live.chart b) (live.chart S₀.owner).target
                (materialIntegerPhase row (live.phase S₀.owner) (live.wavelength S₀.owner)) y *
              observedIntegerPrincipal (live.chart S₀.owner) (live.chart b) (live.chart S₀.owner).target
                (integerReturnPrincipal j
                  (quarticFoldedSourceRows j
                    (U.carriers (live.phase S₀.owner) (live.wavelength S₀.owner))
                    (V.carriers (live.phase S₀.owner) (live.wavelength S₀.owner))
                    (Z.carriers (live.phase S₀.owner) (live.wavelength S₀.owner))
                    (live.chart S₀.owner) (live.chart S₀.owner) row i
                    (fun t ↦ G.partition (mixedGridCell G.labels a) ((live.chart S₀.owner).symm t))))
                v₁ v₂ y) := by
          funext y
          dsimp only [harm, principalFn, carrierFn, row, S₀]
          rw [dite_eq_left ha, dite_eq_left ha]
        rw [hc_eq, hpr_eq]
        obtain ⟨g⟩ := hgerm_pos
        exact g.registered_change_imag (W := p a) (by rw [hp_eq, hre_eq])
          (mul_ne_zero site.scale.property.ne' site.slope_ne) hw_ne
      · have hpe : harm.packetError b z deg a = 0 := by
          dsimp only [harm, S₀]
          rw [dite_eq_left ha, ite_eq_right hmem]
        rw [hpe, zero_mul]
        let ob := site.chart b
        have hz_tgt : z ∈ ob.target :=
          nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz
        refine QuarticModeGerm.of_registered_real_error (p a) site.reference ob v₁ v₂ z deg
          site.σ site.δ (harm.wavelength a) 0 (harm.carrier b a) (harm.principal b a v₁ v₂)
          (mul_ne_zero site.scale.property.ne' site.slope_ne) hw_ne hz_tgt (fun y _ ↦ hc_nz b y) ?_
        let O := ob.target ∩ (ob.symm : X → M) ⁻¹' S₀.roomᶜ
        have opO : IsOpen O := ob.isOpen_inter_preimage_symm S₀.compactRoom.isClosed.isOpen_compl
        have hzO : z ∈ O := ⟨hz_tgt, hmem⟩
        have hzero : EqOn (fun y ↦
            deriv (fun t : ℝ ↦ quarticPacketComponent ob v₁ v₂
              (inducedMetric (I := IM) (fun x ↦ site.reference x + t • (p a).realField x)) y) 0 / site.σ -
            (harm.carrier b a y * harm.principal b a v₁ v₂ y).re) 0 O := by
          intro y hy
          have hout : ob.symm y ∉ tsupport (p a).realField := by
            rw [hp_eq, hre_eq]
            exact fun h ↦ hy.2 (S₀.modeSupp (Or.inl h))
          have hpart : G.partition (mixedGridCell G.labels a) (ob.symm y) = 0 := by
            by_contra hne
            exact hy.2 (S₀.partInRoom (subset_tsupport (G.partition (mixedGridCell G.labels a) : M → ℝ) hne))
          have hvan : deriv (fun t : ℝ ↦ quarticPacketComponent ob v₁ v₂
              (inducedMetric (I := IM) (fun x ↦ site.reference x + t • (p a).realField x)) y) 0 = 0 :=
            quarticMetricPath_off_support site.reference (p a).realField (ob.symm y) hout
              (inverseChartTangent ob y v₁) (inverseChartTangent ob y v₂)
          have hent : ∀ s t : X, G.entry a b y s t = 0 := fun s t ↦ by
            dsimp only [RegisteredGridSpectrum.entry, MixedPhysicalSite.withMaterialPhases]
            change G.partition (mixedGridCell G.labels a) (ob.symm y) * _ = 0
            rw [hpart, zero_mul]
          change deriv _ 0 / site.σ - (harm.carrier b a y * harm.principal b a v₁ v₂ y).re = 0
          rw [hvan, hread b y hy.1 v₁ v₂, hent v₁ v₂, hent v₂ v₁]
          simp
        have hreg0 : ContDiffWithinAt ℝ deg (0 : X → ℝ) O z := contDiffWithinAt_const
        refine ⟨⟨O, opO, hzO, hreg0.congr_of_mem (fun _ hy ↦ hzero hy) hzO, ?_⟩⟩
        rw [hzero.iteratedFDerivWithin (𝕜 := ℝ) deg hzO, iteratedFDerivWithin_zero]
        simp
    exact ⟨hread, hready, fun b z hz ↦ (hnat b z hz).2⟩
  -- All active slots use one bound from the same movement gate.
  have hbill : quarticModeBill live i.succ grade₀ harm single := by
    intro b z hz
    let x := (site.chart b).symm z
    let cells := Finset.univ.filter (fun c : Cut ↦
      (tsupport (G.partition c)).Nonempty ∧
      site.chart (G.origin c) x ∈ closedBall
        (nativeGridCenter (origin (G.origin c)) mesh (cellIdx c)) (materialGridRadius n mesh))
    let active := Finset.univ.filter (fun a : Fin G.count ↦
      ∃ ha : single a, x ∈ (solves a ha).room)
    have hcard : (active.card : ℝ) ≤ cntRate.value site.amplitude site.δ tau 0 := by
      have hsub : active.card ≤ ∑ c ∈ cells, 8 * (G.palette c).card := by
        refine G.harmonic_count active cells ?_ ?_
        · intro a ha
          exact (Finset.mem_filter.mp ha).2.choose
        · intro a ha
          obtain ⟨hsing, hmem⟩ := (Finset.mem_filter.mp ha).2
          have hnonempty : (tsupport (G.partition (mixedGridCell G.labels a))).Nonempty := by
            have hsel : mixedGridLabel G.labels a ∈ G.labels (mixedGridCell G.labels a) :=
              (mixedGridIndex G.labels a).2.property
            unfold RegisteredGridSpectrum.labels at hsel
            obtain ⟨_, _, _, w, hw, _⟩ := selectedReturnWordSet_spec hsel
            rw [sourceBody] at hw
            obtain ⟨pt, hpt, _⟩ := hw
            exact ⟨pt, hpt⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnonempty, (solves a hsing).roomInBall x hmem⟩
      have hcells := history_fine_return_cells site phase wave G cover rooms tau
        prices.primaryCount charged lossBound origin mesh cellIdx uniqueCell x
      exact (Nat.cast_le.mpr hsub).trans hcells.bound
    have hcnt_val : cntRate.value site.amplitude site.δ tau 0 =
        (cntRate.coefficient : ℝ) * site.amplitude ^ (-(cntRate.loss : ℝ) * tau) := by
      unfold ForcingSeedRate.value
      simp only [Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one]
    rw [hcnt_val] at hcard
    have hact_sub : active ⊆ Finset.univ.filter single := fun a ha ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.choose⟩
    have hsum_mov : (∑ a ∈ Finset.univ.filter single, harm.packetValue b z a) =
        (active.card : ℝ) * priceMov := by
      have heq : (∑ a ∈ Finset.univ.filter single, harm.packetValue b z a) =
          ∑ a ∈ active, priceMov := by
        symm
        calc
          ∑ a ∈ active, priceMov = ∑ a ∈ active, harm.packetValue b z a := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            obtain ⟨hsing, hmem⟩ := (Finset.mem_filter.mp ha).2
            dsimp only [harm]
            rw [dite_eq_left hsing, ite_eq_left hmem]
          _ = ∑ a ∈ Finset.univ.filter single, harm.packetValue b z a := by
            refine Finset.sum_subset hact_sub fun a ha hnot ↦ ?_
            have hsing : single a := (Finset.mem_filter.mp ha).2
            have hmem : x ∉ (solves a hsing).room := fun h ↦
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsing, h⟩)
            dsimp only [harm]
            rw [dite_eq_left hsing, ite_eq_right hmem]
      rw [heq, Finset.sum_const, nsmul_eq_mul]
    have hsum_err : ∀ deg, (∑ a ∈ Finset.univ.filter single, harm.packetError b z deg a) =
        (active.card : ℝ) * priceErr := by
      intro deg
      have heq : (∑ a ∈ Finset.univ.filter single, harm.packetError b z deg a) =
          ∑ a ∈ active, priceErr := by
        symm
        calc
          ∑ a ∈ active, priceErr = ∑ a ∈ active, harm.packetError b z deg a := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            obtain ⟨hsing, hmem⟩ := (Finset.mem_filter.mp ha).2
            dsimp only [harm]
            rw [dite_eq_left hsing, ite_eq_left hmem]
          _ = ∑ a ∈ Finset.univ.filter single, harm.packetError b z deg a := by
            refine Finset.sum_subset hact_sub fun a ha hnot ↦ ?_
            have hsing : single a := (Finset.mem_filter.mp ha).2
            have hmem : x ∉ (solves a hsing).room := fun h ↦
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsing, h⟩)
            dsimp only [harm]
            rw [dite_eq_left hsing, ite_eq_right hmem]
      rw [heq, Finset.sum_const, nsmul_eq_mul]
    let inv := nativeGridParameterLoss (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis r m₀ rates prices (nativeGridCountRate idx n)
    let Ktot := feedbackLossTotal Finset.univ inv
    have hK0 : 0 ≤ Ktot := feedbackLossTotal_nonneg _ _
    have hLsum_le : ((cntRate.loss : ℝ) + (src.loss : ℝ)) ≤ Ktot := by
      apply le_trans _ (feedbackLossTotal_term Finset.univ inv (Finset.mem_univ i))
      dsimp only [inv, nativeGridParameterLoss]
      have hcl : (cntRate.loss : ℝ) = (prices.primaryCount.loss : ℝ) := by
        change ((0 + prices.primaryCount.loss : ℝ≥0) : ℝ) = _
        rw [zero_add]
      have hsl : (src.loss : ℝ) = ((book.1 i).loss : ℝ) := rfl
      have h1le : (1 : ℝ) ≤ ((i.val + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i.val + 2 by omega)
      rw [hcl, hsl]
      nlinarith only [h1le, prices.primaryCount.loss.property]
    have hLfee : ((cntRate.loss : ℝ) + (src.loss : ℝ)) * tau ≤ blockExponent r / 160 :=
      (mul_le_mul_of_nonneg_right hLsum_le hτ0).trans
        (physicalSamplingParameters_stage_total_fee n r Ktot hK0)
    have hmargin := harmonic_movement_exponent_margin par hLfee (le_rfl : (3 : ℝ) ≤ 3)
    have hmovGate' : (factor * (cntRate.coefficient : ℝ) *
        (harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)) *
        (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1 := hmovGate
    have herrGate' : ((cntRate.coefficient : ℝ) *
        forcingTransitionPrice (site.transition grade₀) grade₀ * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * tau) ≤ 1 := herrGate
    constructor
    · rw [hsum_mov]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hpm0)
        (pow_nonneg (Real.sqrt_nonneg _) _)).trans ?_
      have hδpow : site.δ ^ (-3 * (i.val : ℝ) / 2) *
          (factor * site.δ ^ (-(3 / 2) : ℝ)) ≤ factor * site.δ ^ (-3 * (i.succ.val : ℝ) / 2) := by
        calc
          _ = factor * (site.δ ^ (-3 * (i.val : ℝ) / 2) * site.δ ^ (-(3 / 2) : ℝ)) := by ring
          _ = _ := by
            rw [← Real.rpow_add hδpos]
            simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
            congr 2
            ring
      have hstep := movement_bill_from_width (i := i)
        site.positive site.small hδpos hfactor hδpow
        (NNReal.coe_nonneg cntRate.coefficient) hCmov0
        (NNReal.coe_nonneg src.coefficient) hmargin hmovGate'
      refine le_trans (le_of_eq ?_) hstep
      dsimp only [live, MixedPhysicalSite.withMaterialPhases, priceMov, speedRaw, ForcingSeedRate.value, tau]
      ring
    · intro deg _
      rw [hsum_err deg]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hpe0)
        (pow_nonneg (Real.sqrt_nonneg _) _)).trans ?_
      exact single_letter_error_bill_of_margin (i := i) site.positive site.small
        (NNReal.coe_nonneg cntRate.coefficient) hCtr0 (NNReal.coe_nonneg C_err) herrGate'
  -- 3. `rooms` & 5. `localSupp`
  have hrooms : ∃ W : Cut → Set M, (∀ c, IsClosed (W c)) ∧
      (∀ c, tsupport (G.partition c) ⊆ W c) ∧
      ∀ a, single a → tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ W (mixedGridCell G.labels a) := by
    obtain ⟨W, hWcl, hWpart, _, hWmodes, _⟩ :=
      G.exists_harmonic_rooms (fun a ha ↦ (solves a ha).room) (fun a ha ↦ (solves a ha).compactRoom)
    refine ⟨W, hWcl, hWpart, hWmodes p ?_⟩
    intro a ha
    rw [show p a = (solves a ha).orientedMode from dite_eq_left ha]
    exact (solves a ha).orientedMode_fields.2.2.2
  have hloc : (∀ a (ha : single a), (solves a ha).room ⊆ closure (localSourceSet site phase wave G a)) →
      ∀ a, single a →
        tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
          closure (localSourceSet site phase wave G a) := by
    intro hsub a ha
    rw [show p a = (solves a ha).orientedMode from dite_eq_left ha]
    exact (solves a ha).orientedMode_fields.2.2.2.trans (hsub a ha)
  exact ⟨harm, p, fun a ha ↦ dite_eq_left ha,
    fun a ha ↦ ⟨(hsingle_and_imag a ha).1, (hsingle_and_imag a ha).2.1⟩,
    hbill, hrooms, fun a ha ↦ (hsingle_and_imag a ha).2.2, hloc⟩

omit [BoundarylessManifold IM M] in
/-- **REGIME B MAIN CONSUMER 1: Unscaled Complete Single-Letter Package for `history_complete_split` (`i : Fin 3`)**.
Even when `slowEnvelope` has the raw unscaled `1 / (u : ℝ)^2` factor (`UnscaledDrivenOwnerSolve`),
`(u : ℝ)^(-2) ≤ 2 * site.δ⁻¹ ≤ 2 * site.δ^(-3/2)` still satisfies `quarticModeBill` at ALL stages
`i = 0, 1, 2` with ZERO extra loss in `h` or `δ`! -/
theorem unscaled_driven_harmonic_complete_split_package
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave G cover)
    (origin : idx → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (uniqueCell : Injective (fun c ↦ (G.origin c, cellIdx c)))
    (sourceBody : ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c))
    (charged : cover.countRate ≤
      (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.coefficient)
    (lossBound :
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      (cover.loss : ℝ) ≤
        ((cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.loss : ℝ) *
          (par.β + par.η))
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hmovGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let rates := fun t : Fin 3 ↦ (rawRates t).buffered
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
        j dual basis m₀ depth rates prices (nativeGridCountRate idx n)
      let src := (book.1 i).positiveRate
      let cntRate := historyFineCellRate idx n prices.primaryCount
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      (2 * (cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herrGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      let cntRate := historyFineCellRate idx n prices.primaryCount
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      ((cntRate.coefficient : ℝ) * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (par.β + par.η)) ≤ 1)
    (solves : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      UnscaledDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx freq K_slow C_err γ_err a) :
    let live := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depth i
    let single := fun a : Fin G.count ↦ (mixedGridLabel G.labels a).support.card ≤ 1
    ∃ (harm : QuarticComponentData n idx G.count) (p : Fin G.count → QuarticModeField n M),
      (∀ a (ha : single a), p a = (solves a ha).orientedMode) ∧
      (∀ a, single a →
        G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a)) ∧
      quarticModeBill live i.succ grade₀ harm single ∧
      (∃ W : Cut → Set M, (∀ c, IsClosed (W c)) ∧ (∀ c, tsupport (G.partition c) ⊆ W c) ∧
        ∀ a, single a → tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ W (mixedGridCell G.labels a)) ∧
      (∀ a, single a → ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).imagField (harm.packetValue b z a)) ∧
      ((∀ a (ha : single a), (solves a ha).room ⊆ closure (localSourceSet site phase wave G a)) →
        ∀ a, single a →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
            closure (localSourceSet site phase wave G a)) := by
  refine priced_owner_package (q := q) j dual basis site phase wave G r m₀ rawRates cost
    cover rooms origin mesh cellIdx uniqueCell sourceBody charged lossBound freq K_slow C_err γ_err
    2 (by norm_num) hmovGate herrGate (fun _ _ ↦ K_slow) solves ?_
  intro a ha
  have hd : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hs : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  exact quadratic_clock_fee hd hs (solves a ha).u.property (solves a ha).hclock
    (NNReal.coe_nonneg K_slow)

omit [BoundarylessManifold IM M] in
theorem cubic_driven_harmonic_complete_split_package
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave G cover)
    (origin : idx → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (uniqueCell : Injective (fun c ↦ (G.origin c, cellIdx c)))
    (sourceBody : ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c))
    (charged : cover.countRate ≤
      (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.coefficient)
    (lossBound :
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      (cover.loss : ℝ) ≤
        ((cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.loss : ℝ) *
          (par.β + par.η))
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hmovGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let rates := fun t : Fin 3 ↦ (rawRates t).buffered
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
        j dual basis m₀ depth rates prices (nativeGridCountRate idx n)
      let src := (book.1 i).positiveRate
      let cntRate := historyFineCellRate idx n prices.primaryCount
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      (3 * (cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herrGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      let cntRate := historyFineCellRate idx n prices.primaryCount
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      ((cntRate.coefficient : ℝ) * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (par.β + par.η)) ≤ 1)
    (solves : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      CubicDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx freq K_slow C_err γ_err a) :
    let live := site.withMaterialPhases phase wave
    let depth := nativeGridFeedbackDepth n r
    let grade₀ := quarticFeedbackBase m₀ depth i
    let single := fun a : Fin G.count ↦ (mixedGridLabel G.labels a).support.card ≤ 1
    ∃ (harm : QuarticComponentData n idx G.count) (p : Fin G.count → QuarticModeField n M),
      (∀ a (ha : single a), p a = (solves a ha).base.orientedMode) ∧
      (∀ a, single a →
        G.reads harm a ∧ harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a)) ∧
      quarticModeBill live i.succ grade₀ harm single ∧
      (∃ W : Cut → Set M, (∀ c, IsClosed (W c)) ∧ (∀ c, tsupport (G.partition c) ⊆ W c) ∧
        ∀ a, single a → tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ W (mixedGridCell G.labels a)) ∧
      (∀ a, single a → ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).imagField (harm.packetValue b z a)) ∧
      ((∀ a (ha : single a), (solves a ha).base.room ⊆ closure (localSourceSet site phase wave G a)) →
        ∀ a, single a →
          tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
            closure (localSourceSet site phase wave G a)) := by
  refine priced_owner_package (q := q) j dual basis site phase wave G r m₀ rawRates cost
    cover rooms origin mesh cellIdx uniqueCell sourceBody charged lossBound freq K_slow C_err γ_err
    3 (by norm_num) hmovGate herrGate (fun a ha ↦ (solves a ha).slotPrice)
    (fun a ha ↦ (solves a ha).base) ?_
  intro a ha
  have hd : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  exact cubic_quoted_velocity hd (solves a ha).base.u.property (solves a ha).base.hclock
    (NNReal.coe_nonneg K_slow) (solves a ha).paid

omit [CompactSpace M] [BoundarylessManifold IM M] [DecidableEq Cut] in
private theorem priced_history_receipts
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {t : Fin 2}
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j dual basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut)
    (harm : QuarticComponentData n idx G.count) (p : Fin G.count → QuarticModeField n M)
    (same : A.spectrum = G)
    (retained : ∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
      ∃ b : Fin G.count, mixedGridCell A.spectrum.labels a = mixedGridCell G.labels b ∧
        mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels b ∧
        A.modes a = p b ∧ A.data.wavelength a = harm.wavelength b)
    (origin : idx → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (bids : ∀ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 → ℝ≥0)
    (solves : ∀ (b : Fin G.count) (hb : (mixedGridLabel G.labels b).support.card ≤ 1),
      UnscaledDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx freq (bids b hb) C_err γ_err b)
    (hpay : ∀ (b : Fin G.count) (hb : (mixedGridLabel G.labels b).support.card ≤ 1),
      (bids b hb : ℝ) * ((solves b hb).u : ℝ) ≤ (K_slow : ℝ))
    (hp : ∀ b (hb : (mixedGridLabel G.labels b).support.card ≤ 1), p b = (solves b hb).orientedMode) :
    HistoryHarmonicReceipts j dual basis site phase wave r m₀ rawRates cost A
      origin mesh cellIdx (prestateHarmonicFixed n r m₀ t freq K_slow) prestateDrivenGrowth := by
  intro a ha
  dsimp only
  obtain ⟨b, hcell, hlab, hmode, _⟩ := retained a ha
  have hb : (mixedGridLabel G.labels b).support.card ≤ 1 := hlab ▸ ha
  let S₀ := solves b hb
  have horig : A.spectrum.origin (mixedGridCell A.spectrum.labels a) = G.origin (mixedGridCell G.labels b) := by
    have hO := congrArg (fun H : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut ↦ H.origin) same
    exact (congrFun hO (mixedGridCell A.spectrum.labels a)).trans (congrArg G.origin hcell)
  let depth := nativeGridFeedbackDepth n r
  let grade₀ := quarticFeedbackBase m₀ depth t.castSucc
  let rates := fun l : Fin 3 ↦ (rawRates l).buffered
  let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
  let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
  let par := pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas win r m₀ rawRates cost
  let tau := par.β + par.η
  let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
    j dual basis m₀ depth rates prices (nativeGridCountRate idx n)
  let src := (book.1 t.castSucc).positiveRate
  let speedRaw : ℝ := (bids b hb : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
    src.value site.amplitude site.δ tau t.val)
  let speed : ℝ := speedRaw / (S₀.u : ℝ) ^ 2
  let fee : ℝ := (harmonicVelocityFactor grade₀ freq : ℝ) * speed
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hspeedRaw0 : 0 ≤ speedRaw :=
    mul_nonneg (NNReal.coe_nonneg (bids b hb)) (mul_nonneg (Real.rpow_nonneg site.positive.le _)
      (src.value_nonneg site.positive.le hδpos.le tau t.val))
  have hspeed0 : 0 ≤ speed := div_nonneg hspeedRaw0 (sq_nonneg _)
  have hre_eq : A.output.weight.realField a = S₀.posMode.realField := by
    change (A.modes a).realField = _
    rw [hmode, hp b hb]
    exact S₀.orientedMode_fields.1
  have him_eq : A.output.weight.imagField a =
      if mixedGridLabel G.labels b = Finsupp.single S₀.key S₀.k
        then S₀.posMode.imagField else -S₀.posMode.imagField := by
    change (A.modes a).imagField = _
    rw [hmode, hp b hb]
    exact S₀.orientedMode_fields.2.1
  have hAlab : A.output.label a = mixedGridLabel G.labels b := hlab
  have hvel := slowPair_to_historyModeVelocity_jets site phase wave S₀.owner (grade := grade₀)
    S₀.key S₀.k S₀.hk_pos (mixedGridLabel G.labels b) S₀.orient S₀.u S₀.hu1 S₀.center S₀.ξ S₀.hfreq
    S₀.openDomain S₀.targetSub (by rw [S₀.hwave]; exact S₀.hpulse) S₀.affinePhase S₀.posMode
    hspeed0 S₀.slowEnvelope A.output.weight A.output.label a hAlab hre_eq him_eq
  have hre_sub : ForcingJet (grade₀ + 2) S₀.u S₀.domain S₀.sample
      (fun x ↦ (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A.output.weight A.output.label
          ((site.withMaterialPhases phase wave).phase S₀.owner)
          ((site.withMaterialPhases phase wave).wavelength S₀.owner))
        (site.chart S₀.owner) x (some a)).1) fee := by
    simpa only [div_self S₀.u.property.ne', max_self, one_pow, one_mul] using
      hvel.1.change_width (v := S₀.u) le_rfl Subset.rfl S₀.sampleSub
  have him_sub : ForcingJet (grade₀ + 2) S₀.u S₀.domain S₀.sample
      (fun x ↦ (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A.output.weight A.output.label
          ((site.withMaterialPhases phase wave).phase S₀.owner)
          ((site.withMaterialPhases phase wave).wavelength S₀.owner))
        (site.chart S₀.owner) x (some a)).2) fee := by
    simpa only [div_self S₀.u.property.ne', max_self, one_pow, one_mul] using
      hvel.2.change_width (v := S₀.u) le_rfl Subset.rfl S₀.sampleSub
  have hsuppA : tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ S₀.room := by
    rw [hmode, hp b hb]
    exact S₀.orientedMode_fields.2.2.2
  have hcube : (S₀.u : ℝ) ^ 3 * fee ≤
      src.value site.amplitude site.δ tau t.val *
        site.amplitude ^ (-(prestateDrivenGrowth : ℝ) * tau) *
        (prestateHarmonicFixed n r m₀ t freq K_slow : ℝ) := by
    have h3 : (prestateDrivenGrowth : ℝ) = 3 := rfl
    rw [h3]
    have hgain : 0 ≤ site.amplitude ^ (-(3 : ℝ) * tau) *
        src.value site.amplitude site.δ tau t.val :=
      mul_nonneg (Real.rpow_nonneg site.positive.le _)
        (src.value_nonneg site.positive.le hδpos.le tau t.val)
    refine le_trans (charged_history_invoice S₀.u.property (hpay b hb) hgain
      (NNReal.coe_nonneg (harmonicVelocityFactor grade₀ freq))) (le_of_eq ?_)
    dsimp only [prestateHarmonicFixed, grade₀, depth]
    push_cast
    ring
  refine ⟨S₀.owner, S₀.domain, S₀.sample, S₀.u, fee,
    S₀.openDomain, S₀.sampleSub, S₀.targetSub,
    (Set.image_mono S₀.sampleSub).trans S₀.domainInWindow, ?_, hsuppA.trans S₀.roomInSample,
    S₀.hclock, hre_sub, him_sub, hcube⟩
  intro y hy
  rw [horig, hcell]
  exact S₀.roomInBall y (hsuppA hy)

omit [CompactSpace M] [BoundarylessManifold IM M] [DecidableEq Cut] in
/-- **REGIME B MAIN CONSUMER 2: Unscaled `HistoryHarmonicReceipts` Producer (`t : Fin 2`)**.
Uses the exact cancellation `(u : ℝ)^3 * (fee / (u : ℝ)^2) = (u : ℝ) * fee ≤ 1 * fee`!
Therefore, EVEN for raw unscaled folded sources (`UnscaledDrivenOwnerSolve`), it produces
`HistoryHarmonicReceipts ... (prestateHarmonicFixed n r m₀ t freq K_slow) prestateDrivenGrowth`
with the **EXACT SAME** concrete `(fixed_t, 3)` — plugging directly into BOTH
`Neon2UnifiedBudget.exists_unified_fourth_budget_cap` AND
`Neon2TwoTierUnifiedBudget.twoTier_zeroMean_stage1_unpadded_velocity`! -/
theorem unscaled_driven_harmonic_receipts
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {t : Fin 2}
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j dual basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut)
    (harm : QuarticComponentData n idx G.count) (p : Fin G.count → QuarticModeField n M)
    (same : A.spectrum = G)
    (retained : ∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
      ∃ b : Fin G.count, mixedGridCell A.spectrum.labels a = mixedGridCell G.labels b ∧
        mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels b ∧
        A.modes a = p b ∧ A.data.wavelength a = harm.wavelength b)
    (origin : idx → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (solves : ∀ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 →
      UnscaledDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx freq K_slow C_err γ_err b)
    (hp : ∀ b (hb : (mixedGridLabel G.labels b).support.card ≤ 1), p b = (solves b hb).orientedMode) :
    HistoryHarmonicReceipts j dual basis site phase wave r m₀ rawRates cost A
      origin mesh cellIdx (prestateHarmonicFixed n r m₀ t freq K_slow) prestateDrivenGrowth := by
  refine priced_history_receipts (q := q) j dual basis site phase wave r m₀ rawRates cost A G
    harm p same retained origin mesh cellIdx freq K_slow C_err γ_err
    (fun _ _ ↦ K_slow) solves ?_ hp
  intro b hb
  exact (mul_le_mul_of_nonneg_left (solves b hb).hu1 (NNReal.coe_nonneg K_slow)).trans
    (mul_one (K_slow : ℝ)).le

omit [CompactSpace M] [BoundarylessManifold IM M] [DecidableEq Cut] in
theorem cubic_driven_harmonic_receipts
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {t : Fin 2}
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j dual basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut)
    (harm : QuarticComponentData n idx G.count) (p : Fin G.count → QuarticModeField n M)
    (same : A.spectrum = G)
    (retained : ∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
      ∃ b : Fin G.count, mixedGridCell A.spectrum.labels a = mixedGridCell G.labels b ∧
        mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels b ∧
        A.modes a = p b ∧ A.data.wavelength a = harm.wavelength b)
    (origin : idx → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (solves : ∀ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 →
      CubicDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx freq K_slow C_err γ_err b)
    (hp : ∀ b (hb : (mixedGridLabel G.labels b).support.card ≤ 1), p b = (solves b hb).base.orientedMode) :
    HistoryHarmonicReceipts j dual basis site phase wave r m₀ rawRates cost A
      origin mesh cellIdx (prestateHarmonicFixed n r m₀ t freq K_slow) prestateDrivenGrowth := by
  refine priced_history_receipts (q := q) j dual basis site phase wave r m₀ rawRates cost A G
    harm p same retained origin mesh cellIdx freq K_slow C_err γ_err
    (fun b hb ↦ (solves b hb).slotPrice) (fun b hb ↦ (solves b hb).base)
    (fun b hb ↦ (solves b hb).paid.le) hp

end DownstreamConsumers

#print axioms forcedNormalLiftPrice
#print axioms forcedNormalLiftPrice_nonneg
#print axioms prestateTotalDrivenSlowPrice
#print axioms slowPair_add
#print axioms slowPair_finset_sum
#print axioms unscaled_movement_bill_of_margin
#print axioms terminal_late_exponent_beats_error_bill
#print axioms registeredSlotRepresentatives_congr_carrier
#print axioms forced_normal_zero_covector_slowPair
#print axioms forced_normal_zero_covector_slowPair_scaled
#print axioms homogeneous_edge_slowPair_of_arbitrary_bill
#print axioms driven_terminal_sum_slowPair_scaled
#print axioms driven_terminal_sum_slowPair_unscaled
#print axioms owner_retuned_strain_stage
#print axioms delayed_terminal_last_remainder_jet
#print axioms delayed_placement_to_ownerStrainError_stage
#print axioms driven_slot_to_singleLetterOwnerSolve
#print axioms unscaled_driven_slot_to_ownerSolve
#print axioms unscaled_driven_harmonic_complete_split_package
#print axioms unscaled_driven_harmonic_receipts

end CriticalEmbedding.Feedback.Neon2DrivenHarmonicSolve
end


noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2OccupiedNonzero

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Feedback.Neon2SplitFourthTensor
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2UnifiedBudget
open CriticalEmbedding.Feedback.Neon2TwoScaleCrossResponse
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

open CriticalEmbedding.Feedback.Neon2UnifiedFourthClosure
open CriticalEmbedding.Feedback.Neon2SingleLetterHarmonic

private lemma retained_count_bound
    {«ι» M : Type*} {S : Type} {n q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (K : NativeGridSeedCosts) :
    let depthₛ := nativeGridFeedbackDepth n r
    let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
    let prices := K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let par := pricedGridParameters (κ := Reg) (q := q) j β basis atlas win r m₀ rawRates K
    let cntRate := historyFineCellRate «ι» n prices.primaryCount
    (cntRate.loss : ℝ) * (par.β + par.η) ≤ blockExponent r / 160 := by
  intro depthₛ ratesₛ prices par cntRate
  let inv := nativeGridParameterLoss (κ := Reg) («ι» := «ι») (q := q) (M := M)
    j β basis r m₀ ratesₛ prices (nativeGridCountRate «ι» n)
  let Ktot := feedbackLossTotal Finset.univ inv
  have hK0 : 0 ≤ Ktot := feedbackLossTotal_nonneg _ _
  have hτ0 : 0 ≤ par.β + par.η := add_nonneg par.beta_pos.le par.eta_pos.le
  have hle : (cntRate.loss : ℝ) ≤ Ktot := by
    apply le_trans _ (feedbackLossTotal_term Finset.univ inv (Finset.mem_univ (0 : Fin 3)))
    dsimp only [inv, nativeGridParameterLoss]
    have hcl : (cntRate.loss : ℝ) = (prices.primaryCount.loss : ℝ) := by
      change ((0 + prices.primaryCount.loss : ℝ≥0) : ℝ) = _
      rw [zero_add]
    rw [hcl]
    have hpc0 : (0 : ℝ) ≤ (prices.primaryCount.loss : ℝ) := prices.primaryCount.loss.property
    have hsrc0 : (0 : ℝ) ≤ (((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j β basis m₀ depthₛ ratesₛ prices (nativeGridCountRate «ι» n)).1 0).loss : ℝ) :=
      ((prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j β basis m₀ depthₛ ratesₛ prices (nativeGridCountRate «ι» n)).1 0).loss.property
    have one : (1 : ℝ) ≤ (((0 : Fin 3).val + 2 : ℕ) : ℝ) := by norm_num
    exact (le_mul_of_one_le_left hpc0 one).trans (le_add_of_nonneg_right hsrc0)
  exact (mul_le_mul_of_nonneg_right hle hτ0).trans
    (physicalSamplingParameters_stage_total_fee n r Ktot hK0)

/-- All three movement gates are paid directly, at the unchanged sampling. -/
theorem exists_driven_twoTier_entry_limit
    {«ι» M : Type*} {S : Type} {n q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
    (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
    (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (cost₁ : NativeGridSeedCosts) (C_P C_M E₀ freq K_slow C_err : ℝ≥0)
    (γ_err : ℝ) (hγ : 2 ≤ γ_err) (fraction : Pos) :
    let depthₛ := nativeGridFeedbackDepth n r
    let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let pricesOf := fun K : NativeGridSeedCosts =>
      K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
    let fixed₀ := prestateHarmonicFixed n r m₀ 0 freq K_slow
    let fixed₁ := prestateHarmonicFixed n r m₀ 1 freq K_slow
    let singleCount₀ := historyFineCellRate «ι» n (pricesOf cost₁).primaryCount
    let src₀ := ((bookOf cost₁).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀ prestateDrivenGrowth
    let extra₀ := (pricesOf cost₁).chart 0 * (singleCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let singleCount₁ := historyFineCellRate «ι» n (pricesOf middle₁).primaryCount
    let src₁ := ((bookOf middle₁).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁ prestateDrivenGrowth
    let extra₁ := (pricesOf middle₁).chart 1 * (singleCount₁.times rate₁).coefficient
    let K₁p := twoTierCost₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let mid₁p := twoTierMiddle₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let K₂f := twoTierCost₂Final (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let fullLim : Pos := (exists_twoTier_full_entry_limit (q := q) j β basis atlas win r m₀ rawRates
      kernels cost₁ extra₀ extra₁ C_P fraction C_M E₀).choose
    let transAt := fun i : Fin 3 =>
      atlas.integerPacketTransitionCost win.window win.closed win.inside (quarticFeedbackBase m₀ depthₛ i)
    let cntRate := historyFineCellRate «ι» n (pricesOf cost₁).primaryCount
    ∃ limit : Pos,
      (limit : ℝ) ≤ (fullLim : ℝ) ∧
      (limit : ℝ) ≤ 1 ∧
      (∀ h : ℝ, 0 < h → h ≤ (limit : ℝ) →
        -- Stage 0 (`K₁p`) factor-3 movement & error gates
        (3 * (cntRate.coefficient : ℝ) *
          (harmonicObservedMovementFactor (quarticFeedbackBase m₀ depthₛ 0) (transAt 0) freq * (K_slow : ℝ)) *
          (((bookOf K₁p).1 0).positiveRate.coefficient : ℝ)) * h ^ (1 / 80 : ℝ) ≤ 1 ∧
        ((cntRate.coefficient : ℝ) *
          forcingTransitionPrice (transAt 0) (quarticFeedbackBase m₀ depthₛ 0) * (C_err : ℝ)) *
          h ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1 ∧
        -- Stage 1 (`mid₁p`) factor-3 movement & error gates
        (3 * (cntRate.coefficient : ℝ) *
          (harmonicObservedMovementFactor (quarticFeedbackBase m₀ depthₛ 1) (transAt 1) freq * (K_slow : ℝ)) *
          (((bookOf mid₁p).1 1).positiveRate.coefficient : ℝ)) * h ^ (1 / 80 : ℝ) ≤ 1 ∧
        ((cntRate.coefficient : ℝ) *
          forcingTransitionPrice (transAt 1) (quarticFeedbackBase m₀ depthₛ 1) * (C_err : ℝ)) *
          h ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1 ∧
        -- Stage 2 (`K₂f`) factor-3 movement & error gates
        (3 * (cntRate.coefficient : ℝ) *
          (harmonicObservedMovementFactor (quarticFeedbackBase m₀ depthₛ 2) (transAt 2) freq * (K_slow : ℝ)) *
          (((bookOf K₂f).1 2).positiveRate.coefficient : ℝ)) * h ^ (1 / 80 : ℝ) ≤ 1 ∧
        ((cntRate.coefficient : ℝ) *
          forcingTransitionPrice (transAt 2) (quarticFeedbackBase m₀ depthₛ 2) * (C_err : ℝ)) *
          h ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1) := by
  intro depthₛ ratesₛ cutsₛ pricesOf bookOf fixed₀ fixed₁ singleCount₀ src₀ rate₀ extra₀
    middle₁ singleCount₁ src₁ rate₁ extra₁ K₁p mid₁p K₂f samp fullLim transAt cntRate
  let M₀ : ℝ := 3 * (cntRate.coefficient : ℝ) *
    (harmonicObservedMovementFactor (quarticFeedbackBase m₀ depthₛ 0) (transAt 0) freq * (K_slow : ℝ)) *
    (((bookOf K₁p).1 0).positiveRate.coefficient : ℝ)
  let M₁ : ℝ := 3 * (cntRate.coefficient : ℝ) *
    (harmonicObservedMovementFactor (quarticFeedbackBase m₀ depthₛ 1) (transAt 1) freq * (K_slow : ℝ)) *
    (((bookOf mid₁p).1 1).positiveRate.coefficient : ℝ)
  let M₂ : ℝ := 3 * (cntRate.coefficient : ℝ) *
    (harmonicObservedMovementFactor (quarticFeedbackBase m₀ depthₛ 2) (transAt 2) freq * (K_slow : ℝ)) *
    (((bookOf K₂f).1 2).positiveRate.coefficient : ℝ)
  let E₀' : ℝ := (cntRate.coefficient : ℝ) *
    forcingTransitionPrice (transAt 0) (quarticFeedbackBase m₀ depthₛ 0) * (C_err : ℝ)
  let E₁' : ℝ := (cntRate.coefficient : ℝ) *
    forcingTransitionPrice (transAt 1) (quarticFeedbackBase m₀ depthₛ 1) * (C_err : ℝ)
  let E₂' : ℝ := (cntRate.coefficient : ℝ) *
    forcingTransitionPrice (transAt 2) (quarticFeedbackBase m₀ depthₛ 2) * (C_err : ℝ)
  let B_mov : ℝ := max 1 (max M₀ (max M₁ M₂))
  let B_err : ℝ := max 1 (max E₀' (max E₁' E₂'))
  have hBmov : 0 < B_mov := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBerr : 0 < B_err := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let capMov : ℝ := (1 / B_mov) ^ (80 : ℝ)
  let capErr : ℝ := (1 / B_err) ^ (2 : ℝ)
  have hcapMov : 0 < capMov := Real.rpow_pos_of_pos (div_pos one_pos hBmov) _
  have hcapErr : 0 < capErr := Real.rpow_pos_of_pos (div_pos one_pos hBerr) _
  let lim : Pos := ⟨min (min (fullLim : ℝ) 1) (min capMov capErr),
    lt_min (lt_min fullLim.property one_pos) (lt_min hcapMov hcapErr)⟩
  have hleFull : (lim : ℝ) ≤ (fullLim : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
  have hle1 : (lim : ℝ) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hleMov : (lim : ℝ) ≤ capMov := (min_le_right _ _).trans (min_le_left _ _)
  have hleErr : (lim : ℝ) ≤ capErr := (min_le_right _ _).trans (min_le_right _ _)
  have hcntτ : (cntRate.loss : ℝ) * (samp.β + samp.η) ≤ blockExponent r / 160 :=
    retained_count_bound (q := q) j β basis atlas win r m₀ rawRates
      (twoTierCost₂ (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P)
  have hhalf_le : (1 / 2 : ℝ) ≤ γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η) := by
    have he := blockExponent_le r
    linarith only [he,hγ,hcntτ]
  refine ⟨lim, hleFull, hle1, fun h hp hle => ?_⟩
  have hh1 : h ≤ 1 := hle.trans hle1
  have hpowMov : h ^ (1 / 80 : ℝ) ≤ 1 / B_mov := by
    have hb := Real.rpow_le_rpow hp.le (hle.trans hleMov) (by norm_num : (0 : ℝ) ≤ 1 / 80)
    dsimp only [capMov] at hb
    rw [← Real.rpow_mul (div_pos one_pos hBmov).le,
      show (80 : ℝ) * (1 / 80 : ℝ) = 1 by norm_num, Real.rpow_one] at hb
    exact hb
  have hpowErr : h ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1 / B_err := by
    have h1 : h ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ h ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hp hh1 hhalf_le
    have hb := Real.rpow_le_rpow hp.le (hle.trans hleErr) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    dsimp only [capErr] at hb
    rw [← Real.rpow_mul (div_pos one_pos hBerr).le,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hb
    exact h1.trans hb
  have mkMov (M_val : ℝ) (hMle : M_val ≤ B_mov) : M_val * h ^ (1 / 80 : ℝ) ≤ 1 := by
    calc
      M_val * h ^ (1 / 80 : ℝ) ≤ B_mov * h ^ (1 / 80 : ℝ) :=
        mul_le_mul_of_nonneg_right hMle (Real.rpow_nonneg hp.le _)
      _ ≤ B_mov * (1 / B_mov) := mul_le_mul_of_nonneg_left hpowMov hBmov.le
      _ = 1 := by field_simp [hBmov.ne']
  have mkErr (E_val : ℝ) (hEle : E_val ≤ B_err) :
      E_val * h ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) ≤ 1 := by
    calc
      E_val * h ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η))
          ≤ B_err * h ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (samp.β + samp.η)) :=
        mul_le_mul_of_nonneg_right hEle (Real.rpow_nonneg hp.le _)
      _ ≤ B_err * (1 / B_err) := mul_le_mul_of_nonneg_left hpowErr hBerr.le
      _ = 1 := by field_simp [hBerr.ne']
  exact ⟨mkMov M₀ ((le_max_left _ _).trans (le_max_right _ _)),
    mkErr E₀' ((le_max_left _ _).trans (le_max_right _ _)),
    mkMov M₁ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
    mkErr E₁' (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
    mkMov M₂ (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
    mkErr E₂' (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩

#print axioms exists_driven_twoTier_entry_limit

end CriticalEmbedding.Feedback.Neon2OccupiedNonzero
end


noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical

namespace CriticalEmbedding.Feedback.Neon2DrivenHarmonicSolve

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Feedback.Neon2UnifiedBudget
open CriticalEmbedding.Feedback.Neon2SingleLetterHarmonic
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook
open CriticalEmbedding.SignedPencils.P04
open GlobalEmbedding.Paper.SymmetricSquareNorms

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ ⊕ ℕ)
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 1650000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
variable {n q : ℕ} {idx M Cut : Type*} [Fintype idx] [DecidableEq idx] [Fintype Cut] [DecidableEq Cut]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "X" => CriticalEmbedding.E n

/-- A second quote on each actual representative at its original positive clock.
The two signs are not priced by a second selection. -/
def OccupiedHigher
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X)}
    {basis : Module.Basis (Fin n) ℝ X}
    {site : MixedPhysicalSite Key idx n M} {phase : Key → M → ℝ} {wave : Key → ℝ}
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    {G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut}
    {r m₀ : ℕ} {rawRates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {origin : idx → X} {mesh : Pos} {cellIdx : Cut → Fin n → ℤ}
    {freq K_slow C_err : ℝ≥0} {γ_err : ℝ}
    (solves : ∀ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 →
      CubicDrivenOwnerSolve (q:=q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx freq K_slow C_err γ_err b)
    (H:ℕ) (v:Pos) (τ:ℝ) (rate : ℕ→ForcingSeedRate) : Prop :=
  ∀ N ≤ H, ∀ b hb, let S₀ := (solves b hb).base;
    ∃ speed:ℝ, 0≤speed ∧ SlowPair (N+2) S₀.u S₀.center S₀.ξ S₀.domain
      (S₀.posMode.realField ∘ ((site.chart S₀.owner).symm:X→M))
      (S₀.posMode.imagField ∘ ((site.chart S₀.owner).symm:X→M)) speed ∧
      (rate N).Pays site.amplitude site.δ τ (i.val+1)
        ((max 1 ((v:ℝ)/(S₀.u:ℝ)))^N*((harmonicVelocityFactor N freq:ℝ)*speed))

/-- The low solve and the additional slow table have identical representatives.
No room-wide use assumption or replacement pure template is needed. -/
theorem history_cubic_higher_window
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (A : RegisteredSplitStage (q := q) j dual basis site phase wave r m₀ rawRates cost U V Z i Cut)
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (harm : QuarticComponentData n idx G.count) (p : Fin G.count → QuarticModeField n M)
    (same : A.spectrum = G)
    (retained : ∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
      ∃ b : Fin G.count, mixedGridCell A.spectrum.labels a = mixedGridCell G.labels b ∧
        mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels b ∧
        A.modes a = p b ∧ A.data.wavelength a = harm.wavelength b)
    (origin : idx → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (solves : ∀ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 →
      CubicDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx freq K_slow C_err γ_err b)
    (hp : ∀ b (hb : (mixedGridLabel G.labels b).support.card ≤ 1), p b = (solves b hb).base.orientedMode)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave A.spectrum cover)
    (overlap : ∀ x,(A.spectrum.partition.fintsupport x).card ≤ Fintype.card idx * 2^n)
    (unique : Injective (fun c => (A.spectrum.origin c,cellIdx c)))
    (body : ∀ c, A.spectrum.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh
      (A.spectrum.origin c) (cellIdx c))
    (maskEq : ∀ c, (A.spectrum.partition c : M→ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh
      (A.spectrum.origin c) (cellIdx c))
    (size : (mesh:ℝ) ≤ 1)
    (H : ℕ) (promote : HistoryPromotableRows j dual basis site phase wave r m₀ rawRates cost A H)
    (rate : ℕ → ForcingSeedRate)
    (g : ℕ) (hg : g ≤ H) (uRate yRate zRate meanRate : ForcingSeedRate) (a₀ : idx)
    (z : X) (hz : z ∈ site.obs a₀) :
    let live := site.withMaterialPhases phase wave
    let win : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let par := pricedGridParameters (κ:=Key) (q:=q) j dual basis site.atlas win r m₀ rawRates cost
    let τ := par.β + par.η
    let depth := nativeGridFeedbackDepth n r
    let input := g+3+depth
    let unit := prepaidGridReturn (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis
      (rawRates i).buffered g depth (prices.det i)
    let v : Pos := ⟨Real.sqrt (site.amplitude^(blockExponent r+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let vel := fun (W : MixedPhysicalWeight Key n M) (c : ForcingSeedRate) (k : ℕ) =>
      ∀ o x,x∈site.obs o → live.observedVelocityWindow W o input v c τ k x
    cover.countRate ≤ prices.primaryCount.coefficient →
    (cover.loss:ℝ) ≤ (prices.primaryCount.loss:ℝ)*τ →
    (v:ℝ) ≤ mesh →
    unit.1*((prices.det i:ℝ)*site.amplitude^physicalFeedbackGain r) ≤ 1 →
    OccupiedHigher solves H v τ rate →
    vel U uRate 0 → (1 ≤ i.val → vel V yRate 1) → (2 ≤ i.val → vel Z zRate 2) →
    (∃ f : ℝ, meanRate.Pays site.amplitude site.δ τ (i.val+1) f ∧
      ∀ l ≤ g, (v:ℝ)^l*‖iteratedFDeriv ℝ (l+1)
        (A.output.weight.mean ∘ ((site.chart a₀).symm:X→M)) z‖ ≤ f) →
    live.observedVelocityWindow A.output a₀ g v
      (historyPromotedRate (q:=q) j dual basis site r m₀ rawRates cost g uRate yRate zRate i
        meanRate (historyFineCellRate idx n prices.primaryCount) (rate g))
      τ (i.val+1) z := by
  intro live win prices par τ depth input unit v vel charge loss fits gate high pu pv pz mean
  let point := (site.chart a₀).symm z
  let cells := Finset.univ.filter (fun c : Cut =>
    (tsupport (A.spectrum.partition c)).Nonempty ∧
    site.chart (A.spectrum.origin c) point ∈ closedBall
      (nativeGridCenter (origin (A.spectrum.origin c)) mesh (cellIdx c)) (materialGridRadius n mesh))
  have cellPrice := history_fine_return_cells site phase wave A.spectrum cover rooms τ
    prices.primaryCount charge loss origin mesh cellIdx unique point
  refine history_promoted_window j dual basis site phase wave r m₀ rawRates cost A g uRate yRate zRate
    promote hg gate origin mesh cellIdx body maskEq size fits cover rooms overlap charge loss
    a₀ z hz (historyFineCellRate idx n prices.primaryCount) (rate g) cells meanRate cellPrice pu pv pz mean ?_
  intro a ha
  obtain ⟨b,hcell,hlab,hmode,_⟩:=retained a ha
  have hb : (mixedGridLabel G.labels b).support.card ≤ 1 := hlab ▸ ha
  let S₀ := (solves b hb).base
  obtain ⟨speed,hspeed0,pair,settled⟩ := high g hg b hb
  have hre_eq : A.output.weight.realField a = S₀.posMode.realField := by
    change (A.modes a).realField = _
    rw [hmode, hp b hb]
    exact S₀.orientedMode_fields.1
  have him_eq : A.output.weight.imagField a =
      if mixedGridLabel G.labels b = Finsupp.single S₀.key S₀.k
        then S₀.posMode.imagField else -S₀.posMode.imagField := by
    change (A.modes a).imagField = _
    rw [hmode, hp b hb]
    exact S₀.orientedMode_fields.2.1
  have hAlab : A.output.label a = mixedGridLabel G.labels b := hlab
  have hvel := slowPair_to_historyModeVelocity_jets site phase wave S₀.owner (grade := g)
    S₀.key S₀.k S₀.hk_pos (mixedGridLabel G.labels b) S₀.orient S₀.u S₀.hu1 S₀.center S₀.ξ S₀.hfreq
    S₀.openDomain S₀.targetSub (by rw [S₀.hwave]; exact S₀.hpulse) S₀.affinePhase S₀.posMode
    hspeed0 pair A.output.weight A.output.label a hAlab hre_eq him_eq
  let E := site.chart S₀.owner
  let B := E '' S₀.room
  have src : S₀.room ⊆ E.source := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := S₀.roomInSample hy
    exact E.map_target (S₀.targetSub (S₀.sampleSub hx))
  have narrow : B ⊆ S₀.sample := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := S₀.roomInSample hy
    rwa [E.right_inv (S₀.targetSub (S₀.sampleSub hx))]
  have exactBody : E.symm '' B = S₀.room := by
    unfold B
    rw [Set.image_image]
    calc
      _ = id '' S₀.room := Set.image_congr (fun y hy => E.left_inv (src hy))
      _ = S₀.room := Set.image_id _
  have both : tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ E.symm '' B := by
    rw [exactBody,hmode,hp b hb]
    exact S₀.orientedMode_fields.2.2.2
  refine ⟨S₀.owner,S₀.domain,S₀.sample,B,_,
    ⟨⟨S₀.openDomain,narrow,S₀.sampleSub,S₀.targetSub,
        (Set.image_mono (narrow.trans S₀.sampleSub)).trans S₀.domainInWindow⟩,both⟩,
    ⟨hvel.1.change_width (k:=g) (v:=v) (by omega) Subset.rfl S₀.sampleSub,
     hvel.2.change_width (k:=g) (v:=v) (by omega) Subset.rfl S₀.sampleSub⟩,?_,settled⟩
  intro seen
  have inRoom : point ∈ S₀.room := by rw [← exactBody]; exact seen
  have hsel : mixedGridLabel A.spectrum.labels a ∈
      A.spectrum.labels (mixedGridCell A.spectrum.labels a) := (mixedGridIndex A.spectrum.labels a).2.property
  unfold RegisteredGridSpectrum.labels at hsel
  obtain ⟨_,_,_,w,hw,_⟩ := selectedReturnWordSet_spec hsel
  rw [body] at hw
  obtain ⟨pt,hpt,_⟩ := hw
  have active : (tsupport (A.spectrum.partition (mixedGridCell A.spectrum.labels a))).Nonempty := by
    rw [maskEq]; exact ⟨pt,hpt⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,active,?_⟩
  have originEq := congrArg
    (fun H : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut => H.origin) same
  rw [originEq,hcell]
  exact S₀.roomInBall point inRoom

#print axioms history_cubic_higher_window

end CriticalEmbedding.Feedback.Neon2DrivenHarmonicSolve
end


noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open Endpoint Installation Correction.Phase1 Smoothing
open GlobalEmbedding.Paper GlobalEmbedding.Offline CriticalEmbedding.Correction.IntegerCarriers
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {idx M : Type*} {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "X" => E n
local notation "Pos" => {r : ℝ // 0 < r}
local notation "Key" => ℕ ⊕ ℕ
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) idx n M
local notation "Weight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M

private theorem signed_self_price_generic {I : Type*} [Fintype I] [DecidableEq I]
    (N : ℕ) (k : I → Key →₀ ℤ) (a : I → ℝ) (b : I) (key : Key)
    (unit : k b = Finsupp.single key 1)
    (off : ∀ t, t ≠ b → k t key = 0) :
    let m := Finsupp.single key (2 : ℤ)
    forcingResonancePrice N k a a m = (2:ℝ)^N*a b*a b ∧
    forcingResonancePrice N k a a (-m) = 0 := by
  intro m
  have yes : k b key = 1 := by rw [unit,Finsupp.single_eq_same]
  have twice : k b + k b = m := by
    rw [unit,← Finsupp.single_add] <;> norm_num [m]
  have mm : m key = 2 := Finsupp.single_eq_same _ _
  have bounds (x : I) : 0 ≤ k x key ∧ k x key ≤ 1 := by
    by_cases h : x = b
    · rw [h,yes];omega
    · rw [off x h];omega
  have diff (x y : I) : k x - k y ≠ m ∧ k x - k y ≠ -m := by
    have bx := bounds x
    have by₀ := bounds y
    constructor <;> intro h <;> have test := DFunLike.congr_fun h key <;>
      simp only [Finsupp.sub_apply,Finsupp.neg_apply,mm] at test <;> omega
  have add (x y : I) : k x + k y = m ↔ x=b ∧ y=b := by
    constructor
    · intro h
      have test := DFunLike.congr_fun h key
      rw [Finsupp.add_apply,mm] at test
      have bx := bounds x
      have by₀ := bounds y
      constructor
      · by_contra nx
        rw [off x nx] at test
        omega
      · by_contra ny
        rw [off y ny] at test
        omega
    · rintro ⟨rfl,rfl⟩
      exact twice
  have neg (x y : I) : k x + k y ≠ -m := by
    intro h
    have test := DFunLike.congr_fun h key
    rw [Finsupp.add_apply,Finsupp.neg_apply,mm] at test
    have bx := bounds x
    have by₀ := bounds y
    omega
  unfold forcingResonancePrice
  constructor
  · rw [Finset.sum_eq_single b]
    · simp [add,fun x y => (diff x y).1]
    · intro x _ ne
      exact Finset.sum_eq_zero fun y _ => by simp [add,ne,(diff x y).1]
    · simp
  · exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
      by simp [(diff x y).2,neg x y]

/-- Only the selected diagonal term survives. In particular the price of the
other slots, including the true mean, never enters the doublet estimate. -/
theorem signed_self_price (U : Weight) (labels : ∀ a,
      U.label a = Finsupp.single (Sum.inl a.val) (1:ℤ))
    (phase : Key → X → ℝ) (wave : Key → ℝ)
    (N : ℕ) (a : Option (Fin U.weight.count) → ℝ) (b : Fin U.weight.count) :
    let car := U.carriers phase wave
    let m := Finsupp.single (Sum.inl b.val : Key) (2:ℤ)
    integerGramSourcePrice car car N a a m = (2:ℝ)^N*a (some b)*a (some b) ∧
    integerGramSourcePrice car car N a a (-m) = 0 := by
  intro car m
  have eq (l : Key →₀ ℤ) : integerGramSourcePrice car car N a a l =
      forcingResonancePrice N car.slotLabel a a l := by
    simp only [integerGramSourcePrice,forcingResonancePrice,Fintype.sum_sum_type,jointVelocityLabels,
      Sum.elim_inl,Sum.elim_inr,mul_zero,zero_mul,ite_self,add_zero,zero_add,Finset.sum_const_zero]
  simp only [eq]
  refine signed_self_price_generic N car.slotLabel a (some b) (Sum.inl b.val) (labels b) ?_
  intro t ne
  cases t with
  | none => rfl
  | some u =>
    have split : b.val ≠ u.val := fun h => ne (congrArg some (Fin.ext h.symm))
    change U.label u (Sum.inl b.val) = 0
    simp [labels u,Finsupp.single_apply,split,Ne.symm split]

private local instance ssDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance ssDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance ssChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance ssChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

def signedSelfCost (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) (P : ℝ≥0) : ℝ :=
  (2:ℝ)^N*(P:ℝ)*(‖integerFeedbackStressRead j‖*(forcingTransitionPrice 1 N*2^N))

theorem signedSelfCost_nonneg (j : S ≃ₗ[ℝ] SymmetricSquare X) (N : ℕ) (P : ℝ≥0) :
    0 ≤ signedSelfCost j N P := by
  have tran : 0 ≤ forcingTransitionPrice 1 N := by
    unfold forcingTransitionPrice packetTransportPrice
    positivity
  exact mul_nonneg (by positivity) (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
    (mul_nonneg tran (by positivity)))

private theorem signed_self_germ
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (L : Site) (U : Weight)
    (labels : ∀ a, U.label a = Finsupp.single (Sum.inl a.val) (1:ℤ))
    (o : idx) (a : Fin U.weight.count) (d : Pos) (one : (d:ℝ) ≤ 1)
    (Ω : Set X) (op : IsOpen Ω) (mask : X → ℝ) (N : ℕ) (P : ℝ≥0)
    (cut : ForcingJet N d Ω Ω mask (P:ℝ))
    (v : Pos) (rate : ForcingSeedRate) (τ : ℝ)
    (x : X) (hx : x∈Ω) (velocity : L.observedVelocityWindow U o N v rate τ 0 x)
    (C : ℝ) :
    let e := L.chart o
    let car := U.carriers (L.phase o) (L.wavelength o)
    let tab := WeightCarrierTable.integer U.weight U.label (L.phase o) (L.wavelength o)
    let m := Finsupp.single (Sum.inl a.val : Key) (2:ℤ)
    let rows := fun l => quarticFoldedSourceRows j car car car e e l 0 mask
    ForcingJet N d Ω {x} (fun y => (fullIntegerVelocityOperators tab e y (some a)).1) C →
    ForcingJet N d Ω {x} (fun y => (fullIntegerVelocityOperators tab e y (some a)).2) C →
    ∃ O : Set X, IsOpen O ∧ x∈O ∧ ∀ l, l = m ∨ l = -m →
      IntegerReturnInput O {x} univ d N (signedSelfCost j N P*C^2) (rows l) := by
  intro e car tab m rows re im
  obtain ⟨A,old,oa,ha,ta,table,_⟩ := velocity
  let O := Ω ∩ A
  have oo : IsOpen O := op.inter oa
  have hit : x∈O := ⟨hx,ha⟩
  have sing : ({x}:Set X) ⊆ O := Set.singleton_subset_iff.2 hit
  have inΩ : O ⊆ Ω := fun _ h => h.1
  have inA : O ⊆ A := fun _ h => h.2
  let fees := fun b => if b = some a then C else (max 1 ((d:ℝ)/(v:ℝ)))^N*old b
  have all : FullVelocityJetTable tab e N d O {x} fees := by
    intro b
    dsimp only [fees]
    split_ifs with h
    · subst b
      exact ⟨re.restrict_domain inΩ,im.restrict_domain inΩ⟩
    · exact ⟨(table b).1.change_width le_rfl inA Subset.rfl,
        (table b).2.change_width le_rfl inA Subset.rfl⟩
  have own : fees (some a) = C := if_pos rfl
  have mask₀ : ForcingJet N d O {x} mask (P:ℝ) :=
    ⟨cut.smooth.mono inΩ,cut.budget.1.mono inΩ,cut.budget.2.1,
     fun k hk y hy => cut.budget.2.2 k hk y (inΩ (sing hy))⟩
  let R := (e : M → X) ∘ (e.symm : X → M)
  have self := sameChart_seed_transition e O (inA.trans ta)
  have move : R '' ({x}:Set X) = {x} := by
    rw [Set.image_singleton]; exact congrArg (fun z : X => ({z}:Set X)) (self.2.2 x hit).1
  have moved : FullVelocityJetTable tab e N d O (R '' {x}) fees := by rw [move]; exact all
  let Q := integerGramSourcePrice car car N fees fees
  have pair : Q m=(2:ℝ)^N*fees (some a)*fees (some a) ∧ Q (-m)=0 :=
    signed_self_price U labels (L.phase o) (L.wavelength o) N fees a
  refine ⟨O,oo,hit,?_⟩
  intro l hl
  have bill : Q l+Q (-l)=(2:ℝ)^N*C*C := by
    rcases hl with rfl | rfl
    · rw [pair.1,pair.2,own,add_zero]
    · rw [neg_neg,pair.1,pair.2,own,zero_add]
  have raw := quarticFoldedSourceRows_input j car car car e e l 0 mask N d one O O {x} univ
    oo oo sing fees fees fees 1 (P:ℝ) zero_le_one mask₀
    (fun _ _ no => (no (Set.mem_univ _)).elim) self.1 self.2.1
    (fun y hy k hk _ => (self.2.2 y (sing hy)).2 k hk) moved
    (fun bad => absurd bad (by decide)) (fun bad => absurd bad (by decide))
  change IntegerReturnInput O {x} univ (d:ℝ) N
    ((2:ℝ)^N*(P:ℝ)*(‖integerFeedbackStressRead j‖*
      (forcingTransitionPrice 1 N*(Q l+Q (-l))))) (rows l) at raw
  rw [bill] at raw
  have shift : (2:ℝ)^N*(P:ℝ)*(‖integerFeedbackStressRead j‖*
      (forcingTransitionPrice 1 N*((2:ℝ)^N*C*C))) = signedSelfCost j N P*C^2 := by
    unfold signedSelfCost
    ring
  rw [shift] at raw
  exact raw

/-- Both signs are read from the same mask, carrier and row.  Other positions
supply germs, but only the selected diagonal contributes to the price. -/
theorem signed_self_weighted_rows
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (L : Site) (U : Weight)
    (labels : ∀ a, U.label a = Finsupp.single (Sum.inl a.val) (1:ℤ))
    (o : idx) (a : Fin U.weight.count) (c : X) (d : Pos) (one : (d:ℝ) ≤ 1)
    (Ω : Set X) (op : IsOpen Ω) (inside : Ω ⊆ L.obs o) (mask : X → ℝ)
    (N p : ℕ) (P : ℝ≥0) (cut : ForcingJet N d Ω Ω mask (P:ℝ))
    (v : Pos) (rate : ForcingSeedRate) (τ : ℝ)
    (velocity : ∀ x∈L.obs o, L.observedVelocityWindow U o N v rate τ 0 x)
    (F : ℝ) :
    let e := L.chart o
    let car := U.carriers (L.phase o) (L.wavelength o)
    let tab := WeightCarrierTable.integer U.weight U.label (L.phase o) (L.wavelength o)
    let m := Finsupp.single (Sum.inl a.val : Key) (2:ℤ)
    let rows := fun l => quarticFoldedSourceRows j car car car e e l 0 mask
    (∀ x∈Ω,∃ C : ℝ,0 ≤ C ∧ (1+‖(d:ℝ)⁻¹ • (x-c)‖)^p*C ≤ F ∧
      ForcingJet N d Ω {x} (fun y => (fullIntegerVelocityOperators tab e y (some a)).1) C ∧
      ForcingJet N d Ω {x} (fun y => (fullIntegerVelocityOperators tab e y (some a)).2) C) →
    ∀ x∈Ω,∃ C : ℝ,0 ≤ C ∧ (1+‖(d:ℝ)⁻¹ • (x-c)‖)^p*C ≤ signedSelfCost j N P*F^2 ∧
      ∀ l, l = m ∨ l = -m → ForcingJet N d Ω {x} (rows l).1 C ∧ ForcingJet N d Ω {x} (rows l).2 C := by
  intro e car tab m rows weighted
  choose amount nn budget jets using weighted
  have localBill (x : X) (hx : x∈Ω) := signed_self_germ j L U labels o a d one Ω op mask
    N P cut v rate τ x hx (velocity x (inside hx)) (amount x hx)
    (jets x hx).1 (jets x hx).2
  intro x hx
  let D := amount x hx
  let K := signedSelfCost j N P
  have kn : 0 ≤ K := signedSelfCost_nonneg j N P
  have dn : 0 ≤ D := nn x hx
  have cp : 0 ≤ K*D^2 := mul_nonneg kn (sq_nonneg _)
  refine ⟨K*D^2,cp,?_,?_⟩
  · let w := (1+‖(d:ℝ)⁻¹ • (x-c)‖)^p
    have unit : 1 ≤ w := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    have db : D ≤ w*D := le_mul_of_one_le_left dn unit
    have wf : w*D ≤ F := budget x hx
    calc
      _ = K*((w*D)*D) := by dsimp only [w];ring
      _ ≤ K*(F*F) := mul_le_mul_of_nonneg_left (mul_le_mul wf (db.trans wf) dn
        (dn.trans (db.trans wf))) kn
      _ = _ := by rw [sq]
  · intro l hl
    have sm (y : X) (hy : y ∈ Ω) : ContDiffAt ℝ ∞ (rows l).1 y ∧ ContDiffAt ℝ ∞ (rows l).2 y := by
      obtain ⟨O,oo,hy₀,row⟩ := localBill y hy
      exact ⟨(row l hl).1.contDiffAt (oo.mem_nhds hy₀),(row l hl).2.1.contDiffAt (oo.mem_nhds hy₀)⟩
    have sr : ContDiffOn ℝ ∞ (rows l).1 Ω := fun y hy => (sm y hy).1.contDiffWithinAt
    have si : ContDiffOn ℝ ∞ (rows l).2 Ω := fun y hy => (sm y hy).2.contDiffWithinAt
    obtain ⟨_,_,_,raw⟩ := localBill x hx
    exact ⟨⟨sr,sr.of_le (by simp),cp,fun k hk y hy => ((raw l hl).2.2.2 k hk y hy).1⟩,
           ⟨si,si.of_le (by simp),cp,fun k hk y hy => ((raw l hl).2.2.2 k hk y hy).2⟩⟩

#print axioms signed_self_price
#print axioms signed_self_weighted_rows
end CriticalEmbedding.Convergence.RegisteredGridSpectrum
end
