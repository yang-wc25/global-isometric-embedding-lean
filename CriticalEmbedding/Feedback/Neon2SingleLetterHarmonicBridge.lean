import CriticalEmbedding.Feedback.Neon2UnifiedBudgetBridge
import CriticalEmbedding.Feedback.HistoryFineReturnClock
import CriticalEmbedding.Feedback.HistoryFineReturnDomain
import CriticalEmbedding.Feedback.HistoryFineReturnMode
import CriticalEmbedding.Feedback.SpatialOwnerHarmonic
import CriticalEmbedding.Feedback.SpatialProjectedRetune
import CriticalEmbedding.Feedback.ActualTerminalWindowCharge
import CriticalEmbedding.Feedback.ActualTerminalTable
import CriticalEmbedding.Feedback.ActualTerminalFineEntry
import CriticalEmbedding.Feedback.SlowPair
import CriticalEmbedding.Feedback.SlowRepresentatives
import CriticalEmbedding.Feedback.OwnerPullback

/-!
# Single-letter harmonic producer & pre-state `(fixed₀, growth₀, fixed₁, growth₁)` bridge

Closes Round-2 Blocker #1 on top of `CriticalEmbedding.Feedback.Neon2UnifiedBudgetBridge`:

1. **Concrete Pre-State `(fixed₀, growth₀, fixed₁, growth₁)` & Unified Cap Plug-In**:
   - Explicitly defines `harmonicVelocityFactor`, `prestateHarmonicFixed`, and
     `prestateDrivenSlowPrice` purely from pre-state atlas / normal-row / Hermite-drive scalars
     (completely independent of `(r, p)` and `(site, phase, wave, box)`), with concrete growth
     `growth₀ = growth₁ = 3 ≤ 2 * nativeGridFeedbackDepth n r + 3`.
   - Plugs them directly into `Neon2UnifiedBudget.exists_unified_fourth_budget_cap` (eliminating
     all free `(fixed₀, growth₀, fixed₁, growth₁)` parameters!) and constructs ONE pre-state
     `cap : Pos` that simultaneously funds:
     (i) all four books `plan.seed r, base, middle, last` + `fourthRate_last * h^(e/64) ≤ 1`,
     (ii) single-letter movement & error bills of `quarticModeBill` at all three stages `i = 0, 1, 2`,
     (iii) `√(h^e) ≤ 1/2` so every harmonic scale satisfies `u ≤ 1`.

2. **Orientation-Safe Slow-Envelope & Owner-Chart Pullback Bridges**:
   - Proves `doubleVisitPhase_neg`, `SlowPair.neg_imag`, `slowPair_to_observed_native` (both real
     and imaginary `NativePacketBound` across every observing chart with `(u^2)` cancelled and
     `δ ≤ 2 u^2`), `slowPair_to_historyModeVelocity_jets` (handling **both** orientations
     `± Finsupp.single key k` via `p_oriented = ⟨realField, -imagField⟩` for `-row`!), and
     `owner_strain_pullback_to_modeGerm` (pulling back `owner_retuned_strain`'s `ChartForm` defect
     jet to every observing chart `b` via `ForcingJet.pullback` → `QuarticModeGerm`).

3. **Complete Same-State Producer for `history_complete_split` + `HistoryHarmonicReceipts`**:
   - Packages the exact minimal per-slot owner PDE receipts into `SingleLetterOwnerSolve`
     (`slowEnvelope` + `ownerStrainError`) and proves:
     - `single_letter_harmonic_complete_split_package`: builds `(harm, p)` discharging ALL 5
       single-letter obligations of `history_complete_split` (`single`, `one`, `carriedByRooms`,
       `imagNative`, and conditional `uses`) for ALL stages `i = 0, 1, 2`, using
       `history_fine_return_cells` + `G.harmonic_count` (no extra cell-overlap gap!).
     - `single_letter_harmonic_receipts_of_owner_solves`: produces `HistoryHarmonicReceipts` for
       stages `t = 0, 1` with exact concrete `(prestateHarmonicFixed ..., 3)` feeding directly into
       `history_fine_return_read` and `Neon2UnifiedBudget.exists_unified_fourth_budget_cap`.
     - `stage0_single_letter_exact_double_and_no_retune`: bonus theorem proving that at stage `0`
       with `U.weight.mean = 0`, EVERY single-letter word is strictly `± Finsupp.single l 2`
       (`k = 2`), so `registeredHarmonicScale (d^2) 2 = d` (zero retuning!) and `doubleWindowBill`
       applies with factor `2`.
     - `owner_retuned_strain_to_ownerStrainError`: connects `SpatialProjectedRetune.owner_retuned_strain`
       directly to the `ownerStrainError` obligation of `SingleLetterOwnerSolve` at stage `0`.
-/

noncomputable section

open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical

namespace CriticalEmbedding.Feedback.Neon2SingleLetterHarmonic

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Feedback.Neon2UnifiedBudget
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.SpatialGridPriceBook

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Key" => (ℕ ⊕ ℕ)

/-! ## Section 1: Pure pre-state definitions, exponent margins, and orientation-flip helpers -/

section PurePrestateHelpers

/-- Pre-state growth exponent `3` (matching `registered_terminal_driven_balance`'s `h^(-3 η)`):
unconditionally bounded by `2 * nativeGridFeedbackDepth n r + 3` for all `n, r`. -/
def prestateDrivenGrowth : ℝ≥0 := ⟨3, by norm_num⟩

theorem prestateDrivenGrowth_le_budget (n r : ℕ) :
    prestateDrivenGrowth ≤ ((2 * nativeGridFeedbackDepth n r + 2 + 1 : ℕ) : ℝ≥0) := by
  change (3 : ℝ) ≤ ((2 * nativeGridFeedbackDepth n r + 2 + 1 : ℕ) : ℝ)
  have h : (3 : ℕ) ≤ 2 * nativeGridFeedbackDepth n r + 2 + 1 := by omega
  exact_mod_cast h

/-- Exact demodulation velocity factor from `registered_fine_slow_table` at order `grade + 2`. -/
def harmonicVelocityFactor (grade : ℕ) (freq : ℝ≥0) : ℝ≥0 :=
  1 + (2 : ℝ≥0) ^ (grade + 2) * (2 * freq)

/-- Concrete pre-state `fixed` parameter for `HistoryHarmonicReceipts` at stage `t : Fin 2`,
completely independent of the failed state `(r, p)`. -/
def prestateHarmonicFixed (n r m₀ : ℕ) (t : Fin 2) (freq K_slow : ℝ≥0) : ℝ≥0 :=
  harmonicVelocityFactor (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) t.castSucc) freq * K_slow

/-- Concrete pre-state slow-envelope constant built directly from `registeredFineSlowLiftPrice`
and `registeredTerminalDrive` (purely pre-state geometry, normal-row, and Hermite-drive scalars). -/
def prestateDrivenSlowPrice {n : ℕ} {S : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (stress : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dim r m₀ : ℕ) (t : Fin 3)
    (cG G₀ Cχ freq Bβ B₁ invoice : ℝ)
    (L : ℕ) (cost feed : Fin (L + 1) → ℝ) : ℝ≥0 :=
  let grade₀ := quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) t
  let lift := registeredFineSlowLiftPrice stress dim (grade₀ + 3) cG G₀ Cχ freq Bβ B₁ invoice
  let driveSum := ∑ i : Fin (L + 1), (registeredTerminalDrive cost feed i.val + feed i)
  (max 0 (lift * driveSum)).toNNReal

/-- Concrete pre-state fast-envelope multiplier converting a `SlowPair (grade + 2)` at scale `u`
into `ForcingJet (grade + 3)` at fast width `u^2` (with `(u : ℝ)^2` factored out). -/
def harmonicFastEnvelopeFactor (grade : ℕ) (freq : ℝ≥0) : ℝ :=
  (2 : ℝ) ^ (grade + 3) * (‖Complex.reCLM‖ + ‖Complex.imCLM‖) * ownerPhaseBudget (grade + 3) (freq : ℝ)

theorem harmonicFastEnvelopeFactor_nonneg (grade : ℕ) (freq : ℝ≥0) :
    0 ≤ harmonicFastEnvelopeFactor grade freq := by
  have hp : 0 ≤ ownerPhaseBudget (grade + 3) (freq : ℝ) := by
    have h1 : (0 : ℝ) ≤ max 1 (2 * (freq : ℝ)) := zero_le_one.trans (le_max_left _ _)
    unfold ownerPhaseBudget
    positivity
  unfold harmonicFastEnvelopeFactor
  positivity

/-- Concrete pre-state movement multiplier converting a `SlowPair (grade + 2)` on an owner chart
into `NativePacketBound` at order `grade + 2` on EVERY observing chart `b`. -/
def harmonicObservedMovementFactor (grade : ℕ) (T : ℝ) (freq : ℝ≥0) : ℝ :=
  packetTransitionPrice T (grade + 2) * ((2 : ℝ) ^ (grade + 2) * harmonicFastEnvelopeFactor grade freq)

theorem harmonicObservedMovementFactor_nonneg (grade : ℕ) {T : ℝ} (hT : 0 ≤ T) (freq : ℝ≥0) :
    0 ≤ harmonicObservedMovementFactor grade T freq := by
  have hp : 0 ≤ packetTransitionPrice T (grade + 2) := by
    unfold packetTransitionPrice
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hf := harmonicFastEnvelopeFactor_nonneg grade freq
  unfold harmonicObservedMovementFactor
  positivity

private theorem pow_gate_one {C ε : ℝ} (hε : 0 < ε) :
    ∃ cap : Pos, (cap : ℝ) < 1 ∧ ∀ h : ℝ, 0 < h → h ≤ (cap : ℝ) → C * h ^ ε ≤ 1 := by
  let M : ℝ := max 1 C
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hinv : 0 < 1 / M := one_div_pos.mpr hM
  let lim : ℝ := min (1 / 2) ((1 / M) ^ ε⁻¹)
  have hlim : 0 < lim := lt_min (by norm_num) (Real.rpow_pos_of_pos hinv _)
  refine ⟨⟨lim, hlim⟩, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  intro h hp hle
  have hpow : h ^ ε ≤ 1 / M := by
    have hle' := Real.rpow_le_rpow hp.le (hle.trans (min_le_right _ _)) hε.le
    rwa [Real.rpow_inv_rpow hinv.le hε.ne'] at hle'
  calc
    C * h ^ ε ≤ M * h ^ ε := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp.le _)
    _ ≤ M * (1 / M) := mul_le_mul_of_nonneg_left hpow hM.le
    _ = 1 := by field_simp [hM.ne']

/-- Explicit `1 / 80` movement-exponent margin for single-letter harmonics with growth `≤ 3`
under ANY `PhysicalFeedbackParameters n r` whose loss sum satisfies `L_sum * (β + η) ≤ e / 160`. -/
theorem harmonic_movement_exponent_margin {n r : ℕ} (par : PhysicalFeedbackParameters n r)
    {L_sum g : ℝ} (hL : L_sum * (par.β + par.η) ≤ blockExponent r / 160)
    (hg : g ≤ 3) :
    (1 / 80 : ℝ) ≤ 1 / 40 - (L_sum + g) * (par.β + par.η) := by
  have he : blockExponent r ≤ 1 := by linarith only [blockExponent_le r]
  have hβ : 2 * par.β ≤ blockExponent r / 4096 := par.fine_width
  have hη : par.η ≤ physicalFeedbackMargin r / 4 :=
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (Nat.cast_nonneg n)) par.beta_pos.le)).trans par.determinant_loss
  have hτ : 0 ≤ par.β + par.η := add_nonneg par.beta_pos.le par.eta_pos.le
  have hgn : g * (par.β + par.η) ≤ 3 * (par.β + par.η) :=
    mul_le_mul_of_nonneg_right hg hτ
  unfold physicalFeedbackMargin at hη
  have hsum : (L_sum + g) * (par.β + par.η) = L_sum * (par.β + par.η) + g * (par.β + par.η) := by ring
  linarith only [he, hβ, hη, hL, hgn, hsum, blockExponent_pos r]

/-- Algebraic helper converting `A.card ≤ count_val` and per-slot `SlowPair` movement prices
into the exact `quarticModeBill` movement bound at stage `i : Fin 3`. -/
theorem single_letter_movement_bill_of_margin
    {h δ τ L_cnt L_src g C_cnt C_mov C_src : ℝ} {i : Fin 3}
    (hh : 0 < h) (h1 : h ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hcnt0 : 0 ≤ C_cnt) (hmov0 : 0 ≤ C_mov) (hsrc0 : 0 ≤ C_src)
    (hmargin : (1 / 80 : ℝ) ≤ 1 / 40 - (L_cnt + L_src + g) * τ)
    (hcap : (C_cnt * C_mov * C_src) * h ^ (1 / 80 : ℝ) ≤ 1) :
    (Real.sqrt h) ^ (i.succ.val + 1) *
      ((C_cnt * h ^ (-L_cnt * τ)) *
        (C_mov * (h ^ (-g * τ) * (C_src * h ^ (-L_src * τ) * δ ^ (-3 * (i.val : ℝ) / 2))))) ≤
      h ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) * δ ^ (-3 * (i.succ.val : ℝ) / 2) := by
  have hsqrt : (Real.sqrt h) ^ (i.succ.val + 1) = h ^ (((i.succ.val : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hh.le]
    congr 1
    push_cast
    ring
  have hδpow : δ ^ (-3 * (i.val : ℝ) / 2) ≤ δ ^ (-3 * (i.succ.val : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_ge hδ hδ1
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    linarith
  have hpow : h ^ (-(L_cnt + L_src + g) * τ) ≤ h ^ ((1 / 80 : ℝ) - 1 / 40) := by
    apply Real.rpow_le_rpow_of_exponent_ge hh h1
    linarith only [hmargin]
  have hC0 : 0 ≤ C_cnt * C_mov * C_src := mul_nonneg (mul_nonneg hcnt0 hmov0) hsrc0
  have hcore : (C_cnt * C_mov * C_src) * h ^ (-(L_cnt + L_src + g) * τ) ≤ h ^ (-1 / 40 : ℝ) := by
    calc
      (C_cnt * C_mov * C_src) * h ^ (-(L_cnt + L_src + g) * τ)
          ≤ (C_cnt * C_mov * C_src) * h ^ ((1 / 80 : ℝ) - 1 / 40) :=
            mul_le_mul_of_nonneg_left hpow hC0
      _ = ((C_cnt * C_mov * C_src) * h ^ (1 / 80 : ℝ)) * h ^ (-1 / 40 : ℝ) := by
            rw [sub_eq_add_neg, Real.rpow_add hh, mul_assoc]
            ring_nf
      _ ≤ 1 * h ^ (-1 / 40 : ℝ) := mul_le_mul_of_nonneg_right hcap (Real.rpow_nonneg hh.le _)
      _ = h ^ (-1 / 40 : ℝ) := one_mul _
  have hrhs_split : h ^ (((i.succ.val : ℝ) + 1) / 2 - 1 / 40) =
      h ^ (((i.succ.val : ℝ) + 1) / 2) * h ^ (-1 / 40 : ℝ) := by
    rw [sub_eq_add_neg, Real.rpow_add hh]
    congr 2
    ring
  have hlhs_eq :
      (C_cnt * h ^ (-L_cnt * τ)) *
        (C_mov * (h ^ (-g * τ) * (C_src * h ^ (-L_src * τ) * δ ^ (-3 * (i.val : ℝ) / 2)))) =
      ((C_cnt * C_mov * C_src) * h ^ (-(L_cnt + L_src + g) * τ)) * δ ^ (-3 * (i.val : ℝ) / 2) := by
    have hadd : h ^ (-L_cnt * τ) * (h ^ (-g * τ) * h ^ (-L_src * τ)) =
        h ^ (-(L_cnt + L_src + g) * τ) := by
      rw [← Real.rpow_add hh, ← Real.rpow_add hh]
      congr 1
      ring
    calc
      _ = (C_cnt * C_mov * C_src) * (h ^ (-L_cnt * τ) * (h ^ (-g * τ) * h ^ (-L_src * τ))) *
            δ ^ (-3 * (i.val : ℝ) / 2) := by ring
      _ = _ := by rw [hadd]
  rw [hsqrt, hrhs_split, hlhs_eq, mul_assoc (h ^ (((i.succ.val : ℝ) + 1) / 2)) (h ^ (-1 / 40 : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh.le _)
  exact mul_le_mul hcore hδpow (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hh.le _)

/-- Algebraic helper converting `A.card ≤ C_cnt * h^(-L_cnt * τ)` and per-slot error
`C_err * h^γ_err` into the exact `quarticModeBill` error bound `≤ h^(2 + 1/8)` for any `i : Fin 3`. -/
theorem single_letter_error_bill_of_margin
    {h τ L_cnt C_cnt C_tr C_err γ_err : ℝ} {i : Fin 3}
    (hh : 0 < h) (h1 : h ≤ 1) (hcnt0 : 0 ≤ C_cnt) (htr0 : 0 ≤ C_tr) (herr0 : 0 ≤ C_err)
    (hcap : (C_cnt * C_tr * C_err) * h ^ (γ_err - 9 / 8 - L_cnt * τ) ≤ 1) :
    (Real.sqrt h) ^ (i.succ.val + 1) *
      ((C_cnt * h ^ (-L_cnt * τ)) * (C_tr * (C_err * h ^ γ_err))) ≤
      h ^ (2 + 1 / 8 : ℝ) := by
  have hsqrt : (Real.sqrt h) ^ (i.succ.val + 1) ≤ h ^ (1 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hh.le]
    apply Real.rpow_le_rpow_of_exponent_ge hh h1
    have hi : (2 : ℕ) ≤ i.succ.val + 1 := by simp only [Fin.val_succ]; omega
    have hi' : (2 : ℝ) ≤ ((i.succ.val + 1 : ℕ) : ℝ) := by exact_mod_cast hi
    linarith
  have hcore : (C_cnt * h ^ (-L_cnt * τ)) * (C_tr * (C_err * h ^ γ_err)) ≤ h ^ (9 / 8 : ℝ) := by
    have heq : (C_cnt * h ^ (-L_cnt * τ)) * (C_tr * (C_err * h ^ γ_err)) =
        ((C_cnt * C_tr * C_err) * h ^ (γ_err - 9 / 8 - L_cnt * τ)) * h ^ (9 / 8 : ℝ) := by
      calc
        _ = (C_cnt * C_tr * C_err) * (h ^ (-L_cnt * τ) * h ^ γ_err) := by ring
        _ = (C_cnt * C_tr * C_err) * (h ^ (γ_err - 9 / 8 - L_cnt * τ) * h ^ (9 / 8 : ℝ)) := by
              rw [← Real.rpow_add hh, ← Real.rpow_add hh]
              congr 2
              ring
        _ = _ := by ring
    rw [heq]
    calc
      ((C_cnt * C_tr * C_err) * h ^ (γ_err - 9 / 8 - L_cnt * τ)) * h ^ (9 / 8 : ℝ)
          ≤ 1 * h ^ (9 / 8 : ℝ) := mul_le_mul_of_nonneg_right hcap (Real.rpow_nonneg hh.le _)
      _ = h ^ (9 / 8 : ℝ) := one_mul _
  have hnn : 0 ≤ (C_cnt * h ^ (-L_cnt * τ)) * (C_tr * (C_err * h ^ γ_err)) := by
    exact mul_nonneg (mul_nonneg hcnt0 (Real.rpow_nonneg hh.le _))
      (mul_nonneg htr0 (mul_nonneg herr0 (Real.rpow_nonneg hh.le _)))
  calc
    (Real.sqrt h) ^ (i.succ.val + 1) *
        ((C_cnt * h ^ (-L_cnt * τ)) * (C_tr * (C_err * h ^ γ_err)))
        ≤ h ^ (1 : ℝ) * h ^ (9 / 8 : ℝ) :=
          mul_le_mul hsqrt hcore hnn (Real.rpow_nonneg hh.le _)
    _ = h ^ (2 + 1 / 8 : ℝ) := by
          rw [← Real.rpow_add hh]
          congr 1
          norm_num

end PurePrestateHelpers

/-! ## Section 2: Orientation-safe `SlowPair` → `NativePacketBound`, `historyModeVelocity`, & strain pullback -/

section OrientationAndPullback

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 220000

variable {n : ℕ} {M idx : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype idx] [DecidableEq idx]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))

/-- Negating the affine covector `ξ ↦ -ξ` conjugates `doubleVisitPhase u c ξ`. -/
theorem doubleVisitPhase_neg (u : Pos) (c : X) (ξ : StrongDual ℝ X) (x : X) :
    doubleVisitPhase u c (-ξ) x = starRingEnd ℂ (doubleVisitPhase u c ξ x) := by
  have h2 : (2 : ℤ) ≠ 0 := by norm_num
  simp only [doubleVisitPhase, materialIntegerPhase, Finsupp.prod,
    Finsupp.support_single () h2, Finset.prod_singleton, Finsupp.single_eq_same,
    neg_apply, neg_div]
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast, map_pow,
    ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I]

/-- On any set `O` where `φ key x = ξ (x - c)` and `k * u^2 = 2 * wave key` (`0 < k`),
the positive registered harmonic equals `doubleVisitPhase u c ξ` and the negative harmonic
equals `doubleVisitPhase u c (-ξ)`. -/
theorem materialIntegerPhase_single_orientations
    (key : Key) (k : ℤ) (hk : 0 < k) (φ : Key → X → ℝ) (wave : Key → ℝ)
    (u : Pos) (c : X) (ξ : StrongDual ℝ X) {O : Set X}
    (hpulse : (k : ℝ) * (u : ℝ) ^ 2 = 2 * wave key)
    (haff : ∀ x ∈ O, φ key x = ξ (x - c)) :
    EqOn (materialIntegerPhase (Finsupp.single key k) φ wave) (doubleVisitPhase u c ξ) O ∧
    EqOn (materialIntegerPhase (-Finsupp.single key k) φ wave) (doubleVisitPhase u c (-ξ)) O := by
  have hk0 : k ≠ 0 := hk.ne'
  have hnk0 : -k ≠ 0 := neg_ne_zero.mpr hk0
  have h2 : (2 : ℤ) ≠ 0 := by norm_num
  have hwpos : 0 < wave key := by
    have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hprod : 0 < (k : ℝ) * (u : ℝ) ^ 2 := mul_pos hkp (sq_pos_of_pos u.property)
    linarith only [hpulse, hprod]
  have hratio : (k : ℝ) / wave key = 2 / (u : ℝ) ^ 2 := by
    rw [div_eq_div_iff hwpos.ne' (pow_ne_zero 2 u.property.ne')]
    exact hpulse
  have hpos : EqOn (materialIntegerPhase (Finsupp.single key k) φ wave) (doubleVisitPhase u c ξ) O := by
    intro x hx
    simp only [doubleVisitPhase, materialIntegerPhase, Finsupp.prod,
      Finsupp.support_single key hk0, Finsupp.support_single () h2,
      Finset.prod_singleton, Finsupp.single_eq_same, haff x hx]
    rw [← Complex.exp_int_mul, ← Complex.exp_int_mul]
    congr 1
    have hmul : ((k : ℝ) * (ξ (x - c) / wave key)) = (2 : ℝ) * (ξ (x - c) / (u : ℝ) ^ 2) := by
      calc
        (k : ℝ) * (ξ (x - c) / wave key) = ((k : ℝ) / wave key) * ξ (x - c) := by ring
        _ = (2 / (u : ℝ) ^ 2) * ξ (x - c) := by rw [hratio]
        _ = 2 * (ξ (x - c) / (u : ℝ) ^ 2) := by ring
    push_cast
    calc
      (k : ℂ) * (Complex.I * ((ξ (x - c) : ℂ) / (wave key : ℂ)))
          = Complex.I * (((k : ℝ) * (ξ (x - c) / wave key) : ℝ) : ℂ) := by push_cast; ring
      _ = Complex.I * (((2 : ℝ) * (ξ (x - c) / (u : ℝ) ^ 2) : ℝ) : ℂ) := by rw [hmul]
      _ = 2 * (Complex.I * ((ξ (x - c) : ℂ) / ((u : ℂ) ^ 2))) := by push_cast; ring
  refine ⟨hpos, ?_⟩
  intro x hx
  have hneg_eq : -Finsupp.single key k = Finsupp.single key (-k) := (Finsupp.single_neg key k).symm
  rw [hneg_eq, doubleVisitPhase_neg]
  simp only [doubleVisitPhase, materialIntegerPhase, Finsupp.prod,
    Finsupp.support_single key hnk0, Finsupp.support_single () h2,
    Finset.prod_singleton, Finsupp.single_eq_same, haff x hx]
  rw [← Complex.exp_int_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, map_pow,
    ← Complex.exp_conj, ← Complex.exp_nat_mul]
  congr 1
  have hmul : (-(k : ℝ) * (ξ (x - c) / wave key)) = -(2 : ℝ) * (ξ (x - c) / (u : ℝ) ^ 2) := by
    calc
      -(k : ℝ) * (ξ (x - c) / wave key) = -((k : ℝ) / wave key) * ξ (x - c) := by ring
      _ = -(2 / (u : ℝ) ^ 2) * ξ (x - c) := by rw [hratio]
      _ = -(2 : ℝ) * (ξ (x - c) / (u : ℝ) ^ 2) := by ring
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
  calc
    (-(k : ℂ)) * (Complex.I * (((ξ (x - c) / wave key : ℝ) : ℂ)))
        = Complex.I * (((-(k : ℝ) * (ξ (x - c) / wave key) : ℝ) : ℂ)) := by push_cast; ring
    _ = Complex.I * (((-(2 : ℝ) * (ξ (x - c) / (u : ℝ) ^ 2) : ℝ) : ℂ)) := by rw [hmul]
    _ = 2 * (-Complex.I * (((ξ (x - c) / (u : ℝ) ^ 2 : ℝ) : ℂ))) := by push_cast; ring

/-- Flipping `H ↦ -H` converts a positive-orientation `SlowPair` at `ξ` into a
negative-orientation `SlowPair` at `-ξ` with the **exact same** real field `F` and cost `K`! -/
theorem slowPair_neg_imag {J : ℕ} {u : Pos} {c : X} {ξ : StrongDual ℝ X}
    {O : Set X} (op : IsOpen O) {F H : X → Y} {K : ℝ}
    (paid : SlowPair J u c ξ O F H K) :
    SlowPair J u c (-ξ) O F (-H) K := by
  obtain ⟨A, B, hA, hB, hrep⟩ := paid
  refine ⟨A, -B, hA, ForcingJet.neg op Subset.rfl hB, ?_⟩
  intro x hx
  obtain ⟨hF, hH⟩ := hrep x hx
  have hconj := doubleVisitPhase_neg u c ξ x
  have hre : (doubleVisitPhase u c (-ξ) x).re = (doubleVisitPhase u c ξ x).re := by
    rw [hconj, Complex.conj_re]
  have him : (doubleVisitPhase u c (-ξ) x).im = -(doubleVisitPhase u c ξ x).im := by
    rw [hconj, Complex.conj_im]
  constructor
  · rw [hre, him, neg_neg]
    simpa only [Pi.neg_apply, smul_neg, neg_smul] using hF
  · rw [hre, him]
    change -H x = _
    rw [hH]
    simp only [Pi.neg_apply, smul_neg, neg_smul]
    abel

/-- Standard `ForcingJet` of `doubleVisitPhase u c ξ` at its fast scale `u^2`. -/
theorem doubleVisitPhase_fast_jet (N : ℕ) (u : Pos) (c : X) (ξ : StrongDual ℝ X)
    {freq : ℝ≥0} (hf : ‖ξ‖ ≤ (freq : ℝ)) (O : Set X) :
    let η : Pos := ⟨(u : ℝ) ^ 2, sq_pos_of_pos u.property⟩
    ForcingJet N η O O (doubleVisitPhase u c ξ) (ownerPhaseBudget N (freq : ℝ)) := by
  intro η
  have hclock : ((2 : ℤ) : ℝ) * (η : ℝ) = 2 * (u : ℝ) ^ 2 := by norm_num [η]
  have htwice : ‖(2 : ℝ) • ξ‖ ≤ 2 * (freq : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hf (by norm_num)
  have hprice : (max 1 ‖(2 : ℝ) • ξ‖) ^ N ≤ (max 1 (2 * (freq : ℝ))) ^ N :=
    pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le_max le_rfl htwice) N
  have hhigh :
      ‖Complex.ofRealCLM‖ * (max 1 ‖(2 : ℝ) • ξ‖) ^ N +
        (2 : ℝ) ^ N * (max 1 ‖(2 : ℝ) • ξ‖) ^ N * ‖Complex.I‖ ≤
      ownerPhaseBudget N (freq : ℝ) := by
    unfold ownerPhaseBudget
    exact add_le_add (mul_le_mul_of_nonneg_left hprice (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprice (by positivity)) (norm_nonneg _))
  exact (ForcingJet.harmonic_affine_carrier () 2 (by norm_num)
    (fun _ : Unit ↦ fun y ↦ ξ (y - c)) (fun _ ↦ (u : ℝ) ^ 2) N η hclock ξ c
    (Ω := O) (Z := O) (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
    (fun _ _ ↦ Filter.EventuallyEq.rfl)).increase hhigh

/-- Convert a `SlowPair (grade + 2) u c ξ O (P_re ∘ e.symm) (P_im ∘ e.symm) K` at scale `u ≤ 1`
into fast-scale `ForcingJet (grade + 3)` at width `u^2` for BOTH `P_re ∘ e.symm` and `P_im ∘ e.symm`. -/
theorem slowPair_to_fast_jets {grade : ℕ} {u : Pos} (hu1 : (u : ℝ) ≤ 1)
    {c : X} {ξ : StrongDual ℝ X} {freq : ℝ≥0} (hf : ‖ξ‖ ≤ (freq : ℝ))
    {O : Set X} (op : IsOpen O) {F H : X → Y} {K : ℝ}
    (paid : SlowPair (grade + 2) u c ξ O F H K) :
    let η : Pos := ⟨(u : ℝ) ^ 2, sq_pos_of_pos u.property⟩
    let cost : ℝ := (u : ℝ) ^ 2 * (harmonicFastEnvelopeFactor grade freq * K)
    ForcingJet (grade + 3) η O O F cost ∧ ForcingJet (grade + 3) η O O H cost := by
  intro η cost
  obtain ⟨A, B, hA, hB, hrep⟩ := paid
  have hK0 : 0 ≤ K := by
    have hnn := hA.budget.2.1
    exact nonneg_of_mul_nonneg_right hnn (sq_pos_of_pos u.property)
  have hηle : (η : ℝ) ≤ (u : ℝ) := by
    change (u : ℝ) ^ 2 ≤ (u : ℝ)
    rw [sq]
    exact mul_le_of_le_one_left u.property.le hu1
  have hnarrow {f : X → Y} (jf : ForcingJet (grade + 3) u O O f ((u : ℝ) ^ 2 * K)) :
      ForcingJet (grade + 3) η O O f ((u : ℝ) ^ 2 * K) := by
    simpa only [max_eq_left ((div_le_one u.property).mpr hηle), one_pow, one_mul] using
      jf.change_width (v := η) le_rfl Subset.rfl Subset.rfl
  have hA' := hnarrow hA
  have hB' := hnarrow hB
  have hφ := doubleVisitPhase_fast_jet (grade + 3) u c ξ hf O
  have hre := ForcingJet.linear op Subset.rfl Complex.reCLM hφ
  have him := ForcingJet.linear op Subset.rfl Complex.imCLM hφ
  have hnim := ForcingJet.neg op Subset.rfl him
  have hfee :
      (2 : ℝ) ^ (grade + 3) * (‖Complex.reCLM‖ * ownerPhaseBudget (grade + 3) (freq : ℝ)) * ((u : ℝ) ^ 2 * K) +
      (2 : ℝ) ^ (grade + 3) * (‖Complex.imCLM‖ * ownerPhaseBudget (grade + 3) (freq : ℝ)) * ((u : ℝ) ^ 2 * K) =
      cost := by
    unfold cost harmonicFastEnvelopeFactor
    ring
  have hfee' :
      (2 : ℝ) ^ (grade + 3) * (‖Complex.imCLM‖ * ownerPhaseBudget (grade + 3) (freq : ℝ)) * ((u : ℝ) ^ 2 * K) +
      (2 : ℝ) ^ (grade + 3) * (‖Complex.reCLM‖ * ownerPhaseBudget (grade + 3) (freq : ℝ)) * ((u : ℝ) ^ 2 * K) =
      cost := by
    unfold cost harmonicFastEnvelopeFactor
    ring
  constructor
  · have hsum := ForcingJet.add op Subset.rfl
      (ForcingJet.product op Subset.rfl hre hA')
      (ForcingJet.product op Subset.rfl hnim hB')
    refine ForcingJet.congr op Subset.rfl (hsum.increase (le_of_eq hfee)) ?_
    intro x hx
    exact (hrep x hx).1
  · have hsum := ForcingJet.add op Subset.rfl
      (ForcingJet.product op Subset.rfl him hA')
      (ForcingJet.product op Subset.rfl hre hB')
    refine ForcingJet.congr op Subset.rfl (hsum.increase (le_of_eq hfee')) ?_
    intro x hx
    exact (hrep x hx).2

omit [T2Space M] [CompactSpace M] [DecidableEq idx] in
/-- Convert an owner-chart `SlowPair (grade + 2) u c ξ domain` with `u ≤ 1` and `site.δ ≤ 2 * u^2`
into BOTH real AND imaginary `NativePacketBound` at order `grade + 2` on **every** observing chart
`b`, with `(u : ℝ)^2` cancelled cleanly and zero cost outside the compact room `room`. -/
theorem slowPair_to_observed_native
    (site : MixedPhysicalSite Key idx n M) (owner : idx)
    (P : QuarticModeField n M) (hImSmooth : ContMDiff IM IY ∞ P.imagField)
    {grade : ℕ} {u : Pos} (hu1 : (u : ℝ) ≤ 1) (hclock : site.δ ≤ 2 * (u : ℝ) ^ 2)
    {c : X} {ξ : StrongDual ℝ X} {freq : ℝ≥0} (hf : ‖ξ‖ ≤ (freq : ℝ))
    {domain : Set X} (op : IsOpen domain) {room : Set M}
    (hsupp : tsupport P.realField ∪ tsupport P.imagField ⊆ room)
    (hwin : room ⊆ site.window owner)
    (hinDom : (site.chart owner) '' room ⊆ domain)
    {K : ℝ} (hK0 : 0 ≤ K)
    (paid : SlowPair (grade + 2) u c ξ domain
      (P.realField ∘ ((site.chart owner).symm : X → M))
      (P.imagField ∘ ((site.chart owner).symm : X → M)) K) :
    let price : ℝ := harmonicObservedMovementFactor grade (site.transition grade) freq * K
    ∀ b z, z ∈ site.obs b →
      NativePacketBound (site.chart b) z (grade + 2) site.δ P.realField
        (if (site.chart b).symm z ∈ room then price else 0) ∧
      NativePacketBound (site.chart b) z (grade + 2) site.δ P.imagField
        (if (site.chart b).symm z ∈ room then price else 0) := by
  intro price b z hz
  let η : Pos := ⟨(u : ℝ) ^ 2, sq_pos_of_pos u.property⟩
  have hη1 : (η : ℝ) ≤ 1 := by
    change (u : ℝ) ^ 2 ≤ 1
    nlinarith only [hu1, u.property]
  obtain ⟨hReJet, hImJet⟩ := slowPair_to_fast_jets hu1 hf op paid
  have hratio : max 1 (site.δ / (η : ℝ)) ≤ 2 := by
    refine max_le (by norm_num) ?_
    exact (div_le_iff₀ η.property).mpr hclock
  have hpow : (max 1 (site.δ / (η : ℝ))) ^ (grade + 2) ≤ (2 : ℝ) ^ (grade + 2) :=
    pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hratio (grade + 2)
  have hdiv : ((u : ℝ) ^ 2 * (harmonicFastEnvelopeFactor grade freq * K)) / (η : ℝ) =
      harmonicFastEnvelopeFactor grade freq * K := by
    change ((u : ℝ) ^ 2 * _) / (u : ℝ) ^ 2 = _
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 u.property.ne')
  have hT0 : 0 ≤ site.transition grade :=
    zero_le_one.trans (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside grade).1
  have hpt0 : 0 ≤ packetTransitionPrice (site.transition grade) (grade + 2) := by
    unfold packetTransitionPrice
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hfast0 : 0 ≤ harmonicFastEnvelopeFactor grade freq * K :=
    mul_nonneg (harmonicFastEnvelopeFactor_nonneg grade freq) hK0
  have hle :
      packetTransitionPrice (site.transition grade) (grade + 2) *
        ((max 1 (site.δ / (η : ℝ))) ^ (grade + 2) *
          (((u : ℝ) ^ 2 * (harmonicFastEnvelopeFactor grade freq * K)) / (η : ℝ))) ≤ price := by
    rw [hdiv]
    unfold price harmonicObservedMovementFactor
    rw [mul_assoc (packetTransitionPrice (site.transition grade) (grade + 2)),
      mul_assoc ((2 : ℝ) ^ (grade + 2))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hfast0) hpt0
  have hprice0 : 0 ≤ price :=
    mul_nonneg (harmonicObservedMovementFactor_nonneg grade hT0 freq) hK0
  have hReObs := site.harmonic_observed_native owner P.realSmooth
    (subset_union_left.trans (hsupp.trans hwin)) hη1 hReJet
    (fun b' z' _ hit ↦ hinDom ⟨(site.chart b').symm z', hsupp (Or.inl hit), rfl⟩) b z hz
  have hImObs := site.harmonic_observed_native owner hImSmooth
    (subset_union_right.trans (hsupp.trans hwin)) hη1 hImJet
    (fun b' z' _ hit ↦ hinDom ⟨(site.chart b').symm z', hsupp (Or.inr hit), rfl⟩) b z hz
  have hmono {f : M → Y} {c₁ c₂ : ℝ} (h : NativePacketBound (site.chart b) z (grade + 2) site.δ f c₁)
      (h12 : c₁ ≤ c₂) : NativePacketBound (site.chart b) z (grade + 2) site.δ f c₂ :=
    ⟨h.1.trans h12, fun k hk ↦ (h.2 k hk).trans h12⟩
  constructor
  · by_cases hmem : (site.chart b).symm z ∈ room
    · rw [ite_eq_left hmem]
      by_cases hts : (site.chart b).symm z ∈ tsupport P.realField
      · rw [ite_eq_left hts] at hReObs
        exact hmono hReObs (by simpa only [Nat.add_sub_cancel] using hle)
      · rw [ite_eq_right hts] at hReObs
        exact hmono hReObs hprice0
    · rw [ite_eq_right hmem]
      have hts : (site.chart b).symm z ∉ tsupport P.realField := fun h ↦ hmem (hsupp (Or.inl h))
      rwa [ite_eq_right hts] at hReObs
  · by_cases hmem : (site.chart b).symm z ∈ room
    · rw [ite_eq_left hmem]
      by_cases hts : (site.chart b).symm z ∈ tsupport P.imagField
      · rw [ite_eq_left hts] at hImObs
        exact hmono hImObs (by simpa only [Nat.add_sub_cancel] using hle)
      · rw [ite_eq_right hts] at hImObs
        exact hmono hImObs hprice0
    · rw [ite_eq_right hmem]
      have hts : (site.chart b).symm z ∉ tsupport P.imagField := fun h ↦ hmem (hsupp (Or.inr h))
      rwa [ite_eq_right hts] at hImObs

omit [T2Space M] [CompactSpace M] [Fintype idx] [DecidableEq idx] in
/-- Orientation-safe demodulated velocity jets for `fullIntegerVelocityOperators` on `domain`:
handles **both** `letter = +Finsupp.single key k` AND `letter = -Finsupp.single key k`!
For `-row`, orienting `p_oriented := ⟨posMode.realField, -posMode.imagField, posMode.realSmooth⟩`
cancels the negative carrier cleanly with ZERO extra loss. -/
theorem slowPair_to_historyModeVelocity_jets
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (owner : idx) {grade : ℕ}
    (key : Key) (k : ℤ) (hk : 0 < k) (letter : Key →₀ ℤ)
    (horient : letter = Finsupp.single key k ∨ letter = -Finsupp.single key k)
    (u : Pos) (hu1 : (u : ℝ) ≤ 1)
    (c : X) (ξ : StrongDual ℝ X) {freq : ℝ≥0} (hf : ‖ξ‖ ≤ (freq : ℝ))
    {domain : Set X} (op : IsOpen domain) (htarget : domain ⊆ (site.chart owner).target)
    (hpulse : (k : ℝ) * (u : ℝ) ^ 2 = 2 * wave key)
    (haff : ∀ x ∈ domain, (site.withMaterialPhases phase wave).phase owner key x = ξ (x - c))
    (posMode : QuarticModeField n M) {K : ℝ} (hK0 : 0 ≤ K)
    (paid : SlowPair (grade + 2) u c ξ domain
      (posMode.realField ∘ ((site.chart owner).symm : X → M))
      (posMode.imagField ∘ ((site.chart owner).symm : X → M)) K)
    (W : QuarticWeight n M) (lab : Fin W.count → (Key →₀ ℤ)) (a : Fin W.count)
    (hlab : lab a = letter)
    (hreal : W.realField a = posMode.realField)
    (himag : W.imagField a = if letter = Finsupp.single key k then posMode.imagField else -posMode.imagField) :
    let live := site.withMaterialPhases phase wave
    let e := site.chart owner
    let T := WeightCarrierTable.integer W lab (live.phase owner) (live.wavelength owner)
    let fee := (harmonicVelocityFactor grade freq : ℝ) * K
    ForcingJet (grade + 2) u domain domain (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).1) fee ∧
    ForcingJet (grade + 2) u domain domain (fun x ↦ (fullIntegerVelocityOperators T e x (some a)).2) fee := by
  intro live e T fee
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart owner) (site.center owner) site.scale
  have hfee_eq : (1 + (2 : ℝ) ^ (grade + 2) * (2 * (freq : ℝ))) * K = fee := by
    unfold fee harmonicVelocityFactor
    push_cast
    ring
  obtain ⟨hposPhase, hnegPhase⟩ :=
    materialIntegerPhase_single_orientations key k hk (live.phase owner) (live.wavelength owner)
      u c ξ hpulse haff
  by_cases hpos : letter = Finsupp.single key k
  · obtain ⟨A, B, hA, hB, hrep⟩ := paid
    have htabPhase : EqOn (T.phase a) (doubleVisitPhase u c ξ) domain := by
      intro x hx
      change materialIntegerPhase (lab a) (live.phase owner) (live.wavelength owner) x = _
      rw [hlab, hpos]
      exact hposPhase hx
    have hrot : ∀ x ∈ domain,
        W.realField a (e.symm x) = (doubleVisitPhase u c ξ x).re • A x + (-(doubleVisitPhase u c ξ x).im) • B x ∧
        W.imagField a (e.symm x) = (doubleVisitPhase u c ξ x).im • A x + (doubleVisitPhase u c ξ x).re • B x := by
      intro x hx
      rw [hreal, himag, ite_eq_left hpos]
      exact hrep x hx
    have hres := registered_fine_slow_table T e he a c u ξ hf hK0 hu1 op htarget A B hA hB htabPhase hrot
    rw [hfee_eq] at hres
    exact hres
  · have hneg : letter = -Finsupp.single key k := horient.resolve_left hpos
    obtain ⟨A, B, hA, hB, hrep⟩ := slowPair_neg_imag op paid
    have hnf : ‖-ξ‖ ≤ (freq : ℝ) := by rwa [norm_neg]
    have htabPhase : EqOn (T.phase a) (doubleVisitPhase u c (-ξ)) domain := by
      intro x hx
      change materialIntegerPhase (lab a) (live.phase owner) (live.wavelength owner) x = _
      rw [hlab, hneg]
      exact hnegPhase hx
    have hrot : ∀ x ∈ domain,
        W.realField a (e.symm x) = (doubleVisitPhase u c (-ξ) x).re • A x + (-(doubleVisitPhase u c (-ξ) x).im) • B x ∧
        W.imagField a (e.symm x) = (doubleVisitPhase u c (-ξ) x).im • A x + (doubleVisitPhase u c (-ξ) x).re • B x := by
      intro x hx
      rw [hreal, himag, ite_eq_right hpos]
      exact hrep x hx
    have hres := registered_fine_slow_table T e he a c u (-ξ) hnf hK0 hu1 op htarget A B hA hB htabPhase hrot
    rw [hfee_eq] at hres
    exact hres

omit [T2Space M] [CompactSpace M] [DecidableEq idx] in
/-- Pull back an owner-chart real strain defect `ForcingJet grade ⟨d^2, _⟩ domain (own '' room) err E`
(the exact output of `SpatialProjectedRetune.owner_retuned_strain` / `registered_terminal_real_strain`)
to EVERY observing chart `(b, z ∈ site.obs b)` with `(site.chart b).symm z ∈ room`, producing
`QuarticModeGerm` at width `site.δ ≤ d^2` with cost `(forcingTransitionPrice (site.transition grade) grade * E) * (‖v₁‖ * ‖v₂‖)`. -/
theorem owner_strain_pullback_to_modeGerm
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (site : MixedPhysicalSite Key idx n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (owner : idx) (row : Key →₀ ℤ) (mask : X → ℝ)
    (P : QuarticModeField n M) {grade : ℕ} {d : Pos}
    (hd1 : (d : ℝ) ≤ 1) (hδle : site.δ ≤ (d : ℝ) ^ 2)
    {w : ℝ} (hw : w ≠ 0)
    {domain : Set X} (opDom : IsOpen domain) (htarget : domain ⊆ (site.chart owner).target)
    {room : Set M} (hwin : room ⊆ site.window owner)
    (hinDom : (site.chart owner) '' room ⊆ domain)
    (err : X → ChartForm X) {E : ℝ}
    (hdefect :
      let live := site.withMaterialPhases phase wave
      let e := live.chart owner
      let k := fun W : MixedPhysicalWeight Key n M ↦ W.carriers (live.phase owner) (live.wavelength owner)
      let rows := quarticFoldedSourceRows j (k U) (k V) (k Z) e e row i mask
      let carrier := materialIntegerPhase row (live.phase owner) (live.wavelength owner)
      ∀ y ∈ domain, ∀ v₁ v₂ : X,
        quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) site.σ site.reference P.realField) y -
          (carrier y * integerReturnPrincipal j rows v₁ v₂ y).re = err y v₁ v₂)
    (hjet : ForcingJet grade ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.property⟩ domain
      ((site.chart owner) '' room) err E)
    (b : idx) (z : X) (hz : z ∈ site.obs b) (hmem : (site.chart b).symm z ∈ room) :
    let live := site.withMaterialPhases phase wave
    let e := live.chart owner
    let ob := live.chart b
    let k := fun W : MixedPhysicalWeight Key n M ↦ W.carriers (live.phase owner) (live.wavelength owner)
    let rows := quarticFoldedSourceRows j (k U) (k V) (k Z) e e row i mask
    let carrier := materialIntegerPhase row (live.phase owner) (live.wavelength owner)
    let obsCarrier := materialIntegerPhase row (live.phase b) (live.wavelength b)
    let raw := fun v₁ v₂ y ↦ observedIntegerCarrier e ob e.target carrier y *
      observedIntegerPrincipal e ob e.target (integerReturnPrincipal j rows) v₁ v₂ y
    let obsPrincipal := fun v₁ v₂ y ↦ (obsCarrier y)⁻¹ * raw v₁ v₂ y
    ∀ deg ≤ grade, ∀ v₁ v₂ : X,
      Nonempty (QuarticModeGerm P site.reference ob v₁ v₂ z deg site.σ site.δ w
        ((forcingTransitionPrice (site.transition grade) grade * E) * (‖v₁‖ * ‖v₂‖))
        obsCarrier (obsPrincipal v₁ v₂)) := by
  intro live e ob k rows carrier obsCarrier raw obsPrincipal deg hdeg v₁ v₂
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart owner) (site.center owner) site.scale
  have hob : ob ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart b) (site.center b) site.scale
  have hz_tgt : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) (site.center b) site.scale hz
  have hmem_win : ob.symm z ∈ site.window owner := hwin hmem
  have hmem_src : ob.symm z ∈ e.source := site.inside owner hmem_win
  let R : X → X := (e : M → X) ∘ (ob.symm : X → M)
  let O_ov : Set X := ob.target ∩ (ob.symm : X → M) ⁻¹' e.source
  have opOv : IsOpen O_ov := ob.isOpen_inter_preimage_symm e.open_source
  have hregR : ContDiffOn ℝ ∞ R O_ov := maximalTransition_contDiffOn he hob
  let O : Set X := O_ov ∩ R ⁻¹' domain
  have opO : IsOpen O := hregR.continuousOn.isOpen_inter_preimage opOv opDom
  have hzO : z ∈ O := ⟨⟨hz_tgt, hmem_src⟩, hinDom ⟨ob.symm z, hmem, rfl⟩⟩
  have hmaps : MapsTo R O domain := fun _ hy ↦ hy.2
  have hT := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside grade
  have hT0 : 0 ≤ site.transition grade := zero_le_one.trans hT.1
  let δ_d : Pos := ⟨(d : ℝ) ^ 2, sq_pos_of_pos d.property⟩
  have hδd1 : (δ_d : ℝ) ≤ 1 := by
    change (d : ℝ) ^ 2 ≤ 1
    nlinarith only [hd1, d.property]
  have htrans : ∀ y ∈ ({z} : Set X), ∀ l : ℕ, 1 ≤ l → l ≤ grade + 1 →
      ‖iteratedFDeriv ℝ l R y‖ ≤ (site.transition grade) ^ l := by
    intro y hy l hlo hhi
    rw [mem_singleton_iff.mp hy]
    exact hT.2 site.center site.scale site.smallScale owner b z hz hmem_win l hlo (by omega)
  have hjetZ : ForcingJet grade δ_d domain (R '' ({z} : Set X)) err E := by
    rw [Set.image_singleton]
    refine ⟨hjet.smooth, hjet.budget.1, hjet.budget.2.1, ?_⟩
    intro l hl y hy
    rw [mem_singleton_iff.mp hy]
    exact hjet.budget.2.2 l hl (e (ob.symm z)) ⟨ob.symm z, hmem, rfl⟩
  have hpull := ForcingJet.pullback opDom opO (singleton_subset_iff.mpr hzO) R
    (hregR.mono inter_subset_left) hmaps hδd1 (site.transition grade) hT0 htrans hjetZ
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  let δ_site : Pos := ⟨site.δ, hδpos⟩
  have hshrunk : ForcingJet deg δ_site O {z}
      (fun y ↦ (err (R y)).bilinearComp (fderiv ℝ R y) (fderiv ℝ R y))
      (forcingTransitionPrice (site.transition grade) grade * E) := by
    have hle1 : (δ_site : ℝ) / (δ_d : ℝ) ≤ 1 := (div_le_one δ_d.property).mpr hδle
    simpa only [max_eq_left hle1, one_pow, one_mul] using
      hpull.change_width (v := δ_site) hdeg Subset.rfl Subset.rfl
  have hc_nz : ∀ y ∈ ob.target, obsCarrier y ≠ 0 := fun y _ ↦
    norm_ne_zero_iff.mp ((materialIntegerPhase_unit row (live.phase b) (live.wavelength b) y).trans_ne one_ne_zero)
  refine QuarticModeGerm.of_registered_real_error P site.reference ob v₁ v₂ z deg site.σ site.δ w
    ((forcingTransitionPrice (site.transition grade) grade * E) * (‖v₁‖ * ‖v₂‖))
    obsCarrier (obsPrincipal v₁ v₂) (mul_ne_zero site.scale.property.ne' site.slope_ne) hw hz_tgt hc_nz ?_
  have hval_eq : EqOn (fun y ↦
      deriv (fun t : ℝ ↦ quarticPacketComponent ob v₁ v₂
        (inducedMetric (I := IM) (fun x ↦ site.reference x + t • P.realField x)) y) 0 / site.σ -
      (obsCarrier y * obsPrincipal v₁ v₂ y).re)
      (fun y ↦ (err (R y)).bilinearComp (fderiv ℝ R y) (fderiv ℝ R y) v₁ v₂) O := by
    intro y hy
    have hpath : deriv (fun t : ℝ ↦ quarticPacketComponent ob v₁ v₂
        (inducedMetric (I := IM) (fun x ↦ site.reference x + t • P.realField x)) y) 0 / site.σ =
        quarticPacketComponent ob v₁ v₂ (linearStrain (I := IM) site.σ site.reference P.realField) y := by
      change deriv (fun t : ℝ ↦ inducedMetric (I := IM) (fun x ↦ site.reference x + t • P.realField x)
        (ob.symm y) (inverseChartTangent ob y v₁) (inverseChartTangent ob y v₂)) 0 / site.σ = _
      rw [deriv_actual_metric_path site.reference P.realField site.smooth P.realSmooth]
      change metricCrossTerm (I := IM) site.reference P.realField (ob.symm y)
          (inverseChartTangent ob y v₁) (inverseChartTangent ob y v₂) / site.σ =
        site.σ⁻¹ * metricCrossTerm (I := IM) site.reference P.realField (ob.symm y)
          (inverseChartTangent ob y v₁) (inverseChartTangent ob y v₂)
      rw [div_eq_inv_mul]
    have htr_lin :
        quarticPacketComponent ob v₁ v₂ (linearStrain (I := IM) site.σ site.reference P.realField) y =
        quarticPacketComponent e (fderiv ℝ R y v₁) (fderiv ℝ R y v₂)
          (linearStrain (I := IM) site.σ site.reference P.realField) (R y) :=
      quarticPacketComponent_chart_transition e ob he hob
        (linearStrain (I := IM) site.σ site.reference P.realField) y v₁ v₂ hy.1.1 hy.1.2
    have hprod : obsCarrier y * obsPrincipal v₁ v₂ y = raw v₁ v₂ y := by
      dsimp only [obsPrincipal]
      rw [← mul_assoc, mul_inv_cancel₀ (hc_nz y hy.1.1), one_mul]
    have hov : y ∈ integerModeSolveOverlap e ob e.target :=
      ⟨⟨hy.1.1, hy.1.2⟩, htarget hy.2⟩
    have hraw_eq : raw v₁ v₂ y =
        carrier (R y) * integerReturnPrincipal j rows (fderiv ℝ R y v₁) (fderiv ℝ R y v₂) (R y) := by
      simp only [raw, observedIntegerCarrier, observedIntegerPrincipal, ite_eq_left hov, R, comp_apply]
    dsimp only
    rw [hpath, htr_lin, hprod, hraw_eq]
    exact hdefect (R y) hy.2 (fderiv ℝ R y v₁) (fderiv ℝ R y v₂)
  have hscalar : ForcingJet deg δ_site O {z}
      (fun y ↦ (err (R y)).bilinearComp (fderiv ℝ R y) (fderiv ℝ R y) v₁ v₂)
      ((forcingTransitionPrice (site.transition grade) grade * E) * (‖v₁‖ * ‖v₂‖)) := by
    have hsm : ContDiffOn ℝ ∞ (fun y ↦ (err (R y)).bilinearComp (fderiv ℝ R y) (fderiv ℝ R y) v₁ v₂) O :=
      ((hshrunk.smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
    refine ⟨hsm, hsm.of_le (by simp),
      mul_nonneg hshrunk.budget.2.1 (mul_nonneg (norm_nonneg v₁) (norm_nonneg v₂)), ?_⟩
    intro l hl y hy
    have hat : ContDiffAt ℝ l (fun x ↦ (err (R x)).bilinearComp (fderiv ℝ R x) (fderiv ℝ R x)) y :=
      (hshrunk.smooth.contDiffAt (opO.mem_nhds (by rw [mem_singleton_iff.mp hy]; exact hzO))).of_le (by simp)
    have hbi := bilinear_coefficient_jet_norm_le hat v₁ v₂
    calc
      (δ_site : ℝ) ^ l * ‖iteratedFDeriv ℝ l
          (fun x ↦ (err (R x)).bilinearComp (fderiv ℝ R x) (fderiv ℝ R x) v₁ v₂) y‖
          ≤ (δ_site : ℝ) ^ l * (‖iteratedFDeriv ℝ l
              (fun x ↦ (err (R x)).bilinearComp (fderiv ℝ R x) (fderiv ℝ R x)) y‖ * ‖v₁‖ * ‖v₂‖) :=
            mul_le_mul_of_nonneg_left hbi (pow_nonneg hδpos.le _)
      _ = ((δ_site : ℝ) ^ l * ‖iteratedFDeriv ℝ l
            (fun x ↦ (err (R x)).bilinearComp (fderiv ℝ R x) (fderiv ℝ R x)) y‖) * (‖v₁‖ * ‖v₂‖) := by ring
      _ ≤ (forcingTransitionPrice (site.transition grade) grade * E) * (‖v₁‖ * ‖v₂‖) :=
            mul_le_mul_of_nonneg_right (hshrunk.budget.2.2 l hl y hy)
              (mul_nonneg (norm_nonneg v₁) (norm_nonneg v₂))
  have hcongr := ForcingJet.congr opO (singleton_subset_iff.mpr hzO) hscalar hval_eq
  refine ⟨⟨O, opO, hzO, hcongr.budget.1 z hzO, ?_⟩⟩
  rw [iteratedFDerivWithin_of_isOpen deg opO hzO]
  exact hcongr.budget.2.2 deg le_rfl z (mem_singleton z)

end OrientationAndPullback

/-! ## Section 3: Concrete Pre-State Cap Plug-In to `Neon2UnifiedBudget.exists_unified_fourth_budget_cap` -/

section UnifiedPrestateCap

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
  (collar : MaterialPhaseCollar ag geometry.window)

/-- **Concrete Unified Pre-State Cap with ZERO free `(fixed₀, growth₀, fixed₁, growth₁)` parameters.**
Instantiates `Neon2UnifiedBudget.exists_unified_fourth_budget_cap` directly with:
- `fixed₀ := prestateHarmonicFixed n r m 0 freq (K_slow 0)`, `growth₀ := 3`
- `fixed₁ := prestateHarmonicFixed n r m 1 freq (K_slow 1)`, `growth₁ := 3`
and intersects with pre-state gates funding:
- `√(h^(blockExponent r)) ≤ 1 / 2` (so every harmonic scale satisfies `u ≤ 1`),
- ALL single-letter movement bills for stages `i = 0, 1, 2` via `historyFineCellRate`,
- ALL single-letter error bills for stages `i = 0, 1, 2` via `historyFineCellRate` and `γ_err i`. -/
theorem exists_unified_single_letter_fourth_budget_cap
    {Tag : Type*} [Fintype Tag]
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
    {rawPos : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test} {required : HistoryFloor}
    {r k : ℕ} {plan : SpatialGridPriceBook}
    (receipt : MenuReceipt (q := q) j dual basis ag geometry collar orders loss minimum rawPos metric
      menu required r k plan)
    (hsec : ((8 * (quarticFeedbackBase (samplingGrade r) (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0) ≤
      (loss r).secondLoss)
    (freq : ℝ≥0) (K_slow C_err : Fin 3 → ℝ≥0) (γ_err : Fin 3 → ℝ)
    (hγ :
      let P := samplingAt (q := q) j dual basis ag geometry plan r
      ∀ i : Fin 3, 9 / 8 + ((plan.seed r).primaryCount.loss : ℝ) * (P.β + P.η) < γ_err i)
    (ε_err : Pos) :
    let m := samplingGrade r
    let depth := nativeGridFeedbackDepth n r
    let rawRates := fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let R := fun i : Fin 3 ↦ (rawRates i).buffered
    let base := compactSplitBook (plan.seed r)
    let fixed₀ := prestateHarmonicFixed n r m 0 freq (K_slow 0)
    let fixed₁ := prestateHarmonicFixed n r m 1 freq (K_slow 1)
    let middle := unifiedMiddleBook (q := q) j dual basis ag geometry r m rawRates base fixed₀ prestateDrivenGrowth
    let last := unifiedLastBook (q := q) j dual basis ag geometry r m rawRates base fixed₀ prestateDrivenGrowth fixed₁ prestateDrivenGrowth
    let stageBook : Fin 3 → NativeGridSeedCosts := ![base, middle, last]
    let par := fun K : NativeGridSeedCosts ↦
      pricedGridParameters (κ := Key) (q := q) j dual basis ag geometry r m rawRates K
    let book := fun K : NativeGridSeedCosts ↦
      prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M) j dual basis m depth R
        (K.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m)
        (nativeGridCountRate idx n)
    let P := samplingAt (q := q) j dual basis ag geometry plan r
    let fraction := fundedFraction j dual basis ag geometry collar plan r
    let amount := historyFineWeightQuote (q := q) j dual basis ag geometry r m rawRates
    let quote := max 1 (max (amount base) (max (amount middle) (amount last)))
    let fourthRate := quarticGramSeedRate (quarticFeedbackSourceOrder m depth 2)
      ((book last).2 0) ((book last).2 1) ((book last).2 2) 2
    let cntRate := historyFineCellRate idx n
      ((plan.seed r).physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m).primaryCount
    let T_atlas := fun i : Fin 3 ↦
      ag.integerPacketTransitionCost geometry.window geometry.closed geometry.inside
        (quarticFeedbackBase m depth i)
    -- Parameter & book invariants
    par last = P ∧ par middle = P ∧ par base = P ∧
    (∀ i : Fin 3, par (stageBook i) = P) ∧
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
     let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m depth 0) fixed₀ prestateDrivenGrowth
     (book middle).2 1 =
       (base.mean 0).plus ((ForcingSeedRate.fixed (prices₀.chart 0)).times ((cnt₀.times rate₀).plus many₀))) ∧
    (let prices₁ := middle.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m
     let word₁ := (prepaidGridReturn (κ := Key) («ι» := idx) (q := q) (M := M)
       j dual basis (R 1) (quarticFeedbackBase m depth 1) depth (prices₁.det 1)).2
     let src₁ := ((book middle).1 1).positiveRate
     let many₁ := mixedActiveSeedRate 3 prices₁.primaryCount (ForcingSeedRate.fixed (nativeGridCountRate idx n))
       (src₁.times word₁)
     let cnt₁ := historyFineCellRate idx n prices₁.primaryCount
     let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m depth 1) fixed₁ prestateDrivenGrowth
     (book last).2 2 =
       (middle.mean 1).plus ((ForcingSeedRate.fixed (prices₁.chart 1)).times ((cnt₁.times rate₁).plus many₁))) ∧
    -- Single unified pre-state amplitude cap
    ∃ cap : Pos, (cap : ℝ) < 1 ∧
      (cap : ℝ) ≤ fundedCap (q := q) j dual basis ag geometry collar plan r ∧
      (∀ K, K = plan.seed r ∨ K = base ∨ K = middle ∨ K = last →
        (cap : ℝ) ≤ pricedGridAmplitudeCap (κ := Key) (q := q) j dual basis ag geometry r m rawRates K fraction) ∧
      amount base ≤ quote ∧ amount middle ≤ quote ∧ amount last ≤ quote ∧
      ∀ h : ℝ, 0 < h → h ≤ (cap : ℝ) →
        h ≤ fundedCap (q := q) j dual basis ag geometry collar plan r ∧
        Real.sqrt (h ^ (blockExponent r)) ≤ 1 / 2 ∧
        (∀ coeff gain : ℝ, coeff ≤ quote → 1 / 40 ≤ gain → coeff * h ^ gain ≤ 1) ∧
        (∀ i : Fin 3,
          ((plan.seed r).meanMovement i : ℝ) * h ^ (1 / 40 : ℝ) ≤ 3 ∧
          ((plan.seed r).meanError i : ℝ) * h ^ (ε_err : ℝ) ≤ 3) ∧
        (fourthRate.coefficient : ℝ) * h ^ (blockExponent r / 64) ≤ 1 ∧
        (∀ i : Fin 3,
          let grade := quarticFeedbackBase m depth i
          let src := ((book (stageBook i)).1 i).positiveRate
          let C_mov := harmonicObservedMovementFactor grade (T_atlas i) freq * (K_slow i : ℝ)
          let C_tr := forcingTransitionPrice (T_atlas i) grade
          ((cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * h ^ (1 / 80 : ℝ) ≤ 1 ∧
          ((cntRate.coefficient : ℝ) * C_tr * (C_err i : ℝ)) *
            h ^ (γ_err i - 9 / 8 - (cntRate.loss : ℝ) * (P.β + P.η)) ≤ 1) := by
  intro m depth rawRates R base fixed₀ fixed₁ middle last stageBook par book P fraction amount quote
    fourthRate cntRate T_atlas
  obtain ⟨hparLast, hparMid, hparBase, _, _, _, _, hallInvar, hmidOut, hlastOut,
    cap₀, hcap₀Lt1, hcap₀Fund, hcap₀Entry, hAbase, hAmid, hAlast, hcap₀Spec⟩ :=
    exists_unified_fourth_budget_cap (q := q) j dual basis ag geometry collar receipt hsec
      fixed₀ prestateDrivenGrowth fixed₁ prestateDrivenGrowth
      (prestateDrivenGrowth_le_budget n r) (prestateDrivenGrowth_le_budget n r) ε_err
  -- Gate for √(h^(blockExponent r)) ≤ 1 / 2  <=>  4 * h^(blockExponent r) ≤ 1
  obtain ⟨capMesh, _, hMeshPaid⟩ := pow_gate_one (C := 4) (blockExponent_pos r)
  -- Movement bill gates for i = 0, 1, 2
  let M_mov : Fin 3 → ℝ := fun i ↦
    (cntRate.coefficient : ℝ) *
      (harmonicObservedMovementFactor (quarticFeedbackBase m depth i) (T_atlas i) freq * (K_slow i : ℝ)) *
      ((((book (stageBook i)).1 i).positiveRate.coefficient : ℝ))
  let M_mov_max : ℝ := max (M_mov 0) (max (M_mov 1) (M_mov 2))
  obtain ⟨capMov, _, hMovPaid⟩ := pow_gate_one (C := M_mov_max) (by norm_num : (0 : ℝ) < 1 / 80)
  -- Error bill gates for i = 0, 1, 2
  have hcntLoss : (cntRate.loss : ℝ) = ((plan.seed r).primaryCount.loss : ℝ) := by
    change ((0 + (plan.seed r).primaryCount.loss : ℝ≥0) : ℝ) = _
    rw [zero_add]
  have hgap : ∀ i : Fin 3, 0 < γ_err i - 9 / 8 - (cntRate.loss : ℝ) * (P.β + P.η) := by
    intro i
    rw [hcntLoss]
    linarith only [hγ i]
  let M_err : Fin 3 → ℝ := fun i ↦
    (cntRate.coefficient : ℝ) *
      forcingTransitionPrice (T_atlas i) (quarticFeedbackBase m depth i) * (C_err i : ℝ)
  obtain ⟨capErr0, _, hErr0⟩ := pow_gate_one (C := M_err 0) (hgap 0)
  obtain ⟨capErr1, _, hErr1⟩ := pow_gate_one (C := M_err 1) (hgap 1)
  obtain ⟨capErr2, _, hErr2⟩ := pow_gate_one (C := M_err 2) (hgap 2)
  let capVal : ℝ := min (cap₀ : ℝ) (min (capMesh : ℝ) (min (capMov : ℝ)
    (min (capErr0 : ℝ) (min (capErr1 : ℝ) (capErr2 : ℝ)))))
  have hcapPos : 0 < capVal :=
    lt_min cap₀.property (lt_min capMesh.property (lt_min capMov.property
      (lt_min capErr0.property (lt_min capErr1.property capErr2.property))))
  let cap : Pos := ⟨capVal, hcapPos⟩
  have hle0 : (cap : ℝ) ≤ (cap₀ : ℝ) := min_le_left _ _
  have hleMesh : (cap : ℝ) ≤ (capMesh : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hleMov : (cap : ℝ) ≤ (capMov : ℝ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hleErr0 : (cap : ℝ) ≤ (capErr0 : ℝ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hleErr1 : (cap : ℝ) ≤ (capErr1 : ℝ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hleErr2 : (cap : ℝ) ≤ (capErr2 : ℝ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hparStage : ∀ i : Fin 3, par (stageBook i) = P := by
    intro i
    fin_cases i
    · exact hparBase
    · exact hparMid
    · exact hparLast
  refine ⟨hparLast, hparMid, hparBase, hparStage, hallInvar, hmidOut, hlastOut,
    cap, hle0.trans_lt hcap₀Lt1, hle0.trans hcap₀Fund,
    fun K hK ↦ hle0.trans (hcap₀Entry K hK), hAbase, hAmid, hAlast, ?_⟩
  intro h hp hle
  obtain ⟨hF, hG, hC, hGr⟩ := hcap₀Spec h hp (hle.trans hle0)
  have hmesh_half : Real.sqrt (h ^ blockExponent r) ≤ 1 / 2 := by
    have h4 := hMeshPaid h hp (hle.trans hleMesh)
    have hsq : h ^ blockExponent r ≤ (1 / 2 : ℝ) ^ 2 := by linarith only [h4]
    calc
      Real.sqrt (h ^ blockExponent r) ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  refine ⟨hF, hmesh_half, hG, hC, hGr, ?_⟩
  intro i
  have hmov_i : M_mov i ≤ M_mov_max := by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · exact (mul_le_mul_of_nonneg_right hmov_i (Real.rpow_nonneg hp.le _)).trans
      (hMovPaid h hp (hle.trans hleMov))
  · fin_cases i
    · exact hErr0 h hp (hle.trans hleErr0)
    · exact hErr1 h hp (hle.trans hleErr1)
    · exact hErr2 h hp (hle.trans hleErr2)

/-- Concrete specialization plugging `prestateDrivenSlowPrice` directly from
`registeredFineSlowLiftPrice` and `registeredTerminalDrive` into
`exists_unified_single_letter_fourth_budget_cap` (demonstrating zero free harmonic constants). -/
theorem exists_unified_driven_harmonic_fourth_cap
    {Tag : Type*} [Fintype Tag]
    {orders : ℕ → SamplingOrders} {loss : ℕ → SamplingLosses Test} {minimum : ℕ → ℝ}
    {rawPos : ℕ → Pos} {metric : Pos} {menu : HistoryMenu Tag Test} {required : HistoryFloor}
    {r k : ℕ} {plan : SpatialGridPriceBook}
    (receipt : MenuReceipt (q := q) j dual basis ag geometry collar orders loss minimum rawPos metric
      menu required r k plan)
    (hsec : ((8 * (quarticFeedbackBase (samplingGrade r) (nativeGridFeedbackDepth n r) 0 + 3) : ℕ) : ℝ≥0) ≤
      (loss r).secondLoss)
    (dim : ℕ) (cG G₀ Cχ Bβ B₁ invoice : ℝ) (freq : ℝ≥0)
    (L : ℕ) (cost_d feed_d : Fin (L + 1) → ℝ)
    (C_err : Fin 3 → ℝ≥0) (γ_err : Fin 3 → ℝ)
    (hγ :
      let P := samplingAt (q := q) j dual basis ag geometry plan r
      ∀ i : Fin 3, 9 / 8 + ((plan.seed r).primaryCount.loss : ℝ) * (P.β + P.η) < γ_err i)
    (ε_err : Pos) :
    let m := samplingGrade r
    let K_slow : Fin 3 → ℝ≥0 := fun i ↦
      prestateDrivenSlowPrice j dim r m i cG G₀ Cχ (freq : ℝ) Bβ B₁ invoice L cost_d feed_d
    let fixed₀ := prestateHarmonicFixed n r m 0 freq (K_slow 0)
    let fixed₁ := prestateHarmonicFixed n r m 1 freq (K_slow 1)
    let rawRates := fun i : Fin 3 ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
    let base := compactSplitBook (plan.seed r)
    let last := unifiedLastBook (q := q) j dual basis ag geometry r m rawRates base
      fixed₀ prestateDrivenGrowth fixed₁ prestateDrivenGrowth
    let depth := nativeGridFeedbackDepth n r
    let R := fun i : Fin 3 ↦ (rawRates i).buffered
    let bookLast := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M) j dual basis m depth R
      (last.physicalAtlasPrices ag geometry.window geometry.closed geometry.inside r m)
      (nativeGridCountRate idx n)
    let fourthRate := quarticGramSeedRate (quarticFeedbackSourceOrder m depth 2)
      (bookLast.2 0) (bookLast.2 1) (bookLast.2 2) 2
    pricedGridParameters (κ := Key) (q := q) j dual basis ag geometry r m rawRates last =
      samplingAt (q := q) j dual basis ag geometry plan r ∧
    ∃ cap : Pos, (cap : ℝ) < 1 ∧
      (cap : ℝ) ≤ fundedCap (q := q) j dual basis ag geometry collar plan r ∧
      ∀ h : ℝ, 0 < h → h ≤ (cap : ℝ) →
        Real.sqrt (h ^ (blockExponent r)) ≤ 1 / 2 ∧
        (fourthRate.coefficient : ℝ) * h ^ (blockExponent r / 64) ≤ 1 := by
  intro m K_slow fixed₀ fixed₁ rawRates base last depth R bookLast fourthRate
  have hfull := exists_unified_single_letter_fourth_budget_cap (q := q) j dual basis ag geometry collar
    receipt hsec freq K_slow C_err γ_err hγ ε_err
  obtain ⟨hparLast, _, _, _, _, _, _, cap, hlt1, hfund, _, _, _, _, hspec⟩ := hfull
  exact ⟨hparLast, cap, hlt1, hfund, fun h hp hle ↦
    let ⟨_, hmesh, _, _, hgram, _⟩ := hspec h hp hle
    ⟨hmesh, hgram⟩⟩

end UnifiedPrestateCap

/-! ## Section 4: Minimal Owner-Chart PDE Receipt & Complete Producers for `history_complete_split` + `HistoryHarmonicReceipts` -/

section SingleLetterProducers

variable {n q : ℕ} {M idx Cut : Type*} {S : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx] [Fintype Cut] [DecidableEq Cut]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  (j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
  (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))

/-- The exact minimal per-slot owner-chart single-letter PDE receipt for a slot `a : Fin G.count`
with `(mixedGridLabel G.labels a).support.card ≤ 1` at stage `i : Fin 3`.
All global chart transitions, orientation flips (`+row` vs `-row`), `G.reads`, `ModeReady`,
`NativePacketBound` (both real & imag), `quarticModeBill`, room carriers, and `HistoryHarmonicReceipts`
are derived automatically from this minimal structure. -/
structure SingleLetterOwnerSolve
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
  /-- Positive-orientation solution `posMode` (automatically flipped for `-Finsupp.single key k`). -/
  posMode : QuarticModeField n M
  imagSmooth : ContMDiff IM IY ∞ posMode.imagField
  modeSupp : tsupport posMode.realField ∪ tsupport posMode.imagField ⊆ room
  /-- Minimal analytic obligation 1: owner-chart slow-envelope pair driven by `(bookₛ cost).1 i`. -/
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
      src.value site.amplitude site.δ tau i.val)
    SlowPair (grade₀ + 2) u center ξ domain
      (posMode.realField ∘ ((site.chart owner).symm : X → M))
      (posMode.imagField ∘ ((site.chart owner).symm : X → M)) speed
  /-- Minimal analytic obligation 2: owner-chart real strain defect jet (exact output of
  `SpatialProjectedRetune.owner_retuned_strain` / `registered_terminal_real_strain`). -/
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

/-- Oriented `QuarticModeField` extracted from `SingleLetterOwnerSolve`: keeps `posMode` for
`+Finsupp.single key k` and negates ONLY `imagField` for `-Finsupp.single key k`. -/
def SingleLetterOwnerSolve.orientedMode
    {site : MixedPhysicalSite Key idx n M} {phase : Key → M → ℝ} {wave : Key → ℝ}
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    {G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut}
    {r m₀ : ℕ} {rawRates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {origin : idx → X} {mesh : Pos} {cellIdx : Cut → Fin n → ℤ}
    {freq K_slow C_err : ℝ≥0} {γ_err : ℝ} {a : Fin G.count}
    (S₀ : SingleLetterOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx freq K_slow C_err γ_err a) : QuarticModeField n M :=
  if mixedGridLabel G.labels a = Finsupp.single S₀.key S₀.k then S₀.posMode
  else ⟨S₀.posMode.realField, -S₀.posMode.imagField, S₀.posMode.realSmooth⟩

omit [CompactSpace M] [DecidableEq Cut] in
theorem SingleLetterOwnerSolve.orientedMode_fields
    {site : MixedPhysicalSite Key idx n M} {phase : Key → M → ℝ} {wave : Key → ℝ}
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    {G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut}
    {r m₀ : ℕ} {rawRates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {origin : idx → X} {mesh : Pos} {cellIdx : Cut → Fin n → ℤ}
    {freq K_slow C_err : ℝ≥0} {γ_err : ℝ} {a : Fin G.count}
    (S₀ : SingleLetterOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx freq K_slow C_err γ_err a) :
    S₀.orientedMode.realField = S₀.posMode.realField ∧
    S₀.orientedMode.imagField =
      (if mixedGridLabel G.labels a = Finsupp.single S₀.key S₀.k
        then S₀.posMode.imagField else -S₀.posMode.imagField) ∧
    ContMDiff IM IY ∞ S₀.orientedMode.imagField ∧
    tsupport S₀.orientedMode.realField ∪ tsupport S₀.orientedMode.imagField ⊆ S₀.room := by
  unfold SingleLetterOwnerSolve.orientedMode
  split_ifs with h
  · exact ⟨rfl, rfl, S₀.imagSmooth, S₀.modeSupp⟩
  · refine ⟨rfl, rfl, S₀.imagSmooth.neg, ?_⟩
    simpa only [tsupport_neg] using S₀.modeSupp

/-- **Main Producer Theorem 1: Complete Single-Letter Harmonic Package for `history_complete_split`.**
For ANY stage `i : Fin 3`, given per-slot `SingleLetterOwnerSolve` receipts on the single-letter
slots of `G` and the pre-state amplitude gates from `exists_unified_single_letter_fourth_budget_cap`,
explicitly constructs `(harm, p)` and proves ALL 5 single-letter obligations of
`history_complete_split`:
1. `single`: `G.reads harm a ∧ harm.ModeReady ... grade₀ a (p a)`,
2. `one`: `quarticModeBill live i.succ grade₀ harm single`,
3. `rooms`: compact/closed room family `W` containing `tsupport (G.partition c)` and every
   `tsupport (p a).realField ∪ tsupport (p a).imagField`,
4. `imagNative`: `NativePacketBound` on `(p a).imagField` at `(grade₀ + 2)` matching `harm.packetValue`,
5. `localSupp`: conditional `tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ closure (localSourceSet ...)`
   whenever `room ⊆ closure (localSourceSet ...)`,
AND preserves the exact `orientedMode` fields needed by `single_letter_harmonic_receipts_of_owner_solves`. -/
theorem single_letter_harmonic_complete_split_package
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
      ((cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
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
      SingleLetterOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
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
  let speed : ℝ := (K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
    src.value site.amplitude site.δ tau i.val)
  let priceMov : ℝ := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * speed
  let priceErr : ℝ := forcingTransitionPrice (site.transition grade₀) grade₀ *
    ((C_err : ℝ) * site.amplitude ^ γ_err)
  have hT_ge : 1 ≤ site.transition grade₀ :=
    (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside grade₀).1
  have hT0 : 0 ≤ site.transition grade₀ := zero_le_one.trans hT_ge
  have hCmov0 : 0 ≤ harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ) :=
    mul_nonneg (harmonicObservedMovementFactor_nonneg grade₀ hT0 freq) K_slow.property
  have hCtr0 : 0 ≤ forcingTransitionPrice (site.transition grade₀) grade₀ :=
    transport_price_nn site grade₀
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hδ1 : site.δ ≤ 1 := Real.rpow_le_one site.positive.le site.small site.exponent_nonneg
  have hτ0 : 0 ≤ tau := add_nonneg par.beta_pos.le par.eta_pos.le
  have hspeed0 : 0 ≤ speed :=
    mul_nonneg K_slow.property (mul_nonneg (Real.rpow_nonneg site.positive.le _)
      (src.value_nonneg site.positive.le hδpos.le tau i.val))
  have hpm0 : 0 ≤ priceMov :=
    mul_nonneg (harmonicObservedMovementFactor_nonneg grade₀ hT0 freq) hspeed0
  have hpe0 : 0 ≤ priceErr :=
    mul_nonneg hCtr0 (mul_nonneg C_err.property (Real.rpow_nonneg site.positive.le _))
  -- Construct `p` and `harm` explicitly across all slots `a : Fin G.count`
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
  -- Helper: room ⊆ window owner and own '' room ⊆ domain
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
  -- 1. `single`: G.reads harm a ∧ ModeReady AND 4. `imagNative`
  have hsingle_and_imag : ∀ (a : Fin G.count) (ha : single a),
      G.reads harm a ∧
      harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a) ∧
      ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).imagField (harm.packetValue b z a) := by
    intro a ha
    let S₀ := solves a ha
    let row := Finsupp.single S₀.key S₀.k
    obtain ⟨hwin, hsrc, hdom⟩ := hroom_geo a ha
    obtain ⟨hre_eq, him_eq, him_sm, hsupp⟩ := S₀.orientedMode_fields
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
    have hnat_pos := slowPair_to_observed_native site S₀.owner S₀.posMode S₀.imagSmooth
      S₀.hu1 S₀.hclock S₀.hfreq S₀.openDomain S₀.modeSupp hwin hdom hspeed0 S₀.slowEnvelope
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
        have hgerm_eq : Nonempty (QuarticModeGerm (p a) site.reference (site.chart b) v₁ v₂ z deg
            site.σ site.δ (harm.wavelength a) (harm.packetError b z deg a * (‖v₁‖ * ‖v₂‖))
            (harm.carrier b a) (harm.principal b a v₁ v₂)) := by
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
        exact hgerm_eq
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
  -- 2. `one`: quarticModeBill via `history_fine_return_cells` + `G.harmonic_count`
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
    -- Loss margin for movement: (cntRate.loss + src.loss) * tau ≤ blockExponent r / 160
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
    have hmovGate' : ((cntRate.coefficient : ℝ) *
        (harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)) *
        (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1 := hmovGate
    have herrGate' : ((cntRate.coefficient : ℝ) *
        forcingTransitionPrice (site.transition grade₀) grade₀ * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * tau) ≤ 1 := herrGate
    constructor
    · rw [hsum_mov]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hpm0)
        (pow_nonneg (Real.sqrt_nonneg _) _)).trans ?_
      have hstep := single_letter_movement_bill_of_margin (i := i)
        site.positive site.small hδpos hδ1 (NNReal.coe_nonneg cntRate.coefficient) hCmov0
        (NNReal.coe_nonneg src.coefficient) hmargin hmovGate'
      refine le_trans (le_of_eq ?_) hstep
      dsimp only [live, MixedPhysicalSite.withMaterialPhases, priceMov, speed, ForcingSeedRate.value, tau]
      ring
    · intro deg _
      rw [hsum_err deg]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hpe0)
        (pow_nonneg (Real.sqrt_nonneg _) _)).trans ?_
      exact single_letter_error_bill_of_margin (i := i) site.positive site.small
        cntRate.coefficient.property hCtr0 C_err.property herrGate'
  -- 3. `rooms`: compact/closed room family via `G.exists_harmonic_rooms`
  have hrooms : ∃ W : Cut → Set M, (∀ c, IsClosed (W c)) ∧
      (∀ c, tsupport (G.partition c) ⊆ W c) ∧
      ∀ a, single a → tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ W (mixedGridCell G.labels a) := by
    obtain ⟨W, hWcl, hWpart, _, hWmodes, _⟩ :=
      G.exists_harmonic_rooms (fun a ha ↦ (solves a ha).room) (fun a ha ↦ (solves a ha).compactRoom)
    refine ⟨W, hWcl, hWpart, hWmodes p ?_⟩
    intro a ha
    rw [show p a = (solves a ha).orientedMode from dite_eq_left ha]
    exact (solves a ha).orientedMode_fields.2.2.2
  -- 5. `localSupp`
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

omit [CompactSpace M] [DecidableEq Cut] in
/-- **Main Producer Theorem 2: `HistoryHarmonicReceipts` Producer with Concrete `(fixed_t, 3)`.**
For stages `t : Fin 2` (`i = 0, 1`), given ANY `A : RegisteredSplitStage` returned by
`history_complete_split` retaining `(harm, p)` from `single_letter_harmonic_complete_split_package`,
produces `HistoryHarmonicReceipts ... (prestateHarmonicFixed n r m₀ t freq K_slow) 3` directly,
plugging straight into `history_fine_return_read` AND `exists_unified_single_letter_fourth_budget_cap`! -/
theorem single_letter_harmonic_receipts_of_owner_solves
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
      SingleLetterOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx freq K_slow C_err γ_err b)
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
  let speed : ℝ := (K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
    src.value site.amplitude site.δ tau t.val)
  let fee : ℝ := (harmonicVelocityFactor grade₀ freq : ℝ) * speed
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hspeed0 : 0 ≤ speed :=
    mul_nonneg K_slow.property (mul_nonneg (Real.rpow_nonneg site.positive.le _)
      (src.value_nonneg site.positive.le hδpos.le tau t.val))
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
  have hAlab : A.output.label a = mixedGridLabel G.labels b := by
    change mixedGridLabel A.spectrum.labels a = _
    exact hlab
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
  have hu3 : (S₀.u : ℝ) ^ 3 ≤ 1 := pow_le_one₀ S₀.u.property.le S₀.hu1
  have hfee0 : 0 ≤ fee := mul_nonneg (harmonicVelocityFactor grade₀ freq).property hspeed0
  have hcube : (S₀.u : ℝ) ^ 3 * fee ≤
      src.value site.amplitude site.δ tau t.val *
        site.amplitude ^ (-(prestateDrivenGrowth : ℝ) * tau) *
        (prestateHarmonicFixed n r m₀ t freq K_slow : ℝ) := by
    calc
      (S₀.u : ℝ) ^ 3 * fee ≤ 1 * fee := mul_le_mul_of_nonneg_right hu3 hfee0
      _ = src.value site.amplitude site.δ tau t.val *
            site.amplitude ^ (-(prestateDrivenGrowth : ℝ) * tau) *
            (prestateHarmonicFixed n r m₀ t freq K_slow : ℝ) := by
          have h3 : (prestateDrivenGrowth : ℝ) = 3 := rfl
          rw [h3]
          dsimp only [fee, speed, prestateHarmonicFixed, grade₀, depth]
          push_cast
          ring
  refine ⟨S₀.owner, S₀.domain, S₀.sample, S₀.u, fee,
    S₀.openDomain, S₀.sampleSub, S₀.targetSub,
    (Set.image_mono S₀.sampleSub).trans S₀.domainInWindow, ?_, hsuppA.trans S₀.roomInSample,
    S₀.hclock, hre_sub, him_sub, hcube⟩
  intro y hy
  rw [horig, hcell]
  exact S₀.roomInBall y (hsuppA hy)

end SingleLetterProducers

/-! ## Section 5: Stage-0 Bonus (`k = 2`, Zero Retuning `u = d`) & `owner_retuned_strain` Connection -/

section Stage0Bonus

variable {n : ℕ} {M idx : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)

omit [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M] in
private theorem physicalBand_total_mean_zero {levels : ℕ}
    (family : Fin levels → PhysicalBand n M) (s : Fin levels → ℝ) :
    (PhysicalBand.total family s).weight.mean = 0 := by
  unfold PhysicalBand.total MeanSamplingCells.weightField
  rfl

omit [Fintype idx] [DecidableEq idx] [T2Space M] [CompactSpace M] in
private theorem physicalBand_total_count {levels : ℕ}
    (family : Fin levels → PhysicalBand n M) (s : Fin levels → ℝ) :
    (PhysicalBand.total family s).weight.count = Fintype.card (PhysicalBand.Label family) := by
  unfold PhysicalBand.total MeanSamplingCells.weightField fixedLabelCells
  rfl

/-- **Stage-0 Bonus Theorem**: On `U = PhysicalBand.total family s` (which has `U.weight.mean = 0`),
EVERY active single-letter word `w` (`w.support.card ≤ 1`) at stage `0` is strictly a pure second
harmonic `± Finsupp.single (Sum.inl j.val) 2` (`k = 2`, never `± single l 1`), so its harmonic
scale is literally `registeredHarmonicScale (tune l) 2 = d` (ZERO retuning required at stage `0`!). -/
theorem stage0_single_letter_exact_double_and_no_retune
    {stage levels : ℕ} (par : PhysicalFeedbackParameters n stage) (hpos : 0 < levels)
    (site : MixedPhysicalSite Key idx n M)
    (hwidth : site.exponent = blockExponent stage + 2 * par.β)
    (family : Fin levels → PhysicalBand n M) (s : Fin levels → ℝ)
    (hsched : ∀ t j, (family t).wavelength j =
      (bandWidth par levels site.amplitude (t.val + 1)) ^ 2)
    (U : MixedPhysicalWeight Key n M) (hU : U = PhysicalBand.total family s)
    (cover : MixedPrimaryCover site U)
    (hnamed : ∀ j, cover.primary j = Sum.inl j.val)
    (o : idx) (room mask : Set X) (word : Key →₀ ℤ)
    (hsel : word ∈ selectedReturnWordSet
      (fourierCellPrimaryPalette site U cover o room)
      2 mask (site.forcing U U U 0 o))
    (hone : word.support.card ≤ 1) :
    let tune := historyPad (PhysicalBand.wave family) 1
    ∃ j : Fin (Fintype.card (PhysicalBand.Label family)),
      let l : Key := Sum.inl j.val
      let d := bandWidth par levels site.amplitude ((PhysicalBand.read family j).1.val + 1)
      0 < d ∧ tune l = d ^ 2 ∧ site.δ ≤ d ^ 2 ∧
      (word = Finsupp.single l (2 : ℤ) ∨ word = -Finsupp.single l (2 : ℤ)) ∧
      registeredHarmonicScale (tune l) (2 : ℤ) = d := by
  intro tune
  have hmean0 : U.weight.mean = 0 := hU ▸ physicalBand_total_mean_zero family s
  rcases registered_selected_quadratic_double site U cover hmean0 o
      (fourierCellPrimaryPalette site U cover o room) mask word hsel with
      hmany | ⟨l, hl, horient, _⟩
  · omega
  obtain ⟨j₀, _, hprim⟩ := Finset.mem_image.mp hl
  have hlab : l = Sum.inl j₀.val := hprim.symm.trans (hnamed j₀)
  rw [hlab] at horient
  have hlt : j₀.val < Fintype.card (PhysicalBand.Label family) := by
    rw [← physicalBand_total_count family s, ← hU]
    exact j₀.isLt
  let j : Fin (Fintype.card (PhysicalBand.Label family)) := ⟨j₀.val, hlt⟩
  let level := (PhysicalBand.read family j).1.val + 1
  let d := bandWidth par levels site.amplitude level
  have hcap : level ≤ levels := (PhysicalBand.read family j).1.isLt
  have hpaid : tune (Sum.inl j.val) = d ^ 2 :=
    (history_pad_read (PhysicalBand.wave family) 1 j).trans
      (hsched (PhysicalBand.read family j).1 (PhysicalBand.read family j).2)
  have hrange := band_range par hpos site.positive site.small level hcap
  have hfront := history_wave_ratio par hpos site.positive site.small hcap le_rfl
  have hlast : site.δ = (bandWidth par levels site.amplitude levels) ^ 2 := by
    unfold MixedPhysicalSite.δ
    rw [hwidth, (band_endpoints (h := site.amplitude) par hpos).2,
      Real.sq_sqrt (Real.rpow_nonneg site.positive.le _)]
  have hdelta : site.δ ≤ d ^ 2 :=
    hlast.trans_le ((div_le_one hfront.1).mp hfront.2.2.2)
  refine ⟨j, hrange.1, hpaid, hdelta, horient, ?_⟩
  unfold registeredHarmonicScale
  rw [hpaid]
  have hdiv : 2 * d ^ 2 / ((2 : ℤ) : ℝ) = d ^ 2 := by norm_num
  rw [hdiv, Real.sqrt_sq hrange.1.le]

end Stage0Bonus

section Stage0RetuneConnection

open CriticalEmbedding.SignedPencils.P04 GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n : ℕ} {M idx Cut : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [DecidableEq idx] [Fintype Cut]

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)

/-- **Direct Bridge from `SpatialProjectedRetune.owner_retuned_strain` to `ownerStrainError` at Stage `0`.**
Shows that the existing repo theorem `owner_retuned_strain` directly produces the `ownerStrainError`
field of `SingleLetterOwnerSolve` (with `err` on `O` and `ForcingJet J ⟨d^2, _⟩ O (e '' room) err`),
using `registeredTerminalReaderPrice j (ownerResidualPrice n J B I cap) * E₀`. -/
theorem owner_retuned_strain_to_ownerStrainError
    [BoundarylessManifold IM M]
    {stage : ℕ} {Host : Type*} {law : Host → ∀ k, MeasureTheory.Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : X}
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
    {U : MixedPhysicalWeight Key n M}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
    (cell : Cut) (k : ℤ) (hp : 0 < k) (hi : k ≤ 4) (u : Pos)
    (room : Set M) :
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
    let symbols := U.carriers (L.phase o) (L.wavelength o)
    let pair := fun f ↦ quarticFoldedSourceRows j symbols symbols symbols e e row 0 f
    let rows := pair (fun y ↦ G.partition cell (e.symm y))
    let extended := pair (G.ownerMask cell o)
    let proj := fun y ↦ metricKernelProjection (N₁.metric y) (N₁.row y)
    let price := ownerResidualPrice n J B I cap
    h ≤ (ownerRetunedEntry site.atlas geo par J B I : ℝ) →
    O ⊆ closedBall ownerPt space →
    e '' room ⊆ O →
    wave key = (d : ℝ) ^ 2 → (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2 →
    tsupport (G.partition cell) ⊆ e.source →
    ∀ gate : X → ℝ, tsupport gate ⊆ e.target →
      e.symm '' tsupport gate ⊆ rim.body o →
    ∀ (m : ℕ), J ≤ m →
    ∀ (dst : X → (N₁.row c).ker →L[ℝ] ℂ) (E₀ : ℝ),
    (∀ y, gate (c + (u : ℝ) • y) • dst y = dst y) →
    ForcingJet m u univ univ (fun y ↦ dst ((u : ℝ)⁻¹ • (y - c))) E₀ →
    ∀ V : QuarticModeField n M,
    let strain := fun a b f ↦ quarticPacketComponent e a b
      (linearStrain (I := IM) site.σ site.reference f)
    let total := registeredTerminalReaderPrice j price * E₀
    (∀ y ∈ P.window ∩ e.target, ∀ a b : X,
      let v := N₁.stress.symm (symmetricSquareProduct X a b)
      ∀ q : (N₁.row c).ker, proj y q.val = proj y v →
        (strain a b V.realField y : ℂ) + Complex.I * (strain a b V.imagField y : ℂ) -
          carrier y * ((extended.1 y v : ℂ) + Complex.I * (extended.2 y v : ℂ)) =
          -(2 * (carrier y * dst ((u : ℝ)⁻¹ • (y - c)) q))) →
    ∃ err : X → ChartForm X,
      (∀ y ∈ O, ∀ v₁ v₂ : X,
        quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) site.σ site.reference V.realField) y -
          (carrier y * integerReturnPrincipal j rows v₁ v₂ y).re = err y v₁ v₂) ∧
      ForcingJet J δ O (e '' room) err total := by
  intro e L geo h mesh A₀ O d δ row carrier symbols pair rows extended proj price
    enter inside hroom period pulse source gate target covered m grade dst E₀ kept jet V strain total identity
  obtain ⟨_, err, _, hdef, _, hjet⟩ :=
    owner_retuned_strain j site par rim o P metricEq stress paid J order w fit scale moment band
      center buffer phase wave key ξ bounded registered G cell k hp hi u enter inside period pulse
      source gate target covered m grade dst E₀ kept jet V identity
  refine ⟨err, hdef, ?_⟩
  have hdiv1 : (δ : ℝ) / (Real.sqrt (site.amplitude ^ x)) ^ 2 = 1 :=
    div_self (sq_pos_of_pos (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _))).ne'
  simpa only [hdiv1, max_self, one_pow, one_mul] using
    hjet.change_width (v := δ) le_rfl Subset.rfl hroom

end Stage0RetuneConnection

#print axioms prestateDrivenGrowth
#print axioms prestateDrivenGrowth_le_budget
#print axioms harmonicVelocityFactor
#print axioms prestateHarmonicFixed
#print axioms prestateDrivenSlowPrice
#print axioms harmonicFastEnvelopeFactor
#print axioms harmonicObservedMovementFactor
#print axioms harmonic_movement_exponent_margin
#print axioms single_letter_movement_bill_of_margin
#print axioms single_letter_error_bill_of_margin
#print axioms doubleVisitPhase_neg
#print axioms materialIntegerPhase_single_orientations
#print axioms slowPair_neg_imag
#print axioms doubleVisitPhase_fast_jet
#print axioms slowPair_to_fast_jets
#print axioms slowPair_to_observed_native
#print axioms slowPair_to_historyModeVelocity_jets
#print axioms owner_strain_pullback_to_modeGerm
#print axioms exists_unified_single_letter_fourth_budget_cap
#print axioms exists_unified_driven_harmonic_fourth_cap
#print axioms SingleLetterOwnerSolve.orientedMode
#print axioms SingleLetterOwnerSolve.orientedMode_fields
#print axioms single_letter_harmonic_complete_split_package
#print axioms single_letter_harmonic_receipts_of_owner_solves
#print axioms stage0_single_letter_exact_double_and_no_retune
#print axioms owner_retuned_strain_to_ownerStrainError

end CriticalEmbedding.Feedback.Neon2SingleLetterHarmonic
end
