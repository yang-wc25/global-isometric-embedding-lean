import CriticalEmbedding.Feedback.Neon2DrivenHarmonicSolve
import CriticalEmbedding.Feedback.HistoryVisitMasks
import CriticalEmbedding.Feedback.HistoryFineFlight
import CriticalEmbedding.Feedback.ReachedOwnerGeometry
import CriticalEmbedding.Feedback.HistoryHermitePlacement
import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection

/-!
# Round 4: Delayed Hermite Slot Solver & Per-Slot Geometric/Gate Instantiation (`i : Fin 3`)

Closes the two remaining per-slot leaves of Round 3's `unscaled_driven_slot_to_ownerSolve`
(without modifying Round 1/2/3 files and without importing `AbsoluteEndpointThreshold`):

1. **Section 1 — Raw Zero-`u` Slow Envelope (`u^(-3)`), Movement Bill & Unconditional Late Gap**:
   - `raw_movement_bill_of_margin`: proves `(u : ℝ)^(-3) ≤ 3 * δ^(-3/2)` from `δ ≤ 2 * u^2`,
     matching `quarticModeBill`'s `δ^(-3 * i.succ / 2)` across all stages `i : Fin 3` with zero
     extra `h` or `δ` loss, while `(u : ℝ)^3 * (fee / u^3) = fee` cancels identically in
     `HistoryHarmonicReceipts`.
   - `late_exponent_unconditional_lower` & `raw_late_exponent_beats_error_bill`: proves
     `7 / 5 < registeredTerminalLateExponent par depth` unconditionally for every
     `par : PhysicalFeedbackParameters n r` at `depth = 2 * nativeGridFeedbackDepth n r + 1`,
     beating `9 / 8 + (cnt.loss + src.loss) * τ + (3 * i / 2) * e_δ` with room to spare.
   - `driven_terminal_sum_slowPair_raw`: lifts `driven_terminal_sum_slowPair_unscaled` to true
     zero-`u` profile costs `RegisteredProfileCosts ... (edgeBill m)` (`SlowPair` speed `/ u^3`).

2. **Section 2 — General-`k` (`1 ≤ k ≤ 4`) Strain Identity & Local Contraction Prices**:
   - `single_harmonic_character_speed` & `ordinary_double_kernel_strain_error_general`: extends
     `MaterialHaarRoom.ordinary_double_kernel_strain_error` from `k = 2` to ALL single-letter
     harmonics `k : ℤ` (`0 < k`) satisfying `(k : ℝ) * u^2 = 2 * wave key`.
   - `local_material_divided_difference_prices` & `local_ordinaryOffsetRemainder_cut_bound`:
     convex-ball local version of `material_divided_difference_prices` and
     `ordinaryOffsetRemainder_rectangle` on `closedBall c R ⊆ P.window ∩ e.target`.
   - `projection_fderiv_jet_of_purchased_rows`: proves `ForcingJet (J + 1) b Ω K (fderiv ℝ proj)`
     directly from `PurchasedNormalRowBounds` + `exists_metricKernelProjection_derivative_price_of_rightInverse`.
   - `ordinary_offset_symbols_local_price`: proves `OrdinaryOffsetCoefficientPriceOn` for
     `P.ordinaryOffsetSymbols` from `projection_fderiv_jet_of_purchased_rows` +
     `PhysicalSourceRowGeometry.harmonic_connection`.

3. **Section 3 — Deliverable 1: Single-Step Hermite Solver & Finite Delayed Iteration (`m : Fin (depth + 1)`)**:
   - `SlotInverseConditioning`: pre-state finite-dimensional conditioning at the slot center
     (`B_gram`, `B_comp`, `B_left`, `corank`, `spectralSep`, `gaussBounds`).
   - `single_step_hermite_solve`: constructs `(A, B, a, b, nextBal)` from ANY gate-invariant
     `src : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)`, proving the exact hom-link identity,
     compact support inside `gate m`, `RegisteredProfileCosts`, and `h^(-par.η) * h^(7 e / 5120)`
     contraction across ALL 5 terms of `ordinaryDoubleKernelRemainder`.
   - `seed_from_folded_rows` & `finite_delayed_hermite_iteration`: builds `(seed, inc, balance, A, B, a, b)`
     from raw folded source rows `extended.1, extended.2` with single-step injection `inc 0 = seed`,
     `inc (k+1) = 0` (`B_tail₁ = B_tail₂ = 0`), discharging EVERY delayed-Hermite obligation with
     pre-state `(cost_d, feed_d)`.

4. **Section 4 — Deliverable 2: Concrete Nested Gates, Harmonic Clock, Ball Retune & End-to-End Consumers**:
   - `slot_nested_gates_and_clock`: wires `owner_harmonic_clock`, `owner_harmonic_on_gates`,
     `registered_actual_slot_moment_bound`, and concrete smooth nested gates `historyFineMask`
     at scale `bχ = 8 * √2 * H * u * h^(-(7 e / 5120))` (automatically giving `u / bχ ~ h^(7 e / 5120)`,
     `O_source ⊆` plateau of `gate 0`, and `tsupport (gate m) ⊆ closedBall c bχ ⊆ closedBall c (w/4)`!).
   - `owner_retuned_strain_on_ball`: proves `owner_retuned_strain` directly on `ball c (2 * bχ)`
     so `room := e.symm '' closedBall c bχ` contains BOTH `tsupport (G.partition cell)` AND
     `e.symm '' tsupport (gate depth)`.
   - `RawDrivenOwnerSolve` & `raw_driven_ownerSolve_of_room_and_folded_source` (`i : Fin 3`):
     proves `Nonempty (RawDrivenOwnerSolve ...)` directly from room geometry + raw folded source
     jets with NO opaque `(inc, balance, A, B, a_cov, b_cov)` or manual `owner_harmonic` /
     `slot_moment` / `gate` hypotheses!
   - `unscaled_driven_ownerSolve_of_room_and_folded_source`: also instantiates Round 3's
     `UnscaledDrivenOwnerSolve` directly via `unscaled_driven_slot_to_ownerSolve`.
   - End-to-end consumers `raw_driven_harmonic_complete_split_package` (`i : Fin 3`, all 5
     `history_complete_split` obligations) and `raw_driven_harmonic_receipts` (`t : Fin 2`,
     `HistoryHarmonicReceipts ... (prestateHarmonicFixed ...) 3` plugging straight into
     `history_fine_return_read`, `Neon2UnifiedBudget`, and `Neon2TwoTierUnifiedBudget`).
-/

noncomputable section

open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical ComplexConjugate

namespace CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.NewBatch08
open CriticalEmbedding.NewBatch09
open CriticalEmbedding.Feedback
open CriticalEmbedding.Feedback.Neon2UnifiedBudget
open CriticalEmbedding.Feedback.Neon2SingleLetterHarmonic
open CriticalEmbedding.Feedback.Neon2DrivenHarmonicSolve
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open GlobalEmbedding.Continuation
open GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Key" => (ℕ ⊕ ℕ)
local notation "Pos" => {s : ℝ // 0 < s}

/-! ## Section 1: Raw Zero-`u` Slow Envelope (`u^(-3)`), Movement Bill & Unconditional Late Gap -/

section Section1RawSlowAndExponents

variable {n r m₀ : ℕ}

/-- **Regime C Movement Bill (`u^(-3) ≤ 3 * δ^(-3/2)`)**:
When `δ ≤ 2 * u^2` (as supplied by `owner_harmonic_clock` for every `k ∈ {1, 2, 3, 4}`),
`(u : ℝ)^(-3) ≤ 3 * δ^(-3/2)` (since `2^(3/2) = 2 * √2 < 3`). Multiplying by the stage-`i`
source power `δ^(-3 * i / 2)` matches `quarticModeBill`'s `δ^(-3 * i.succ / 2)` with ZERO
extra loss in `h` or `δ`! -/
theorem raw_movement_bill_of_margin
    {i : Fin 3} {h δ τ u cntCoeff Cmov srcCoeff Lcnt Lsrc : ℝ}
    (hh : 0 < h) (h1 : h ≤ 1) (hδ : 0 < δ) (hu : 0 < u) (hclock : δ ≤ 2 * u ^ 2)
    (hcnt0 : 0 ≤ cntCoeff) (hCmov0 : 0 ≤ Cmov) (hsrc0 : 0 ≤ srcCoeff)
    (hmargin : -(Lcnt * τ) + -(3 * τ) + -(Lsrc * τ) ≥ -(1 / 80 : ℝ))
    (hgate : (3 * cntCoeff * Cmov * srcCoeff) * h ^ (1 / 80 : ℝ) ≤ 1) :
    (Real.sqrt h) ^ 2 *
      ((cntCoeff * h ^ (-Lcnt * τ)) *
        (Cmov * (h ^ (-(3 : ℝ) * τ) *
          (srcCoeff * h ^ (-Lsrc * τ) * δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2))) / u ^ 3)) ≤
      h ^ (1 - 1 / 40 : ℝ) * δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2) := by
  have hu3_inv : u ^ (-3 : ℤ) ≤ 3 * δ ^ (-(3 : ℝ) / 2) := by
    have h2sq : (2 * Real.sqrt 2 : ℝ) ≤ 3 := by
      have hsq : (2 * Real.sqrt 2 : ℝ) ^ 2 ≤ 3 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hsqrt_le : Real.sqrt δ ≤ Real.sqrt 2 * u := by
      calc
        Real.sqrt δ ≤ Real.sqrt (2 * u ^ 2) := Real.sqrt_le_sqrt hclock
        _ = Real.sqrt 2 * Real.sqrt (u ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * u := by rw [Real.sqrt_sq hu.le]
    have hcube : (Real.sqrt δ) ^ 3 ≤ 3 * u ^ 3 := by
      have h1' : (Real.sqrt δ) ^ 3 ≤ (Real.sqrt 2 * u) ^ 3 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 3
      have h2' : (Real.sqrt 2 * u) ^ 3 = (2 * Real.sqrt 2) * u ^ 3 := by
        rw [mul_pow, show (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 by ring,
          Real.sq_sqrt (by norm_num)]
      calc
        (Real.sqrt δ) ^ 3 ≤ (2 * Real.sqrt 2) * u ^ 3 := h1'.trans_eq h2'
        _ ≤ 3 * u ^ 3 := mul_le_mul_of_nonneg_right h2sq (pow_nonneg hu.le 3)
    have hδ32 : δ ^ (3 / 2 : ℝ) = (Real.sqrt δ) ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hδ.le]
      congr 1; norm_num
    rw [zpow_neg, Real.rpow_neg hδ.le, hδ32]
    have hu3pos : 0 < u ^ 3 := pow_pos hu 3
    have hd3pos : 0 < (Real.sqrt δ) ^ 3 := pow_pos (Real.sqrt_pos.mpr hδ) 3
    rw [← div_eq_mul_inv, inv_le_div_iff₀ hu3pos hd3pos]
    simpa only [one_mul, mul_comm] using hcube
  have hδpow :
      δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2) * (u ^ 3)⁻¹ ≤
        3 * δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2) := by
    have hinv_eq : (u ^ 3)⁻¹ = u ^ (-3 : ℤ) := by rw [zpow_neg]; rfl
    rw [hinv_eq]
    calc
      δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2) * u ^ (-3 : ℤ)
          ≤ δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2) * (3 * δ ^ (-(3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hu3_inv (Real.rpow_nonneg hδ.le _)
      _ = 3 * (δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2) * δ ^ (-(3 : ℝ) / 2)) := by ring
      _ = 3 * δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2) := by
            rw [← Real.rpow_add hδ]
            congr 2
            simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
            ring
  have h1' : (Real.sqrt h) ^ 2 = h := Real.sq_sqrt hh.le
  rw [h1', div_eq_mul_inv]
  have hcoeff0 : 0 ≤ cntCoeff * Cmov * srcCoeff := mul_nonneg (mul_nonneg hcnt0 hCmov0) hsrc0
  have hhp : 0 ≤ h * (h ^ (-Lcnt * τ) * h ^ (-(3 : ℝ) * τ) * h ^ (-Lsrc * τ)) := by positivity
  have hreorg :
      h * ((cntCoeff * h ^ (-Lcnt * τ)) *
        (Cmov * (h ^ (-(3 : ℝ) * τ) * (srcCoeff * h ^ (-Lsrc * τ) * δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2))) *
          (u ^ 3)⁻¹)) =
      (cntCoeff * Cmov * srcCoeff) *
        (h * (h ^ (-Lcnt * τ) * h ^ (-(3 : ℝ) * τ) * h ^ (-Lsrc * τ))) *
        (δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2) * (u ^ 3)⁻¹) := by ring
  rw [hreorg]
  calc
    (cntCoeff * Cmov * srcCoeff) *
        (h * (h ^ (-Lcnt * τ) * h ^ (-(3 : ℝ) * τ) * h ^ (-Lsrc * τ))) *
        (δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2) * (u ^ 3)⁻¹)
      ≤ (cntCoeff * Cmov * srcCoeff) *
          (h * (h ^ (-Lcnt * τ) * h ^ (-(3 : ℝ) * τ) * h ^ (-Lsrc * τ))) *
          (3 * δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hδpow (mul_nonneg hcoeff0 hhp)
    _ = (3 * cntCoeff * Cmov * srcCoeff) *
          h ^ (1 + (-(Lcnt * τ) + -(3 * τ) + -(Lsrc * τ))) *
          δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2) := by
        rw [Real.rpow_add hh, Real.rpow_one, Real.rpow_add hh, Real.rpow_add hh]
        have heq1 : -Lcnt * τ = -(Lcnt * τ) := by ring
        have heq2 : -(3 : ℝ) * τ = -(3 * τ) := by ring
        have heq3 : -Lsrc * τ = -(Lsrc * τ) := by ring
        rw [heq1, heq2, heq3]; ring
    _ ≤ (3 * cntCoeff * Cmov * srcCoeff) *
          h ^ (1 + -(1 / 80 : ℝ)) *
          δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith))
            (by positivity))
          (Real.rpow_nonneg hδ.le _)
    _ = ((3 * cntCoeff * Cmov * srcCoeff) * h ^ (1 / 80 : ℝ)) *
          (h ^ (1 - 1 / 40 : ℝ) * δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2)) := by
        have hr : h ^ (1 + -(1 / 80 : ℝ)) = h ^ (1 / 80 : ℝ) * h ^ (1 - 1 / 40 : ℝ) := by
          rw [← Real.rpow_add hh]; congr 1; norm_num
        rw [hr]; ring
    _ ≤ 1 * (h ^ (1 - 1 / 40 : ℝ) * δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hgate (mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg hδ.le _))
    _ = h ^ (1 - 1 / 40 : ℝ) * δ ^ (-(3 : ℝ) * (i.succ.val : ℝ) / 2) := one_mul _

/-- **Unconditional Lower Bound on `registeredTerminalLateExponent`**:
Even without `RegisteredHermiteBudget`, EVERY `par : PhysicalFeedbackParameters n r` at
`depth = 2 * nativeGridFeedbackDepth n r + 1` satisfies
`7 / 5 < registeredTerminalLateExponent par depth`!
Proof: `par.η ≤ (1 / 1250) * e` while each step gains `(7 / 5120) * e`, leaving
`(363 / 875) * (17/5 + 1/160) - e / 625 > 1.413 > 7 / 5`. -/
theorem late_exponent_unconditional_lower
    (par : PhysicalFeedbackParameters n r) {depth : ℕ}
    (hsched : depth = 2 * nativeGridFeedbackDepth n r + 1) :
    (7 / 5 : ℝ) < registeredTerminalLateExponent par depth := by
  have he_pos : 0 < blockExponent r := blockExponent_pos r
  have he_le : blockExponent r ≤ 1 / 32768 := blockExponent_le r
  have hslope := (nativeGridFeedbackDepth_spec n r).1
  unfold physicalFeedbackMargin at hslope
  have hη : par.η ≤ (32 / 10000 : ℝ) * blockExponent r / 4 := by
    have hdet := par.determinant_loss
    unfold physicalFeedbackMargin at hdet
    have h2n : 0 ≤ 2 * (n : ℝ) * par.β :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) par.beta_pos.le
    linarith
  have hL0 : 0 ≤ (nativeGridFeedbackDepth n r : ℝ) := Nat.cast_nonneg _
  have hgain : (17 / 5 : ℝ) + 1 / 160 <
      ((2 * nativeGridFeedbackDepth n r : ℕ) : ℝ) * (7 * (blockExponent r / 5120)) := by
    push_cast at hslope ⊢
    linarith only [hslope, he_le]
  unfold registeredTerminalLateExponent
  rw [hsched, Nat.add_sub_cancel]
  have hcast : ((2 * nativeGridFeedbackDepth n r + 1 + 1 : ℕ) : ℝ) =
      ((2 * nativeGridFeedbackDepth n r : ℕ) : ℝ) + 2 := by
    push_cast; ring
  rw [hcast]
  have hprod :
      (((2 * nativeGridFeedbackDepth n r : ℕ) : ℝ) + 2) * par.η ≤
        (((2 * nativeGridFeedbackDepth n r : ℕ) : ℝ) + 2) * ((32 / 10000 : ℝ) * blockExponent r / 4) :=
    mul_le_mul_of_nonneg_left hη (by positivity)
  push_cast at hgain hprod ⊢
  linarith only [hgain, hprod, he_pos, he_le]

/-- **Unconditional Shifted Late Exponent Margin for Raw Folded Sources**:
Since `seed` scales linearly with `src.value = src.coeff * h^(-src.loss * τ) * δ^(-3 * i / 2)`,
the final error exponent shifts from `γ` to `γ - src.loss * τ - (3 * i.val / 2) * e_δ`.
Whenever `(cntLoss + srcLoss) * τ ≤ blockExponent r / 160` and `e_δ ≤ 1 / 16` (in particular
for `e_δ = blockExponent r + 2 * par.β < 1 / 16000`), this shifted exponent STILL strictly
beats `9 / 8 + cntLoss * τ`! -/
theorem raw_late_exponent_beats_error_bill
    (par : PhysicalFeedbackParameters n r) {depth : ℕ}
    (hsched : depth = 2 * nativeGridFeedbackDepth n r + 1)
    {i : Fin 3} {cntLoss srcLoss e_δ : ℝ}
    (hcnt0 : 0 ≤ cntLoss) (hsrc0 : 0 ≤ srcLoss)
    (hfee : (cntLoss + srcLoss) * (par.β + par.η) ≤ blockExponent r / 160)
    (heδ : e_δ ≤ 1 / 16) :
    (9 / 8 : ℝ) + cntLoss * (par.β + par.η) <
      registeredTerminalLateExponent par depth -
        srcLoss * (par.β + par.η) - (3 * (i.val : ℝ) / 2) * e_δ := by
  have hγ := late_exponent_unconditional_lower par hsched
  have he_le : blockExponent r ≤ 1 / 32768 := blockExponent_le r
  have hi_le : (i.val : ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
  have hi_nn : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have hterm : (3 * (i.val : ℝ) / 2) * e_δ ≤ 3 / 16 := by
    by_cases h0 : 0 ≤ e_δ
    · calc
        (3 * (i.val : ℝ) / 2) * e_δ ≤ (3 * 2 / 2) * (1 / 16) :=
          mul_le_mul (by linarith) heδ h0 (by norm_num)
        _ = 3 / 16 := by norm_num
    · have hneg : (3 * (i.val : ℝ) / 2) * e_δ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h0)
      linarith
  have hτ0 : 0 ≤ par.β + par.η := add_nonneg par.beta_pos.le par.eta_pos.le
  have hadd : (cntLoss + srcLoss) * (par.β + par.η) =
      cntLoss * (par.β + par.η) + srcLoss * (par.β + par.η) := add_mul _ _ _
  have _ := mul_nonneg hcnt0 hτ0
  have _ := mul_nonneg hsrc0 hτ0
  linarith

section RawSlowPair

variable {q_dim J depth : ℕ} {M idx : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [Fintype idx] [DecidableEq idx]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))

omit [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx] in
/-- **Regime C Leaf-1 (`driven_terminal_sum_slowPair_raw`)**:
Directly accepts TRUE ZERO-`u` profile costs `RegisteredProfileCosts (hgrade m) deg (A m) (B m) (a m) (b m) (edgeBill m)`
(with NO `(u : ℝ)` factor at all!) and raw folded sources `R, I` (`C_row * h^(-3 * par.η) * src_val`),
producing `SlowPair J u c ξ O (∑ m, U m ∘ e.symm) (∑ m, V m ∘ e.symm) (K_tot * (h^(-3 * τ) * src_val) / u^3)`. -/
theorem driven_terminal_sum_slowPair_raw
    {site : MixedPhysicalSite Key idx n M} {o : idx}
    (par : PhysicalFeedbackParameters n r)
    (N₁ : NormalMeanChart S q_dim site.reference (site.chart o) site.σ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (c : X) (hc : c ∈ N₁.domain) (stress : N₁.stress = j) (hmet : N₁.metric c = met)
    {Ω Z_geo O : Set X} {ord ord_ref : ℕ}
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ ℓ_ref Δ_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref : ℝ}
    {t_row B_row I_row Cχ freq Bβ : ℝ} {u mesh : Pos}
    (geo : PhysicalSourceRowGeometry j site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim))
      Ω Z_geo ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (geo_ref : PhysicalSourceRowGeometry j site.σ (site.reference ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim))
      Ω Z_geo ℓ_ref Δ_ref ord_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref)
    (opΩ : IsOpen Ω) (insideΩ : Ω ⊆ (site.chart o).target)
    (opO : IsOpen O) (hOΩ : O ⊆ Ω) (hOZ : O ⊆ Z_geo) (hOdom : O ⊆ N₁.domain)
    (hOrow : O ⊆ Z_geo)
    (order : J + 2 ≤ ord) (fits : (u : ℝ) ≤ mesh) (narrow : (u : ℝ) ≤ ℓ)
    (hu1 : (u : ℝ) ≤ 1) (hfitEll : ℓ ≤ 2 * t_row)
    (hcg : 0 < cG) (hhg : 0 ≤ G₀)
    (paid : PurchasedNormalRowBounds N₁ met ord Z_geo t_row B_row I_row)
    (β : Fin 2 → StrongDual ℝ X) (ξ : StrongDual ℝ X)
    (hright : ‖β‖ ≤ Bβ) (hfreq : ‖ξ‖ ≤ freq)
    (carrier : X → ℂ) (hcar : ContDiffOn ℝ ∞ carrier Ω)
    (hphase : EqOn carrier (doubleVisitPhase u c ξ) O)
    (R I : X → StrongDual ℝ S) (hRsm : ContDiffOn ℝ ∞ R Ω) (hIsm : ContDiffOn ℝ ∞ I Ω)
    (gate : ℕ → X → ℝ)
    (hcomp0 : HasCompactSupport (gate 0)) (hheld0 : tsupport (gate 0) ⊆ Ω)
    (hreg0 : ContDiffOn ℝ ∞ (gate 0) Ω)
    (hoff0 : ∀ x ∈ Ω, x ∉ tsupport (gate 0) → R x = 0 ∧ I x = 0)
    (hgrade : ℕ → ℕ) (hgradeGe : ∀ m : Fin (depth + 1), J + 1 ≤ hgrade m.val)
    (hcut : ∀ m : Fin (depth + 1), ForcingJet (hgrade m.val + 1) mesh O O (gate m.val) Cχ)
    (A B : Fin (depth + 1) → SchwartzMap X ℂ)
    (a b : Fin (depth + 1) → SchwartzMap X (StrongDual ℝ X))
    (cost feed : Fin (depth + 1) → ℝ) (nc : ∀ m, 0 ≤ cost m) (nf : ∀ m, 0 ≤ feed m)
    {src_val C_row : ℝ} (hsrc0 : 0 ≤ src_val) (hCrow0 : 0 ≤ C_row)
    (hRjet : ForcingJet (J + 1) u O O R (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)))
    (hIjet : ForcingJet (J + 1) u O O I (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)))
    (edgeBill : Fin (depth + 1) → ℝ)
    (hedgeLe : ∀ m : Fin (depth + 1),
      edgeBill m ≤ (registeredTerminalDrive cost feed m.val + feed m) *
        site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)
    (hprof : ∀ m : Fin (depth + 1), ∀ deg ≤ hgrade m.val,
      RegisteredProfileCosts (hgrade m.val) deg (A m) (B m) (a m) (b m) (edgeBill m))
    (U V : Fin (depth + 1) → M → Y)
    (hUsm : ∀ m, ContMDiff IM IY ∞ (U m)) (hVsm : ∀ m, ContMDiff IM IY ∞ (V m))
    (hUsupp0 : tsupport (U 0) ⊆ (site.chart o).symm '' tsupport (gate 0))
    (hVsupp0 : tsupport (V 0) ⊆ (site.chart o).symm '' tsupport (gate 0))
    (hreps : ∀ m : Fin (depth + 1),
      let first := fun (T : X → StrongDual ℝ S) (l : Fin (depth + 1)) ↦ if l = 0 then T else 0
      RegisteredSlotRepresentatives j met site.σ (site.reference ∘ ((site.chart o).symm : X → M))
        N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim))
        (site.chart o) Ω (gate m.val) (ordinaryReturnCovectors c u β carrier (A m) (B m) (a m) (b m))
        carrier (first R m) (first I m) (U m) (V m)) :
    let e := site.chart o
    let P_hom := registeredFineSlowLiftPrice j q_dim (J + 1) cG G₀ Cχ freq Bβ B_row I_row
    let P_norm := forcedNormalLiftPrice q_dim (J + 1) B_row I_row
    let unit := registeredTerminalDrive cost feed
    let K_tot := P_hom * (∑ m : Fin (depth + 1), (unit m.val + feed m)) + P_norm * C_row
    SlowPair J u c ξ O ((∑ m, U m) ∘ (e.symm : X → M)) ((∑ m, V m) ∘ (e.symm : X → M))
      (K_tot * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) / (u : ℝ) ^ 3) := by
  intro e P_hom P_norm unit K_tot
  have hu_pos : 0 < (u : ℝ) := u.property
  have hsrc_div0 : 0 ≤ src_val / (u : ℝ) := div_nonneg hsrc0 hu_pos.le
  have hsrc_le : src_val ≤ src_val / (u : ℝ) :=
    (le_div_iff₀ hu_pos).mpr (mul_le_of_le_one_right hsrc0 hu1)
  have hR' : ForcingJet (J + 1) u O O R
      (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * (src_val / (u : ℝ)))) :=
    hRjet.increase (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsrc_le (Real.rpow_nonneg site.positive.le _)) hCrow0)
  have hI' : ForcingJet (J + 1) u O O I
      (C_row * (site.amplitude ^ (-(3 : ℝ) * par.η) * (src_val / (u : ℝ)))) :=
    hIjet.increase (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsrc_le (Real.rpow_nonneg site.positive.le _)) hCrow0)
  have hedge' : ∀ m : Fin (depth + 1),
      edgeBill m / (u : ℝ) ≤ (unit m.val + feed m) *
        site.amplitude ^ (-(3 : ℝ) * par.η) * (src_val / (u : ℝ)) := by
    intro m
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hedgeLe m) hu_pos.le
  have hprof' : ∀ m : Fin (depth + 1), ∀ deg ≤ hgrade m.val,
      RegisteredProfileCosts (hgrade m.val) deg (A m) (B m) (a m) (b m)
        ((u : ℝ) * (edgeBill m / (u : ℝ))) := by
    intro m deg hdeg
    rw [mul_div_cancel₀ _ hu_pos.ne']
    exact hprof m deg hdeg
  have hgeo' : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim))
      Ω Z_geo ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ := by rw [stress]; exact geo
  have hgeo_ref' : PhysicalSourceRowGeometry N₁.stress site.σ (site.reference ∘ ((site.chart o).symm : X → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim))
      Ω Z_geo ℓ_ref Δ_ref ord_ref cG_ref G₀_ref R₀_ref R_B_ref F₀_ref E₀_ref := by rw [stress]; exact geo_ref
  have hreps' : ∀ m : Fin (depth + 1),
      let first := fun (T : X → StrongDual ℝ S) (l : Fin (depth + 1)) ↦ if l = 0 then T else 0
      RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ (site.reference ∘ ((site.chart o).symm : X → M))
        N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E q_dim))
        (site.chart o) Ω (gate m.val) (ordinaryReturnCovectors c u β carrier (A m) (B m) (a m) (b m))
        carrier (first R m) (first I m) (U m) (V m) := by
    intro m; rw [stress, hmet]; exact hreps m
  have hraw := driven_terminal_sum_slowPair_unscaled (J := J) (depth := depth)
    par N₁ j met c hc stress hmet hgeo' hgeo_ref' opΩ insideΩ opO hOΩ hOZ hOdom hOrow
    order fits narrow hu1 hfitEll hcg hhg paid β ξ hright hfreq carrier hcar hphase
    R I hRsm hIsm gate hcomp0 hheld0 hreg0 hoff0 hgrade hgradeGe hcut A B a b cost feed nc nf
    hsrc_div0 hCrow0 hR' hI' (fun m ↦ edgeBill m / (u : ℝ)) hedge' hprof'
    U V hUsm hVsm hUsupp0 hVsupp0 hreps'
  refine hraw.increase (le_of_eq ?_)
  dsimp only [K_tot, P_hom, P_norm, unit]
  field_simp [hu_pos.ne']

end RawSlowPair

end Section1RawSlowAndExponents

/-! ## Section 2: General-`k` (`1 ≤ k ≤ 4`) Strain Identity & Local Contraction Prices -/

section Section2GeneralKStrainAndLocalPrices

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Stress0" => StressCoordinateModel n
local notation "qDim" => (criticalDim n - n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "axisₛ" => (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ))

private theorem norm_iteratedFDeriv_zero_fun {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (k : ℕ) (x : X) : ‖iteratedFDeriv ℝ k (0 : X → W) x‖ = 0 := by
  cases k with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ l =>
    change ‖iteratedFDeriv ℝ (l + 1) (fun _ : X ↦ (0 : W)) x‖ = 0
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l), Pi.zero_apply, norm_zero]

private theorem local_norm_iteratedFDeriv_mul_le
    {O : Set X} (opO : IsOpen O) {g h : X → ℂ} (sg : ContDiffOn ℝ ∞ g O) (sh : ContDiffOn ℝ ∞ h O)
    {y₀ : X} (hy : y₀ ∈ O) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun z ↦ g z * h z) y₀‖ ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i g y₀‖ * ‖iteratedFDeriv ℝ (j - i) h y₀‖ := by
  have h1 := (ContinuousLinearMap.mul ℝ ℂ).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    (sg.of_le (by simp : (j : ℕ∞ω) ≤ ∞)) (sh.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
    opO.uniqueDiffOn hy le_rfl (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  simp_rw [iteratedFDerivWithin_of_isOpen _ opO hy] at h1
  exact h1

/-- **General-`k` Single-Letter Character Speed**:
Generalizes `ordinary_double_character_speed` from `k = 2, wave l = d^2` to ANY `k : ℤ` (`0 < k`)
and any `u > 0` satisfying `(k : ℝ) * u^2 = 2 * wave l`. Because `(k : ℝ) / wave l = 2 / u^2`,
the carrier `materialIntegerPhase (Finsupp.single l k) φ wave` satisfies the EXACT same
`m = 2` differential equation `fderiv carrier x v = I * 2 / u^2 * carrier x * ξ v`! -/
theorem single_harmonic_character_speed {κ : Type*} [DecidableEq κ]
    (l : κ) (k : ℤ) (hk : 0 < k) (φ : κ → X → ℝ) (wave : κ → ℝ) (ξ : StrongDual ℝ X)
    (center x : X) (u : ℝ) (hu : 0 < u) (hpulse : (k : ℝ) * u ^ 2 = 2 * wave l)
    (affine : φ l =ᶠ[𝓝 x] fun y ↦ ξ (y - center)) :
    let carrier := materialIntegerPhase (Finsupp.single l k) φ wave
    DifferentiableAt ℝ carrier x ∧ ∀ v, fderiv ℝ carrier x v =
      Complex.I * (2 : ℂ) / (u : ℂ) ^ 2 * carrier x * (ξ v : ℂ) := by
  classical
  intro carrier
  have hk0 : k ≠ 0 := hk.ne'
  have hwave_ne : wave l ≠ 0 := by
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk
    have hpos : 0 < (k : ℝ) * u ^ 2 := mul_pos hkr (sq_pos_of_pos hu)
    linarith
  have hratio : (k : ℝ) / wave l = 2 / u ^ 2 := by
    rw [div_eq_div_iff hwave_ne (pow_ne_zero 2 hu.ne')]
    exact hpulse
  let h : ℂ := Complex.I * 2 / (u : ℂ) ^ 2
  let g := fun y : X ↦ Complex.exp (h * (ξ (y - center) : ℂ))
  have repr : carrier =ᶠ[𝓝 x] g := by
    filter_upwards [affine] with z hz
    let row := Finsupp.single l k
    have hsupp : row.support = {l} := Finsupp.support_single l hk0
    have hsum : (∑ a ∈ row.support, (row a : ℝ) * φ a z / wave a) = 2 * ξ (z - center) / u ^ 2 := by
      rw [hsupp, Finset.sum_singleton]
      simp only [row, Finsupp.single_eq_same, hz]
      calc
        (k : ℝ) * ξ (z - center) / wave l = ((k : ℝ) / wave l) * ξ (z - center) := by ring
        _ = (2 / u ^ 2) * ξ (z - center) := by rw [hratio]
        _ = 2 * ξ (z - center) / u ^ 2 := by ring
    change (∏ a ∈ row.support, Complex.exp (Complex.I * ((φ a z / wave a : ℝ) : ℂ)) ^ row a) = _
    rw [congrFun (integer_carrier_product_eq_exp row φ wave) z, hsum]
    apply congrArg Complex.exp
    dsimp only [h]
    push_cast
    ring
  have hd := ξ.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const center)
  have derivG := ((Complex.ofRealCLM.hasFDerivAt.comp x hd).const_smul h).cexp
  have reg : DifferentiableAt ℝ g x := derivG.differentiableAt
  refine ⟨reg.congr_of_eventuallyEq repr, ?_⟩
  intro v
  rw [repr.fderiv_eq, repr.eq_of_nhds]
  have read := congrArg (fun L : X →L[ℝ] ℂ ↦ L v) derivG.fderiv
  simpa [g, h, ContinuousLinearMap.comp_apply, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using read

private theorem varying_complement_strain_of_speed
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (G : X → Target) (ξ : StrongDual ℝ X)
    (c y : X) (u : ℝ) (hu : u ≠ 0) (t k : S)
    (a : SchwartzMap X (StrongDual ℝ X)) (χ : X → ℝ) (carrier : X → ℂ)
    (hcar : DifferentiableAt ℝ carrier (c + u • y))
    (hspeed : ∀ v, fderiv ℝ carrier (c + u • y) v = Complex.I * (2 : ℂ) / (u : ℂ) ^ 2 * carrier (c + u • y) * (ξ v : ℂ))
    (cut : DifferentiableAt ℝ χ (c + u • y)) :
    let x := c + u • y
    let z := fun p : X ↦ u⁻¹ • (p - c)
    let e := fun p ↦ (InnerProductSpace.toDual ℝ X).symm (a (z p))
    let f := fun p ↦ (χ p : ℂ) * ((u : ℂ) ^ 2 * carrier p)
    let read := (homogeneousStress j G (fun p ↦ (f p).re • e p) x k : ℂ) +
      Complex.I * (homogeneousStress j G (fun p ↦ (f p).im • e p) x k : ℂ)
    read - carrier x * (χ x : ℂ) * (Complex.I * 2) * (mixedStressCovector j ξ (a y) t : ℂ) =
      carrier x * ((χ x : ℂ) * (Complex.I * 2) * (mixedStressCovector j ξ (a y) (k - t) : ℂ) +
        (u : ℂ) ^ 2 * ((χ x : ℂ) * (homogeneousStress j G e x k : ℂ) +
          (mixedStressCovector j (fderiv ℝ χ x) (a y) k : ℂ))) := by
  intro x z e f read
  let L := mixedStressCovector j ξ (a y)
  have restore : z x = y := by simp [z, x, smul_smul, hu]
  have sy : ContDiff ℝ ∞ z := (contDiff_id.sub contDiff_const).const_smul _
  let sharp := (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have se : ContDiff ℝ ∞ e := sharp.contDiff.comp (a.smooth'.comp sy)
  have hf := (Complex.ofRealCLM.hasFDerivAt.comp x cut.hasFDerivAt).mul
    (hcar.hasFDerivAt.const_mul ((u : ℂ) ^ 2))
  have hde : DifferentiableAt ℝ e x := se.differentiable (by simp) x
  have base : InnerProductSpace.toDual ℝ X (e x) = a y := by
    simp only [e, restore, LinearIsometryEquiv.apply_symm_apply]
  let v := contractionKernelCovectorOperator j.toLinearMap (a y) k
  have dr := Complex.reCLM.hasFDerivAt.comp x hf
  have di := Complex.imCLM.hasFDerivAt.comp x hf
  have hr := homogeneousStress_cutoff j G (fun p ↦ (f p).re) e dr.differentiableAt hde
  have hi := homogeneousStress_cutoff j G (fun p ↦ (f p).im) e di.differentiableAt hde
  have actual : read = f x * (homogeneousStress j G e x k : ℂ) + fderiv ℝ f x v := by
    dsimp only [read]
    rw [hr, hi, cutoffStress_eq_mixed, cutoffStress_eq_mixed, base]
    have realD : fderiv ℝ (fun p ↦ (f p).re) x = Complex.reCLM.comp (fderiv ℝ f x) :=
      (Complex.reCLM.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt).fderiv
    have imagD : fderiv ℝ (fun p ↦ (f p).im) x = Complex.imCLM.comp (fderiv ℝ f x) :=
      (Complex.imCLM.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt).fderiv
    simp only [add_apply, smul_apply, smul_eq_mul,
      mixedStressCovector_apply, realD, imagD, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, Complex.imCLM_apply]
    apply Complex.ext <;> (simp [v, Complex.mul_re, Complex.mul_im]; try ring)
  have df := congrArg (fun Dv : X →L[ℝ] ℂ ↦ Dv v) hf.fderiv
  change fderiv ℝ f x v = _ at df
  rw [actual, df, map_sub]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Function.comp_apply]
  rw [hspeed v]
  change _ - _ = carrier x * ((χ x : ℂ) * (Complex.I * 2) * ((L k - L t : ℝ) : ℂ) +
    (u : ℂ) ^ 2 * ((χ x : ℂ) * (homogeneousStress j G e x k : ℂ) + (fderiv ℝ χ x v : ℂ)))
  simp only [f, Complex.ofReal_sub]
  have uc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  change _ = carrier x * ((χ x : ℂ) * (Complex.I * 2) * ((ξ v : ℂ) - (L t : ℂ)) +
    (u : ℂ) ^ 2 * ((χ x : ℂ) * (homogeneousStress j G e x k : ℂ) + (fderiv ℝ χ x v : ℂ)))
  field_simp [uc, L] <;> ring

omit [BoundarylessManifold IM M] [T2Space M] [CompactSpace M] in
/-- **General-`k` (`0 < k`) Exact Strain Error Identity**:
Extends `MaterialHaarRoom.ordinary_double_kernel_strain_error` to ANY harmonic `k : ℤ` (`0 < k`)
satisfying `(k : ℝ) * u^2 = 2 * wave l`. -/
theorem ordinary_double_kernel_strain_error_general
    {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j_slot : Fin P.count) (c y : X) (hc : c ∈ P.window)
    (t : body (P.sheet j_slot) (P.arity j_slot))
    (q : (N₁.row c).ker) (u : ℝ) (hu : 0 < u) (A B : SchwartzMap X ℂ)
    (a b : SchwartzMap X (StrongDual ℝ X)) (χ : X → ℝ)
    {κ : Type*} [DecidableEq κ] (l : κ) (k : ℤ) (hk : 0 < k)
    (φ : κ → X → ℝ) (wave : κ → ℝ) (center : X)
    (hpulse : (k : ℝ) * u ^ 2 = 2 * wave l) :
    let x := c + u • y
    let G := F₁ ∘ (chart.symm : X → M)
    let field := P.original j_slot
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency pt
    let β := field.angular.right pt
    let kv := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
    let carrier := materialIntegerPhase (Finsupp.single l k) φ wave
    let cov := ordinaryReturnCovectors c u β carrier A B a b
    let H := (homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).1) x kv : ℂ) +
      Complex.I * (homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).2) x kv : ℂ)
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    (φ l =ᶠ[𝓝 x] fun z ↦ ξ (z - center)) → DifferentiableAt ℝ χ x →
    H - carrier x * (χ x : ℂ) * (P.ordinaryKernelAction j_slot c t 2 A B y q +
        Complex.I * 2 * ((sym (a y) q : ℂ) + Complex.I * (sym (b y) q : ℂ))) =
      carrier x * P.ordinaryDoubleKernelRemainder j_slot c y t q u A B a b χ := by
  intro x G field pt ξ β kv carrier cov H sym affine reg
  have phase := single_harmonic_character_speed l k hk φ wave ξ center x u hu hpulse affine
  let f := fun (Q : SchwartzMap X ℂ) z ↦ (χ z : ℂ) * ((u : ℂ) * (carrier z * Q (u⁻¹ • (z - c))))
  let g := fun z ↦ (χ z : ℂ) * ((u : ℂ) ^ 2 * carrier z)
  let up := fun (h : SchwartzMap X (StrongDual ℝ X)) z ↦
    (InnerProductSpace.toDual ℝ X).symm (h (u⁻¹ • (z - c)))
  let col := fun (h : SchwartzMap X (StrongDual ℝ X)) ↦
    (homogeneousStress N₁.stress G (fun z ↦ (g z).re • up h z) x kv : ℂ) +
      Complex.I * (homogeneousStress N₁.stress G (fun z ↦ (g z).im • up h z) x kv : ℂ)
  let read := fun (s : ℝ) (h : SchwartzMap X ℂ) ↦
    ordinaryColumnStrain N₁.stress G (β 0) (f h) x kv +
      Complex.I * (s : ℂ) * ordinaryColumnStrain N₁.stress G (β 1) (f h) x kv
  have cols : H = (read 1 A + read (-1) B) + (col a + Complex.I * col b) := by
    have h := ordinaryReturnCovectors_stress_columns N₁.stress G c u β carrier A B a b χ x kv reg phase.1
    dsimp only at h
    rw [h]
    dsimp only [read, col, up, g, f]
    push_cast
    ring
  let kfun := fun z ↦ metricKernelProjection (N₁.metric z) (N₁.row z) q.val
  let rem := fun (s : ℝ) (h : SchwartzMap X ℂ) ↦
    let sy := P.ordinaryOffsetSymbols j_slot c t q s
    ordinaryOffsetRemainder u 2 c sy.1 sy.2.1 sy.2.2 h y
  let cut := fun (s : ℝ) ↦ (mixedStressCovector N₁.stress (fderiv ℝ χ x) (β 0) kv : ℂ) +
    Complex.I * (s : ℂ) * (mixedStressCovector N₁.stress (fderiv ℝ χ x) (β 1) kv : ℂ)
  let comp := fun (h : SchwartzMap X (StrongDual ℝ X)) ↦
    (χ x : ℂ) * (Complex.I * 2) * (mixedStressCovector N₁.stress ξ (h y) (kv - q.val) : ℂ) +
      (u : ℂ) ^ 2 * ((χ x : ℂ) * (homogeneousStress N₁.stress G (up h) x kv : ℂ) +
        (mixedStressCovector N₁.stress (fderiv ℝ χ x) (h y) kv : ℂ))
  have cut_real (s : ℝ) (h : SchwartzMap X ℂ) :
      read s h = carrier x * ((χ x : ℂ) *
        (let sy := P.ordinaryOffsetSymbols j_slot c t q s
         ordinaryOffsetOperator u 2 c sy.1 sy.2.1 sy.2.2 h y) +
        (u : ℂ) * h y * cut s) := by
    let A0 := fun (i : Fin 2) z ↦ (mixedStressCovector N₁.stress ξ (β i) (kfun z) : ℂ)
    let Q0 := fun (i : Fin 2) (a' : Fin n) z ↦
      (mixedStressCovector N₁.stress (EuclideanSpace.proj a') (β i) (kfun z) : ℂ)
    let Γ0 := fun (i : Fin 2) z ↦ (homogeneousStress N₁.stress G
      (fun _ ↦ (InnerProductSpace.toDual ℝ X).symm (β i)) z (kfun z) : ℂ)
    have h0 := ordinaryOffsetOperator_cut_column N₁.stress G ξ (β 0) kfun c u 2 hu.ne'
      carrier χ h y phase.1 reg phase.2
    have h1 := ordinaryOffsetOperator_cut_column N₁.stress G ξ (β 1) kfun c u 2 hu.ne'
      carrier χ h y phase.1 reg phase.2
    dsimp only [read, cut]
    rw [h0, h1]
    have hjoin :
        (let sy := P.ordinaryOffsetSymbols j_slot c t q s
         ordinaryOffsetOperator u 2 c sy.1 sy.2.1 sy.2.2 h y) =
        ordinaryOffsetOperator u 2 c (A0 0) (Q0 0) (Γ0 0) h y +
          (Complex.I * (s : ℂ)) * ordinaryOffsetOperator u 2 c (A0 1) (Q0 1) (Γ0 1) h y := by
      dsimp only [MaterialHaarRoom.ordinaryOffsetSymbols, MaterialHaarRoom.projectedOrdinarySymbol,
        ordinaryOffsetOperator, A0, Q0, Γ0, kfun, field, pt, ξ, β]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hsum :
          (∑ i : Fin n,
            ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0) (kfun (c + u • y)) : ℂ) +
              Complex.I * (s : ℂ) *
                (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1) (kfun (c + u • y)) : ℂ)) *
              fderiv ℝ (h : X → ℂ) y (axisₛ i)) =
          ∑ i : Fin n,
            ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0) (kfun (c + u • y)) : ℂ) *
              fderiv ℝ (h : X → ℂ) y (axisₛ i) +
            Complex.I * (s : ℂ) *
              ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1) (kfun (c + u • y)) : ℂ) *
                fderiv ℝ (h : X → ℂ) y (axisₛ i))) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]; ring
    rw [hjoin]
    dsimp only [A0, Q0, Γ0, kfun, x]
    ring
  have cancel := P.two_column_offset_residual std j_slot c hc t 2 u hu A B y q
  have modes : read 1 A + read (-1) B - carrier x * (χ x : ℂ) * P.ordinaryKernelAction j_slot c t 2 A B y q =
      carrier x * ((χ x : ℂ) * (rem 1 A + rem (-1) B) + (u : ℂ) * (A y * cut 1 + B y * cut (-1))) := by
    rw [cut_real 1 A, cut_real (-1) B]
    dsimp only [rem]
    linear_combination carrier x * (χ x : ℂ) * cancel
  have lawC (h : SchwartzMap X (StrongDual ℝ X)) :
      col h - carrier x * (χ x : ℂ) * (Complex.I * 2) * (sym (h y) q : ℂ) = carrier x * comp h :=
    varying_complement_strain_of_speed N₁.stress G ξ c y u hu.ne' q.val kv h χ carrier phase.1 phase.2 reg
  rw [cols]
  change _ = carrier x * ((χ x : ℂ) * (rem 1 A + rem (-1) B) +
    (u : ℂ) * (A y * cut 1 + B y * cut (-1)) + comp a + Complex.I * comp b)
  linear_combination modes + lawC a + Complex.I * lawC b

/-! ### Local Convex-Ball Divided-Difference & Offset-Remainder Bounds -/

/-- Local version of `OrdinaryOffsetCoefficientPrice` restricted to a convex closed ball `K`. -/
def OrdinaryOffsetCoefficientPriceOn (K : Set X) (b : ℝ) (J : ℕ) (C : ℝ)
    (A : X → ℂ) (dir : Fin n → X → ℂ) (Γ : X → ℂ) : Prop :=
  (∀ k ≤ J, ∀ x ∈ K, b ^ k * ‖iteratedFDeriv ℝ (k + 2) A x‖ ≤ C / b) ∧
  (∀ i, ∀ k ≤ J, ∀ x ∈ K, b ^ k * ‖iteratedFDeriv ℝ (k + 1) (dir i) x‖ ≤ C) ∧
  (∀ k ≤ J, ∀ x ∈ K, b ^ k * ‖iteratedFDeriv ℝ k Γ x‖ ≤ C / b)

private theorem local_dilatedJet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set X} (opΩ : IsOpen Ω) (g : X → F) (regular : ContDiffOn ℝ ∞ g Ω)
    (c : X) (d : ℝ) (hd : 0 ≤ d) (k : ℕ) (Y : X) (hmem : c + d • Y ∈ Ω) :
    ‖iteratedFDeriv ℝ k (fun y ↦ g (c + d • y)) Y‖ =
      d ^ k * ‖iteratedFDeriv ℝ k g (c + d • Y)‖ := by
  let shifted := fun y : X ↦ g (c + y)
  have hsh : ContDiffAt ℝ k shifted (d • Y) :=
    ((regular.contDiffAt (opΩ.mem_nhds hmem)).of_le (by simp)).comp (d • Y)
      (contDiffAt_const.add contDiffAt_id)
  have hscaled : iteratedFDeriv ℝ k (fun y ↦ shifted (d • y)) Y =
      d ^ k • iteratedFDeriv ℝ k shifted (d • Y) := by
    let sm : X →L[ℝ] X := d • ContinuousLinearMap.id ℝ X
    have h1 := ContinuousLinearMap.iteratedFDeriv_comp_right sm hsh Y (i := k) le_rfl
    change iteratedFDeriv ℝ k (shifted ∘ sm) Y = _ at h1
    have h2 : (fun y ↦ shifted (d • y)) = shifted ∘ sm := rfl
    rw [h2, h1]
    ext m
    simp [sm, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.map_smul_univ, Finset.prod_const]
  change ‖iteratedFDeriv ℝ k (fun y ↦ shifted (d • y)) Y‖ = _
  rw [hscaled, norm_smul, norm_pow, Real.norm_of_nonneg hd]
  exact congrArg (fun T ↦ d ^ k * ‖T‖)
    (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := g) k c (d • Y))

private theorem local_difference_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set X} (opΩ : IsOpen Ω) (g : X → F) (regular : ContDiffOn ℝ ∞ g Ω)
    (c : X) (d : ℝ) (hd : 0 < d) (Y : X) (hmem : c + d • Y ∈ Ω) :
    fderiv ℝ (materialFirstDifference d c g) Y = fderiv ℝ g (c + d • Y) ∧
    fderiv ℝ (materialSecondDifference d c g) Y = materialFirstDifference d c (fderiv ℝ g) Y := by
  let scale := d • ContinuousLinearMap.id ℝ X
  have affine : HasFDerivAt (fun z : X ↦ c + d • z) scale Y :=
    scale.hasFDerivAt.const_add c
  have deriv : HasFDerivAt (fun z ↦ g (c + d • z)) (d • fderiv ℝ g (c + d • Y)) Y := by
    have original := ((regular.contDiffAt (opΩ.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt.comp Y affine
    convert original using 1
    ext v; simp [scale]
  constructor
  · have he := (((deriv.sub_const (g c)).const_smul d⁻¹).fderiv)
    simpa [materialFirstDifference, smul_smul, hd.ne'] using he
  · have he := ((((deriv.sub_const (g c)).sub
      ((fderiv ℝ g c).hasFDerivAt.const_smul d)).const_smul ((d⁻¹) ^ 2)).fderiv)
    have scaled : (d⁻¹) ^ 2 * d = d⁻¹ := by field_simp
    simpa [materialFirstDifference, materialSecondDifference, smul_sub, smul_smul, scaled] using he

private theorem local_mean_lipschitz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : X → F) (Y : X) (atZero : g 0 = 0)
    (hdiff : ∀ z ∈ closedBall (0 : X) ‖Y‖, DifferentiableAt ℝ g z)
    (M₀ : ℝ) (bound : ∀ z ∈ closedBall (0 : X) ‖Y‖, ‖fderiv ℝ g z‖ ≤ M₀) :
    ‖g Y‖ ≤ M₀ * ‖Y‖ := by
  have ha := (convex_closedBall (0 : X) ‖Y‖).norm_image_sub_le_of_norm_fderiv_le
    hdiff bound (mem_closedBall_self (norm_nonneg Y)) (show Y ∈ closedBall (0 : X) ‖Y‖ by simp)
  simpa only [atZero, sub_zero] using ha

/-- Local version of `material_divided_difference_prices` on any closed ball `closedBall c R ⊆ Ω`. -/
theorem local_material_divided_difference_prices {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set X} (opΩ : IsOpen Ω) (c : X) {R : ℝ} (hball : closedBall c R ⊆ Ω)
    (g : X → F) (regular : ContDiffOn ℝ ∞ g Ω)
    (b d : ℝ) (hd : 0 < d) (hb : d ≤ b) (J : ℕ) (K : ℝ) (nn : 0 ≤ K)
    (Y : X) (hY : c + d • Y ∈ closedBall c R) :
    let K_ball := closedBall c R
    let price := fun (shift : ℕ) (fee : ℝ) ↦ ∀ k ≤ J, ∀ x ∈ K_ball,
      b ^ k * ‖iteratedFDeriv ℝ (k + shift) g x‖ ≤ fee
    (price 0 K → ∀ k ≤ J, ‖iteratedFDeriv ℝ k (fun y ↦ g (c + d • y)) Y‖ ≤ K) ∧
    (price 1 K → ∀ k ≤ J, ‖iteratedFDeriv ℝ k (materialFirstDifference d c g) Y‖ ≤ K * (1 + ‖Y‖)) ∧
    (price 2 (K / b) → ∀ k ≤ J, ‖iteratedFDeriv ℝ k (materialSecondDifference d c g) Y‖ ≤
      (K / b) * (1 + ‖Y‖) ^ 2) := by
  intro K_ball price
  have bp : 0 < b := hd.trans_le hb
  have hYnorm : d * ‖Y‖ ≤ R := by
    have h1 := mem_closedBall.mp hY
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hd.le] at h1
    exact h1
  have hseg : ∀ z ∈ closedBall (0 : X) ‖Y‖, c + d • z ∈ K_ball := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left hz hd.le).trans hYnorm
  have hYΩ : c + d • Y ∈ Ω := hball hY
  have hpre : IsOpen ((fun z : X ↦ c + d • z) ⁻¹' Ω) :=
    opΩ.preimage (continuous_const.add (continuous_id.const_smul d))
  have hdg : ContDiffOn ℝ ∞ (fderiv ℝ g) Ω := regular.fderiv_of_isOpen opΩ (by simp)
  have hddg : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ g)) Ω := hdg.fderiv_of_isOpen opΩ (by simp)
  have dclip (k : ℕ) (a : ℝ) (ha : 0 ≤ a) : d ^ k * a ≤ b ^ k * a := by gcongr
  have hfd1_eq : EqOn (fderiv ℝ (materialFirstDifference d c g))
      (fun z ↦ fderiv ℝ g (c + d • z)) ((fun z : X ↦ c + d • z) ⁻¹' Ω) :=
    fun z hz ↦ (local_difference_fderiv opΩ g regular c d hd z hz).1
  have hfd2_eq : EqOn (fderiv ℝ (materialSecondDifference d c g))
      (materialFirstDifference d c (fderiv ℝ g)) ((fun z : X ↦ c + d • z) ⁻¹' Ω) :=
    fun z hz ↦ (local_difference_fderiv opΩ g regular c d hd z hz).2
  have hfd_dg_eq : EqOn (fderiv ℝ (materialFirstDifference d c (fderiv ℝ g)))
      (fun z ↦ fderiv ℝ (fderiv ℝ g) (c + d • z)) ((fun z : X ↦ c + d • z) ⁻¹' Ω) :=
    fun z hz ↦ (local_difference_fderiv opΩ (fderiv ℝ g) hdg c d hd z hz).1
  refine ⟨?_, ?_, ?_⟩
  · intro pay k hk
    rw [local_dilatedJet opΩ g regular c d hd.le k Y hYΩ]
    exact (dclip k _ (norm_nonneg _)).trans (by simpa using pay k hk (c + d • Y) hY)
  · intro pay k hk
    rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero]
      have hdiff1 : ∀ z ∈ closedBall (0 : X) ‖Y‖, DifferentiableAt ℝ (materialFirstDifference d c g) z := by
        intro z hz
        have hcomp : ContDiffAt ℝ ∞ (fun w ↦ g (c + d • w)) z :=
          (regular.contDiffAt (opΩ.mem_nhds (hball (hseg z hz)))).comp z
            (contDiffAt_const.add (contDiffAt_id.const_smul d))
        exact ((hcomp.sub contDiffAt_const).const_smul d⁻¹).differentiableAt (by simp)
      have hgrad1 : ∀ z ∈ closedBall (0 : X) ‖Y‖, ‖fderiv ℝ (materialFirstDifference d c g) z‖ ≤ K := by
        intro z hz
        rw [hfd1_eq (hball (hseg z hz))]
        simpa only [zero_add, pow_zero, one_mul, norm_iteratedFDeriv_one] using
          pay 0 (Nat.zero_le _) (c + d • z) (hseg z hz)
      exact (local_mean_lipschitz _ Y (by simp [materialFirstDifference]) hdiff1 K hgrad1).trans
        (by nlinarith only [nn])
    · rw [← norm_iteratedFDeriv_fderiv]
      have hev : fderiv ℝ (materialFirstDifference d c g) =ᶠ[𝓝 Y] fun z ↦ fderiv ℝ g (c + d • z) :=
        hfd1_eq.eventuallyEq_of_mem (hpre.mem_nhds hYΩ)
      rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds,
        local_dilatedJet opΩ (fderiv ℝ g) hdg c d hd.le k Y hYΩ, norm_iteratedFDeriv_fderiv]
      exact ((dclip k _ (norm_nonneg _)).trans (pay k (by omega) (c + d • Y) hY)).trans
        (by nlinarith only [mul_nonneg nn (norm_nonneg Y)])
  · intro pay k hk
    let R0 := K / b
    have nr : 0 ≤ R0 := div_nonneg nn bp.le
    have hhess : ∀ z ∈ closedBall (0 : X) ‖Y‖, ‖fderiv ℝ (fderiv ℝ g) (c + d • z)‖ ≤ R0 := by
      intro z hz
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      simpa only [zero_add, pow_zero, one_mul] using pay 0 (Nat.zero_le _) (c + d • z) (hseg z hz)
    have hdiff_grad : ∀ z ∈ closedBall (0 : X) ‖Y‖,
        DifferentiableAt ℝ (materialFirstDifference d c (fderiv ℝ g)) z := by
      intro z hz
      have hcomp : ContDiffAt ℝ ∞ (fun w ↦ fderiv ℝ g (c + d • w)) z :=
        (hdg.contDiffAt (opΩ.mem_nhds (hball (hseg z hz)))).comp z
          (contDiffAt_const.add (contDiffAt_id.const_smul d))
      exact ((hcomp.sub contDiffAt_const).const_smul d⁻¹).differentiableAt (by simp)
    have hgrad2 : ∀ z ∈ closedBall (0 : X) ‖Y‖, ‖fderiv ℝ (materialSecondDifference d c g) z‖ ≤ R0 * ‖z‖ := by
      intro z hz
      rw [hfd2_eq (hball (hseg z hz))]
      have hsub : closedBall (0 : X) ‖z‖ ⊆ closedBall (0 : X) ‖Y‖ := by
        intro w hw
        rw [mem_closedBall, dist_zero_right] at hw hz ⊢
        exact hw.trans hz
      exact local_mean_lipschitz _ z (by simp [materialFirstDifference])
        (fun w hw ↦ hdiff_grad w (hsub hw)) R0 (fun w hw ↦ by
          rw [hfd_dg_eq (hball (hseg w (hsub hw)))]
          exact hhess w (hsub hw))
    rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero]
      have hdiff2 : ∀ z ∈ closedBall (0 : X) ‖Y‖, DifferentiableAt ℝ (materialSecondDifference d c g) z := by
        intro z hz
        have hcomp : ContDiffAt ℝ ∞ (fun w ↦ g (c + d • w)) z :=
          (regular.contDiffAt (opΩ.mem_nhds (hball (hseg z hz)))).comp z
            (contDiffAt_const.add (contDiffAt_id.const_smul d))
        exact (((hcomp.sub contDiffAt_const).sub
          ((fderiv ℝ g c).contDiff.contDiffAt.const_smul d)).const_smul ((d⁻¹) ^ 2)).differentiableAt (by simp)
      have hbound := local_mean_lipschitz _ Y (by simp [materialSecondDifference]) hdiff2 (R0 * ‖Y‖)
        (fun z hz ↦ (hgrad2 z hz).trans (mul_le_mul_of_nonneg_left (by simpa using hz) nr))
      exact hbound.trans (by nlinarith only [nr, mul_nonneg nr (norm_nonneg Y)])
    · rcases k with _ | k
      · rw [norm_iteratedFDeriv_one]
        exact (hgrad2 Y (by simp)).trans
          (by nlinarith only [nr, mul_nonneg nr (norm_nonneg Y), mul_nonneg nr (sq_nonneg ‖Y‖)])
      · rw [← norm_iteratedFDeriv_fderiv]
        have hev2 : fderiv ℝ (materialSecondDifference d c g) =ᶠ[𝓝 Y]
            materialFirstDifference d c (fderiv ℝ g) :=
          hfd2_eq.eventuallyEq_of_mem (hpre.mem_nhds hYΩ)
        rw [(hev2.iteratedFDeriv ℝ (k + 1)).eq_of_nhds, ← norm_iteratedFDeriv_fderiv]
        have hev3 : fderiv ℝ (materialFirstDifference d c (fderiv ℝ g)) =ᶠ[𝓝 Y]
            fun z ↦ fderiv ℝ (fderiv ℝ g) (c + d • z) :=
          hfd_dg_eq.eventuallyEq_of_mem (hpre.mem_nhds hYΩ)
        rw [(hev3.iteratedFDeriv ℝ k).eq_of_nhds,
          local_dilatedJet opΩ (fderiv ℝ (fderiv ℝ g)) hddg c d hd.le k Y hYΩ,
          norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
        exact ((dclip k _ (norm_nonneg _)).trans (pay k (by omega) (c + d • Y) hY)).trans
          (by nlinarith only [mul_nonneg nr (norm_nonneg Y), mul_nonneg nr (sq_nonneg ‖Y‖)])

private theorem local_product_le
    {O : Set X} (opO : IsOpen O)
    (g : X → ℂ) (h : X → ℂ) (Y : X) (hYO : Y ∈ O) (sg : ContDiffOn ℝ ∞ g O) (sh : ContDiffOn ℝ ∞ h O)
    (k j : ℕ) (K F₀ : ℝ) (hK : 0 ≤ K)
    (gjet : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g Y‖ ≤ K * (1 + ‖Y‖) ^ 2)
    (hjet : ∀ s ≤ j, (1 + ‖Y‖) ^ (k + 2) * ‖iteratedFDeriv ℝ s h Y‖ ≤ F₀) :
    (1 + ‖Y‖) ^ k * ‖iteratedFDeriv ℝ j (fun y ↦ g y * h y) Y‖ ≤ (2 : ℝ) ^ j * K * F₀ := by
  let W := 1 + ‖Y‖
  have pw : 0 ≤ W := by positivity
  have hmul := local_norm_iteratedFDeriv_mul_le opO sg sh hYO j
  apply (mul_le_mul_of_nonneg_left hmul (pow_nonneg pw k)).trans
  rw [Finset.mul_sum]
  calc
    ∑ i ∈ Finset.range (j + 1),
        W ^ k * ((j.choose i : ℝ) * ‖iteratedFDeriv ℝ i g Y‖ * ‖iteratedFDeriv ℝ (j - i) h Y‖)
      ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (K * F₀) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        calc
          W ^ k * ((j.choose i : ℝ) * ‖iteratedFDeriv ℝ i g Y‖ * ‖iteratedFDeriv ℝ (j - i) h Y‖)
            ≤ W ^ k * ((j.choose i : ℝ) * (K * W ^ 2) * ‖iteratedFDeriv ℝ (j - i) h Y‖) := by
              gcongr; exact gjet i hij
          _ = (j.choose i : ℝ) * K * (W ^ (k + 2) * ‖iteratedFDeriv ℝ (j - i) h Y‖) := by
              rw [pow_add]; ring
          _ ≤ (j.choose i : ℝ) * K * F₀ :=
              mul_le_mul_of_nonneg_left (hjet (j - i) (Nat.sub_le j i)) (by positivity)
          _ = (j.choose i : ℝ) * (K * F₀) := by ring
    _ = ((∑ i ∈ Finset.range (j + 1), j.choose i : ℕ) : ℝ) * (K * F₀) := by
        push_cast; rw [Finset.sum_mul]
    _ = (2 : ℝ) ^ j * K * F₀ := by rw [Nat.sum_range_choose]; push_cast; ring

/-- Local cutoff-multiplied version of `ordinaryOffsetRemainder_rectangle`:
Requires `A, dir, Γ` to be smooth ONLY on open `Ω ⊇ closedBall c R ⊇ tsupport χ` and priced
ONLY on `closedBall c R`, avoiding any global extension! -/
theorem local_ordinaryOffsetRemainder_cut_bound
    {Ω : Set X} (opΩ : IsOpen Ω) (c : X) {R : ℝ} (hball : closedBall c R ⊆ Ω)
    (u b : ℝ) (hu : 0 < u) (hub : u ≤ b) (hb1 : b ≤ 1)
    (J : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (A : X → ℂ) (dir : Fin n → X → ℂ) (Γ : X → ℂ)
    (sa : ContDiffOn ℝ ∞ A Ω) (sd : ∀ i, ContDiffOn ℝ ∞ (dir i) Ω) (sg : ContDiffOn ℝ ∞ Γ Ω)
    (price : OrdinaryOffsetCoefficientPriceOn (closedBall c R) b J K A dir Γ)
    (χ : X → ℝ) (bχ : Pos) (Cχ : ℝ)
    (hχjet : ForcingJet J bχ univ univ χ Cχ) (hχsupp : tsupport χ ⊆ closedBall c R)
    (f : SchwartzMap X ℂ) {p l : ℕ} (hp : p ≤ J) (hl : l ≤ J) (Y : X) :
    (1 + ‖Y‖) ^ p *
      ‖iteratedFDeriv ℝ l (fun z ↦ (χ (c + u • z) : ℂ) * ordinaryOffsetRemainder u 2 c A dir Γ f z) Y‖ ≤
      (2 : ℝ) ^ l * ((max 1 (u / (bχ : ℝ))) ^ J * Cχ) *
        ((u / b) * ((n + 2 : ℕ) : ℝ) * 3 * (2 : ℝ) ^ l * K * ordinarySchwartzRectangle n J f) := by
  classical
  have hCχ0 : 0 ≤ Cχ := hχjet.budget.2.1
  have hmax1 : (1 : ℝ) ≤ max 1 (u / (bχ : ℝ)) := le_max_left _ _
  have hrect0 : 0 ≤ ordinarySchwartzRectangle n J f := by
    unfold ordinarySchwartzRectangle
    exact mul_nonneg (by positivity) (apply_nonneg _ _)
  by_cases hhit : c + u • Y ∈ tsupport χ
  · have hYball : c + u • Y ∈ closedBall c R := hχsupp hhit
    have hYΩ : c + u • Y ∈ Ω := hball hYball
    have bp : 0 < b := hu.trans_le hub
    have nkb : 0 ≤ K / b := div_nonneg hK bp.le
    let C0 : ℝ := 3 * (K / b)
    have hC0 : 0 ≤ C0 := mul_nonneg (by norm_num) nkb
    have kbc : K / b ≤ C0 := by dsimp only [C0]; linarith
    have kc : K ≤ C0 := ((le_div_iff₀ bp).2 (mul_le_of_le_one_right hK hb1)).trans kbc
    let W := 1 + ‖Y‖
    have wn : 0 ≤ W := by positivity
    have wone : 1 ≤ W := by dsimp only [W]; linarith [norm_nonneg Y]
    have w2 : W ≤ W ^ 2 := by nlinarith only [wone, sq_nonneg (W - 1)]
    let Index := Unit ⊕ (Fin n ⊕ Unit)
    let g_idx : Index → X → ℂ := Sum.elim
      (fun _ y ↦ (Complex.I * (2 : ℂ)) * materialSecondDifference u c A y)
      (Sum.elim (fun i ↦ materialFirstDifference u c (dir i)) (fun _ y ↦ Γ (c + u • y)))
    let h_idx : Index → X → ℂ := Sum.elim (fun _ ↦ (f : X → ℂ))
      (Sum.elim (fun i y ↦ fderiv ℝ (f : X → ℂ) y (axisₛ i)) (fun _ ↦ (f : X → ℂ)))
    let V_open : Set X := (fun z : X ↦ c + u • z) ⁻¹' Ω
    have opV : IsOpen V_open := opΩ.preimage (continuous_const.add (continuous_id.const_smul u))
    have hYV : Y ∈ V_open := hYΩ
    have haffOn : ContDiffOn ℝ ∞ (fun z : X ↦ c + u • z) V_open :=
      (contDiff_const.add (contDiff_id.const_smul u)).contDiffOn
    have haff : ContDiffAt ℝ ∞ (fun z : X ↦ c + u • z) Y :=
      contDiffAt_const.add (contDiffAt_id.const_smul u)
    have hprod_smOn (a : Index) : ContDiffOn ℝ ∞ (g_idx a) V_open ∧ ContDiffOn ℝ ∞ (h_idx a) V_open := by
      rcases a with _ | (i | _)
      · refine ⟨?_, f.smooth'.contDiffOn⟩
        have hA : ContDiffOn ℝ ∞ (fun z ↦ A (c + u • z)) V_open := sa.comp haffOn (fun _ hz ↦ hz)
        have hmd : ContDiffOn ℝ ∞ (materialSecondDifference u c A) V_open :=
          (((hA.sub contDiffOn_const).sub
            ((fderiv ℝ A c).contDiff.contDiffOn.const_smul u)).const_smul ((u⁻¹) ^ 2))
        exact contDiffOn_const.mul hmd
      · refine ⟨?_, ((f.smooth'.fderiv_right (by simp)).clm_apply contDiff_const).contDiffOn⟩
        have hD : ContDiffOn ℝ ∞ (fun z ↦ dir i (c + u • z)) V_open := (sd i).comp haffOn (fun _ hz ↦ hz)
        exact (hD.sub contDiffOn_const).const_smul u⁻¹
      · exact ⟨sg.comp haffOn (fun _ hz ↦ hz), f.smooth'.contDiffOn⟩
    have hprod_sm (a : Index) : ContDiffAt ℝ ∞ (g_idx a) Y ∧ ContDiffAt ℝ ∞ (h_idx a) Y :=
      ⟨(hprod_smOn a).1.contDiffAt (opV.mem_nhds hYV), (hprod_smOn a).2.contDiffAt (opV.mem_nhds hYV)⟩
    have hgp (a : Index) (i : ℕ) (hi : i ≤ l) : ‖iteratedFDeriv ℝ i (g_idx a) Y‖ ≤ C0 * W ^ 2 := by
      have ij : i ≤ J := hi.trans hl
      rcases a with _ | (idx | _)
      · have hmd : ContDiffAt ℝ ∞ (materialSecondDifference u c A) Y := by
          have hA := (sa.contDiffAt (opΩ.mem_nhds hYΩ)).comp Y haff
          exact (((hA.sub contDiffAt_const).sub
            ((fderiv ℝ A c).contDiff.contDiffAt.const_smul u)).const_smul ((u⁻¹) ^ 2))
        change ‖iteratedFDeriv ℝ i (fun y ↦ (Complex.I * (2 : ℂ)) • materialSecondDifference u c A y) Y‖ ≤ _
        rw [iteratedFDeriv_const_smul_apply' (hmd.of_le (by simp)), norm_smul, norm_mul,
          Complex.norm_I, one_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have raw := (local_material_divided_difference_prices opΩ c hball A sa b u hu hub J K hK Y hYball).2.2
          price.1 i ij
        calc
          2 * ‖iteratedFDeriv ℝ i (materialSecondDifference u c A) Y‖
            ≤ 2 * ((K / b) * W ^ 2) := mul_le_mul_of_nonneg_left raw (by norm_num)
          _ ≤ C0 * W ^ 2 := by dsimp only [C0]; nlinarith [mul_nonneg nkb (sq_nonneg W)]
      · have first := (local_material_divided_difference_prices opΩ c hball (dir idx) (sd idx)
          b u hu hub J K hK Y hYball).2.1 (price.2.1 idx) i ij
        exact first.trans (mul_le_mul kc w2 wn (nkb.trans kbc))
      · have base := (local_material_divided_difference_prices opΩ c hball Γ sg
          b u hu hub J (K / b) nkb Y hYball).1 (by simpa using price.2.2) i ij
        exact base.trans (kbc.trans (le_mul_of_one_le_right (nkb.trans kbc) (wone.trans w2)))
    have hhp (a : Index) (s : ℕ) (hs : s ≤ l) :
        W ^ (p + 2) * ‖iteratedFDeriv ℝ s (h_idx a) Y‖ ≤ ordinarySchwartzRectangle n J f := by
      have hsJ : s ≤ J := hs.trans hl
      have hbase (m : ℕ) (hm : m ≤ J + 1) :
          W ^ (p + 2) * ‖iteratedFDeriv ℝ m (f : X → ℂ) Y‖ ≤ ordinarySchwartzRectangle n J f :=
        SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (J + 2, J + 1)) (by omega) hm f Y
      rcases a with _ | (idx | _)
      · exact hbase s (by omega)
      · have h1 := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (c := axisₛ idx) (n := s) (x := Y)
          ((f.smooth'.fderiv_right (by simp)).contDiffAt) (by simp)
        rw [norm_iteratedFDeriv_fderiv] at h1
        have hax : ‖axisₛ idx‖ ≤ 1 := by simp [EuclideanSpace.norm_single]
        exact (mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_of_le_one_left (norm_nonneg _) hax)) (pow_nonneg wn _)).trans
          (hbase (s + 1) (by omega))
      · exact hbase s (by omega)
    have hrem_bound : ∀ s ≤ l, W ^ p * ‖iteratedFDeriv ℝ s (ordinaryOffsetRemainder u 2 c A dir Γ f) Y‖ ≤
        (u / b) * ((n + 2 : ℕ) : ℝ) * 3 * (2 : ℝ) ^ l * K * ordinarySchwartzRectangle n J f := by
      intro s hs
      let total := fun y ↦ ∑ a : Index, g_idx a y * h_idx a y
      have htot_sm : ContDiffAt ℝ ∞ total Y :=
        ContDiffAt.sum fun a _ ↦ (hprod_sm a).1.mul (hprod_sm a).2
      have heq : ordinaryOffsetRemainder u 2 c A dir Γ f = fun y ↦ u • total y := by
        funext y
        simp [ordinaryOffsetRemainder, total, Index, Fintype.sum_sum_type, g_idx, h_idx,
          Complex.real_smul, add_assoc]
      rw [heq, iteratedFDeriv_const_smul_apply' (htot_sm.of_le (by simp)), norm_smul,
        Real.norm_of_nonneg hu.le]
      have hsumj : iteratedFDeriv ℝ s total Y =
          ∑ a : Index, iteratedFDeriv ℝ s (fun y ↦ g_idx a y * h_idx a y) Y :=
        iteratedFDeriv_fun_sum_apply fun a _ ↦ ((hprod_sm a).1.mul (hprod_sm a).2).of_le (by simp)
      rw [hsumj]
      have hterm (a : Index) : W ^ p * ‖iteratedFDeriv ℝ s (fun y ↦ g_idx a y * h_idx a y) Y‖ ≤
          (2 : ℝ) ^ s * C0 * ordinarySchwartzRectangle n J f :=
        local_product_le opV (g_idx a) (h_idx a) Y hYV (hprod_smOn a).1 (hprod_smOn a).2 p s C0 _ hC0
          (fun i hi ↦ hgp a i (hi.trans hs)) (fun r hr ↦ hhp a r (hr.trans hs))
      calc
        W ^ p * (u * ‖∑ a : Index, iteratedFDeriv ℝ s (fun y ↦ g_idx a y * h_idx a y) Y‖)
          ≤ u * (W ^ p * ∑ a : Index, ‖iteratedFDeriv ℝ s (fun y ↦ g_idx a y * h_idx a y) Y‖) := by
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg wn p)) hu.le
        _ ≤ u * ∑ a : Index, (2 : ℝ) ^ s * C0 * ordinarySchwartzRectangle n J f := by
            rw [Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hterm a) hu.le
        _ ≤ u * ∑ _a : Index, (2 : ℝ) ^ l * C0 * ordinarySchwartzRectangle n J f := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ ?_) hu.le
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) hC0) hrect0
        _ = (u / b) * ((n + 2 : ℕ) : ℝ) * 3 * (2 : ℝ) ^ l * K * ordinarySchwartzRectangle n J f := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Index, Fintype.card_sum,
              Fintype.card_unit, Fintype.card_fin, C0]
            push_cast; ring
    have hχ_smOn : ContDiffOn ℝ ∞ (fun z ↦ (χ (c + u • z) : ℂ)) V_open :=
      (Complex.ofRealCLM.contDiff.comp ((contDiffOn_univ.mp hχjet.smooth).comp (contDiff_const.add (contDiff_id.const_smul u)))).contDiffOn
    have hrem_smOn : ContDiffOn ℝ ∞ (ordinaryOffsetRemainder u 2 c A dir Γ f) V_open := by
      have heq : ordinaryOffsetRemainder u 2 c A dir Γ f =
          fun y ↦ u • ∑ a : Index, g_idx a y * h_idx a y := by
        funext y
        simp [ordinaryOffsetRemainder, Index, Fintype.sum_sum_type, g_idx, h_idx,
          Complex.real_smul, add_assoc]
      rw [heq]
      exact (ContDiffOn.sum fun a _ ↦ (hprod_smOn a).1.mul (hprod_smOn a).2).const_smul u
    have hχ_der (i : ℕ) (hi : i ≤ l) :
        ‖iteratedFDeriv ℝ i (fun z ↦ (χ (c + u • z) : ℂ)) Y‖ ≤
          (max 1 (u / (bχ : ℝ))) ^ J * Cχ := by
      have hiJ : i ≤ J := hi.trans hl
      have h1 : ‖iteratedFDeriv ℝ i (fun z ↦ (χ (c + u • z) : ℂ)) Y‖ ≤
          ‖iteratedFDeriv ℝ i (fun z ↦ χ (c + u • z)) Y‖ := by
        have hcomp := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
          (f := fun z ↦ χ (c + u • z)) (x := Y) (n := i)
          (((contDiffOn_univ.mp hχjet.smooth).comp (contDiff_const.add (contDiff_id.const_smul u))).contDiffAt.of_le (by simp))
          le_rfl
        have hnorm1 : ‖Complex.ofRealCLM‖ ≤ 1 := by
          apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
          intro t; simp
        exact hcomp.trans (mul_le_of_le_one_left (norm_nonneg _) hnorm1)
      rw [local_dilatedJet isOpen_univ χ hχjet.smooth c u hu.le i Y (mem_univ _)] at h1
      have hjet_i := hχjet.budget.2.2 i hiJ (c + u • Y) (mem_univ _)
      have hdiv : u ^ i * ‖iteratedFDeriv ℝ i χ (c + u • Y)‖ =
          (u / (bχ : ℝ)) ^ i * ((bχ : ℝ) ^ i * ‖iteratedFDeriv ℝ i χ (c + u • Y)‖) := by
        rw [div_pow]; field_simp [bχ.property.ne']
      rw [hdiv] at h1
      have hpow : (u / (bχ : ℝ)) ^ i ≤ (max 1 (u / (bχ : ℝ))) ^ J :=
        (pow_le_pow_left₀ (div_nonneg hu.le bχ.property.le) (le_max_right _ _) i).trans
          (pow_le_pow_right₀ hmax1 hiJ)
      exact h1.trans (mul_le_mul hpow hjet_i (by positivity) (pow_nonneg (zero_le_one.trans hmax1) _))
    have hmul := local_norm_iteratedFDeriv_mul_le opV hχ_smOn hrem_smOn hYV l
    apply (mul_le_mul_of_nonneg_left hmul (pow_nonneg wn p)).trans
    rw [Finset.mul_sum]
    let Mχ := (max 1 (u / (bχ : ℝ))) ^ J * Cχ
    let Mrem := (u / b) * ((n + 2 : ℕ) : ℝ) * 3 * (2 : ℝ) ^ l * K * ordinarySchwartzRectangle n J f
    have hMχ0 : 0 ≤ Mχ := mul_nonneg (pow_nonneg (zero_le_one.trans hmax1) _) hCχ0
    calc
      ∑ i ∈ Finset.range (l + 1),
          W ^ p * ((l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z ↦ (χ (c + u • z) : ℂ)) Y‖ *
            ‖iteratedFDeriv ℝ (l - i) (ordinaryOffsetRemainder u 2 c A dir Γ f) Y‖)
        ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * (Mχ * Mrem) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          calc
            W ^ p * ((l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z ↦ (χ (c + u • z) : ℂ)) Y‖ *
                ‖iteratedFDeriv ℝ (l - i) (ordinaryOffsetRemainder u 2 c A dir Γ f) Y‖)
              = (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z ↦ (χ (c + u • z) : ℂ)) Y‖ *
                  (W ^ p * ‖iteratedFDeriv ℝ (l - i) (ordinaryOffsetRemainder u 2 c A dir Γ f) Y‖) := by ring
            _ ≤ (l.choose i : ℝ) * Mχ * Mrem :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_left (hχ_der i hil) (Nat.cast_nonneg _))
                  (hrem_bound (l - i) (Nat.sub_le l i))
                  (by positivity) (mul_nonneg (Nat.cast_nonneg _) hMχ0)
            _ = (l.choose i : ℝ) * (Mχ * Mrem) := by ring
      _ = ((∑ i ∈ Finset.range (l + 1), l.choose i : ℕ) : ℝ) * (Mχ * Mrem) := by
          push_cast; rw [Finset.sum_mul]
      _ = (2 : ℝ) ^ l * Mχ * Mrem := by rw [Nat.sum_range_choose]; push_cast; ring
  · have hzero : (fun z ↦ (χ (c + u • z) : ℂ) * ordinaryOffsetRemainder u 2 c A dir Γ f z) =ᶠ[𝓝 Y] 0 := by
      have h1 : χ =ᶠ[𝓝 (c + u • Y)] 0 := notMem_tsupport_iff_eventuallyEq.mp hhit
      have hcont : ContinuousAt (fun z : X ↦ c + u • z) Y :=
        (continuous_const.add (continuous_id.const_smul u)).continuousAt
      filter_upwards [h1.comp_tendsto hcont] with z hz
      change (χ (c + u • z) : ℂ) * _ = 0
      simp [hz]
    rw [(hzero.iteratedFDeriv ℝ l).eq_of_nhds, norm_iteratedFDeriv_zero_fun, mul_zero]
    positivity

/-! ### `fderiv ℝ proj` Jet Bound from `PurchasedNormalRowBounds` & Offset-Symbol Local Price -/

/-- **Pre-State Derivative Jet Price for `fderiv ℝ (metricKernelProjection met ∘ N.row)`**:
Because `PurchasedNormalRowBounds` supplies `WeightedJetBound ord b Z (fderiv ℝ N.row) B_row`
(so `‖D^1 N.row‖ = O(1)` with NO `1/b` factor!), the chain rule
`fderiv (proj) x = (fderiv (metricKernelProjection met) (N.row x)).comp (fderiv N.row x)`
yields `ForcingJet (J + 1) b Ω Z (fderiv ℝ proj) C_dproj` with NO `1/b` loss! -/
theorem exists_purchased_projection_fderiv_jet_price
    {S W : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (B_row I_row : ℝ) (hB : 0 ≤ B_row) (J : ℕ) :
    ∃ C_dproj : ℝ, 0 ≤ C_dproj ∧
      ∀ {Ω Z : Set X} (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω) (b : Pos) (hb1 : (b : ℝ) ≤ 1)
        (row : X → S →L[ℝ] W) (hsm : ContDiffOn ℝ ∞ row Ω) (honto : ∀ x ∈ Ω, Surjective (row x))
        (hder : WeightedJetBound (J + 1) b Z (fderiv ℝ row) B_row)
        (hinv : ∀ x ∈ Z, ∃ R : W →L[ℝ] S, Function.RightInverse R (row x) ∧ ‖R‖ ≤ I_row),
        ForcingJet (J + 1) b Ω Z (fderiv ℝ (fun x ↦ metricKernelProjection met (row x))) C_dproj := by
  classical
  obtain ⟨A, hA, houter⟩ := exists_metricKernelProjection_derivative_price_of_rightInverse
    (V := S) (W := W) met positive I_row (J + 2)
  let F_der : (S →L[ℝ] W) → ((S →L[ℝ] W) →L[ℝ] (S →L[ℝ] S)) :=
    fderiv ℝ (metricKernelProjection met : (S →L[ℝ] W) → (S →L[ℝ] S))
  obtain ⟨fee, hfee, hcomp⟩ := ForcingJet.exists_weighted_composition_price (n := n)
    F_der (J + 1) A B_row hA
  refine ⟨(2 : ℝ) ^ (J + 1) * fee * B_row, by positivity, ?_⟩
  intro Ω Z opΩ hZΩ b hb1 row hsm honto hder hinv
  have hproj_sm : ContDiffOn ℝ ∞ (fun x ↦ metricKernelProjection met (row x)) Ω :=
    contDiffOn_metricKernelProjection (fun _ ↦ met) row contDiffOn_const hsm (fun _ _ ↦ positive) honto
  have hrow_pos : ∀ i, 1 ≤ i → i ≤ J + 1 → ∀ x ∈ Z, (b : ℝ) ^ i * ‖iteratedFDeriv ℝ i row x‖ ≤ B_row := by
    intro i hi1 hiJ x hx
    cases i with
    | zero => omega
    | succ k =>
      have hk : k ≤ J + 1 := by omega
      have hd := hder.2 k hk x hx
      rw [norm_iteratedFDeriv_fderiv] at hd
      calc
        (b : ℝ) ^ (k + 1) * ‖iteratedFDeriv ℝ (k + 1) row x‖
          = (b : ℝ) * ((b : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) row x‖) := by rw [pow_succ]; ring
        _ ≤ 1 * B_row := mul_le_mul hb1 hd (mul_nonneg (pow_nonneg b.property.le k) (norm_nonneg _)) zero_le_one
        _ = B_row := one_mul _
  have hF_at : ∀ x ∈ Ω, ContDiffAt ℝ ∞ F_der (row x) := by
    intro x hx
    let R_x := metricRowRightInverse met (row x)
    have hright : (row x).comp R_x = ContinuousLinearMap.id ℝ W := by
      ext w; exact metricRowRightInverse_rightInverse met positive (row x) (honto x hx) w
    obtain ⟨_, _, hout_x⟩ := exists_metricKernelProjection_derivative_price_of_rightInverse
      (V := S) (W := W) met positive ‖R_x‖ 0
    exact ((hout_x (row x) R_x hright le_rfl).1).fderiv_right (by simp)
  have hF_comp_sm : ContDiffOn ℝ ∞ (F_der ∘ row) Ω := by
    intro x hx
    exact ((hF_at x hx).comp x (hsm.contDiffAt (opΩ.mem_nhds hx))).contDiffWithinAt
  have hF_jet : ForcingJet (J + 1) b Ω Z (F_der ∘ row) fee := by
    refine hcomp b Ω Z row opΩ hZΩ hsm hF_comp_sm hrow_pos ?_
    intro x hx
    obtain ⟨R, hright, hRn⟩ := hinv x hx
    have hcompR : (row x).comp R = ContinuousLinearMap.id ℝ W := by ext w; exact hright w
    obtain ⟨hsmP, hbdP⟩ := houter (row x) R hcompR hRn
    refine ⟨hsmP.fderiv_right (by simp), fun k hk ↦ ?_⟩
    rw [norm_iteratedFDeriv_fderiv]
    exact hbdP (k + 1) (by omega)
  have hdrow_sm : ContDiffOn ℝ ∞ (fderiv ℝ row) Ω := hsm.fderiv_of_isOpen opΩ (by simp)
  have hdrow_jet : ForcingJet (J + 1) b Ω Z (fderiv ℝ row) B_row :=
    ⟨hdrow_sm, hdrow_sm.of_le (by simp), hB, hder.2⟩
  have hbilin := ForcingJet.bilinear opΩ hZΩ
    (ContinuousLinearMap.compL ℝ X (S →L[ℝ] W) (S →L[ℝ] S))
    (ContinuousLinearMap.norm_compL_le _ _ _ _) hF_jet hdrow_jet
  refine ForcingJet.congr opΩ hZΩ hbilin ?_
  intro x hx
  have h1 : HasFDerivAt (metricKernelProjection met) (F_der (row x)) (row x) := by
    let R_x := metricRowRightInverse met (row x)
    have hright : (row x).comp R_x = ContinuousLinearMap.id ℝ W := by
      ext w; exact metricRowRightInverse_rightInverse met positive (row x) (honto x hx) w
    obtain ⟨_, _, hout_x⟩ := exists_metricKernelProjection_derivative_price_of_rightInverse
      (V := S) (W := W) met positive ‖R_x‖ 0
    exact ((hout_x (row x) R_x hright le_rfl).1.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt row (fderiv ℝ row x) x :=
    ((hsm.contDiffAt (opΩ.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  exact (h1.comp x h2).fderiv.symm

omit [BoundarylessManifold IM M] [T2Space M] [CompactSpace M] in
/-- **Pre-State Local Price for `MaterialHaarRoom.ordinaryOffsetSymbols`**:
Combines `exists_purchased_projection_fderiv_jet_price` + `exists_metricKernelProjection_field_jet_price` +
`PhysicalSourceRowGeometry.harmonic_connection` to bound ALL THREE symbol components `(A, dir, Γ)`
of `P.ordinaryOffsetSymbols j_slot c t q s` on `closedBall c R ⊆ P.window ∩ e.target` by
`(K_sym * ‖q.val‖)` with pre-state `K_sym`! -/
theorem exists_ordinary_offset_symbols_local_price
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X)
    (J : ℕ) (B_row I_row freq Bβ cG G₀ : ℝ)
    (hB : 0 ≤ B_row) (hfreq0 : 0 ≤ freq) (hBβ0 : 0 ≤ Bβ) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) :
    ∃ K_sym : ℝ, 0 ≤ K_sym ∧
      ∀ {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
        {yc : X} (P : MaterialHaarRoom law body N₁ yc) (j_slot : Fin P.count)
        (c : X) (t : body (P.sheet j_slot) (P.arity j_slot))
        (hmet : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (hstress : N₁.stress = j_st)
        {ord : ℕ} {t_row : ℝ} (hord : J + 1 ≤ ord)
        (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
        (b : Pos) (hfit : (b : ℝ) ≤ 2 * t_row) (hb1 : (b : ℝ) ≤ 1)
        {R Δ R₀ R_B F₀ E₀ : ℝ} (hball : closedBall c R ⊆ P.window ∩ chart.target)
        (geoRef : PhysicalSourceRowGeometry j_st σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
          (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim))
          (P.window ∩ chart.target) (closedBall c R) b Δ (J + 1) cG G₀ R₀ R_B F₀ E₀)
        (hξ : ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ freq)
        (hβ : ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ)
        (q : (N₁.row c).ker) (s : ℝ) (hs : |s| ≤ 1),
        let sym := P.ordinaryOffsetSymbols j_slot c t q s
        ContDiffOn ℝ ∞ sym.1 (P.window ∩ chart.target) ∧
        (∀ i, ContDiffOn ℝ ∞ (sym.2.1 i) (P.window ∩ chart.target)) ∧
        ContDiffOn ℝ ∞ sym.2.2 (P.window ∩ chart.target) ∧
        OrdinaryOffsetCoefficientPriceOn (closedBall c R) (b : ℝ) J (K_sym * ‖q.val‖)
          sym.1 sym.2.1 sym.2.2 := by
  classical
  let met := registeredStressCoordinateMetric n
  have hpos : ∀ v : Stress0, v ≠ 0 → 0 < met v v := registeredStressCoordinateMetric_pos n
  obtain ⟨C_dproj, hCd0, hdproj⟩ := exists_purchased_projection_fderiv_jet_price (n := n)
    (W := CriticalEmbedding.E qDim) met hpos B_row I_row hB J
  obtain ⟨C_proj, hCp0, hproj_fee⟩ := exists_metricKernelProjection_field_jet_price (n := n)
    (S := Stress0) (W := CriticalEmbedding.E qDim) met hpos I_row B_row J
  let C_mix : ℝ := ‖contractionKernelCovectorOperator j_st.toLinearMap‖
  have hCmix0 : 0 ≤ C_mix := norm_nonneg _
  let R_conn : ℝ := (2 : ℝ) ^ J * G₀ * slowInverseMajorant cG⁻¹ ((2 : ℝ) ^ J * G₀ ^ 2) J
  have hRconn0 : 0 ≤ R_conn := mul_nonneg (mul_nonneg (by positivity) hG₀)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr hcG.le) (by positivity) _)
  let C_conn : ℝ := ‖integerFeedbackStressRead j_st‖ * ((2 : ℝ) ^ J * R_conn * G₀)
  have hCconn0 : 0 ≤ C_conn := by positivity
  let K_sym : ℝ := 2 * max 1 freq * Bβ * C_mix * C_dproj +
    2 * (2 : ℝ) ^ J * C_conn * Bβ * C_proj
  refine ⟨K_sym, by positivity, ?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P j_slot c t hmet hstress ord t_row hord paid b hfit hb1
    R Δ R₀ R_B F₀ E₀ hball geoRef hξ hβ q s hs sym
  let Ω := P.window ∩ chart.target
  have opΩ : IsOpen Ω := P.openWindow.inter chart.open_target
  have hΩdom : Ω ⊆ N₁.domain := inter_subset_left.trans P.inDomain
  have hKwin : closedBall c R ⊆ P.window := hball.trans inter_subset_left
  let field := P.original j_slot
  let pt := (c, field.offset c + P.samplingRadius • t.val)
  let ξ := field.frequency pt
  let β := field.angular.right pt
  let proj := fun x ↦ metricKernelProjection met (N₁.row x)
  have hproj_eq : ∀ x, metricKernelProjection (N₁.metric x) (N₁.row x) = proj x := fun x ↦ by
    simp only [proj, hmet]
  have hproj_sm : ContDiffOn ℝ ∞ proj Ω :=
    contDiffOn_metricKernelProjection (fun _ ↦ met) N₁.row contDiffOn_const
      (N₁.rowSmooth.mono hΩdom) (fun _ _ ↦ hpos) (fun x hx ↦ N₁.onto x (hΩdom hx))
  obtain ⟨hrows, hder_w, _⟩ := paid.2 b hfit (closedBall c R) hKwin
  have hder_J : WeightedJetBound (J + 1) b (closedBall c R) (fderiv ℝ N₁.row) B_row :=
    ⟨hder_w.1, fun k hk x hx ↦ hder_w.2 k (hk.trans hord) x hx⟩
  have hinv : ∀ x ∈ closedBall c R, ∃ R_inv : CriticalEmbedding.E qDim →L[ℝ] Stress0,
      Function.RightInverse R_inv (N₁.row x) ∧ ‖R_inv‖ ≤ I_row := fun x hx ↦
    ⟨_, (paid.1 x (hKwin hx)).2.1, (paid.1 x (hKwin hx)).2.2.1⟩
  have hdproj_jet : ForcingJet (J + 1) b Ω (closedBall c R) (fderiv ℝ proj) C_dproj :=
    hdproj opΩ hball b hb1 N₁.row (N₁.rowSmooth.mono hΩdom)
      (fun x hx ↦ N₁.onto x (hΩdom hx)) hder_J hinv
  have hrow_pos : ∀ k, 1 ≤ k → k ≤ J → ∀ x ∈ closedBall c R,
      (b : ℝ) ^ k * ‖iteratedFDeriv ℝ k N₁.row x‖ ≤ B_row := by
    intro k hk1 hkJ x hx
    cases k with
    | zero => omega
    | succ m =>
      have hm : m ≤ J + 1 := by omega
      have hd := hder_J.2 m hm x hx
      rw [norm_iteratedFDeriv_fderiv] at hd
      calc
        (b : ℝ) ^ (m + 1) * ‖iteratedFDeriv ℝ (m + 1) N₁.row x‖
          = (b : ℝ) * ((b : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) N₁.row x‖) := by rw [pow_succ]; ring
        _ ≤ 1 * B_row := mul_le_mul hb1 hd (by positivity) zero_le_one
        _ = B_row := one_mul _
  have hproj_jet : ForcingJet J b Ω (closedBall c R) proj C_proj :=
    hproj_fee b Ω (closedBall c R) N₁.row opΩ hball (fun x hx ↦ N₁.onto x (hΩdom hx))
      (N₁.rowSmooth.mono hΩdom) hrow_pos
      (fun x hx ↦ let ⟨R_inv, hr, hn⟩ := hinv x hx; ⟨R_inv, by ext w; exact hr w, hn⟩)
  have hβi (u : Fin 2) : ‖β u‖ ≤ Bβ := (norm_le_pi_norm β u).trans hβ
  have hmix_le (ζ η_v : StrongDual ℝ X) : ‖mixedStressCovector j_st ζ η_v‖ ≤ ‖ζ‖ * ‖η_v‖ * C_mix := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖ζ (contractionKernelCovectorOperator j_st.toLinearMap η_v v)‖ ≤ _
    calc
      ‖ζ (contractionKernelCovectorOperator j_st.toLinearMap η_v v)‖
        ≤ ‖ζ‖ * ‖contractionKernelCovectorOperator j_st.toLinearMap η_v v‖ := ζ.le_opNorm _
      _ ≤ ‖ζ‖ * (‖contractionKernelCovectorOperator j_st.toLinearMap η_v‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((contractionKernelCovectorOperator j_st.toLinearMap η_v).le_opNorm v) (norm_nonneg _)
      _ ≤ ‖ζ‖ * ((C_mix * ‖η_v‖) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            ((contractionKernelCovectorOperator j_st.toLinearMap).le_opNorm η_v) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖ζ‖ * ‖η_v‖ * C_mix * ‖v‖ := by ring
  -- Helper for `read ζ x = (mix ζ (β 0) (proj x q) : ℂ) + I * s * (mix ζ (β 1) (proj x q) : ℂ)`
  have hread_info (ζ : StrongDual ℝ X) (Bζ : ℝ) (hBζ0 : 0 ≤ Bζ) (hζ : ‖ζ‖ ≤ Bζ) :
      let L_read : (Stress0 →L[ℝ] Stress0) →L[ℝ] ℂ :=
        Complex.ofRealCLM.comp ((mixedStressCovector j_st ζ (β 0)).comp (ContinuousLinearMap.apply ℝ Stress0 q.val)) +
        (Complex.I * (s : ℂ)) • Complex.ofRealCLM.comp
          ((mixedStressCovector j_st ζ (β 1)).comp (ContinuousLinearMap.apply ℝ Stress0 q.val))
      ‖L_read‖ ≤ 2 * Bζ * Bβ * C_mix * ‖q.val‖ ∧
      (∀ x, (P.projectedOrdinarySymbol c ζ (β 0) q x : ℂ) +
        Complex.I * (s : ℂ) * (P.projectedOrdinarySymbol c ζ (β 1) q x : ℂ) = L_read (proj x)) := by
    intro L_read
    have hterm_norm (u : Fin 2) :
        ‖Complex.ofRealCLM.comp ((mixedStressCovector j_st ζ (β u)).comp
          (ContinuousLinearMap.apply ℝ Stress0 q.val))‖ ≤ Bζ * Bβ * C_mix * ‖q.val‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro T
      change ‖((mixedStressCovector j_st ζ (β u) (T q.val) : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real]
      calc
        ‖mixedStressCovector j_st ζ (β u) (T q.val)‖
          ≤ ‖mixedStressCovector j_st ζ (β u)‖ * ‖T q.val‖ := (mixedStressCovector j_st ζ (β u)).le_opNorm _
        _ ≤ (‖ζ‖ * ‖β u‖ * C_mix) * (‖T‖ * ‖q.val‖) :=
            mul_le_mul (hmix_le ζ (β u)) (T.le_opNorm q.val) (norm_nonneg _) (by positivity)
        _ ≤ (Bζ * Bβ * C_mix) * (‖T‖ * ‖q.val‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul hζ (hβi u) (norm_nonneg _) hBζ0) hCmix0) (by positivity)
        _ = Bζ * Bβ * C_mix * ‖q.val‖ * ‖T‖ := by ring
    refine ⟨?_, fun x ↦ ?_⟩
    · calc
        ‖L_read‖ ≤ ‖Complex.ofRealCLM.comp ((mixedStressCovector j_st ζ (β 0)).comp
              (ContinuousLinearMap.apply ℝ Stress0 q.val))‖ +
            ‖Complex.I * (s : ℂ)‖ * ‖Complex.ofRealCLM.comp ((mixedStressCovector j_st ζ (β 1)).comp
              (ContinuousLinearMap.apply ℝ Stress0 q.val))‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_smul_le _ _))
        _ ≤ Bζ * Bβ * C_mix * ‖q.val‖ + 1 * (Bζ * Bβ * C_mix * ‖q.val‖) := by
          have hIs : ‖Complex.I * (s : ℂ)‖ ≤ 1 := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hs
          exact add_le_add (hterm_norm 0) (mul_le_mul hIs (hterm_norm 1) (norm_nonneg _) zero_le_one)
        _ = 2 * Bζ * Bβ * C_mix * ‖q.val‖ := by ring
    · simp only [MaterialHaarRoom.projectedOrdinarySymbol, hproj_eq, hstress, L_read,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  -- Smoothness and derivative bounds for `sym.1` and `sym.2.1`
  have hL_deriv (ζ : StrongDual ℝ X) (Bζ : ℝ) (hBζ0 : 0 ≤ Bζ) (hζ : ‖ζ‖ ≤ Bζ)
      (m : ℕ) (hm : m ≤ J + 1) (x : X) (hx : x ∈ closedBall c R) :
      (b : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) (fun z ↦
        (P.projectedOrdinarySymbol c ζ (β 0) q z : ℂ) +
        Complex.I * (s : ℂ) * (P.projectedOrdinarySymbol c ζ (β 1) q z : ℂ)) x‖ ≤
        2 * Bζ * Bβ * C_mix * C_dproj * ‖q.val‖ := by
    obtain ⟨hLn, hLeq⟩ := hread_info ζ Bζ hBζ0 hζ
    set L_read := Complex.ofRealCLM.comp ((mixedStressCovector j_st ζ (β 0)).comp (ContinuousLinearMap.apply ℝ Stress0 q.val)) +
        (Complex.I * (s : ℂ)) • Complex.ofRealCLM.comp
          ((mixedStressCovector j_st ζ (β 1)).comp (ContinuousLinearMap.apply ℝ Stress0 q.val))
    have hfeq : (fun z ↦ (P.projectedOrdinarySymbol c ζ (β 0) q z : ℂ) +
        Complex.I * (s : ℂ) * (P.projectedOrdinarySymbol c ζ (β 1) q z : ℂ)) = fun z ↦ L_read (proj z) :=
      funext hLeq
    rw [hfeq]
    have hcomp := L_read.norm_iteratedFDeriv_comp_left
      ((hproj_sm.contDiffAt (opΩ.mem_nhds (hball hx))).of_le (by simp)) (n := m + 1) le_rfl
    have hdp := hdproj_jet.budget.2.2 m hm x hx
    rw [norm_iteratedFDeriv_fderiv] at hdp
    calc
      (b : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) (fun z ↦ L_read (proj z)) x‖
        ≤ (b : ℝ) ^ m * (‖L_read‖ * ‖iteratedFDeriv ℝ (m + 1) proj x‖) :=
          mul_le_mul_of_nonneg_left hcomp (pow_nonneg b.property.le m)
      _ = ‖L_read‖ * ((b : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) proj x‖) := by ring
      _ ≤ (2 * Bζ * Bβ * C_mix * ‖q.val‖) * C_dproj :=
          mul_le_mul hLn hdp (by positivity) (by positivity)
      _ = 2 * Bζ * Bβ * C_mix * C_dproj * ‖q.val‖ := by ring
  -- Smoothness and jet bound for `sym.2.2` via `PhysicalSourceRowGeometry.harmonic_connection`
  have hconn := geoRef.harmonic_connection opΩ hball hcG hG₀ le_rfl
  let sharp := (InnerProductSpace.toDual ℝ X).symm
  have hγ_term (u : Fin 2) :
      ForcingJet J b Ω (closedBall c R)
        (fun x ↦ homogeneousStress j_st (F₁ ∘ (chart.symm : X → M)) (fun _ ↦ sharp (β u)) x (proj x q.val))
        ((2 : ℝ) ^ J * (C_conn / (b : ℝ) * Bβ) * (C_proj * ‖q.val‖)) := by
    have h1 := hconn (sharp (β u))
    have hsh : ‖sharp (β u)‖ ≤ Bβ := by
      simpa only [sharp, LinearIsometryEquiv.norm_map] using hβi u
    have h1' : ForcingJet J b Ω (closedBall c R)
        (homogeneousStress j_st (F₁ ∘ (chart.symm : X → M)) (fun _ ↦ sharp (β u)))
        (C_conn / (b : ℝ) * Bβ) := by
      refine h1.increase ?_
      have heq : ‖integerFeedbackStressRead j_st‖ * ((2 : ℝ) ^ J * R_conn * (G₀ / (b : ℝ))) =
          C_conn / (b : ℝ) := by dsimp only [C_conn]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hsh (div_nonneg hCconn0 b.property.le)
    have h2 : ForcingJet J b Ω (closedBall c R) (fun x ↦ proj x q.val) (C_proj * ‖q.val‖) := by
      have hev := ForcingJet.linear opΩ hball (ContinuousLinearMap.apply ℝ Stress0 q.val) hproj_jet
      refine hev.increase ?_
      have hn : ‖ContinuousLinearMap.apply ℝ Stress0 q.val‖ ≤ ‖q.val‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T ↦
          (T.le_opNorm q.val).trans_eq (mul_comm _ _)
      rw [mul_comm C_proj]
      exact mul_le_mul_of_nonneg_right hn hCp0
    exact ForcingJet.bilinear opΩ hball
      (ContinuousLinearMap.id ℝ (StrongDual ℝ Stress0)) ContinuousLinearMap.norm_id_le h1' h2
  have hγ_jet : ForcingJet J b Ω (closedBall c R) sym.2.2
      (2 * (2 : ℝ) ^ J * (C_conn / (b : ℝ)) * Bβ * C_proj * ‖q.val‖) := by
    have h0 := (ForcingJet.linear opΩ hball Complex.ofRealCLM (hγ_term 0)).increase
      (mul_le_of_le_one_left (by positivity) (by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro t; simp))
    have h1 := (ForcingJet.linear opΩ hball ((Complex.I * (s : ℂ)) • Complex.ofRealCLM) (hγ_term 1)).increase
      (mul_le_of_le_one_left (by positivity) (by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro t
        change ‖Complex.I * (s : ℂ) * (t : ℂ)‖ ≤ 1 * ‖t‖
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hs))
    have hsum := ForcingJet.add opΩ hball h0 h1
    refine ForcingJet.congr opΩ hball (hsum.increase (le_of_eq (by ring))) ?_
    intro x _
    simp only [sym, MaterialHaarRoom.ordinaryOffsetSymbols, hproj_eq, hstress, sharp,
      ContinuousLinearMap.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, field, pt, β]
  -- Assemble smoothness and all 3 `OrdinaryOffsetCoefficientPriceOn` inequalities
  have hK1 : 2 * max 1 freq * Bβ * C_mix * C_dproj ≤ K_sym :=
    le_add_of_nonneg_right (by positivity)
  have hK2 : 2 * (2 : ℝ) ^ J * C_conn * Bβ * C_proj ≤ K_sym :=
    le_add_of_nonneg_left (by positivity)
  refine ⟨?_, ?_, hγ_jet.smooth, ?_, ?_, ?_⟩
  · obtain ⟨_, hLeq⟩ := hread_info ξ (max 1 freq) (by positivity) (hξ.trans (le_max_right _ _))
    rw [show sym.1 = _ from funext hLeq]
    exact ContinuousLinearMap.contDiff _ |>.comp_contDiffOn hproj_sm
  · intro i
    have hpi : ‖(EuclideanSpace.proj i : StrongDual ℝ X)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v; rw [one_mul]; exact PiLp.norm_apply_le v i
    obtain ⟨_, hLeq⟩ := hread_info (EuclideanSpace.proj i) (max 1 freq) (by positivity)
      (hpi.trans (le_max_left _ _))
    rw [show sym.2.1 i = _ from funext hLeq]
    exact ContinuousLinearMap.contDiff _ |>.comp_contDiffOn hproj_sm
  · intro k hk x hx
    have hbound := hL_deriv ξ (max 1 freq) (by positivity) (hξ.trans (le_max_right _ _))
      (k + 1) (Nat.succ_le_succ hk) x hx
    rw [pow_succ, mul_assoc, mul_comm (b : ℝ), ← mul_assoc] at hbound
    rw [le_div_iff₀ b.property]
    exact hbound.trans (mul_le_mul_of_nonneg_right hK1 (norm_nonneg _))
  · intro i k hk x hx
    have hpi : ‖(EuclideanSpace.proj i : StrongDual ℝ X)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v; rw [one_mul]; exact PiLp.norm_apply_le v i
    have hbound := hL_deriv (EuclideanSpace.proj i) (max 1 freq) (by positivity)
      (hpi.trans (le_max_left _ _)) k (hk.trans (Nat.le_succ _)) x hx
    exact hbound.trans (mul_le_mul_of_nonneg_right hK1 (norm_nonneg _))
  · intro k hk x hx
    have hbound := hγ_jet.budget.2.2 k hk x hx
    refine hbound.trans ?_
    have heq : 2 * (2 : ℝ) ^ J * (C_conn / (b : ℝ)) * Bβ * C_proj * ‖q.val‖ =
        (2 * (2 : ℝ) ^ J * C_conn * Bβ * C_proj * ‖q.val‖) / (b : ℝ) := by ring
    rw [heq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 (norm_nonneg _)) b.property.le

end Section2GeneralKStrainAndLocalPrices

/-! ## Section 3: Deliverable 1 — Single-Step Delayed Hermite Solver & Finite Iteration -/

section Section3DelayedHermiteStepSolver

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

local notation "X" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Stress0" => StressCoordinateModel n
local notation "qDim" => (criticalDim n - n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "axisₛ" => (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ))

/-- Pre-state linear-algebraic conditioning of a single-letter slot `(j_slot, c, t)` inside
a `MaterialHaarRoom` at spectral separation `ε`:
- `std`: standard basis on the room
- `hsep`: spectral separation of the two-column Hermite ratio at `ε`
- `hgauss`: Gaussian polynomial floor/cap bounds `(floor, cap)`
- `hcorank`: corank 2 of the mixed stress pencil `M₀`
- `hgram`: pre-state upper bound `B_gram` on the frozen 2×2 Hermite Gram/row/spectral-minus factor
- `T_comp`, `hT_spec`, `hT_norm`: bounded right inverse of `M₀` on the 2-test annihilator
  (whose existence is always guaranteed by `MaterialHaarRoom.pure_draw_complementary_section`)
- `hleft`: pre-state norm bound `B_left` on the two left-stress kernel tests `q_left 0, q_left 1`. -/
structure SlotInverseConditioning
    {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
    (t : body (P.sheet j_slot) (P.arity j_slot))
    (ε floor cap B_gram B_comp B_left : ℝ) where
  std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  hsep : Endpoint.SpectralSeparated (P.fieldRatio j_slot c t) ε
  hgauss : P.PolynomialGaussianBounds P.samplingRadius floor cap
  hcorank :
    let field := P.original j_slot
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    Module.finrank ℝ (mixedStressPencil N₁.stress (N₁.row c) (field.frequency pt)).ker = 2
  hgram :
    let field := P.original j_slot
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
    let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian pt)) pair.1
    (1 + ordinaryPrimitiveGramPrice 2 U) * (1 + ordinaryPhysicalRowPrice 2 U) ^ 2 *
      (1 + (2 * |spectralMinus (gramCross U) (gramDet U)|)⁻¹) ≤ B_gram
  T_comp : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ X
  hT_spec :
    let field := P.original j_slot
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    let phys := field.angular.physical pt (field.inside c hc t)
    let q_left : Fin 2 → (N₁.row c).ker := fun i ↦ ⟨field.angular.left pt i, (phys.2.1 i).1⟩
    let M₀ := mixedStressPencil N₁.stress (N₁.row c) (field.frequency pt)
    ∀ r : StrongDual ℝ (N₁.row c).ker, (∀ i, r (q_left i) = 0) ↔ M₀ (T_comp r) = r
  hT_norm : ‖T_comp‖ ≤ B_comp
  hleft :
    let field := P.original j_slot
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    ∀ i : Fin 2, ‖field.angular.left pt i‖ ≤ B_left

/-! ### Finite-Dimensional Kernel Helpers (`RegisteredFineReading` & `SchwartzMap`) -/

private theorem opNorm_re_im_compL (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hpos : 0 < Module.finrank ℝ V) :
    1 ≤ ‖(ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM‖ ∧
    1 ≤ ‖(ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM‖ := by
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let e : V := (‖v‖⁻¹) • v
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  let φ : StrongDual ℝ V := InnerProductSpace.toDual ℝ V e
  have hφ : ‖φ‖ = 1 := by simp [φ, he]
  have hφe : φ e = 1 := by
    change inner ℝ e e = 1
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  constructor
  · let L : V →L[ℝ] ℂ := Complex.ofRealCLM.comp φ
    have hL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w; rw [one_mul]
      change ‖(φ w : ℂ)‖ ≤ ‖w‖
      rw [Complex.norm_real]
      exact (φ.le_opNorm w).trans (by rw [hφ, one_mul])
    have h1 := ((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM).le_opNorm L
    have h2 : 1 ≤ ‖((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM) L‖ := by
      have h3 := (((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM) L).le_opNorm e
      have hval : (((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.reCLM) L) e = 1 := by
        change (Complex.ofRealCLM (φ e)).re = 1
        simp [hφe]
      rw [hval, he, mul_one, norm_one] at h3
      exact h3
    exact h2.trans (h1.trans (mul_le_of_le_one_right (norm_nonneg _) hL))
  · let L : V →L[ℝ] ℂ := (Complex.I • Complex.ofRealCLM).comp φ
    have hL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro w; rw [one_mul]
      change ‖Complex.I * (φ w : ℂ)‖ ≤ ‖w‖
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact (φ.le_opNorm w).trans (by rw [hφ, one_mul])
    have h1 := ((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM).le_opNorm L
    have h2 : 1 ≤ ‖((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM) L‖ := by
      have h3 := (((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM) L).le_opNorm e
      have hval : (((ContinuousLinearMap.compL ℝ V ℂ ℝ) Complex.imCLM) L) e = 1 := by
        change (Complex.I * (φ e : ℂ)).im = 1
        simp [hφe]
      rw [hval, he, mul_one, norm_one] at h3
      exact h3
    exact h2.trans (h1.trans (mul_le_of_le_one_right (norm_nonneg _) hL))

private theorem opNorm_apply_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (v : V) :
    ‖ContinuousLinearMap.apply ℝ ℂ v‖ = ‖v‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v)
    intro L; rw [mul_comm]; exact L.le_opNorm v
  · by_cases hv : v = 0
    · subst hv; exact norm_nonneg _
    · let e : V := (‖v‖⁻¹) • v
      let L : V →L[ℝ] ℂ := Complex.ofRealCLM.comp (InnerProductSpace.toDual ℝ V e)
      have hL : ‖L‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro w; rw [one_mul]
        change ‖(inner ℝ e w : ℂ)‖ ≤ ‖w‖
        rw [Complex.norm_real]
        have he : ‖e‖ = 1 := by
          simp only [e, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
        exact (norm_inner_le_norm e w).trans (by rw [he, one_mul])
      have hval : ‖(ContinuousLinearMap.apply ℝ ℂ v) L‖ = ‖v‖ := by
        change ‖(inner ℝ e v : ℂ)‖ = ‖v‖
        rw [Complex.norm_real]
        have hin : inner ℝ e v = ‖v‖ := by
          simp only [e, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
          field_simp [norm_ne_zero_iff.mpr hv]
        rw [hin, Real.norm_of_nonneg (norm_nonneg v)]
      calc
        ‖v‖ = ‖(ContinuousLinearMap.apply ℝ ℂ v) L‖ := hval.symm
        _ ≤ ‖ContinuousLinearMap.apply ℝ ℂ v‖ * ‖L‖ := (ContinuousLinearMap.apply ℝ ℂ v).le_opNorm L
        _ ≤ ‖ContinuousLinearMap.apply ℝ ℂ v‖ := mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) hL

/-- Builds a `SchwartzMap X (K →L[ℝ] ℂ)` from a compactly supported smooth family of scalar
evaluations `eval : K → X → ℂ` that is ℝ-linear in `K`, and proves `RegisteredFineReading`
from a uniform pointwise seminorm bound `M * ‖q‖`. -/
private theorem schwartz_and_reading_of_kernel_eval
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    (eval : K → X → ℂ)
    (hlin_add : ∀ q₁ q₂ y, eval (q₁ + q₂) y = eval q₁ y + eval q₂ y)
    (hlin_smul : ∀ (a : ℝ) q y, eval (a • q) y = (a : ℂ) * eval q y)
    (hsm : ∀ q, ContDiff ℝ ∞ (eval q))
    {S_comp : Set X} (hcompS : IsCompact S_comp)
    (hsupp : ∀ q, tsupport (eval q) ⊆ S_comp) :
    ∃ F : SchwartzMap X (K →L[ℝ] ℂ),
      (∀ y q, F y q = eval q y) ∧
      tsupport (F : X → K →L[ℝ] ℂ) ⊆ S_comp ∧
      ∀ (rect : Finset (ℕ × ℕ)) (tests : Fin 2 → K) (M : ℝ), 0 ≤ M →
        (∀ q : K, ∀ z ∈ rect, ∀ y : X,
          ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (eval q) y‖ ≤ M * ‖q‖) →
        RegisteredFineReading rect tests F (max 1 (Module.finrank ℝ K : ℝ) * M) := by
  classical
  let dK := Module.finrank ℝ K
  let bK : OrthonormalBasis (Fin dK) ℝ K := stdOrthonormalBasis ℝ K
  let attach : Fin dK → ℂ →L[ℝ] (K →L[ℝ] ℂ) := fun i ↦
    let dual_i : StrongDual ℝ K := InnerProductSpace.toDual ℝ K (bK i)
    { toLinearMap := {
        toFun := fun c ↦ dual_i.smulRight c
        map_add' := fun c₁ c₂ ↦ by ext q; simp [smul_add]
        map_smul' := fun r c ↦ by ext q; simp [Complex.real_smul]; ring }
      cont := by
        apply LinearMap.continuous_of_bound _ 1
        intro c; rw [one_mul]
        apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c)
        intro q
        change ‖(inner ℝ (bK i) q) • c‖ ≤ ‖c‖ * ‖q‖
        rw [norm_smul, mul_comm ‖c‖]
        exact mul_le_mul_of_nonneg_right
          ((norm_inner_le_norm (bK i) q).trans (by rw [bK.orthonormal.1 i, one_mul])) (norm_nonneg c) }
  have hattach_norm (i : Fin dK) : ‖attach i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro c; rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c)
    intro q
    change ‖(inner ℝ (bK i) q) • c‖ ≤ ‖c‖ * ‖q‖
    rw [norm_smul, mul_comm ‖c‖]
    exact mul_le_mul_of_nonneg_right
      ((norm_inner_le_norm (bK i) q).trans (by rw [bK.orthonormal.1 i, one_mul])) (norm_nonneg c)
  let raw : X → K →L[ℝ] ℂ := fun y ↦ ∑ i : Fin dK, attach i (eval (bK i) y)
  have hraw_eval (y : X) (q : K) : raw y q = eval q y := by
    have hq_exp : q = ∑ i : Fin dK, inner ℝ (bK i) q • bK i := (bK.sum_repr' q).symm
    have heval_sum (s : Finset (Fin dK)) (f : Fin dK → K) :
        eval (∑ i ∈ s, f i) y = ∑ i ∈ s, eval (f i) y := by
      induction s using Finset.induction_on with
      | empty =>
        have h0 : eval 0 y = 0 := by
          have := hlin_smul 0 0 y
          simpa using this
        simpa using h0
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin_add, ih]
    conv_rhs => rw [hq_exp, heval_sum]
    simp only [raw, sum_apply, attach]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change inner ℝ (bK i) q • eval (bK i) y = eval (inner ℝ (bK i) q • bK i) y
    rw [hlin_smul, Complex.real_smul]
  have hraw_sm : ContDiff ℝ ∞ raw :=
    ContDiff.sum fun i _ ↦ (attach i).contDiff.comp (hsm (bK i))
  have hraw_supp : tsupport raw ⊆ S_comp := by
    apply closure_minimal _ hcompS.isClosed
    intro y hy
    by_contra hout
    apply hy
    have hzero : ∀ i : Fin dK, eval (bK i) y = 0 := fun i ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hout (hsupp (bK i) hmem)
    simp [raw, hzero]
  have hraw_comp : HasCompactSupport raw := hcompS.of_isClosed_subset (isClosed_tsupport _) hraw_supp
  let F : SchwartzMap X (K →L[ℝ] ℂ) := hraw_comp.toSchwartzMap hraw_sm
  have hFeq : ∀ y q, F y q = eval q y := hraw_eval
  refine ⟨F, hFeq, hraw_supp, ?_⟩
  intro rect tests M hM hbd
  have hmax1 : 1 ≤ max 1 (dK : ℝ) := le_max_left _ _
  have hdK_le : (dK : ℝ) ≤ max 1 (dK : ℝ) := le_max_right _ _
  refine ⟨mul_nonneg (zero_le_one.trans hmax1) hM, ?_, ?_, ?_⟩
  · intro j
    apply Seminorm.finset_sup_apply_le (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg (zero_le_one.trans hmax1) hM))
    intro z hz
    apply SchwartzMap.seminorm_le_bound ℂ z.1 z.2 _ (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg (zero_le_one.trans hmax1) hM))
    intro y
    have heq_fn : (SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ (tests j)) F : X → ℂ) =
        eval (tests j) := funext fun w ↦ hFeq w (tests j)
    rw [heq_fn, opNorm_apply_eq]
    calc
      ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (eval (tests j)) y‖
        ≤ M * ‖tests j‖ := hbd (tests j) z hz y
      _ = ‖tests j‖ * (1 * M) := by ring
      _ ≤ ‖tests j‖ * (max 1 (dK : ℝ) * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmax1 hM) (norm_nonneg _)
  · let reCLM : (K →L[ℝ] ℂ) →L[ℝ] StrongDual ℝ K :=
      (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.reCLM
    by_cases hd0 : dK = 0
    · have hsub : Subsingleton K := Module.finrank_zero_iff.mp hd0
      have hzero_sw : SchwartzMap.postcompCLM reCLM F = 0 := by
        ext y q; simp [Subsingleton.elim q 0]
      rw [hzero_sw, map_zero]; positivity
    · have hpos : 0 < dK := Nat.pos_of_ne_zero hd0
      have hre1 : 1 ≤ ‖reCLM‖ := (opNorm_re_im_compL K hpos).1
      apply Seminorm.finset_sup_apply_le (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg (zero_le_one.trans hmax1) hM))
      intro z hz
      apply SchwartzMap.seminorm_le_bound ℝ z.1 z.2 _ (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg (zero_le_one.trans hmax1) hM))
      intro y
      have hre_le : ‖reCLM‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro L; rw [one_mul]
        apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
        intro q; change ‖(L q).re‖ ≤ ‖L‖ * ‖q‖
        rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (L.le_opNorm q)
      have hcomp := reCLM.norm_iteratedFDeriv_comp_left (F.smooth'.contDiffAt.of_le (by simp))
        (x := y) (n := z.2) le_rfl
      have hsum : iteratedFDeriv ℝ z.2 raw y =
          ∑ i : Fin dK, iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y :=
        iteratedFDeriv_fun_sum_apply fun i _ ↦
          ((attach i).contDiff.comp (hsm (bK i))).contDiffAt.of_le (by simp)
      have hnorm_raw : ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 raw y‖ ≤ (dK : ℝ) * M := by
        rw [hsum]
        calc
          ‖y‖ ^ z.1 * ‖∑ i : Fin dK, iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y‖
            ≤ ‖y‖ ^ z.1 * ∑ i : Fin dK, ‖iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
          _ = ∑ i : Fin dK, ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y‖ :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ _i : Fin dK, M := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hc := (attach i).norm_iteratedFDeriv_comp_left ((hsm (bK i)).contDiffAt.of_le (by simp))
                (x := y) (n := z.2) le_rfl
              have hle1 : ‖iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y‖ ≤
                  ‖iteratedFDeriv ℝ z.2 (eval (bK i)) y‖ :=
                hc.trans (mul_le_of_le_one_left (norm_nonneg _) (hattach_norm i))
              have hbi := hbd (bK i) z hz y
              rw [bK.orthonormal.1 i, mul_one] at hbi
              exact (mul_le_mul_of_nonneg_left hle1 (pow_nonneg (norm_nonneg _) _)).trans hbi
          _ = (dK : ℝ) * M := by simp
      calc
        ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (SchwartzMap.postcompCLM reCLM F : X → StrongDual ℝ K) y‖
          ≤ ‖y‖ ^ z.1 * (‖reCLM‖ * ‖iteratedFDeriv ℝ z.2 raw y‖) :=
            mul_le_mul_of_nonneg_left hcomp (pow_nonneg (norm_nonneg _) _)
        _ ≤ ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 raw y‖ :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hre_le) (pow_nonneg (norm_nonneg _) _)
        _ ≤ (dK : ℝ) * M := hnorm_raw
        _ ≤ ‖reCLM‖ * (max 1 (dK : ℝ) * M) := by
            calc
              (dK : ℝ) * M ≤ 1 * (max 1 (dK : ℝ) * M) := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_right hdK_le hM
              _ ≤ ‖reCLM‖ * (max 1 (dK : ℝ) * M) :=
                mul_le_mul_of_nonneg_right hre1 (mul_nonneg (zero_le_one.trans hmax1) hM)
  · let imCLM : (K →L[ℝ] ℂ) →L[ℝ] StrongDual ℝ K :=
      (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.imCLM
    by_cases hd0 : dK = 0
    · have hsub : Subsingleton K := Module.finrank_zero_iff.mp hd0
      have hzero_sw : SchwartzMap.postcompCLM imCLM F = 0 := by
        ext y q; simp [Subsingleton.elim q 0]
      rw [hzero_sw, map_zero]; positivity
    · have hpos : 0 < dK := Nat.pos_of_ne_zero hd0
      have him1 : 1 ≤ ‖imCLM‖ := (opNorm_re_im_compL K hpos).2
      apply Seminorm.finset_sup_apply_le (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg (zero_le_one.trans hmax1) hM))
      intro z hz
      apply SchwartzMap.seminorm_le_bound ℝ z.1 z.2 _ (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (mul_nonneg (zero_le_one.trans hmax1) hM))
      intro y
      have him_le : ‖imCLM‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro L; rw [one_mul]
        apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
        intro q; change ‖(L q).im‖ ≤ ‖L‖ * ‖q‖
        rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm _).trans (L.le_opNorm q)
      have hcomp := imCLM.norm_iteratedFDeriv_comp_left (F.smooth'.contDiffAt.of_le (by simp))
        (x := y) (n := z.2) le_rfl
      have hsum : iteratedFDeriv ℝ z.2 raw y =
          ∑ i : Fin dK, iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y :=
        iteratedFDeriv_fun_sum_apply fun i _ ↦
          ((attach i).contDiff.comp (hsm (bK i))).contDiffAt.of_le (by simp)
      have hnorm_raw : ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 raw y‖ ≤ (dK : ℝ) * M := by
        rw [hsum]
        calc
          ‖y‖ ^ z.1 * ‖∑ i : Fin dK, iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y‖
            ≤ ‖y‖ ^ z.1 * ∑ i : Fin dK, ‖iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
          _ = ∑ i : Fin dK, ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y‖ :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ _i : Fin dK, M := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hc := (attach i).norm_iteratedFDeriv_comp_left ((hsm (bK i)).contDiffAt.of_le (by simp))
                (x := y) (n := z.2) le_rfl
              have hle1 : ‖iteratedFDeriv ℝ z.2 (fun w ↦ attach i (eval (bK i) w)) y‖ ≤
                  ‖iteratedFDeriv ℝ z.2 (eval (bK i)) y‖ :=
                hc.trans (mul_le_of_le_one_left (norm_nonneg _) (hattach_norm i))
              have hbi := hbd (bK i) z hz y
              rw [bK.orthonormal.1 i, mul_one] at hbi
              exact (mul_le_mul_of_nonneg_left hle1 (pow_nonneg (norm_nonneg _) _)).trans hbi
          _ = (dK : ℝ) * M := by simp
      calc
        ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (SchwartzMap.postcompCLM imCLM F : X → StrongDual ℝ K) y‖
          ≤ ‖y‖ ^ z.1 * (‖imCLM‖ * ‖iteratedFDeriv ℝ z.2 raw y‖) :=
            mul_le_mul_of_nonneg_left hcomp (pow_nonneg (norm_nonneg _) _)
        _ ≤ ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 raw y‖ :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) him_le) (pow_nonneg (norm_nonneg _) _)
        _ ≤ (dK : ℝ) * M := hnorm_raw
        _ ≤ ‖imCLM‖ * (max 1 (dK : ℝ) * M) := by
            calc
              (dK : ℝ) * M ≤ 1 * (max 1 (dK : ℝ) * M) := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_right hdK_le hM
              _ ≤ ‖imCLM‖ * (max 1 (dK : ℝ) * M) :=
                mul_le_mul_of_nonneg_right him1 (mul_nonneg (zero_le_one.trans hmax1) hM)

/-! ### Public `ordinaryKernelAction` Test Identity & Seminorm Bounds -/

omit [BoundarylessManifold IM M] [T2Space M] [CompactSpace M] in
/-- Proves from PUBLIC `P.ordinaryKernelAction_first` + `P.projectedOrdinarySymbol_jet` that
evaluating `P.ordinaryKernelAction j_slot c t 2 A B` at the two left-stress tests `q_left i`
gives the exact two-row physical Hermite system solved by `exists_physical_double_rows_rectangle`! -/
private theorem ordinaryKernelAction_at_left_tests
    {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
    (t : body (P.sheet j_slot) (P.arity j_slot))
    (A B : SchwartzMap X ℂ) (y : X) (i : Fin 2) :
    let field := P.original j_slot
    let pt := (c, field.offset c + P.samplingRadius • t.val)
    let phys := field.angular.physical pt (field.inside c hc t)
    let q_left : (N₁.row c).ker := ⟨field.angular.left pt i, (phys.2.1 i).1⟩
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
    P.ordinaryKernelAction j_slot c t 2 A B y q_left =
      physicalOrdinaryStressRow 2 (pair.1.col i) (pair.2.col i) A y +
        physicalOrdinaryStressRow 2 (fun a ↦ conj (pair.1 a i)) (fun a ↦ conj (pair.2 a i)) B y := by
  intro field pt phys q_left pair
  let ξ := field.frequency pt
  let β := field.angular.right pt
  let pos := P.ordinaryOffsetSymbols j_slot c t q_left 1
  let neg := P.ordinaryOffsetSymbols j_slot c t q_left (-1)
  have hfirst := (P.ordinaryKernelAction_first std j_slot c hc t 2 A B y q_left).1
  rw [hfirst]
  have hdir (a : Fin n) : pos.2.1 a c = pair.1 a i ∧ neg.2.1 a c = conj (pair.1 a i) := by
    have h0 := (P.projectedOrdinarySymbol_jet c hc (EuclideanSpace.proj a) (β 0) q_left 0).1
    have h1 := (P.projectedOrdinarySymbol_jet c hc (EuclideanSpace.proj a) (β 1) q_left 0).1
    dsimp only [pos, neg, MaterialHaarRoom.ordinaryOffsetSymbols, field, pt, β]
    rw [h0, h1]
    simp only [pair, nativePhysicalPair, openedRightTable, physicalRightColumns,
      Fintype.linearCombination_apply_single, one_smul, columnsOfRealImag, std,
      EuclideanSpace.basisFun_repr, mixedStressPencil_apply, q_left, ξ, β, field, pt]
    constructor <;> apply Complex.ext <;> simp
  have hsym_reg (u : Fin 2) : DifferentiableAt ℝ (P.projectedOrdinarySymbol c ξ (β u) q_left) c := by
    let proj := fun z ↦ metricKernelProjection (N₁.metric z) (N₁.row z)
    have reg : ContDiffAt ℝ ∞ proj c :=
      (contDiffOn_metricKernelProjection _ _ N₁.metricSmooth N₁.rowSmooth N₁.positive N₁.onto).contDiffAt
        (N₁.openDomain.mem_nhds (P.inDomain hc))
    exact ((mixedStressCovector N₁.stress ξ (β u)).contDiff.contDiffAt.comp c
      (reg.clm_apply contDiffAt_const)).differentiableAt (by simp)
  have hfder_pos (a : Fin n) : fderiv ℝ pos.1 c (axisₛ a) = -pair.2 a i := by
    have h := ((Complex.ofRealCLM.hasFDerivAt.comp c (hsym_reg 0).hasFDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp c (hsym_reg 1).hasFDerivAt).const_smul Complex.I)).fderiv
    have hval := congrArg (fun L : X →L[ℝ] ℂ ↦ L (axisₛ a)) h
    have h0 := (P.projectedOrdinarySymbol_jet c hc ξ (β 0) q_left (axisₛ a)).2
    have h1 := (P.projectedOrdinarySymbol_jet c hc ξ (β 1) q_left (axisₛ a)).2
    have hp1 : pos.1 = fun z ↦ Complex.ofRealCLM (P.projectedOrdinarySymbol c ξ (β 0) q_left z) +
        Complex.I • Complex.ofRealCLM (P.projectedOrdinarySymbol c ξ (β 1) q_left z) := by
      funext z; simp [pos, MaterialHaarRoom.ordinaryOffsetSymbols, field, pt, ξ, β]
    rw [← hp1] at hval
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, h0, h1, smul_eq_mul] at hval
    rw [hval]
    simp only [pair, nativePhysicalPair, fullShapeJetTable, fullShapeJetTableFor, columnsOfRealImag,
      std, EuclideanSpace.basisFun_apply, q_left, ξ, β, field, pt]
    apply Complex.ext <;> simp
  have hfder_neg (a : Fin n) : fderiv ℝ neg.1 c (axisₛ a) = -conj (pair.2 a i) := by
    have h := ((Complex.ofRealCLM.hasFDerivAt.comp c (hsym_reg 0).hasFDerivAt).sub
      ((Complex.ofRealCLM.hasFDerivAt.comp c (hsym_reg 1).hasFDerivAt).const_smul Complex.I)).fderiv
    have hval := congrArg (fun L : X →L[ℝ] ℂ ↦ L (axisₛ a)) h
    have h0 := (P.projectedOrdinarySymbol_jet c hc ξ (β 0) q_left (axisₛ a)).2
    have h1 := (P.projectedOrdinarySymbol_jet c hc ξ (β 1) q_left (axisₛ a)).2
    have hn1 : neg.1 = fun z ↦ Complex.ofRealCLM (P.projectedOrdinarySymbol c ξ (β 0) q_left z) -
        Complex.I • Complex.ofRealCLM (P.projectedOrdinarySymbol c ξ (β 1) q_left z) := by
      funext z; simp [neg, MaterialHaarRoom.ordinaryOffsetSymbols, field, pt, ξ, β, sub_eq_add_neg]
    rw [← hn1] at hval
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, h0, h1, smul_eq_mul] at hval
    rw [hval]
    simp only [pair, nativePhysicalPair, fullShapeJetTable, fullShapeJetTableFor, columnsOfRealImag,
      std, EuclideanSpace.basisFun_apply, q_left, ξ, β, field, pt]
    apply Complex.ext <;> simp
  have hexp_pos : fderiv ℝ pos.1 c y = -(∑ a : Fin n, pair.2 a i * (y a : ℂ)) := by
    have he := physical_coordinate_expand (fderiv ℝ pos.1 c) y
    rw [he, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hfder_pos a]; ring
  have hexp_neg : fderiv ℝ neg.1 c y = -(∑ a : Fin n, conj (pair.2 a i) * (y a : ℂ)) := by
    have he := physical_coordinate_expand (fderiv ℝ neg.1 c) y
    rw [he, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hfder_neg a]; ring
  have hsum_pos : (∑ a : Fin n, pos.2.1 a c * fderiv ℝ (A : X → ℂ) y (axisₛ a)) =
      ∑ a : Fin n, pair.1.col i a * fderiv ℝ (A : X → ℂ) y (axisₛ a) :=
    Finset.sum_congr rfl fun a _ ↦ by rw [(hdir a).1]; rfl
  have hsum_neg : (∑ a : Fin n, neg.2.1 a c * fderiv ℝ (B : X → ℂ) y (axisₛ a)) =
      ∑ a : Fin n, conj (pair.1 a i) * fderiv ℝ (B : X → ℂ) y (axisₛ a) :=
    Finset.sum_congr rfl fun a _ ↦ by rw [(hdir a).2]
  simp only [ordinaryOffsetFirst, physicalOrdinaryStressRow, hexp_pos, hexp_neg, hsum_pos, hsum_neg]
  have hcol2 : (∑ a : Fin n, pair.2.col i a * (y a : ℂ)) = ∑ a : Fin n, pair.2 a i * (y a : ℂ) := rfl
  rw [hcol2]; ring

/-- Bounds `‖y‖^k * ‖iteratedFDeriv ℝ l (fun z ↦ L z * f z) y‖` for any fixed CLM `L : X →L[ℝ] ℂ`
and `f : SchwartzMap X ℂ` using only `(k + 1, l)` and `(k, l - 1)` seminorms of `f`. -/
private theorem linear_mul_schwartz_seminorm_le
    (L : X →L[ℝ] ℂ) (f : SchwartzMap X ℂ) (k l : ℕ) (y : X) :
    ‖y‖ ^ k * ‖iteratedFDeriv ℝ l (fun z ↦ L z * f z) y‖ ≤
      ((1 + l : ℕ) : ℝ) * ‖L‖ *
        ((Finset.Iic (k + 1, l)).sup (schwartzSeminormFamily ℂ X ℂ)) f := by
  let S := ((Finset.Iic (k + 1, l)).sup (schwartzSeminormFamily ℂ X ℂ)) f
  have hS0 : 0 ≤ S := apply_nonneg _ _
  have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := l) L.contDiff f.smooth' y (by simp)
  apply (mul_le_mul_of_nonneg_left hmul (pow_nonneg (norm_nonneg _) k)).trans
  rw [Finset.mul_sum]
  have hterm (i : ℕ) (hi : i ∈ Finset.range (l + 1)) :
      ‖y‖ ^ k * ((l.choose i : ℝ) * ‖iteratedFDeriv ℝ i L y‖ * ‖iteratedFDeriv ℝ (l - i) (f : X → ℂ) y‖) ≤
        (if i = 0 then 1 else if i = 1 then (l : ℝ) else 0) * (‖L‖ * S) := by
    rcases i with _ | (_ | m)
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, norm_iteratedFDeriv_zero, Nat.sub_zero,
        ↓reduceIte]
      calc
        ‖y‖ ^ k * (‖L y‖ * ‖iteratedFDeriv ℝ l (f : X → ℂ) y‖)
          ≤ ‖y‖ ^ k * (‖L‖ * ‖y‖ * ‖iteratedFDeriv ℝ l (f : X → ℂ) y‖) := by
            gcongr; exact L.le_opNorm y
        _ = ‖L‖ * (‖y‖ ^ (k + 1) * ‖iteratedFDeriv ℝ l (f : X → ℂ) y‖) := by rw [pow_succ]; ring
        _ ≤ ‖L‖ * S := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact (SchwartzMap.le_seminorm ℂ (k + 1) l f y).trans
              (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ X ℂ) (x := f)
                (Finset.mem_Iic.mpr le_rfl))
    · simp only [Nat.choose_one_right, norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv,
        show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      calc
        ‖y‖ ^ k * ((l : ℝ) * ‖L‖ * ‖iteratedFDeriv ℝ (l - 1) (f : X → ℂ) y‖)
          = (l : ℝ) * (‖L‖ * (‖y‖ ^ k * ‖iteratedFDeriv ℝ (l - 1) (f : X → ℂ) y‖)) := by ring
        _ ≤ (l : ℝ) * (‖L‖ * S) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (Nat.cast_nonneg _)
            exact (SchwartzMap.le_seminorm ℂ k (l - 1) f y).trans
              (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ X ℂ) (x := f)
                (Finset.mem_Iic.mpr ⟨Nat.le_succ k, Nat.sub_le l 1⟩))
    · have h2 : iteratedFDeriv ℝ (m + 2) (L : X → ℂ) y = 0 := by
        rw [show m + 2 = (m + 1) + 1 by omega]
        have hf1 : fderiv ℝ (L : X → ℂ) = fun _ ↦ L := funext fun _ ↦ L.fderiv
        have h1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := (L : X → ℂ)) (x := y) (k := m + 1)
        have h0 : ‖iteratedFDeriv ℝ (m + 1) (fderiv ℝ (L : X → ℂ)) y‖ = 0 := by
          rw [hf1, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), norm_zero]
        rw [h0] at h1
        exact norm_eq_zero.mp h1
      simp [h2]
  have hsum_le := Finset.sum_le_sum hterm
  refine hsum_le.trans ?_
  rw [← Finset.sum_mul]
  have hcoef : (∑ i ∈ Finset.range (l + 1), (if i = 0 then (1 : ℝ) else if i = 1 then (l : ℝ) else 0)) ≤
      ((1 + l : ℕ) : ℝ) := by
    cases l with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hrest : (∑ x ∈ Finset.range m,
          if x + 1 + 1 = 0 then (1 : ℝ) else if x + 1 + 1 = 1 then (m : ℝ) + 1 else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp
      rw [hrest]; linarith
  calc
    (∑ i ∈ Finset.range (l + 1), (if i = 0 then (1 : ℝ) else if i = 1 then (l : ℝ) else 0)) * (‖L‖ * S)
      ≤ ((1 + l : ℕ) : ℝ) * (‖L‖ * S) := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (norm_nonneg _) hS0)
    _ = ((1 + l : ℕ) : ℝ) * ‖L‖ * S := by ring

omit [BoundarylessManifold IM M] [T2Space M] [CompactSpace M] in
/-- Pre-state seminorm bound on `P.ordinaryKernelAction j_slot c t 2 A B` at any `(k, l) ≤ (J_in, J_in + 1)`,
in terms of `A, B` on `Finset.Iic (J_in + 1, J_in + 2)`. -/
private theorem ordinaryKernelAction_seminorm_le
    {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
    {yc : X} (P : MaterialHaarRoom law body N₁ yc)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X) (hstress : N₁.stress = j_st)
    (hmet : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n)
    (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
    (t : body (P.sheet j_slot) (P.arity j_slot))
    {B_row I_row freq Bβ : ℝ} (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hf0 : 0 ≤ freq) (hβ0 : 0 ≤ Bβ)
    {ord : ℕ} {t_row : ℝ}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
    (hξ : ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ freq)
    (hβ : ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ)
    (A B : SchwartzMap X ℂ) (J_in : ℕ) :
    let C_mix := ‖contractionKernelCovectorOperator j_st.toLinearMap‖
    let C_act := (4 * ((J_in + 2 : ℕ) : ℝ) * (2 * freq * Bβ * C_mix * I_row * B_row) +
      (n : ℝ) * (2 * Bβ * C_mix))
    ∀ q : (N₁.row c).ker, ∀ z ∈ Finset.Iic (J_in, J_in + 1), ∀ y : X,
      ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (fun w ↦ P.ordinaryKernelAction j_slot c t 2 A B w q) y‖ ≤
        C_act * ‖q.val‖ *
          (((Finset.Iic (J_in + 1, J_in + 2)).sup (schwartzSeminormFamily ℂ X ℂ)) A +
           ((Finset.Iic (J_in + 1, J_in + 2)).sup (schwartzSeminormFamily ℂ X ℂ)) B) := by
  intro C_mix C_act q z hz y
  have hkJ : z.1 ≤ J_in := (Finset.mem_Iic.mp hz).1
  have hlJ : z.2 ≤ J_in + 1 := (Finset.mem_Iic.mp hz).2
  let field := P.original j_slot
  let pt := (c, field.offset c + P.samplingRadius • t.val)
  let ξ := field.frequency pt
  let β := field.angular.right pt
  have hβi (u : Fin 2) : ‖β u‖ ≤ Bβ := (norm_le_pi_norm β u).trans hβ
  have hmix_le (ζ η_v : StrongDual ℝ X) : ‖mixedStressCovector j_st ζ η_v‖ ≤ ‖ζ‖ * ‖η_v‖ * C_mix := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖ζ (contractionKernelCovectorOperator j_st.toLinearMap η_v v)‖ ≤ _
    calc
      ‖ζ (contractionKernelCovectorOperator j_st.toLinearMap η_v v)‖
        ≤ ‖ζ‖ * ‖contractionKernelCovectorOperator j_st.toLinearMap η_v v‖ := ζ.le_opNorm _
      _ ≤ ‖ζ‖ * (‖contractionKernelCovectorOperator j_st.toLinearMap η_v‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((contractionKernelCovectorOperator j_st.toLinearMap η_v).le_opNorm v) (norm_nonneg _)
      _ ≤ ‖ζ‖ * ((C_mix * ‖η_v‖) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            ((contractionKernelCovectorOperator j_st.toLinearMap).le_opNorm η_v) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖ζ‖ * ‖η_v‖ * C_mix * ‖v‖ := by ring
  have hdrow_c : ‖fderiv ℝ N₁.row c‖ ≤ B_row := by
    have ht_pos : 0 < 2 * t_row := by
      have := (paid.1 c hc).1
      linarith
    obtain ⟨_, hder, _⟩ := paid.2 ⟨2 * t_row, ht_pos⟩ le_rfl P.window Subset.rfl
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hder.2 0 (Nat.zero_le _) c hc
  have hinv_c : ‖metricRowRightInverse (N₁.metric c) (N₁.row c)‖ ≤ I_row := by
    rw [hmet]; exact (paid.1 c hc).2.2.1
  have hsym_reg (u : Fin 2) : DifferentiableAt ℝ (P.projectedOrdinarySymbol c ξ (β u) q) c := by
    let proj := fun w ↦ metricKernelProjection (N₁.metric w) (N₁.row w)
    have reg : ContDiffAt ℝ ∞ proj c :=
      (contDiffOn_metricKernelProjection _ _ N₁.metricSmooth N₁.rowSmooth N₁.positive N₁.onto).contDiffAt
        (N₁.openDomain.mem_nhds (P.inDomain hc))
    exact ((mixedStressCovector N₁.stress ξ (β u)).contDiff.contDiffAt.comp c
      (reg.clm_apply contDiffAt_const)).differentiableAt (by simp)
  have hcoeff_norm (s : ℝ) (hs : |s| ≤ 1) :
      let sy := P.ordinaryOffsetSymbols j_slot c t q s
      ‖fderiv ℝ sy.1 c‖ ≤ 2 * freq * Bβ * C_mix * I_row * B_row * ‖q.val‖ ∧
      ∀ a : Fin n, ‖sy.2.1 a c‖ ≤ 2 * Bβ * C_mix * ‖q.val‖ := by
    intro sy
    constructor
    · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      have hfd : fderiv ℝ sy.1 c v =
          ((fderiv ℝ (P.projectedOrdinarySymbol c ξ (β 0) q) c v : ℝ) : ℂ) +
          Complex.I * (s : ℂ) * ((fderiv ℝ (P.projectedOrdinarySymbol c ξ (β 1) q) c v : ℝ) : ℂ) := by
        have h := ((Complex.ofRealCLM.hasFDerivAt.comp c (hsym_reg 0).hasFDerivAt).add
          ((Complex.ofRealCLM.hasFDerivAt.comp c (hsym_reg 1).hasFDerivAt).const_smul (Complex.I * (s : ℂ)))).fderiv
        have hsy1 : sy.1 = fun w ↦ Complex.ofRealCLM (P.projectedOrdinarySymbol c ξ (β 0) q w) +
            (Complex.I * (s : ℂ)) • Complex.ofRealCLM (P.projectedOrdinarySymbol c ξ (β 1) q w) := by
          funext w; simp [sy, MaterialHaarRoom.ordinaryOffsetSymbols, field, pt, ξ, β]
        rw [← hsy1] at h
        simpa using congrArg (fun L : X →L[ℝ] ℂ ↦ L v) h
      have hcomp (u : Fin 2) :
          ‖fderiv ℝ (P.projectedOrdinarySymbol c ξ (β u) q) c v‖ ≤
            freq * Bβ * C_mix * I_row * B_row * ‖q.val‖ * ‖v‖ := by
        rw [(P.projectedOrdinarySymbol_jet c hc ξ (β u) q v).2, norm_neg]
        change ‖(mixedStressCovector N₁.stress ξ (β u))
          (metricRowRightInverse (N₁.metric c) (N₁.row c) (fderiv ℝ N₁.row c v q.val))‖ ≤ _
        rw [hstress]
        calc
          ‖mixedStressCovector j_st ξ (β u) (metricRowRightInverse (N₁.metric c) (N₁.row c) (fderiv ℝ N₁.row c v q.val))‖
            ≤ ‖mixedStressCovector j_st ξ (β u)‖ *
                ‖metricRowRightInverse (N₁.metric c) (N₁.row c) (fderiv ℝ N₁.row c v q.val)‖ :=
              (mixedStressCovector j_st ξ (β u)).le_opNorm _
          _ ≤ (‖ξ‖ * ‖β u‖ * C_mix) *
                (‖metricRowRightInverse (N₁.metric c) (N₁.row c)‖ * (‖fderiv ℝ N₁.row c‖ * ‖v‖ * ‖q.val‖)) := by
              refine mul_le_mul (hmix_le ξ (β u)) ?_ (norm_nonneg _) (by positivity)
              calc
                ‖metricRowRightInverse (N₁.metric c) (N₁.row c) (fderiv ℝ N₁.row c v q.val)‖
                  ≤ ‖metricRowRightInverse (N₁.metric c) (N₁.row c)‖ * ‖fderiv ℝ N₁.row c v q.val‖ :=
                    (metricRowRightInverse (N₁.metric c) (N₁.row c)).le_opNorm _
                _ ≤ ‖metricRowRightInverse (N₁.metric c) (N₁.row c)‖ *
                      (‖fderiv ℝ N₁.row c v‖ * ‖q.val‖) :=
                    mul_le_mul_of_nonneg_left ((fderiv ℝ N₁.row c v).le_opNorm q.val) (norm_nonneg _)
                _ ≤ ‖metricRowRightInverse (N₁.metric c) (N₁.row c)‖ *
                      (‖fderiv ℝ N₁.row c‖ * ‖v‖ * ‖q.val‖) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                      ((fderiv ℝ N₁.row c).le_opNorm v) (norm_nonneg _)) (norm_nonneg _)
          _ ≤ (freq * Bβ * C_mix) * (I_row * (B_row * ‖v‖ * ‖q.val‖)) := by
              gcongr
              exact hβi u
          _ = freq * Bβ * C_mix * I_row * B_row * ‖q.val‖ * ‖v‖ := by ring
      rw [hfd]
      have hIs : ‖Complex.I * (s : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hs
      calc
        ‖((fderiv ℝ (P.projectedOrdinarySymbol c ξ (β 0) q) c v : ℝ) : ℂ) +
            Complex.I * (s : ℂ) * ((fderiv ℝ (P.projectedOrdinarySymbol c ξ (β 1) q) c v : ℝ) : ℂ)‖
          ≤ ‖fderiv ℝ (P.projectedOrdinarySymbol c ξ (β 0) q) c v‖ +
              1 * ‖fderiv ℝ (P.projectedOrdinarySymbol c ξ (β 1) q) c v‖ := by
            refine (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real]) ?_)
            rw [norm_mul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_right hIs (norm_nonneg _)
        _ ≤ 2 * freq * Bβ * C_mix * I_row * B_row * ‖q.val‖ * ‖v‖ := by
            linarith [hcomp 0, hcomp 1]
    · intro a
      have h0 := (P.projectedOrdinarySymbol_jet c hc (EuclideanSpace.proj a) (β 0) q 0).1
      have h1 := (P.projectedOrdinarySymbol_jet c hc (EuclideanSpace.proj a) (β 1) q 0).1
      have hpa : ‖(EuclideanSpace.proj a : StrongDual ℝ X)‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro v; rw [one_mul]; exact PiLp.norm_apply_le v a
      have hterm (u : Fin 2) : ‖P.projectedOrdinarySymbol c (EuclideanSpace.proj a) (β u) q c‖ ≤
          Bβ * C_mix * ‖q.val‖ := by
        rw [(P.projectedOrdinarySymbol_jet c hc (EuclideanSpace.proj a) (β u) q 0).1]
        change ‖mixedStressCovector N₁.stress (EuclideanSpace.proj a) (β u) q.val‖ ≤ _
        rw [hstress]
        calc
          ‖mixedStressCovector j_st (EuclideanSpace.proj a) (β u) q.val‖
            ≤ ‖mixedStressCovector j_st (EuclideanSpace.proj a) (β u)‖ * ‖q.val‖ :=
              (mixedStressCovector j_st (EuclideanSpace.proj a) (β u)).le_opNorm q.val
          _ ≤ (1 * Bβ * C_mix) * ‖q.val‖ := by
              refine mul_le_mul_of_nonneg_right ((hmix_le _ _).trans ?_) (norm_nonneg _)
              gcongr; exact hβi u
          _ = Bβ * C_mix * ‖q.val‖ := by ring
      have hIs : ‖Complex.I * (s : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hs
      dsimp only [sy, MaterialHaarRoom.ordinaryOffsetSymbols, field, pt, β]
      calc
        ‖(P.projectedOrdinarySymbol c (EuclideanSpace.proj a) (β 0) q c : ℂ) +
            Complex.I * (s : ℂ) * (P.projectedOrdinarySymbol c (EuclideanSpace.proj a) (β 1) q c : ℂ)‖
          ≤ ‖P.projectedOrdinarySymbol c (EuclideanSpace.proj a) (β 0) q c‖ +
              1 * ‖P.projectedOrdinarySymbol c (EuclideanSpace.proj a) (β 1) q c‖ := by
            refine (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real]) ?_)
            rw [norm_mul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_right hIs (norm_nonneg _)
        _ ≤ 2 * Bβ * C_mix * ‖q.val‖ := by linarith [hterm 0, hterm 1]
  -- Bound `ordinaryOffsetFirst 2 c sy.1 sy.2.1 f` for `(s, f) = (1, A)` and `(-1, B)`
  have hone (s : ℝ) (hs : |s| ≤ 1) (f : SchwartzMap X ℂ) :
      let sy := P.ordinaryOffsetSymbols j_slot c t q s
      ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (ordinaryOffsetFirst 2 c sy.1 sy.2.1 f) y‖ ≤
        C_act * ‖q.val‖ * ((Finset.Iic (J_in + 1, J_in + 2)).sup (schwartzSeminormFamily ℂ X ℂ)) f := by
    intro sy
    obtain ⟨hLbd, hdbd⟩ := hcoeff_norm s hs
    let L0 : X →L[ℝ] ℂ := (Complex.I * (2 : ℂ)) • fderiv ℝ sy.1 c
    have hL0n : ‖L0‖ ≤ 2 * (2 * freq * Bβ * C_mix * I_row * B_row * ‖q.val‖) := by
      calc
        ‖L0‖ ≤ ‖Complex.I * (2 : ℂ)‖ * ‖fderiv ℝ sy.1 c‖ := norm_smul_le _ _
        _ = 2 * ‖fderiv ℝ sy.1 c‖ := by rw [norm_mul, Complex.norm_I, one_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        _ ≤ 2 * (2 * freq * Bβ * C_mix * I_row * B_row * ‖q.val‖) :=
            mul_le_mul_of_nonneg_left hLbd (by norm_num)
    let term0 := fun w : X ↦ L0 w * f w
    let term1 := fun w : X ↦ ∑ a : Fin n, sy.2.1 a c * fderiv ℝ (f : X → ℂ) w (axisₛ a)
    have hsplit : ordinaryOffsetFirst 2 c sy.1 sy.2.1 f = fun w ↦ term0 w + term1 w := by
      funext w; simp [ordinaryOffsetFirst, term0, term1, L0, mul_assoc]
    have ht0_sm : ContDiff ℝ ∞ term0 := L0.contDiff.mul f.smooth'
    have ht1_sm : ContDiff ℝ ∞ term1 :=
      ContDiff.sum fun a _ ↦ contDiff_const.mul ((f.smooth'.fderiv_right (by simp)).clm_apply contDiff_const)
    rw [hsplit, iteratedFDeriv_add_apply (ht0_sm.contDiffAt.of_le (by simp)) (ht1_sm.contDiffAt.of_le (by simp))]
    let Sf := ((Finset.Iic (J_in + 1, J_in + 2)).sup (schwartzSeminormFamily ℂ X ℂ)) f
    have hSf0 : 0 ≤ Sf := apply_nonneg _ _
    have hsub : Finset.Iic (z.1 + 1, z.2) ⊆ Finset.Iic (J_in + 1, J_in + 2) :=
      Finset.Iic_subset_Iic.mpr ⟨Nat.succ_le_succ hkJ, hlJ.trans (Nat.le_succ _)⟩
    have hb0 : ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 term0 y‖ ≤
        4 * ((J_in + 2 : ℕ) : ℝ) * (2 * freq * Bβ * C_mix * I_row * B_row) * ‖q.val‖ * Sf := by
      have hraw := linear_mul_schwartz_seminorm_le L0 f z.1 z.2 y
      have hmono : ((Finset.Iic (z.1 + 1, z.2)).sup (schwartzSeminormFamily ℂ X ℂ)) f ≤ Sf :=
        Finset.sup_mono hsub f
      have hl_cast : ((1 + z.2 : ℕ) : ℝ) ≤ ((J_in + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 + z.2 ≤ J_in + 2 by omega)
      calc
        ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 term0 y‖
          ≤ ((1 + z.2 : ℕ) : ℝ) * ‖L0‖ * Sf :=
            hraw.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
        _ ≤ ((J_in + 2 : ℕ) : ℝ) * (2 * (2 * freq * Bβ * C_mix * I_row * B_row * ‖q.val‖)) * Sf := by
            gcongr
        _ = 4 * ((J_in + 2 : ℕ) : ℝ) * (2 * freq * Bβ * C_mix * I_row * B_row) * ‖q.val‖ * Sf := by ring
    have hb1 : ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 term1 y‖ ≤
        (n : ℝ) * (2 * Bβ * C_mix) * ‖q.val‖ * Sf := by
      have hsum := iteratedFDeriv_fun_sum_apply (n := z.2) (x := y)
        (fun a (_ : a ∈ (Finset.univ : Finset (Fin n))) ↦
          (contDiff_const.mul ((f.smooth'.fderiv_right (by simp)).clm_apply contDiff_const)).contDiffAt.of_le (by simp))
      change ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (fun w ↦ ∑ a : Fin n, sy.2.1 a c * fderiv ℝ (f : X → ℂ) w (axisₛ a)) y‖ ≤ _
      rw [hsum]
      calc
        ‖y‖ ^ z.1 * ‖∑ a : Fin n, iteratedFDeriv ℝ z.2 (fun w ↦ sy.2.1 a c * fderiv ℝ (f : X → ℂ) w (axisₛ a)) y‖
          ≤ ∑ a : Fin n, ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (fun w ↦ sy.2.1 a c * fderiv ℝ (f : X → ℂ) w (axisₛ a)) y‖ := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
        _ ≤ ∑ _a : Fin n, (2 * Bβ * C_mix * ‖q.val‖) * Sf := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            have hsm_a : ContDiffAt ℝ ∞ (fun w ↦ fderiv ℝ (f : X → ℂ) w (axisₛ a)) y :=
              ((f.smooth'.fderiv_right (by simp)).clm_apply contDiff_const).contDiffAt
            change ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (fun w ↦ sy.2.1 a c • fderiv ℝ (f : X → ℂ) w (axisₛ a)) y‖ ≤ _
            rw [iteratedFDeriv_const_smul_apply' (hsm_a.of_le (by simp)), norm_smul]
            have hclm := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (c := axisₛ a) (n := z.2) (x := y)
              ((f.smooth'.fderiv_right (by simp)).contDiffAt) (by simp)
            rw [norm_iteratedFDeriv_fderiv] at hclm
            have hax : ‖axisₛ a‖ ≤ 1 := by simp [EuclideanSpace.norm_single]
            have hsem : ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ (z.2 + 1) (f : X → ℂ) y‖ ≤ Sf :=
              (SchwartzMap.le_seminorm ℂ z.1 (z.2 + 1) f y).trans
                (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ X ℂ) (x := f)
                  (Finset.mem_Iic.mpr ⟨hkJ.trans (Nat.le_succ _), Nat.succ_le_succ hlJ⟩))
            calc
              ‖y‖ ^ z.1 * (‖sy.2.1 a c‖ * ‖iteratedFDeriv ℝ z.2 (fun w ↦ fderiv ℝ (f : X → ℂ) w (axisₛ a)) y‖)
                = ‖sy.2.1 a c‖ * (‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (fun w ↦ fderiv ℝ (f : X → ℂ) w (axisₛ a)) y‖) := by ring
              _ ≤ (2 * Bβ * C_mix * ‖q.val‖) * Sf :=
                  mul_le_mul (hdbd a)
                    ((mul_le_mul_of_nonneg_left (hclm.trans (mul_le_of_le_one_left (norm_nonneg _) hax))
                      (pow_nonneg (norm_nonneg _) _)).trans hsem)
                    (by positivity) (by positivity)
        _ = (n : ℝ) * (2 * Bβ * C_mix) * ‖q.val‖ * Sf := by simp; ring
    calc
      ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 term0 y + iteratedFDeriv ℝ z.2 term1 y‖
        ≤ ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 term0 y‖ + ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 term1 y‖ := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ 4 * ((J_in + 2 : ℕ) : ℝ) * (2 * freq * Bβ * C_mix * I_row * B_row) * ‖q.val‖ * Sf +
            (n : ℝ) * (2 * Bβ * C_mix) * ‖q.val‖ * Sf := add_le_add hb0 hb1
      _ = C_act * ‖q.val‖ * Sf := by dsimp only [C_act]; ring
  have heq_fn : (fun w ↦ P.ordinaryKernelAction j_slot c t 2 A B w q) =
      fun w ↦
        ordinaryOffsetFirst 2 c (P.ordinaryOffsetSymbols j_slot c t q 1).1
          (P.ordinaryOffsetSymbols j_slot c t q 1).2.1 A w +
        ordinaryOffsetFirst 2 c (P.ordinaryOffsetSymbols j_slot c t q (-1)).1
          (P.ordinaryOffsetSymbols j_slot c t q (-1)).2.1 B w :=
    funext fun w ↦ (P.ordinaryKernelAction_first std j_slot c hc t 2 A B w q).1
  have hsm_of (s : ℝ) (f : SchwartzMap X ℂ) :
      ContDiff ℝ ∞ (ordinaryOffsetFirst 2 c (P.ordinaryOffsetSymbols j_slot c t q s).1
        (P.ordinaryOffsetSymbols j_slot c t q s).2.1 f) := by
    unfold ordinaryOffsetFirst
    exact ((contDiff_const.mul (fderiv ℝ _ c).contDiff).mul f.smooth').add
      (ContDiff.sum fun a _ ↦ contDiff_const.mul ((f.smooth'.fderiv_right (by simp)).clm_apply contDiff_const))
  rw [heq_fn, iteratedFDeriv_add_apply ((hsm_of 1 A).contDiffAt.of_le (by simp))
    ((hsm_of (-1) B).contDiffAt.of_le (by simp))]
  calc
    ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 _ y + iteratedFDeriv ℝ z.2 _ y‖
      ≤ ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 _ y‖ + ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 _ y‖ := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (norm_nonneg _) _)
    _ ≤ C_act * ‖q.val‖ * ((Finset.Iic (J_in + 1, J_in + 2)).sup (schwartzSeminormFamily ℂ X ℂ)) A +
        C_act * ‖q.val‖ * ((Finset.Iic (J_in + 1, J_in + 2)).sup (schwartzSeminormFamily ℂ X ℂ)) B :=
        add_le_add (hone 1 (by norm_num) A) (hone (-1) (by norm_num) B)
    _ = _ := by ring

/-! ### Helper for Terms 2, 3b, 3c (Dilated `ForcingJet` × Schwartz Product) -/

private theorem dilated_jet_mul_schwartz_le
    {Ω : Set X} (opΩ : IsOpen Ω) (c : X) {R : ℝ} (hball : closedBall c R ⊆ Ω)
    {u b_g : ℝ} (hu : 0 < u) (hub : u ≤ b_g)
    {g : X → ℂ} {J : ℕ} {M_g : ℝ}
    (hg_sm : ContDiffOn ℝ ∞ g Ω) (hMg0 : 0 ≤ M_g)
    (hg_jet : ∀ k ≤ J, ∀ x ∈ closedBall c R, b_g ^ k * ‖iteratedFDeriv ℝ k g x‖ ≤ M_g)
    (hsupp_g : tsupport g ⊆ closedBall c R)
    (f : X → ℂ) (hf_sm : ContDiff ℝ ∞ f)
    {p l : ℕ} (hl : l ≤ J) {M_f : ℝ} (hMf0 : 0 ≤ M_f)
    (hf_bd : ∀ s ≤ l, ∀ y : X, ‖y‖ ^ p * ‖iteratedFDeriv ℝ s f y‖ ≤ M_f)
    (Y : X) :
    ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ g (c + u • z) * f z) Y‖ ≤
      (2 : ℝ) ^ l * M_g * M_f := by
  by_cases hhit : c + u • Y ∈ tsupport g
  · have hYball : c + u • Y ∈ closedBall c R := hsupp_g hhit
    have hYΩ : c + u • Y ∈ Ω := hball hYball
    let V_open : Set X := (fun z : X ↦ c + u • z) ⁻¹' Ω
    have opV : IsOpen V_open := opΩ.preimage (continuous_const.add (continuous_id.const_smul u))
    have hg_on : ContDiffOn ℝ ∞ (fun z ↦ g (c + u • z)) V_open :=
      hg_sm.comp (contDiff_const.add (contDiff_id.const_smul u)).contDiffOn (fun _ hz ↦ hz)
    have hmul := local_norm_iteratedFDeriv_mul_le opV hg_on hf_sm.contDiffOn hYΩ l
    apply (mul_le_mul_of_nonneg_left hmul (pow_nonneg (norm_nonneg Y) p)).trans
    rw [Finset.mul_sum]
    calc
      ∑ i ∈ Finset.range (l + 1),
          ‖Y‖ ^ p * ((l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z ↦ g (c + u • z)) Y‖ *
            ‖iteratedFDeriv ℝ (l - i) f Y‖)
        ≤ ∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ) * (M_g * M_f) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hgi : ‖iteratedFDeriv ℝ i (fun z ↦ g (c + u • z)) Y‖ ≤ M_g := by
            rw [local_dilatedJet opΩ g hg_sm c u hu.le i Y hYΩ]
            have hle := hg_jet i (hil.trans hl) (c + u • Y) hYball
            calc
              u ^ i * ‖iteratedFDeriv ℝ i g (c + u • Y)‖
                ≤ b_g ^ i * ‖iteratedFDeriv ℝ i g (c + u • Y)‖ := by gcongr
              _ ≤ M_g := hle
          calc
            ‖Y‖ ^ p * ((l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z ↦ g (c + u • z)) Y‖ *
                ‖iteratedFDeriv ℝ (l - i) f Y‖)
              = (l.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z ↦ g (c + u • z)) Y‖ *
                  (‖Y‖ ^ p * ‖iteratedFDeriv ℝ (l - i) f Y‖) := by ring
            _ ≤ (l.choose i : ℝ) * M_g * M_f :=
                mul_le_mul (mul_le_mul_of_nonneg_left hgi (Nat.cast_nonneg _))
                  (hf_bd (l - i) (Nat.sub_le l i) Y) (by positivity) (mul_nonneg (Nat.cast_nonneg _) hMg0)
            _ = (l.choose i : ℝ) * (M_g * M_f) := by ring
      _ = ((∑ i ∈ Finset.range (l + 1), l.choose i : ℕ) : ℝ) * (M_g * M_f) := by
          push_cast; rw [Finset.sum_mul]
      _ = (2 : ℝ) ^ l * M_g * M_f := by rw [Nat.sum_range_choose]; push_cast; ring
  · have hzero : (fun z ↦ g (c + u • z) * f z) =ᶠ[𝓝 Y] 0 := by
      have h1 : g =ᶠ[𝓝 (c + u • Y)] 0 := notMem_tsupport_iff_eventuallyEq.mp hhit
      have hcont : ContinuousAt (fun z : X ↦ c + u • z) Y :=
        (continuous_const.add (continuous_id.const_smul u)).continuousAt
      filter_upwards [h1.comp_tendsto hcont] with z hz
      change g (c + u • z) * f z = 0
      simp [hz]
    rw [(hzero.iteratedFDeriv ℝ l).eq_of_nhds, norm_iteratedFDeriv_zero_fun, mul_zero]
    positivity

/-! ### Private Helpers for Terms 2, 3a, 3b, 3c of `ordinaryDoubleKernelRemainder` -/

private theorem for_forcingJet_fderiv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : ℕ} {b : Pos} {Ω Z : Set X} (opΩ : IsOpen Ω)
    {f : X → F} {C : ℝ} (hf : ForcingJet (N + 1) b Ω Z f C) :
    ForcingJet N b Ω Z (fderiv ℝ f) (C / (b : ℝ)) := by
  have hsm : ContDiffOn ℝ ∞ (fderiv ℝ f) Ω := hf.smooth.fderiv_of_isOpen opΩ (by simp)
  refine ⟨hsm, hsm.of_le (by simp), div_nonneg hf.budget.2.1 b.property.le, ?_⟩
  intro k hk x hx
  rw [le_div_iff₀ b.property, norm_iteratedFDeriv_fderiv]
  have h1 := hf.budget.2.2 (k + 1) (Nat.succ_le_succ hk) x hx
  rwa [pow_succ, mul_assoc, mul_comm (b : ℝ), ← mul_assoc] at h1

private theorem cut_column_eval_bound
    {Ω : Set X} (opΩ : IsOpen Ω) (c : X) {R : ℝ} (hball : closedBall c R ⊆ Ω)
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X)
    (proj : X → Stress0 →L[ℝ] Stress0) (J_in : ℕ) (b bχ u : Pos)
    (hub : (u : ℝ) ≤ b) (hubχ : (u : ℝ) ≤ bχ)
    {C_proj Cχ Bβ : ℝ} (hCp0 : 0 ≤ C_proj) (hCχ0 : 0 ≤ Cχ) (hBβ0 : 0 ≤ Bβ)
    (hproj_jet : ForcingJet J_in b Ω (closedBall c R) proj C_proj)
    (χ : X → ℝ) (hχ_supp : tsupport χ ⊆ closedBall c R)
    (hχ_jet : ForcingJet (J_in + 1) bχ univ univ χ Cχ)
    (β : Fin 2 → StrongDual ℝ X) (hβ : ‖β‖ ≤ Bβ)
    (f : SchwartzMap X ℂ) (s : ℝ) (hs : |s| ≤ 1)
    (q : Stress0) {p l : ℕ} (hl : l ≤ J_in) (Y : X) :
    let C_mix := ‖contractionKernelCovectorOperator j_st.toLinearMap‖
    let cut := fun x : X ↦
      (mixedStressCovector j_st (fderiv ℝ χ x) (β 0) (proj x q) : ℂ) +
        Complex.I * (s : ℂ) * (mixedStressCovector j_st (fderiv ℝ χ x) (β 1) (proj x q) : ℂ)
    ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ (u : ℂ) * (f z * cut (c + (u : ℝ) • z))) Y‖ ≤
      ((u : ℝ) / (bχ : ℝ)) * ((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * (2 * Bβ * C_mix * Cχ) * C_proj)) *
        ‖q‖ * ((Finset.Iic (p, l)).sup (schwartzSeminormFamily ℂ X ℂ)) f := by
  intro C_mix cut
  have hCmix0 : 0 ≤ C_mix := norm_nonneg _
  have hβi (i : Fin 2) : ‖β i‖ ≤ Bβ := (norm_le_pi_norm β i).trans hβ
  have hdχ : ForcingJet J_in bχ Ω (closedBall c R) (fderiv ℝ χ) (Cχ / (bχ : ℝ)) := by
    have h1 := for_forcingJet_fderiv_le isOpen_univ hχ_jet
    exact ⟨h1.smooth.mono (subset_univ _), h1.smooth.mono (subset_univ _) |>.of_le (by simp),
      h1.budget.2.1, fun k hk x _ ↦ h1.budget.2.2 k hk x (mem_univ _)⟩
  let b_min : Pos := ⟨min (b : ℝ) (bχ : ℝ), lt_min b.property bχ.property⟩
  have hu_bmin : (u : ℝ) ≤ (b_min : ℝ) := le_min hub hubχ
  have hdχ_min : ForcingJet J_in b_min Ω (closedBall c R) (fderiv ℝ χ) (Cχ / (bχ : ℝ)) := by
    have hle : (b_min : ℝ) ≤ bχ := min_le_right _ _
    simpa only [max_eq_left ((div_le_one bχ.property).mpr hle), one_pow, one_mul] using
      hdχ.change_width (v := b_min) le_rfl Subset.rfl Subset.rfl
  have hproj_min : ForcingJet J_in b_min Ω (closedBall c R) proj C_proj := by
    have hle : (b_min : ℝ) ≤ b := min_le_left _ _
    simpa only [max_eq_left ((div_le_one b.property).mpr hle), one_pow, one_mul] using
      hproj_jet.change_width (v := b_min) le_rfl Subset.rfl Subset.rfl
  have hproj_q : ForcingJet J_in b_min Ω (closedBall c R) (fun x ↦ proj x q) (C_proj * ‖q‖) := by
    have hev := ForcingJet.linear opΩ hball (ContinuousLinearMap.apply ℝ Stress0 q) hproj_min
    refine hev.increase ?_
    have hn : ‖ContinuousLinearMap.apply ℝ Stress0 q‖ ≤ ‖q‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T ↦
        (T.le_opNorm q).trans_eq (mul_comm _ _)
    rw [mul_comm C_proj]
    exact mul_le_mul_of_nonneg_right hn hCp0
  have hpair (i : Fin 2) :
      ForcingJet J_in b_min Ω (closedBall c R)
        (fun x ↦ mixedStressCovector j_st (fderiv ℝ χ x) (β i) (proj x q))
        ((2 : ℝ) ^ J_in * (Bβ * C_mix * (Cχ / (bχ : ℝ))) * (C_proj * ‖q‖)) := by
    let op : StrongDual ℝ X →L[ℝ] (Stress0 →L[ℝ] ℝ) :=
      ContinuousLinearMap.compL ℝ Stress0 X ℝ
        |>.flip (contractionKernelCovectorOperator j_st.toLinearMap (β i))
    have hop_norm : ‖op‖ ≤ Bβ * C_mix := by
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBβ0 hCmix0)
      intro ζ
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      change ‖ζ (contractionKernelCovectorOperator j_st.toLinearMap (β i) v)‖ ≤ _
      calc
        ‖ζ (contractionKernelCovectorOperator j_st.toLinearMap (β i) v)‖
          ≤ ‖ζ‖ * ‖contractionKernelCovectorOperator j_st.toLinearMap (β i) v‖ := ζ.le_opNorm _
        _ ≤ ‖ζ‖ * (‖contractionKernelCovectorOperator j_st.toLinearMap (β i)‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left ((contractionKernelCovectorOperator j_st.toLinearMap (β i)).le_opNorm v) (norm_nonneg _)
        _ ≤ ‖ζ‖ * ((C_mix * ‖β i‖) * ‖v‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              ((contractionKernelCovectorOperator j_st.toLinearMap).le_opNorm (β i)) (norm_nonneg _)) (norm_nonneg _)
        _ ≤ ‖ζ‖ * ((C_mix * Bβ) * ‖v‖) := by gcongr; exact hβi i
        _ = Bβ * C_mix * ‖ζ‖ * ‖v‖ := by ring
    have hL := (ForcingJet.linear opΩ hball op hdχ_min).increase
      (mul_le_mul_of_nonneg_right hop_norm (div_nonneg hCχ0 bχ.property.le))
    have hbil := ForcingJet.bilinear opΩ hball (ContinuousLinearMap.id ℝ (StrongDual ℝ Stress0))
      ContinuousLinearMap.norm_id_le hL hproj_q
    exact ForcingJet.congr opΩ hball hbil (fun _ _ ↦ rfl)
  have hcut_jet : ForcingJet J_in b_min Ω (closedBall c R) (fun x ↦ (u : ℂ) * cut x)
      (((u : ℝ) / (bχ : ℝ)) * ((2 : ℝ) ^ J_in * (2 * Bβ * C_mix * Cχ) * C_proj) * ‖q‖) := by
    have h0 := (ForcingJet.linear opΩ hball Complex.ofRealCLM (hpair 0)).increase
      (mul_le_of_le_one_left (by positivity) (by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro t; simp))
    have h1 := (ForcingJet.linear opΩ hball ((Complex.I * (s : ℂ)) • Complex.ofRealCLM) (hpair 1)).increase
      (mul_le_of_le_one_left (by positivity) (by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro t
        change ‖Complex.I * (s : ℂ) * (t : ℂ)‖ ≤ 1 * ‖t‖
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hs))
    have hsum := ForcingJet.add opΩ hball h0 h1
    have hsc := ForcingJet.linear opΩ hball ((u : ℂ) • ContinuousLinearMap.id ℝ ℂ) hsum
    have hsc_n : ‖(u : ℂ) • ContinuousLinearMap.id ℝ ℂ‖ ≤ (u : ℝ) := by
      apply ContinuousLinearMap.opNorm_le_bound _ u.property.le
      intro z; change ‖(u : ℂ) * z‖ ≤ (u : ℝ) * ‖z‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg u.property.le]
    refine ForcingJet.congr opΩ hball (hsc.increase ?_) (fun x _ ↦ by simp [cut])
    calc
      ‖(u : ℂ) • ContinuousLinearMap.id ℝ ℂ‖ *
          ((2 : ℝ) ^ J_in * (Bβ * C_mix * (Cχ / (bχ : ℝ))) * (C_proj * ‖q‖) +
           (2 : ℝ) ^ J_in * (Bβ * C_mix * (Cχ / (bχ : ℝ))) * (C_proj * ‖q‖))
        ≤ (u : ℝ) * ((2 : ℝ) ^ J_in * (Bβ * C_mix * (Cχ / (bχ : ℝ))) * (C_proj * ‖q‖) +
           (2 : ℝ) ^ J_in * (Bβ * C_mix * (Cχ / (bχ : ℝ))) * (C_proj * ‖q‖)) :=
          mul_le_mul_of_nonneg_right hsc_n (by positivity)
      _ = ((u : ℝ) / (bχ : ℝ)) * ((2 : ℝ) ^ J_in * (2 * Bβ * C_mix * Cχ) * C_proj) * ‖q‖ := by ring
  have hsupp_cut : tsupport (fun x ↦ (u : ℂ) * cut x) ⊆ closedBall c R := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hout
    apply hx
    have hzero : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hout (hχ_supp h)
    have hfd0 : fderiv ℝ χ x = 0 := by rw [hzero.fderiv_eq, fderiv_const]; rfl
    simp [cut, hfd0]
  have hf_bd : ∀ r ≤ l, ∀ y : X, ‖y‖ ^ p * ‖iteratedFDeriv ℝ r (f : X → ℂ) y‖ ≤
      ((Finset.Iic (p, l)).sup (schwartzSeminormFamily ℂ X ℂ)) f := fun r hr y ↦
    (SchwartzMap.le_seminorm ℂ p r f y).trans
      (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ X ℂ) (x := f)
        (Finset.mem_Iic.mpr ⟨le_rfl, hr⟩))
  have hcomm : (fun z ↦ (u : ℂ) * (f z * cut (c + (u : ℝ) • z))) =
      fun z ↦ ((u : ℂ) * cut (c + (u : ℝ) • z)) * f z := funext fun z ↦ by ring
  rw [hcomm]
  have hmain := dilated_jet_mul_schwartz_le opΩ c hball u.property hu_bmin hcut_jet.smooth
    hcut_jet.budget.2.1 hcut_jet.budget.2.2 hsupp_cut (f : X → ℂ) f.smooth' hl
    (apply_nonneg _ _) hf_bd Y
  exact hmain.trans_eq (by ring)

private theorem complement_drift_eval_bound
    {Ω : Set X} (opΩ : IsOpen Ω) (c : X) {R : ℝ} (hR0 : 0 ≤ R) (hball : closedBall c R ⊆ Ω)
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X)
    (met : Stress0 ≃L[ℝ] StrongDual ℝ Stress0) (hmet_pos : ∀ v : Stress0, v ≠ 0 → 0 < met v v)
    (row : X → Stress0 →L[ℝ] CriticalEmbedding.E qDim)
    (hrow_sm : ContDiffOn ℝ ∞ row Ω) (hrow_onto : ∀ x ∈ Ω, Surjective (row x))
    {J_in : ℕ} (b bχ u : Pos)
    (hub : (u : ℝ) ≤ b) (hubχ : (u : ℝ) ≤ bχ)
    {B_row I_row Cχ freq M_drift : ℝ} (hCχ0 : 0 ≤ Cχ) (hf0 : 0 ≤ freq) (hMd0 : 0 ≤ M_drift)
    (hrow_pos : ∀ i, 1 ≤ i → i ≤ J_in → ∀ z ∈ closedBall c R, (b : ℝ) ^ i * ‖iteratedFDeriv ℝ i row z‖ ≤ B_row)
    (hinv : ∀ z ∈ closedBall c R, ∃ R_inv : CriticalEmbedding.E qDim →L[ℝ] Stress0,
      (row z).comp R_inv = ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim) ∧ ‖R_inv‖ ≤ I_row)
    (hdrift_buy : ∀ (b' : Pos) (Ω' K' : Set X) (B' : X → Stress0 →L[ℝ] CriticalEmbedding.E qDim),
      IsOpen Ω' → Convex ℝ K' → K' ⊆ Ω' → (∀ x ∈ Ω', Surjective (B' x)) →
      ContDiffOn ℝ ∞ B' Ω' →
      (∀ i, 1 ≤ i → i ≤ J_in → ∀ z ∈ K', (b' : ℝ) ^ i * ‖iteratedFDeriv ℝ i B' z‖ ≤ B_row) →
      (∀ z ∈ K', ∃ R_inv : CriticalEmbedding.E qDim →L[ℝ] Stress0,
        (B' z).comp R_inv = ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim) ∧ ‖R_inv‖ ≤ I_row) →
      ∀ (c' : X), c' ∈ K' → ∀ (d : ℝ), 0 < d → d ≤ (b' : ℝ) →
      ∀ (χ' : X → ℝ) (bχ' : Pos) (Cχ' : ℝ), ForcingJet J_in bχ' univ univ χ' Cχ' → tsupport χ' ⊆ K' →
      ∀ (L : StrongDual ℝ Stress0) (e : X) (a : SchwartzMap X (StrongDual ℝ X)) (w : ℕ),
        let x := fun Y : X ↦ c' + d • Y
        let P := fun z ↦ metricKernelProjection met (B' z)
        let cost := (2 : ℝ) ^ J_in * ((max 1 (d / (bχ' : ℝ))) ^ J_in * Cχ') *
          (‖L‖ * ((2 : ℝ) ^ J_in * M_drift * (d / (b' : ℝ)) * ‖e‖ * ∑ i ∈ Finset.range (J_in + 1),
            (SchwartzMap.seminorm ℝ w i a + SchwartzMap.seminorm ℝ (w + 1) i a)))
        ∀ (q : (B' c').ker) (Y : X) (k : ℕ), k ≤ J_in →
          ‖Y‖ ^ w * ‖iteratedFDeriv ℝ k
            (fun Z ↦ χ' (x Z) * (L (P (x Z) q.val - q.val) * (a Z e))) Y‖ ≤ cost * ‖q.val‖)
    (χ : X → ℝ) (hχ_supp : tsupport χ ⊆ closedBall c R)
    (hχ_jet : ForcingJet J_in bχ univ univ χ Cχ)
    (ξ : StrongDual ℝ X) (hξ : ‖ξ‖ ≤ freq)
    (h_cov : SchwartzMap X (StrongDual ℝ X))
    (q : (row c).ker) {p l : ℕ} (hp : p + 1 ≤ J_in) (hl : l ≤ J_in) (Y : X) :
    let C_mix := ‖contractionKernelCovectorOperator j_st.toLinearMap‖
    let P := fun x ↦ metricKernelProjection met (row x)
    ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦
      (χ (c + (u : ℝ) • z) : ℂ) * (Complex.I * 2) *
        (mixedStressCovector j_st ξ (h_cov z) (P (c + (u : ℝ) • z) q.val - q.val) : ℂ)) Y‖ ≤
      ((u : ℝ) / (b : ℝ)) *
        (2 * (n : ℝ) * ((2 : ℝ) ^ J_in * Cχ * ((freq * C_mix) *
          ((2 : ℝ) ^ J_in * M_drift * (2 * ((J_in + 1 : ℕ) : ℝ)))))) *
        ‖q.val‖ * ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) h_cov := by
  intro C_mix P
  have hCmix0 : 0 ≤ C_mix := norm_nonneg _
  have hpay := hdrift_buy b Ω (closedBall c R) row opΩ (convex_closedBall c R) hball
    hrow_onto hrow_sm hrow_pos hinv c (mem_closedBall_self hR0) u u.property hub χ bχ Cχ hχ_jet hχ_supp
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let L := fun i : Fin n ↦ mixedStressCovector j_st ξ (InnerProductSpace.toDual ℝ X (e i))
  let term := fun (i : Fin n) (z : X) ↦
    χ (c + (u : ℝ) • z) * (L i (P (c + (u : ℝ) • z) q.val - q.val) * (h_cov z (e i)))
  have hexpand (z : X) :
      χ (c + (u : ℝ) • z) * mixedStressCovector j_st ξ (h_cov z) (P (c + (u : ℝ) • z) q.val - q.val) =
        ∑ i : Fin n, term i z := by
    have h1 : mixedStressCovector j_st ξ (h_cov z) (P (c + (u : ℝ) • z) q.val - q.val) =
        ∑ i : Fin n, L i (P (c + (u : ℝ) • z) q.val - q.val) * h_cov z (e i) := by
      have coords := congrArg (fun φ : StrongDual ℝ X ↦
        ξ (contractionKernelCovectorOperator j_st.toLinearMap φ (P (c + (u : ℝ) • z) q.val - q.val)))
        (primaryDerivative_coordinates (h_cov z))
      simpa only [L, e, mixedStressCovector_apply, map_sum, map_smul, Finset.sum_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm] using coords
    rw [h1, Finset.mul_sum]
  have hP_sm : ContDiffOn ℝ ∞ P Ω :=
    contDiffOn_metricKernelProjection (fun _ ↦ met) row contDiffOn_const hrow_sm (fun _ _ ↦ hmet_pos) hrow_onto
  have sx : ContDiff ℝ ∞ (fun z : X ↦ c + (u : ℝ) • z) := contDiff_const.add (contDiff_id.const_smul (u : ℝ))
  have hterm_sm (i : Fin n) : ContDiffAt ℝ ∞ (term i) Y := by
    by_cases hit : c + (u : ℝ) • Y ∈ Ω
    · have hp' := (hP_sm.contDiffAt (opΩ.mem_nhds hit)).comp Y sx.contDiffAt
      have htest := (hp'.clm_apply (contDiffAt_const (c := q.val))).sub contDiffAt_const
      have hslot := (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.contDiffAt.comp Y h_cov.smooth'.contDiffAt
      have hsc := (contDiffOn_univ.mp hχ_jet.smooth).contDiffAt.comp Y sx.contDiffAt
      exact hsc.mul (((L i).contDiff.contDiffAt.comp Y htest).mul hslot)
    · have hoff : c + (u : ℝ) • Y ∉ tsupport χ := fun h ↦ hit (hball (hχ_supp h))
      have hzero := (notMem_tsupport_iff_eventuallyEq.mp hoff).comp_tendsto sx.continuous.continuousAt
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hzero] with z hz
      simp [term, hz]
  let realFun := fun z : X ↦
    χ (c + (u : ℝ) • z) * mixedStressCovector j_st ξ (h_cov z) (P (c + (u : ℝ) • z) q.val - q.val)
  have hrf_eq : realFun = fun z ↦ ∑ i : Fin n, term i z := funext hexpand
  have hrf_sm : ContDiffAt ℝ ∞ realFun Y := by
    rw [hrf_eq]; exact ContDiffAt.sum fun i _ ↦ hterm_sm i
  let cCLM : ℝ →L[ℝ] ℂ := (Complex.I * 2) • Complex.ofRealCLM
  have hcCLM_norm : ‖cCLM‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro r
    change ‖Complex.I * 2 * (r : ℂ)‖ ≤ 2 * ‖r‖
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real]
  have hcf_eq : (fun z ↦ (χ (c + (u : ℝ) • z) : ℂ) * (Complex.I * 2) *
      (mixedStressCovector j_st ξ (h_cov z) (P (c + (u : ℝ) • z) q.val - q.val) : ℂ)) =
      fun z ↦ cCLM (realFun z) := by
    funext z; simp only [cCLM, realFun, ContinuousLinearMap.smul_apply, Complex.ofRealCLM_apply,
      Complex.ofReal_mul, smul_eq_mul]; ring
  rw [hcf_eq]
  have hcomp := cCLM.norm_iteratedFDeriv_comp_left (hrf_sm.of_le (by simp)) (x := Y) (n := l) le_rfl
  have hmax1 : max 1 ((u : ℝ) / (bχ : ℝ)) = 1 :=
    max_eq_left ((div_le_one bχ.property).mpr hubχ)
  let S_cov := ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) h_cov
  have hScov0 : 0 ≤ S_cov := apply_nonneg _ _
  have hrect_le : (∑ i ∈ Finset.range (J_in + 1),
      (SchwartzMap.seminorm ℝ p i h_cov + SchwartzMap.seminorm ℝ (p + 1) i h_cov)) ≤
      2 * ((J_in + 1 : ℕ) : ℝ) * S_cov := by
    calc
      ∑ i ∈ Finset.range (J_in + 1),
          (SchwartzMap.seminorm ℝ p i h_cov + SchwartzMap.seminorm ℝ (p + 1) i h_cov)
        ≤ ∑ _i ∈ Finset.range (J_in + 1), (S_cov + S_cov) := by
          refine Finset.sum_le_sum fun i hi ↦ add_le_add ?_ ?_
          · exact Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ X (StrongDual ℝ X))
              (x := h_cov) (Finset.mem_Iic.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
          · exact Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ X (StrongDual ℝ X))
              (x := h_cov) (Finset.mem_Iic.mpr ⟨hp, by have := Finset.mem_range.mp hi; omega⟩)
      _ = 2 * ((J_in + 1 : ℕ) : ℝ) * S_cov := by simp; ring
  have hL_norm (i : Fin n) : ‖L i‖ ≤ freq * C_mix := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hf0 hCmix0)
    intro v
    change ‖ξ (contractionKernelCovectorOperator j_st.toLinearMap (InnerProductSpace.toDual ℝ X (e i)) v)‖ ≤ _
    have hei : ‖InnerProductSpace.toDual ℝ X (e i)‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map]; simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.norm_single]
    calc
      ‖ξ (contractionKernelCovectorOperator j_st.toLinearMap (InnerProductSpace.toDual ℝ X (e i)) v)‖
        ≤ ‖ξ‖ * ‖contractionKernelCovectorOperator j_st.toLinearMap (InnerProductSpace.toDual ℝ X (e i)) v‖ :=
          ξ.le_opNorm _
      _ ≤ ‖ξ‖ * ((C_mix * ‖InnerProductSpace.toDual ℝ X (e i)‖) * ‖v‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact ((contractionKernelCovectorOperator j_st.toLinearMap _).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right ((contractionKernelCovectorOperator j_st.toLinearMap).le_opNorm _) (norm_nonneg _))
      _ ≤ freq * ((C_mix * 1) * ‖v‖) := by rw [hei]; gcongr
      _ = freq * C_mix * ‖v‖ := by ring
  have hreal_bd : ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l realFun Y‖ ≤
      (n : ℝ) * ((2 : ℝ) ^ J_in * Cχ * ((freq * C_mix) *
        ((2 : ℝ) ^ J_in * M_drift * ((u : ℝ) / (b : ℝ)) * (2 * ((J_in + 1 : ℕ) : ℝ) * S_cov)))) * ‖q.val‖ := by
    rw [hrf_eq, iteratedFDeriv_fun_sum_apply fun i _ ↦ (hterm_sm i).of_le (by simp)]
    calc
      ‖Y‖ ^ p * ‖∑ i : Fin n, iteratedFDeriv ℝ l (term i) Y‖
        ≤ ∑ i : Fin n, ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (term i) Y‖ := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ ∑ _i : Fin n, ((2 : ℝ) ^ J_in * Cχ * ((freq * C_mix) *
            ((2 : ℝ) ^ J_in * M_drift * ((u : ℝ) / (b : ℝ)) * (2 * ((J_in + 1 : ℕ) : ℝ) * S_cov)))) * ‖q.val‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hb_i := hpay (L i) (e i) h_cov p q Y l hl
          have hei : ‖e i‖ = 1 := by simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.norm_single]
          rw [hmax1, one_pow, one_mul, hei, mul_one] at hb_i
          refine hb_i.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          gcongr
          exact hL_norm i
      _ = _ := by simp [Finset.sum_const]
  calc
    ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ cCLM (realFun z)) Y‖
      ≤ ‖Y‖ ^ p * (‖cCLM‖ * ‖iteratedFDeriv ℝ l realFun Y‖) :=
        mul_le_mul_of_nonneg_left hcomp (pow_nonneg (norm_nonneg _) _)
    _ ≤ 2 * (‖Y‖ ^ p * ‖iteratedFDeriv ℝ l realFun Y‖) := by
        rw [mul_left_comm]; exact mul_le_mul_of_nonneg_right hcCLM_norm (by positivity)
    _ ≤ 2 * ((n : ℝ) * ((2 : ℝ) ^ J_in * Cχ * ((freq * C_mix) *
        ((2 : ℝ) ^ J_in * M_drift * ((u : ℝ) / (b : ℝ)) * (2 * ((J_in + 1 : ℕ) : ℝ) * S_cov)))) * ‖q.val‖) :=
        mul_le_mul_of_nonneg_left hreal_bd (by norm_num)
    _ = _ := by ring

private theorem complement_stress_and_cut_eval_bound
    {Ω : Set X} (opΩ : IsOpen Ω) (c : X) {R : ℝ} (hball : closedBall c R ⊆ Ω)
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X)
    (G_map : X → Target) (proj : X → Stress0 →L[ℝ] Stress0)
    (J_in : ℕ) (b bχ u : Pos)
    (hb1 : (b : ℝ) ≤ 1) (hub : (u : ℝ) ≤ b) (hubχ : (u : ℝ) ≤ bχ) (hu1 : (u : ℝ) ≤ 1)
    {C_proj Cχ cG G₀ Δ R₀ R_B F₀ E₀ σ₁ : ℝ}
    {frame : X → CriticalEmbedding.E qDim →L[ℝ] Target}
    (hCp0 : 0 ≤ C_proj) (hCχ0 : 0 ≤ Cχ) (hcG : 0 < cG) (hG₀ : 0 ≤ G₀)
    (geoRef : PhysicalSourceRowGeometry j_st σ₁ G_map frame
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim))
      Ω (closedBall c R) b Δ (J_in + 1) cG G₀ R₀ R_B F₀ E₀)
    (hproj_jet : ForcingJet J_in b Ω (closedBall c R) proj C_proj)
    (χ : X → ℝ) (hχ_supp : tsupport χ ⊆ closedBall c R)
    (hχ_jet : ForcingJet (J_in + 1) bχ univ univ χ Cχ)
    (h_cov : SchwartzMap X (StrongDual ℝ X))
    (q : Stress0) {p l : ℕ} (hp : p ≤ J_in) (hl : l ≤ J_in) (Y : X) :
    let C_mix := ‖contractionKernelCovectorOperator j_st.toLinearMap‖
    let R_conn := (2 : ℝ) ^ J_in * G₀ * slowInverseMajorant cG⁻¹ ((2 : ℝ) ^ J_in * G₀ ^ 2) J_in
    let C_conn := ‖integerFeedbackStressRead j_st‖ * ((2 : ℝ) ^ J_in * R_conn * G₀)
    let e_h := fun z : X ↦ (InnerProductSpace.toDual ℝ X).symm (h_cov ((u : ℝ)⁻¹ • (z - c)))
    let S_cov := ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) h_cov
    ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦
      (u : ℂ) ^ 2 * ((χ (c + (u : ℝ) • z) : ℂ) *
        (homogeneousStress j_st G_map e_h (c + (u : ℝ) • z) (proj (c + (u : ℝ) • z) q) : ℂ) +
        (mixedStressCovector j_st (fderiv ℝ χ (c + (u : ℝ) • z)) (h_cov z)
          (proj (c + (u : ℝ) • z) q) : ℂ))) Y‖ ≤
      ((u : ℝ) / (b : ℝ)) *
        ((n : ℝ) * ((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * C_conn * C_proj))) +
         (n : ℝ) * (n : ℝ) * ((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * Cχ * (C_mix * C_proj)))) * ‖q‖ * S_cov +
      ((u : ℝ) / (bχ : ℝ)) *
        ((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * (n : ℝ)) * ‖q‖ * S_cov := by
  intro C_mix R_conn C_conn e_h S_cov
  have hCmix0 : 0 ≤ C_mix := norm_nonneg _
  have hRconn0 : 0 ≤ R_conn := mul_nonneg (mul_nonneg (by positivity) hG₀)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr hcG.le) (by positivity) _)
  have hCconn0 : 0 ≤ C_conn := by positivity
  have hScov0 : 0 ≤ S_cov := apply_nonneg _ _
  let b_min : Pos := ⟨min (b : ℝ) (bχ : ℝ), lt_min b.property bχ.property⟩
  have hu_bmin : (u : ℝ) ≤ (b_min : ℝ) := le_min hub hubχ
  have hχ_min : ForcingJet J_in b_min Ω (closedBall c R) χ Cχ := by
    have h1 : ForcingJet J_in bχ Ω (closedBall c R) χ Cχ :=
      ⟨hχ_jet.smooth.mono (subset_univ _), (hχ_jet.smooth.mono (subset_univ _)).of_le (by simp),
        hχ_jet.budget.2.1, fun k hk x _ ↦ hχ_jet.budget.2.2 k (hk.trans (Nat.le_succ _)) x (mem_univ _)⟩
    have hle : (b_min : ℝ) ≤ bχ := min_le_right _ _
    simpa only [max_eq_left ((div_le_one bχ.property).mpr hle), one_pow, one_mul] using
      h1.change_width (v := b_min) le_rfl Subset.rfl Subset.rfl
  have hdχ_min : ForcingJet J_in b_min Ω (closedBall c R) (fderiv ℝ χ) (Cχ / (bχ : ℝ)) := by
    have h1 := for_forcingJet_fderiv_le isOpen_univ hχ_jet
    have h2 : ForcingJet J_in bχ Ω (closedBall c R) (fderiv ℝ χ) (Cχ / (bχ : ℝ)) :=
      ⟨h1.smooth.mono (subset_univ _), (h1.smooth.mono (subset_univ _)).of_le (by simp),
        h1.budget.2.1, fun k hk x _ ↦ h1.budget.2.2 k hk x (mem_univ _)⟩
    have hle : (b_min : ℝ) ≤ bχ := min_le_right _ _
    simpa only [max_eq_left ((div_le_one bχ.property).mpr hle), one_pow, one_mul] using
      h2.change_width (v := b_min) le_rfl Subset.rfl Subset.rfl
  have hproj_min : ForcingJet J_in b_min Ω (closedBall c R) proj C_proj := by
    have hle : (b_min : ℝ) ≤ b := min_le_left _ _
    simpa only [max_eq_left ((div_le_one b.property).mpr hle), one_pow, one_mul] using
      hproj_jet.change_width (v := b_min) le_rfl Subset.rfl Subset.rfl
  have hproj_q : ForcingJet J_in b_min Ω (closedBall c R) (fun x ↦ proj x q) (C_proj * ‖q‖) := by
    have hev := ForcingJet.linear opΩ hball (ContinuousLinearMap.apply ℝ Stress0 q) hproj_min
    refine hev.increase ?_
    have hn : ‖ContinuousLinearMap.apply ℝ Stress0 q‖ ≤ ‖q‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T ↦
        (T.le_opNorm q).trans_eq (mul_comm _ _)
    rw [mul_comm C_proj]
    exact mul_le_mul_of_nonneg_right hn hCp0
  let coord : Fin n → X → ℝ := fun i z ↦ h_cov z (axisₛ i)
  let coord_x : X → Fin n → ℝ := fun x i ↦ h_cov ((u : ℝ)⁻¹ • (x - c)) (axisₛ i)
  have he_eq : e_h = primaryRealCovector coord_x := by
    funext x
    unfold e_h primaryRealCovector
    apply (InnerProductSpace.toDual ℝ X).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext v
    have h1 := congrArg (fun L : StrongDual ℝ X ↦ L v) (primaryDerivative_coordinates (h_cov ((u : ℝ)⁻¹ • (x - c))))
    rw [h1]
    simp only [coord_x, map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, EuclideanSpace.basisFun_apply]
  have hcoord_x_fd (i : Fin n) (z : X) :
      fderiv ℝ (fun x ↦ coord_x x i) (c + (u : ℝ) • z) =
        (u : ℝ)⁻¹ • fderiv ℝ (coord i) z := by
    have h1 : HasFDerivAt (fun x : X ↦ (u : ℝ)⁻¹ • (x - c))
        ((u : ℝ)⁻¹ • ContinuousLinearMap.id ℝ X) (c + (u : ℝ) • z) :=
      ((hasFDerivAt_id _).sub_const c).const_smul (u : ℝ)⁻¹
    have hrest : (u : ℝ)⁻¹ • (c + (u : ℝ) • z - c) = z := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ u.property.ne', one_smul]
    have h2 : HasFDerivAt (coord i) (fderiv ℝ (coord i) z) ((u : ℝ)⁻¹ • (c + (u : ℝ) • z - c)) := by
      rw [hrest]
      exact (((ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).contDiff.comp h_cov.smooth').differentiable (by simp) z).hasFDerivAt
    have hcomp := h2.comp (c + (u : ℝ) • z) h1
    rw [hcomp.fderiv]
    ext v; simp [ContinuousLinearMap.comp_apply]
  let g1 : Fin n → X → ℂ := fun i x ↦
    ((u : ℝ) ^ 2 : ℂ) * ((χ x : ℂ) * (homogeneousStress j_st G_map (fun _ ↦ axisₛ i) x (proj x q) : ℂ))
  let f1 : Fin n → X → ℂ := fun i z ↦ (coord i z : ℂ)
  let g2 : Fin n → Fin n → X → ℂ := fun i r x ↦
    (u : ℂ) * ((χ x : ℂ) * (mixedStressCovector j_st
      (InnerProductSpace.toDual ℝ X (axisₛ r)) (InnerProductSpace.toDual ℝ X (axisₛ i)) (proj x q) : ℂ))
  let f2 : Fin n → Fin n → X → ℂ := fun i r z ↦ (fderiv ℝ (coord i) z (axisₛ r) : ℂ)
  let g3 : Fin n → X → ℂ := fun i x ↦
    ((u : ℝ) ^ 2 : ℂ) * (mixedStressCovector j_st (fderiv ℝ χ x)
      (InnerProductSpace.toDual ℝ X (axisₛ i)) (proj x q) : ℂ)
  have hfull_eq : (fun z ↦
      (u : ℂ) ^ 2 * ((χ (c + (u : ℝ) • z) : ℂ) *
        (homogeneousStress j_st G_map e_h (c + (u : ℝ) • z) (proj (c + (u : ℝ) • z) q) : ℂ) +
        (mixedStressCovector j_st (fderiv ℝ χ (c + (u : ℝ) • z)) (h_cov z)
          (proj (c + (u : ℝ) • z) q) : ℂ))) =
      fun z ↦
        (∑ i : Fin n, g1 i (c + (u : ℝ) • z) * f1 i z) +
        (∑ i : Fin n, ∑ r : Fin n, g2 i r (c + (u : ℝ) • z) * f2 i r z) +
        (∑ i : Fin n, g3 i (c + (u : ℝ) • z) * f1 i z) := by
    funext z
    have hreg_cx : ∀ i : Fin n, DifferentiableAt ℝ (fun x ↦ coord_x x i) (c + (u : ℝ) • z) := fun i ↦
      (((ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).contDiff.comp
        (h_cov.smooth'.comp ((contDiff_id.sub contDiff_const).const_smul (u : ℝ)⁻¹))).differentiable (by simp) _)
    have hrest : (u : ℝ)⁻¹ • (c + (u : ℝ) • z - c) = z := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ u.property.ne', one_smul]
    have hhom := homogeneousStress_coordinates j_st G_map coord_x (c + (u : ℝ) • z) hreg_cx (proj (c + (u : ℝ) • z) q)
    rw [← he_eq] at hhom
    have hmix_cut : mixedStressCovector j_st (fderiv ℝ χ (c + (u : ℝ) • z)) (h_cov z) (proj (c + (u : ℝ) • z) q) =
        ∑ i : Fin n, coord i z * mixedStressCovector j_st (fderiv ℝ χ (c + (u : ℝ) • z))
          (InnerProductSpace.toDual ℝ X (axisₛ i)) (proj (c + (u : ℝ) • z) q) := by
      have h1 := congrArg (fun L : StrongDual ℝ X ↦
        mixedStressCovector j_st (fderiv ℝ χ (c + (u : ℝ) • z)) L (proj (c + (u : ℝ) • z) q))
        (primaryDerivative_coordinates (h_cov z))
      have hlin_s : ∀ (s : Finset (Fin n)) (a : Fin n → ℝ) (L : Fin n → StrongDual ℝ X),
          mixedStressCovector j_st (fderiv ℝ χ (c + (u : ℝ) • z)) (∑ i ∈ s, a i • L i) (proj (c + (u : ℝ) • z) q) =
          ∑ i ∈ s, a i * mixedStressCovector j_st (fderiv ℝ χ (c + (u : ℝ) • z)) (L i) (proj (c + (u : ℝ) • z) q) := by
        intro s a L
        simp only [mixedStressCovector_apply, map_sum, map_smul, smul_eq_mul]
      rw [h1, hlin_s]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [coord, EuclideanSpace.basisFun_apply]
    rw [hhom, hmix_cut]
    have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr u.property.ne'
    simp only [g1, f1, g2, f2, g3, coord_x, hrest, hcoord_x_fd, ContinuousLinearMap.smul_apply,
      smul_eq_mul, EuclideanSpace.basisFun_apply, Complex.ofReal_sum, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Finset.mul_sum, Finset.sum_add_distrib]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        field_simp [huc]; ring
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hconn := geoRef.harmonic_connection opΩ hball hcG hG₀ (min_le_left _ _ : (b_min : ℝ) ≤ b)
  have hax_norm (i : Fin n) : ‖axisₛ i‖ = 1 := by simp [EuclideanSpace.norm_single]
  have hf1_sm (i : Fin n) : ContDiff ℝ ∞ (f1 i) :=
    Complex.ofRealCLM.contDiff.comp ((ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).contDiff.comp h_cov.smooth')
  have hf2_sm (i r : Fin n) : ContDiff ℝ ∞ (f2 i r) :=
    Complex.ofRealCLM.contDiff.comp
      ((((ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).contDiff.comp h_cov.smooth').fderiv_right (by simp)).clm_apply contDiff_const)
  have hf1_bd (i : Fin n) (s : ℕ) (hs : s ≤ l) (y : X) :
      ‖y‖ ^ p * ‖iteratedFDeriv ℝ s (f1 i) y‖ ≤ S_cov := by
    have h1 := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
      (((ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).contDiff.comp h_cov.smooth').contDiffAt.of_le (by simp))
      (x := y) (n := s) le_rfl
    have h2 := (ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).norm_iteratedFDeriv_comp_left
      (h_cov.smooth'.contDiffAt.of_le (by simp)) (x := y) (n := s) le_rfl
    have hn1 : ‖Complex.ofRealCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp
    have hn2 : ‖ContinuousLinearMap.apply ℝ ℝ (axisₛ i)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro L; rw [one_mul]; exact (L.le_opNorm _).trans (by rw [hax_norm i, mul_one])
    have hle : ‖iteratedFDeriv ℝ s (f1 i) y‖ ≤ ‖iteratedFDeriv ℝ s (h_cov : X → StrongDual ℝ X) y‖ :=
      (h1.trans (mul_le_of_le_one_left (norm_nonneg _) hn1)).trans
        (h2.trans (mul_le_of_le_one_left (norm_nonneg _) hn2))
    exact (mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg _) _)).trans
      ((SchwartzMap.le_seminorm ℝ p s h_cov y).trans
        (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ X (StrongDual ℝ X))
          (x := h_cov) (Finset.mem_Iic.mpr ⟨hp, (hs.trans hl).trans (Nat.le_succ _)⟩)))
  have hf2_bd (i r : Fin n) (s : ℕ) (hs : s ≤ l) (y : X) :
      ‖y‖ ^ p * ‖iteratedFDeriv ℝ s (f2 i r) y‖ ≤ S_cov := by
    have h1 := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
      (((((ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).contDiff.comp h_cov.smooth').fderiv_right (by simp)).clm_apply contDiff_const).contDiffAt.of_le (by simp))
      (x := y) (n := s) le_rfl
    have hn1 : ‖Complex.ofRealCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp
    have hclm := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (c := axisₛ r) (n := s) (x := y)
      ((((ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).contDiff.comp h_cov.smooth').fderiv_right (by simp)).contDiffAt) (by simp)
    rw [norm_iteratedFDeriv_fderiv] at hclm
    have h2 := (ContinuousLinearMap.apply ℝ ℝ (axisₛ i)).norm_iteratedFDeriv_comp_left
      (h_cov.smooth'.contDiffAt.of_le (by simp)) (x := y) (n := s + 1) le_rfl
    have hn2 : ‖ContinuousLinearMap.apply ℝ ℝ (axisₛ i)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro L; rw [one_mul]; exact (L.le_opNorm _).trans (by rw [hax_norm i, mul_one])
    have hle : ‖iteratedFDeriv ℝ s (f2 i r) y‖ ≤ ‖iteratedFDeriv ℝ (s + 1) (h_cov : X → StrongDual ℝ X) y‖ :=
      (h1.trans (mul_le_of_le_one_left (norm_nonneg _) hn1)).trans
        ((hclm.trans (by rw [hax_norm r, mul_one])).trans
          (h2.trans (mul_le_of_le_one_left (norm_nonneg _) hn2)))
    exact (mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg _) _)).trans
      ((SchwartzMap.le_seminorm ℝ p (s + 1) h_cov y).trans
        (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ X (StrongDual ℝ X))
          (x := h_cov) (Finset.mem_Iic.mpr ⟨hp, Nat.succ_le_succ (hs.trans hl)⟩)))
  have hg1_jet (i : Fin n) :
      ForcingJet J_in b_min Ω (closedBall c R) (g1 i)
        (((u : ℝ) / (b : ℝ)) * ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * C_conn * C_proj)) * ‖q‖) := by
    have hc_i := hconn (axisₛ i)
    rw [hax_norm i, mul_one] at hc_i
    have hc_eq : ‖integerFeedbackStressRead j_st‖ * ((2 : ℝ) ^ J_in * R_conn * (G₀ / (b : ℝ))) =
        C_conn / (b : ℝ) := by dsimp only [C_conn]; ring
    rw [hc_eq] at hc_i
    have hbil := ForcingJet.bilinear opΩ hball (ContinuousLinearMap.id ℝ (StrongDual ℝ Stress0))
      ContinuousLinearMap.norm_id_le hc_i hproj_q
    have hprod := ForcingJet.bilinear opΩ hball (ContinuousLinearMap.mul ℝ ℝ)
      (by apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro x; rw [one_mul]; apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _); intro y; simp)
      hχ_min hbil
    have hcm := ForcingJet.linear opΩ hball (((u : ℝ) ^ 2 : ℂ) • Complex.ofRealCLM) hprod
    have hcm_n : ‖((u : ℝ) ^ 2 : ℂ) • Complex.ofRealCLM‖ ≤ (u : ℝ) ^ 2 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
      intro t; change ‖((u : ℝ) ^ 2 : ℂ) * (t : ℂ)‖ ≤ (u : ℝ) ^ 2 * ‖t‖
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    refine ForcingJet.congr opΩ hball (hcm.increase ?_) (fun x _ ↦ by simp [g1, Complex.ofReal_mul])
    calc
      ‖((u : ℝ) ^ 2 : ℂ) • Complex.ofRealCLM‖ *
          ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * (C_conn / (b : ℝ)) * (C_proj * ‖q‖)))
        ≤ (u : ℝ) ^ 2 * ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * (C_conn / (b : ℝ)) * (C_proj * ‖q‖))) :=
          mul_le_mul_of_nonneg_right hcm_n (by positivity)
      _ = (u : ℝ) * (((u : ℝ) / (b : ℝ)) * ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * C_conn * C_proj)) * ‖q‖) := by ring
      _ ≤ 1 * (((u : ℝ) / (b : ℝ)) * ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * C_conn * C_proj)) * ‖q‖) :=
          mul_le_mul_of_nonneg_right hu1 (by positivity)
      _ = _ := one_mul _
  have hg2_jet (i r : Fin n) :
      ForcingJet J_in b_min Ω (closedBall c R) (g2 i r)
        (((u : ℝ) / (b : ℝ)) * ((2 : ℝ) ^ J_in * Cχ * (C_mix * C_proj)) * ‖q‖) := by
    let Lir := mixedStressCovector j_st (InnerProductSpace.toDual ℝ X (axisₛ r))
      (InnerProductSpace.toDual ℝ X (axisₛ i))
    have hLir_n : ‖Lir‖ ≤ C_mix := by
      apply ContinuousLinearMap.opNorm_le_bound _ hCmix0
      intro v
      change ‖InnerProductSpace.toDual ℝ X (axisₛ r)
        (contractionKernelCovectorOperator j_st.toLinearMap (InnerProductSpace.toDual ℝ X (axisₛ i)) v)‖ ≤ _
      have hr1 : ‖InnerProductSpace.toDual ℝ X (axisₛ r)‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hax_norm r]
      have hi1 : ‖InnerProductSpace.toDual ℝ X (axisₛ i)‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hax_norm i]
      calc
        ‖InnerProductSpace.toDual ℝ X (axisₛ r) _‖
          ≤ 1 * ‖contractionKernelCovectorOperator j_st.toLinearMap (InnerProductSpace.toDual ℝ X (axisₛ i)) v‖ := by
            rw [← hr1]; exact (InnerProductSpace.toDual ℝ X (axisₛ r)).le_opNorm _
        _ ≤ C_mix * 1 * ‖v‖ := by
            rw [one_mul, ← hi1]
            exact ((contractionKernelCovectorOperator j_st.toLinearMap _).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right ((contractionKernelCovectorOperator j_st.toLinearMap).le_opNorm _) (norm_nonneg _))
        _ = C_mix * ‖v‖ := by ring
    have hL := (ForcingJet.linear opΩ hball Lir hproj_q).increase
      (mul_le_mul_of_nonneg_right hLir_n (mul_nonneg hCp0 (norm_nonneg _)))
    have hprod := ForcingJet.bilinear opΩ hball (ContinuousLinearMap.mul ℝ ℝ)
      (by apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro x; rw [one_mul]; apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _); intro y; simp)
      hχ_min hL
    have hcm := ForcingJet.linear opΩ hball ((u : ℂ) • Complex.ofRealCLM) hprod
    have hcm_n : ‖(u : ℂ) • Complex.ofRealCLM‖ ≤ (u : ℝ) := by
      apply ContinuousLinearMap.opNorm_le_bound _ u.property.le
      intro t; change ‖(u : ℂ) * (t : ℂ)‖ ≤ (u : ℝ) * ‖t‖
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg u.property.le]
    have hu_le_div : (u : ℝ) ≤ (u : ℝ) / (b : ℝ) :=
      (le_div_iff₀ b.property).mpr (mul_le_of_le_one_right u.property.le hb1)
    refine ForcingJet.congr opΩ hball (hcm.increase ?_) (fun x _ ↦ by simp [g2, Lir, Complex.ofReal_mul])
    calc
      ‖(u : ℂ) • Complex.ofRealCLM‖ * ((2 : ℝ) ^ J_in * Cχ * (C_mix * (C_proj * ‖q‖)))
        ≤ (u : ℝ) * ((2 : ℝ) ^ J_in * Cχ * (C_mix * (C_proj * ‖q‖))) :=
          mul_le_mul_of_nonneg_right hcm_n (by positivity)
      _ ≤ ((u : ℝ) / (b : ℝ)) * ((2 : ℝ) ^ J_in * Cχ * (C_mix * (C_proj * ‖q‖))) :=
          mul_le_mul_of_nonneg_right hu_le_div (by positivity)
      _ = _ := by ring
  have hg3_jet (i : Fin n) :
      ForcingJet J_in b_min Ω (closedBall c R) (g3 i)
        (((u : ℝ) / (bχ : ℝ)) * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * ‖q‖) := by
    let op : StrongDual ℝ X →L[ℝ] (Stress0 →L[ℝ] ℝ) :=
      ContinuousLinearMap.compL ℝ Stress0 X ℝ
        |>.flip (contractionKernelCovectorOperator j_st.toLinearMap (InnerProductSpace.toDual ℝ X (axisₛ i)))
    have hop_norm : ‖op‖ ≤ C_mix := by
      apply ContinuousLinearMap.opNorm_le_bound _ hCmix0
      intro ζ; apply ContinuousLinearMap.opNorm_le_bound _ (by positivity); intro v
      have hi1 : ‖InnerProductSpace.toDual ℝ X (axisₛ i)‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hax_norm i]
      change ‖ζ (contractionKernelCovectorOperator j_st.toLinearMap _ v)‖ ≤ _
      calc
        ‖ζ _‖ ≤ ‖ζ‖ * ‖contractionKernelCovectorOperator j_st.toLinearMap _ v‖ := ζ.le_opNorm _
        _ ≤ ‖ζ‖ * (C_mix * 1 * ‖v‖) := by
            rw [← hi1]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact ((contractionKernelCovectorOperator j_st.toLinearMap _).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right ((contractionKernelCovectorOperator j_st.toLinearMap).le_opNorm _) (norm_nonneg _))
        _ = C_mix * ‖ζ‖ * ‖v‖ := by ring
    have hL := (ForcingJet.linear opΩ hball op hdχ_min).increase
      (mul_le_mul_of_nonneg_right hop_norm (div_nonneg hCχ0 bχ.property.le))
    have hbil := ForcingJet.bilinear opΩ hball (ContinuousLinearMap.id ℝ (StrongDual ℝ Stress0))
      ContinuousLinearMap.norm_id_le hL hproj_q
    have hcm := ForcingJet.linear opΩ hball (((u : ℝ) ^ 2 : ℂ) • Complex.ofRealCLM) hbil
    have hcm_n : ‖((u : ℝ) ^ 2 : ℂ) • Complex.ofRealCLM‖ ≤ (u : ℝ) ^ 2 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
      intro t; change ‖((u : ℝ) ^ 2 : ℂ) * (t : ℂ)‖ ≤ (u : ℝ) ^ 2 * ‖t‖
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    refine ForcingJet.congr opΩ hball (hcm.increase ?_) (fun x _ ↦ by rfl)
    calc
      ‖((u : ℝ) ^ 2 : ℂ) • Complex.ofRealCLM‖ *
          ((2 : ℝ) ^ J_in * (C_mix * (Cχ / (bχ : ℝ))) * (C_proj * ‖q‖))
        ≤ (u : ℝ) ^ 2 * ((2 : ℝ) ^ J_in * (C_mix * (Cχ / (bχ : ℝ))) * (C_proj * ‖q‖)) :=
          mul_le_mul_of_nonneg_right hcm_n (by positivity)
      _ = (u : ℝ) * (((u : ℝ) / (bχ : ℝ)) * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * ‖q‖) := by ring
      _ ≤ 1 * (((u : ℝ) / (bχ : ℝ)) * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * ‖q‖) :=
          mul_le_mul_of_nonneg_right hu1 (by positivity)
      _ = _ := one_mul _
  have hsupp_g1 (i : Fin n) : tsupport (g1 i) ⊆ closedBall c R :=
    closure_minimal (fun x hx ↦ hχ_supp (subset_tsupport χ fun h0 ↦ hx (by simp [g1, h0]))) isClosed_closedBall
  have hsupp_g2 (i r : Fin n) : tsupport (g2 i r) ⊆ closedBall c R :=
    closure_minimal (fun x hx ↦ hχ_supp (subset_tsupport χ fun h0 ↦ hx (by simp [g2, h0]))) isClosed_closedBall
  have hsupp_g3 (i : Fin n) : tsupport (g3 i) ⊆ closedBall c R := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx; by_contra hout; apply hx
    have hzero : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hout (hχ_supp h)
    have hfd0 : fderiv ℝ χ x = 0 := by rw [hzero.fderiv_eq, fderiv_const]; rfl
    simp [g3, hfd0]
  have hterm_sm (g_fn : X → ℂ) (f_fn : X → ℂ) (hg_s : ContDiffOn ℝ ∞ g_fn Ω)
      (hsg : tsupport g_fn ⊆ closedBall c R) (hf_s : ContDiff ℝ ∞ f_fn) :
      ContDiffAt ℝ ∞ (fun z ↦ g_fn (c + (u : ℝ) • z) * f_fn z) Y := by
    by_cases hit : c + (u : ℝ) • Y ∈ Ω
    · exact ((hg_s.contDiffAt (opΩ.mem_nhds hit)).comp Y
        (contDiffAt_const.add (contDiffAt_id.const_smul (u : ℝ)))).mul hf_s.contDiffAt
    · have hoff : c + (u : ℝ) • Y ∉ tsupport g_fn := fun h ↦ hit (hball (hsg h))
      have hzero := (notMem_tsupport_iff_eventuallyEq.mp hoff).comp_tendsto
        (continuous_const.add (continuous_id.const_smul (u : ℝ))).continuousAt
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hzero] with z hz
      simp [hz]
  have hs1 : ContDiffAt ℝ ∞ (fun z ↦ ∑ i : Fin n, g1 i (c + (u : ℝ) • z) * f1 i z) Y :=
    ContDiffAt.sum fun i _ ↦ hterm_sm (g1 i) (f1 i) (hg1_jet i).smooth (hsupp_g1 i) (hf1_sm i)
  have hs2 : ContDiffAt ℝ ∞ (fun z ↦ ∑ i : Fin n, ∑ r : Fin n, g2 i r (c + (u : ℝ) • z) * f2 i r z) Y :=
    ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun r _ ↦
      hterm_sm (g2 i r) (f2 i r) (hg2_jet i r).smooth (hsupp_g2 i r) (hf2_sm i r)
  have hs3 : ContDiffAt ℝ ∞ (fun z ↦ ∑ i : Fin n, g3 i (c + (u : ℝ) • z) * f1 i z) Y :=
    ContDiffAt.sum fun i _ ↦ hterm_sm (g3 i) (f1 i) (hg3_jet i).smooth (hsupp_g3 i) (hf1_sm i)
  rw [hfull_eq,
    iteratedFDeriv_add_apply ((hs1.add hs2).of_le (by simp)) (hs3.of_le (by simp)),
    iteratedFDeriv_add_apply (hs1.of_le (by simp)) (hs2.of_le (by simp))]
  have hb1_sum : ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ ∑ i : Fin n, g1 i (c + (u : ℝ) • z) * f1 i z) Y‖ ≤
      ((u : ℝ) / (b : ℝ)) * ((n : ℝ) * ((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * C_conn * C_proj)))) *
        ‖q‖ * S_cov := by
    rw [iteratedFDeriv_fun_sum_apply fun i _ ↦
      (hterm_sm (g1 i) (f1 i) (hg1_jet i).smooth (hsupp_g1 i) (hf1_sm i)).of_le (by simp)]
    calc
      ‖Y‖ ^ p * ‖∑ i : Fin n, iteratedFDeriv ℝ l (fun z ↦ g1 i (c + (u : ℝ) • z) * f1 i z) Y‖
        ≤ ∑ i : Fin n, ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ g1 i (c + (u : ℝ) • z) * f1 i z) Y‖ := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ ∑ i : Fin n, (2 : ℝ) ^ l * (((u : ℝ) / (b : ℝ)) * ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * C_conn * C_proj)) * ‖q‖) * S_cov :=
          Finset.sum_le_sum fun i _ ↦ dilated_jet_mul_schwartz_le opΩ c hball u.property hu_bmin
            (hg1_jet i).smooth (hg1_jet i).budget.2.1 (hg1_jet i).budget.2.2 (hsupp_g1 i)
            (f1 i) (hf1_sm i) hl hScov0 (hf1_bd i) Y
      _ = _ := by simp [Finset.sum_const]; ring
  have hb2_sum : ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ ∑ i : Fin n, ∑ r : Fin n, g2 i r (c + (u : ℝ) • z) * f2 i r z) Y‖ ≤
      ((u : ℝ) / (b : ℝ)) * ((n : ℝ) * (n : ℝ) * ((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * Cχ * (C_mix * C_proj)))) *
        ‖q‖ * S_cov := by
    rw [iteratedFDeriv_fun_sum_apply fun i _ ↦
      (ContDiffAt.sum fun r _ ↦ hterm_sm (g2 i r) (f2 i r) (hg2_jet i r).smooth (hsupp_g2 i r) (hf2_sm i r)).of_le (by simp)]
    calc
      ‖Y‖ ^ p * ‖∑ i : Fin n, iteratedFDeriv ℝ l (fun z ↦ ∑ r : Fin n, g2 i r (c + (u : ℝ) • z) * f2 i r z) Y‖
        ≤ ∑ i : Fin n, ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ ∑ r : Fin n, g2 i r (c + (u : ℝ) • z) * f2 i r z) Y‖ := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ ∑ i : Fin n, ∑ r : Fin n, ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ g2 i r (c + (u : ℝ) • z) * f2 i r z) Y‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [iteratedFDeriv_fun_sum_apply fun r _ ↦
            (hterm_sm (g2 i r) (f2 i r) (hg2_jet i r).smooth (hsupp_g2 i r) (hf2_sm i r)).of_le (by simp)]
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ ∑ i : Fin n, ∑ r : Fin n, (2 : ℝ) ^ l * (((u : ℝ) / (b : ℝ)) * ((2 : ℝ) ^ J_in * Cχ * (C_mix * C_proj)) * ‖q‖) * S_cov :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun r _ ↦
            dilated_jet_mul_schwartz_le opΩ c hball u.property hu_bmin
              (hg2_jet i r).smooth (hg2_jet i r).budget.2.1 (hg2_jet i r).budget.2.2 (hsupp_g2 i r)
              (f2 i r) (hf2_sm i r) hl hScov0 (hf2_bd i r) Y
      _ = _ := by simp [Finset.sum_const]; ring
  have hb3_sum : ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ ∑ i : Fin n, g3 i (c + (u : ℝ) • z) * f1 i z) Y‖ ≤
      ((u : ℝ) / (bχ : ℝ)) * ((2 : ℝ) ^ l * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * (n : ℝ)) * ‖q‖ * S_cov := by
    rw [iteratedFDeriv_fun_sum_apply fun i _ ↦
      (hterm_sm (g3 i) (f1 i) (hg3_jet i).smooth (hsupp_g3 i) (hf1_sm i)).of_le (by simp)]
    calc
      ‖Y‖ ^ p * ‖∑ i : Fin n, iteratedFDeriv ℝ l (fun z ↦ g3 i (c + (u : ℝ) • z) * f1 i z) Y‖
        ≤ ∑ i : Fin n, ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l (fun z ↦ g3 i (c + (u : ℝ) • z) * f1 i z) Y‖ := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ ∑ i : Fin n, (2 : ℝ) ^ l * (((u : ℝ) / (bχ : ℝ)) * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * ‖q‖) * S_cov :=
          Finset.sum_le_sum fun i _ ↦ dilated_jet_mul_schwartz_le opΩ c hball u.property hu_bmin
            (hg3_jet i).smooth (hg3_jet i).budget.2.1 (hg3_jet i).budget.2.2 (hsupp_g3 i)
            (f1 i) (hf1_sm i) hl hScov0 (hf1_bd i) Y
      _ = _ := by simp [Finset.sum_const]; ring
  calc
    ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l _ Y + iteratedFDeriv ℝ l _ Y + iteratedFDeriv ℝ l _ Y‖
      ≤ (‖Y‖ ^ p * ‖iteratedFDeriv ℝ l _ Y‖ + ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l _ Y‖) +
          ‖Y‖ ^ p * ‖iteratedFDeriv ℝ l _ Y‖ := by
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
          (pow_nonneg (norm_nonneg _) _)
    _ ≤ _ := by linarith only [hb1_sum, hb2_sum, hb3_sum]

/-! ### Single-Step Delayed Hermite Inverse & Remainder Contraction -/

omit [BoundarylessManifold IM M] [T2Space M] [CompactSpace M] in
/-- **Deliverable 1A (`exists_single_step_hermite_solver`)**:
Fixes pre-state `(grid, C_prof, C_step)` depending ONLY on `(n, floor, cap, B_row, I_row, freq, Bβ,
cG, G₀, Cχ, B_gram, B_comp, B_left, J_in)` (NEVER on `h`, `(r, p)`, or the slot!).
Given ANY gate-invariant `src : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)` satisfying
`RegisteredFineReading (registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) J_in) tests src V`,
constructs `(A, B, a, b, nextBal)` satisfying:
1. Exact general-`k` hom-link identity (`ordinary_double_kernel_strain_error_general`),
2. Compact support `tsupport nextBal ⊆ (fun y ↦ c + u • y)⁻¹' tsupport χ`,
3. `RegisteredProfileCosts J_in deg A B a b (C_prof * ε⁻¹ * V)` for all `deg ≤ J_in`,
4. Contraction `RegisteredFineReading rect_out tests nextBal (C_step * max (u/b) (u/bχ) * ε⁻¹ * V)`
   for EVERY rectangle `rect_out` with `rect_out.sup Prod.fst + 1 ≤ J_in` and `rect_out.sup Prod.snd ≤ J_in`! -/
theorem exists_single_step_hermite_solver
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X)
    (floor cap B_row I_row freq Bβ cG G₀ Cχ B_gram B_comp B_left : ℝ)
    (hfloor : 0 < floor) (hcap : 0 ≤ cap)
    (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hf0 : 0 ≤ freq) (hβ0 : 0 ≤ Bβ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hCχ0 : 0 ≤ Cχ)
    (hBg0 : 0 ≤ B_gram) (hBc0 : 0 ≤ B_comp) (hBl0 : 0 ≤ B_left) :
    let dbl := exists_physical_double_rows_rectangle (n := n) (M := M) (qFrame := qDim) (Vg := Stress0)
      floor cap hfloor hcap
    let grid : ℕ → ℕ → Finset (ℕ × ℕ) := dbl.choose
    ∀ (J_in : ℕ), 1 ≤ J_in →
    ∃ C_prof C_step : ℝ, 0 ≤ C_prof ∧ 0 ≤ C_step ∧
      ∀ {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
        {yc : X} (P : MaterialHaarRoom law body N₁ yc)
        (hmet : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (hstress : N₁.stress = j_st)
        (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
        (t : body (P.sheet j_slot) (P.arity j_slot))
        {ε : ℝ} (hε_pos : 0 < ε) (hε1 : ε ≤ 1)
        (cond : SlotInverseConditioning P j_slot c hc t ε floor cap B_gram B_comp B_left)
        {ord : ℕ} {t_row : ℝ} (hord : J_in + 1 ≤ ord)
        (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
        (b bχ u : Pos) (hfit_b : (b : ℝ) ≤ 2 * t_row) (hb1 : (b : ℝ) ≤ 1)
        (hub : (u : ℝ) ≤ b) (hubχ : (u : ℝ) ≤ bχ) (hu1 : (u : ℝ) ≤ 1)
        {R Δ R₀ R_B F₀ E₀ : ℝ} (hball : closedBall c R ⊆ P.window ∩ chart.target)
        (geoRef : PhysicalSourceRowGeometry j_st σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
          (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim))
          (P.window ∩ chart.target) (closedBall c R) b Δ (J_in + 1) cG G₀ R₀ R_B F₀ E₀)
        (hξ : ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ freq)
        (hβ : ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ)
        (χ : X → ℝ) (hχ_sm : ContDiff ℝ ∞ χ) (hχ_comp : HasCompactSupport χ)
        (hχ_supp : tsupport χ ⊆ closedBall c R)
        (hχ_jet : ForcingJet (J_in + 1) bχ univ univ χ Cχ)
        {κ : Type*} [DecidableEq κ] (l_key : κ) (k_harm : ℤ) (hk_pos : 0 < k_harm)
        (φ : κ → X → ℝ) (wave : κ → ℝ) (center_ph : X)
        (hpulse : (k_harm : ℝ) * (u : ℝ) ^ 2 = 2 * wave l_key)
        (haff : ∀ x ∈ closedBall c R, φ l_key =ᶠ[𝓝 x] fun z ↦
          (P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val) (z - center_ph))
        (src : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) (V : ℝ)
        (hkept : ∀ y, χ (c + (u : ℝ) • y) • src y = src y),
        let field := P.original j_slot
        let pt := (c, field.offset c + P.samplingRadius • t.val)
        let phys := field.angular.physical pt (field.inside c hc t)
        let tests : Fin 2 → (N₁.row c).ker := fun i ↦ ⟨field.angular.left pt i, (phys.2.1 i).1⟩
        let rect_in := registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) J_in
        RegisteredFineReading rect_in tests src V →
        ∃ (A B : SchwartzMap X ℂ) (a b_cov : SchwartzMap X (StrongDual ℝ X))
          (nextBal : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)),
          (tsupport (nextBal : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆ (fun y ↦ c + (u : ℝ) • y) ⁻¹' tsupport χ) ∧
          (∀ y (q : (N₁.row c).ker),
            let x := c + (u : ℝ) • y
            let G_map := F₁ ∘ (chart.symm : X → M)
            let carrier := materialIntegerPhase (Finsupp.single l_key k_harm) φ wave
            let cov := ordinaryReturnCovectors c u (field.angular.right pt) carrier A B a b_cov
            let kv := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
            (homogeneousStress N₁.stress G_map (fun z ↦ χ z • (cov z).1) x kv : ℂ) +
              Complex.I * (homogeneousStress N₁.stress G_map (fun z ↦ χ z • (cov z).2) x kv : ℂ) =
              carrier x * (src y q - nextBal y q)) ∧
          (∀ deg ≤ J_in, RegisteredProfileCosts J_in deg A B a b_cov (C_prof * ε⁻¹ * V)) ∧
          ∀ (rect_out : Finset (ℕ × ℕ)),
            rect_out.sup Prod.fst + 1 ≤ J_in → rect_out.sup Prod.snd ≤ J_in →
            RegisteredFineReading rect_out tests nextBal
              (C_step * max ((u : ℝ) / (b : ℝ)) ((u : ℝ) / (bχ : ℝ)) * ε⁻¹ * V) := by
  classical
  intro dbl grid J_in hJ1
  let C_dbl : ℕ → ℕ → ℝ := dbl.choose_spec.choose
  have hCdbl0 : ∀ k l, 0 ≤ C_dbl k l := dbl.choose_spec.choose_spec.1
  have hdbl_solve := dbl.choose_spec.choose_spec.2
  let met := registeredStressCoordinateMetric n
  have hmet_pos : ∀ v : Stress0, v ≠ 0 → 0 < met v v := registeredStressCoordinateMetric_pos n
  obtain ⟨K_sym, hKsym0, hsym_price⟩ := exists_ordinary_offset_symbols_local_price (M := M)
    j_st J_in B_row I_row freq Bβ cG G₀ hB0 hf0 hβ0 hcG hG₀
  obtain ⟨C_proj, hCp0, hproj_fee⟩ := exists_metricKernelProjection_field_jet_price (n := n)
    (S := Stress0) (W := CriticalEmbedding.E qDim) met hmet_pos I_row B_row J_in
  obtain ⟨M_drift, hMdrift0, hdrift_buy⟩ := exists_physicalHermite_cut_complement_projection_price
    (n := n) (S := Stress0) (Q := CriticalEmbedding.E qDim) met hmet_pos I_row B_row J_in hJ1
  let C_mix : ℝ := ‖contractionKernelCovectorOperator j_st.toLinearMap‖
  have hCmix0 : 0 ≤ C_mix := norm_nonneg _
  let R_conn : ℝ := (2 : ℝ) ^ J_in * G₀ * slowInverseMajorant cG⁻¹ ((2 : ℝ) ^ J_in * G₀ ^ 2) J_in
  have hRconn0 : 0 ≤ R_conn := mul_nonneg (mul_nonneg (by positivity) hG₀)
    (slowInverseMajorant_nonneg (inv_nonneg.mpr hcG.le) (by positivity) _)
  let C_conn : ℝ := ‖integerFeedbackStressRead j_st‖ * ((2 : ℝ) ^ J_in * R_conn * G₀)
  have hCconn0 : 0 ≤ C_conn := by positivity
  let C_act : ℝ := 4 * ((J_in + 2 : ℕ) : ℝ) * (2 * freq * Bβ * C_mix * I_row * B_row) +
    (n : ℝ) * (2 * Bβ * C_mix)
  have hCact0 : 0 ≤ C_act := by positivity
  let box_big : Finset (ℕ × ℕ) := Finset.Iic (J_in + 2, J_in + 1) ∪ Finset.Iic (J_in + 1, J_in + 2)
  let C_dbl_max : ℝ := ∑ z ∈ box_big, C_dbl z.1 z.2
  have hCdbl_max0 : 0 ≤ C_dbl_max := Finset.sum_nonneg fun z _ ↦ hCdbl0 z.1 z.2
  let K_AB : ℝ := C_dbl_max * B_gram * (2 * B_left)
  have hKAB0 : 0 ≤ K_AB := by positivity
  let K_ab : ℝ := (1 / 2 : ℝ) * B_comp * (1 + max 1 (n : ℝ) * C_act * (2 * K_AB))
  have hKab0 : 0 ≤ K_ab := by positivity
  let C_prof : ℝ := ((J_in + 2 : ℕ) : ℝ) * (K_AB + 2 * K_ab)
  have hCprof0 : 0 ≤ C_prof := by positivity
  let C_t1 : ℝ := (2 : ℝ) ^ J_in * Cχ * ((n + 2 : ℕ) : ℝ) * 3 * (2 : ℝ) ^ J_in * K_sym *
    (2 ^ (J_in + 2) * (2 * K_AB))
  let C_t2 : ℝ := 2 * (2 : ℝ) ^ J_in * ((2 : ℝ) ^ J_in * (2 * Bβ * C_mix * Cχ) * C_proj) * K_AB
  let C_t3a : ℝ := 4 * (n : ℝ) * ((2 : ℝ) ^ J_in * Cχ * ((freq * C_mix) *
    ((2 : ℝ) ^ J_in * M_drift * (2 * ((J_in + 1 : ℕ) : ℝ) * K_ab))))
  let C_t3b1 : ℝ := 2 * (n : ℝ) * ((2 : ℝ) ^ J_in *
    ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * C_conn * C_proj)) * K_ab)
  let C_t3b2 : ℝ := 2 * (n : ℝ) * (n : ℝ) * ((2 : ℝ) ^ J_in *
    ((2 : ℝ) ^ J_in * Cχ * (C_mix * C_proj)) * K_ab)
  let C_t3c : ℝ := 2 * ((2 : ℝ) ^ J_in *
    ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * ((n : ℝ) * K_ab))
  let C_step : ℝ := max 1 (n : ℝ) * (C_t1 + C_t2 + C_t3a + C_t3b1 + C_t3b2 + C_t3c)
  refine ⟨C_prof, C_step, hCprof0, by positivity, ?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P hmet hstress j_slot c hc t ε hε_pos hε1 cond ord t_row hord
    paid b bχ u hfit_b hb1 hub hubχ hu1 R Δ R₀ R_B F₀ E₀ hball geoRef hξ hβ χ hχ_sm hχ_comp
    hχ_supp hχ_jet κ _ l_key k_harm hk_pos φ wave center_ph hpulse haff src V hkept
    field pt phys tests rect_in hread
  have hV0 : 0 ≤ V := hread.1
  have hεinv0 : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε_pos.le
  have hεinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε_pos).mpr hε1
  by_cases hR0 : 0 ≤ R
  swap
  · have hχ0 : ∀ x, χ x = 0 := fun x ↦ image_eq_zero_of_notMem_tsupport fun hx ↦ by
      have := mem_closedBall.mp (hχ_supp hx); linarith [dist_nonneg (x := x) (y := c)]
    have hsrc0 : src = 0 := by
      ext y q; have := hkept y; simp [hχ0] at this; exact congrArg (fun L : (N₁.row c).ker →L[ℝ] ℂ ↦ L q) this.symm
    refine ⟨0, 0, 0, 0, 0, by simp [tsupport_zero], ?_, ?_, ?_⟩
    · intro y q
      have h0 : (fun z ↦ χ z • (ordinaryReturnCovectors c u (field.angular.right pt)
          (materialIntegerPhase (Finsupp.single l_key k_harm) φ wave) 0 0 0 0 z).1) = fun _ ↦ 0 := by
        funext z; simp [hχ0]
      have h1 : (fun z ↦ χ z • (ordinaryReturnCovectors c u (field.angular.right pt)
          (materialIntegerPhase (Finsupp.single l_key k_harm) φ wave) 0 0 0 0 z).2) = fun _ ↦ 0 := by
        funext z; simp [hχ0]
      simp [h0, h1, hsrc0]
    · intro deg _
      have hbill0 : 0 ≤ C_prof * ε⁻¹ * V := by positivity
      refine ⟨by simp [hbill0], fun l _ ↦ by simp [hbill0]⟩
    · intro rect_out _ _
      have hval0 : 0 ≤ C_step * max ((u : ℝ) / (b : ℝ)) ((u : ℝ) / (bχ : ℝ)) * ε⁻¹ * V := by
        have : 0 ≤ max ((u : ℝ) / (b : ℝ)) ((u : ℝ) / (bχ : ℝ)) :=
          le_trans (div_nonneg u.property.le b.property.le) (le_max_left _ _)
        positivity
      refine ⟨hval0, fun j ↦ ?_, ?_, ?_⟩ <;>
        · rw [map_zero, map_zero]; positivity
  let Ω := P.window ∩ chart.target
  have opΩ : IsOpen Ω := P.openWindow.inter chart.open_target
  have hΩdom : Ω ⊆ N₁.domain := inter_subset_left.trans P.inDomain
  have hKwin : closedBall c R ⊆ P.window := hball.trans inter_subset_left
  let ξ := field.frequency pt
  let β := field.angular.right pt
  let proj := fun x ↦ metricKernelProjection met (N₁.row x)
  have hproj_eq : ∀ x, metricKernelProjection (N₁.metric x) (N₁.row x) = proj x := fun x ↦ by
    simp only [proj, hmet]
  have hproj_sm : ContDiffOn ℝ ∞ proj Ω :=
    contDiffOn_metricKernelProjection (fun _ ↦ met) N₁.row contDiffOn_const
      (N₁.rowSmooth.mono hΩdom) (fun _ _ ↦ hmet_pos) (fun x hx ↦ N₁.onto x (hΩdom hx))
  have hfinrank_K : Module.finrank ℝ (N₁.row c).ker = n := by
    have h1 := (P.menu c hc).coordinates.toLinearEquiv.finrank_eq
    have h2 : Module.finrank ℝ X = n := finrank_euclideanSpace_fin
    linarith
  obtain ⟨_, hder_w, _⟩ := paid.2 b hfit_b (closedBall c R) hKwin
  have hrow_pos : ∀ i, 1 ≤ i → i ≤ J_in → ∀ z ∈ closedBall c R,
      (b : ℝ) ^ i * ‖iteratedFDeriv ℝ i N₁.row z‖ ≤ B_row := by
    intro i hi1 hiJ z hz
    cases i with
    | zero => omega
    | succ m =>
      have hm : m ≤ ord := by omega
      have hd := hder_w.2 m hm z hz
      rw [norm_iteratedFDeriv_fderiv] at hd
      calc
        (b : ℝ) ^ (m + 1) * ‖iteratedFDeriv ℝ (m + 1) N₁.row z‖
          = (b : ℝ) * ((b : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) N₁.row z‖) := by rw [pow_succ]; ring
        _ ≤ 1 * B_row := mul_le_mul hb1 hd (by positivity) zero_le_one
        _ = B_row := one_mul _
  have hinv_row : ∀ z ∈ closedBall c R, ∃ R_inv : CriticalEmbedding.E qDim →L[ℝ] Stress0,
      (N₁.row z).comp R_inv = ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim) ∧ ‖R_inv‖ ≤ I_row := by
    intro z hz
    refine ⟨metricRowRightInverse met (N₁.row z), ?_, (paid.1 z (hKwin hz)).2.2.1⟩
    ext w; exact (paid.1 z (hKwin hz)).2.1 w
  have hproj_jet : ForcingJet J_in b Ω (closedBall c R) proj C_proj :=
    hproj_fee b Ω (closedBall c R) N₁.row opΩ hball (fun x hx ↦ N₁.onto x (hΩdom hx))
      (N₁.rowSmooth.mono hΩdom) hrow_pos hinv_row
  let g_rows : Fin 2 → SchwartzMap X ℂ := fun i ↦
    SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ (tests i)) src
  obtain ⟨A, B, heqn_AB, hcost_AB⟩ := hdbl_solve P j_slot c hc t hε_pos cond.hsep cond.hgauss g_rows
  have hAB_box : ∀ z ∈ box_big,
      SchwartzMap.seminorm ℂ z.1 z.2 A + SchwartzMap.seminorm ℂ z.1 z.2 B ≤ K_AB * ε⁻¹ * V := by
    intro z hz
    have hgrid_sub : grid z.1 z.2 ⊆ rect_in := by
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact (Finset.subset_biUnion_of_mem (fun p : ℕ × ℕ ↦ grid p.1 p.2) h1).trans
          (Finset.subset_union_left.trans Finset.subset_union_left)
      · exact (Finset.subset_biUnion_of_mem (fun p : ℕ × ℕ ↦ grid p.1 p.2) h2).trans
          (Finset.subset_union_right.trans Finset.subset_union_left)
    have hsum_g : (∑ i : Fin 2, ((grid z.1 z.2).sup (schwartzSeminormFamily ℂ X ℂ)) (g_rows i)) ≤
        2 * B_left * V := by
      calc
        ∑ i : Fin 2, ((grid z.1 z.2).sup (schwartzSeminormFamily ℂ X ℂ)) (g_rows i)
          ≤ ∑ i : Fin 2, ((rect_in.sup (schwartzSeminormFamily ℂ X ℂ)) (g_rows i)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sup_mono hgrid_sub (g_rows i)
        _ ≤ ∑ i : Fin 2, ‖ContinuousLinearMap.apply ℝ ℂ (tests i)‖ * V :=
            Finset.sum_le_sum fun i _ ↦ hread.2.1 i
        _ ≤ ∑ _i : Fin 2, B_left * V := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [opNorm_apply_eq]
            exact mul_le_mul_of_nonneg_right (cond.hleft i) hV0
        _ = 2 * B_left * V := by simp [Fin.sum_univ_two]; ring
    have hCdbl_le : C_dbl z.1 z.2 ≤ C_dbl_max :=
      Finset.single_le_sum (fun p _ ↦ hCdbl0 p.1 p.2) hz
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
    let U_mat := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian pt)) pair.1
    let gap := 2 * (|spectralMinus (gramCross U_mat) (gramDet U_mat)| * ε)
    have hgap_inv : 1 + gap⁻¹ ≤ (1 + (2 * |spectralMinus (gramCross U_mat) (gramDet U_mat)|)⁻¹) * ε⁻¹ := by
      have heq : gap⁻¹ = (2 * |spectralMinus (gramCross U_mat) (gramDet U_mat)|)⁻¹ * ε⁻¹ := by
        dsimp only [gap]; rw [← mul_assoc, mul_inv]
      rw [heq, add_mul, one_mul]
      exact add_le_add hεinv1 le_rfl
    have hfee_le :
        (1 + ordinaryPrimitiveGramPrice 2 U_mat) * (1 + ordinaryPhysicalRowPrice 2 U_mat) ^ 2 * (1 + gap⁻¹) ≤
          B_gram * ε⁻¹ := by
      have h10 : 0 ≤ (1 + ordinaryPrimitiveGramPrice 2 U_mat) * (1 + ordinaryPhysicalRowPrice 2 U_mat) ^ 2 := by
        have : 0 ≤ ordinaryPrimitiveGramPrice 2 U_mat := by unfold ordinaryPrimitiveGramPrice; positivity
        have : 0 ≤ ordinaryPhysicalRowPrice 2 U_mat := by unfold ordinaryPhysicalRowPrice; positivity
        positivity
      calc
        (1 + ordinaryPrimitiveGramPrice 2 U_mat) * (1 + ordinaryPhysicalRowPrice 2 U_mat) ^ 2 * (1 + gap⁻¹)
          ≤ (1 + ordinaryPrimitiveGramPrice 2 U_mat) * (1 + ordinaryPhysicalRowPrice 2 U_mat) ^ 2 *
              ((1 + (2 * |spectralMinus (gramCross U_mat) (gramDet U_mat)|)⁻¹) * ε⁻¹) :=
            mul_le_mul_of_nonneg_left hgap_inv h10
        _ = ((1 + ordinaryPrimitiveGramPrice 2 U_mat) * (1 + ordinaryPhysicalRowPrice 2 U_mat) ^ 2 *
              (1 + (2 * |spectralMinus (gramCross U_mat) (gramDet U_mat)|)⁻¹)) * ε⁻¹ := by ring
        _ ≤ B_gram * ε⁻¹ := mul_le_mul_of_nonneg_right cond.hgram hεinv0
    have hraw := hcost_AB z.1 z.2
    refine hraw.trans ?_
    have hnn1 : 0 ≤ (1 + ordinaryPrimitiveGramPrice 2 U_mat) * (1 + ordinaryPhysicalRowPrice 2 U_mat) ^ 2 * (1 + gap⁻¹) := by
      have : 0 ≤ ordinaryPrimitiveGramPrice 2 U_mat := by unfold ordinaryPrimitiveGramPrice; positivity
      have : 0 ≤ ordinaryPhysicalRowPrice 2 U_mat := by unfold ordinaryPhysicalRowPrice; positivity
      have : 0 ≤ gap⁻¹ := inv_nonneg.mpr (by dsimp only [gap]; positivity)
      positivity
    calc
      C_dbl z.1 z.2 * (1 + ordinaryPrimitiveGramPrice 2 U_mat) * (1 + ordinaryPhysicalRowPrice 2 U_mat) ^ 2 *
          (1 + gap⁻¹) * ∑ i : Fin 2, ((grid z.1 z.2).sup (schwartzSeminormFamily ℂ X ℂ)) (g_rows i)
        = C_dbl z.1 z.2 * ((1 + ordinaryPrimitiveGramPrice 2 U_mat) * (1 + ordinaryPhysicalRowPrice 2 U_mat) ^ 2 *
            (1 + gap⁻¹)) * ∑ i : Fin 2, ((grid z.1 z.2).sup (schwartzSeminormFamily ℂ X ℂ)) (g_rows i) := by ring
      _ ≤ (C_dbl_max * (B_gram * ε⁻¹)) * (2 * B_left * V) :=
          mul_le_mul (mul_le_mul hCdbl_le hfee_le hnn1 hCdbl_max0) hsum_g
            (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _) (by positivity)
      _ = K_AB * ε⁻¹ * V := by dsimp only [K_AB]; ring
  have hA_sup (S_box : Finset (ℕ × ℕ)) (hsub : S_box ⊆ box_big) :
      (S_box.sup (schwartzSeminormFamily ℂ X ℂ)) A ≤ K_AB * ε⁻¹ * V := by
    rw [Seminorm.finset_sup_apply]
    exact Finset.sup_le fun z hz ↦
      (le_add_of_nonneg_right (apply_nonneg (SchwartzMap.seminorm ℂ z.1 z.2) B)).trans (hAB_box z (hsub hz))
  have hB_sup (S_box : Finset (ℕ × ℕ)) (hsub : S_box ⊆ box_big) :
      (S_box.sup (schwartzSeminormFamily ℂ X ℂ)) B ≤ K_AB * ε⁻¹ * V := by
    rw [Seminorm.finset_sup_apply]
    exact Finset.sup_le fun z hz ↦
      (le_add_of_nonneg_left (apply_nonneg (SchwartzMap.seminorm ℂ z.1 z.2) A)).trans (hAB_box z (hsub hz))
  let G_act := P.ordinaryKernelAction j_slot c t 2 A B
  let reCLM : ((N₁.row c).ker →L[ℝ] ℂ) →L[ℝ] StrongDual ℝ (N₁.row c).ker :=
    (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
  let imCLM : ((N₁.row c).ker →L[ℝ] ℂ) →L[ℝ] StrongDual ℝ (N₁.row c).ker :=
    (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
  let er := SchwartzMap.postcompCLM reCLM src - SchwartzMap.postcompCLM reCLM G_act
  let ei := SchwartzMap.postcompCLM imCLM src - SchwartzMap.postcompCLM imCLM G_act
  have hG_at_tests (i : Fin 2) (y : X) : G_act y (tests i) = src y (tests i) := by
    rw [ordinaryKernelAction_at_left_tests P cond.std j_slot c hc t A B y i]
    exact heqn_AB i y
  have her_zero (y : X) (i : Fin 2) : er y (tests i) = 0 := by
    change (src y (tests i)).re - (G_act y (tests i)).re = 0
    rw [hG_at_tests i y, sub_self]
  have hei_zero (y : X) (i : Fin 2) : ei y (tests i) = 0 := by
    change (src y (tests i)).im - (G_act y (tests i)).im = 0
    rw [hG_at_tests i y, sub_self]
  let a : SchwartzMap X (StrongDual ℝ X) := (1 / 2 : ℝ) • SchwartzMap.postcompCLM cond.T_comp ei
  let b_cov : SchwartzMap X (StrongDual ℝ X) := (-(1 / 2 : ℝ)) • SchwartzMap.postcompCLM cond.T_comp er
  let M₀ := mixedStressPencil N₁.stress (N₁.row c) ξ
  have hall_solved (y : X) (q : (N₁.row c).ker) :
      G_act y q + Complex.I * 2 * ((M₀ (a y) q : ℂ) + Complex.I * (M₀ (b_cov y) q : ℂ)) = src y q := by
    have hM_a : M₀ (a y) = (1 / 2 : ℝ) • ei y := by
      change M₀ ((1 / 2 : ℝ) • cond.T_comp (ei y)) = _
      rw [map_smul, (cond.hT_spec (ei y)).mp (hei_zero y)]
    have hM_b : M₀ (b_cov y) = (-(1 / 2 : ℝ)) • er y := by
      change M₀ ((-(1 / 2 : ℝ)) • cond.T_comp (er y)) = _
      rw [map_smul, (cond.hT_spec (er y)).mp (her_zero y)]
    have hMaq : M₀ (a y) q = (1 / 2 : ℝ) * ((src y q).im - (G_act y q).im) := by rw [hM_a]; rfl
    have hMbq : M₀ (b_cov y) q = -(1 / 2 : ℝ) * ((src y q).re - (G_act y q).re) := by rw [hM_b]; rfl
    rw [hMaq, hMbq]
    apply Complex.ext <;> simp <;> ring
  have hre_norm : ‖reCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro L; rw [one_mul]; apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
    intro q; change ‖(L q).re‖ ≤ ‖L‖ * ‖q‖
    rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (L.le_opNorm q)
  have him_norm : ‖imCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro L; rw [one_mul]; apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L)
    intro q; change ‖(L q).im‖ ≤ ‖L‖ * ‖q‖
    rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm _).trans (L.le_opNorm q)
  have hG_sem (z : ℕ × ℕ) (hz : z ∈ Finset.Iic (J_in, J_in + 1)) :
      SchwartzMap.seminorm ℝ z.1 z.2 (SchwartzMap.postcompCLM reCLM G_act) ≤
        max 1 (n : ℝ) * C_act * (2 * K_AB) * ε⁻¹ * V ∧
      SchwartzMap.seminorm ℝ z.1 z.2 (SchwartzMap.postcompCLM imCLM G_act) ≤
        max 1 (n : ℝ) * C_act * (2 * K_AB) * ε⁻¹ * V := by
    have hAB_sum :
        ((Finset.Iic (J_in + 1, J_in + 2)).sup (schwartzSeminormFamily ℂ X ℂ)) A +
        ((Finset.Iic (J_in + 1, J_in + 2)).sup (schwartzSeminormFamily ℂ X ℂ)) B ≤
          2 * K_AB * ε⁻¹ * V := by
      have h1 := hA_sup (Finset.Iic (J_in + 1, J_in + 2)) Finset.subset_union_right
      have h2 := hB_sup (Finset.Iic (J_in + 1, J_in + 2)) Finset.subset_union_right
      linarith
    have hbd_eval := ordinaryKernelAction_seminorm_le P cond.std j_st hstress hmet j_slot c hc t
      hB0 hI0 hf0 hβ0 paid hξ hβ A B J_in
    let bK : OrthonormalBasis (Fin (Module.finrank ℝ (N₁.row c).ker)) ℝ (N₁.row c).ker :=
      stdOrthonormalBasis ℝ (N₁.row c).ker
    have hG_op (y : X) :
        ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (G_act : X → (N₁.row c).ker →L[ℝ] ℂ) y‖ ≤
          max 1 (n : ℝ) * C_act * (2 * K_AB) * ε⁻¹ * V := by
      let attach_K : Fin (Module.finrank ℝ (N₁.row c).ker) → ℂ →L[ℝ] ((N₁.row c).ker →L[ℝ] ℂ) := fun i ↦
        let dual_i : StrongDual ℝ (N₁.row c).ker := InnerProductSpace.toDual ℝ (N₁.row c).ker (bK i)
        { toLinearMap := {
            toFun := fun w ↦ dual_i.smulRight w
            map_add' := fun w₁ w₂ ↦ by ext q; simp [smul_add]
            map_smul' := fun r w ↦ by ext q; simp [Complex.real_smul, smul_eq_mul]; ring }
          cont := by
            apply ContinuousLinearMap.continuous_of_bound _ 1
            intro w; rw [one_mul]; apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w); intro q
            change ‖(inner ℝ (bK i) q) • w‖ ≤ ‖w‖ * ‖q‖
            rw [norm_smul, mul_comm ‖w‖]
            exact mul_le_mul_of_nonneg_right
              ((norm_inner_le_norm (bK i) q).trans (by rw [bK.orthonormal.1 i, one_mul])) (norm_nonneg w) }
      have hG_exp : (G_act : X → (N₁.row c).ker →L[ℝ] ℂ) =
          fun w ↦ ∑ i, attach_K i (G_act w (bK i)) := by
        funext w; ext q
        have hq := (bK.sum_repr' q).symm
        conv_lhs => rw [hq, map_sum]
        simp only [ContinuousLinearMap.sum_apply, attach_K, map_smul]
        refine Finset.sum_congr rfl fun i _ ↦ rfl
      have hG_sm_i (i : Fin (Module.finrank ℝ (N₁.row c).ker)) : ContDiff ℝ ∞ (fun w ↦ G_act w (bK i)) :=
        (ContinuousLinearMap.apply ℝ ℂ (bK i)).contDiff.comp G_act.smooth'
      rw [hG_exp, iteratedFDeriv_fun_sum_apply fun i _ ↦
        ((attach_K i).contDiff.comp (hG_sm_i i)).contDiffAt.of_le (by simp)]
      calc
        ‖y‖ ^ z.1 * ‖∑ i, iteratedFDeriv ℝ z.2 (fun w ↦ attach_K i (G_act w (bK i))) y‖
          ≤ ∑ i, ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (fun w ↦ attach_K i (G_act w (bK i))) y‖ := by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) _)
        _ ≤ ∑ _i : Fin (Module.finrank ℝ (N₁.row c).ker), C_act * (2 * K_AB * ε⁻¹ * V) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hat_n : ‖attach_K i‖ ≤ 1 := by
              apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
              intro w; rw [one_mul]; apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w); intro q
              change ‖(inner ℝ (bK i) q) • w‖ ≤ ‖w‖ * ‖q‖
              rw [norm_smul, mul_comm ‖w‖]
              exact mul_le_mul_of_nonneg_right
                ((norm_inner_le_norm (bK i) q).trans (by rw [bK.orthonormal.1 i, one_mul])) (norm_nonneg w)
            have hc := (attach_K i).norm_iteratedFDeriv_comp_left ((hG_sm_i i).contDiffAt.of_le (by simp))
              (x := y) (n := z.2) le_rfl
            have h1 := hbd_eval (bK i) z hz y
            have hbi_n : ‖(bK i).val‖ = 1 := bK.orthonormal.1 i
            rw [hbi_n, mul_one] at h1
            exact (mul_le_mul_of_nonneg_left (hc.trans (mul_le_of_le_one_left (norm_nonneg _) hat_n))
              (pow_nonneg (norm_nonneg _) _)).trans
              (h1.trans (mul_le_mul_of_nonneg_left hAB_sum hCact0))
        _ = (Module.finrank ℝ (N₁.row c).ker : ℝ) * (C_act * (2 * K_AB * ε⁻¹ * V)) := by simp
        _ ≤ max 1 (n : ℝ) * C_act * (2 * K_AB) * ε⁻¹ * V := by
            rw [hfinrank_K]
            have hle : (n : ℝ) ≤ max 1 (n : ℝ) := le_max_right _ _
            calc
              (n : ℝ) * (C_act * (2 * K_AB * ε⁻¹ * V))
                ≤ max 1 (n : ℝ) * (C_act * (2 * K_AB * ε⁻¹ * V)) :=
                  mul_le_mul_of_nonneg_right hle (by positivity)
              _ = _ := by ring
    constructor <;>
    · apply SchwartzMap.seminorm_le_bound ℝ z.1 z.2 _ (by positivity)
      intro y
      first
      | (have hcomp := reCLM.norm_iteratedFDeriv_comp_left (G_act.smooth'.contDiffAt.of_le (by simp))
            (x := y) (n := z.2) le_rfl
         exact (mul_le_mul_of_nonneg_left (hcomp.trans (mul_le_of_le_one_left (norm_nonneg _) hre_norm))
           (pow_nonneg (norm_nonneg _) _)).trans (hG_op y))
      | (have hcomp := imCLM.norm_iteratedFDeriv_comp_left (G_act.smooth'.contDiffAt.of_le (by simp))
            (x := y) (n := z.2) le_rfl
         exact (mul_le_mul_of_nonneg_left (hcomp.trans (mul_le_of_le_one_left (norm_nonneg _) him_norm))
           (pow_nonneg (norm_nonneg _) _)).trans (hG_op y))
  have hab_box (z : ℕ × ℕ) (hz : z ∈ Finset.Iic (J_in, J_in + 1)) :
      SchwartzMap.seminorm ℝ z.1 z.2 a ≤ K_ab * ε⁻¹ * V ∧
      SchwartzMap.seminorm ℝ z.1 z.2 b_cov ≤ K_ab * ε⁻¹ * V := by
    have hz_in : z ∈ rect_in := Finset.mem_union_right _ hz
    have hsrc_re : SchwartzMap.seminorm ℝ z.1 z.2 (SchwartzMap.postcompCLM reCLM src) ≤ 1 * ε⁻¹ * V := by
      have h1 := (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ X (StrongDual ℝ (N₁.row c).ker))
        (x := SchwartzMap.postcompCLM reCLM src) hz_in).trans hread.2.2.1
      calc
        SchwartzMap.seminorm ℝ z.1 z.2 (SchwartzMap.postcompCLM reCLM src)
          ≤ ‖reCLM‖ * V := h1
        _ ≤ 1 * V := mul_le_mul_of_nonneg_right hre_norm hV0
        _ ≤ 1 * ε⁻¹ * V := by rw [one_mul, one_mul]; exact le_mul_of_one_le_left hV0 hεinv1
    have hsrc_im : SchwartzMap.seminorm ℝ z.1 z.2 (SchwartzMap.postcompCLM imCLM src) ≤ 1 * ε⁻¹ * V := by
      have h1 := (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℝ X (StrongDual ℝ (N₁.row c).ker))
        (x := SchwartzMap.postcompCLM imCLM src) hz_in).trans hread.2.2.2
      calc
        SchwartzMap.seminorm ℝ z.1 z.2 (SchwartzMap.postcompCLM imCLM src)
          ≤ ‖imCLM‖ * V := h1
        _ ≤ 1 * V := mul_le_mul_of_nonneg_right him_norm hV0
        _ ≤ 1 * ε⁻¹ * V := by rw [one_mul, one_mul]; exact le_mul_of_one_le_left hV0 hεinv1
    have her_bd : SchwartzMap.seminorm ℝ z.1 z.2 er ≤
        (1 + max 1 (n : ℝ) * C_act * (2 * K_AB)) * ε⁻¹ * V := by
      have hsub := map_sub_le_add (SchwartzMap.seminorm ℝ z.1 z.2)
        (SchwartzMap.postcompCLM reCLM src) (SchwartzMap.postcompCLM reCLM G_act)
      linarith [hsub, hsrc_re, (hG_sem z hz).1]
    have hei_bd : SchwartzMap.seminorm ℝ z.1 z.2 ei ≤
        (1 + max 1 (n : ℝ) * C_act * (2 * K_AB)) * ε⁻¹ * V := by
      have hsub := map_sub_le_add (SchwartzMap.seminorm ℝ z.1 z.2)
        (SchwartzMap.postcompCLM imCLM src) (SchwartzMap.postcompCLM imCLM G_act)
      linarith [hsub, hsrc_im, (hG_sem z hz).2]
    have hpost (f_s : SchwartzMap X (StrongDual ℝ (N₁.row c).ker)) (c_sc : ℝ) (hc_abs : |c_sc| = 1 / 2)
        (hf_bd : SchwartzMap.seminorm ℝ z.1 z.2 f_s ≤ (1 + max 1 (n : ℝ) * C_act * (2 * K_AB)) * ε⁻¹ * V) :
        SchwartzMap.seminorm ℝ z.1 z.2 (c_sc • SchwartzMap.postcompCLM cond.T_comp f_s) ≤ K_ab * ε⁻¹ * V := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, hc_abs]
      have hT : SchwartzMap.seminorm ℝ z.1 z.2 (SchwartzMap.postcompCLM cond.T_comp f_s) ≤
          B_comp * SchwartzMap.seminorm ℝ z.1 z.2 f_s := by
        apply SchwartzMap.seminorm_le_bound ℝ z.1 z.2 _ (mul_nonneg hBc0 (apply_nonneg _ _))
        intro y
        have hcomp := cond.T_comp.norm_iteratedFDeriv_comp_left (f_s.smooth'.contDiffAt.of_le (by simp))
          (x := y) (n := z.2) le_rfl
        calc
          ‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (SchwartzMap.postcompCLM cond.T_comp f_s : X → StrongDual ℝ X) y‖
            ≤ ‖y‖ ^ z.1 * (‖cond.T_comp‖ * ‖iteratedFDeriv ℝ z.2 (f_s : X → StrongDual ℝ (N₁.row c).ker) y‖) :=
              mul_le_mul_of_nonneg_left hcomp (pow_nonneg (norm_nonneg _) _)
          _ = ‖cond.T_comp‖ * (‖y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (f_s : X → StrongDual ℝ (N₁.row c).ker) y‖) := by ring
          _ ≤ B_comp * SchwartzMap.seminorm ℝ z.1 z.2 f_s :=
              mul_le_mul cond.hT_norm (SchwartzMap.le_seminorm ℝ z.1 z.2 f_s y) (by positivity) hBc0
      calc
        (1 / 2 : ℝ) * SchwartzMap.seminorm ℝ z.1 z.2 (SchwartzMap.postcompCLM cond.T_comp f_s)
          ≤ (1 / 2 : ℝ) * (B_comp * ((1 + max 1 (n : ℝ) * C_act * (2 * K_AB)) * ε⁻¹ * V)) :=
            mul_le_mul_of_nonneg_left (hT.trans (mul_le_mul_of_nonneg_left hf_bd hBc0)) (by norm_num)
        _ = K_ab * ε⁻¹ * V := by dsimp only [K_ab]; ring
    exact ⟨hpost ei (1 / 2) (by norm_num) hei_bd, hpost er (-(1 / 2)) (by norm_num) her_bd⟩
  have ha_sup : ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) a ≤
      K_ab * ε⁻¹ * V := by
    rw [Seminorm.finset_sup_apply]; exact Finset.sup_le fun z hz ↦ (hab_box z hz).1
  have hb_sup : ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) b_cov ≤
      K_ab * ε⁻¹ * V := by
    rw [Seminorm.finset_sup_apply]; exact Finset.sup_le fun z hz ↦ (hab_box z hz).2
  have hprof_out : ∀ deg ≤ J_in, RegisteredProfileCosts J_in deg A B a b_cov (C_prof * ε⁻¹ * V) := by
    intro deg hdeg
    have hrow_l (l : ℕ) (hl : l ≤ J_in + 1) :
        (SchwartzMap.seminorm ℂ deg l A + SchwartzMap.seminorm ℂ deg l B) +
          (SchwartzMap.seminorm ℝ deg l a + SchwartzMap.seminorm ℝ deg l b_cov) ≤
          (K_AB + 2 * K_ab) * ε⁻¹ * V := by
      have hmem_ab : (deg, l) ∈ Finset.Iic (J_in, J_in + 1) := Finset.mem_Iic.mpr ⟨hdeg, hl⟩
      have hmem_big : (deg, l) ∈ box_big :=
        Finset.mem_union_left _ (Finset.mem_Iic.mpr ⟨by omega, hl⟩)
      have h1 := hAB_box (deg, l) hmem_big
      have h2 := hab_box (deg, l) hmem_ab
      linarith
    have h1le : (1 : ℝ) ≤ ((J_in + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ J_in + 2 by omega)
    have hrow_le_bill (l : ℕ) (hl : l ≤ J_in + 1) :
        (SchwartzMap.seminorm ℂ deg l A + SchwartzMap.seminorm ℂ deg l B) +
          (SchwartzMap.seminorm ℝ deg l a + SchwartzMap.seminorm ℝ deg l b_cov) ≤ C_prof * ε⁻¹ * V := by
      refine (hrow_l l hl).trans ?_
      have heq : C_prof * ε⁻¹ * V = ((J_in + 2 : ℕ) : ℝ) * ((K_AB + 2 * K_ab) * ε⁻¹ * V) := by
        dsimp only [C_prof]; ring
      rw [heq]
      exact le_mul_of_one_le_left (by positivity) h1le
    refine ⟨?_, ?_⟩
    · calc
        ∑ l ∈ Finset.range (J_in + 2),
            ((SchwartzMap.seminorm ℂ deg l A + SchwartzMap.seminorm ℂ deg l B) +
             (SchwartzMap.seminorm ℝ deg l a + SchwartzMap.seminorm ℝ deg l b_cov))
          ≤ ∑ _l ∈ Finset.range (J_in + 2), (K_AB + 2 * K_ab) * ε⁻¹ * V :=
            Finset.sum_le_sum fun l hl ↦ hrow_l l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
        _ = C_prof * ε⁻¹ * V := by simp [C_prof]; ring
    · intro l hl
      have hr := hrow_le_bill l hl
      have hA0 := apply_nonneg (SchwartzMap.seminorm ℂ deg l) A
      have hB0' := apply_nonneg (SchwartzMap.seminorm ℂ deg l) B
      have ha0 := apply_nonneg (SchwartzMap.seminorm ℝ deg l) a
      have hb0 := apply_nonneg (SchwartzMap.seminorm ℝ deg l) b_cov
      exact ⟨hr, by linarith, by linarith, by linarith, by linarith⟩
  let evalRem : (N₁.row c).ker → X → ℂ := fun q y ↦
    -P.ordinaryDoubleKernelRemainder j_slot c y t q u A B a b_cov χ
  have hsym_info := hsym_price P j_slot c t hmet hstress hord paid b hfit_b hb1 hball geoRef hξ hβ
  have heval_lin_add (q₁ q₂ : (N₁.row c).ker) (y : X) :
      evalRem (q₁ + q₂) y = evalRem q₁ y + evalRem q₂ y := by
    simp only [evalRem, MaterialHaarRoom.ordinaryDoubleKernelRemainder,
      MaterialHaarRoom.ordinaryOffsetSymbols, MaterialHaarRoom.projectedOrdinarySymbol,
      ordinaryOffsetRemainder, materialFirstDifference, materialSecondDifference,
      Submodule.coe_add, map_add, Complex.ofReal_add, add_sub_add_comm]
    have hfd_add (s : ℝ) :
        fderiv ℝ (P.ordinaryOffsetSymbols j_slot c t (q₁ + q₂) s).1 c y =
          fderiv ℝ (P.ordinaryOffsetSymbols j_slot c t q₁ s).1 c y +
          fderiv ℝ (P.ordinaryOffsetSymbols j_slot c t q₂ s).1 c y := by
      have hsum_fn : (P.ordinaryOffsetSymbols j_slot c t (q₁ + q₂) s).1 =
          fun w ↦ (P.ordinaryOffsetSymbols j_slot c t q₁ s).1 w +
            (P.ordinaryOffsetSymbols j_slot c t q₂ s).1 w := by
        funext w
        simp only [MaterialHaarRoom.ordinaryOffsetSymbols, MaterialHaarRoom.projectedOrdinarySymbol,
          Submodule.coe_add, map_add, Complex.ofReal_add]
        ring
      have hd_of (q' : (N₁.row c).ker) : DifferentiableAt ℝ (P.ordinaryOffsetSymbols j_slot c t q' s).1 c := by
        let L0 := mixedStressCovector N₁.stress ξ (β 0)
        let L1 := mixedStressCovector N₁.stress ξ (β 1)
        have heq : (P.ordinaryOffsetSymbols j_slot c t q' s).1 =
            fun w ↦ (L0 (proj w q'.val) : ℂ) + Complex.I * (s : ℂ) * (L1 (proj w q'.val) : ℂ) := by
          funext w; simp [MaterialHaarRoom.ordinaryOffsetSymbols, MaterialHaarRoom.projectedOrdinarySymbol,
            L0, L1, hproj_eq, field, pt, ξ, β]
        rw [heq]
        have hsm' := (Complex.ofRealCLM.contDiff.comp_contDiffOn
          (L0.contDiff.comp_contDiffOn (hproj_sm.clm_apply contDiffOn_const))).add
          (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
            (L1.contDiff.comp_contDiffOn (hproj_sm.clm_apply contDiffOn_const))))
        exact (hsm'.contDiffAt (opΩ.mem_nhds (hball (mem_closedBall_self hR0)))).differentiableAt (by simp)
      rw [hsum_fn, fderiv_fun_add (hd_of q₁) (hd_of q₂), ContinuousLinearMap.add_apply]
    simp only [hfd_add 1, hfd_add (-1), Complex.real_smul, Finset.sum_add_distrib]
    have hsum1 :
        (∑ i : Fin n,
          ((u : ℂ)⁻¹ * ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q₁.val) : ℂ) +
            (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q₂.val) : ℂ) +
            Complex.I * 1 * ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q₁.val) : ℂ) +
            (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q₂.val) : ℂ)) -
            ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q₁.val) : ℂ) +
            (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q₂.val) : ℂ) +
            Complex.I * 1 * ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q₁.val) : ℂ) +
            (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q₂.val) : ℂ))))) *
          fderiv ℝ (A : X → ℂ) y (axisₛ i)) =
        (∑ i : Fin n,
          ((u : ℂ)⁻¹ * ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q₁.val) : ℂ) +
            Complex.I * 1 * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q₁.val) : ℂ) -
            ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q₁.val) : ℂ) +
            Complex.I * 1 * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q₁.val) : ℂ)))) *
          fderiv ℝ (A : X → ℂ) y (axisₛ i)) +
        (∑ i : Fin n,
          ((u : ℂ)⁻¹ * ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q₂.val) : ℂ) +
            Complex.I * 1 * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q₂.val) : ℂ) -
            ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q₂.val) : ℂ) +
            Complex.I * 1 * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q₂.val) : ℂ)))) *
          fderiv ℝ (A : X → ℂ) y (axisₛ i)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum2 :
        (∑ i : Fin n,
          ((u : ℂ)⁻¹ * ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q₁.val) : ℂ) +
            (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q₂.val) : ℂ) +
            Complex.I * (-1 : ℂ) * ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q₁.val) : ℂ) +
            (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q₂.val) : ℂ)) -
            ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q₁.val) : ℂ) +
            (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q₂.val) : ℂ) +
            Complex.I * (-1 : ℂ) * ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q₁.val) : ℂ) +
            (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q₂.val) : ℂ))))) *
          fderiv ℝ (B : X → ℂ) y (axisₛ i)) =
        (∑ i : Fin n,
          ((u : ℂ)⁻¹ * ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q₁.val) : ℂ) +
            Complex.I * (-1 : ℂ) * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q₁.val) : ℂ) -
            ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q₁.val) : ℂ) +
            Complex.I * (-1 : ℂ) * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q₁.val) : ℂ)))) *
          fderiv ℝ (B : X → ℂ) y (axisₛ i)) +
        (∑ i : Fin n,
          ((u : ℂ)⁻¹ * ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q₂.val) : ℂ) +
            Complex.I * (-1 : ℂ) * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q₂.val) : ℂ) -
            ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q₂.val) : ℂ) +
            Complex.I * (-1 : ℂ) * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q₂.val) : ℂ)))) *
          fderiv ℝ (B : X → ℂ) y (axisₛ i)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp only [field, pt, ξ, β] at hsum1 hsum2 ⊢
    rw [hsum1, hsum2]; ring
  have heval_lin_smul (r : ℝ) (q : (N₁.row c).ker) (y : X) :
      evalRem (r • q) y = (r : ℂ) * evalRem q y := by
    simp only [evalRem, MaterialHaarRoom.ordinaryDoubleKernelRemainder,
      MaterialHaarRoom.ordinaryOffsetSymbols, MaterialHaarRoom.projectedOrdinarySymbol,
      ordinaryOffsetRemainder, materialFirstDifference, materialSecondDifference,
      Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, Complex.ofReal_mul, ← smul_sub]
    have hfd_smul (s : ℝ) :
        fderiv ℝ (P.ordinaryOffsetSymbols j_slot c t (r • q) s).1 c y =
          (r : ℂ) * fderiv ℝ (P.ordinaryOffsetSymbols j_slot c t q s).1 c y := by
      have hsc_fn : (P.ordinaryOffsetSymbols j_slot c t (r • q) s).1 =
          fun w ↦ (r : ℂ) • (P.ordinaryOffsetSymbols j_slot c t q s).1 w := by
        funext w
        simp only [MaterialHaarRoom.ordinaryOffsetSymbols, MaterialHaarRoom.projectedOrdinarySymbol,
          Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, Complex.ofReal_mul, smul_eq_mul]
        ring
      have hd1 : DifferentiableAt ℝ (P.ordinaryOffsetSymbols j_slot c t q s).1 c := by
        let L0 := mixedStressCovector N₁.stress ξ (β 0)
        let L1 := mixedStressCovector N₁.stress ξ (β 1)
        have heq : (P.ordinaryOffsetSymbols j_slot c t q s).1 =
            fun w ↦ (L0 (proj w q.val) : ℂ) + Complex.I * (s : ℂ) * (L1 (proj w q.val) : ℂ) := by
          funext w; simp [MaterialHaarRoom.ordinaryOffsetSymbols, MaterialHaarRoom.projectedOrdinarySymbol,
            L0, L1, hproj_eq, field, pt, ξ, β]
        rw [heq]
        have hsm' := (Complex.ofRealCLM.contDiff.comp_contDiffOn
          (L0.contDiff.comp_contDiffOn (hproj_sm.clm_apply contDiffOn_const))).add
          (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
            (L1.contDiff.comp_contDiffOn (hproj_sm.clm_apply contDiffOn_const))))
        exact (hsm'.contDiffAt (opΩ.mem_nhds (hball (mem_closedBall_self hR0)))).differentiableAt (by simp)
      rw [hsc_fn, fderiv_const_smul hd1, ContinuousLinearMap.smul_apply, smul_eq_mul]
    simp only [hfd_smul 1, hfd_smul (-1), Complex.real_smul]
    have hsum1 :
        (∑ i : Fin n,
          ((u : ℂ)⁻¹ * ((r : ℂ) * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q.val) : ℂ) +
            Complex.I * 1 * ((r : ℂ) * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q.val) : ℂ)) -
            ((r : ℂ) * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q.val) : ℂ) +
            Complex.I * 1 * ((r : ℂ) * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q.val) : ℂ))))) *
          fderiv ℝ (A : X → ℂ) y (axisₛ i)) =
        (r : ℂ) * ∑ i : Fin n,
          ((u : ℂ)⁻¹ * ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q.val) : ℂ) +
            Complex.I * 1 * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q.val) : ℂ) -
            ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q.val) : ℂ) +
            Complex.I * 1 * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q.val) : ℂ)))) *
          fderiv ℝ (A : X → ℂ) y (axisₛ i)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum2 :
        (∑ i : Fin n,
          ((u : ℂ)⁻¹ * ((r : ℂ) * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q.val) : ℂ) +
            Complex.I * (-1 : ℂ) * ((r : ℂ) * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q.val) : ℂ)) -
            ((r : ℂ) * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q.val) : ℂ) +
            Complex.I * (-1 : ℂ) * ((r : ℂ) * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q.val) : ℂ))))) *
          fderiv ℝ (B : X → ℂ) y (axisₛ i)) =
        (r : ℂ) * ∑ i : Fin n,
          ((u : ℂ)⁻¹ * ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q.val) : ℂ) +
            Complex.I * (-1 : ℂ) * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q.val) : ℂ) -
            ((mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 0)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q.val) : ℂ) +
            Complex.I * (-1 : ℂ) * (mixedStressCovector N₁.stress (EuclideanSpace.proj i) (β 1)
              (metricKernelProjection (N₁.metric c) (N₁.row c) q.val) : ℂ)))) *
          fderiv ℝ (B : X → ℂ) y (axisₛ i)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp only [field, pt, ξ, β] at hsum1 hsum2 ⊢
    rw [hsum1, hsum2]; ring
  let S_comp : Set X := (fun y ↦ c + (u : ℝ) • y) ⁻¹' tsupport χ
  have hcompS : IsCompact S_comp := by
    let heq : X ≃ₜ X := (Homeomorph.smulOfNeZero (u : ℝ) u.property.ne').trans (Homeomorph.addLeft c)
    have hpre : S_comp = heq.symm '' tsupport χ := by
      ext y; simp [S_comp, heq, Set.mem_image, Homeomorph.eq_symm_apply]
    rw [hpre]; exact hχ_comp.image heq.symm.continuous
  have heval_zero_off (q : (N₁.row c).ker) (y : X) (hy : c + (u : ℝ) • y ∉ tsupport χ) :
      evalRem q =ᶠ[𝓝 y] 0 := by
    have hcont : ContinuousAt (fun z : X ↦ c + (u : ℝ) • z) y :=
      (continuous_const.add (continuous_id.const_smul (u : ℝ))).continuousAt
    have hχz' : ∀ᶠ z in 𝓝 y, χ (c + (u : ℝ) • z) = 0 ∧ fderiv ℝ χ (c + (u : ℝ) • z) = 0 := by
      have hop : IsOpen (tsupport χ)ᶜ := (isClosed_tsupport χ).isOpen_compl
      filter_upwards [(hop.mem_nhds hy).comp_tendsto hcont] with z hz
      have hloc : χ =ᶠ[𝓝 (c + (u : ℝ) • z)] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
      exact ⟨hloc.eq_of_nhds, by rw [hloc.fderiv_eq, fderiv_const]; rfl⟩
    filter_upwards [hχz'] with z ⟨h0, hd0⟩
    simp [evalRem, MaterialHaarRoom.ordinaryDoubleKernelRemainder, h0, hd0]
  have heval_supp (q : (N₁.row c).ker) : tsupport (evalRem q) ⊆ S_comp := by
    apply closure_minimal _ hcompS.isClosed
    intro y hy; by_contra hout
    exact hy (heval_zero_off q y hout).eq_of_nhds
  have heval_sm (q : (N₁.row c).ker) : ContDiff ℝ ∞ (evalRem q) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : c + (u : ℝ) • y ∈ Ω
    · have haff_y : ContDiffAt ℝ ∞ (fun z : X ↦ c + (u : ℝ) • z) y :=
        contDiffAt_const.add (contDiffAt_id.const_smul (u : ℝ))
      have hχ_y : ContDiffAt ℝ ∞ (fun z ↦ (χ (c + (u : ℝ) • z) : ℂ)) y :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp y (hχ_sm.contDiffAt.comp y haff_y)
      have hdχ_y : ContDiffAt ℝ ∞ (fun z ↦ fderiv ℝ χ (c + (u : ℝ) • z)) y :=
        (hχ_sm.fderiv_right (by simp)).contDiffAt.comp y haff_y
      have hproj_y : ContDiffAt ℝ ∞ (fun z ↦ proj (c + (u : ℝ) • z) q.val) y :=
        ((hproj_sm.contDiffAt (opΩ.mem_nhds hy)).clm_apply contDiffAt_const).comp y haff_y
      have hrem_y (s : ℝ) (hs : |s| ≤ 1) (f : SchwartzMap X ℂ) :
          ContDiffAt ℝ ∞ (fun z ↦ ordinaryOffsetRemainder u 2 c
            (P.ordinaryOffsetSymbols j_slot c t q s).1
            (P.ordinaryOffsetSymbols j_slot c t q s).2.1
            (P.ordinaryOffsetSymbols j_slot c t q s).2.2 f z) y := by
        obtain ⟨hs1, hs2, hs3, _⟩ := hsym_info q s hs
        unfold ordinaryOffsetRemainder materialFirstDifference materialSecondDifference
        have hA' := (hs1.contDiffAt (opΩ.mem_nhds hy)).comp y haff_y
        have hD' (i : Fin n) := ((hs2 i).contDiffAt (opΩ.mem_nhds hy)).comp y haff_y
        have hG' := (hs3.contDiffAt (opΩ.mem_nhds hy)).comp y haff_y
        refine contDiffAt_const.mul ((((contDiffAt_const.mul (((hA'.sub contDiffAt_const).sub
          ((fderiv ℝ _ c).contDiff.contDiffAt.const_smul (u : ℝ))).const_smul _)).mul f.smooth'.contDiffAt).add
          (ContDiffAt.sum fun i _ ↦ (((hD' i).sub contDiffAt_const).const_smul _).mul
            (((f.smooth'.fderiv_right (by simp)).clm_apply contDiff_const).contDiffAt))).add
          (hG'.mul f.smooth'.contDiffAt))
      have hcut_y (s : ℝ) : ContDiffAt ℝ ∞ (fun z ↦
          (mixedStressCovector N₁.stress (fderiv ℝ χ (c + (u : ℝ) • z)) (β 0) (proj (c + (u : ℝ) • z) q.val) : ℂ) +
          Complex.I * (s : ℂ) * (mixedStressCovector N₁.stress (fderiv ℝ χ (c + (u : ℝ) • z)) (β 1) (proj (c + (u : ℝ) • z) q.val) : ℂ)) y := by
        have h1 (i : Fin 2) : ContDiffAt ℝ ∞ (fun z ↦
            (mixedStressCovector N₁.stress (fderiv ℝ χ (c + (u : ℝ) • z)) (β i) (proj (c + (u : ℝ) • z) q.val) : ℂ)) y := by
          have hvec : ContDiffAt ℝ ∞ (fun z ↦ contractionKernelCovectorOperator N₁.stress.toLinearMap (β i) (proj (c + (u : ℝ) • z) q.val)) y :=
            (contractionKernelCovectorOperator N₁.stress.toLinearMap (β i)).contDiff.contDiffAt.comp y hproj_y
          exact Complex.ofRealCLM.contDiff.contDiffAt.comp y (hdχ_y.clm_apply hvec)
        exact (h1 0).add (contDiffAt_const.mul (h1 1))
      have hcomp_y (h_cov : SchwartzMap X (StrongDual ℝ X)) :
          ContDiffAt ℝ ∞ (fun z ↦
            let x := c + (u : ℝ) • z
            let e_h := fun w ↦ (InnerProductSpace.toDual ℝ X).symm (h_cov ((u : ℝ)⁻¹ • (w - c)))
            (χ x : ℂ) * (Complex.I * 2) * (mixedStressCovector N₁.stress ξ (h_cov z) (proj x q.val - q.val) : ℂ) +
              (u : ℂ) ^ 2 * ((χ x : ℂ) * (homogeneousStress N₁.stress (F₁ ∘ (chart.symm : X → M)) e_h x (proj x q.val) : ℂ) +
                (mixedStressCovector N₁.stress (fderiv ℝ χ x) (h_cov z) (proj x q.val) : ℂ))) y := by
        let e_h := fun w : X ↦ (InnerProductSpace.toDual ℝ X).symm (h_cov ((u : ℝ)⁻¹ • (w - c)))
        have he_sm : ContDiff ℝ ∞ e_h :=
          (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
            (h_cov.smooth'.comp ((contDiff_id.sub contDiff_const).const_smul (u : ℝ)⁻¹))
        have hhs : ContDiffOn ℝ ∞ (homogeneousStress N₁.stress (F₁ ∘ (chart.symm : X → M)) e_h) Ω :=
          homogeneousStress_smooth N₁.stress _ e_h opΩ geoRef.smooth geoRef.immersion he_sm.contDiffOn
        have hterm1 : ContDiffAt ℝ ∞ (fun z ↦
            (mixedStressCovector N₁.stress ξ (h_cov z) (proj (c + (u : ℝ) • z) q.val - q.val) : ℂ)) y := by
          have hop := (contractionKernelCovectorOperator N₁.stress.toLinearMap).contDiff.contDiffAt.comp y h_cov.smooth'.contDiffAt
          exact Complex.ofRealCLM.contDiff.contDiffAt.comp y
            (ξ.contDiff.contDiffAt.comp y (hop.clm_apply (hproj_y.sub contDiffAt_const)))
        have hterm2 : ContDiffAt ℝ ∞ (fun z ↦
            (homogeneousStress N₁.stress (F₁ ∘ (chart.symm : X → M)) e_h (c + (u : ℝ) • z) (proj (c + (u : ℝ) • z) q.val) : ℂ)) y :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp y
            (((hhs.contDiffAt (opΩ.mem_nhds hy)).comp y haff_y).clm_apply hproj_y)
        have hterm3 : ContDiffAt ℝ ∞ (fun z ↦
            (mixedStressCovector N₁.stress (fderiv ℝ χ (c + (u : ℝ) • z)) (h_cov z) (proj (c + (u : ℝ) • z) q.val) : ℂ)) y := by
          have hop := (contractionKernelCovectorOperator N₁.stress.toLinearMap).contDiff.contDiffAt.comp y h_cov.smooth'.contDiffAt
          exact Complex.ofRealCLM.contDiff.contDiffAt.comp y (hdχ_y.clm_apply (hop.clm_apply hproj_y))
        exact ((hχ_y.mul contDiffAt_const).mul hterm1).add
          (contDiffAt_const.mul ((hχ_y.mul hterm2).add hterm3))
      have heq_rem : evalRem q = fun z ↦
          -((χ (c + (u : ℝ) • z) : ℂ) * (ordinaryOffsetRemainder u 2 c
              (P.ordinaryOffsetSymbols j_slot c t q 1).1
              (P.ordinaryOffsetSymbols j_slot c t q 1).2.1
              (P.ordinaryOffsetSymbols j_slot c t q 1).2.2 A z +
            ordinaryOffsetRemainder u 2 c
              (P.ordinaryOffsetSymbols j_slot c t q (-1)).1
              (P.ordinaryOffsetSymbols j_slot c t q (-1)).2.1
              (P.ordinaryOffsetSymbols j_slot c t q (-1)).2.2 B z) +
          (u : ℂ) * (A z * ((mixedStressCovector N₁.stress (fderiv ℝ χ (c + (u : ℝ) • z)) (β 0) (proj (c + (u : ℝ) • z) q.val) : ℂ) +
              Complex.I * (1 : ℂ) * (mixedStressCovector N₁.stress (fderiv ℝ χ (c + (u : ℝ) • z)) (β 1) (proj (c + (u : ℝ) • z) q.val) : ℂ)) +
            B z * ((mixedStressCovector N₁.stress (fderiv ℝ χ (c + (u : ℝ) • z)) (β 0) (proj (c + (u : ℝ) • z) q.val) : ℂ) +
              Complex.I * (-1 : ℂ) * (mixedStressCovector N₁.stress (fderiv ℝ χ (c + (u : ℝ) • z)) (β 1) (proj (c + (u : ℝ) • z) q.val) : ℂ))) +
          ((χ (c + (u : ℝ) • z) : ℂ) * (Complex.I * 2) * (mixedStressCovector N₁.stress ξ (a z) (proj (c + (u : ℝ) • z) q.val - q.val) : ℂ) +
              (u : ℂ) ^ 2 * ((χ (c + (u : ℝ) • z) : ℂ) * (homogeneousStress N₁.stress (F₁ ∘ (chart.symm : X → M)) (fun w ↦ (InnerProductSpace.toDual ℝ X).symm (a ((u : ℝ)⁻¹ • (w - c)))) (c + (u : ℝ) • z) (proj (c + (u : ℝ) • z) q.val) : ℂ) +
                (mixedStressCovector N₁.stress (fderiv ℝ χ (c + (u : ℝ) • z)) (a z) (proj (c + (u : ℝ) • z) q.val) : ℂ))) +
          Complex.I * ((χ (c + (u : ℝ) • z) : ℂ) * (Complex.I * 2) * (mixedStressCovector N₁.stress ξ (b_cov z) (proj (c + (u : ℝ) • z) q.val - q.val) : ℂ) +
              (u : ℂ) ^ 2 * ((χ (c + (u : ℝ) • z) : ℂ) * (homogeneousStress N₁.stress (F₁ ∘ (chart.symm : X → M)) (fun w ↦ (InnerProductSpace.toDual ℝ X).symm (b_cov ((u : ℝ)⁻¹ • (w - c)))) (c + (u : ℝ) • z) (proj (c + (u : ℝ) • z) q.val) : ℂ) +
                (mixedStressCovector N₁.stress (fderiv ℝ χ (c + (u : ℝ) • z)) (b_cov z) (proj (c + (u : ℝ) • z) q.val) : ℂ)))) := by
        funext z
        simp only [evalRem, MaterialHaarRoom.ordinaryDoubleKernelRemainder, hproj_eq, field, pt, ξ, β]
        norm_num
      rw [heq_rem]
      exact (((hχ_y.mul ((hrem_y 1 (by norm_num) A).add (hrem_y (-1) (by norm_num) B))).add
        (contDiffAt_const.mul ((A.smooth'.contDiffAt.mul (hcut_y 1)).add (B.smooth'.contDiffAt.mul (hcut_y (-1)))))).add
        (hcomp_y a) |>.add (contDiffAt_const.mul (hcomp_y b_cov))).neg
    · exact contDiffAt_const.congr_of_eventuallyEq (heval_zero_off q y fun h ↦ hy (hball (hχ_supp h)))
  obtain ⟨nextBal, hnextEq, hnextSupp, hnextRead⟩ :=
    schwartz_and_reading_of_kernel_eval evalRem heval_lin_add heval_lin_smul heval_sm hcompS heval_supp
  have hlink : ∀ y (q : (N₁.row c).ker),
      let x := c + (u : ℝ) • y
      let G_map := F₁ ∘ (chart.symm : X → M)
      let carrier := materialIntegerPhase (Finsupp.single l_key k_harm) φ wave
      let cov := ordinaryReturnCovectors c u (field.angular.right pt) carrier A B a b_cov
      let kv := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
      (homogeneousStress N₁.stress G_map (fun z ↦ χ z • (cov z).1) x kv : ℂ) +
        Complex.I * (homogeneousStress N₁.stress G_map (fun z ↦ χ z • (cov z).2) x kv : ℂ) =
        carrier x * (src y q - nextBal y q) := by
    intro y q x G_map carrier cov kv
    by_cases hit : x ∈ tsupport χ
    · have hstr := ordinary_double_kernel_strain_error_general P cond.std j_slot c y hc t q
        u u.property A B a b_cov χ l_key k_harm hk_pos φ wave center_ph hpulse
        (haff x (hχ_supp hit)) (hχ_sm.differentiable (by simp) x)
      rw [hall_solved y q] at hstr
      have hmask : (χ x : ℂ) * src y q = src y q := by
        have h1 := congrArg (fun L : (N₁.row c).ker →L[ℝ] ℂ ↦ L q) (hkept y)
        simpa [Complex.real_smul] using h1
      rw [hnextEq y q]
      dsimp only [evalRem]
      have hmul : carrier x * (χ x : ℂ) * src y q = carrier x * src y q := by
        rw [mul_assoc, hmask]
      rw [hmul] at hstr
      linear_combination hstr
    · have hχz : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hit
      have hsrc0 : src y q = 0 := by
        have h1 := congrArg (fun L : (N₁.row c).ker →L[ℝ] ℂ ↦ L q) (hkept y)
        simp [hχz.eq_of_nhds] at h1
        exact h1.symm
      have hnext0 : nextBal y q = 0 := by
        rw [hnextEq y q]; exact (heval_zero_off q y hit).eq_of_nhds
      have hcov1 : (fun z ↦ χ z • (cov z).1) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hχz] with z hz; simp [hz]
      have hcov2 : (fun z ↦ χ z • (cov z).2) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hχz] with z hz; simp [hz]
      have hh1 : homogeneousStress N₁.stress G_map (fun z ↦ χ z • (cov z).1) x kv = 0 := by
        rw [homogeneousStress_congr_germ N₁.stress G_map hcov1, homogeneousStress_zero]; rfl
      have hh2 : homogeneousStress N₁.stress G_map (fun z ↦ χ z • (cov z).2) x kv = 0 := by
        rw [homogeneousStress_congr_germ N₁.stress G_map hcov2, homogeneousStress_zero]; rfl
      rw [hh1, hh2, hsrc0, hnext0]; simp
  refine ⟨A, B, a, b_cov, nextBal, hnextSupp, hlink, hprof_out, ?_⟩
  intro rect_out hfst hsnd
  let ratio : ℝ := max ((u : ℝ) / (b : ℝ)) ((u : ℝ) / (bχ : ℝ))
  have hrat_b : (u : ℝ) / (b : ℝ) ≤ ratio := le_max_left _ _
  have hrat_χ : (u : ℝ) / (bχ : ℝ) ≤ ratio := le_max_right _ _
  have hrat0 : 0 ≤ ratio := le_trans (div_nonneg u.property.le b.property.le) hrat_b
  let M_eval : ℝ := (C_t1 + C_t2 + C_t3a + C_t3b1 + C_t3b2 + C_t3c) * ratio * ε⁻¹ * V
  have hMeval0 : 0 ≤ M_eval := by positivity
  have hread_fin := hnextRead rect_out tests M_eval hMeval0 (by
    intro q z hz Y
    have hp1 : z.1 + 1 ≤ J_in := (Nat.add_le_add_right (Finset.le_sup (f := Prod.fst) hz) 1).trans hfst
    have hp : z.1 ≤ J_in := by omega
    have hl : z.2 ≤ J_in := (Finset.le_sup (f := Prod.snd) hz).trans hsnd
    have hpow_le : ‖Y‖ ^ z.1 ≤ (1 + ‖Y‖) ^ z.1 :=
      pow_le_pow_left₀ (norm_nonneg Y) (by linarith) z.1
    have h2l : (2 : ℝ) ^ z.2 ≤ (2 : ℝ) ^ J_in := pow_le_pow_right₀ (by norm_num) hl
    have hmax1 : max 1 ((u : ℝ) / (bχ : ℝ)) = 1 :=
      max_eq_left ((div_le_one bχ.property).mpr hubχ)
    have hχ_J : ForcingJet J_in bχ univ univ χ Cχ :=
      ⟨hχ_jet.smooth, hχ_jet.smooth.of_le (by simp), hχ_jet.budget.2.1,
        fun k hk x hx ↦ hχ_jet.budget.2.2 k (hk.trans (Nat.le_succ _)) x hx⟩
    let T1A := fun w ↦ (χ (c + (u : ℝ) • w) : ℂ) * ordinaryOffsetRemainder u 2 c
      (P.ordinaryOffsetSymbols j_slot c t q 1).1
      (P.ordinaryOffsetSymbols j_slot c t q 1).2.1
      (P.ordinaryOffsetSymbols j_slot c t q 1).2.2 A w
    let T1B := fun w ↦ (χ (c + (u : ℝ) • w) : ℂ) * ordinaryOffsetRemainder u 2 c
      (P.ordinaryOffsetSymbols j_slot c t q (-1)).1
      (P.ordinaryOffsetSymbols j_slot c t q (-1)).2.1
      (P.ordinaryOffsetSymbols j_slot c t q (-1)).2.2 B w
    let cutFn := fun (s : ℝ) (x : X) ↦
      (mixedStressCovector j_st (fderiv ℝ χ x) (β 0) (proj x q.val) : ℂ) +
        Complex.I * (s : ℂ) * (mixedStressCovector j_st (fderiv ℝ χ x) (β 1) (proj x q.val) : ℂ)
    let T2A := fun w ↦ (u : ℂ) * (A w * cutFn 1 (c + (u : ℝ) • w))
    let T2B := fun w ↦ (u : ℂ) * (B w * cutFn (-1) (c + (u : ℝ) • w))
    let T3_drift := fun (h_c : SchwartzMap X (StrongDual ℝ X)) (w : X) ↦
      (χ (c + (u : ℝ) • w) : ℂ) * (Complex.I * 2) *
        (mixedStressCovector j_st ξ (h_c w) (proj (c + (u : ℝ) • w) q.val - q.val) : ℂ)
    let T3_rest := fun (h_c : SchwartzMap X (StrongDual ℝ X)) (w : X) ↦
      (u : ℂ) ^ 2 * ((χ (c + (u : ℝ) • w) : ℂ) *
        (homogeneousStress j_st (F₁ ∘ (chart.symm : X → M))
          (fun x ↦ (InnerProductSpace.toDual ℝ X).symm (h_c ((u : ℝ)⁻¹ • (x - c))))
          (c + (u : ℝ) • w) (proj (c + (u : ℝ) • w) q.val) : ℂ) +
        (mixedStressCovector j_st (fderiv ℝ χ (c + (u : ℝ) • w)) (h_c w)
          (proj (c + (u : ℝ) • w) q.val) : ℂ))
    have hsplit : evalRem q = fun w ↦
        -(((T1A w + T1B w) + (T2A w + T2B w)) +
          ((T3_drift a w + T3_rest a w) + (Complex.I * T3_drift b_cov w + Complex.I * T3_rest b_cov w))) := by
      funext w
      simp only [evalRem, MaterialHaarRoom.ordinaryDoubleKernelRemainder, T1A, T1B, T2A, T2B,
        T3_drift, T3_rest, cutFn, hproj_eq, hstress, field, pt, ξ, β]
      norm_num; ring
    have hb_T1 : ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T1A Y‖ + ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T1B Y‖ ≤
        C_t1 * ratio * ε⁻¹ * V * ‖q.val‖ := by
      obtain ⟨hs1p, hs2p, hs3p, hprp⟩ := hsym_info q 1 (by norm_num)
      obtain ⟨hs1n, hs2n, hs3n, hprn⟩ := hsym_info q (-1) (by norm_num)
      have h1 := (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)).trans
        (local_ordinaryOffsetRemainder_cut_bound opΩ c hball u b u.property hub hb1 J_in
          (K_sym * ‖q.val‖) (by positivity) _ _ _ hs1p hs2p hs3p hprp χ bχ Cχ hχ_J hχ_supp A hp hl Y)
      have h2 := (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)).trans
        (local_ordinaryOffsetRemainder_cut_bound opΩ c hball u b u.property hub hb1 J_in
          (K_sym * ‖q.val‖) (by positivity) _ _ _ hs1n hs2n hs3n hprn χ bχ Cχ hχ_J hχ_supp B hp hl Y)
      rw [hmax1, one_pow, one_mul] at h1 h2
      have hrecA : ordinarySchwartzRectangle n J_in A ≤ 2 ^ (J_in + 2) * (K_AB * ε⁻¹ * V) :=
        mul_le_mul_of_nonneg_left (hA_sup (Finset.Iic (J_in + 2, J_in + 1)) Finset.subset_union_left) (by positivity)
      have hrecB : ordinarySchwartzRectangle n J_in B ≤ 2 ^ (J_in + 2) * (K_AB * ε⁻¹ * V) :=
        mul_le_mul_of_nonneg_left (hB_sup (Finset.Iic (J_in + 2, J_in + 1)) Finset.subset_union_left) (by positivity)
      have h1' : ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T1A Y‖ ≤
          (2 : ℝ) ^ J_in * Cχ * (ratio * ((n + 2 : ℕ) : ℝ) * 3 * (2 : ℝ) ^ J_in * (K_sym * ‖q.val‖) *
            (2 ^ (J_in + 2) * (K_AB * ε⁻¹ * V))) :=
        h1.trans (by gcongr)
      have h2' : ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T1B Y‖ ≤
          (2 : ℝ) ^ J_in * Cχ * (ratio * ((n + 2 : ℕ) : ℝ) * 3 * (2 : ℝ) ^ J_in * (K_sym * ‖q.val‖) *
            (2 ^ (J_in + 2) * (K_AB * ε⁻¹ * V))) :=
        h2.trans (by gcongr)
      calc
        ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T1A Y‖ + ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T1B Y‖
          ≤ _ := add_le_add h1' h2'
        _ = C_t1 * ratio * ε⁻¹ * V * ‖q.val‖ := by dsimp only [C_t1]; ring
    have hb_T2 : ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T2A Y‖ + ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T2B Y‖ ≤
        C_t2 * ratio * ε⁻¹ * V * ‖q.val‖ := by
      have h1 := cut_column_eval_bound opΩ c hball j_st proj J_in b bχ u hub hubχ
        hCp0 hCχ0 hβ0 hproj_jet χ hχ_supp hχ_jet β hβ A 1 (by norm_num) q.val hl Y
      have h2 := cut_column_eval_bound opΩ c hball j_st proj J_in b bχ u hub hubχ
        hCp0 hCχ0 hβ0 hproj_jet χ hχ_supp hχ_jet β hβ B (-1) (by norm_num) q.val hl Y
      have hsub_pl : Finset.Iic (z.1, z.2) ⊆ box_big :=
        (Finset.Iic_subset_Iic.mpr ⟨by omega, by omega⟩).trans Finset.subset_union_left
      have hAs := hA_sup (Finset.Iic (z.1, z.2)) hsub_pl
      have hBs := hB_sup (Finset.Iic (z.1, z.2)) hsub_pl
      have h1' : ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T2A Y‖ ≤
          ratio * ((2 : ℝ) ^ J_in * ((2 : ℝ) ^ J_in * (2 * Bβ * C_mix * Cχ) * C_proj)) *
            ‖q.val‖ * (K_AB * ε⁻¹ * V) :=
        h1.trans (by gcongr)
      have h2' : ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T2B Y‖ ≤
          ratio * ((2 : ℝ) ^ J_in * ((2 : ℝ) ^ J_in * (2 * Bβ * C_mix * Cχ) * C_proj)) *
            ‖q.val‖ * (K_AB * ε⁻¹ * V) :=
        h2.trans (by gcongr)
      calc
        ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T2A Y‖ + ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 T2B Y‖
          ≤ _ := add_le_add h1' h2'
        _ = C_t2 * ratio * ε⁻¹ * V * ‖q.val‖ := by dsimp only [C_t2]; ring
    have hb_T3a (h_c : SchwartzMap X (StrongDual ℝ X))
        (h_sup : ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) h_c ≤
          K_ab * ε⁻¹ * V) :
        ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (T3_drift h_c) Y‖ ≤
          (C_t3a / 2) * ratio * ε⁻¹ * V * ‖q.val‖ := by
      have h1 := complement_drift_eval_bound opΩ c hR0 hball j_st met hmet_pos N₁.row
        (N₁.rowSmooth.mono hΩdom) (fun x hx ↦ N₁.onto x (hΩdom hx)) b bχ u hub hubχ
        hCχ0 hf0 hMdrift0 hrow_pos hinv_row hdrift_buy χ hχ_supp hχ_J ξ hξ h_c q hp1 hl Y
      refine h1.trans ?_
      have h2 : ((u : ℝ) / (b : ℝ)) *
          (2 * (n : ℝ) * ((2 : ℝ) ^ J_in * Cχ * ((freq * C_mix) *
            ((2 : ℝ) ^ J_in * M_drift * (2 * ((J_in + 1 : ℕ) : ℝ)))))) * ‖q.val‖ *
          ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) h_c ≤
        ratio * (2 * (n : ℝ) * ((2 : ℝ) ^ J_in * Cχ * ((freq * C_mix) *
            ((2 : ℝ) ^ J_in * M_drift * (2 * ((J_in + 1 : ℕ) : ℝ)))))) * ‖q.val‖ *
          (K_ab * ε⁻¹ * V) := by gcongr
      exact h2.trans_eq (by dsimp only [C_t3a]; ring)
    have hb_T3bc (h_c : SchwartzMap X (StrongDual ℝ X))
        (h_sup : ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) h_c ≤
          K_ab * ε⁻¹ * V) :
        ‖Y‖ ^ z.1 * ‖iteratedFDeriv ℝ z.2 (T3_rest h_c) Y‖ ≤
          ((C_t3b1 + C_t3b2 + C_t3c) / 2) * ratio * ε⁻¹ * V * ‖q.val‖ := by
      have h1 := complement_stress_and_cut_eval_bound opΩ c hball j_st (F₁ ∘ (chart.symm : X → M))
        proj J_in b bχ u hb1 hub hubχ hu1 hCp0 hCχ0 hcG hG₀ geoRef hproj_jet χ hχ_supp hχ_jet
        h_c q.val hp hl Y
      refine h1.trans ?_
      have h2 :
          ((u : ℝ) / (b : ℝ)) *
            ((n : ℝ) * ((2 : ℝ) ^ z.2 * ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * C_conn * C_proj))) +
             (n : ℝ) * (n : ℝ) * ((2 : ℝ) ^ z.2 * ((2 : ℝ) ^ J_in * Cχ * (C_mix * C_proj)))) * ‖q.val‖ *
            ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) h_c +
          ((u : ℝ) / (bχ : ℝ)) *
            ((2 : ℝ) ^ z.2 * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * (n : ℝ)) * ‖q.val‖ *
            ((Finset.Iic (J_in, J_in + 1)).sup (schwartzSeminormFamily ℝ X (StrongDual ℝ X))) h_c ≤
          ratio *
            ((n : ℝ) * ((2 : ℝ) ^ J_in * ((2 : ℝ) ^ J_in * Cχ * ((2 : ℝ) ^ J_in * C_conn * C_proj))) +
             (n : ℝ) * (n : ℝ) * ((2 : ℝ) ^ J_in * ((2 : ℝ) ^ J_in * Cχ * (C_mix * C_proj)))) * ‖q.val‖ *
            (K_ab * ε⁻¹ * V) +
          ratio *
            ((2 : ℝ) ^ J_in * ((2 : ℝ) ^ J_in * (C_mix * Cχ) * C_proj) * (n : ℝ)) * ‖q.val‖ *
            (K_ab * ε⁻¹ * V) := by gcongr
      exact h2.trans_eq (by dsimp only [C_t3b1, C_t3b2, C_t3c]; ring)
    have hsm_piece (g_fn : X → ℂ) (h_in : c + (u : ℝ) • Y ∈ Ω → ContDiffAt ℝ ∞ g_fn Y)
        (h_off : c + (u : ℝ) • Y ∉ tsupport χ → g_fn =ᶠ[𝓝 Y] 0) : ContDiffAt ℝ ∞ g_fn Y := by
      by_cases hy : c + (u : ℝ) • Y ∈ Ω
      · exact h_in hy
      · exact contDiffAt_const.congr_of_eventuallyEq (h_off fun h ↦ hy (hball (hχ_supp h)))
    have hχ0_off (hnot : c + (u : ℝ) • Y ∉ tsupport χ) :
        ∀ᶠ w in 𝓝 Y, χ (c + (u : ℝ) • w) = 0 ∧ fderiv ℝ χ (c + (u : ℝ) • w) = 0 := by
      have hop : IsOpen (tsupport χ)ᶜ := (isClosed_tsupport χ).isOpen_compl
      filter_upwards [(hop.mem_nhds hnot).comp_tendsto
        (continuous_const.add (continuous_id.const_smul (u : ℝ))).continuousAt] with w hw
      have hloc : χ =ᶠ[𝓝 (c + (u : ℝ) • w)] 0 := notMem_tsupport_iff_eventuallyEq.mp hw
      exact ⟨hloc.eq_of_nhds, by rw [hloc.fderiv_eq, fderiv_const]; rfl⟩
    have haff_Y : ContDiffAt ℝ ∞ (fun w : X ↦ c + (u : ℝ) • w) Y :=
      contDiffAt_const.add (contDiffAt_id.const_smul (u : ℝ))
    have hχ_Y : ContDiffAt ℝ ∞ (fun w ↦ (χ (c + (u : ℝ) • w) : ℂ)) Y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp Y (hχ_sm.contDiffAt.comp Y haff_Y)
    have hdχ_Y : ContDiffAt ℝ ∞ (fun w ↦ fderiv ℝ χ (c + (u : ℝ) • w)) Y :=
      (hχ_sm.fderiv_right (by simp)).contDiffAt.comp Y haff_Y
    have hsm_T1 (s : ℝ) (hs : |s| ≤ 1) (f : SchwartzMap X ℂ) :
        ContDiffAt ℝ ∞ (fun w ↦ (χ (c + (u : ℝ) • w) : ℂ) * ordinaryOffsetRemainder u 2 c
          (P.ordinaryOffsetSymbols j_slot c t q s).1
          (P.ordinaryOffsetSymbols j_slot c t q s).2.1
          (P.ordinaryOffsetSymbols j_slot c t q s).2.2 f w) Y :=
      hsm_piece _ (fun hy ↦ by
        obtain ⟨hs1, hs2, hs3, _⟩ := hsym_info q s hs
        unfold ordinaryOffsetRemainder materialFirstDifference materialSecondDifference
        have hA' := (hs1.contDiffAt (opΩ.mem_nhds hy)).comp Y haff_Y
        have hD' (i : Fin n) := ((hs2 i).contDiffAt (opΩ.mem_nhds hy)).comp Y haff_Y
        have hG' := (hs3.contDiffAt (opΩ.mem_nhds hy)).comp Y haff_Y
        exact hχ_Y.mul (contDiffAt_const.mul ((((contDiffAt_const.mul (((hA'.sub contDiffAt_const).sub
          ((fderiv ℝ _ c).contDiff.contDiffAt.const_smul (u : ℝ))).const_smul _)).mul f.smooth'.contDiffAt).add
          (ContDiffAt.sum fun i _ ↦ (((hD' i).sub contDiffAt_const).const_smul _).mul
            (((f.smooth'.fderiv_right (by simp)).clm_apply contDiff_const).contDiffAt))).add
          (hG'.mul f.smooth'.contDiffAt))))
        (fun hnot ↦ by filter_upwards [hχ0_off hnot] with w hw; simp [hw.1])
    have hsm_T2 (s : ℝ) (f : SchwartzMap X ℂ) :
        ContDiffAt ℝ ∞ (fun w ↦ (u : ℂ) * (f w * cutFn s (c + (u : ℝ) • w))) Y :=
      hsm_piece _ (fun hy ↦ by
        have hproj_Y : ContDiffAt ℝ ∞ (fun w ↦ proj (c + (u : ℝ) • w) q.val) Y :=
          ((hproj_sm.contDiffAt (opΩ.mem_nhds hy)).clm_apply contDiffAt_const).comp Y haff_Y
        have h1 (i : Fin 2) : ContDiffAt ℝ ∞ (fun w ↦
            (mixedStressCovector j_st (fderiv ℝ χ (c + (u : ℝ) • w)) (β i) (proj (c + (u : ℝ) • w) q.val) : ℂ)) Y :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp Y
            (hdχ_Y.clm_apply ((contractionKernelCovectorOperator j_st.toLinearMap (β i)).contDiff.contDiffAt.comp Y hproj_Y))
        exact contDiffAt_const.mul (f.smooth'.contDiffAt.mul ((h1 0).add (contDiffAt_const.mul (h1 1)))))
        (fun hnot ↦ by filter_upwards [hχ0_off hnot] with w hw; simp [cutFn, hw.2])
    have hsm_T3d (h_c : SchwartzMap X (StrongDual ℝ X)) : ContDiffAt ℝ ∞ (T3_drift h_c) Y :=
      hsm_piece _ (fun hy ↦ by
        have hproj_Y : ContDiffAt ℝ ∞ (fun w ↦ proj (c + (u : ℝ) • w) q.val) Y :=
          ((hproj_sm.contDiffAt (opΩ.mem_nhds hy)).clm_apply contDiffAt_const).comp Y haff_Y
        have hop := (contractionKernelCovectorOperator j_st.toLinearMap).contDiff.contDiffAt.comp Y h_c.smooth'.contDiffAt
        exact (hχ_Y.mul contDiffAt_const).mul
          (Complex.ofRealCLM.contDiff.contDiffAt.comp Y
            (ξ.contDiff.contDiffAt.comp Y (hop.clm_apply (hproj_Y.sub contDiffAt_const)))))
        (fun hnot ↦ by filter_upwards [hχ0_off hnot] with w hw; simp [T3_drift, hw.1])
    have hsm_T3r (h_c : SchwartzMap X (StrongDual ℝ X)) : ContDiffAt ℝ ∞ (T3_rest h_c) Y :=
      hsm_piece _ (fun hy ↦ by
        have hproj_Y : ContDiffAt ℝ ∞ (fun w ↦ proj (c + (u : ℝ) • w) q.val) Y :=
          ((hproj_sm.contDiffAt (opΩ.mem_nhds hy)).clm_apply contDiffAt_const).comp Y haff_Y
        let e_h := fun w : X ↦ (InnerProductSpace.toDual ℝ X).symm (h_c ((u : ℝ)⁻¹ • (w - c)))
        have he_sm : ContDiff ℝ ∞ e_h :=
          (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
            (h_c.smooth'.comp ((contDiff_id.sub contDiff_const).const_smul (u : ℝ)⁻¹))
        have hhs : ContDiffOn ℝ ∞ (homogeneousStress j_st (F₁ ∘ (chart.symm : X → M)) e_h) Ω :=
          homogeneousStress_smooth j_st _ e_h opΩ geoRef.smooth geoRef.immersion he_sm.contDiffOn
        have hop := (contractionKernelCovectorOperator j_st.toLinearMap).contDiff.contDiffAt.comp Y h_c.smooth'.contDiffAt
        exact contDiffAt_const.mul
          ((hχ_Y.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp Y
            (((hhs.contDiffAt (opΩ.mem_nhds hy)).comp Y haff_Y).clm_apply hproj_Y))).add
          (Complex.ofRealCLM.contDiff.contDiffAt.comp Y (hdχ_Y.clm_apply (hop.clm_apply hproj_Y)))))
        (fun hnot ↦ by filter_upwards [hχ0_off hnot] with w hw; simp [T3_rest, hw.1, hw.2])
    have hs1A := (hsm_T1 1 (by norm_num) A).of_le (by simp)
    have hs1B := (hsm_T1 (-1) (by norm_num) B).of_le (by simp)
    have hs2A := (hsm_T2 1 A).of_le (by simp)
    have hs2B := (hsm_T2 (-1) B).of_le (by simp)
    have hs3da := (hsm_T3d a).of_le (by simp)
    have hs3ra := (hsm_T3r a).of_le (by simp)
    have hs3db := (hsm_T3d b_cov).of_le (by simp)
    have hs3rb := (hsm_T3r b_cov).of_le (by simp)
    have hsI3db : ContDiffAt ℝ (z.2 : ℕ∞ω) (fun w ↦ Complex.I * T3_drift b_cov w) Y :=
      contDiffAt_const.mul hs3db
    have hsI3rb : ContDiffAt ℝ (z.2 : ℕ∞ω) (fun w ↦ Complex.I * T3_rest b_cov w) Y :=
      contDiffAt_const.mul hs3rb
    rw [hsplit, iteratedFDeriv_neg_apply, norm_neg,
      iteratedFDeriv_add_apply ((hs1A.add hs1B).add (hs2A.add hs2B)) ((hs3da.add hs3ra).add (hsI3db.add hsI3rb)),
      iteratedFDeriv_add_apply (hs1A.add hs1B) (hs2A.add hs2B),
      iteratedFDeriv_add_apply hs1A hs1B,
      iteratedFDeriv_add_apply hs2A hs2B,
      iteratedFDeriv_add_apply (hs3da.add hs3ra) (hsI3db.add hsI3rb),
      iteratedFDeriv_add_apply hs3da hs3ra,
      iteratedFDeriv_add_apply hsI3db hsI3rb]
    have hI_d : ‖iteratedFDeriv ℝ z.2 (fun w ↦ Complex.I * T3_drift b_cov w) Y‖ =
        ‖iteratedFDeriv ℝ z.2 (T3_drift b_cov) Y‖ := by
      change ‖iteratedFDeriv ℝ z.2 (fun w ↦ Complex.I • T3_drift b_cov w) Y‖ = _
      rw [iteratedFDeriv_const_smul_apply' hs3db, norm_smul, Complex.norm_I, one_mul]
    have hI_r : ‖iteratedFDeriv ℝ z.2 (fun w ↦ Complex.I * T3_rest b_cov w) Y‖ =
        ‖iteratedFDeriv ℝ z.2 (T3_rest b_cov) Y‖ := by
      change ‖iteratedFDeriv ℝ z.2 (fun w ↦ Complex.I • T3_rest b_cov w) Y‖ = _
      rw [iteratedFDeriv_const_smul_apply' hs3rb, norm_smul, Complex.norm_I, one_mul]
    have htri :
        ‖iteratedFDeriv ℝ z.2 T1A Y + iteratedFDeriv ℝ z.2 T1B Y +
          (iteratedFDeriv ℝ z.2 T2A Y + iteratedFDeriv ℝ z.2 T2B Y) +
          (iteratedFDeriv ℝ z.2 (T3_drift a) Y + iteratedFDeriv ℝ z.2 (T3_rest a) Y +
            (iteratedFDeriv ℝ z.2 (fun w ↦ Complex.I * T3_drift b_cov w) Y +
             iteratedFDeriv ℝ z.2 (fun w ↦ Complex.I * T3_rest b_cov w) Y))‖ ≤
        (‖iteratedFDeriv ℝ z.2 T1A Y‖ + ‖iteratedFDeriv ℝ z.2 T1B Y‖) +
        (‖iteratedFDeriv ℝ z.2 T2A Y‖ + ‖iteratedFDeriv ℝ z.2 T2B Y‖) +
        ‖iteratedFDeriv ℝ z.2 (T3_drift a) Y‖ + ‖iteratedFDeriv ℝ z.2 (T3_rest a) Y‖ +
        ‖iteratedFDeriv ℝ z.2 (T3_drift b_cov) Y‖ + ‖iteratedFDeriv ℝ z.2 (T3_rest b_cov) Y‖ := by
      have h1 := norm_add_le
        (iteratedFDeriv ℝ z.2 T1A Y + iteratedFDeriv ℝ z.2 T1B Y +
          (iteratedFDeriv ℝ z.2 T2A Y + iteratedFDeriv ℝ z.2 T2B Y))
        (iteratedFDeriv ℝ z.2 (T3_drift a) Y + iteratedFDeriv ℝ z.2 (T3_rest a) Y +
          (iteratedFDeriv ℝ z.2 (fun w ↦ Complex.I * T3_drift b_cov w) Y +
           iteratedFDeriv ℝ z.2 (fun w ↦ Complex.I * T3_rest b_cov w) Y))
      have h2 := norm_add_le (iteratedFDeriv ℝ z.2 T1A Y + iteratedFDeriv ℝ z.2 T1B Y)
        (iteratedFDeriv ℝ z.2 T2A Y + iteratedFDeriv ℝ z.2 T2B Y)
      have h3 := norm_add_le (iteratedFDeriv ℝ z.2 T1A Y) (iteratedFDeriv ℝ z.2 T1B Y)
      have h4 := norm_add_le (iteratedFDeriv ℝ z.2 T2A Y) (iteratedFDeriv ℝ z.2 T2B Y)
      have h5 := norm_add_le (iteratedFDeriv ℝ z.2 (T3_drift a) Y + iteratedFDeriv ℝ z.2 (T3_rest a) Y)
        (iteratedFDeriv ℝ z.2 (fun w ↦ Complex.I * T3_drift b_cov w) Y +
         iteratedFDeriv ℝ z.2 (fun w ↦ Complex.I * T3_rest b_cov w) Y)
      have h6 := norm_add_le (iteratedFDeriv ℝ z.2 (T3_drift a) Y) (iteratedFDeriv ℝ z.2 (T3_rest a) Y)
      have h7 := norm_add_le (iteratedFDeriv ℝ z.2 (fun w ↦ Complex.I * T3_drift b_cov w) Y)
        (iteratedFDeriv ℝ z.2 (fun w ↦ Complex.I * T3_rest b_cov w) Y)
      linarith
    have hmul_tri := mul_le_mul_of_nonneg_left htri (pow_nonneg (norm_nonneg Y) z.1)
    have h3da := hb_T3a a ha_sup
    have h3db := hb_T3a b_cov hb_sup
    have h3ra := hb_T3bc a ha_sup
    have h3rb := hb_T3bc b_cov hb_sup
    dsimp only [M_eval]
    linarith)
  rw [hfinrank_K] at hread_fin
  refine hread_fin.increase (le_of_eq ?_)
  dsimp only [M_eval, C_step, ratio]
  ring

/-! ### Deliverable 1B: Seed Construction from Raw Folded Rows & Finite Delayed Hermite Iteration -/

omit [BoundarylessManifold IM M] [T2Space M] [CompactSpace M] in
/-- Constructs `seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)` directly from raw folded source
rows `(R, I)` supported inside `tsupport mask ⊆ O_dom ⊆ closedBall c R_ball ⊆ P.window ∩ chart.target`,
proving:
1. `seed y q = ((R x (proj x q.val) : ℂ) + I * (I x (proj x q.val) : ℂ)) / 2`,
2. `mask (c + u • y) = 0 → seed y = 0`,
3. `RegisteredFineReading rect tests seed (C_seed * M_ext * h^(-2 * η_exp))` whenever
   `∀ y ∈ tsupport mask, dist y c ≤ H * √2 * u * h^(-β_exp)` and `(rect.sup Prod.fst : ℝ) * β_exp ≤ 2 * η_exp`! -/
theorem exists_seed_from_folded_rows
    (B_row I_row H : ℝ) (hB0 : 0 ≤ B_row) (hH1 : 1 ≤ H)
    (rect : Finset (ℕ × ℕ)) :
    let P_ord := rect.sup Prod.fst
    let L_ord := rect.sup Prod.snd
    ∃ C_seed : ℝ, 0 ≤ C_seed ∧
      ∀ {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
        {yc : X} (P : MaterialHaarRoom law body N₁ yc)
        (hmet : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n)
        (c : X) (hc : c ∈ P.window)
        {ord : ℕ} {t_row : ℝ} (hord : L_ord ≤ ord)
        (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
        (b u : Pos) (hfit : (b : ℝ) ≤ 2 * t_row) (hb1 : (b : ℝ) ≤ 1) (hub : (u : ℝ) ≤ b)
        {R_ball : ℝ} (hball : closedBall c R_ball ⊆ P.window ∩ chart.target)
        {O_dom : Set X} (opO : IsOpen O_dom) (hO_sub : O_dom ⊆ P.window ∩ chart.target)
        (mask : X → ℝ) (hmask_supp : tsupport mask ⊆ closedBall c R_ball)
        (hmask_O : tsupport mask ⊆ O_dom)
        (R_row I_row_f : X → StrongDual ℝ Stress0)
        (hRsm : ContDiffOn ℝ ∞ R_row (P.window ∩ chart.target))
        (hIsm : ContDiffOn ℝ ∞ I_row_f (P.window ∩ chart.target))
        (hmaskZero : ∀ x, mask x = 0 → R_row x = 0 ∧ I_row_f x = 0)
        {M_ext : ℝ} (hM0 : 0 ≤ M_ext)
        (hRjet : ForcingJet L_ord u O_dom (tsupport mask) R_row M_ext)
        (hIjet : ForcingJet L_ord u O_dom (tsupport mask) I_row_f M_ext)
        {h β_exp η_exp : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hβ0 : 0 ≤ β_exp)
        (hmoment : ∀ x ∈ tsupport mask, dist x c ≤ H * Real.sqrt 2 * (u : ℝ) * h ^ (-β_exp))
        (hbeta_eta : (P_ord : ℝ) * β_exp ≤ 2 * η_exp)
        (tests : Fin 2 → (N₁.row c).ker),
        ∃ seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ),
          (∀ y (q : (N₁.row c).ker),
            let x := c + (u : ℝ) • y
            let kv := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
            seed y q = ((R_row x kv : ℂ) + Complex.I * (I_row_f x kv : ℂ)) / 2) ∧
          (∀ y, mask (c + (u : ℝ) • y) = 0 → seed y = 0) ∧
          RegisteredFineReading rect tests seed (C_seed * M_ext * h ^ (-(2 : ℝ) * η_exp)) := by
  classical
  intro P_ord L_ord
  let met := registeredStressCoordinateMetric n
  have hmet_pos : ∀ v : Stress0, v ≠ 0 → 0 < met v v := registeredStressCoordinateMetric_pos n
  obtain ⟨C_proj, hCp0, hproj_fee⟩ := exists_metricKernelProjection_field_jet_price (n := n)
    (S := Stress0) (W := CriticalEmbedding.E qDim) met hmet_pos I_row B_row L_ord
  have hH2_1 : 1 ≤ H * Real.sqrt 2 := by
    have hsq : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact one_le_mul_of_one_le_of_one_le hH1 hsq
  let C_seed : ℝ := max 1 (n : ℝ) * ((H * Real.sqrt 2) ^ P_ord * ((2 : ℝ) ^ L_ord * C_proj))
  refine ⟨C_seed, by positivity, ?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P hmet c hc ord t_row hord paid b u hfit hb1 hub
    R_ball hball O_dom opO hO_sub mask hmask_supp hmask_O R_row I_row_f hRsm hIsm hmaskZero
    M_ext hM0 hRjet hIjet h β_exp η_exp hh hh1 hβ0 hmoment hbeta_eta tests
  let Ω := P.window ∩ chart.target
  have opΩ : IsOpen Ω := P.openWindow.inter chart.open_target
  have hΩdom : Ω ⊆ N₁.domain := inter_subset_left.trans P.inDomain
  have hKwin : closedBall c R_ball ⊆ P.window := hball.trans inter_subset_left
  let proj := fun x ↦ metricKernelProjection met (N₁.row x)
  have hproj_eq : ∀ x, metricKernelProjection (N₁.metric x) (N₁.row x) = proj x := fun x ↦ by
    simp only [proj, hmet]
  have hproj_sm : ContDiffOn ℝ ∞ proj Ω :=
    contDiffOn_metricKernelProjection (fun _ ↦ met) N₁.row contDiffOn_const
      (N₁.rowSmooth.mono hΩdom) (fun _ _ ↦ hmet_pos) (fun x hx ↦ N₁.onto x (hΩdom hx))
  have hfinrank_K : Module.finrank ℝ (N₁.row c).ker = n := by
    have h1 := (P.menu c hc).coordinates.toLinearEquiv.finrank_eq
    have h2 : Module.finrank ℝ X = n := finrank_euclideanSpace_fin
    linarith
  obtain ⟨_, hder_w, _⟩ := paid.2 b hfit (closedBall c R_ball) hKwin
  have hrow_pos : ∀ i, 1 ≤ i → i ≤ L_ord → ∀ z ∈ closedBall c R_ball,
      (b : ℝ) ^ i * ‖iteratedFDeriv ℝ i N₁.row z‖ ≤ B_row := by
    intro i hi1 hiL z hz
    cases i with
    | zero => omega
    | succ m =>
      have hm : m ≤ ord := by omega
      have hd := hder_w.2 m hm z hz
      rw [norm_iteratedFDeriv_fderiv] at hd
      calc
        (b : ℝ) ^ (m + 1) * ‖iteratedFDeriv ℝ (m + 1) N₁.row z‖
          = (b : ℝ) * ((b : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) N₁.row z‖) := by rw [pow_succ]; ring
        _ ≤ 1 * B_row := mul_le_mul hb1 hd (by positivity) zero_le_one
        _ = B_row := one_mul _
  have hinv_row : ∀ z ∈ closedBall c R_ball, ∃ R_inv : CriticalEmbedding.E qDim →L[ℝ] Stress0,
      (N₁.row z).comp R_inv = ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim) ∧ ‖R_inv‖ ≤ I_row := by
    intro z hz
    refine ⟨metricRowRightInverse met (N₁.row z), ?_, (paid.1 z (hKwin hz)).2.2.1⟩
    ext w; exact (paid.1 z (hKwin hz)).2.1 w
  have hproj_jet_b : ForcingJet L_ord b Ω (closedBall c R_ball) proj C_proj :=
    hproj_fee b Ω (closedBall c R_ball) N₁.row opΩ hball (fun x hx ↦ N₁.onto x (hΩdom hx))
      (N₁.rowSmooth.mono hΩdom) hrow_pos hinv_row
  have hproj_jet_u : ForcingJet L_ord u O_dom (tsupport mask) proj C_proj := by
    simpa only [max_eq_left ((div_le_one b.property).mpr hub), one_pow, one_mul] using
      hproj_jet_b.change_width (v := u) le_rfl hO_sub hmask_supp
  let evalSeed : (N₁.row c).ker → X → ℂ := fun q y ↦
    let x := c + (u : ℝ) • y
    ((R_row x (proj x q.val) : ℂ) + Complex.I * (I_row_f x (proj x q.val) : ℂ)) / 2
  have hlin_add (q₁ q₂ : (N₁.row c).ker) (y : X) : evalSeed (q₁ + q₂) y = evalSeed q₁ y + evalSeed q₂ y := by
    simp only [evalSeed, Submodule.coe_add, map_add, Complex.ofReal_add]; ring
  have hlin_smul (a : ℝ) (q : (N₁.row c).ker) (y : X) : evalSeed (a • q) y = (a : ℂ) * evalSeed q y := by
    simp only [evalSeed, Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, Complex.ofReal_mul]; ring
  have hzero_off (q : (N₁.row c).ker) (y : X) (hy : c + (u : ℝ) • y ∉ tsupport mask) :
      evalSeed q =ᶠ[𝓝 y] 0 := by
    have hop : IsOpen (tsupport mask)ᶜ := (isClosed_tsupport mask).isOpen_compl
    filter_upwards [(hop.mem_nhds hy).comp_tendsto
      (continuous_const.add (continuous_id.const_smul (u : ℝ))).continuousAt] with z hz
    have hm0 : mask (c + (u : ℝ) • z) = 0 := image_eq_zero_of_notMem_tsupport hz
    obtain ⟨h1, h2⟩ := hmaskZero _ hm0
    simp [evalSeed, h1, h2]
  have hsm_eval (q : (N₁.row c).ker) : ContDiff ℝ ∞ (evalSeed q) := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : c + (u : ℝ) • y ∈ Ω
    · have haff := contDiffAt_const.add (contDiffAt_id.const_smul (u : ℝ)) (x := y)
      have hpr := ((hproj_sm.contDiffAt (opΩ.mem_nhds hy)).clm_apply contDiffAt_const).comp y haff
      have hR' := Complex.ofRealCLM.contDiff.contDiffAt.comp y (((hRsm.contDiffAt (opΩ.mem_nhds hy)).comp y haff).clm_apply hpr)
      have hI' := Complex.ofRealCLM.contDiff.contDiffAt.comp y (((hIsm.contDiffAt (opΩ.mem_nhds hy)).comp y haff).clm_apply hpr)
      exact (hR'.add (contDiffAt_const.mul hI')).div_const 2
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero_off q y fun h ↦ hy (hball (hmask_supp h)))
  let S_comp : Set X := (fun y ↦ c + (u : ℝ) • y) ⁻¹' closedBall c R_ball
  have hcompS : IsCompact S_comp := by
    let heq : X ≃ₜ X := (Homeomorph.smulOfNeZero (u : ℝ) u.property.ne').trans (Homeomorph.addLeft c)
    have hpre : S_comp = heq.symm '' closedBall c R_ball := by
      ext y; simp [S_comp, heq, Set.mem_image, Homeomorph.eq_symm_apply]
    rw [hpre]; exact (isCompact_closedBall c R_ball).image heq.symm.continuous
  have hsupp_eval (q : (N₁.row c).ker) : tsupport (evalSeed q) ⊆ S_comp := by
    apply closure_minimal _ hcompS.isClosed
    intro y hy; by_contra hout
    exact hy (hzero_off q y fun hm ↦ hout (hmask_supp hm)).eq_of_nhds
  obtain ⟨seed, hseedEq, _, hseedRead⟩ :=
    schwartz_and_reading_of_kernel_eval evalSeed hlin_add hlin_smul hsm_eval hcompS hsupp_eval
  have hseedEq' : ∀ y (q : (N₁.row c).ker),
      seed y q = ((R_row (c + (u : ℝ) • y) (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q.val) : ℂ) +
        Complex.I * (I_row_f (c + (u : ℝ) • y) (metricKernelProjection (N₁.metric (c + (u : ℝ) • y)) (N₁.row (c + (u : ℝ) • y)) q.val) : ℂ)) / 2 := by
    intro y q; rw [hseedEq y q]; simp only [evalSeed, hproj_eq]
  have hseedZero : ∀ y, mask (c + (u : ℝ) • y) = 0 → seed y = 0 := by
    intro y hy; ext q; rw [hseedEq y q]
    obtain ⟨h1, h2⟩ := hmaskZero _ hy
    simp [evalSeed, h1, h2]
  let M_eval : ℝ := (H * Real.sqrt 2) ^ P_ord * ((2 : ℝ) ^ L_ord * C_proj) * M_ext * h ^ (-(2 : ℝ) * η_exp)
  have hread := hseedRead rect tests M_eval (by positivity) (by
    intro q z hz Y
    by_cases hit : c + (u : ℝ) • Y ∈ tsupport mask
    · have hY_O : c + (u : ℝ) • Y ∈ O_dom := hmask_O hit
      have hp : z.1 ≤ P_ord := Finset.le_sup (f := Prod.fst) hz
      have hl : z.2 ≤ L_ord := Finset.le_sup (f := Prod.snd) hz
      have hY_norm : ‖Y‖ ≤ H * Real.sqrt 2 * h ^ (-β_exp) := by
        have hm := hmoment (c + (u : ℝ) • Y) hit
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg u.property.le] at hm
        have h1 : (u : ℝ) * ‖Y‖ ≤ (u : ℝ) * (H * Real.sqrt 2 * h ^ (-β_exp)) := by linarith
        exact le_of_mul_le_mul_left h1 u.property
      have hYp : ‖Y‖ ^ z.1 ≤ (H * Real.sqrt 2) ^ P_ord * h ^ (-(2 : ℝ) * η_exp) := by
        calc
          ‖Y‖ ^ z.1 ≤ (H * Real.sqrt 2 * h ^ (-β_exp)) ^ z.1 :=
            pow_le_pow_left₀ (norm_nonneg _) hY_norm z.1
          _ = (H * Real.sqrt 2) ^ z.1 * h ^ (-((z.1 : ℝ) * β_exp)) := by
            rw [mul_pow, ← Real.rpow_mul_natCast hh.le]; congr 2; ring
          _ ≤ (H * Real.sqrt 2) ^ P_ord * h ^ (-(2 : ℝ) * η_exp) := by
            refine mul_le_mul (pow_le_pow_right₀ hH2_1 hp) ?_ (Real.rpow_nonneg hh.le _) (by positivity)
            refine Real.rpow_le_rpow_of_exponent_ge hh hh1 ?_
            have h1 : (z.1 : ℝ) * β_exp ≤ (P_ord : ℝ) * β_exp :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp) hβ0
            linarith
      have hproj_q : ForcingJet L_ord u O_dom (tsupport mask) (fun x ↦ proj x q.val) (C_proj * ‖q.val‖) := by
        have hev := ForcingJet.linear opO hmask_O (ContinuousLinearMap.apply ℝ Stress0 q.val) hproj_jet_u
        refine hev.increase ?_
        have hn : ‖ContinuousLinearMap.apply ℝ Stress0 q.val‖ ≤ ‖q.val‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T ↦
            (T.le_opNorm q.val).trans_eq (mul_comm _ _)
        rw [mul_comm C_proj]; exact mul_le_mul_of_nonneg_right hn hCp0
      have hR_eval := ForcingJet.bilinear opO hmask_O (ContinuousLinearMap.id ℝ (StrongDual ℝ Stress0))
        ContinuousLinearMap.norm_id_le hRjet hproj_q
      have hI_eval := ForcingJet.bilinear opO hmask_O (ContinuousLinearMap.id ℝ (StrongDual ℝ Stress0))
        ContinuousLinearMap.norm_id_le hIjet hproj_q
      let F_x := fun x : X ↦ ((R_row x (proj x q.val) : ℂ) + Complex.I * (I_row_f x (proj x q.val) : ℂ)) / 2
      have hF_jet : ForcingJet L_ord u O_dom (tsupport mask) F_x ((2 : ℝ) ^ L_ord * C_proj * M_ext * ‖q.val‖) := by
        have h1 := (ForcingJet.linear opO hmask_O Complex.ofRealCLM hR_eval).increase
          (mul_le_of_le_one_left (by positivity) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp))
        have h2 := (ForcingJet.linear opO hmask_O (Complex.I • Complex.ofRealCLM) hI_eval).increase
          (mul_le_of_le_one_left (by positivity) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by
            change ‖Complex.I * (t : ℂ)‖ ≤ 1 * ‖t‖
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, one_mul]))
        have hsum := ForcingJet.add opO hmask_O h1 h2
        have hdiv := ForcingJet.linear opO hmask_O (((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ) hsum
        have hdn : ‖(((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ)‖ ≤ 1 / 2 := by
          apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
          intro w; change ‖(((1 / 2 : ℝ) : ℂ)) * w‖ ≤ (1 / 2 : ℝ) * ‖w‖
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        refine ForcingJet.congr opO hmask_O (hdiv.increase ?_) (fun x _ ↦ by simp [F_x, div_eq_inv_mul])
        calc
          ‖(((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ)‖ *
              ((2 : ℝ) ^ L_ord * M_ext * (C_proj * ‖q.val‖) + (2 : ℝ) ^ L_ord * M_ext * (C_proj * ‖q.val‖))
            ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ L_ord * M_ext * (C_proj * ‖q.val‖) + (2 : ℝ) ^ L_ord * M_ext * (C_proj * ‖q.val‖)) :=
              mul_le_mul_of_nonneg_right hdn (by positivity)
          _ = (2 : ℝ) ^ L_ord * C_proj * M_ext * ‖q.val‖ := by ring
      have hev_eq : evalSeed q = fun w ↦ F_x (c + (u : ℝ) • w) := rfl
      rw [hev_eq, local_dilatedJet opO F_x hF_jet.smooth c u u.property.le z.2 Y hY_O]
      have hd_bd := hF_jet.budget.2.2 z.2 hl (c + (u : ℝ) • Y) hit
      calc
        ‖Y‖ ^ z.1 * ((u : ℝ) ^ z.2 * ‖iteratedFDeriv ℝ z.2 F_x (c + (u : ℝ) • Y)‖)
          ≤ ((H * Real.sqrt 2) ^ P_ord * h ^ (-(2 : ℝ) * η_exp)) * ((2 : ℝ) ^ L_ord * C_proj * M_ext * ‖q.val‖) :=
            mul_le_mul hYp hd_bd (by positivity) (by positivity)
        _ = M_eval * ‖q.val‖ := by dsimp only [M_eval]; ring
    · rw [((hzero_off q Y hit).iteratedFDeriv ℝ z.2).eq_of_nhds, norm_iteratedFDeriv_zero_fun, mul_zero]
      positivity)
  rw [hfinrank_K] at hread
  refine ⟨seed, hseedEq', hseedZero, hread.increase (le_of_eq ?_)⟩
  dsimp only [M_eval, C_seed]; ring

omit [BoundarylessManifold IM M] [T2Space M] [CompactSpace M] in
/-- **Deliverable 1C (`exists_finite_delayed_hermite_iteration`)**:
Assembles the complete finite delayed Hermite iteration `(seed, inc, balance, A, B, a_cov, b_cov)`
across ALL `m : Fin (depth + 1)` directly from `exists_single_step_hermite_solver` +
`exists_seed_from_folded_rows` using single-step injection `inc := fun k ↦ if k = 0 then seed else 0`:
- `B_tail₁ = 0` and `B_tail₂ = 0` (since `2 ≤ depth`!),
- ALL delayed-Hermite hypotheses (`hseedSum`, `hbal0`, `hseedEq`, `hprefZero`, `hbalOut`, `hlink`,
  `hinject`, `hvisit`, `hprof`, `htail₁`, `htail₂`) are PROVED,
- ALL constants `(cost_d, feed_d, C_prof_max)` are strictly **pre-state**! -/
theorem exists_finite_delayed_hermite_iteration
    (j_st : Stress0 ≃ₗ[ℝ] SymmetricSquare X)
    (stage depth G_ord : ℕ) (hdepth : 2 ≤ depth) (hG1 : 1 ≤ G_ord)
    (floor cap B_row I_row freq Bβ cG G₀ Cχ B_gram B_comp B_left H C_ratio : ℝ)
    (hfloor : 0 < floor) (hcap : 0 ≤ cap)
    (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hf0 : 0 ≤ freq) (hβ0 : 0 ≤ Bβ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hCχ0 : 0 ≤ Cχ)
    (hBg0 : 0 ≤ B_gram) (hBc0 : 0 ≤ B_comp) (hBl0 : 0 ≤ B_left)
    (hH1 : 1 ≤ H) (hCrat0 : 0 ≤ C_ratio) :
    let dbl := exists_physical_double_rows_rectangle (n := n) (M := M) (qFrame := qDim) (Vg := Stress0)
      floor cap hfloor hcap
    let grid : ℕ → ℕ → Finset (ℕ × ℕ) := dbl.choose
    let hgrade := fun m : ℕ ↦ registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) 7 G_ord (depth + 1 - m)
    let rect := registeredPrimaryRectangles grid 7 G_ord (depth + 1)
    ∃ (cost_d feed_d : Fin (depth + 1) → ℝ) (C_prof_max : ℝ),
      (∀ m, 0 ≤ cost_d m) ∧ (∀ m, 0 ≤ feed_d m) ∧ 0 ≤ C_prof_max ∧
      ∀ (par : PhysicalFeedbackParameters n stage)
        {Host : Type*} {law : Host → ∀ i, MeasureTheory.Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {chart : OpenPartialHomeomorph M X} {σ₁ : ℝ} {N₁ : NormalMeanChart Stress0 qDim F₁ chart σ₁}
        {yc : X} (P : MaterialHaarRoom law body N₁ yc)
        (hmet : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (hstress : N₁.stress = j_st)
        (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
        (t : body (P.sheet j_slot) (P.arity j_slot))
        {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
        (cond : SlotInverseConditioning P j_slot c hc t (h ^ par.η) floor cap B_gram B_comp B_left)
        {ord : ℕ} {t_row : ℝ} (hord : hgrade 0 + 1 ≤ ord)
        (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
        (b bχ u : Pos) (hfit_b : (b : ℝ) ≤ 2 * t_row) (hb1 : (b : ℝ) ≤ 1)
        (hub : (u : ℝ) ≤ b) (hubχ : (u : ℝ) ≤ bχ) (hu1 : (u : ℝ) ≤ 1)
        (hrat_b : (u : ℝ) / (b : ℝ) ≤ C_ratio * h ^ (7 * (blockExponent stage / 5120)))
        (hrat_χ : (u : ℝ) / (bχ : ℝ) ≤ C_ratio * h ^ (7 * (blockExponent stage / 5120)))
        {R_ball Δ R₀ R_B F₀ E₀ : ℝ} (hball : closedBall c R_ball ⊆ P.window ∩ chart.target)
        (geoRef : PhysicalSourceRowGeometry j_st σ₁ (F₁ ∘ (chart.symm : X → M)) N₁.frame
          (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim))
          (P.window ∩ chart.target) (closedBall c R_ball) b Δ (hgrade 0 + 1) cG G₀ R₀ R_B F₀ E₀)
        (hξ : ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ freq)
        (hβ : ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ)
        (gate : ℕ → X → ℝ)
        (hgateReg : ∀ m, ContDiff ℝ ∞ (gate m))
        (hgateComp : ∀ m, HasCompactSupport (gate m))
        (hgateSupp : ∀ m, tsupport (gate m) ⊆ closedBall c R_ball)
        (hgateNested : ∀ m, ∀ x ∈ tsupport (gate m), gate (m + 1) x = 1)
        (hgateJet : ∀ m : Fin (depth + 1), ForcingJet (hgrade m.val + 1) bχ univ univ (gate m.val) Cχ)
        {O_dom : Set X} (opO : IsOpen O_dom) (hO_sub : O_dom ⊆ P.window ∩ chart.target)
        (mask : X → ℝ) (hmask_supp : tsupport mask ⊆ closedBall c R_ball)
        (hmask_O : tsupport mask ⊆ O_dom)
        (hgateFlat : ∀ m, ∀ x ∈ tsupport mask, gate m x = 1)
        (R_row I_row_f : X → StrongDual ℝ Stress0)
        (hRsm : ContDiffOn ℝ ∞ R_row (P.window ∩ chart.target))
        (hIsm : ContDiffOn ℝ ∞ I_row_f (P.window ∩ chart.target))
        (hmaskZero : ∀ x, mask x = 0 → R_row x = 0 ∧ I_row_f x = 0)
        {M_ext : ℝ} (hM0 : 0 ≤ M_ext)
        (hRjet : ForcingJet ((rect ⟨2, by omega⟩).sup Prod.snd) u O_dom (tsupport mask) R_row M_ext)
        (hIjet : ForcingJet ((rect ⟨2, by omega⟩).sup Prod.snd) u O_dom (tsupport mask) I_row_f M_ext)
        (hmoment : ∀ x ∈ tsupport mask, dist x c ≤ H * Real.sqrt 2 * (u : ℝ) * h ^ (-par.β))
        (hbeta_eta : (((rect ⟨2, by omega⟩).sup Prod.fst : ℕ) : ℝ) * par.β ≤ 2 * par.η)
        {κ : Type*} [DecidableEq κ] (l_key : κ) (k_harm : ℤ) (hk_pos : 0 < k_harm)
        (φ : κ → X → ℝ) (wave : κ → ℝ) (center_ph : X)
        (hpulse : (k_harm : ℝ) * (u : ℝ) ^ 2 = 2 * wave l_key)
        (haff : ∀ x ∈ closedBall c R_ball, φ l_key =ᶠ[𝓝 x] fun z ↦
          (P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val) (z - center_ph)),
        let field := P.original j_slot
        let pt := (c, field.offset c + P.samplingRadius • t.val)
        let phys := field.angular.physical pt (field.inside c hc t)
        let tests : Fin 2 → (N₁.row c).ker := fun i ↦ ⟨field.angular.left pt i, (phys.2.1 i).1⟩
        let G_map := F₁ ∘ (chart.symm : X → M)
        let carrier := materialIntegerPhase (Finsupp.single l_key k_harm) φ wave
        let proj := fun y ↦ metricKernelProjection (N₁.metric y) (N₁.row y)
        let feed_M := fun m : Fin (depth + 1) ↦ feed_d m * M_ext
        let unit_M := registeredTerminalDrive cost_d feed_M
        ∃ (seed : SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
          (inc : ℕ → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
          (balance : Fin (depth + 1 + 1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ))
          (A B : Fin (depth + 1) → SchwartzMap X ℂ)
          (a_cov b_cov : Fin (depth + 1) → SchwartzMap X (StrongDual ℝ X)),
          let pref := fun m : Fin (depth + 1 + 1) ↦ registeredDelayedPrefix inc m.val
          seed = ∑ m ∈ Finset.range (depth + 1), inc m ∧
          balance 0 = 0 ∧
          inc (depth - 1) = 0 ∧
          inc depth = 0 ∧
          (∀ y (q : (N₁.row c).ker), seed y q =
            ((R_row (c + (u : ℝ) • y) (proj (c + (u : ℝ) • y) q.val) : ℂ) +
              Complex.I * (I_row_f (c + (u : ℝ) • y) (proj (c + (u : ℝ) • y) q.val) : ℂ)) / 2) ∧
          (∀ y, mask (c + (u : ℝ) • y) = 0 → ∀ m : Fin (depth + 1 + 1), pref m y = 0) ∧
          (∀ m : Fin (depth + 1),
            tsupport (balance m.succ : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆
              (fun y ↦ c + (u : ℝ) • y) ⁻¹' tsupport (gate m.val)) ∧
          (∀ m : Fin (depth + 1), ∀ y (q : (N₁.row c).ker),
            let x := c + (u : ℝ) • y
            let cov := ordinaryReturnCovectors c u (field.angular.right pt) carrier (A m) (B m) (a_cov m) (b_cov m)
            let kv := proj x q.val
            (homogeneousStress N₁.stress G_map (fun z ↦ gate m.val z • (cov z).1) x kv : ℂ) +
              Complex.I * (homogeneousStress N₁.stress G_map (fun z ↦ gate m.val z • (cov z).2) x kv : ℂ) =
              carrier x * (balance m.castSucc y q + (pref m.succ y q - pref m.castSucc y q) - balance m.succ y q)) ∧
          (∀ m : Fin (depth + 1),
            RegisteredFineReading (rect m.castSucc) tests (pref m.succ - pref m.castSucc)
              (feed_M m * h ^ (registeredTerminalDriveExponent par m.val))) ∧
          (∀ m : Fin (depth + 1), ∀ value : ℝ,
            RegisteredFineReading (rect m.castSucc) tests (balance m.castSucc + (pref m.succ - pref m.castSucc)) value →
            RegisteredFineReading (rect m.succ) tests (balance m.succ)
              (cost_d m * h ^ (-par.η) * h ^ (7 * (blockExponent stage / 5120)) * value)) ∧
          (∀ m : Fin (depth + 1), ∀ deg ≤ hgrade m.val,
            RegisteredProfileCosts (hgrade m.val) deg (A m) (B m) (a_cov m) (b_cov m)
              (C_prof_max * (unit_M m.val + feed_M m) * h ^ (-(3 : ℝ) * par.η))) := by
  classical
  intro dbl grid hgrade rect
  obtain ⟨_, hcap_ord, hstep_ord⟩ :=
    registered_primary_orders grid (registeredPrimarySectionSlots grid) 7 G_ord (depth + 1)
  have hge_G (s : ℕ) (hs : s ≤ depth + 1) : G_ord ≤ hgrade s := by
    have hmono : Monotone (registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) 7 G_ord) := by
      refine monotone_nat_of_le_succ fun k ↦ ?_
      have hst := (registered_primary_orders grid (registeredPrimarySectionSlots grid) 7 G_ord (k + 1)).2.2 0 (Nat.succ_pos k)
      have h1 : registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) 7 G_ord k + 1 ≤
          registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) 7 G_ord (k + 1) := by
        simpa using hst.2.2.2
      omega
    have h0 := hmono (Nat.zero_le (depth + 1 - s))
    simpa [hgrade, registeredPrimaryOrder] using h0
  have hgrade_ge1 (m : Fin (depth + 1)) : 1 ≤ hgrade m.val := hG1.trans (hge_G m.val (by omega))
  have hstep_all := exists_single_step_hermite_solver (M := M) j_st floor cap B_row I_row freq Bβ
    cG G₀ Cχ B_gram B_comp B_left hfloor hcap hB0 hI0 hf0 hβ0 hcG hG₀ hCχ0 hBg0 hBc0 hBl0
  choose C_prof_fn C_step_fn hCp_nn hCs_nn hsolve_step using fun m : Fin (depth + 1) ↦
    hstep_all (hgrade m.val) (hgrade_ge1 m)
  obtain ⟨C_seed, hCseed0, hseed_make⟩ := exists_seed_from_folded_rows (M := M)
    B_row I_row H hB0 hH1 (rect ⟨2, by omega⟩)
  let cost_d : Fin (depth + 1) → ℝ := fun m ↦ C_step_fn m * C_ratio
  let feed_d : Fin (depth + 1) → ℝ := fun m ↦ if m.val = 2 then C_seed else 0
  let C_prof_max : ℝ := ∑ m : Fin (depth + 1), C_prof_fn m
  have hnc : ∀ m, 0 ≤ cost_d m := fun m ↦ mul_nonneg (hCs_nn m) hCrat0
  have hnf : ∀ m, 0 ≤ feed_d m := fun m ↦ by dsimp only [feed_d]; split_ifs <;> [exact hCseed0; exact le_rfl]
  have hCpmax0 : 0 ≤ C_prof_max := Finset.sum_nonneg fun m _ ↦ hCp_nn m
  refine ⟨cost_d, feed_d, C_prof_max, hnc, hnf, hCpmax0, ?_⟩
  intro par Host law body F₁ chart σ₁ N₁ yc P hmet hstress j_slot c hc t h hh hh1 cond ord t_row hord
    paid b bχ u hfit_b hb1 hub hubχ hu1 hrat_b hrat_χ R_ball Δ R₀ R_B F₀ E₀ hball geoRef hξ hβ
    gate hgateReg hgateComp hgateSupp hgateNested hgateJet O_dom opO hO_sub mask hmask_supp hmask_O
    hgateFlat R_row I_row_f hRsm hIsm hmaskZero M_ext hM0 hRjet hIjet hmoment hbeta_eta
    κ _ l_key k_harm hk_pos φ wave center_ph hpulse haff
    field pt phys tests G_map carrier proj feed_M unit_M
  have hL2_ord : (rect ⟨2, by omega⟩).sup Prod.snd ≤ ord := by
    have hst1 := hstep_ord 1 (by omega)
    have hreq2 : rect ⟨2, by omega⟩ =
        registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) (hgrade 2) := by
      dsimp only [rect, registeredPrimaryRectangles, hgrade]; congr 2
    rw [hreq2]
    exact (hst1.2.1.trans (hcap_ord 1)).trans (Nat.le_of_succ_le hord)
  obtain ⟨seed, hseedEq, hseedZero, hseedRead⟩ := hseed_make P hmet c hc hL2_ord paid b u hfit_b hb1 hub
    hball opO hO_sub mask hmask_supp hmask_O R_row I_row_f hRsm hIsm hmaskZero hM0 hRjet hIjet
    hh hh1 par.beta_pos.le hmoment hbeta_eta tests
  let inc : ℕ → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ) := fun k ↦ if k = 0 then seed else 0
  have hseedSum : seed = ∑ m ∈ Finset.range (depth + 1), inc m := by
    have h0 : 0 ∈ Finset.range (depth + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    rw [Finset.sum_eq_single 0]
    · simp [inc]
    · intro k _ hk; simp [inc, hk]
    · intro h0'; exact absurd h0 h0'
  have hinc_tail1 : inc (depth - 1) = 0 := by simp [inc, show depth - 1 ≠ 0 by omega]
  have hinc_tail2 : inc depth = 0 := by simp [inc, show depth ≠ 0 by omega]
  let pref : Fin (depth + 1 + 1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ) :=
    fun m ↦ registeredDelayedPrefix inc m.val
  have hdelta_eq (m : Fin (depth + 1)) : pref m.succ - pref m.castSucc = if m.val = 2 then seed else 0 := by
    change registeredDelayedPrefix inc (m.val + 1) - registeredDelayedPrefix inc m.val = _
    rw [registered_delayed_prefix_step inc m.val]
    by_cases hm : m.val = 2
    · rw [if_pos (by omega), if_pos hm]; simp [inc, hm]
    · by_cases h2 : 2 ≤ m.val
      · rw [if_pos h2, if_neg hm]; simp [inc, show m.val - 2 ≠ 0 by omega]
      · rw [if_neg h2, if_neg hm]
  have hprefZero : ∀ y, mask (c + (u : ℝ) • y) = 0 → ∀ m : Fin (depth + 1 + 1), pref m y = 0 := by
    intro y hy m
    change (∑ k ∈ Finset.range (m.val - 2), inc k) y = 0
    rw [SchwartzMap.sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    dsimp only [inc]; split_ifs
    · exact hseedZero y hy
    · rfl
  have hinject : ∀ m : Fin (depth + 1),
      RegisteredFineReading (rect m.castSucc) tests (pref m.succ - pref m.castSucc)
        (feed_M m * h ^ (registeredTerminalDriveExponent par m.val)) := by
    intro m
    rw [hdelta_eq m]
    by_cases hm : m.val = 2
    · have hm_eq : m.castSucc = ⟨2, by omega⟩ := Fin.ext hm
      have hexp : registeredTerminalDriveExponent par m.val = -(2 : ℝ) * par.η := by
        unfold registeredTerminalDriveExponent; rw [hm]; simp; ring
      have hfm : feed_M m = C_seed * M_ext := by simp [feed_M, feed_d, hm]
      rw [if_pos hm, hm_eq, hexp, hfm]
      exact hseedRead
    · rw [if_neg hm]
      have hfm0 : feed_M m = 0 := by simp [feed_M, feed_d, hm]
      rw [hfm0, zero_mul]
      refine ⟨le_rfl, fun j ↦ ?_, ?_, ?_⟩ <;> · rw [map_zero, map_zero, mul_zero]
  have hε_pos : 0 < h ^ par.η := Real.rpow_pos_of_pos hh _
  have hε1 : h ^ par.η ≤ 1 := Real.rpow_le_one hh.le hh1 par.eta_pos.le
  have hεinv_eq : (h ^ par.η)⁻¹ = h ^ (-par.η) := (Real.rpow_neg hh.le par.η).symm
  have hratio_le : max ((u : ℝ) / (b : ℝ)) ((u : ℝ) / (bχ : ℝ)) ≤
      C_ratio * h ^ (7 * (blockExponent stage / 5120)) := max_le hrat_b hrat_χ
  have hdrive_all := registered_terminal_driven_balance par cost_d feed_M hnc
    (fun m ↦ mul_nonneg (hnf m) hM0)
  have hunit_nn : ∀ i, 0 ≤ unit_M i := hdrive_all.1
  let rate := registeredTerminalDriveExponent par
  let StepData (k : ℕ) (hk : k ≤ depth + 1) : Type _ :=
    { dat :
        (Fin (k + 1) → SchwartzMap X ((N₁.row c).ker →L[ℝ] ℂ)) ×
        (Fin k → SchwartzMap X ℂ) ×
        (Fin k → SchwartzMap X ℂ) ×
        (Fin k → SchwartzMap X (StrongDual ℝ X)) ×
        (Fin k → SchwartzMap X (StrongDual ℝ X)) //
      let bal := dat.1
      let A_k := dat.2.1
      let B_k := dat.2.2.1
      let a_k := dat.2.2.2.1
      let b_k := dat.2.2.2.2
      bal 0 = 0 ∧
      (∀ i : Fin (k + 1), RegisteredFineReading (rect ⟨i.val, by omega⟩) tests (bal i)
        (unit_M i.val * h ^ (rate i.val))) ∧
      (∀ i : Fin k,
        tsupport (bal i.succ : X → (N₁.row c).ker →L[ℝ] ℂ) ⊆
          (fun y ↦ c + (u : ℝ) • y) ⁻¹' tsupport (gate i.val)) ∧
      (∀ i : Fin k, ∀ y (q : (N₁.row c).ker),
        let m : Fin (depth + 1) := ⟨i.val, by omega⟩
        let x := c + (u : ℝ) • y
        let cov := ordinaryReturnCovectors c u (field.angular.right pt) carrier (A_k i) (B_k i) (a_k i) (b_k i)
        let kv := proj x q.val
        (homogeneousStress N₁.stress G_map (fun z ↦ gate i.val z • (cov z).1) x kv : ℂ) +
          Complex.I * (homogeneousStress N₁.stress G_map (fun z ↦ gate i.val z • (cov z).2) x kv : ℂ) =
          carrier x * (bal i.castSucc y q + (pref m.succ y q - pref m.castSucc y q) - bal i.succ y q)) ∧
      (∀ i : Fin k, ∀ value : ℝ,
        let m : Fin (depth + 1) := ⟨i.val, by omega⟩
        RegisteredFineReading (rect m.castSucc) tests (bal i.castSucc + (pref m.succ - pref m.castSucc)) value →
        RegisteredFineReading (rect m.succ) tests (bal i.succ)
          (cost_d m * h ^ (-par.η) * h ^ (7 * (blockExponent stage / 5120)) * value)) ∧
      (∀ i : Fin k,
        let m : Fin (depth + 1) := ⟨i.val, by omega⟩
        ∀ deg ≤ hgrade i.val,
          RegisteredProfileCosts (hgrade i.val) deg (A_k i) (B_k i) (a_k i) (b_k i)
            (C_prof_max * (unit_M i.val + feed_M m) * h ^ (-(3 : ℝ) * par.η))) }
  have hbuild : ∀ (k : ℕ) (hk : k ≤ depth + 1), Nonempty (StepData k hk) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨⟨(fun _ ↦ 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0), rfl, ?_, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
      intro i
      have hi0 : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)
      have hu0 : unit_M i.val = 0 := by rw [hi0]; rfl
      rw [hu0, zero_mul]
      refine ⟨le_rfl, fun j ↦ ?_, ?_, ?_⟩ <;> · rw [map_zero, map_zero, mul_zero]
    | succ k ih =>
      intro hk
      obtain ⟨⟨⟨bal, A_k, B_k, a_k, b_k⟩, hbal0_k, hbalRead_k, hsupp_k, hlink_k, hvisit_k, hprof_k⟩⟩ :=
        ih (by omega)
      let m : Fin (depth + 1) := ⟨k, by omega⟩
      let src_m := bal (Fin.last k) + (pref m.succ - pref m.castSucc)
      have hkept_m : ∀ y, gate k (c + (u : ℝ) • y) • src_m y = src_m y := by
        intro y
        have hbal_kept : gate k (c + (u : ℝ) • y) • bal (Fin.last k) y = bal (Fin.last k) y := by
          cases k with
          | zero =>
            change gate 0 (c + (u : ℝ) • y) • bal 0 y = bal 0 y
            rw [hbal0_k]; simp
          | succ k' =>
            have hlast : (Fin.last (k' + 1) : Fin (k' + 1 + 1)) = (Fin.last k').succ := rfl
            rw [hlast]
            by_cases hit : c + (u : ℝ) • y ∈ tsupport (gate k')
            · rw [hgateNested k' _ hit, one_smul]
            · have hnot : y ∉ tsupport (bal (Fin.last k').succ : X → (N₁.row c).ker →L[ℝ] ℂ) :=
                fun hm ↦ hit (hsupp_k (Fin.last k') hm)
              rw [image_eq_zero_of_notMem_tsupport hnot, smul_zero]
        have hpref_kept (i_p : Fin (depth + 1 + 1)) : gate k (c + (u : ℝ) • y) • pref i_p y = pref i_p y := by
          by_cases hit : c + (u : ℝ) • y ∈ tsupport mask
          · rw [hgateFlat k _ hit, one_smul]
          · rw [hprefZero y (image_eq_zero_of_notMem_tsupport hit) i_p, smul_zero]
        change gate k (c + (u : ℝ) • y) • (bal (Fin.last k) y + (pref m.succ y - pref m.castSucc y)) = _
        rw [smul_add, smul_sub, hbal_kept, hpref_kept m.succ, hpref_kept m.castSucc]
      let V_in : ℝ := (unit_M k + feed_M m) * h ^ (rate k)
      have hsrc_read : RegisteredFineReading (rect m.castSucc) tests src_m V_in := by
        have h1 := hbalRead_k (Fin.last k)
        have h2 := hinject m
        have hsum_val : unit_M k * h ^ (rate k) + feed_M m * h ^ (rate k) = V_in := by
          dsimp only [V_in]; ring
        refine ⟨add_nonneg h1.1 h2.1 |>.trans_eq hsum_val, fun j ↦ ?_, ?_, ?_⟩
        · rw [map_add]
          have htri := map_add_le_add (rect m.castSucc |>.sup (schwartzSeminormFamily ℂ X ℂ))
            (SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ (tests j)) (bal (Fin.last k)))
            (SchwartzMap.postcompCLM (ContinuousLinearMap.apply ℝ ℂ (tests j)) (pref m.succ - pref m.castSucc))
          have hle := add_le_add (h1.2.1 j) (h2.2.1 j)
          rw [← mul_add, hsum_val] at hle
          exact htri.trans hle
        · rw [map_add]
          have htri := map_add_le_add (rect m.castSucc |>.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ (N₁.row c).ker)))
            (SchwartzMap.postcompCLM _ (bal (Fin.last k))) (SchwartzMap.postcompCLM _ (pref m.succ - pref m.castSucc))
          have hle := add_le_add h1.2.2.1 h2.2.2.1
          rw [← mul_add, hsum_val] at hle
          exact htri.trans hle
        · rw [map_add]
          have htri := map_add_le_add (rect m.castSucc |>.sup (schwartzSeminormFamily ℝ X (StrongDual ℝ (N₁.row c).ker)))
            (SchwartzMap.postcompCLM _ (bal (Fin.last k))) (SchwartzMap.postcompCLM _ (pref m.succ - pref m.castSucc))
          have hle := add_le_add h1.2.2.2 h2.2.2.2
          rw [← mul_add, hsum_val] at hle
          exact htri.trans hle
      have hord_m : hgrade k + 1 ≤ ord := (Nat.succ_le_succ (hcap_ord k)).trans hord
      have hgeo_m : PhysicalSourceRowGeometry j_st σ₁ G_map N₁.frame
          (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qDim))
          (P.window ∩ chart.target) (closedBall c R_ball) b Δ (hgrade k + 1) cG G₀ R₀ R_B F₀ E₀ :=
        { smooth := geoRef.smooth
          immersion := geoRef.immersion
          gram := geoRef.gram
          position := fun j hj ↦ geoRef.position j (hj.trans (Nat.succ_le_succ (hcap_ord k)))
          frameSmooth := geoRef.frameSmooth
          strengthSmooth := geoRef.strengthSmooth
          components := geoRef.components
          reading := geoRef.reading
          onto := geoRef.onto
          rowSmooth := geoRef.rowSmooth
          rows := fun d hd1 hd ↦ geoRef.rows d hd1 (hd.trans (Nat.succ_le_succ (hcap_ord k)))
          inverse := geoRef.inverse
          frame := fun j hj ↦ geoRef.frame j (hj.trans (Nat.succ_le_succ (hcap_ord k)))
          strength := fun j hj ↦ geoRef.strength j (hj.trans (Nat.succ_le_succ (hcap_ord k))) }
      have hrect_eq_m : rect m.castSucc =
          registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) (hgrade k) := by
        dsimp only [rect, registeredPrimaryRectangles, hgrade, m]
        congr 2; omega
      let S_vals : Set ℝ := {v : ℝ | RegisteredFineReading (rect m.castSucc) tests src_m v}
      have hS_ne : S_vals.Nonempty := ⟨V_in, hsrc_read⟩
      have hS_bdd : BddBelow S_vals := ⟨0, fun _ hv ↦ hv.1⟩
      let V_opt : ℝ := sInf S_vals
      have hVopt_le : ∀ v, RegisteredFineReading (rect m.castSucc) tests src_m v → V_opt ≤ v :=
        fun _ hv ↦ csInf_le hS_bdd hv
      have hVopt_read : RegisteredFineReading (rect m.castSucc) tests src_m V_opt := by
        refine ⟨le_csInf hS_ne fun _ hv ↦ hv.1, fun j ↦ ?_, ?_, ?_⟩
        · by_cases hn : ‖ContinuousLinearMap.apply ℝ ℂ (tests j)‖ = 0
          · have h0 := hsrc_read.2.1 j
            rw [hn, zero_mul] at h0 ⊢; exact h0
          · have hpos : 0 < ‖ContinuousLinearMap.apply ℝ ℂ (tests j)‖ :=
              lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
            rw [← div_le_iff₀' hpos]
            exact le_csInf hS_ne fun v hv ↦ (div_le_iff₀' hpos).mpr (hv.2.1 j)
        · by_cases hn : ‖(ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM‖ = 0
          · have h0 := hsrc_read.2.2.1; rw [hn, zero_mul] at h0 ⊢; exact h0
          · have hpos : 0 < ‖(ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM‖ :=
              lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
            rw [← div_le_iff₀' hpos]
            exact le_csInf hS_ne fun v hv ↦ (div_le_iff₀' hpos).mpr hv.2.2.1
        · by_cases hn : ‖(ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM‖ = 0
          · have h0 := hsrc_read.2.2.2; rw [hn, zero_mul] at h0 ⊢; exact h0
          · have hpos : 0 < ‖(ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM‖ :=
              lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
            rw [← div_le_iff₀' hpos]
            exact le_csInf hS_ne fun v hv ↦ (div_le_iff₀' hpos).mpr hv.2.2.2
      have hVopt_le_in : V_opt ≤ V_in := hVopt_le V_in hsrc_read
      obtain ⟨A_m, B_m, a_m, b_m, nextBal, hnextSupp, hnextLink, hnextProf, hnextRead⟩ :=
        hsolve_step m P hmet hstress j_slot c hc t hε_pos hε1 cond hord_m paid b bχ u hfit_b hb1
          hub hubχ hu1 hball hgeo_m hξ hβ (gate k) (hgateReg k) (hgateComp k) (hgateSupp k)
          (hgateJet m) l_key k_harm hk_pos φ wave center_ph hpulse haff src_m V_opt hkept_m
          (hrect_eq_m ▸ hVopt_read)
      have hfit_succ : (rect m.succ).sup Prod.fst + 1 ≤ hgrade k ∧ (rect m.succ).sup Prod.snd ≤ hgrade k := by
        have hst := hstep_ord k (by omega)
        have hreq_eq : rect m.succ = registeredPrimaryRequest grid (registeredPrimarySectionSlots grid) (hgrade (k + 1)) := by
          dsimp only [rect, registeredPrimaryRectangles, hgrade, m]; congr 2; omega
        rw [hreq_eq]
        exact ⟨by have := hst.1; omega, hst.2.1⟩
      have hvisit_m : ∀ value : ℝ,
          RegisteredFineReading (rect m.castSucc) tests src_m value →
          RegisteredFineReading (rect m.succ) tests nextBal
            (cost_d m * h ^ (-par.η) * h ^ (7 * (blockExponent stage / 5120)) * value) := by
        intro value hval
        have hraw := hnextRead (rect m.succ) hfit_succ.1 hfit_succ.2
        refine hraw.increase ?_
        rw [hεinv_eq]
        have hv_le : V_opt ≤ value := hVopt_le value hval
        calc
          C_step_fn m * max ((u : ℝ) / (b : ℝ)) ((u : ℝ) / (bχ : ℝ)) * h ^ (-par.η) * V_opt
            ≤ C_step_fn m * (C_ratio * h ^ (7 * (blockExponent stage / 5120))) * h ^ (-par.η) * value := by
              gcongr
              · exact hCs_nn m
              · exact hVopt_read.1
          _ = cost_d m * h ^ (-par.η) * h ^ (7 * (blockExponent stage / 5120)) * value := by
              dsimp only [cost_d]; ring
      have hbal_next_read : RegisteredFineReading (rect ⟨k + 1, by omega⟩) tests nextBal
          (unit_M (k + 1) * h ^ (rate (k + 1))) := by
        have h1 := hvisit_m V_in hsrc_read
        have hunit_step : unit_M (k + 1) = cost_d m * (unit_M k + feed_M m) := by
          unfold unit_M registeredTerminalDrive
          rw [dif_pos (show k < depth + 1 by omega)]; rfl
        have hrate_step : rate (k + 1) ≤ -par.η + 7 * (blockExponent stage / 5120) + rate k := by
          have hmarg : par.η ≤ physicalFeedbackMargin stage / 4 :=
            (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) par.beta_pos.le)).trans
              par.determinant_loss
          have he : par.η ≤ 7 * (blockExponent stage / 5120) := by
            unfold physicalFeedbackMargin at hmarg; linarith [blockExponent_pos stage]
          have hlo : ((k + 1 - 2 : ℕ) : ℝ) ≤ ((k - 2 + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have hmul := mul_le_mul_of_nonneg_right hlo (par.eta_pos.le.trans he)
          unfold rate registeredTerminalDriveExponent
          push_cast at hmul ⊢
          linarith
        refine h1.increase ?_
        rw [hunit_step]
        have hre : cost_d m * h ^ (-par.η) * h ^ (7 * (blockExponent stage / 5120)) * V_in =
            cost_d m * (unit_M k + feed_M m) * h ^ (-par.η + 7 * (blockExponent stage / 5120) + rate k) := by
          dsimp only [V_in]
          rw [Real.rpow_add hh, Real.rpow_add hh]; ring
        rw [hre]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hh1 hrate_step)
          (mul_nonneg (hnc m) (add_nonneg (hunit_nn k) (mul_nonneg (hnf m) hM0)))
      have hprof_m : ∀ deg ≤ hgrade k, RegisteredProfileCosts (hgrade k) deg A_m B_m a_m b_m
          (C_prof_max * (unit_M k + feed_M m) * h ^ (-(3 : ℝ) * par.η)) := by
        intro deg hdeg
        refine (hnextProf deg hdeg).mono ?_
        rw [hεinv_eq]
        have hCp_le : C_prof_fn m ≤ C_prof_max := Finset.single_le_sum (fun i _ ↦ hCp_nn i) (Finset.mem_univ m)
        have hexp_3 : -(3 : ℝ) * par.η ≤ -par.η + rate k := by
          have hmarg : par.η ≤ physicalFeedbackMargin stage / 4 :=
            (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) par.beta_pos.le)).trans
              par.determinant_loss
          have he : par.η ≤ 7 * (blockExponent stage / 5120) := by
            unfold physicalFeedbackMargin at hmarg; linarith [blockExponent_pos stage]
          have hhi : (k : ℝ) ≤ ((k - 2 + 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have h1 := mul_le_mul_of_nonneg_right hhi par.eta_pos.le
          have h2 := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (k - 2))
          unfold rate registeredTerminalDriveExponent
          push_cast at h1 h2 ⊢; linarith
        have hpow_le : h ^ (-par.η) * V_in ≤ (unit_M k + feed_M m) * h ^ (-(3 : ℝ) * par.η) := by
          dsimp only [V_in]
          rw [mul_left_comm, ← Real.rpow_add hh]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hh1 hexp_3)
            (add_nonneg (hunit_nn k) (mul_nonneg (hnf m) hM0))
        calc
          C_prof_fn m * h ^ (-par.η) * V_opt
            ≤ C_prof_max * (h ^ (-par.η) * V_in) := by
              rw [mul_assoc]
              exact mul_le_mul hCp_le (mul_le_mul_of_nonneg_left hVopt_le_in (Real.rpow_nonneg hh.le _))
                (mul_nonneg (Real.rpow_nonneg hh.le _) hVopt_read.1) hCpmax0
          _ ≤ C_prof_max * ((unit_M k + feed_M m) * h ^ (-(3 : ℝ) * par.η)) :=
              mul_le_mul_of_nonneg_left hpow_le hCpmax0
          _ = _ := by ring
      refine ⟨⟨(Fin.snoc bal nextBal, Fin.snoc A_k A_m, Fin.snoc B_k B_m, Fin.snoc a_k a_m, Fin.snoc b_k b_m),
        ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simpa only [Fin.snoc_castSucc] using hbal0_k
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa only [Fin.snoc_last] using hbal_next_read
        · intro j; simpa only [Fin.snoc_castSucc] using hbalRead_k j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa only [Fin.succ_last, Fin.snoc_last] using hnextSupp
        · intro j
          have h1 : (j.castSucc.succ : Fin (k + 1 + 1)) = j.succ.castSucc := rfl
          rw [h1, Fin.snoc_castSucc]; exact hsupp_k j
      · intro i y q
        refine Fin.lastCases ?_ ?_ i
        · simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last, Fin.castSucc_last] using hnextLink y q
        · intro j
          have h1 : (j.castSucc.succ : Fin (k + 1 + 1)) = j.succ.castSucc := rfl
          simpa only [h1, Fin.snoc_castSucc] using hlink_k j y q
      · intro i value hval
        refine Fin.lastCases ?_ ?_ i
        · simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last, Fin.castSucc_last] using hvisit_m value hval
        · intro j
          have h1 : (j.castSucc.succ : Fin (k + 1 + 1)) = j.succ.castSucc := rfl
          simpa only [h1, Fin.snoc_castSucc] using hvisit_k j value hval
      · intro i deg hdeg
        refine Fin.lastCases ?_ ?_ i
        · simpa only [Fin.snoc_last] using hprof_m deg hdeg
        · intro j; simpa only [Fin.snoc_castSucc] using hprof_k j deg hdeg
  obtain ⟨⟨⟨bal, A_all, B_all, a_all, b_all⟩, hbal0, _, hsupp, hlink, hvisit, hprof⟩⟩ :=
    hbuild (depth + 1) le_rfl
  exact ⟨seed, inc, bal, A_all, B_all, a_all, b_all, hseedSum, hbal0, hinc_tail1, hinc_tail2,
    hseedEq, hprefZero, hsupp, hlink, hinject, hvisit, hprof⟩

end Section3DelayedHermiteStepSolver


/-! ## Section 4: Deliverable 2 — Concrete Nested Gates, Harmonic Clock, Ball Retune & End-to-End Consumers -/

section Section4GateWiringAndEndToEndConsumers

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000

variable {n q : ℕ} {M idx Cut : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [Fintype idx] [DecidableEq idx] [Fintype Cut] [DecidableEq Cut]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ, CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ, CriticalEmbedding.E (criticalDim n))
local notation "S₀" => StressCoordinateModel n

/-! ### 4.1 Pure Pre-State & Restriction Helpers -/

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Linearity of `registeredTerminalDrive` in the feed vector (factors `M_ext = C_row * src_val` cleanly). -/
theorem registeredTerminalDrive_mul_right {L : ℕ} (cost feed : Fin L → ℝ) (M_val : ℝ) (s : ℕ) :
    registeredTerminalDrive cost (fun m ↦ feed m * M_val) s =
      registeredTerminalDrive cost feed s * M_val := by
  induction s with
  | zero => simp [registeredTerminalDrive]
  | succ s ih =>
    simp only [registeredTerminalDrive]
    split_ifs
    · rw [ih]; ring
    · simp

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Every stage has feedback depth `≥ 1` (hence `2 ≤ 2 * nativeGridFeedbackDepth n r + 1`). -/
theorem nativeGridFeedbackDepth_ge_one (n r : ℕ) : 1 ≤ nativeGridFeedbackDepth n r := by
  have hslope := (nativeGridFeedbackDepth_spec n r).1
  change 4 < ((nativeGridFeedbackDepth n r + 1 : ℕ) : ℝ) * ((32 / 10000 : ℝ) * blockExponent r) at hslope
  have hble : blockExponent r ≤ 1 / 32768 := blockExponent_le r
  have hbpos : 0 < blockExponent r := blockExponent_pos r
  by_contra! hlt
  have h0 : nativeGridFeedbackDepth n r = 0 := by omega
  rw [h0] at hslope
  norm_num at hslope
  linarith

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Extending a `ForcingJet` from `tsupport mask` to the full open set `O` when `f` vanishes off `mask`. -/
private theorem forcingJet_of_vanish_off_tsupport
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : ℕ} {u : Pos} {O : Set X} (opO : IsOpen O)
    {mask : X → ℝ} {f : X → W} {C : ℝ}
    (hvan : ∀ x ∈ O, mask x = 0 → f x = 0)
    (hjet : ForcingJet L u O (tsupport mask) f C) :
    ForcingJet L u O O f C := by
  refine ⟨hjet.smooth, hjet.smooth.of_le (by simp), hjet.budget.2.1, ?_⟩
  intro k hk x hx
  by_cases hit : x ∈ tsupport mask
  · exact hjet.budget.2.2 k hk x hit
  · have hev : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [(opO.inter (isClosed_tsupport mask).isOpen_compl).mem_nhds ⟨hx, hit⟩] with y hy
      exact hvan y hy.1 (image_eq_zero_of_notMem_tsupport hy.2)
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, norm_iteratedFDeriv_zero_fun, mul_zero]
    exact hjet.budget.2.1

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Restricting the sample set and derivative order of a `PhysicalSourceRowGeometry`. -/
private theorem physicalSourceRowGeometry_mono_sample_order
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {dim ord ord' : ℕ} {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ : ℝ} {G_map : X → Y}
    {frame : X → CriticalEmbedding.E dim →L[ℝ] Y}
    {strength : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim}
    {Ω Z Z' : Set X} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ}
    (geo : PhysicalSourceRowGeometry j μ G_map frame strength Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀)
    (hZ : Z' ⊆ Z) (hord : ord' ≤ ord) :
    PhysicalSourceRowGeometry j μ G_map frame strength Ω Z' ℓ Δ ord' cG G₀ R₀ R_B F₀ E₀ where
  smooth := geo.smooth
  immersion := geo.immersion
  gram := fun x hx ↦ geo.gram x (hZ hx)
  position := fun j hj x hx ↦ geo.position j (hj.trans hord) x (hZ hx)
  rowSmooth := geo.rowSmooth
  onto := geo.onto
  reading := geo.reading
  normal := geo.normal
  components := geo.components
  rows := fun d hd1 hd x hx ↦ geo.rows d hd1 (hd.trans hord) x (hZ hx)
  frameSmooth := geo.frameSmooth
  strengthSmooth := geo.strengthSmooth
  inverse := fun x hx ↦ geo.inverse x (hZ hx)
  frameJets := fun j hj x hx ↦ geo.frameJets j (hj.trans hord) x (hZ hx)

omit [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- Restricting the domain `Z` of `PurchasedNormalRowBounds` to any subset `Z' ⊆ Z`. -/
private theorem purchasedNormalRowBounds_mono
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {dim ord : ℕ} {F : M → Y} {chart : OpenPartialHomeomorph M X} {σ : ℝ}
    {N₁ : NormalMeanChart S dim F chart σ} {met : S ≃L[ℝ] StrongDual ℝ S}
    {Z Z' : Set X} {t B I : ℝ}
    (paid : PurchasedNormalRowBounds N₁ met ord Z t B I) (hZ : Z' ⊆ Z) :
    PurchasedNormalRowBounds N₁ met ord Z' t B I :=
  ⟨fun x hx ↦ paid.1 x (hZ hx), fun v hv U hU ↦ paid.2 v hv U (hU.trans hZ)⟩

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- The second-index rectangle of `registeredPrimaryRectangles` always covers derivative order `G_ord`. -/
private theorem grade_le_rect2_snd
    (grid : ℕ → ℕ → Finset (ℕ × ℕ)) {depth G_ord : ℕ} (hdepth : 2 ≤ depth) :
    G_ord ≤ (registeredPrimaryRectangles grid 7 G_ord (depth + 1) ⟨2, by omega⟩).sup Prod.snd := by
  let extra := registeredPrimarySectionSlots grid
  let J2 := registeredPrimaryOrder grid extra 7 G_ord (depth + 1 - 2)
  have hmono : Monotone (registeredPrimaryOrder grid extra 7 G_ord) := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    have hst := (registered_primary_orders grid extra 7 G_ord (k + 1)).2.2 0 (Nat.succ_pos k)
    have h1 : registeredPrimaryOrder grid extra 7 G_ord k + 1 ≤
        registeredPrimaryOrder grid extra 7 G_ord (k + 1) := by simpa using hst.2.2.2
    omega
  have hGJ : G_ord ≤ J2 := by
    have h0 := hmono (Nat.zero_le (depth + 1 - 2))
    simpa [J2, registeredPrimaryOrder] using h0
  have hmem : (J2, J2 + 1) ∈ registeredPrimaryRectangles grid 7 G_ord (depth + 1) ⟨2, by omega⟩ :=
    Finset.mem_union_right _ (Finset.mem_Iic.mpr le_rfl)
  have hsup : J2 + 1 ≤ (registeredPrimaryRectangles grid 7 G_ord (depth + 1) ⟨2, by omega⟩).sup Prod.snd :=
    Finset.le_sup (f := Prod.snd) hmem
  omega

omit [CompactSpace M] [BoundarylessManifold IM M] [Fintype Cut] [DecidableEq Cut] in
/-- **Pre-State Reserve Verification (`pricedGridParameters_beta_eta_of_primaryCount_loss`)**:
Whenever the pre-chosen `costBook.primaryCount.loss` dominates the pre-state moment order `P_ord / 2`,
`pricedGridParameters` AUTOMATICALLY satisfies `P_ord * par.β ≤ 2 * par.η` (no separate
`RegisteredHermiteBudget` hypothesis needed!). -/
theorem pricedGridParameters_beta_eta_of_primaryCount_loss
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
    (P_ord : ℕ) (hres : (P_ord : ℝ) ≤ 2 * (costBook.primaryCount.loss : ℝ)) :
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis atlas win r m₀ rawRates costBook
    (P_ord : ℝ) * par.β ≤ 2 * par.η := by
  intro par
  let prices := costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
  let rates := fun t : Fin 3 ↦ (rawRates t).buffered
  let inv := nativeGridParameterLoss (κ := Key) («ι» := idx) (q := q) (M := M)
    j dual basis r m₀ rates prices (nativeGridCountRate idx n)
  let Ktot := feedbackLossTotal Finset.univ inv
  have hK0 : 0 ≤ Ktot := feedbackLossTotal_nonneg _ _
  have hP_le_K : (P_ord : ℝ) ≤ Ktot := by
    have hpc : (prices.primaryCount.loss : ℝ) = (costBook.primaryCount.loss : ℝ) := rfl
    have hinv0 : 2 * (costBook.primaryCount.loss : ℝ) ≤ inv 0 := by
      dsimp only [inv, nativeGridParameterLoss]
      rw [hpc]
      have h0 : (0 : ℝ) ≤ ((prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
          j dual basis m₀ (nativeGridFeedbackDepth n r) rates prices (nativeGridCountRate idx n)).1 0).loss :=
        NNReal.coe_nonneg _
      simp only [Fin.val_zero, zero_add, Nat.cast_ofNat]
      linarith
    exact (hres.trans hinv0).trans (feedbackLossTotal_term Finset.univ inv (Finset.mem_univ 0))
  have hK_lt_D : Ktot < feedbackSamplingDenominator n Ktot :=
    (feedbackSamplingDenominator_bounds n hK0).2.2
  have hbal : par.η = feedbackSamplingDenominator n Ktot * par.β :=
    physicalSamplingParameters_balance n r Ktot hK0
  have h1 : (P_ord : ℝ) * par.β ≤ par.η := by
    rw [hbal]
    exact mul_le_mul_of_nonneg_right (hP_le_K.trans hK_lt_D.le) par.beta_pos.le
  linarith [par.eta_pos]

/-! ### 4.2 Deliverable 2A — Concrete Nested Gates, Clock & Moment Bound (`slot_nested_gates_and_clock`) -/

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace X M]
  [IsManifold IM ∞ M] [BoundarylessManifold IM M] [Fintype idx] [DecidableEq idx]
  [Fintype Cut] [DecidableEq Cut] in
/-- **Pre-State Nested Gate Jet Price**:
For ANY center `c`, base width `w_g`, and scale `ρ > 0`, the concrete smooth bump family
`historyVisitMask c w_g ρ m` satisfies `ForcingJet (hgrade m + 1) bχ univ univ` at its
exact physical radius `bχ = registeredPrimaryWidth w_g / ρ` with a PURELY TOPOLOGICAL
pre-state constant `Cχ` depending ONLY on `(n, depth, hgrade)`. -/
theorem prestate_nested_gate_jet_price (n depth : ℕ) (hgrade : ℕ → ℕ) :
    ∃ Cχ : ℝ, 1 ≤ Cχ ∧
      ∀ (c : CriticalEmbedding.E n) (w_g : Pos) (ρ : ℝ) (hρ : 0 < ρ),
        let bχ : Pos := ⟨(registeredPrimaryWidth w_g : ℝ) / ρ, div_pos (registeredPrimaryWidth w_g).property hρ⟩
        ∀ m : Fin (depth + 1),
          ForcingJet (hgrade m.val + 1) bχ univ univ (historyVisitMask c w_g ρ m.val) Cχ := by
  have hraw (m : Fin (depth + 1)) :=
    growingPrimary_cutoff_price (historyVisitProfile n m.val)
      (historyVisitProfile n m.val).hasCompactSupport (historyVisitProfile n m.val).contDiff
      (hgrade m.val + 1)
  choose C hCpaid using hraw
  let Cχ : ℝ := max 1 (∑ m : Fin (depth + 1), (C m : ℝ))
  refine ⟨Cχ, le_max_left _ _, ?_⟩
  intro c w_g ρ hρ bχ m
  have hC_le : (C m : ℝ) ≤ Cχ :=
    (Finset.single_le_sum (s := Finset.univ) (f := fun j ↦ (C j : ℝ))
      (fun j _ ↦ (C j).2) (Finset.mem_univ m)).trans (le_max_right _ _)
  have hbound (y : CriticalEmbedding.E n) (k : ℕ) (hk : k ≤ hgrade m.val + 1) :
      ‖iteratedFDeriv ℝ k (historyVisitProfile n m.val) y‖ ≤ (C m : ℝ) := by
    have h1 := (hCpaid m 1 ⟨zero_le_one, le_rfl⟩ univ).budget.2.2 k hk y (mem_univ _)
    have hfun : (fun z : CriticalEmbedding.E n ↦ historyVisitProfile n m.val ((1 : ℝ) • z)) =
        (historyVisitProfile n m.val : CriticalEmbedding.E n → ℝ) := by
      funext z; simp
    rw [hfun] at h1
    simpa only [one_pow, one_mul] using h1
  have hfun_eq : historyVisitMask c w_g ρ m.val =
      fun x ↦ historyVisitProfile n m.val (siteOffset bχ x c) := by
    funext x
    unfold historyVisitMask siteOffset
    congr 1
    rw [smul_smul]
    congr 1
    dsimp only [bχ]
    field_simp [(registeredPrimaryWidth w_g).property.ne', hρ.ne']
  rw [hfun_eq]
  have hsm : ContDiff ℝ ∞ (fun x ↦ historyVisitProfile n m.val (siteOffset bχ x c)) :=
    (historyVisitProfile n m.val).contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)
  refine ⟨hsm.contDiffOn, hsm.contDiffOn.of_le (by simp), (C m).2.trans hC_le, ?_⟩
  intro k hk x _
  exact ((offset_profile_bound (J := hgrade m.val + 1) (historyVisitProfile n m.val)
    (historyVisitProfile n m.val).contDiff bχ c x (C m).2 (hbound _)).2.2 k hk x rfl).trans hC_le

omit [Fintype Cut] [DecidableEq Cut] in
/-- Pre-state moment factor `H` from `RegisteredActualSlotMomentBound` (at `A = 1`). -/
def prestateSlotMomentFactor (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas) : ℝ :=
  let A₀ := (original_charged_chart_displacement_near atlas win).choose_spec.2.choose
  let factor := 4 * ((n : ℝ) + 1) * (1 + 1 * (1 * 2 + 2))
  1 + (4 * A₀ + 2 * 1 * factor) * ((n : ℝ) + 1) + 2 * Real.sqrt (n : ℝ)

omit [Fintype Cut] [DecidableEq Cut] in
theorem prestateSlotMomentFactor_ge_one (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas) :
    1 ≤ prestateSlotMomentFactor atlas win := by
  have hA₀ : 1 ≤ (original_charged_chart_displacement_near atlas win).choose_spec.2.choose :=
    (original_charged_chart_displacement_near atlas win).choose_spec.2.choose_spec.1
  have hA₀0 : 0 ≤ (original_charged_chart_displacement_near atlas win).choose_spec.2.choose :=
    zero_le_one.trans hA₀
  unfold prestateSlotMomentFactor
  nlinarith [Real.sqrt_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]

omit [Fintype Cut] [DecidableEq Cut] in
/-- Single pre-state amplitude entry cap ensuring simultaneously:
1. `u ≤ 1` (`2 * h ^ (blockExponent stage) ≤ 1`),
2. `4 * bχ ≤ w` (so `2 * bχ ≤ w / 2`, `bχ ≤ w / 4`, and `δ ≤ w`),
3. `C_proj * (2 * bχ / w) ≤ 1 / 2` (so `‖proj y - proj c‖ ≤ 1 / 2` on the whole `ball c (2 * bχ)`!). -/
def prestateBallRoomEntry (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (stage J : ℕ) (B_row I_row : ℝ) : Pos :=
  let H := prestateSlotMomentFactor atlas win
  let C_proj := registeredActualProjectionPrice n (J + 1) B_row I_row
  let c1 := fixedSourceThreshold 2 (blockExponent stage) 1
  let c2 := fixedSourceThreshold ((64 * 128 / 33 : ℝ) * H) (blockExponent stage / 5120) 1
  let c3 := fixedSourceThreshold (C_proj * ((32 * 128 / 33 : ℝ) * H)) (blockExponent stage / 5120) (1 / 2)
  ⟨min c1 (min c2 c3), by
    have hH : 0 ≤ H := zero_le_one.trans (prestateSlotMomentFactor_ge_one atlas win)
    have hCp : 0 ≤ C_proj := registered_actual_projection_price_nonneg n (J + 1) B_row I_row
    have he : 0 < blockExponent stage := blockExponent_pos stage
    have he5 : 0 < blockExponent stage / 5120 := div_pos he (by norm_num)
    exact lt_min
      (fixedSourceThreshold_spec (by norm_num) he zero_lt_one).1
      (lt_min
        (fixedSourceThreshold_spec (by positivity) he5 zero_lt_one).1
        (fixedSourceThreshold_spec (by positivity) he5 (by norm_num)).1)⟩

omit [Fintype Cut] [DecidableEq Cut] in
/-- **Deliverable 2A (`slot_nested_gates_and_clock`)**:
Instantiates `owner_harmonic_clock`, `registered_actual_slot_moment_bound`, AND the concrete
smooth nested gate family `gate m := historyVisitMask c w_g ρ m` at scale
`bχ = 8 * √2 * H * u * h ^ (-(7 * blockExponent stage / 5120))` with ZERO free gate/clock/moment inputs! -/
theorem slot_nested_gates_and_clock
    {stage depth : ℕ}
    (site : MixedPhysicalSite Key idx n M)
    (par : PhysicalFeedbackParameters n stage)
    (J : ℕ) (B_row I_row : ℝ)
    (hgrade : ℕ → ℕ)
    {Cχ : ℝ} (hCχ_gate : ∀ (c : X) (w_g : Pos) (ρ : ℝ) (hρ : 0 < ρ),
      let bχ : Pos := ⟨(registeredPrimaryWidth w_g : ℝ) / ρ, div_pos (registeredPrimaryWidth w_g).property hρ⟩
      ∀ m : Fin (depth + 1),
        ForcingJet (hgrade m.val + 1) bχ univ univ (historyVisitMask c w_g ρ m.val) Cχ)
    {x_exp : ℝ} (hband : x_exp = blockExponent stage ∨ x_exp = blockExponent stage + 2 * par.β)
    (c z_pt : X)
    (toLattice : dist z_pt c ≤
      1 * ((2 * ((n : ℝ) + 1)) * (4 * ((n : ℝ) + 1) * (1 + 1 * (1 * 2 + 2)) *
        Real.sqrt (site.amplitude ^ blockExponent stage))) +
      Real.sqrt (n : ℝ) * (Real.sqrt (site.amplitude ^ x_exp) * (2 / site.amplitude ^ par.β)))
    (k : ℤ) (hk_pos : 0 < k) (hk_le : k ≤ 4)
    (w : Pos) (scaleW : (w : ℝ) = 33 * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) / 128)
    (henter : site.amplitude ≤ (prestateBallRoomEntry site.atlas ⟨site.window, site.closed, site.inside⟩ stage J B_row I_row : ℝ)) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let h := site.amplitude
    let e := blockExponent stage
    let mesh := Real.sqrt (h ^ e)
    let d : Pos := ⟨Real.sqrt (h ^ x_exp), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let A₀ := (original_charged_chart_displacement_near site.atlas win).choose_spec.2.choose
    let radius := 2 * (A₀ * ((2 * ((n : ℝ) + 1)) * mesh))
    let H := prestateSlotMomentFactor site.atlas win
    ∃ (u bχ : Pos) (gate : ℕ → X → ℝ),
      RegisteredActualSlotMomentBound site par 1 x_exp c z_pt ∧
      (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2 ∧
      (d : ℝ) ^ 2 ≤ 2 * (u : ℝ) ^ 2 ∧
      (u : ℝ) ^ 2 ≤ 2 * (d : ℝ) ^ 2 ∧
      (d : ℝ) ≤ Real.sqrt 2 * (u : ℝ) ∧
      (u : ℝ) ≤ Real.sqrt 2 * (d : ℝ) ∧
      (d : ℝ) ≤ 1 ∧ (u : ℝ) ≤ 1 ∧ (w : ℝ) ≤ 1 ∧
      (d : ℝ) ^ 2 ≤ (w : ℝ) ∧
      (u : ℝ) ≤ (bχ : ℝ) ∧ (u : ℝ) ≤ (w : ℝ) ∧
      2 * (bχ : ℝ) ≤ (w : ℝ) / 2 ∧
      (u : ℝ) / (w : ℝ) ≤ (128 * Real.sqrt 2 / 33 : ℝ) * h ^ (7 * (e / 5120)) ∧
      (u : ℝ) / (bχ : ℝ) ≤ (128 * Real.sqrt 2 / 33 : ℝ) * h ^ (7 * (e / 5120)) ∧
      registeredActualProjectionPrice n (J + 1) B_row I_row * (2 * (bχ : ℝ) / (w : ℝ)) ≤ 1 / 2 ∧
      (∀ m, ContDiff ℝ ∞ (gate m)) ∧
      (∀ m, HasCompactSupport (gate m)) ∧
      (∀ m, tsupport (gate m) ⊆ closedBall c (bχ : ℝ)) ∧
      (∀ m, ∀ x ∈ tsupport (gate m), gate (m + 1) x = 1) ∧
      (∀ x ∈ closedBall z_pt radius,
        dist x c ≤ H * Real.sqrt 2 * (u : ℝ) * h ^ (-par.β) ∧
        x ∈ closedBall c (bχ : ℝ) ∧
        ∀ m, gate m x = 1) ∧
      (∀ m : Fin (depth + 1), ForcingJet (hgrade m.val + 1) bχ univ univ (gate m.val) Cχ) := by
  intro win h e mesh d A₀ radius H
  have hh : 0 < h := site.positive
  have hh1 : h ≤ 1 := site.small
  have he_pos : 0 < e := blockExponent_pos stage
  have hH1 : 1 ≤ H := prestateSlotMomentFactor_ge_one site.atlas win
  have hH0 : 0 ≤ H := zero_le_one.trans hH1
  -- 1. Moment bound from `registered_actual_slot_moment_bound`
  let b_lat : Pos := ⟨4 * ((n : ℝ) + 1) * (1 + 1 * (1 * 2 + 2)) * mesh,
    by positivity⟩
  have hmoment : RegisteredActualSlotMomentBound site par 1 x_exp c z_pt :=
    registered_actual_slot_moment_bound site par hband 1 le_rfl b_lat rfl c z_pt toLattice
  -- 2. Clock `u` from `owner_harmonic_clock`
  let meshPos : Pos := ⟨mesh, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh e)⟩
  have hd_le_mesh : (d : ℝ) ≤ (meshPos : ℝ) := by
    apply Real.sqrt_le_sqrt
    rcases hband with h0 | h1
    · rw [h0]
    · rw [h1]
      exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith [par.beta_pos])
  have hmesh1 : (meshPos : ℝ) ≤ 1 :=
    Real.sqrt_le_one.mpr (Real.rpow_le_one hh.le hh1 he_pos.le)
  have hd1 : (d : ℝ) ≤ 1 := hd_le_mesh.trans hmesh1
  obtain ⟨u, hpulse, hd2_le_2u2, hu2_le_2d2, _, _⟩ :=
    owner_harmonic_clock meshPos d hd_le_mesh hmesh1 k hk_pos hk_le
  have hd_le_s2u : (d : ℝ) ≤ Real.sqrt 2 * (u : ℝ) := by
    have hsq : (d : ℝ) ^ 2 ≤ (Real.sqrt 2 * (u : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hd2_le_2u2
    exact (sq_le_sq₀ d.property.le (mul_nonneg (Real.sqrt_nonneg 2) u.property.le)).mp hsq
  have hu_le_s2d : (u : ℝ) ≤ Real.sqrt 2 * (d : ℝ) := by
    have hsq : (u : ℝ) ^ 2 ≤ (Real.sqrt 2 * (d : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; exact hu2_le_2d2
    exact (sq_le_sq₀ u.property.le (mul_nonneg (Real.sqrt_nonneg 2) d.property.le)).mp hsq
  -- Extract the 3 thresholds from `prestateBallRoomEntry`
  have hcap1 : h ≤ fixedSourceThreshold 2 e 1 := henter.trans (min_le_left _ _)
  have hcap2 : h ≤ fixedSourceThreshold ((64 * 128 / 33 : ℝ) * H) (e / 5120) 1 :=
    (henter.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcap3 : h ≤ fixedSourceThreshold
      (registeredActualProjectionPrice n (J + 1) B_row I_row * ((32 * 128 / 33 : ℝ) * H)) (e / 5120) (1 / 2) :=
    (henter.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hu1 : (u : ℝ) ≤ 1 := by
    have h2he : 2 * h ^ e ≤ 1 := by
      have hsp := (fixedSourceThreshold_spec (K := 2) (ε := e) (target := 1)
        (by norm_num) he_pos zero_lt_one).2.2 h 1 hh hcap1 zero_lt_one le_rfl 1 le_rfl 2 (by norm_num) le_rfl
      simpa [mul_comm] using hsp
    have hu2_1 : (u : ℝ) ^ 2 ≤ 1 := calc
      (u : ℝ) ^ 2 ≤ 2 * (d : ℝ) ^ 2 := hu2_le_2d2
      _ ≤ 2 * (meshPos : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.property.le hd_le_mesh 2) (by norm_num)
      _ = 2 * h ^ e := by simp only [meshPos, mesh, Real.sq_sqrt (Real.rpow_nonneg hh.le e)]
      _ ≤ 1 := h2he
    exact (sq_le_sq₀ u.property.le zero_le_one).mp (by simpa using hu2_1)
  have hw1 : (w : ℝ) ≤ 1 := by
    rw [scaleW]
    have hexp : 0 ≤ e / 2 - e / 640 := by linarith
    have hr1 : h ^ (e / 2 - e / 640) ≤ 1 := Real.rpow_le_one hh.le hh1 hexp
    nlinarith
  -- 3. Define concrete nested gates `gate m := historyVisitMask c w_g ρ m`
  have hu_pos : 0 < (u : ℝ) := u.property
  let w_g : Pos := ⟨8 * H * (u : ℝ), mul_pos (mul_pos (by norm_num) (by linarith)) hu_pos⟩
  let ρ : ℝ := h ^ (7 * (e / 5120))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hh _
  have hρ_le1 : ρ ≤ 1 := Real.rpow_le_one hh.le hh1 (by positivity)
  let d₀ := registeredPrimaryWidth w_g
  have hd₀_eq : (d₀ : ℝ) = 8 * Real.sqrt 2 * H * (u : ℝ) := by
    have hsq : (d₀ : ℝ) ^ 2 = (8 * Real.sqrt 2 * H * (u : ℝ)) ^ 2 := by
      have h1 := registeredPrimaryWidth_sq w_g
      dsimp only [d₀, w_g] at h1 ⊢
      rw [h1]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [hs2]
    exact (sq_eq_sq₀ d₀.property.le (by positivity)).mp hsq
  let bχ : Pos := ⟨(d₀ : ℝ) / ρ, div_pos d₀.property hρ_pos⟩
  let gate : ℕ → X → ℝ := fun m ↦ historyVisitMask c w_g ρ m
  have hbχ_eq : (bχ : ℝ) = 8 * Real.sqrt 2 * H * (u : ℝ) * h ^ (-(7 * (e / 5120))) := by
    change (d₀ : ℝ) / ρ = _
    rw [hd₀_eq, Real.rpow_neg hh.le, div_eq_mul_inv]
  have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hubχ : (u : ℝ) ≤ (bχ : ℝ) := by
    change (u : ℝ) ≤ (d₀ : ℝ) / ρ
    rw [le_div_iff₀ hρ_pos, hd₀_eq]
    have h1 : (u : ℝ) * ρ ≤ (u : ℝ) * 1 := mul_le_mul_of_nonneg_left hρ_le1 hu_pos.le
    have h8 : 1 ≤ 8 * Real.sqrt 2 * H := by nlinarith [hs2_ge1, hH1]
    nlinarith [h1, h8, hu_pos]
  -- Exact ratio `bχ / w` bound
  have hmesh_rpow : (meshPos : ℝ) = h ^ (e / 2) := by
    change Real.sqrt (h ^ e) = h ^ (e / 2)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]; congr 1; ring
  have hu_le_rpow : (u : ℝ) ≤ Real.sqrt 2 * h ^ (e / 2) := by
    rw [← hmesh_rpow]; exact hu_le_s2d.trans (mul_le_mul_of_nonneg_left hd_le_mesh (Real.sqrt_nonneg _))
  have hscaleW' : (w : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 := scaleW
  have hbχ_over_w : (bχ : ℝ) / (w : ℝ) ≤ (16 * 128 / 33 : ℝ) * H * h ^ (e / 5120) := by
    have hbχ_hi : (bχ : ℝ) ≤ 16 * H * h ^ (e / 2 - 7 * (e / 5120)) := by
      rw [hbχ_eq]
      calc
        8 * Real.sqrt 2 * H * (u : ℝ) * h ^ (-(7 * (e / 5120)))
          ≤ 8 * Real.sqrt 2 * H * (Real.sqrt 2 * h ^ (e / 2)) * h ^ (-(7 * (e / 5120))) := by
            gcongr
        _ = 8 * (Real.sqrt 2 ^ 2) * H * (h ^ (e / 2) * h ^ (-(7 * (e / 5120)))) := by ring
        _ = 16 * H * h ^ (e / 2 - 7 * (e / 5120)) := by
            rw [Real.sq_sqrt (by norm_num), ← Real.rpow_add hh]; congr 2; ring
    have hw_pos : 0 < (w : ℝ) := w.property
    have hrpow_split : h ^ (e / 2 - 7 * (e / 5120)) =
        h ^ (e / 2 - e / 640) * h ^ (e / 5120) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    calc
      (bχ : ℝ) / (w : ℝ) ≤ (16 * H * h ^ (e / 2 - 7 * (e / 5120))) / (w : ℝ) :=
        div_le_div_of_nonneg_right hbχ_hi hw_pos.le
      _ = (16 * 128 / 33 : ℝ) * H * h ^ (e / 5120) := by
        rw [hrpow_split, hscaleW']
        have hpos' : h ^ (e / 2 - e / 640) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
        field_simp [hpos']
        ring
  have h2bχ_le_w2 : 2 * (bχ : ℝ) ≤ (w : ℝ) / 2 := by
    have h4 : 4 * ((bχ : ℝ) / (w : ℝ)) ≤ 1 := by
      have hsp := (fixedSourceThreshold_spec (K := (64 * 128 / 33 : ℝ) * H) (ε := e / 5120)
        (target := 1) (by positivity) (div_pos he_pos (by norm_num)) zero_lt_one).2.2
        h 1 hh hcap2 zero_lt_one le_rfl 1 le_rfl ((64 * 128 / 33 : ℝ) * H) (by positivity) le_rfl
      rw [one_mul, pow_one] at hsp
      calc
        4 * ((bχ : ℝ) / (w : ℝ)) ≤ 4 * ((16 * 128 / 33 : ℝ) * H * h ^ (e / 5120)) :=
          mul_le_mul_of_nonneg_left hbχ_over_w (by norm_num)
        _ = h ^ (e / 5120) * ((64 * 128 / 33 : ℝ) * H) := by ring
        _ ≤ 1 := hsp
    have h4' : 4 * (bχ : ℝ) ≤ (w : ℝ) := by
      have h1 : (4 * (bχ : ℝ)) / (w : ℝ) ≤ 1 := by rw [mul_div_assoc]; exact h4
      exact (div_le_one w.property).mp h1
    linarith
  have huw : (u : ℝ) ≤ (w : ℝ) := by linarith [hubχ, bχ.property, h2bχ_le_w2]
  have hd2_le_w : (d : ℝ) ^ 2 ≤ (w : ℝ) := by
    have hu2_le_u : (u : ℝ) ^ 2 ≤ (u : ℝ) := by nlinarith [u.property, hu1]
    linarith [hd2_le_2u2, hu2_le_u, hubχ, h2bχ_le_w2, w.property]
  -- Contraction ratios `u / w` and `u / bχ`
  have hu_over_w : (u : ℝ) / (w : ℝ) ≤ (128 * Real.sqrt 2 / 33 : ℝ) * h ^ (7 * (e / 5120)) := by
    have h1 : (u : ℝ) / (w : ℝ) ≤ (Real.sqrt 2 * h ^ (e / 2)) / (w : ℝ) :=
      div_le_div_of_nonneg_right hu_le_rpow w.property.le
    have hsplit : h ^ (e / 2) = h ^ (e / 2 - e / 640) * h ^ (e / 640) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    have heq : (Real.sqrt 2 * h ^ (e / 2)) / (w : ℝ) = (128 * Real.sqrt 2 / 33 : ℝ) * h ^ (e / 640) := by
      rw [hsplit, hscaleW']
      have hpos' : h ^ (e / 2 - e / 640) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
      field_simp [hpos']
    have hrpow : h ^ (e / 640) ≤ h ^ (7 * (e / 5120)) :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith)
    exact (h1.trans_eq heq).trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
  have hu_over_bχ : (u : ℝ) / (bχ : ℝ) ≤ (128 * Real.sqrt 2 / 33 : ℝ) * h ^ (7 * (e / 5120)) := by
    have heq : (u : ℝ) / (bχ : ℝ) = (1 / (8 * Real.sqrt 2 * H)) * h ^ (7 * (e / 5120)) := by
      change (u : ℝ) / ((d₀ : ℝ) / ρ) = _
      rw [hd₀_eq]
      dsimp only [ρ]
      field_simp [u.property.ne', (show (0 : ℝ) < Real.sqrt 2 by positivity).ne', (show (0 : ℝ) < H by linarith).ne']
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hh.le _)
    have h1 : (1 : ℝ) / (8 * Real.sqrt 2 * H) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [hs2_ge1, hH1]
    have h2 : (1 : ℝ) ≤ 128 * Real.sqrt 2 / 33 := by nlinarith [hs2_ge1]
    exact h1.trans h2
  -- Projection drift `C_proj * (2 * bχ / w) ≤ 1 / 2`
  have hproj_small : registeredActualProjectionPrice n (J + 1) B_row I_row * (2 * (bχ : ℝ) / (w : ℝ)) ≤ 1 / 2 := by
    let C_proj := registeredActualProjectionPrice n (J + 1) B_row I_row
    have hCp : 0 ≤ C_proj := registered_actual_projection_price_nonneg n (J + 1) B_row I_row
    have hsp := (fixedSourceThreshold_spec (K := C_proj * ((32 * 128 / 33 : ℝ) * H)) (ε := e / 5120)
      (target := 1 / 2) (by positivity) (div_pos he_pos (by norm_num)) (by norm_num)).2.2
      h 1 hh hcap3 zero_lt_one le_rfl 1 le_rfl (C_proj * ((32 * 128 / 33 : ℝ) * H)) (by positivity) le_rfl
    rw [one_mul, pow_one] at hsp
    calc
      C_proj * (2 * (bχ : ℝ) / (w : ℝ)) = C_proj * (2 * ((bχ : ℝ) / (w : ℝ))) := by ring
      _ ≤ C_proj * (2 * ((16 * 128 / 33 : ℝ) * H * h ^ (e / 5120))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbχ_over_w (by norm_num)) hCp
      _ = h ^ (e / 5120) * (C_proj * ((32 * 128 / 33 : ℝ) * H)) := by ring
      _ ≤ 1 / 2 := hsp
  -- 4. Gate properties: support, compactness, nestedness, plateau on `closedBall z_pt radius`, jets
  have hgate_supp (m : ℕ) : tsupport (gate m) ⊆ closedBall c (bχ : ℝ) := by
    intro x hx
    have hnorm : ‖ρ • siteOffset d₀ x c‖ < 1 :=
      (history_visit_norm c w_g ρ m hx).trans_lt (history_visit_radius _).2.1
    rw [siteOffset, norm_smul, norm_smul, Real.norm_of_nonneg hρ_pos.le,
      Real.norm_of_nonneg (inv_nonneg.mpr d₀.property.le), ← mul_assoc] at hnorm
    have hinv : ρ * (d₀ : ℝ)⁻¹ = (bχ : ℝ)⁻¹ := by
      change ρ * (d₀ : ℝ)⁻¹ = ((d₀ : ℝ) / ρ)⁻¹
      field_simp [d₀.property.ne', hρ_pos.ne']
    rw [hinv] at hnorm
    have hlt : ‖x - c‖ < (bχ : ℝ) := by
      simpa only [mul_one] using (inv_mul_lt_iff₀ bχ.property).mp hnorm
    exact mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le)
  have hgate_comp (m : ℕ) : HasCompactSupport (gate m) :=
    (isCompact_closedBall c (bχ : ℝ)).of_isClosed_subset (isClosed_tsupport _) (hgate_supp m)
  have hgate_nested (m : ℕ) (x : X) (hx : x ∈ tsupport (gate m)) : gate (m + 1) x = 1 :=
    (history_visit_nested c w_g ρ m hx).eq_of_nhds
  have hrad_mono : ∀ k : ℕ, (1 / 4 : ℝ) ≤ historyVisitRadius k := by
    intro k
    induction k with
    | zero => simp [historyVisitRadius]
    | succ k ih => exact ih.trans (history_visit_radius k).2.2.le
  have hplateau : ∀ x ∈ closedBall z_pt radius,
      dist x c ≤ H * Real.sqrt 2 * (u : ℝ) * h ^ (-par.β) ∧
      x ∈ closedBall c (bχ : ℝ) ∧
      ∀ m, gate m x = 1 := by
    intro x hx
    have hdist_rad : dist x c ≤ H * (d : ℝ) * h ^ (-par.β) :=
      (dist_triangle x z_pt c).trans ((add_le_add (mem_closedBall.mp hx) le_rfl).trans hmoment.2.1)
    have hdist_u : dist x c ≤ H * Real.sqrt 2 * (u : ℝ) * h ^ (-par.β) := by
      calc
        dist x c ≤ H * (d : ℝ) * h ^ (-par.β) := hdist_rad
        _ ≤ H * (Real.sqrt 2 * (u : ℝ)) * h ^ (-par.β) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le_s2u hH0) (Real.rpow_nonneg hh.le _)
        _ = H * Real.sqrt 2 * (u : ℝ) * h ^ (-par.β) := by ring
    have hexp_pos : 0 ≤ 7 * (e / 5120) - par.β := by linarith [par.fine_width, he_pos]
    have hrpow_le1 : h ^ (7 * (e / 5120) - par.β) ≤ 1 := Real.rpow_le_one hh.le hh1 hexp_pos
    have hnorm_lt : ‖ρ • siteOffset d₀ x c‖ < 1 / 4 := by
      rw [siteOffset, norm_smul, norm_smul, Real.norm_of_nonneg hρ_pos.le,
        Real.norm_of_nonneg (inv_nonneg.mpr d₀.property.le), ← mul_assoc, ← dist_eq_norm]
      have hinv : ρ * (d₀ : ℝ)⁻¹ = (bχ : ℝ)⁻¹ := by
        change ρ * (d₀ : ℝ)⁻¹ = ((d₀ : ℝ) / ρ)⁻¹
        field_simp [d₀.property.ne', hρ_pos.ne']
      rw [hinv]
      calc
        (bχ : ℝ)⁻¹ * dist x c ≤ (bχ : ℝ)⁻¹ * (H * Real.sqrt 2 * (u : ℝ) * h ^ (-par.β)) :=
          mul_le_mul_of_nonneg_left hdist_u (inv_nonneg.mpr bχ.property.le)
        _ = (1 / 8 : ℝ) * h ^ (7 * (e / 5120) - par.β) := by
          rw [hbχ_eq, sub_eq_add_neg, Real.rpow_add hh, Real.rpow_neg hh.le]
          have hHpos : 0 < H := by linarith
          have hs2pos : 0 < Real.sqrt 2 := by positivity
          have hrp : 0 < h ^ (7 * (e / 5120)) := Real.rpow_pos_of_pos hh _
          field_simp [hHpos.ne', hs2pos.ne', u.property.ne', hrp.ne']
        _ ≤ (1 / 8 : ℝ) * 1 := mul_le_mul_of_nonneg_left hrpow_le1 (by norm_num)
        _ < 1 / 4 := by norm_num
    have hx_ball : x ∈ closedBall c (bχ : ℝ) := by
      rw [mem_closedBall]
      have h1 : (bχ : ℝ)⁻¹ * dist x c < 1 := by
        have hnorm' : (bχ : ℝ)⁻¹ * dist x c = ‖ρ • siteOffset d₀ x c‖ := by
          rw [siteOffset, norm_smul, norm_smul, Real.norm_of_nonneg hρ_pos.le,
            Real.norm_of_nonneg (inv_nonneg.mpr d₀.property.le), ← mul_assoc, ← dist_eq_norm]
          congr 1
          change ((d₀ : ℝ) / ρ)⁻¹ = ρ * (d₀ : ℝ)⁻¹
          field_simp [d₀.property.ne', hρ_pos.ne']
        rw [hnorm']; linarith
      exact ((inv_mul_lt_iff₀ bχ.property).mp h1).le.trans_eq (mul_one _)
    refine ⟨hdist_u, hx_ball, fun m ↦ ?_⟩
    exact (history_visit_plateau c w_g ρ m (hnorm_lt.trans_le (hrad_mono (2 * m)))).eq_of_nhds
  exact ⟨u, bχ, gate, hmoment, hpulse, hd2_le_2u2, hu2_le_2d2, hd_le_s2u, hu_le_s2d,
    hd1, hu1, hw1, hd2_le_w, hubχ, huw, h2bχ_le_w2, hu_over_w, hu_over_bχ, hproj_small,
    fun m ↦ history_visit_smooth c w_g ρ m, hgate_comp, hgate_supp, hgate_nested, hplateau,
    hCχ_gate c w_g ρ hρ_pos⟩

/-! ### 4.3 Deliverable 2B — Ball Retune (`owner_retuned_strain_on_ball` & Delayed Placement on `ball c (2 * bχ)`) -/

omit [DecidableEq Cut] in
/-- **Ball Retune (`owner_retuned_strain_on_ball`)**:
Proves `owner_retuned_strain` directly on the open room `O_room := ball c (2 * bχ)` across ALL stages
`i : Fin 3`, eliminating the radius gap between `O_source` (`~ h^(e/2)`) and the nested gate radius
`bχ` (`~ h^(e/2 - 7e/5120)`). -/
theorem owner_retuned_strain_on_ball
    {Host : Type*} {law : Host → ∀ k, MeasureTheory.Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : X}
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (site : MixedPhysicalSite Key idx n M)
    (rim : MaterialPhaseCollar site.atlas site.window) (o : idx)
    {N₁ : NormalMeanChart S₀ (criticalDim n - n) site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc)
    (metricEq : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (stress : N₁.stress = j)
    {ord : ℕ} {t_row B_row I_row cap : ℝ}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
    (J : ℕ) (order : J + 1 ≤ ord) (w : Pos) (fitW : (w : ℝ) ≤ 2 * t_row)
    (c : X) (bχ : Pos)
    (hballWin : closedBall c (2 * (bχ : ℝ)) ⊆ P.window)
    (hballTgt : closedBall c (2 * (bχ : ℝ)) ⊆ (site.chart o).target)
    (hprojSmall : registeredActualProjectionPrice n (J + 1) B_row I_row * (2 * (bχ : ℝ) / (w : ℝ)) ≤ 1 / 2)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (key : Key)
    (ξ : StrongDual ℝ X) (bounded : ‖ξ‖ ≤ cap)
    (registered : phase key = (rim.affine site.center site.scale o ξ (-(ξ c))).phase)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (cell : Cut) (k : ℤ) (hp : 0 < k) (hi : k ≤ 4) (d u : Pos)
    (hd1 : (d : ℝ) ≤ 1) (hδw : (d : ℝ) ^ 2 ≤ (w : ℝ))
    (hwave : wave key = (d : ℝ) ^ 2) (hpulse : (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2)
    (hpartSrc : tsupport (G.partition cell) ⊆ (site.chart o).source)
    (gate : X → ℝ) (hgateTgt : tsupport gate ⊆ (site.chart o).target)
    (hgateRim : (site.chart o).symm '' tsupport gate ⊆ rim.body o)
    (m_ord : ℕ) (hJm : J ≤ m_ord)
    (dst : X → (N₁.row c).ker →L[ℝ] ℂ) (E₀ : ℝ)
    (hkept : ∀ y, gate (c + (u : ℝ) • y) • dst y = dst y)
    (hlastJet : ForcingJet m_ord u univ univ (fun y ↦ dst ((u : ℝ)⁻¹ • (y - c))) E₀)
    (V_mode : QuarticModeField n M) :
    let e := site.chart o
    let L := site.withMaterialPhases phase wave
    let O_room := ball c (2 * (bχ : ℝ))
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
    let price := ownerResidualPrice n J B_row I_row cap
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
      ContDiffOn ℝ ∞ err O_room ∧
      (∀ y ∈ O_room, ∀ a b, strain a b V_mode.realField y -
        (carrier y * integerReturnPrincipal j rows a b y).re = err y a b) ∧
      ForcingJet J δ O_room O_room err total := by
  intro e L O_room δ row carrier kU kV kZ pair rows extended proj price strain total hident
  have hO_cb : O_room ⊆ closedBall c (2 * (bχ : ℝ)) := ball_subset_closedBall
  have hO_win : O_room ⊆ P.window := hO_cb.trans hballWin
  have hO_tgt : O_room ⊆ e.target := hO_cb.trans hballTgt
  have hc_cb : c ∈ closedBall c (2 * (bχ : ℝ)) := mem_closedBall_self (by positivity)
  have hc_win : c ∈ P.window := hballWin hc_cb
  -- 1. Moving kernel test on `O_room` via `registered_terminal_projection`
  let C_proj := registeredActualProjectionPrice n (J + 1) B_row I_row
  let T_test := registeredTerminalTestPrice n S₀ J C_proj
  have hCp0 : 0 ≤ C_proj := registered_actual_projection_price_nonneg n (J + 1) B_row I_row
  have hT0 : 0 ≤ T_test := registered_terminal_test_price_nonneg J hCp0
  have hproj_jet : ForcingJet (J + 1) w P.window P.window proj C_proj :=
    registered_actual_projection_price site o P metricEq paid (J + 1) order w fitW
      P.window P.openWindow Subset.rfl
  have hmoving : ForcingJet J δ O_room O_room proj C_proj := by
    simpa only [max_eq_left ((div_le_one w.property).mpr hδw), one_pow, one_mul] using
      hproj_jet.change_width (v := δ) (Nat.le_succ J) hO_win hO_win
  have hfixed : ‖proj c‖ ≤ C_proj := by
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
      hproj_jet.budget.2.2 0 (Nat.zero_le _) c hc_win
  have hmem (y : X) (hy : y ∈ P.window) (v : S₀) : proj y v ∈ (N₁.row y).ker :=
    metricKernelProjection_mem _ (N₁.positive y (P.inDomain hy)) _ (N₁.onto y (P.inDomain hy)) v
  have hidem (y : X) (hy : y ∈ O_room) (v : S₀) : proj y (proj y v) = proj y v :=
    metricKernelProjection_of_mem _ _ _ (hmem y (hO_win hy) v)
  have hdrift_small : ∀ y ∈ O_room, ‖proj y - proj c‖ ≤ 1 / 2 := by
    intro y hy
    have hdrift : ‖proj y - proj c‖ ≤ C_proj * (‖y - c‖ / (w : ℝ)) := by
      apply spatial_reader_drift (convex_closedBall c (2 * (bχ : ℝ))) _ _ hc_cb (hO_cb hy)
      · intro x hx
        exact (hproj_jet.smooth.contDiffAt (P.openWindow.mem_nhds (hballWin hx))).differentiableAt (by simp)
      · intro x hx
        simpa only [pow_one, norm_iteratedFDeriv_one] using
          hproj_jet.budget.2.2 1 (Nat.succ_pos J) x (hballWin hx)
    have hy_dist : ‖y - c‖ ≤ 2 * (bχ : ℝ) := by
      rw [← dist_eq_norm]; exact (mem_ball.mp hy).le
    exact hdrift.trans ((mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hy_dist w.property.le) hCp0).trans hprojSmall)
  have htest (v : S₀) : ∃ q : X → (N₁.row c).ker,
      ForcingJet J δ O_room O_room q (T_test * ‖v‖) ∧ ∀ y ∈ O_room, proj y (q y).val = proj y v :=
    registered_terminal_projection isOpen_ball proj (proj c) (N₁.row c).ker
      (hmem c hc_win) hidem hmoving hfixed hdrift_small v
  -- 2. Retuned phase + jet on `O_room` via `owner_harmonic_on_gates` + `registered_terminal_retuned_jet`
  have hharm := owner_harmonic_on_gates site rim phase wave o key ξ c d registered hwave
    k hp u hpulse J bounded
  have hmodel := hharm.2.1 O_room
  have hsame := (hharm.2.2 gate hgateTgt hgateRim).1
  have hprice0 : 0 ≤ price := by
    unfold price ownerResidualPrice registeredTerminalStrainPrice
    have hpb0 : 0 ≤ ownerPhaseBudget J cap := by
      have hm0 : 0 ≤ max 1 (2 * cap) := zero_le_one.trans (le_max_left _ _)
      unfold ownerPhaseBudget; positivity
    positivity
  have hmask := (G.ownerMask_geometry cell o hpartSrc).2.2.2
  -- 3. Real strain readout via `registered_terminal_real_strain`
  obtain ⟨htot0, err, herrSm, herrDef, _, herrJet⟩ :=
    registered_terminal_real_strain j e site.σ site.reference V_mode.realField V_mode.imagField
      (O := O_room) isOpen_ball rows carrier (J := J) d hprice0 hlastJet.budget.2.1 (by
        intro a b v
        refine registered_terminal_retuned_jet hJm isOpen_ball c d u hd1 hi hpulse proj v dst
          carrier _ _ gate hkept hsame hlastJet ?_ hmodel (htest v)
        intro y hy q hq
        have hy_win := hO_win hy
        have hy_tgt := hO_tgt hy
        have hagree : G.ownerMask cell o y = G.partition cell (e.symm y) := (hmask y hy_tgt).eq_of_nhds
        have hread := hident y ⟨hy_win, hy_tgt⟩ a b
        rw [stress] at hread
        have h1 : extended.1 y = rows.1 y := by
          simp only [extended, rows, pair, quarticFoldedSourceRows, hagree]
        have h2 : extended.2 y = rows.2 y := by
          simp only [extended, rows, pair, quarticFoldedSourceRows, hagree]
        rw [h1, h2] at hread
        exact hread q hq)
  exact ⟨htot0, err, herrSm, herrDef, herrJet⟩

omit [DecidableEq Cut] in
/-- **Delayed Placement + Ball Retune (`delayed_placement_to_ownerStrainError_on_ball`)**:
Combines `P.registered_actual_delayed_terminal_placement` + `delayed_terminal_last_remainder_jet` +
`owner_retuned_strain_on_ball` on `O_room := ball c (2 * bχ)` and `room := e.symm '' closedBall c bχ`. -/
theorem delayed_placement_to_ownerStrainError_on_ball
    {stage depth : ℕ}
    {Host : Type*} {law : Host → ∀ k, MeasureTheory.Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {yc : X}
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (site : MixedPhysicalSite Key idx n M) (par : PhysicalFeedbackParameters n stage)
    (hdepth : 1 ≤ depth)
    (rim : MaterialPhaseCollar site.atlas site.window) (o : idx)
    {N₁ : NormalMeanChart S₀ (criticalDim n - n) site.reference (site.chart o) site.σ}
    (P : MaterialHaarRoom law body N₁ yc)
    (metricEq : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (stress : N₁.stress = j)
    {ord : ℕ} {t_row B_row I_row cap : ℝ}
    (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
    (J : ℕ) (order : J + 1 ≤ ord) (w : Pos) (fitW : (w : ℝ) ≤ 2 * t_row)
    (c : X) (bχ : Pos)
    (hballWin : closedBall c (2 * (bχ : ℝ)) ⊆ P.window)
    (hballTgt : closedBall c (2 * (bχ : ℝ)) ⊆ (site.chart o).target)
    (hprojSmall : registeredActualProjectionPrice n (J + 1) B_row I_row * (2 * (bχ : ℝ) / (w : ℝ)) ≤ 1 / 2)
    (phase : Key → M → ℝ) (wave : Key → ℝ) (key : Key)
    (ξ : StrongDual ℝ X) (bounded : ‖ξ‖ ≤ cap)
    (registered : phase key = (rim.affine site.center site.scale o ξ (-(ξ c))).phase)
    {U V Z : MixedPhysicalWeight Key n M} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (cell : Cut) (k : ℤ) (hp : 0 < k) (hi : k ≤ 4) (d u : Pos)
    (hd1 : (d : ℝ) ≤ 1) (hδw : (d : ℝ) ^ 2 ≤ (w : ℝ))
    (hwave : wave key = (d : ℝ) ^ 2) (hpulse : (k : ℝ) * (u : ℝ) ^ 2 = 2 * (d : ℝ) ^ 2)
    (hpartSrc : tsupport (G.partition cell) ⊆ (site.chart o).source)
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
    let O_room := ball c (2 * (bχ : ℝ))
    let room := e.symm '' closedBall c (bχ : ℝ)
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
    let total := registeredTerminalReaderPrice j price * ((2 * unit (depth + 1) + B_tail₁ + B_tail₂) * site.amplitude ^ γ)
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
        (feed m * site.amplitude ^ (registeredTerminalDriveExponent par m.val))) →
    (∀ m : Fin (depth + 1), ∀ value : ℝ,
      RegisteredFineReading (rect m.castSucc) tests (balance m.castSucc + (pref m.succ - pref m.castSucc)) value →
      RegisteredFineReading (rect m.succ) tests (balance m.succ)
        (cost m * site.amplitude ^ (-par.η) * site.amplitude ^ (7 * (blockExponent stage / 5120)) * value)) →
    ForcingJet m_ord u univ univ (fun y ↦ inc (depth - 1) ((u : ℝ)⁻¹ • (y - c))) (B_tail₁ * site.amplitude ^ γ) →
    ForcingJet m_ord u univ univ (fun y ↦ inc depth ((u : ℝ)⁻¹ • (y - c))) (B_tail₂ * site.amplitude ^ γ) →
    ∃ (U_edge V_edge : Fin (depth + 1) → M → Y),
      (∀ m, ContMDiff IM IY ∞ (U_edge m)) ∧
      (∀ m, ContMDiff IM IY ∞ (V_edge m)) ∧
      (∀ m, tsupport (U_edge m) ⊆ e.symm '' tsupport (gate m.val)) ∧
      (∀ m, tsupport (V_edge m) ⊆ e.symm '' tsupport (gate m.val)) ∧
      (∀ m,
        let first := fun (T : X → StrongDual ℝ S₀) (l : Fin (depth + 1)) ↦
          if l = 0 then T else 0
        RegisteredSlotRepresentatives N₁.stress (N₁.metric c) site.σ G_map N₁.frame str e
          (P.window ∩ e.target) (gate m.val) (cov m) carrier
          (first extended.1 m) (first extended.2 m) (U_edge m) (V_edge m)) ∧
      tsupport (∑ m, U_edge m) ⊆ e.symm '' tsupport (gate depth) ∧
      tsupport (∑ m, V_edge m) ⊆ e.symm '' tsupport (gate depth) ∧
      ContMDiff IM IY ∞ (∑ m, U_edge m) ∧
      ContMDiff IM IY ∞ (∑ m, V_edge m) ∧
      ∃ err : X → ChartForm X,
        (∀ y ∈ O_room, ∀ v₁ v₂ : X,
          quarticPacketComponent e v₁ v₂ (linearStrain (I := IM) site.σ site.reference (∑ m, U_edge m)) y -
            (carrier y * integerReturnPrincipal j rows v₁ v₂ y).re = err y v₁ v₂) ∧
        ForcingJet J δ O_room (e '' room) err total := by
  intro e L O_room room δ row carrier kU kV kZ pair rows extended extRow G_map str cov
    proj hom pref rect unit γ price total
    hgeoRef hcarSm hext1Sm hext2Sm hseedSum hbal0 hseedEq hprefZero hbalOut hlink hinject hvisit htail₁ htail₂
  have he : e ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have hσ_ne : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have hcenterWin : c ∈ P.window := hballWin (mem_closedBall_self (by positivity))
  have hmetConst : ∀ y ∈ P.window ∩ e.target, N₁.metric y = N₁.metric c := fun y _ ↦ by rw [metricEq]
  obtain ⟨hflatMask, hmaskZero, _⟩ :=
    G.owner_masked_pair j cell o row gate hpartSrc hgateFlat0 hgateNested
  have hoff0 : ∀ y ∈ P.window ∩ e.target, y ∉ tsupport (gate 0) → extended.1 y = 0 ∧ extended.2 y = 0 := by
    intro y _ hout
    have hmz : G.ownerMask cell o y = 0 := by
      by_contra hne
      exact hout (subset_tsupport (gate 0) ((hflatMask 0 y (subset_tsupport _ hne)).trans_ne one_ne_zero))
    exact hmaskZero y hmz
  have hstart : balance 0 = pref 0 := hbal0.trans (registered_delayed_prefix_zero inc).symm
  obtain ⟨U_edge, V_edge, hUsm, hVsm, hUsupp, hVsupp, hreps, hUsumSupp, hVsumSupp,
      hUsumSm, hVsumSm, hstrainId⟩ :=
    P.registered_actual_delayed_terminal_placement (depth := depth) c hcenterWin u β he
      site.smooth hσ_ne gate hgateReg hgateComp hgateHeld
      (fun m _ ↦ hgateNested m) seed balance pref hstart A B a b carrier extended.1 extended.2
      hmetConst hgeoRef hcarSm hext1Sm hext2Sm hoff0 hseedEq hlink
  have hfoot : ∀ y, G.ownerMask cell o (c + (u : ℝ) • y) = 0 →
      seed y = 0 ∧ ∀ m : Fin (depth + 1 + 1), pref m y = 0 := by
    intro y hy
    refine ⟨?_, hprefZero y hy⟩
    ext q
    rw [hseedEq y q]
    obtain ⟨h1, h2⟩ := hmaskZero (c + (u : ℝ) • y) hy
    change extended.1 (c + (u : ℝ) • y) = 0 at h1
    change extended.2 (c + (u : ℝ) • y) = 0 at h2
    dsimp only [extRow]; rw [h1, h2]; simp
  obtain ⟨_, hkept, hlastJet⟩ :=
    delayed_terminal_last_remainder_jet (V := (N₁.row c).ker) par hdepth cost feed nc nf
      grid N_ord G_ord m_ord hmG site.positive site.small c u (G.ownerMask cell o) gate
      hflatMask (fun m _ ↦ hgateNested m) tests seed inc balance hseedSum hbal0 hfoot hbalOut
      hinject hvisit htail₁ htail₂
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
  obtain ⟨_, err, _, hdef, herrJet⟩ :=
    owner_retuned_strain_on_ball j site rim o P metricEq stress paid J order w fitW c bχ
      hballWin hballTgt hprojSmall phase wave key ξ bounded registered G cell k hp hi d u
      hd1 hδw hwave hpulse hpartSrc (gate (depth + 1)) hgateTgt hgateRim m_ord hJm
      (registeredDelayedRemainder seed balance pref (Fin.last (depth + 1)))
      ((2 * unit (depth + 1) + B_tail₁ + B_tail₂) * site.amplitude ^ γ) hkept hlastJet V_mode hident
  have hroom_in_O : e '' room ⊆ O_room := by
    rintro _ ⟨pt, ⟨x, hx, rfl⟩, rfl⟩
    have hx_cb2 : x ∈ closedBall c (2 * (bχ : ℝ)) :=
      mem_closedBall.mpr ((mem_closedBall.mp hx).trans (by linarith [bχ.property]))
    rw [e.right_inv (hballTgt hx_cb2)]
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith [bχ.property]))
  have herrRoom : ForcingJet J δ O_room (e '' room) err total := by
    simpa only [div_self δ.property.ne', max_self, one_pow, one_mul] using
      herrJet.change_width (v := δ) le_rfl Subset.rfl hroom_in_O
  exact ⟨U_edge, V_edge, hUsm, hVsm, hUsupp, hVsupp, hreps, hUsumSupp, hVsumSupp,
    hUsumSm, hVsumSm, err, hdef, herrRoom⟩

/-! ### 4.4 Regime C (`RawDrivenOwnerSolve`) & Main Instantiation Theorems (`i : Fin 3`) -/

/-- **Regime C Structure (`RawDrivenOwnerSolve`)**:
Identical to Round 3's `UnscaledDrivenOwnerSolve`, with TRUE ZERO-`u` raw folded source scaling
`/ (u : ℝ)^3` in `slowEnvelope` (produced directly by `driven_terminal_sum_slowPair_raw`!).
- Cancels identically in `HistoryHarmonicReceipts` (`u^3 * (fee / u^3) = fee`)!
- Matches `quarticModeBill` at all stages `i : Fin 3` via `raw_movement_bill_of_margin` (`u^(-3) ≤ 3 * δ^(-3/2)`)! -/
structure RawDrivenOwnerSolve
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
      src.value site.amplitude site.δ tau i.val) / (u : ℝ) ^ 3
    SlowPair (grade₀ + 2) u center ξ domain
      (posMode.realField ∘ ((site.chart owner).symm : X → M))
      (posMode.imagField ∘ ((site.chart owner).symm : X → M)) speed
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

def RawDrivenOwnerSolve.orientedMode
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
    (S₁ : RawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx freq K_slow C_err γ_err a) : QuarticModeField n M :=
  if mixedGridLabel G.labels a = Finsupp.single S₁.key S₁.k then S₁.posMode
  else ⟨S₁.posMode.realField, -S₁.posMode.imagField, S₁.posMode.realSmooth⟩

omit [CompactSpace M] [BoundarylessManifold IM M] [DecidableEq Cut] in
theorem RawDrivenOwnerSolve.orientedMode_fields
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
    (S₁ : RawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx freq K_slow C_err γ_err a) :
    S₁.orientedMode.realField = S₁.posMode.realField ∧
    S₁.orientedMode.imagField =
      (if mixedGridLabel G.labels a = Finsupp.single S₁.key S₁.k
        then S₁.posMode.imagField else -S₁.posMode.imagField) ∧
    ContMDiff IM IY ∞ S₁.orientedMode.imagField ∧
    tsupport S₁.orientedMode.realField ∪ tsupport S₁.orientedMode.imagField ⊆ S₁.room := by
  unfold RawDrivenOwnerSolve.orientedMode
  split_ifs with h
  · exact ⟨rfl, rfl, S₁.imagSmooth, S₁.modeSupp⟩
  · refine ⟨rfl, rfl, S₁.imagSmooth.neg, ?_⟩
    simpa only [tsupport_neg] using S₁.modeSupp

omit [DecidableEq Cut] in
/-- **MAIN DELIVERABLE 2 THEOREM (`raw_driven_ownerSolve_of_room_and_folded_source`)**:
Directly constructs `Nonempty (RawDrivenOwnerSolve ...)` across ALL stages `i : Fin 3` from ONLY
room geometry (`MaterialHaarRoom`, `PurchasedNormalRowBounds`, `SlotInverseConditioning`,
`PhysicalSourceRowGeometry`) + raw stage-`i` folded source jets (`ForcingJet L₂ d ... (C_row * src_val)`),
with **ZERO** opaque `(seed, inc, balance, A, B, a_cov, b_cov, cost_d, feed_d, edgeBill)` or manual
`(u, bχ, gate, moment, affinePhase, geoRef, room, sample, domain)` hypotheses!

Every constant `(K_slow, C_err, entryCap)` AND `γ_err` is mechanically guaranteed **100% pre-state**
(quantified BEFORE `site`, `phase`, `wave`, `G`, `a`, `o`, `c`, `z_pt`, `P`, `t`)! -/
theorem raw_driven_ownerSolve_of_room_and_folded_source
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (s_scale : Pos) (r m₀ : ℕ) (i : Fin 3)
    (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
    (floor cap_ang B_row I_row : ℝ) (freq : ℝ≥0) (Bβ cG G₀ B_gram B_comp B_left C_row : ℝ)
    (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang)
    (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hβ0 : 0 ≤ Bβ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hBg0 : 0 ≤ B_gram) (hBc0 : 0 ≤ B_comp) (hBl0 : 0 ≤ B_left)
    (hCrow0 : 0 ≤ C_row) :
    let depthG := nativeGridFeedbackDepth n r
    let depth := 2 * depthG + 1
    let grade₀ := quarticFeedbackBase m₀ depthG i
    let G_ord := grade₀ + 3
    let dbl := exists_physical_double_rows_rectangle (n := n) (M := M)
      (qFrame := criticalDim n - n) (Vg := S₀) floor cap_ang hfloor hcap_ang
    let grid := dbl.choose
    let hgrade := fun m : ℕ ↦ registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) 7 G_ord (depth + 1 - m)
    let rect := registeredPrimaryRectangles grid 7 G_ord (depth + 1)
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis atlas win r m₀ rawRates costBook
    let rates := fun t : Fin 3 ↦ (rawRates t).buffered
    let prices := costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m₀ depthG rates prices (nativeGridCountRate idx n)
    let src := (book.1 i).positiveRate
    let γ_err := registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
      (3 * (i.val : ℝ) / 2) * (1 / 16 : ℝ)
    let L₂ := (rect ⟨2, by have := nativeGridFeedbackDepth_ge_one n r; omega⟩).sup Prod.snd
    let P_ord := (rect ⟨2, by have := nativeGridFeedbackDepth_ge_one n r; omega⟩).sup Prod.fst
    ∃ (K_slow C_err : ℝ≥0) (entryCap : Pos),
      ∀ (site : MixedPhysicalSite Key idx n M)
        (hatlas : site.atlas = atlas) (hwin : site.window = win.window)
        (hscale : site.scale = s_scale) (hexp16 : site.exponent ≤ 1 / 16)
        (henter : site.amplitude ≤ (entryCap : ℝ))
        (hres : (P_ord : ℝ) ≤ 2 * (costBook.primaryCount.loss : ℝ))
        (rim : MaterialPhaseCollar site.atlas site.window)
        (phase : Key → M → ℝ) (wave : Key → ℝ)
        {U V Z : MixedPhysicalWeight Key n M}
        (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
        (origin : idx → X) (meshGrid : Pos) (cellIdx : Cut → Fin n → ℤ)
        (a : Fin G.count)
        (o : idx) (key : Key) (k : ℤ) (hk_pos : 0 < k) (hk_le : k ≤ 4)
        (horient : mixedGridLabel G.labels a = Finsupp.single key k ∨
          mixedGridLabel G.labels a = -Finsupp.single key k)
        (x_exp : ℝ)
        (hband : x_exp = blockExponent r ∨ x_exp = blockExponent r + 2 * par.β)
        (hwave : wave key = (Real.sqrt (site.amplitude ^ x_exp)) ^ 2)
        (hdelta : site.δ ≤ (Real.sqrt (site.amplitude ^ x_exp)) ^ 2)
        {Host : Type*} {law : Host → ∀ l, MeasureTheory.Measure (NativeMarkSource 96 l)}
        {body : Host → ∀ l, Set (NativeMarkSource 96 l)} {yc : X}
        {N₁ : NormalMeanChart S₀ (criticalDim n - n) site.reference (site.chart o) site.σ}
        (P : MaterialHaarRoom law body N₁ yc)
        (metricEq : N₁.metric = fun _ ↦ registeredStressCoordinateMetric n) (stress : N₁.stress = j)
        (j_slot : Fin P.count) (c : X) (hc : c ∈ P.window)
        (t : body (P.sheet j_slot) (P.arity j_slot))
        (cond : SlotInverseConditioning P j_slot c hc t (site.amplitude ^ par.η) floor cap_ang B_gram B_comp B_left)
        (hfreq : ‖(P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ (freq : ℝ))
        (hbeta : ‖(P.original j_slot).angular.right (c, (P.original j_slot).offset c + P.samplingRadius • t.val)‖ ≤ Bβ)
        (registered : phase key = (rim.affine site.center site.scale o
          ((P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val))
          (-((P.original j_slot).frequency (c, (P.original j_slot).offset c + P.samplingRadius • t.val) c))).phase)
        {ord : ℕ} {t_row R₀ R_B F₀ E₀ : ℝ}
        (hord : hgrade 0 + 1 ≤ ord)
        (paid : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord P.window t_row B_row I_row)
        (w : Pos) (fitW : (w : ℝ) ≤ 2 * t_row)
        (scaleW : (w : ℝ) = 33 * site.amplitude ^ (blockExponent r / 2 - blockExponent r / 640) / 128)
        (geo : PhysicalSourceRowGeometry N₁.stress site.slope (site.G ∘ ((site.chart o).symm : X → M))
          N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
          (P.window ∩ (site.chart o).target) (P.window ∩ (site.chart o).target) w 1 ord cG G₀ R₀ R_B F₀ E₀)
        (z_pt : X)
        (toLattice : dist z_pt c ≤
          1 * ((2 * ((n : ℝ) + 1)) * (4 * ((n : ℝ) + 1) * (1 + 1 * (1 * 2 + 2)) *
            Real.sqrt (site.amplitude ^ blockExponent r))) +
          Real.sqrt (n : ℝ) * (Real.sqrt (site.amplitude ^ x_exp) * (2 / site.amplitude ^ par.β)))
        (hballP : closedBall c ((w : ℝ) / 2) ⊆ P.window ∩ (site.chart o).target)
        (hballWin : (site.chart o).symm '' closedBall c ((w : ℝ) / 2) ⊆ site.window o)
        (hballRim : (site.chart o).symm '' closedBall c ((w : ℝ) / 2) ⊆ rim.body o)
        (hpartSrc : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ (site.chart o).source)
        (hpartBall : (site.chart o) '' tsupport (G.partition (mixedGridCell G.labels a)) ⊆
          closedBall z_pt (2 * ((original_charged_chart_displacement_near site.atlas
            ⟨site.window, site.closed, site.inside⟩).choose_spec.2.choose *
              ((2 * ((n : ℝ) + 1)) * Real.sqrt (site.amplitude ^ blockExponent r)))))
        (hballGrid : ∀ y ∈ (site.chart o).symm '' closedBall c ((w : ℝ) / 2),
          site.chart (G.origin (mixedGridCell G.labels a)) y ∈
            closedBall (nativeGridCenter (origin (G.origin (mixedGridCell G.labels a))) meshGrid
              (cellIdx (mixedGridCell G.labels a))) (materialGridRadius n meshGrid)),
        let e := site.chart o
        let L := site.withMaterialPhases phase wave
        let d : Pos := ⟨Real.sqrt (site.amplitude ^ x_exp), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let row := Finsupp.single key k
        let kU := U.carriers (L.phase o) (L.wavelength o)
        let kV := V.carriers (L.phase o) (L.wavelength o)
        let kZ := Z.carriers (L.phase o) (L.wavelength o)
        let extended := quarticFoldedSourceRows j kU kV kZ e e row i (G.ownerMask (mixedGridCell G.labels a) o)
        let src_val := src.value site.amplitude site.δ (par.β + par.η) i.val
        ForcingJet L₂ d (P.window ∩ e.target) (tsupport (G.ownerMask (mixedGridCell G.labels a) o))
          extended.1 (C_row * src_val) →
        ForcingJet L₂ d (P.window ∩ e.target) (tsupport (G.ownerMask (mixedGridCell G.labels a) o))
          extended.2 (C_row * src_val) →
        Nonempty (RawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates costBook
          origin meshGrid cellIdx freq K_slow C_err γ_err a) := by
  intro depthG depth grade₀ G_ord dbl grid hgrade rect par rates prices book src γ_err L₂ P_ord
  have hdepthG1 : 1 ≤ depthG := nativeGridFeedbackDepth_ge_one n r
  have hdepth2 : 2 ≤ depth := by dsimp only [depth]; omega
  have hG1 : 1 ≤ G_ord := by dsimp only [G_ord]; omega
  -- Pre-state gate jet price `Cχ`
  obtain ⟨Cχ, hCχ1, hCχ_gate⟩ := prestate_nested_gate_jet_price n depth hgrade
  have hCχ0 : 0 ≤ Cχ := zero_le_one.trans hCχ1
  let H := prestateSlotMomentFactor atlas win
  have hH1 : 1 ≤ H := prestateSlotMomentFactor_ge_one atlas win
  let C_ratio : ℝ := 128 * Real.sqrt 2 / 33
  have hCrat0 : 0 ≤ C_ratio := by positivity
  -- Pre-state delayed Hermite solver constants (for `geoRef` constants `(s_scale^2 * cG, s_scale * G₀)`)
  have hcs_pos : 0 < (s_scale : ℝ) ^ 2 * cG := mul_pos (sq_pos_of_pos s_scale.property) hcG
  have hGs_nn : 0 ≤ (s_scale : ℝ) * G₀ := mul_nonneg s_scale.property.le hG₀
  obtain ⟨cost_d, feed_d, C_prof_max, hnc, hnf, hCpmax0, hiter⟩ :=
    exists_finite_delayed_hermite_iteration (M := M)
      j r depth G_ord hdepth2 hG1 floor cap_ang B_row I_row (freq : ℝ) Bβ
      ((s_scale : ℝ) ^ 2 * cG) ((s_scale : ℝ) * G₀) Cχ B_gram B_comp B_left H C_ratio
      hfloor hcap_ang hB0 hI0 (NNReal.coe_nonneg freq) hβ0 hcs_pos hGs_nn hCχ0 hBg0 hBc0 hBl0 hH1 hCrat0
  -- Scaled source multiplier `C_row_u := (√2)^L₂ * C_row` (to convert `d`-jet to `u`-jet via `u ≤ √2 * d`)
  let C_row_u : ℝ := (Real.sqrt 2) ^ L₂ * C_row
  have hCrow_u0 : 0 ≤ C_row_u := mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hCrow0
  let feed_eff : Fin (depth + 1) → ℝ := fun m ↦ feed_d m * (C_prof_max * C_row_u)
  have hnf_eff : ∀ m, 0 ≤ feed_eff m := fun m ↦ mul_nonneg (hnf m) (mul_nonneg hCpmax0 hCrow_u0)
  let unit_d := registeredTerminalDrive cost_d feed_d
  let K_slow : ℝ≥0 := prestateTotalDrivenSlowPrice j (criticalDim n - n) r m₀ i
    cG G₀ Cχ (freq : ℝ) Bβ B_row I_row C_row_u depth cost_d feed_eff
  let C_err : ℝ≥0 :=
    (max 0 (registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
      (2 * unit_d (depth + 1) * C_row_u * (src.coefficient : ℝ)))).toNNReal
  let entryCap : Pos := prestateBallRoomEntry atlas win r grade₀ B_row I_row
  refine ⟨K_slow, C_err, entryCap, ?_⟩
  intro site hatlas hwin hscale hexp16 henter hres rim phase wave U V Z G origin meshGrid cellIdx a
    o key k hk_pos hk_le horient x_exp hband hwave hdelta Host law body yc N₁ P metricEq stress
    j_slot c hc t cond hfreq hbeta registered ord t_row R₀ R_B F₀ E₀ hord paid w fitW scaleW geo
    z_pt toLattice hballP hballWin hballRim hpartSrc hpartBall hballGrid
    e L d row kU kV kZ extended src_val hRjet_d hIjet_d
  -- Align `site.atlas = atlas` and `site.window = win.window` cleanly
  have hwin_eq : (⟨site.window, site.closed, site.inside⟩ : MixedPriceGeometry site.atlas) =
      hatlas.symm ▸ win := by
    cases hatlas
    cases win with
    | mk ww wc wi =>
      simp only [MixedPriceGeometry.mk.injEq]
      exact hwin
  have hpar_eq : pricedGridParameters (κ := Key) (q := q) j dual basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates costBook = par := by
    cases hatlas
    have h1 : (⟨site.window, site.closed, site.inside⟩ : MixedPriceGeometry site.atlas) = win := by
      simpa using hwin_eq
    rw [h1]
  have hprices_eq : costBook.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀ = prices := by
    cases hatlas
    cases win with
    | mk ww wc wi =>
      dsimp only at hwin
      subst hwin
      rfl
  have hbook_eq : prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m₀ depthG rates
      (costBook.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
      (nativeGridCountRate idx n) = book := by
    rw [hprices_eq]
  have hentry_site : site.amplitude ≤
      (prestateBallRoomEntry site.atlas ⟨site.window, site.closed, site.inside⟩ r grade₀ B_row I_row : ℝ) := by
    cases hatlas
    have h1 : (⟨site.window, site.closed, site.inside⟩ : MixedPriceGeometry site.atlas) = win := by
      simpa using hwin_eq
    rw [h1]; exact henter
  have hH_site : prestateSlotMomentFactor site.atlas ⟨site.window, site.closed, site.inside⟩ = H := by
    cases hatlas
    have h1 : (⟨site.window, site.closed, site.inside⟩ : MixedPriceGeometry site.atlas) = win := by
      simpa using hwin_eq
    rw [h1]
  -- 1. Concrete clock `u`, scale `bχ`, and nested smooth gates `gate` from `slot_nested_gates_and_clock`
  obtain ⟨u, bχ, gate, _, hpulse, hd2_le_2u2, _, hd_le_s2u, hu_le_s2d, hd1, hu1, hw1,
      hd2_le_w, hubχ, huw, h2bχ_le_w2, hu_over_w, hu_over_bχ, hprojSmall,
      hgateReg, hgateComp, hgateSupp, hgateNested, hplateau, hgateJet⟩ :=
    slot_nested_gates_and_clock (depth := depth) site par grade₀ B_row I_row hgrade hCχ_gate
      hband c z_pt toLattice k hk_pos hk_le w scaleW hentry_site
  -- Geometric containment derived from `2 * bχ ≤ w / 2` and `hballP / hballWin / hballRim / hballGrid`
  let O_room : Set X := ball c (2 * (bχ : ℝ))
  let sample : Set X := closedBall c (bχ : ℝ)
  let room : Set M := e.symm '' sample
  have hcb2_sub_w2 : closedBall c (2 * (bχ : ℝ)) ⊆ closedBall c ((w : ℝ) / 2) :=
    closedBall_subset_closedBall h2bχ_le_w2
  have hcb1_sub_cb2 : sample ⊆ closedBall c (2 * (bχ : ℝ)) :=
    closedBall_subset_closedBall (by linarith [bχ.property])
  have hcb1_sub_w2 : sample ⊆ closedBall c ((w : ℝ) / 2) := hcb1_sub_cb2.trans hcb2_sub_w2
  have hcb2_P : closedBall c (2 * (bχ : ℝ)) ⊆ P.window ∩ e.target := hcb2_sub_w2.trans hballP
  have hcb2_win : closedBall c (2 * (bχ : ℝ)) ⊆ P.window := hcb2_P.trans inter_subset_left
  have hcb2_tgt : closedBall c (2 * (bχ : ℝ)) ⊆ e.target := hcb2_P.trans inter_subset_right
  have hO_cb2 : O_room ⊆ closedBall c (2 * (bχ : ℝ)) := ball_subset_closedBall
  have hO_P : O_room ⊆ P.window ∩ e.target := hO_cb2.trans hcb2_P
  have hO_tgt : O_room ⊆ e.target := hO_cb2.trans hcb2_tgt
  have hO_winM : e.symm '' O_room ⊆ site.window o :=
    (Set.image_mono (hO_cb2.trans hcb2_sub_w2)).trans hballWin
  have hcb2_rim : e.symm '' closedBall c (2 * (bχ : ℝ)) ⊆ rim.body o :=
    (Set.image_mono hcb2_sub_w2).trans hballRim
  have hsample_O : sample ⊆ O_room :=
    fun x hx ↦ mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith [bχ.property]))
  have hcompRoom : IsCompact room :=
    (isCompact_closedBall c (bχ : ℝ)).image_of_continuousOn
      (e.continuousOn_symm.mono (hcb1_sub_cb2.trans hcb2_tgt))
  have hgate_cb2 (m : ℕ) : tsupport (gate m) ⊆ closedBall c (2 * (bχ : ℝ)) :=
    (hgateSupp m).trans hcb1_sub_cb2
  have hgate_held (m : ℕ) : tsupport (gate m) ⊆ P.window ∩ e.target :=
    (hgate_cb2 m).trans hcb2_P
  have hgate_rim : e.symm '' tsupport (gate (depth + 1)) ⊆ rim.body o :=
    (Set.image_mono (hgate_cb2 (depth + 1))).trans hcb2_rim
  have hgate_room : e.symm '' tsupport (gate depth) ⊆ room := Set.image_mono (hgateSupp depth)
  -- Partition & ownerMask containment inside `closedBall z_pt radius ⊆ sample ⊆ O_room`
  have hmask_eq_img : tsupport (G.ownerMask (mixedGridCell G.labels a) o) =
      e '' tsupport (G.partition (mixedGridCell G.labels a)) :=
    (G.ownerMask_geometry (mixedGridCell G.labels a) o hpartSrc).1
  have hmask_rad : tsupport (G.ownerMask (mixedGridCell G.labels a) o) ⊆
      closedBall z_pt (2 * ((original_charged_chart_displacement_near site.atlas
        ⟨site.window, site.closed, site.inside⟩).choose_spec.2.choose *
          ((2 * ((n : ℝ) + 1)) * Real.sqrt (site.amplitude ^ blockExponent r)))) := by
    rw [hmask_eq_img]; exact hpartBall
  have hmask_sample : tsupport (G.ownerMask (mixedGridCell G.labels a) o) ⊆ sample :=
    fun x hx ↦ (hplateau x (hmask_rad hx)).2.1
  have hmask_cb2 : tsupport (G.ownerMask (mixedGridCell G.labels a) o) ⊆ closedBall c (2 * (bχ : ℝ)) :=
    hmask_sample.trans hcb1_sub_cb2
  have hmask_O : tsupport (G.ownerMask (mixedGridCell G.labels a) o) ⊆ O_room :=
    hmask_sample.trans hsample_O
  have hpartRoom : tsupport (G.partition (mixedGridCell G.labels a)) ⊆ room := by
    intro pt hpt
    have he_mem : e pt ∈ sample := hmask_sample (by rw [hmask_eq_img]; exact ⟨pt, hpt, rfl⟩)
    exact ⟨e pt, he_mem, e.left_inv (hpartSrc hpt)⟩
  have hgateFlat (m : ℕ) (x : X) (hx : x ∈ tsupport (G.ownerMask (mixedGridCell G.labels a) o)) :
      gate m x = 1 := (hplateau x (hmask_rad hx)).2.2 m
  have hgateFlat0 : ∀ y ∈ e.target, e.symm y ∈ tsupport (G.partition (mixedGridCell G.labels a)) →
      gate 0 y = 1 := by
    intro y hy hpt
    have hy_mask : y ∈ tsupport (G.ownerMask (mixedGridCell G.labels a) o) := by
      rw [hmask_eq_img]; exact ⟨e.symm y, hpt, e.right_inv hy⟩
    exact hgateFlat 0 y hy_mask
  have hmoment_mask : ∀ x ∈ tsupport (G.ownerMask (mixedGridCell G.labels a) o),
      dist x c ≤ H * Real.sqrt 2 * (u : ℝ) * site.amplitude ^ (-par.β) := by
    intro x hx
    have h1 := (hplateau x (hmask_rad hx)).1
    rwa [hH_site] at h1
  -- Phase germ & smoothness from `registered` + `hcb2_rim`
  let field := P.original j_slot
  let pt_ang := (c, field.offset c + P.samplingRadius • t.val)
  let ξ := field.frequency pt_ang
  let β := field.angular.right pt_ang
  let carrier := materialIntegerPhase row (L.phase o) (L.wavelength o)
  have haff_cb2 : ∀ x ∈ closedBall c (2 * (bχ : ℝ)), L.phase o key =ᶠ[𝓝 x] fun z ↦ ξ (z - c) := by
    intro x hx
    let ext := rim.affine site.center site.scale o ξ (-(ξ c))
    have hreg : L.phase o key = ext.phase ∘ (e.symm : X → M) := by
      change phase key ∘ (e.symm : X → M) = _; rw [registered]
    have hins : x ∈ (rim.localAffine site.center site.scale o ξ (-(ξ c))).body :=
      ⟨e.symm x, hcb2_rim ⟨x, hx, rfl⟩, e.right_inv (hcb2_tgt hx)⟩
    rw [hreg]
    refine (ext.body_germ hins).symm.trans ?_
    filter_upwards with z
    change ξ z + -(ξ c) = ξ (z - c)
    rw [map_sub, sub_eq_add_neg]
  have haff_O : ∀ x ∈ O_room, L.phase o key x = ξ (x - c) :=
    fun x hx ↦ (haff_cb2 x (hO_cb2 hx)).eq_of_nhds
  have hcarSm : ContDiffOn ℝ ∞ carrier (P.window ∩ e.target) :=
    (owner_harmonic_on_gates site rim phase wave o key ξ c d registered hwave k hk_pos u hpulse
      grade₀ hfreq).1.mono inter_subset_right
  -- 2. Construct `geoRef` automatically from `geo` + `paid` via `reference_hermite_geometry`!
  have hpaid_Ω : PurchasedNormalRowBounds N₁ (registeredStressCoordinateMetric n) ord
      (P.window ∩ e.target) t_row B_row I_row :=
    purchasedNormalRowBounds_mono paid inter_subset_left
  have hgeoRef_full :=
    reference_hermite_geometry site o N₁ (registeredStressCoordinateMetric n)
      (P.window ∩ e.target) (P.window ∩ e.target) (P.openWindow.inter e.open_target)
      Subset.rfl (inter_subset_left.trans P.inDomain) hpaid_Ω w fitW geo
  have hgeoRef_cb2 : PhysicalSourceRowGeometry j site.σ (site.reference ∘ (e.symm : X → M))
      N₁.frame (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
      (P.window ∩ e.target) (closedBall c (2 * (bχ : ℝ))) w 1 (hgrade 0 + 1)
      ((s_scale : ℝ) ^ 2 * cG) ((s_scale : ℝ) * G₀)
      ((∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead N₁.stress l‖) * B_row)
      (1 + I_row) 2 1 := by
    rw [← stress, ← hscale]
    exact physicalSourceRowGeometry_mono_sample_order hgeoRef_full hcb2_P hord
  -- 3. Convert raw folded source jets from `d` to `u` (`u ≤ √2 * d`)
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hsrc0 : 0 ≤ src_val := src.value_nonneg site.positive.le hδpos.le _ i.val
  have hM_ext0 : 0 ≤ C_row_u * src_val := mul_nonneg hCrow_u0 hsrc0
  have hRjet_u : ForcingJet L₂ u O_room (tsupport (G.ownerMask (mixedGridCell G.labels a) o))
      extended.1 (C_row_u * src_val) := by
    have h1 := hRjet_d.change_width_of_le_mul (B := Real.sqrt 2) (by norm_num) hu_le_s2d
    have h2 := h1.change_width (v := u) le_rfl hO_P Subset.rfl
    refine h2.increase (le_of_eq ?_)
    simp only [div_self u.property.ne', max_self, one_pow, one_mul, C_row_u]; ring
  have hIjet_u : ForcingJet L₂ u O_room (tsupport (G.ownerMask (mixedGridCell G.labels a) o))
      extended.2 (C_row_u * src_val) := by
    have h1 := hIjet_d.change_width_of_le_mul (B := Real.sqrt 2) (by norm_num) hu_le_s2d
    have h2 := h1.change_width (v := u) le_rfl hO_P Subset.rfl
    refine h2.increase (le_of_eq ?_)
    simp only [div_self u.property.ne', max_self, one_pow, one_mul, C_row_u]; ring
  obtain ⟨_, hmaskZero, _⟩ :=
    G.owner_masked_pair j (mixedGridCell G.labels a) o row gate hpartSrc hgateFlat0 hgateNested
  have hbeta_eta : (P_ord : ℝ) * par.β ≤ 2 * par.η :=
    pricedGridParameters_beta_eta_of_primaryCount_loss (q := q) j dual basis atlas win r m₀
      rawRates costBook P_ord hres
  -- 4. Run Deliverable 1 (`exists_finite_delayed_hermite_iteration`) to construct `(seed, inc, balance, A, B, a_cov, b_cov)`!
  obtain ⟨seed, inc, balance, A_all, B_all, a_cov, b_cov, hseedSum, hbal0, hinc_t1, hinc_t2,
      hseedEq, hprefZero, hbalSupp, hlink, hinject, hvisit, hprof⟩ :=
    hiter par P metricEq stress j_slot c hc t site.positive site.small cond hord paid w bχ u
      fitW hw1 huw hubχ hu1 hu_over_w hu_over_bχ hcb2_P hgeoRef_cb2 hfreq hbeta
      gate hgateReg hgateComp hgate_cb2 hgateNested hgateJet O_room isOpen_ball hO_P
      (G.ownerMask (mixedGridCell G.labels a) o) hmask_cb2 hmask_O hgateFlat
      extended.1 extended.2 hRjet_d.smooth hIjet_d.smooth hmaskZero hM_ext0 hRjet_u hIjet_u
      hmoment_mask hbeta_eta key k hk_pos (L.phase o) (L.wavelength o) c
      (by rw [show L.wavelength o key = wave key from rfl, hwave]; exact hpulse) haff_cb2
  -- 5. Run Deliverable 2B (`delayed_placement_to_ownerStrainError_on_ball`) with `B_tail₁ = B_tail₂ = 0`!
  let phys := field.angular.physical pt_ang (field.inside c hc t)
  let tests : Fin 2 → (N₁.row c).ker := fun l ↦ ⟨field.angular.left pt_ang l, (phys.2.1 l).1⟩
  let feed_M : Fin (depth + 1) → ℝ := fun m ↦ feed_d m * (C_row_u * src_val)
  have hnf_M : ∀ m, 0 ≤ feed_M m := fun m ↦ mul_nonneg (hnf m) hM_ext0
  have htail1 : ForcingJet grade₀ u univ univ (fun y ↦ inc (depth - 1) ((u : ℝ)⁻¹ • (y - c)))
      (0 * site.amplitude ^ registeredTerminalLateExponent par depth) := by
    rw [hinc_t1, zero_mul]
    exact ForcingJet.const (0 : (N₁.row c).ker →L[ℝ] ℂ) |>.increase (by simp)
  have htail2 : ForcingJet grade₀ u univ univ (fun y ↦ inc depth ((u : ℝ)⁻¹ • (y - c)))
      (0 * site.amplitude ^ registeredTerminalLateExponent par depth) := by
    rw [hinc_t2, zero_mul]
    exact ForcingJet.const (0 : (N₁.row c).ker →L[ℝ] ℂ) |>.increase (by simp)
  obtain ⟨U_edge, V_edge, hUsm, hVsm, hUsupp, hVsupp, hreps, hUsumSupp, hVsumSupp,
      hUsumSm, hVsumSm, err, hdef, herrJet⟩ :=
    delayed_placement_to_ownerStrainError_on_ball (depth := depth) j site par (by omega) rim o P
      metricEq stress paid grade₀ (by
        have hge := grade_le_rect2_snd grid hdepth2 (G_ord := G_ord)
        have hst1 := (registered_primary_orders grid (registeredPrimarySectionSlots grid) 7 G_ord (depth + 1)).2.2 1 (by omega)
        have hcap1 := (registered_primary_orders grid (registeredPrimarySectionSlots grid) 7 G_ord (depth + 1)).2.1 1
        dsimp only [grade₀, G_ord] at hge hord ⊢; omega)
      w fitW c bχ hcb2_win hcb2_tgt hprojSmall phase wave key ξ hfreq registered G
      (mixedGridCell G.labels a) k hk_pos hk_le d u hd1 hd2_le_w hwave hpulse hpartSrc β gate
      hgateReg hgateComp hgate_held hgateFlat0 hgateNested hgate_rim A_all B_all a_cov b_cov
      cost_d feed_M hnc hnf_M grid 7 G_ord grade₀ le_rfl (by dsimp only [G_ord]; omega) tests
      seed inc balance hgeoRef_full hcarSm hRjet_d.smooth hIjet_d.smooth hseedSum hbal0
      hseedEq hprefZero hbalSupp hlink hinject hvisit htail1 htail2
  -- 6. Run Section 1 (`driven_terminal_sum_slowPair_raw`) for the raw zero-`u` `SlowPair`!
  have hL2_ge : grade₀ + 3 ≤ L₂ := grade_le_rect2_snd grid hdepth2
  have hpow3_ge1 : (1 : ℝ) ≤ site.amplitude ^ (-(3 : ℝ) * par.η) := by
    rw [Real.rpow_neg site.positive.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos site.positive _)).mpr
      (Real.rpow_le_one site.positive.le site.small (by linarith [par.eta_pos]))
  have hRjet_O : ForcingJet (grade₀ + 3) u O_room O_room extended.1
      (C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) := by
    have hfull := forcingJet_of_vanish_off_tsupport isOpen_ball
      (fun x _ hx ↦ (hmaskZero x hx).1) hRjet_u
    have hdeg := hfull.change_width (v := u) hL2_ge Subset.rfl Subset.rfl
    refine hdeg.increase ?_
    simp only [div_self u.property.ne', max_self, one_pow, one_mul]
    calc
      C_row_u * src_val = C_row_u * (1 * src_val) := by ring
      _ ≤ C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow3_ge1 hsrc0) hCrow_u0
  have hIjet_O : ForcingJet (grade₀ + 3) u O_room O_room extended.2
      (C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val)) := by
    have hfull := forcingJet_of_vanish_off_tsupport isOpen_ball
      (fun x _ hx ↦ (hmaskZero x hx).2) hIjet_u
    have hdeg := hfull.change_width (v := u) hL2_ge Subset.rfl Subset.rfl
    refine hdeg.increase ?_
    simp only [div_self u.property.ne', max_self, one_pow, one_mul]
    calc
      C_row_u * src_val = C_row_u * (1 * src_val) := by ring
      _ ≤ C_row_u * (site.amplitude ^ (-(3 : ℝ) * par.η) * src_val) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow3_ge1 hsrc0) hCrow_u0
  let edgeBill : Fin (depth + 1) → ℝ := fun m ↦
    (registeredTerminalDrive cost_d feed_eff m.val + feed_eff m) *
      site.amplitude ^ (-(3 : ℝ) * par.η) * src_val
  have hprof_eff : ∀ m : Fin (depth + 1), ∀ deg ≤ hgrade m.val,
      RegisteredProfileCosts (hgrade m.val) deg (A_all m) (B_all m) (a_cov m) (b_cov m) (edgeBill m) := by
    intro m deg hdeg
    refine (hprof m deg hdeg).mono (le_of_eq ?_)
    have h1 : registeredTerminalDrive cost_d feed_M m.val = unit_d m.val * (C_row_u * src_val) :=
      registeredTerminalDrive_mul_right cost_d feed_d (C_row_u * src_val) m.val
    have h2 : registeredTerminalDrive cost_d feed_eff m.val = unit_d m.val * (C_prof_max * C_row_u) :=
      registeredTerminalDrive_mul_right cost_d feed_d (C_prof_max * C_row_u) m.val
    dsimp only [edgeBill, feed_M, feed_eff]
    rw [h1, h2]
    ring
  have hgradeGe : ∀ m : Fin (depth + 1), grade₀ + 2 + 1 ≤ hgrade m.val := by
    intro m
    have hmono : Monotone (registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) 7 G_ord) := by
      refine monotone_nat_of_le_succ fun l ↦ ?_
      have hst := (registered_primary_orders grid (registeredPrimarySectionSlots grid) 7 G_ord (l + 1)).2.2 0 (Nat.succ_pos l)
      have h1 : registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) 7 G_ord l + 1 ≤
          registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) 7 G_ord (l + 1) := by simpa using hst.2.2.2
      omega
    have h0 := hmono (Nat.zero_le (depth + 1 - m.val))
    simpa [hgrade, G_ord, registeredPrimaryOrder] using h0
  have hcut_O : ∀ m : Fin (depth + 1), ForcingJet (hgrade m.val + 1) bχ O_room O_room (gate m.val) Cχ :=
    fun m ↦ by
      simpa only [div_self bχ.property.ne', max_self, one_pow, one_mul] using
        (hgateJet m).change_width (v := bχ) le_rfl (subset_univ _) (subset_univ _)
  have hphaseEq : EqOn carrier (doubleVisitPhase u c ξ) O_room :=
    (materialIntegerPhase_single_orientations key k hk_pos (L.phase o) (L.wavelength o) u c ξ
      (by rw [show L.wavelength o key = wave key from rfl, hwave]; exact hpulse) haff_O).1
  have hoff0 : ∀ y ∈ P.window ∩ e.target, y ∉ tsupport (gate 0) → extended.1 y = 0 ∧ extended.2 y = 0 := by
    intro y _ hout
    have hmz : G.ownerMask (mixedGridCell G.labels a) o y = 0 := by
      by_contra hne
      exact hout (subset_tsupport (gate 0) ((hgateFlat 0 y (subset_tsupport _ hne)).trans_ne one_ne_zero))
    exact hmaskZero y hmz
  have hmet_c : N₁.metric c = registeredStressCoordinateMetric n := congrFun metricEq c
  have hreps_j : ∀ m : Fin (depth + 1),
      let first := fun (T : X → StrongDual ℝ S₀) (l : Fin (depth + 1)) ↦ if l = 0 then T else 0
      RegisteredSlotRepresentatives j (registeredStressCoordinateMetric n) site.σ
        (site.reference ∘ (e.symm : X → M)) N₁.frame
        (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n))) e
        (P.window ∩ e.target) (gate m.val) (ordinaryReturnCovectors c u β carrier (A_all m) (B_all m) (a_cov m) (b_cov m))
        carrier (first extended.1 m) (first extended.2 m) (U_edge m) (V_edge m) := by
    intro m; rw [← stress, ← hmet_c]; exact hreps m
  have hgeo_j : PhysicalSourceRowGeometry j site.slope (site.G ∘ (e.symm : X → M)) N₁.frame
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
      (P.window ∩ e.target) (P.window ∩ e.target) w 1 ord cG G₀ R₀ R_B F₀ E₀ := by
    rw [← stress]; exact geo
  have hgeoRef_j : PhysicalSourceRowGeometry j site.σ (site.reference ∘ (e.symm : X → M)) N₁.frame
      (fun _ ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E (criticalDim n - n)))
      (P.window ∩ e.target) (P.window ∩ e.target) w 1 ord ((site.scale : ℝ) ^ 2 * cG) ((site.scale : ℝ) * G₀)
      ((∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead N₁.stress l‖) * B_row) (1 + I_row) 2 1 := by
    rw [← stress]; exact hgeoRef_full
  have hord_slow : grade₀ + 2 + 2 ≤ ord := by
    have h0 := hgradeGe 0
    have hcap0 := (registered_primary_orders grid (registeredPrimarySectionSlots grid) 7 G_ord (depth + 1)).2.1 0
    omega
  have hslow_raw := driven_terminal_sum_slowPair_raw (J := grade₀ + 2) (depth := depth)
    par N₁ j (registeredStressCoordinateMetric n) c (P.inDomain hc) stress hmet_c
    hgeo_j hgeoRef_j (P.openWindow.inter e.open_target) inter_subset_right isOpen_ball hO_P hO_P
    (hO_P.trans (inter_subset_left.trans P.inDomain)) hO_P hord_slow hubχ huw hu1 fitW hcG hG₀
    hpaid_Ω β ξ hbeta hfreq carrier hcarSm hphaseEq extended.1 extended.2 hRjet_d.smooth hIjet_d.smooth
    gate (hgateComp 0) (hgate_held 0) (hgateReg 0).contDiffOn hoff0 hgrade hgradeGe hcut_O
    A_all B_all a_cov b_cov cost_d feed_eff hnc hnf_eff hsrc0 hCrow_u0 hRjet_O hIjet_O
    edgeBill (fun _ ↦ le_rfl) hprof_eff U_edge V_edge hUsm hVsm (hUsupp 0) (hVsupp 0) hreps_j
  have hKtot_le :
      registeredFineSlowLiftPrice j (criticalDim n - n) (grade₀ + 3) cG G₀ Cχ (freq : ℝ) Bβ B_row I_row *
          (∑ m : Fin (depth + 1), (registeredTerminalDrive cost_d feed_eff m.val + feed_eff m)) +
        forcedNormalLiftPrice (criticalDim n - n) (grade₀ + 3) B_row I_row * C_row_u ≤
      (K_slow : ℝ) := by
    dsimp only [K_slow, prestateTotalDrivenSlowPrice, prestateDrivenSlowPrice, grade₀, depthG]
    push_cast
    rw [Real.coe_toNNReal _ (le_max_left 0 _), Real.coe_toNNReal _ (le_max_left 0 _)]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)
  have hslow : SlowPair (grade₀ + 2) u c ξ O_room
      ((∑ m, U_edge m) ∘ (e.symm : X → M)) ((∑ m, V_edge m) ∘ (e.symm : X → M))
      ((K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * (par.β + par.η)) * src_val) / (u : ℝ) ^ 3) :=
    hslow_raw.increase (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKtot_le (mul_nonneg (Real.rpow_nonneg site.positive.le _) hsrc0))
      (pow_nonneg u.property.le 3))
  -- 7. Upgrade error jet bound from `2 * unit_M (depth + 1) * h ^ γ` to `(C_err : ℝ) * h ^ γ_err`!
  have herr_le :
      registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
          ((2 * registeredTerminalDrive cost_d feed_M (depth + 1) + 0 + 0) *
            site.amplitude ^ registeredTerminalLateExponent par depth) ≤
      (C_err : ℝ) * site.amplitude ^ γ_err := by
    have hmulM : registeredTerminalDrive cost_d feed_M (depth + 1) =
        unit_d (depth + 1) * (C_row_u * src_val) :=
      registeredTerminalDrive_mul_right cost_d feed_d (C_row_u * src_val) (depth + 1)
    have hδ_pow : site.δ ^ (-(3 : ℝ) * (i.val : ℝ) / 2) =
        site.amplitude ^ (-(3 * (i.val : ℝ) / 2) * site.exponent) := by
      change (site.amplitude ^ site.exponent) ^ (-(3 : ℝ) * (i.val : ℝ) / 2) = _
      rw [← Real.rpow_mul site.positive.le]; congr 1; ring
    have hsrc_eq : src_val * site.amplitude ^ registeredTerminalLateExponent par depth =
        (src.coefficient : ℝ) *
          site.amplitude ^ (registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
            (3 * (i.val : ℝ) / 2) * site.exponent) := by
      dsimp only [src_val, ForcingSeedRate.value]
      rw [hδ_pow, mul_assoc, mul_assoc, ← Real.rpow_add site.positive, ← Real.rpow_add site.positive]
      congr 2; ring
    have hpow_le :
        site.amplitude ^ (registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
            (3 * (i.val : ℝ) / 2) * site.exponent) ≤
        site.amplitude ^ γ_err := by
      apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      dsimp only [γ_err]
      have h1 : (3 * (i.val : ℝ) / 2) * site.exponent ≤ (3 * (i.val : ℝ) / 2) * (1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left hexp16 (by positivity)
      linarith
    have hread0 : 0 ≤ registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) :=
      owner_reader_prepaid j grade₀ B_row I_row (freq : ℝ)
    have hunit0 : 0 ≤ unit_d (depth + 1) :=
      (registered_terminal_driven_balance par cost_d feed_d hnc hnf).1 (depth + 1)
    have hcoeff_le :
        registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
            (2 * unit_d (depth + 1) * C_row_u * (src.coefficient : ℝ)) ≤
        (C_err : ℝ) := by
      dsimp only [C_err]
      rw [Real.coe_toNNReal _ (le_max_left 0 _)]
      exact le_max_right _ _
    have hrew :
        registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
            ((2 * registeredTerminalDrive cost_d feed_M (depth + 1) + 0 + 0) *
              site.amplitude ^ registeredTerminalLateExponent par depth) =
        (registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
            (2 * unit_d (depth + 1) * C_row_u * (src.coefficient : ℝ))) *
          site.amplitude ^ (registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
            (3 * (i.val : ℝ) / 2) * site.exponent) := by
      rw [hmulM, add_zero, add_zero]
      calc
        registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
            (2 * (unit_d (depth + 1) * (C_row_u * src_val)) *
              site.amplitude ^ registeredTerminalLateExponent par depth)
          = registeredTerminalReaderPrice j (ownerResidualPrice n grade₀ B_row I_row (freq : ℝ)) *
              (2 * unit_d (depth + 1) * C_row_u *
                (src_val * site.amplitude ^ registeredTerminalLateExponent par depth)) := by ring
        _ = _ := by rw [hsrc_eq]; ring
    rw [hrew]
    exact mul_le_mul hcoeff_le hpow_le (Real.rpow_nonneg site.positive.le _) (NNReal.coe_nonneg C_err)
  -- 8. Assemble `RawDrivenOwnerSolve`!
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
    hclock := hdelta.trans hd2_le_2u2
    center := c
    ξ := ξ
    hfreq := hfreq
    domain := O_room
    sample := sample
    room := room
    openDomain := isOpen_ball
    sampleSub := hsample_O
    targetSub := hO_tgt
    compactRoom := hcompRoom
    partInRoom := hpartRoom
    roomInSample := Subset.rfl
    domainInWindow := hO_winM
    roomInBall := fun y hy ↦ hballGrid y (Set.image_mono hcb1_sub_w2 hy)
    affinePhase := haff_O
    posMode := ⟨∑ m, U_edge m, ∑ m, V_edge m, hUsumSm⟩
    imagSmooth := hVsumSm
    modeSupp := union_subset (hUsumSupp.trans hgate_room) (hVsumSupp.trans hgate_room)
    slowEnvelope := by
      dsimp only
      rw [hpar_eq, hbook_eq]
      exact hslow
    ownerStrainError := ⟨err, hdef, herrJet.increase herr_le⟩
  }⟩

omit [DecidableEq Cut] in
/-- **Regime B Compatibility Bridge**:
Converts any `RawDrivenOwnerSolve` into Round 3's `UnscaledDrivenOwnerSolve` whenever the caller
supplies an extra `(d : ℝ)` factor on the source (using `d ≤ √2 * u ≤ 2 * u`). -/
theorem rawDrivenOwnerSolve_to_unscaled_of_d_factor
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
    (S₁ : RawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx freq K_slow C_err γ_err a)
    (hscaled :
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
      SlowPair (grade₀ + 2) S₁.u S₁.center S₁.ξ S₁.domain
        (S₁.posMode.realField ∘ ((site.chart S₁.owner).symm : X → M))
        (S₁.posMode.imagField ∘ ((site.chart S₁.owner).symm : X → M))
        ((S₁.d : ℝ) * ((K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
          src.value site.amplitude site.δ tau i.val) / (S₁.u : ℝ) ^ 3))) :
    Nonempty (UnscaledDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
      origin mesh cellIdx freq (2 * K_slow) C_err γ_err a) := by
  have hd_le_2u : (S₁.d : ℝ) ≤ 2 * (S₁.u : ℝ) := by
    have hk4 : (S₁.k : ℝ) ≤ 4 := by exact_mod_cast S₁.hk_le
    have hsq : (S₁.d : ℝ) ^ 2 ≤ (2 * (S₁.u : ℝ)) ^ 2 := by
      have h1 : 2 * (S₁.d : ℝ) ^ 2 ≤ 4 * (S₁.u : ℝ) ^ 2 := by
        rw [← S₁.hpulse]; exact mul_le_mul_of_nonneg_right hk4 (sq_nonneg _)
      nlinarith [sq_nonneg (S₁.u : ℝ)]
    exact (sq_le_sq₀ S₁.d.property.le (mul_nonneg (by norm_num) S₁.u.property.le)).mp hsq
  have hslow :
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
      SlowPair (grade₀ + 2) S₁.u S₁.center S₁.ξ S₁.domain
        (S₁.posMode.realField ∘ ((site.chart S₁.owner).symm : X → M))
        (S₁.posMode.imagField ∘ ((site.chart S₁.owner).symm : X → M))
        (((2 * K_slow : ℝ≥0) : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
          src.value site.amplitude site.δ tau i.val) / (S₁.u : ℝ) ^ 2) := by
    refine hscaled.increase ?_
    have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
    have hnn : 0 ≤ (K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * _) *
        (((prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M) j dual basis m₀
          (nativeGridFeedbackDepth n r) (fun t ↦ (rawRates t).buffered)
          (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
          (nativeGridCountRate idx n)).1 i).positiveRate).value site.amplitude site.δ _ i.val) :=
      mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (Real.rpow_nonneg site.positive.le _)
        (ForcingSeedRate.value_nonneg _ site.positive.le hδpos.le _ i.val))
    push_cast
    calc
      (S₁.d : ℝ) * (_ / (S₁.u : ℝ) ^ 3) ≤ (2 * (S₁.u : ℝ)) * (_ / (S₁.u : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hd_le_2u (div_nonneg hnn (pow_nonneg S₁.u.property.le 3))
      _ = _ := by field_simp [S₁.u.property.ne']; ring
  exact ⟨{
    owner := S₁.owner, key := S₁.key, k := S₁.k, hk_pos := S₁.hk_pos, hk_le := S₁.hk_le,
    orient := S₁.orient, d := S₁.d, u := S₁.u, hd1 := S₁.hd1, hu1 := S₁.hu1,
    hwave := S₁.hwave, hdelta := S₁.hdelta, hpulse := S₁.hpulse, hclock := S₁.hclock,
    center := S₁.center, ξ := S₁.ξ, hfreq := S₁.hfreq, domain := S₁.domain, sample := S₁.sample,
    room := S₁.room, openDomain := S₁.openDomain, sampleSub := S₁.sampleSub,
    targetSub := S₁.targetSub, compactRoom := S₁.compactRoom, partInRoom := S₁.partInRoom,
    roomInSample := S₁.roomInSample, domainInWindow := S₁.domainInWindow,
    roomInBall := S₁.roomInBall, affinePhase := S₁.affinePhase, posMode := S₁.posMode,
    imagSmooth := S₁.imagSmooth, modeSupp := S₁.modeSupp, slowEnvelope := hslow,
    ownerStrainError := S₁.ownerStrainError
  }⟩

/-! ### 4.5 End-to-End Downstream Consumers (`history_complete_split` at `i : Fin 3` & `HistoryHarmonicReceipts` at `t : Fin 2`) -/

omit [BoundarylessManifold IM M] in
/-- **REGIME C END-TO-END CONSUMER 1: Complete Single-Letter Package for `history_complete_split` (`i : Fin 3`)**.
Consumes `RawDrivenOwnerSolve` (true zero-`u` raw folded sources!) and discharges ALL 5 single-letter
obligations of `history_complete_split` at stages `i = 0, 1, 2` via `raw_movement_bill_of_margin`
(`u^(-3) ≤ 3 * δ^(-3/2)`). -/
theorem raw_driven_harmonic_complete_split_package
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
      RawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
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
  let speedRaw : ℝ := (K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
    src.value site.amplitude site.δ tau i.val)
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  let u_eff : ℝ := Real.sqrt (site.δ / 2)
  have hu_eff_pos : 0 < u_eff := Real.sqrt_pos.mpr (by positivity)
  have hu_eff_sq : u_eff ^ 2 = site.δ / 2 := Real.sq_sqrt (by positivity)
  -- Uniform slot-independent upper bound `speedRaw / u_eff ^ 3` (since `u_eff ≤ S₁.u` for every slot!)
  let priceMov : ℝ := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq *
    (speedRaw / u_eff ^ 3)
  let priceErr : ℝ := forcingTransitionPrice (site.transition grade₀) grade₀ *
    ((C_err : ℝ) * site.amplitude ^ γ_err)
  have hT_ge : 1 ≤ site.transition grade₀ :=
    (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside grade₀).1
  have hT0 : 0 ≤ site.transition grade₀ := zero_le_one.trans hT_ge
  have hCmov0 : 0 ≤ harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ) :=
    mul_nonneg (harmonicObservedMovementFactor_nonneg grade₀ hT0 freq) (NNReal.coe_nonneg K_slow)
  have hCtr0 : 0 ≤ forcingTransitionPrice (site.transition grade₀) grade₀ :=
    transport_price_nn site grade₀
  have hτ0 : 0 ≤ tau := add_nonneg par.beta_pos.le par.eta_pos.le
  have hspeedRaw0 : 0 ≤ speedRaw :=
    mul_nonneg (NNReal.coe_nonneg K_slow) (mul_nonneg (Real.rpow_nonneg site.positive.le _)
      (src.value_nonneg site.positive.le hδpos.le tau i.val))
  have hpm0 : 0 ≤ priceMov :=
    mul_nonneg (harmonicObservedMovementFactor_nonneg grade₀ hT0 freq)
      (div_nonneg hspeedRaw0 (pow_nonneg hu_eff_pos.le 3))
  have hpe0 : 0 ≤ priceErr :=
    mul_nonneg hCtr0 (mul_nonneg (NNReal.coe_nonneg C_err) (Real.rpow_nonneg site.positive.le _))
  let p : Fin G.count → QuarticModeField n M := fun a ↦
    if ha : single a then (solves a ha).orientedMode else ⟨0, 0, contMDiff_const⟩
  let carrierFn : idx → Fin G.count → X → ℂ := fun b a ↦
    if ha : single a then
      materialIntegerPhase (Finsupp.single (solves a ha).key (solves a ha).k)
        (live.phase b) (live.wavelength b)
    else fun _ ↦ 1
  let principalFn : idx → Fin G.count → X → X → X → ℂ := fun b a v₁ v₂ z ↦
    if ha : single a then
      let S₁ := solves a ha
      let row := Finsupp.single S₁.key S₁.k
      let e := live.chart S₁.owner
      let ob := live.chart b
      let c := mixedGridCell G.labels a
      let mask := fun y : X ↦ G.partition c (e.symm y)
      let car := fun W : MixedPhysicalWeight Key n M ↦
        W.carriers (live.phase S₁.owner) (live.wavelength S₁.owner)
      let rows := quarticFoldedSourceRows j (car U) (car V) (car Z) e e row i mask
      let ownCarrier := materialIntegerPhase row (live.phase S₁.owner) (live.wavelength S₁.owner)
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
        if ha : single a then if (site.chart b).symm z ∈ (solves a ha).room then priceMov else 0
        else 0
      meanError := fun _ _ _ ↦ 0
      packetError := fun b z _ a ↦
        if ha : single a then if (site.chart b).symm z ∈ (solves a ha).room then priceErr else 0
        else 0 }
  have hroom_geo : ∀ (a : Fin G.count) (ha : single a),
      let S₁ := solves a ha
      S₁.room ⊆ site.window S₁.owner ∧
      S₁.room ⊆ (site.chart S₁.owner).source ∧
      (site.chart S₁.owner) '' S₁.room ⊆ S₁.domain := by
    intro a ha S₁
    have hwin : S₁.room ⊆ site.window S₁.owner :=
      S₁.roomInSample.trans ((Set.image_mono S₁.sampleSub).trans S₁.domainInWindow)
    have hsrc : S₁.room ⊆ (site.chart S₁.owner).source := hwin.trans (site.inside S₁.owner)
    have hdom : (site.chart S₁.owner) '' S₁.room ⊆ S₁.domain := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := S₁.roomInSample hy
      have hxDom : x ∈ S₁.domain := S₁.sampleSub hx
      rwa [(site.chart S₁.owner).right_inv (S₁.targetSub hxDom)]
    exact ⟨hwin, hsrc, hdom⟩
  have hsingle_and_imag : ∀ (a : Fin G.count) (ha : single a),
      G.reads harm a ∧
      harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a) ∧
      ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).imagField (harm.packetValue b z a) := by
    intro a ha
    let S₁ := solves a ha
    let row := Finsupp.single S₁.key S₁.k
    obtain ⟨hwin, hsrc, hdom⟩ := hroom_geo a ha
    obtain ⟨hre_eq, him_eq, _, _⟩ := S₁.orientedMode_fields
    have hp_eq : p a = S₁.orientedMode := dite_eq_left ha
    have hc_nz : ∀ b z, harm.carrier b a z ≠ 0 := by
      intro b z
      simp only [harm, carrierFn, dite_eq_left ha]
      exact norm_ne_zero_iff.mp
        ((materialIntegerPhase_unit row (live.phase b) (live.wavelength b) z).trans_ne one_ne_zero)
    have hread : G.reads harm a := by
      intro b z hz v₁ v₂
      have hsr := (signed_receiver_principal j site phase wave G a S₁.owner row S₁.orient S₁.room
        S₁.partInRoom hsrc).2 b z hz v₁ v₂
      have hmul : harm.carrier b a z * harm.principal b a v₁ v₂ z =
          observedIntegerCarrier (live.chart S₁.owner) (live.chart b) (live.chart S₁.owner).target
            (materialIntegerPhase row (live.phase S₁.owner) (live.wavelength S₁.owner)) z *
          observedIntegerPrincipal (live.chart S₁.owner) (live.chart b) (live.chart S₁.owner).target
            (integerReturnPrincipal j
              (quarticFoldedSourceRows j
                (U.carriers (live.phase S₁.owner) (live.wavelength S₁.owner))
                (V.carriers (live.phase S₁.owner) (live.wavelength S₁.owner))
                (Z.carriers (live.phase S₁.owner) (live.wavelength S₁.owner))
                (live.chart S₁.owner) (live.chart S₁.owner) row i
                (fun y ↦ G.partition (mixedGridCell G.labels a) ((live.chart S₁.owner).symm y))))
            v₁ v₂ z := by
        simp only [harm, principalFn, dite_eq_left ha]
        rw [← mul_assoc, mul_inv_cancel₀ (hc_nz b z), one_mul]
      rw [hmul]; exact hsr
    have hu_eff_le : u_eff ≤ (S₁.u : ℝ) := by
      have hsq : u_eff ^ 2 ≤ (S₁.u : ℝ) ^ 2 := by rw [hu_eff_sq]; linarith [S₁.hclock]
      exact (sq_le_sq₀ hu_eff_pos.le S₁.u.property.le).mp hsq
    have hspeed_le : speedRaw / (S₁.u : ℝ) ^ 3 ≤ speedRaw / u_eff ^ 3 :=
      div_le_div_of_nonneg_left hspeedRaw0 (pow_pos hu_eff_pos 3)
        (pow_le_pow_left₀ hu_eff_pos.le hu_eff_le 3)
    have hslow_up := S₁.slowEnvelope.increase hspeed_le
    have hnat_pos := slowPair_to_observed_native site S₁.owner S₁.posMode S₁.imagSmooth
      S₁.hu1 S₁.hclock S₁.hfreq S₁.openDomain S₁.modeSupp hwin hdom
      (div_nonneg hspeedRaw0 (pow_nonneg hu_eff_pos.le 3)) hslow_up
    have hnat : ∀ b z, z ∈ site.obs b →
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).realField (harm.packetValue b z a) ∧
        NativePacketBound (site.chart b) z (grade₀ + 2) site.δ (p a).imagField (harm.packetValue b z a) := by
      intro b z hz
      obtain ⟨hR, hI⟩ := hnat_pos b z hz
      have hpv : harm.packetValue b z a =
          if (site.chart b).symm z ∈ S₁.room then priceMov else 0 := by
        dsimp only [harm, S₁]; rw [dite_eq_left ha]
      rw [hpv, hp_eq, hre_eq]
      refine ⟨hR, ?_⟩
      rw [him_eq]
      by_cases hpos : mixedGridLabel G.labels a = Finsupp.single S₁.key S₁.k
      · rw [ite_eq_left hpos]; exact hI
      · rw [ite_eq_right hpos]
        exact hI.registered_neg (nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz)
    obtain ⟨err, hdef, herrJet⟩ := S₁.ownerStrainError
    have hready : harm.ModeReady site.chart site.obs site.reference site.σ site.δ grade₀ a (p a) := by
      intro b z hz
      refine ⟨(hnat b z hz).1, ?_⟩
      intro deg hdeg v₁ v₂
      have hw_ne : harm.wavelength a ≠ 0 := by
        simp only [harm, dite_eq_left ha]; exact pow_ne_zero 2 S₁.u.property.ne'
      by_cases hmem : (site.chart b).symm z ∈ S₁.room
      · have hpe : harm.packetError b z deg a = priceErr := by
          dsimp only [harm, S₁]; rw [dite_eq_left ha, ite_eq_left hmem]
        have hgerm_pos := owner_strain_pullback_to_modeGerm j site phase wave (i := i)
          S₁.owner row (fun y ↦ G.partition (mixedGridCell G.labels a) ((site.chart S₁.owner).symm y))
          S₁.posMode S₁.hd1 S₁.hdelta hw_ne S₁.openDomain S₁.targetSub hwin hdom
          err hdef herrJet b z hz hmem deg hdeg v₁ v₂
        rw [hpe]
        have hc_eq : harm.carrier b a = materialIntegerPhase row (live.phase b) (live.wavelength b) := by
          funext y; dsimp only [harm, carrierFn, row, S₁]; rw [dite_eq_left ha]
        have hpr_eq : harm.principal b a v₁ v₂ = fun y ↦
            (materialIntegerPhase row (live.phase b) (live.wavelength b) y)⁻¹ *
              (observedIntegerCarrier (live.chart S₁.owner) (live.chart b) (live.chart S₁.owner).target
                (materialIntegerPhase row (live.phase S₁.owner) (live.wavelength S₁.owner)) y *
              observedIntegerPrincipal (live.chart S₁.owner) (live.chart b) (live.chart S₁.owner).target
                (integerReturnPrincipal j
                  (quarticFoldedSourceRows j
                    (U.carriers (live.phase S₁.owner) (live.wavelength S₁.owner))
                    (V.carriers (live.phase S₁.owner) (live.wavelength S₁.owner))
                    (Z.carriers (live.phase S₁.owner) (live.wavelength S₁.owner))
                    (live.chart S₁.owner) (live.chart S₁.owner) row i
                    (fun t ↦ G.partition (mixedGridCell G.labels a) ((live.chart S₁.owner).symm t))))
                v₁ v₂ y) := by
          funext y; dsimp only [harm, principalFn, carrierFn, row, S₁]; rw [dite_eq_left ha, dite_eq_left ha]
        rw [hc_eq, hpr_eq]
        obtain ⟨g⟩ := hgerm_pos
        exact g.registered_change_imag (W := p a) (by rw [hp_eq, hre_eq])
          (mul_ne_zero site.scale.property.ne' site.slope_ne) hw_ne
      · have hpe : harm.packetError b z deg a = 0 := by
          dsimp only [harm, S₁]; rw [dite_eq_left ha, ite_eq_right hmem]
        rw [hpe, zero_mul]
        let ob := site.chart b
        have hz_tgt : z ∈ ob.target :=
          nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff b) _ _ hz
        refine QuarticModeGerm.of_registered_real_error (p a) site.reference ob v₁ v₂ z deg
          site.σ site.δ (harm.wavelength a) 0 (harm.carrier b a) (harm.principal b a v₁ v₂)
          (mul_ne_zero site.scale.property.ne' site.slope_ne) hw_ne hz_tgt (fun y _ ↦ hc_nz b y) ?_
        let O := ob.target ∩ (ob.symm : X → M) ⁻¹' S₁.roomᶜ
        have opO : IsOpen O := ob.isOpen_inter_preimage_symm S₁.compactRoom.isClosed.isOpen_compl
        have hzO : z ∈ O := ⟨hz_tgt, hmem⟩
        have hzero : EqOn (fun y ↦
            deriv (fun t : ℝ ↦ quarticPacketComponent ob v₁ v₂
              (inducedMetric (I := IM) (fun x ↦ site.reference x + t • (p a).realField x)) y) 0 / site.σ -
            (harm.carrier b a y * harm.principal b a v₁ v₂ y).re) 0 O := by
          intro y hy
          have hout : ob.symm y ∉ tsupport (p a).realField := by
            rw [hp_eq, hre_eq]; exact fun h ↦ hy.2 (S₁.modeSupp (Or.inl h))
          have hpart : G.partition (mixedGridCell G.labels a) (ob.symm y) = 0 := by
            by_contra hne
            exact hy.2 (S₁.partInRoom (subset_tsupport (G.partition (mixedGridCell G.labels a) : M → ℝ) hne))
          have hvan : deriv (fun t : ℝ ↦ quarticPacketComponent ob v₁ v₂
              (inducedMetric (I := IM) (fun x ↦ site.reference x + t • (p a).realField x)) y) 0 = 0 :=
            quarticMetricPath_off_support site.reference (p a).realField (ob.symm y) hout
              (inverseChartTangent ob y v₁) (inverseChartTangent ob y v₂)
          have hent : ∀ s t : X, G.entry a b y s t = 0 := fun s t ↦ by
            dsimp only [RegisteredGridSpectrum.entry, MixedPhysicalSite.withMaterialPhases]
            change G.partition (mixedGridCell G.labels a) (ob.symm y) * _ = 0
            rw [hpart, zero_mul]
          change deriv _ 0 / site.σ - (harm.carrier b a y * harm.principal b a v₁ v₂ y).re = 0
          rw [hvan, hread b y hy.1 v₁ v₂, hent v₁ v₂, hent v₂ v₁]; simp
        have hreg0 : ContDiffWithinAt ℝ deg (0 : X → ℝ) O z := contDiffWithinAt_const
        refine ⟨⟨O, opO, hzO, hreg0.congr_of_mem (fun _ hy ↦ hzero hy) hzO, ?_⟩⟩
        rw [hzero.iteratedFDerivWithin (𝕜 := ℝ) deg hzO, iteratedFDerivWithin_zero]; simp
    exact ⟨hread, hready, fun b z hz ↦ (hnat b z hz).2⟩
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
        · intro a ha; exact (Finset.mem_filter.mp ha).2.choose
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
      have heq : (∑ a ∈ Finset.univ.filter single, harm.packetValue b z a) = ∑ a ∈ active, priceMov := by
        symm
        calc
          ∑ a ∈ active, priceMov = ∑ a ∈ active, harm.packetValue b z a := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            obtain ⟨hsing, hmem⟩ := (Finset.mem_filter.mp ha).2
            dsimp only [harm]; rw [dite_eq_left hsing, ite_eq_left hmem]
          _ = ∑ a ∈ Finset.univ.filter single, harm.packetValue b z a := by
            refine Finset.sum_subset hact_sub fun a ha hnot ↦ ?_
            have hsing : single a := (Finset.mem_filter.mp ha).2
            have hmem : x ∉ (solves a hsing).room := fun h ↦
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsing, h⟩)
            dsimp only [harm]; rw [dite_eq_left hsing, ite_eq_right hmem]
      rw [heq, Finset.sum_const, nsmul_eq_mul]
    have hsum_err : ∀ deg, (∑ a ∈ Finset.univ.filter single, harm.packetError b z deg a) =
        (active.card : ℝ) * priceErr := by
      intro deg
      have heq : (∑ a ∈ Finset.univ.filter single, harm.packetError b z deg a) = ∑ a ∈ active, priceErr := by
        symm
        calc
          ∑ a ∈ active, priceErr = ∑ a ∈ active, harm.packetError b z deg a := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            obtain ⟨hsing, hmem⟩ := (Finset.mem_filter.mp ha).2
            dsimp only [harm]; rw [dite_eq_left hsing, ite_eq_left hmem]
          _ = ∑ a ∈ Finset.univ.filter single, harm.packetError b z deg a := by
            refine Finset.sum_subset hact_sub fun a ha hnot ↦ ?_
            have hsing : single a := (Finset.mem_filter.mp ha).2
            have hmem : x ∉ (solves a hsing).room := fun h ↦
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsing, h⟩)
            dsimp only [harm]; rw [dite_eq_left hsing, ite_eq_right hmem]
      rw [heq, Finset.sum_const, nsmul_eq_mul]
    let inv := nativeGridParameterLoss (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis r m₀ rates prices (nativeGridCountRate idx n)
    let Ktot := feedbackLossTotal Finset.univ inv
    have hK0 : 0 ≤ Ktot := feedbackLossTotal_nonneg _ _
    have hLsum_le : ((cntRate.loss : ℝ) + (src.loss : ℝ)) ≤ Ktot := by
      apply le_trans _ (feedbackLossTotal_term Finset.univ inv (Finset.mem_univ i))
      dsimp only [inv, nativeGridParameterLoss]
      have hcl : (cntRate.loss : ℝ) = (prices.primaryCount.loss : ℝ) := by
        change ((0 + prices.primaryCount.loss : ℝ≥0) : ℝ) = _; rw [zero_add]
      have hsl : (src.loss : ℝ) = ((book.1 i).loss : ℝ) := rfl
      have h1le : (1 : ℝ) ≤ ((i.val + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i.val + 2 by omega)
      rw [hcl, hsl]; nlinarith only [h1le, prices.primaryCount.loss.property]
    have hLfee : ((cntRate.loss : ℝ) + (src.loss : ℝ)) * tau ≤ blockExponent r / 160 :=
      (mul_le_mul_of_nonneg_right hLsum_le hτ0).trans
        (physicalSamplingParameters_stage_total_fee n r Ktot hK0)
    have hmargin := harmonic_movement_exponent_margin par hLfee (le_rfl : (3 : ℝ) ≤ 3)
    have hmovGate' : (3 * (cntRate.coefficient : ℝ) *
        (harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)) *
        (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1 := hmovGate
    have herrGate' : ((cntRate.coefficient : ℝ) *
        forcingTransitionPrice (site.transition grade₀) grade₀ * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * tau) ≤ 1 := herrGate
    constructor
    · rw [hsum_mov]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hpm0)
        (pow_nonneg (Real.sqrt_nonneg _) _)).trans ?_
      have hclock_eff : site.δ ≤ 2 * u_eff ^ 2 := by rw [hu_eff_sq]; linarith
      have hstep := raw_movement_bill_of_margin (i := i)
        site.positive site.small hδpos hu_eff_pos hclock_eff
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

omit [CompactSpace M] [BoundarylessManifold IM M] [DecidableEq Cut] in
/-- **REGIME C END-TO-END CONSUMER 2: `HistoryHarmonicReceipts` Producer (`t : Fin 2`)**.
Uses the EXACT identity `(u : ℝ)^3 * (fee / (u : ℝ)^3) = fee`! Produces
`HistoryHarmonicReceipts ... (prestateHarmonicFixed n r m₀ t freq K_slow) prestateDrivenGrowth`
with `growth = 3`, plugging DIRECTLY into `history_fine_return_read`,
`Neon2UnifiedBudgetBridge.exists_unified_fourth_budget_cap`, and `Neon2TwoTierUnifiedBudget`! -/
theorem raw_driven_harmonic_receipts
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
      RawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx freq K_slow C_err γ_err b)
    (hp : ∀ b (hb : (mixedGridLabel G.labels b).support.card ≤ 1), p b = (solves b hb).orientedMode) :
    HistoryHarmonicReceipts j dual basis site phase wave r m₀ rawRates cost A
      origin mesh cellIdx (prestateHarmonicFixed n r m₀ t freq K_slow) prestateDrivenGrowth := by
  intro a ha
  dsimp only
  obtain ⟨b, hcell, hlab, hmode, _⟩ := retained a ha
  have hb : (mixedGridLabel G.labels b).support.card ≤ 1 := hlab ▸ ha
  let S₁ := solves b hb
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
  let speedRaw : ℝ := (K_slow : ℝ) * (site.amplitude ^ (-(3 : ℝ) * tau) *
    src.value site.amplitude site.δ tau t.val)
  let speed : ℝ := speedRaw / (S₁.u : ℝ) ^ 3
  let fee : ℝ := (harmonicVelocityFactor grade₀ freq : ℝ) * speed
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hspeedRaw0 : 0 ≤ speedRaw :=
    mul_nonneg (NNReal.coe_nonneg K_slow) (mul_nonneg (Real.rpow_nonneg site.positive.le _)
      (src.value_nonneg site.positive.le hδpos.le tau t.val))
  have hspeed0 : 0 ≤ speed := div_nonneg hspeedRaw0 (pow_nonneg S₁.u.property.le 3)
  have hre_eq : A.output.weight.realField a = S₁.posMode.realField := by
    change (A.modes a).realField = _; rw [hmode, hp b hb]; exact S₁.orientedMode_fields.1
  have him_eq : A.output.weight.imagField a =
      if mixedGridLabel G.labels b = Finsupp.single S₁.key S₁.k
        then S₁.posMode.imagField else -S₁.posMode.imagField := by
    change (A.modes a).imagField = _; rw [hmode, hp b hb]; exact S₁.orientedMode_fields.2.1
  have hvel := slowPair_to_historyModeVelocity_jets site phase wave S₁.owner (grade := grade₀)
    S₁.key S₁.k S₁.hk_pos (mixedGridLabel G.labels b) S₁.orient S₁.u S₁.hu1 S₁.center S₁.ξ S₁.hfreq
    S₁.openDomain S₁.targetSub (by rw [S₁.hwave]; exact S₁.hpulse) S₁.affinePhase S₁.posMode
    hspeed0 S₁.slowEnvelope A.output.weight A.output.label a hlab hre_eq him_eq
  have hre_sub : ForcingJet (grade₀ + 2) S₁.u S₁.domain S₁.sample
      (fun x ↦ (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A.output.weight A.output.label
          ((site.withMaterialPhases phase wave).phase S₁.owner)
          ((site.withMaterialPhases phase wave).wavelength S₁.owner))
        (site.chart S₁.owner) x (some a)).1) fee := by
    simpa only [div_self S₁.u.property.ne', max_self, one_pow, one_mul] using
      hvel.1.change_width (v := S₁.u) le_rfl Subset.rfl S₁.sampleSub
  have him_sub : ForcingJet (grade₀ + 2) S₁.u S₁.domain S₁.sample
      (fun x ↦ (fullIntegerVelocityOperators
        (WeightCarrierTable.integer A.output.weight A.output.label
          ((site.withMaterialPhases phase wave).phase S₁.owner)
          ((site.withMaterialPhases phase wave).wavelength S₁.owner))
        (site.chart S₁.owner) x (some a)).2) fee := by
    simpa only [div_self S₁.u.property.ne', max_self, one_pow, one_mul] using
      hvel.2.change_width (v := S₁.u) le_rfl Subset.rfl S₁.sampleSub
  have hsuppA : tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ S₁.room := by
    rw [hmode, hp b hb]; exact S₁.orientedMode_fields.2.2.2
  -- EXACT `(u : ℝ)^3 / (u : ℝ)^3 = 1` cancellation!
  have hcube : (S₁.u : ℝ) ^ 3 * fee ≤
      src.value site.amplitude site.δ tau t.val *
        site.amplitude ^ (-(prestateDrivenGrowth : ℝ) * tau) *
        (prestateHarmonicFixed n r m₀ t freq K_slow : ℝ) := by
    refine le_of_eq ?_
    have hu0 : (S₁.u : ℝ) ≠ 0 := S₁.u.property.ne'
    have h3 : (prestateDrivenGrowth : ℝ) = 3 := rfl
    rw [h3]
    dsimp only [fee, speed, speedRaw, prestateHarmonicFixed, grade₀, depth]
    push_cast
    field_simp [hu0]
    ring
  refine ⟨S₁.owner, S₁.domain, S₁.sample, S₁.u, fee,
    S₁.openDomain, S₁.sampleSub, S₁.targetSub,
    (Set.image_mono S₁.sampleSub).trans S₁.domainInWindow, ?_, hsuppA.trans S₁.roomInSample,
    S₁.hclock, hre_sub, him_sub, hcube⟩
  intro y hy
  rw [horig, hcell]
  exact S₁.roomInBall y (hsuppA hy)

/-- **ONE-CAP PRE-STATE MASTER CLOSURE (`exists_prestate_raw_harmonic_cap`)**:
Given pre-state `(K_slow, C_err, entryCap)` from `raw_driven_ownerSolve_of_room_and_folded_source`,
constructs ONE SINGLE strictly pre-state `masterCap : Pos` such that for ANY `site` with
`site.amplitude ≤ masterCap`, ALL THREE gates (`entryCap`, `hmovGate`, `herrGate`) hold
simultaneously across stages `i : Fin 3`! -/
theorem exists_prestate_raw_harmonic_cap
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas idx n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (i : Fin 3)
    (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
    (freq K_slow C_err : ℝ≥0) (entryCap : Pos) :
    let depthG := nativeGridFeedbackDepth n r
    let depth := 2 * depthG + 1
    let grade₀ := quarticFeedbackBase m₀ depthG i
    let rates := fun t : Fin 3 ↦ (rawRates t).buffered
    let prices := costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let par := pricedGridParameters (κ := Key) (q := q) j dual basis atlas win r m₀ rawRates costBook
    let book := prepaidGridBook (κ := Key) («ι» := idx) (q := q) (M := M)
      j dual basis m₀ depthG rates prices (nativeGridCountRate idx n)
    let src := (book.1 i).positiveRate
    let cntRate := historyFineCellRate idx n prices.primaryCount
    let γ_err := registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
      (3 * (i.val : ℝ) / 2) * (1 / 16 : ℝ)
    ∃ masterCap : Pos,
      (masterCap : ℝ) ≤ (entryCap : ℝ) ∧
      ∀ (site : MixedPhysicalSite Key idx n M),
        site.atlas = atlas → site.window = win.window →
        site.amplitude ≤ (masterCap : ℝ) →
        site.amplitude ≤ (entryCap : ℝ) ∧
        (3 * (cntRate.coefficient : ℝ) *
            (harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)) *
            (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1 ∧
        ((cntRate.coefficient : ℝ) * forcingTransitionPrice (site.transition grade₀) grade₀ * (C_err : ℝ)) *
            site.amplitude ^ (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (par.β + par.η)) ≤ 1 := by
  intro depthG depth grade₀ rates prices par book src cntRate γ_err
  let T_tr : ℝ := atlas.integerPacketTransitionCost win.window win.closed win.inside grade₀
  have hT_ge1 : 1 ≤ T_tr :=
    (atlas.integerPacketTransitionCost_spec win.window win.closed win.inside grade₀).1
  have hT0 : 0 ≤ T_tr := zero_le_one.trans hT_ge1
  let C_mov : ℝ := harmonicObservedMovementFactor grade₀ T_tr freq * (K_slow : ℝ)
  have hCmov0 : 0 ≤ C_mov := mul_nonneg (harmonicObservedMovementFactor_nonneg grade₀ hT0 freq) (NNReal.coe_nonneg K_slow)
  let C_tr : ℝ := forcingTransitionPrice T_tr grade₀
  have hCtr0 : 0 ≤ C_tr := by
    unfold C_tr forcingTransitionPrice
    exact Finset.sum_nonneg fun k _ ↦ by unfold packetTransportPrice; positivity
  let K_mov : ℝ := 3 * (cntRate.coefficient : ℝ) * C_mov * (src.coefficient : ℝ)
  let K_err : ℝ := (cntRate.coefficient : ℝ) * C_tr * (C_err : ℝ)
  have hKmov0 : 0 ≤ K_mov := by positivity
  have hKerr0 : 0 ≤ K_err := by positivity
  -- Strictly positive error exponent via `raw_late_exponent_beats_error_bill`!
  let inv := nativeGridParameterLoss (κ := Key) («ι» := idx) (q := q) (M := M)
    j dual basis r m₀ rates prices (nativeGridCountRate idx n)
  let Ktot := feedbackLossTotal Finset.univ inv
  have hK0 : 0 ≤ Ktot := feedbackLossTotal_nonneg _ _
  have hLsum_le : ((cntRate.loss : ℝ) + (src.loss : ℝ)) ≤ Ktot := by
    apply le_trans _ (feedbackLossTotal_term Finset.univ inv (Finset.mem_univ i))
    dsimp only [inv, nativeGridParameterLoss]
    have hcl : (cntRate.loss : ℝ) = (prices.primaryCount.loss : ℝ) := by
      change ((0 + prices.primaryCount.loss : ℝ≥0) : ℝ) = _; rw [zero_add]
    have hsl : (src.loss : ℝ) = ((book.1 i).loss : ℝ) := rfl
    have h1le : (1 : ℝ) ≤ ((i.val + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i.val + 2 by omega)
    rw [hcl, hsl]; nlinarith only [h1le, prices.primaryCount.loss.property]
  have hLfee : ((cntRate.loss : ℝ) + (src.loss : ℝ)) * (par.β + par.η) ≤ 1 / 160 :=
    (mul_le_mul_of_nonneg_right hLsum_le (add_nonneg par.beta_pos.le par.eta_pos.le)).trans
      (physicalSamplingParameters_total_fee n r Ktot hK0)
  have hgap := raw_late_exponent_beats_error_bill par i (NNReal.coe_nonneg cntRate.loss)
    (NNReal.coe_nonneg src.loss) hLfee (le_rfl : (1 / 16 : ℝ) ≤ 1 / 16)
  have hε_err : 0 < γ_err - 9 / 8 - (cntRate.loss : ℝ) * (par.β + par.η) := by
    dsimp only [γ_err, depth, depthG]; linarith
  let movCap : Pos := ⟨fixedSourceThreshold K_mov (1 / 80 : ℝ) 1,
    (fixedSourceThreshold_spec hKmov0 (by norm_num) zero_lt_one).1⟩
  let errCap : Pos := ⟨fixedSourceThreshold K_err (γ_err - 9 / 8 - (cntRate.loss : ℝ) * (par.β + par.η)) 1,
    (fixedSourceThreshold_spec hKerr0 hε_err zero_lt_one).1⟩
  let masterCap : Pos := ⟨min (entryCap : ℝ) (min (movCap : ℝ) (errCap : ℝ)),
    lt_min entryCap.property (lt_min movCap.property errCap.property)⟩
  refine ⟨masterCap, min_le_left _ _, ?_⟩
  intro site hatlas hwin hamp
  have hT_eq : site.transition grade₀ = T_tr := by
    cases hatlas
    cases win with
    | mk ww wc wi =>
      dsimp only at hwin
      subst hwin
      rfl
  have hentry : site.amplitude ≤ (entryCap : ℝ) := hamp.trans (min_le_left _ _)
  have hmov_cap : site.amplitude ≤ (movCap : ℝ) := (hamp.trans (min_le_right _ _)).trans (min_le_left _ _)
  have herr_cap : site.amplitude ≤ (errCap : ℝ) := (hamp.trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨hentry, ?_, ?_⟩
  · rw [hT_eq]
    have hsp := (fixedSourceThreshold_spec hKmov0 (by norm_num : (0 : ℝ) < 1 / 80) zero_lt_one).2.2
      site.amplitude 1 site.positive hmov_cap zero_lt_one le_rfl 1 le_rfl K_mov hKmov0 le_rfl
    simpa only [one_mul, pow_one, mul_comm K_mov] using hsp
  · rw [hT_eq]
    have hsp := (fixedSourceThreshold_spec hKerr0 hε_err zero_lt_one).2.2
      site.amplitude 1 site.positive herr_cap zero_lt_one le_rfl 1 le_rfl K_err hKerr0 le_rfl
    simpa only [one_mul, pow_one, mul_comm K_err] using hsp

end Section4GateWiringAndEndToEndConsumers

#print axioms raw_movement_bill_of_margin
#print axioms late_exponent_unconditional_lower
#print axioms raw_late_exponent_beats_error_bill
#print axioms driven_terminal_sum_slowPair_raw
#print axioms single_harmonic_character_speed
#print axioms ordinary_double_kernel_strain_error_general
#print axioms local_material_divided_difference_prices
#print axioms local_ordinaryOffsetRemainder_cut_bound
#print axioms exists_purchased_projection_fderiv_jet_price
#print axioms exists_ordinary_offset_symbols_local_price
#print axioms exists_single_step_hermite_solver
#print axioms exists_seed_from_folded_rows
#print axioms exists_finite_delayed_hermite_iteration
#print axioms registeredTerminalDrive_mul_right
#print axioms nativeGridFeedbackDepth_ge_one
#print axioms pricedGridParameters_beta_eta_of_primaryCount_loss
#print axioms prestate_nested_gate_jet_price
#print axioms prestateSlotMomentFactor
#print axioms prestateBallRoomEntry
#print axioms slot_nested_gates_and_clock
#print axioms owner_retuned_strain_on_ball
#print axioms delayed_placement_to_ownerStrainError_on_ball
#print axioms raw_driven_ownerSolve_of_room_and_folded_source
#print axioms rawDrivenOwnerSolve_to_unscaled_of_d_factor
#print axioms raw_driven_harmonic_complete_split_package
#print axioms raw_driven_harmonic_receipts
#print axioms exists_prestate_raw_harmonic_cap

end CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver
end
