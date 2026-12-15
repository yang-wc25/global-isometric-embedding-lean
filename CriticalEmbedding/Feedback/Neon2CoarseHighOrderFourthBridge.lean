import CriticalEmbedding.Feedback.Neon2TwoScaleFourthAssembly
import CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge

/-!
# Arbitrary-order coarse `E_40` jet bridge and Stage-2 Band-1 closure (`Neon2CoarseHighOrderFourthBridge`)

Resolves Step 3 of the two-partition Band-0 ⊕ Band-1 architecture with **ZERO modification to `par`**
and **ZERO `J₂`-growth in any `h`-exponent**:

1. **Section 1 — Universal tight scaling `A_tight` and pure exponent / rate arithmetic**:
   - `coarseFourthTightLoss L_std := L_std / 2 + 1` and
     `coarseFourthTightScale h δ τ L_std := δ ^ (-3 : ℝ) * h ^ (-2 * (coarseFourthTightLoss L_std) * τ)`.
   - Proves `sqrt_coarseFourthTightScale`:
     `√A_tight = (⟨1, coarseFourthTightLoss L_std⟩ : ForcingSeedRate).value h δ τ 1`
     (exact slot-1 promotion into `prepaidGridBook` with coefficient `1`!).
   - Proves `quarticGramSeedRate_loss_eq` & `quarticGramSeedRate_loss_mono`:
     `(quarticGramSeedRate J₂ P₁ P₂ P₃ 2).loss` is **100% independent of `J₂`**!
   - Proves `coarseFourthTightScale_inv_mul_rate_le`:
     whenever `(quarticGramSeedRate J₂ P₁ P₂ P₃ 2).loss ≤ L_std`,
     `|A_tight⁻¹| * fee.value h δ τ 2 ≤ (fee.coefficient : ℝ) * h ^ (2 * τ)` — **ZERO `J₂`-loss in `h`!**
   - Proves `coarseFourthTightScale_stage2_bounds` and `exists_rpow_absorb_cap`, verifying every
     numerical hypothesis of `Neon2TwoScale.materialGridMeanData_stage2_of_aux_stage0_data` and
     `Neon2TwoScale.quarticWeightPrices_stage1_of_stage0_scale` with universal `B_A = 1`, `C₀ = 1`,
     `B_err = 1`, `ε_m = 1 / 160`.

2. **Section 2 — Mode-only velocity windows & global `ForcingJet J₂ ell ... (A_tight⁻¹ • E_40) 1`**:
   - Defines `ModeVelocityWindow` (pays ONLY oscillatory modes `Fin W.weight.count`, requiring NO bound
     on `Z_w.weight.mean`!) together with `modeVelocityWindow_of_observedVelocityWindow`,
     `observedVelocityWindow_of_mean_and_modes`, `modeVelocityWindow_append`,
     `modeVelocityWindow_mono_rate`, and `modeVelocityWindow_phase_wave_congr_left`.
   - Proves `smul_mixedFourthZeroTensor_forcingJet_at_coarse`: from pointwise Band-0 velocity windows
     of `U` (`prior = 0`), `Y` (`prior = 1`), and mode-only `Z` (`prior = 2`) at ANY order `J₂ : ℕ`
     and width `ell` (in particular `ell = d₀ = √(h ^ blockExponent stage)`!), proves global smoothness
     and unit `ForcingJet J₂ ell (site.chart o).target (site.obs o) (chartTensorField (site.chart o) T_unit.val) 1`.

3. **Section 3 — Discharging Band-0 arbitrary-order coarse (`d₀`) velocity windows**:
   - **Band-0 primary `U₀`**: `band0_primary_highOrder_observedVelocityWindow` — uses
     `ChargedPhaseLayout.observer_germ` + `band0_calibrated_primary_and_mean_of_radial_rooms`'s
     arbitrary-order `hArbVel J₂` + `returnedVelocity_at_observer` at width `v = d₀` (`factor = 1`!)
     to prove `installed.observedVelocityWindow U₀ o J₂ d₀ P₁(J₂) τ 0 z` with
     **`P₁(J₂).loss = 2 * n`** (ZERO `J₂`-loss!).
   - **Band-0 Stage-0 mean `E₀.triangleMean`**: `band0_triangleMean_highOrder_velocity_bound` — wraps
     `E₀.triangleMean_observation_from_paid_sources` at arbitrary order `J₂` using `d₀ ≤ w` and
     `w⁻¹ ≤ (128 / 33) * site.δ ^ (-3 / 2)` to get a `loss = 0`, `prior = 1` velocity bound!
   - **Band-0 multi-letter words of `Y_w` (`degree = 0`) and `Z_w` (`degree = 1`)**:
     `band0_multiLetter_words_highOrder_modeVelocityWindow` — applies
     `exists_rawWord_native_velocity_price_of_germ` at `(m := J₂, L := depth)` on Band-0
     (`D.exponent = blockExponent stage`, `ell = d₀`!) + `returnedVelocity_at_observer` to prove
     `ModeVelocityWindow` with **`loss = seedRate.loss`** (ZERO `J₂`-loss!).

4. **Section 4 — End-to-end Stage-2 Band-1 closure (`stage2_band1_closure_from_coarse_fourth_velocity`)**:
   - Connects Sections 1–3 + `Neon2TwoBandStage2.stage2_band1_primary_and_mean_of_radial_rooms` +
     `Neon2TwoScale.materialGridMeanData_stage2_of_aux_stage0_data` +
     `Neon2TwoScale.observedVelocityWindow_scale_promote` to deliver:
     - Concrete Stage-2 `MaterialGridMeanData ... rawCost U₀ (Y_w + √A_tight • P₀) (Z_w + R) 2`
       under universal `1 ≤ (rawCost.meanMovement 2 : ℝ)` and `(costs.meanError 0 : ℝ) ≤ (rawCost.meanError 2 : ℝ)`,
     - Promoted `observedVelocityWindow` for `scaleMixedWeight P₀ (Real.sqrt A_tight)` at `prior = 1`
       with rate `(bookOut₂.2 0).times ⟨1, coarseFourthTightLoss L_std⟩`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

open Set Function Filter Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal RealInnerProductSpace

namespace CriticalEmbedding.Feedback.Neon2CoarseHighOrderFourth

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2Band0Stage0Closure
open CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}

/-! ## Section 1: Universal Tight Scaling `A_tight` and Pure Rate / Exponent Arithmetic -/

section TightScaleArithmetic

/-- Universal tight loss exponent `L_A = L_std / 2 + 1` matching `ForcingSeedRate.Pays h δ τ 1`. -/
def coarseFourthTightLoss (L_std : ℝ≥0) : ℝ≥0 :=
  L_std / 2 + 1

/-- Universal tight fourth-order amplitude `A_tight = δ^(-3) * h^(-2 * L_A * τ)` with
`L_A = L_std / 2 + 1`, independent of the post-`par` Stage-2 order `J₂`. -/
def coarseFourthTightScale (h δ τ : ℝ) (L_std : ℝ≥0) : ℝ :=
  δ ^ (-3 : ℝ) * h ^ (-2 * ((coarseFourthTightLoss L_std : ℝ≥0) : ℝ) * τ)

theorem coarseFourthTightLoss_coe (L_std : ℝ≥0) :
    ((coarseFourthTightLoss L_std : ℝ≥0) : ℝ) = (L_std : ℝ) / 2 + 1 := by
  simp only [coarseFourthTightLoss, NNReal.coe_add, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one]

theorem two_mul_coarseFourthTightLoss_coe (L_std : ℝ≥0) :
    2 * ((coarseFourthTightLoss L_std : ℝ≥0) : ℝ) = (L_std : ℝ) + 2 := by
  rw [coarseFourthTightLoss_coe]
  ring

theorem coarseFourthTightScale_pos {h δ τ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (L_std : ℝ≥0) :
    0 < coarseFourthTightScale h δ τ L_std :=
  mul_pos (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hh _)

/-- Exact square-root identity: `√A_tight` is literally the slot-1 value of
`⟨1, coarseFourthTightLoss L_std⟩ : ForcingSeedRate` with coefficient `1`. -/
theorem sqrt_coarseFourthTightScale {h δ τ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (L_std : ℝ≥0) :
    Real.sqrt (coarseFourthTightScale h δ τ L_std) =
      (⟨1, coarseFourthTightLoss L_std⟩ : ForcingSeedRate).value h δ τ 1 := by
  unfold coarseFourthTightScale ForcingSeedRate.value
  rw [Real.sqrt_mul (Real.rpow_nonneg hδ.le _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hδ.le, ← Real.rpow_mul hh.le]
  simp only [NNReal.coe_one, one_mul, Nat.cast_one]
  rw [mul_comm (δ ^ _)]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- The loss exponent of `quarticGramSeedRate N P₁ P₂ P₃ 2` is completely independent of `N`. -/
theorem quarticGramSeedRate_loss_eq (N : ℕ) (P₁ P₂ P₃ : ForcingSeedRate) :
    (quarticGramSeedRate N P₁ P₂ P₃ 2).loss =
      max (max (P₁.loss + P₃.loss) (P₃.loss + P₁.loss)) (P₂.loss + P₂.loss) := by
  change max (max ((0 + P₁.loss) + P₃.loss) ((0 + P₃.loss) + P₁.loss)) ((0 + P₂.loss) + P₂.loss) = _
  simp only [zero_add]

/-- Order-independent monotonicity of `(quarticGramSeedRate N P₁ P₂ P₃ 2).loss`:
bounding the losses of `P₁, P₂, P₃` by `Q₁, Q₂, Q₃` bounds the fourth-order Gram loss
uniformly for ALL derivative orders `N, N₀ : ℕ`. -/
theorem quarticGramSeedRate_loss_mono {N N₀ : ℕ} {P₁ P₂ P₃ Q₁ Q₂ Q₃ : ForcingSeedRate}
    (h1 : P₁.loss ≤ Q₁.loss) (h2 : P₂.loss ≤ Q₂.loss) (h3 : P₃.loss ≤ Q₃.loss) :
    (quarticGramSeedRate N P₁ P₂ P₃ 2).loss ≤ (quarticGramSeedRate N₀ Q₁ Q₂ Q₃ 2).loss := by
  rw [quarticGramSeedRate_loss_eq, quarticGramSeedRate_loss_eq]
  exact max_le_max (max_le_max (add_le_add h1 h3) (add_le_add h3 h1)) (add_le_add h2 h2)

/-- Key normalization estimate: whenever `fee.loss ≤ L_std`, dividing `fee.value h δ τ 2` by
`A_tight = coarseFourthTightScale h δ τ L_std` leaves **`fee.coefficient * h ^ (2 * τ)`**
with ZERO `J₂`-loss in the `h`-exponent. -/
theorem coarseFourthTightScale_inv_mul_rate_le
    {h δ τ : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (hδ : 0 < δ) (hτ : 0 ≤ τ)
    {L_std : ℝ≥0} {fee : ForcingSeedRate} (hloss : fee.loss ≤ L_std) :
    |(coarseFourthTightScale h δ τ L_std)⁻¹| * fee.value h δ τ 2 ≤
      (fee.coefficient : ℝ) * h ^ (2 * τ) := by
  let A := coarseFourthTightScale h δ τ L_std
  have hApos : 0 < A := coarseFourthTightScale_pos hh hδ L_std
  have htwo : 2 * ((coarseFourthTightLoss L_std : ℝ≥0) : ℝ) = (L_std : ℝ) + 2 :=
    two_mul_coarseFourthTightLoss_coe L_std
  have hAinv : A⁻¹ = δ ^ (3 : ℝ) * h ^ (((L_std : ℝ) + 2) * τ) := by
    have hmul : A * (δ ^ (3 : ℝ) * h ^ (((L_std : ℝ) + 2) * τ)) = 1 := by
      dsimp only [A, coarseFourthTightScale]
      rw [show -2 * ((coarseFourthTightLoss L_std : ℝ≥0) : ℝ) * τ = -((L_std : ℝ) + 2) * τ by
        linarith only [htwo]]
      calc
        δ ^ (-3 : ℝ) * h ^ (-((L_std : ℝ) + 2) * τ) * (δ ^ (3 : ℝ) * h ^ (((L_std : ℝ) + 2) * τ))
            = (δ ^ (-3 : ℝ) * δ ^ (3 : ℝ)) * (h ^ (-((L_std : ℝ) + 2) * τ) * h ^ (((L_std : ℝ) + 2) * τ)) := by
              ring
        _ = 1 * 1 := by
            rw [← Real.rpow_add hδ, ← Real.rpow_add hh,
              show (-3 : ℝ) + 3 = 0 by norm_num,
              show -((L_std : ℝ) + 2) * τ + ((L_std : ℝ) + 2) * τ = 0 by ring,
              Real.rpow_zero, Real.rpow_zero]
        _ = 1 := one_mul 1
    rw [← mul_one A⁻¹, ← hmul, inv_mul_cancel_left₀ hApos.ne']
  rw [abs_of_pos (inv_pos.mpr hApos), hAinv]
  unfold ForcingSeedRate.value
  have hδcancel : δ ^ (3 : ℝ) * δ ^ (-3 * ((2 : ℕ) : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hδ, show (3 : ℝ) + -3 * ((2 : ℕ) : ℝ) / 2 = 0 by norm_num, Real.rpow_zero]
  have hhexp : h ^ (((L_std : ℝ) + 2) * τ) * h ^ (-(fee.loss : ℝ) * τ) =
      h ^ (((L_std : ℝ) - (fee.loss : ℝ) + 2) * τ) := by
    rw [← Real.rpow_add hh]
    congr 1
    ring
  have hle : (fee.loss : ℝ) ≤ (L_std : ℝ) := hloss
  have hpowLe : h ^ (((L_std : ℝ) - (fee.loss : ℝ) + 2) * τ) ≤ h ^ (2 * τ) :=
    Real.rpow_le_rpow_of_exponent_ge hh h1 (by nlinarith only [hle, hτ])
  calc
    δ ^ (3 : ℝ) * h ^ (((L_std : ℝ) + 2) * τ) *
        ((fee.coefficient : ℝ) * h ^ (-(fee.loss : ℝ) * τ) * δ ^ (-3 * ((2 : ℕ) : ℝ) / 2))
        = (fee.coefficient : ℝ) * (h ^ (((L_std : ℝ) + 2) * τ) * h ^ (-(fee.loss : ℝ) * τ)) *
            (δ ^ (3 : ℝ) * δ ^ (-3 * ((2 : ℕ) : ℝ) / 2)) := by ring
    _ = (fee.coefficient : ℝ) * h ^ (((L_std : ℝ) - (fee.loss : ℝ) + 2) * τ) * 1 := by
          rw [hhexp, hδcancel]
    _ = (fee.coefficient : ℝ) * h ^ (((L_std : ℝ) - (fee.loss : ℝ) + 2) * τ) := mul_one _
    _ ≤ (fee.coefficient : ℝ) * h ^ (2 * τ) := mul_le_mul_of_nonneg_left hpowLe fee.coefficient.property

/-- All numerical hypotheses required to plug `A_tight = coarseFourthTightScale h δ τ L_std`
into BOTH `Neon2TwoScale.materialGridMeanData_stage2_of_aux_stage0_data` (with universal
`B_A = 1`, `B_err = 1`, `ε_m = 1 / 160`) AND Stage-1 promotion
`Neon2TwoScale.quarticWeightPrices_stage1_of_stage0_scale` (with universal `B_vel = 1`, `B_err = 1`). -/
theorem coarseFourthTightScale_stage2_bounds
    {r : ℕ} {h β η : ℝ} {L_std : ℝ≥0}
    (hh : 0 < h) (h1 : h ≤ 1) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hβSmall : β < blockExponent r / 400000)
    (hLossRes : ((L_std : ℝ) + 2) * (β + η) < blockExponent r / 64) :
    let δ := h ^ (blockExponent r + 2 * β)
    let τ := β + η
    let A := coarseFourthTightScale h δ τ L_std
    let loss_A := ((L_std : ℝ) + 2) * τ
    let loss_c := ((coarseFourthTightLoss L_std : ℝ≥0) : ℝ) * τ
    0 < A ∧
    A ≤ 1 * h ^ (-loss_A) * δ ^ (-3 : ℝ) ∧
    h * A ≤ 1 ∧
    (1 / 160 : ℝ) + loss_A ≤ 1 / 40 ∧
    |Real.sqrt A| ≤ 1 * h ^ (-loss_c) * δ ^ (-3 / 2 : ℝ) ∧
    Real.sqrt h * |Real.sqrt A| ≤ 1 ∧
    loss_c ≤ 1 / 80 := by
  intro δ τ A loss_A loss_c
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hh _
  have hApos : 0 < A := coarseFourthTightScale_pos hh hδpos L_std
  have htwo : 2 * ((coarseFourthTightLoss L_std : ℝ≥0) : ℝ) = (L_std : ℝ) + 2 :=
    two_mul_coarseFourthTightLoss_coe L_std
  have heLe : blockExponent r ≤ 1 / 32768 := blockExponent_le r
  have hePos : 0 < blockExponent r := blockExponent_pos r
  have hAeq : A = h ^ (-loss_A) * δ ^ (-3 : ℝ) := by
    dsimp only [A, coarseFourthTightScale, loss_A]
    rw [mul_comm, show -2 * ((coarseFourthTightLoss L_std : ℝ≥0) : ℝ) * τ = -(((L_std : ℝ) + 2) * τ) by
      linarith only [htwo]]
  have hMulLe : h * A ≤ 1 := by
    rw [hAeq]
    dsimp only [δ]
    rw [← Real.rpow_mul hh.le, ← Real.rpow_add hh]
    calc
      h * h ^ (-loss_A + (blockExponent r + 2 * β) * (-3 : ℝ))
          = h ^ (1 : ℝ) * h ^ (-loss_A + (blockExponent r + 2 * β) * (-3 : ℝ)) := by rw [Real.rpow_one]
      _ = h ^ (1 + (-loss_A + (blockExponent r + 2 * β) * (-3 : ℝ))) := (Real.rpow_add hh _ _).symm
      _ ≤ 1 := Real.rpow_le_one hh.le h1 (by dsimp only [loss_A, τ]; linarith only [heLe, hePos, hβSmall, hLossRes])
  have hSqrtEq : |Real.sqrt A| = h ^ (-loss_c) * δ ^ (-3 / 2 : ℝ) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), sqrt_coarseFourthTightScale hh hδpos L_std]
    unfold ForcingSeedRate.value
    simp only [NNReal.coe_one, one_mul, Nat.cast_one]
    have h1' : -((coarseFourthTightLoss L_std : ℝ≥0) : ℝ) * τ = -loss_c := by
      dsimp only [loss_c]; ring
    have h2' : -3 * (1 : ℝ) / 2 = (-3 / 2 : ℝ) := by norm_num
    rw [h1', h2']
  refine ⟨hApos, by rw [one_mul, hAeq], hMulLe, ?_, by rw [one_mul, hSqrtEq], ?_, ?_⟩
  · dsimp only [loss_A, τ]; linarith only [heLe, hLossRes]
  · rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul hh.le, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hMulLe
  · dsimp only [loss_c, τ]
    have hhalf : ((coarseFourthTightLoss L_std : ℝ≥0) : ℝ) * (β + η) =
        (((L_std : ℝ) + 2) * (β + η)) / 2 := by linarith only [htwo]
    linarith only [hhalf, heLe, hLossRes]

/-- Pure pre-state amplitude cap absorbing any constant `C : ℝ` against any positive power `h ^ α`. -/
theorem exists_rpow_absorb_cap (C α : ℝ) (hα : 0 < α) :
    ∃ hCap : ℝ, 0 < hCap ∧ hCap ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ hCap → C * h ^ α ≤ 1 := by
  let M := max 1 C
  have hM1 : 1 ≤ M := le_max_left 1 C
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  let cap := min 1 (M ^ (-(α⁻¹)))
  have hcapPos : 0 < cap := lt_min zero_lt_one (Real.rpow_pos_of_pos hMpos _)
  refine ⟨cap, hcapPos, min_le_left _ _, ?_⟩
  intro h hh hle
  have hlePow : h ≤ M ^ (-(α⁻¹)) := hle.trans (min_le_right _ _)
  have hpow : h ^ α ≤ (M ^ (-(α⁻¹))) ^ α := Real.rpow_le_rpow hh.le hlePow hα.le
  have hcancel : (M ^ (-(α⁻¹))) ^ α = M⁻¹ := by
    rw [← Real.rpow_mul hMpos.le, neg_mul, inv_mul_cancel₀ hα.ne', Real.rpow_neg_one]
  calc
    C * h ^ α ≤ M * h ^ α := mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.rpow_nonneg hh.le _)
    _ ≤ M * M⁻¹ := mul_le_mul_of_nonneg_left (hpow.trans_eq hcancel) hMpos.le
    _ = 1 := mul_inv_cancel₀ hMpos.ne'

end TightScaleArithmetic

/-! ## Section 2: `ModeVelocityWindow` and Global Unit `ForcingJet J₂` on `A_tight⁻¹ • E_40` -/

section CoarseFourthTensorJet

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ] [Fintype «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)

/-- Mode-only velocity window at `(i, z)`: pays ONLY the oscillatory modes `Fin W.weight.count`
(requiring NO bound on `W.weight.mean`), directly matching `quarticFourth_zero_mode_jet` for Stage-1 `Z`. -/
def ModeVelocityWindow (L : MixedPhysicalSite κ «ι» n M) (W : MixedPhysicalWeight κ n M)
    (i : «ι») (N : ℕ) (ell : Pos) (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ) (z : X) : Prop :=
  ∃ O : Set X, ∃ fees : Fin W.weight.count → ℝ,
    IsOpen O ∧ z ∈ O ∧ O ⊆ (L.chart i).target ∧
    (∀ j : Fin W.weight.count,
      let tab := WeightCarrierTable.integer W.weight W.label (L.phase i) (L.wavelength i)
      ForcingJet N ell O {z} (fun y => (fullIntegerVelocityOperators tab (L.chart i) y (some j)).1) (fees j) ∧
      ForcingJet N ell O {z} (fun y => (fullIntegerVelocityOperators tab (L.chart i) y (some j)).2) (fees j)) ∧
    rate.Pays L.amplitude L.δ τ prior (∑ j, fees j)

theorem modeVelocityWindow_of_observedVelocityWindow
    (L : MixedPhysicalSite κ «ι» n M) (W : MixedPhysicalWeight κ n M)
    (i : «ι») (N : ℕ) (ell : Pos) (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ) (z : X)
    (h : L.observedVelocityWindow W i N ell rate τ prior z) :
    ModeVelocityWindow L W i N ell rate τ prior z := by
  obtain ⟨O, fees, opO, memO, subO, htab, hpays⟩ := h
  refine ⟨O, fun j => fees (some j), opO, memO, subO, fun j => htab (some j), ?_⟩
  have hnn : 0 ≤ ∑ j, fees (some j) := Finset.sum_nonneg fun j _ => (htab (some j)).1.budget.2.1
  have hle : (∑ j, fees (some j)) ≤ ∑ p, fees p := by
    rw [Fintype.sum_option]
    exact le_add_of_nonneg_left (htab none).1.budget.2.1
  exact hpays.down hnn hle

theorem modeVelocityWindow_mono_rate
    (L : MixedPhysicalSite κ «ι» n M) (W : MixedPhysicalWeight κ n M)
    (i : «ι») (N : ℕ) (ell : Pos) {r₁ r₂ : ForcingSeedRate} {τ : ℝ} (hτ : 0 ≤ τ)
    (hcoeff : r₁.coefficient ≤ r₂.coefficient) (hloss : r₁.loss ≤ r₂.loss)
    (prior : ℕ) (z : X)
    (h : ModeVelocityWindow L W i N ell r₁ τ prior z) :
    ModeVelocityWindow L W i N ell r₂ τ prior z := by
  obtain ⟨O, fees, opO, memO, subO, hmodes, hpays⟩ := h
  exact ⟨O, fees, opO, memO, subO, hmodes, hpays.1, hpays.2.trans
    (ForcingSeedRate.value_mono_loss L.positive L.small
      (Real.rpow_pos_of_pos L.positive _).le hτ hcoeff hloss prior)⟩

/-- Combine a smooth mean derivative bound with a `ModeVelocityWindow` into a full
`MixedPhysicalSite.observedVelocityWindow`. -/
theorem observedVelocityWindow_of_mean_and_modes
    (L : MixedPhysicalSite κ «ι» n M) (W : MixedPhysicalWeight κ n M)
    (i : «ι») (N : ℕ) (ell : Pos) (rateM rateOsc : ForcingSeedRate)
    {τ : ℝ} (hτ : 0 ≤ τ) (prior : ℕ) (z : X) (meanFee : ℝ)
    (hMeanJets : ∀ k ≤ N, (ell : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (W.weight.mean ∘ ((L.chart i).symm : X → M)) z‖ ≤ meanFee)
    (hMeanPays : rateM.Pays L.amplitude L.δ τ prior meanFee)
    (hModes : ModeVelocityWindow L W i N ell rateOsc τ prior z) :
    L.observedVelocityWindow W i N ell (rateM.plus rateOsc) τ prior z := by
  obtain ⟨O, fees, opO, memO, subO, hmodes, hpays⟩ := hModes
  have he := nativeChart_mem_maximalAtlas (L.atlas.smoothChart i) (L.center i) L.scale
  have hmean := fullIntegerVelocityOperators_mean
    (WeightCarrierTable.integer W.weight W.label (L.phase i) (L.wavelength i))
    (L.chart i) he N ell O {z} opO (Set.singleton_subset_iff.mpr memO) subO meanFee hMeanPays.nonneg
    (fun k hk y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hMeanJets k hk)
  refine ⟨O, Option.elim' meanFee fees, opO, memO, subO, ?_, ?_⟩
  · intro p
    cases p with
    | none => exact hmean
    | some j => exact hmodes j
  · have hsum : (∑ p : Option (Fin W.weight.count), Option.elim' meanFee fees p) =
        meanFee + ∑ j, fees j := by
      rw [Fintype.sum_option]; rfl
    rw [hsum]
    exact hMeanPays.add L.positive L.small (Real.rpow_pos_of_pos L.positive _) hτ hpays

/-- Additive superposition of `ModeVelocityWindow` under `appendMixedWeight` (works even when
both summands have arbitrary means!). -/
theorem modeVelocityWindow_append
    (L : MixedPhysicalSite κ «ι» n M) (W₁ W₂ : MixedPhysicalWeight κ n M)
    (i : «ι») (N : ℕ) (ell : Pos) (r₁ r₂ : ForcingSeedRate)
    {τ : ℝ} (hτ : 0 ≤ τ) (prior : ℕ) (z : X)
    (h₁ : ModeVelocityWindow L W₁ i N ell r₁ τ prior z)
    (h₂ : ModeVelocityWindow L W₂ i N ell r₂ τ prior z) :
    ModeVelocityWindow L (appendMixedWeight W₁ W₂) i N ell (r₁.plus r₂) τ prior z := by
  obtain ⟨O₁, f₁, op₁, mem₁, sub₁, m₁, p₁⟩ := h₁
  obtain ⟨O₂, f₂, op₂, mem₂, sub₂, m₂, p₂⟩ := h₂
  let O := O₁ ∩ O₂
  have opO : IsOpen O := op₁.inter op₂
  have memO : z ∈ O := ⟨mem₁, mem₂⟩
  have subO : O ⊆ (L.chart i).target := inter_subset_left.trans sub₁
  have hsubz : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.mpr memO
  let fees : Fin (W₁.weight.count + W₂.weight.count) → ℝ :=
    fun j => Sum.elim f₁ f₂ (finSumFinEquiv.symm j)
  have hrestrict {U : Set X} {f : X → (X →L[ℝ] Y)} {C : ℝ} (sub : O ⊆ U)
      (h : ForcingJet N ell U {z} f C) : ForcingJet N ell O {z} f C :=
    ⟨h.smooth.mono sub, h.budget.1.mono sub, h.budget.2.1, h.budget.2.2⟩
  refine ⟨O, fees, opO, memO, subO, ?_, ?_⟩
  · intro j
    cases hp : finSumFinEquiv.symm j with
    | inl a =>
      have hfee : fees j = f₁ a := by simp [fees, hp]
      have heq (y : X) :
          fullIntegerVelocityOperators
            (WeightCarrierTable.integer (appendMixedWeight W₁ W₂).weight
              (appendMixedWeight W₁ W₂).label (L.phase i) (L.wavelength i)) (L.chart i) y (some j) =
          fullIntegerVelocityOperators
            (WeightCarrierTable.integer W₁.weight W₁.label (L.phase i) (L.wavelength i))
            (L.chart i) y (some a) := by
        simp only [fullIntegerVelocityOperators, weightRealSlot, weightImagSlot, weightPhaseSlot,
          WeightCarrierTable.integer, appendMixedWeight, appendQuarticWeight, hp, Sum.elim_inl]
      rw [hfee]
      exact ⟨ForcingJet.congr opO hsubz (hrestrict inter_subset_left (m₁ a).1)
          (fun y _ => congrArg Prod.fst (heq y)),
        ForcingJet.congr opO hsubz (hrestrict inter_subset_left (m₁ a).2)
          (fun y _ => congrArg Prod.snd (heq y))⟩
    | inr b =>
      have hfee : fees j = f₂ b := by simp [fees, hp]
      have heq (y : X) :
          fullIntegerVelocityOperators
            (WeightCarrierTable.integer (appendMixedWeight W₁ W₂).weight
              (appendMixedWeight W₁ W₂).label (L.phase i) (L.wavelength i)) (L.chart i) y (some j) =
          fullIntegerVelocityOperators
            (WeightCarrierTable.integer W₂.weight W₂.label (L.phase i) (L.wavelength i))
            (L.chart i) y (some b) := by
        simp only [fullIntegerVelocityOperators, weightRealSlot, weightImagSlot, weightPhaseSlot,
          WeightCarrierTable.integer, appendMixedWeight, appendQuarticWeight, hp, Sum.elim_inr]
      rw [hfee]
      exact ⟨ForcingJet.congr opO hsubz (hrestrict inter_subset_right (m₂ b).1)
          (fun y _ => congrArg Prod.fst (heq y)),
        ForcingJet.congr opO hsubz (hrestrict inter_subset_right (m₂ b).2)
          (fun y _ => congrArg Prod.snd (heq y))⟩
  · have hsum : (∑ j : Fin (W₁.weight.count + W₂.weight.count), fees j) =
        (∑ a, f₁ a) + (∑ b, f₂ b) := by
      dsimp only [fees]
      rw [finSumFinEquiv.symm.sum_comp (Sum.elim f₁ f₂)]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [hsum]
    exact p₁.add L.positive L.small (Real.rpow_pos_of_pos L.positive _) hτ p₂

/-- Left-register phase/wave invariance of `ModeVelocityWindow`: filling in `Sum.inr` slots
during Stage 2 leaves Band-0 `ModeVelocityWindow`s untouched. -/
theorem modeVelocityWindow_phase_wave_congr_left
    (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M)
    (phase₁ phase₂ : (ℕ ⊕ ℕ) → M → ℝ) (wave₁ wave₂ : (ℕ ⊕ ℕ) → ℝ)
    (W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (hLeft : ∀ a : Fin W.weight.count, ∀ k : ℕ, W.label a (.inr k) = 0)
    (hPhaseL : ∀ k : ℕ, phase₁ (.inl k) = phase₂ (.inl k))
    (hWaveL : ∀ k : ℕ, wave₁ (.inl k) = wave₂ (.inl k))
    (i : «ι») (N : ℕ) (ell : Pos) (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ) (z : X)
    (h : ModeVelocityWindow (site.withMaterialPhases phase₁ wave₁) W i N ell rate τ prior z) :
    ModeVelocityWindow (site.withMaterialPhases phase₂ wave₂) W i N ell rate τ prior z := by
  obtain ⟨O, fees, opO, memO, subO, hmodes, hpays⟩ := h
  have hsubz : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.mpr memO
  have hPhaseEq (j : Fin W.weight.count) (y : X) :
      (WeightCarrierTable.integer W.weight W.label
        ((site.withMaterialPhases phase₁ wave₁).phase i)
        ((site.withMaterialPhases phase₁ wave₁).wavelength i)).phase j y =
      (WeightCarrierTable.integer W.weight W.label
        ((site.withMaterialPhases phase₂ wave₂).phase i)
        ((site.withMaterialPhases phase₂ wave₂).wavelength i)).phase j y := by
    simp only [WeightCarrierTable.integer, materialIntegerPhase, materialIntegerAngle]
    congr 1; congr 1; congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    cases k with
    | inl m =>
      simp only [MixedPhysicalSite.withMaterialPhases, hPhaseL m, hWaveL m]
    | inr m =>
      exact absurd (hLeft j m) (Finsupp.mem_support_iff.mp hk)
  refine ⟨O, fees, opO, memO, subO, fun j => ?_, hpays⟩
  have heq (y : X) :
      fullIntegerVelocityOperators
        (WeightCarrierTable.integer W.weight W.label
          ((site.withMaterialPhases phase₂ wave₂).phase i)
          ((site.withMaterialPhases phase₂ wave₂).wavelength i)) (site.chart i) y (some j) =
      fullIntegerVelocityOperators
        (WeightCarrierTable.integer W.weight W.label
          ((site.withMaterialPhases phase₁ wave₁).phase i)
          ((site.withMaterialPhases phase₁ wave₁).wavelength i)) (site.chart i) y (some j) := by
    simp only [fullIntegerVelocityOperators, weightPhaseSlot, hPhaseEq j y]
  exact ⟨ForcingJet.congr opO hsubz (hmodes j).1 (fun y _ => congrArg Prod.fst (heq y)),
    ForcingJet.congr opO hsubz (hmodes j).2 (fun y _ => congrArg Prod.snd (heq y))⟩

private theorem chartTensorField_smulSymTensor (e : OpenPartialHomeomorph M X) (c : ℝ)
    (T : SymmetricTensorSection (I := IM) (M := M)) :
    chartTensorField e (smulSymTensor c T).val = c • chartTensorField e T.val := by
  funext y
  ext u v
  rfl

/-- **Main Step-3 Fourth-Order Jet Theorem (`smul_mixedFourthZeroTensor_forcingJet_at_coarse`)**:
Given pointwise Band-0 `J₂`-order coarse velocity windows for `U` (`prior = 0`, `mean = 0`),
`Y` (`prior = 1`, full), and `Z` (`prior = 2`, mode-only — NO bound on `Z.mean`!),
if `(quarticGramSeedRate J₂ P₁ P₂ P₃ 2).loss ≤ L_std` and the pre-state cap
`((quarticGramSeedRate J₂ P₁ P₂ P₃ 2).coefficient : ℝ) * site.amplitude ^ (2 * τ) ≤ 1` holds,
then the tight-rescaled fourth-order zero tensor
`T_unit = smulSymTensor (coarseFourthTightScale site.amplitude site.δ τ L_std)⁻¹ (mixedFourthZeroTensor live U Y Z)`
satisfies global smoothness and unit `ForcingJet J₂ ell (site.chart o).target (site.obs o) ... 1`
on EVERY observing chart `o : «ι»`! -/
theorem smul_mixedFourthZeroTensor_forcingJet_at_coarse
    (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
    (U Y Z : MixedPhysicalWeight κ n M)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (hUmean : U.weight.mean = 0)
    (J₂ : ℕ) (ell : Pos) (P₁ P₂ P₃ : ForcingSeedRate) {τ : ℝ} (hτ : 0 ≤ τ)
    (L_std : ℝ≥0)
    (hU : ∀ o : «ι», ∀ z ∈ site.obs o,
      (site.withMaterialPhases phase wave).observedVelocityWindow U o J₂ ell P₁ τ 0 z)
    (hY : ∀ o : «ι», ∀ z ∈ site.obs o,
      (site.withMaterialPhases phase wave).observedVelocityWindow Y o J₂ ell P₂ τ 1 z)
    (hZ : ∀ o : «ι», ∀ z ∈ site.obs o,
      ModeVelocityWindow (site.withMaterialPhases phase wave) Z o J₂ ell P₃ τ 2 z)
    (hLoss : (quarticGramSeedRate J₂ P₁ P₂ P₃ 2).loss ≤ L_std)
    (hCap : ((quarticGramSeedRate J₂ P₁ P₂ P₃ 2).coefficient : ℝ) * site.amplitude ^ (2 * τ) ≤ 1) :
    let live := site.withMaterialPhases phase wave
    let A_tight := coarseFourthTightScale site.amplitude site.δ τ L_std
    let T_unit := smulSymTensor A_tight⁻¹ (mixedFourthZeroTensor live U Y Z)
    ∀ o : «ι», ForcingJet J₂ ell (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) T_unit.val) 1 := by
  intro live A_tight T_unit
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hUnonzero (i : Fin U.weight.count) : U.label i ≠ 0 := by
    intro hzero
    have hread := DFunLike.congr_fun hzero (cover.primary i)
    rcases cover.label i with hplus | hminus
    · simpa only [hplus, Finsupp.single_eq_same, Finsupp.zero_apply, one_ne_zero] using hread
    · simpa [hminus] using hread
  have hLocal (o : «ι») (z : X) (hz : z ∈ site.obs o) :
      ∃ O : Set X, IsOpen O ∧ z ∈ O ∧
        ForcingJet J₂ ell O {z} (A_tight⁻¹ • chartTensorField (live.chart o) (mixedFourthZeroTensor live U Y Z).val) 1 := by
    obtain ⟨O₁, a, op₁, mem₁, sub₁, tab₁, pays₁⟩ := hU o z hz
    obtain ⟨O₂, b, op₂, mem₂, sub₂, tab₂, pays₂⟩ := hY o z hz
    obtain ⟨O₃, c, op₃, mem₃, sub₃, modes₃, pays₃⟩ := hZ o z hz
    let O := (O₁ ∩ O₂) ∩ O₃
    have opO : IsOpen O := (op₁.inter op₂).inter op₃
    have memO : z ∈ O := ⟨⟨mem₁, mem₂⟩, mem₃⟩
    have hsubz : ({z} : Set X) ⊆ O := Set.singleton_subset_iff.mpr memO
    have subO : O ⊆ (site.chart o).target := (inter_subset_left.trans inter_subset_left).trans sub₁
    have hres {V : Set X} {f : X → (X →L[ℝ] Y)} {C : ℝ} (hsub : O ⊆ V)
        (hj : ForcingJet J₂ ell V {z} f C) : ForcingJet J₂ ell O {z} f C :=
      ⟨hj.smooth.mono hsub, hj.budget.1.mono hsub, hj.budget.2.1, hj.budget.2.2⟩
    let kW := fun W : MixedPhysicalWeight κ n M => W.carriers (live.phase o) (live.wavelength o)
    have htab₁ : FullVelocityJetTable (WeightCarrierTable.integer U.weight U.label (live.phase o) (live.wavelength o))
        (live.chart o) J₂ ell O {z} a := fun p =>
      ⟨hres (inter_subset_left.trans inter_subset_left) (tab₁ p).1,
       hres (inter_subset_left.trans inter_subset_left) (tab₁ p).2⟩
    have htab₂ : FullVelocityJetTable (WeightCarrierTable.integer Y.weight Y.label (live.phase o) (live.wavelength o))
        (live.chart o) J₂ ell O {z} b := fun p =>
      ⟨hres (inter_subset_left.trans inter_subset_right) (tab₂ p).1,
       hres (inter_subset_left.trans inter_subset_right) (tab₂ p).2⟩
    have hmodes₃ : ∀ i : Fin Z.weight.count,
        ForcingJet J₂ ell O {z} (fun y => (fullIntegerVelocityOperators
          (WeightCarrierTable.integer Z.weight Z.label (live.phase o) (live.wavelength o)) (live.chart o) y (some i)).1) (c i) ∧
        ForcingJet J₂ ell O {z} (fun y => (fullIntegerVelocityOperators
          (WeightCarrierTable.integer Z.weight Z.label (live.phase o) (live.wavelength o)) (live.chart o) y (some i)).2) (c i) :=
      fun i => ⟨hres inter_subset_right (modes₃ i).1, hres inter_subset_right (modes₃ i).2⟩
    have he := nativeChart_mem_maximalAtlas (live.atlas.smoothChart o) (live.center o) live.scale
    have hjetRaw := quarticFourth_zero_mode_jet (kW U) (kW Y) (kW Z) (live.chart o) he J₂ ell O {z}
      opO hsubz subO hUmean hUnonzero a b c htab₁ htab₂ hmodes₃
    have hjetChart : ForcingJet J₂ ell O {z}
        (chartTensorField (live.chart o) (mixedFourthZeroTensor live U Y Z).val)
        (quarticSourcePrice (kW U) (kW Y) (kW Z) J₂ a b (Option.elim' 0 c) 0 2) :=
      ForcingJet.congr opO hsubz hjetRaw (fun y hy =>
        mixed_fourth_zero_tensor_chart site phase wave U Y Z o y (subO hy))
    let cOpt : Option (Fin Z.weight.count) → ℝ := Option.elim' 0 c
    have hcOptNN : ∀ i, 0 ≤ cOpt i := fun i => by
      cases i with
      | none => exact le_rfl
      | some j => exact (hmodes₃ j).1.budget.2.1
    have hcOptPays : P₃.Pays live.amplitude live.δ τ 2 (∑ l, cOpt l) := by
      simpa only [Fintype.sum_option, cOpt, Option.elim', zero_add] using pays₃
    have hPricePaid := quarticSourcePrice_pays (kW U) (kW Y) (kW Z) J₂ 2 0 a b cOpt
      live.positive live.small hδpos hτ
      ⟨fun i => (htab₁ i).1.budget.2.1, pays₁⟩
      (fun _ => ⟨fun i => (htab₂ i).1.budget.2.1, pays₂⟩)
      (fun _ => ⟨hcOptNN, hcOptPays⟩)
    have hScaled := ForcingJet.scale opO hsubz A_tight⁻¹ hjetChart
    have hBound : |A_tight⁻¹| * quarticSourcePrice (kW U) (kW Y) (kW Z) J₂ a b cOpt 0 2 ≤ 1 := by
      calc
        |A_tight⁻¹| * quarticSourcePrice (kW U) (kW Y) (kW Z) J₂ a b cOpt 0 2
            ≤ |A_tight⁻¹| * (quarticGramSeedRate J₂ P₁ P₂ P₃ 2).value live.amplitude live.δ τ 2 :=
              mul_le_mul_of_nonneg_left hPricePaid.bound (abs_nonneg _)
        _ ≤ ((quarticGramSeedRate J₂ P₁ P₂ P₃ 2).coefficient : ℝ) * site.amplitude ^ (2 * τ) :=
              coarseFourthTightScale_inv_mul_rate_le site.positive site.small hδpos hτ hLoss
        _ ≤ 1 := hCap
    exact ⟨O, opO, memO, hScaled.increase hBound⟩
  intro o
  have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have hSmoothRaw : ContDiffOn ℝ ∞
      (A_tight⁻¹ • chartTensorField (site.chart o) (mixedFourthZeroTensor live U Y Z).val)
      (site.chart o).target :=
    mixed_fourth_zero_tensor_regular live U Y Z A_tight⁻¹ (fun b z hz => by
      obtain ⟨O, opO, memO, hj⟩ := hLocal b z hz
      exact ⟨O, opO, memO, hj.smooth⟩) (site.chart o) he
  have hSmooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart o) T_unit.val) (site.chart o).target := by
    rw [chartTensorField_smulSymTensor]
    exact hSmoothRaw
  refine ⟨hSmooth, hSmooth, zero_le_one, ?_⟩
  intro k hk z hz
  obtain ⟨O, _, _, hj⟩ := hLocal o z hz
  rw [chartTensorField_smulSymTensor]
  exact hj.budget.2.2 k hk z (Set.mem_singleton z)

end CoarseFourthTensorJet

/-! ## Section 3: Discharging Arbitrary-Order Band-0 Coarse (`d₀`) Velocity Windows -/

section Band0HighOrderVelocityWindows

/-! ### 3A. Band-0 Primary `U₀`: Arbitrary-Order Coarse (`d₀`) Velocity Window with `loss = 2 * n` -/

private theorem fullIntegerVelocityOperators_eq_of_phase_germ
    {κ M : Type*} {n : ℕ} [DecidableEq κ]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (W : MixedPhysicalWeight κ n M) (e : OpenPartialHomeomorph M (E n))
    (φ₁ φ₂ : κ → E n → ℝ) (wave : κ → ℝ) (a : Fin W.weight.count) (k : κ)
    (hLabel : W.label a = Finsupp.single k 1)
    {z : E n} (hGerm : φ₁ k =ᶠ[𝓝 z] φ₂ k) :
    let tab₁ := WeightCarrierTable.integer W.weight W.label φ₁ wave
    let tab₂ := WeightCarrierTable.integer W.weight W.label φ₂ wave
    (fun y => (fullIntegerVelocityOperators tab₁ e y (some a)).1) =ᶠ[𝓝 z]
      (fun y => (fullIntegerVelocityOperators tab₂ e y (some a)).1) ∧
    (fun y => (fullIntegerVelocityOperators tab₁ e y (some a)).2) =ᶠ[𝓝 z]
      (fun y => (fullIntegerVelocityOperators tab₂ e y (some a)).2) := by
  intro tab₁ tab₂
  have hPhase : ∀ᶠ y in 𝓝 z, tab₁.phase a y = tab₂.phase a y := by
    filter_upwards [hGerm] with y hy
    simp only [tab₁, tab₂, WeightCarrierTable.integer, materialIntegerPhase, materialIntegerAngle,
      hLabel, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.sum_singleton,
      Finsupp.single_eq_same, Int.cast_one, one_mul, hy]
  constructor
  · filter_upwards [hPhase] with y hy
    simp only [fullIntegerVelocityOperators, weightPhaseSlot, hy]
  · filter_upwards [hPhase] with y hy
    simp only [fullIntegerVelocityOperators, weightPhaseSlot, hy]

private theorem fullIntegerVelocityOperators_zero_off_support
    {κ M : Type*} {n : ℕ} [DecidableEq κ]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (W : MixedPhysicalWeight κ n M) (e : OpenPartialHomeomorph M (E n))
    (φ : κ → E n → ℝ) (wave : κ → ℝ) (a : Fin W.weight.count)
    {z : E n} (hz : z ∈ e.target)
    (hOff : e.symm z ∉ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a)) :
    let tab := WeightCarrierTable.integer W.weight W.label φ wave
    ∃ O : Set (E n), IsOpen O ∧ z ∈ O ∧
      ForcingJet 0 ⟨1, zero_lt_one⟩ O {z} (fun _ => (0 : E n →L[ℝ] E (criticalDim n))) 0 ∧
      EqOn (fun y => (fullIntegerVelocityOperators tab e y (some a)).1) 0 O ∧
      EqOn (fun y => (fullIntegerVelocityOperators tab e y (some a)).2) 0 O := by
  intro tab
  have hOffR : e.symm z ∉ tsupport (W.weight.realField a) := fun h => hOff (Or.inl h)
  have hOffI : e.symm z ∉ tsupport (W.weight.imagField a) := fun h => hOff (Or.inr h)
  have hZeroR : W.weight.realField a =ᶠ[𝓝 (e.symm z)] 0 := notMem_tsupport_iff_eventuallyEq.mp hOffR
  have hZeroI : W.weight.imagField a =ᶠ[𝓝 (e.symm z)] 0 := notMem_tsupport_iff_eventuallyEq.mp hOffI
  have hCont : ContinuousAt (e.symm : E n → M) z := e.continuousAt_symm hz
  have hEvR : ∀ᶠ y in 𝓝 z, W.weight.realField a =ᶠ[𝓝 (e.symm y)] 0 := by
    have hOpen := eventually_eventually_nhds.mpr hZeroR
    exact hCont.eventually hOpen
  have hEvI : ∀ᶠ y in 𝓝 z, W.weight.imagField a =ᶠ[𝓝 (e.symm y)] 0 := by
    have hOpen := eventually_eventually_nhds.mpr hZeroI
    exact hCont.eventually hOpen
  obtain ⟨O, hOsub, opO, memO⟩ := eventually_nhds_iff.mp (hEvR.and hEvI)
  refine ⟨O, opO, memO, ForcingJet.zero, ?_, ?_⟩
  · intro y hy
    have hvelR : actualVelocity (I := 𝓘(ℝ, E n)) (W.weight.realField a) (e.symm y) = 0 := by
      ext u
      change (tangentSpaceCastModel (𝓡 (criticalDim n)) _)
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) (W.weight.realField a) (e.symm y) u) = 0
      rw [(hOsub y hy).1.mfderiv_eq, mfderiv_const]; simp
    have hvelI : actualVelocity (I := 𝓘(ℝ, E n)) (W.weight.imagField a) (e.symm y) = 0 := by
      ext u
      change (tangentSpaceCastModel (𝓡 (criticalDim n)) _)
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) (W.weight.imagField a) (e.symm y) u) = 0
      rw [(hOsub y hy).2.mfderiv_eq, mfderiv_const]; simp
    change (fullIntegerVelocityOperators tab e y (some a)).1 = 0
    simp only [fullIntegerVelocityOperators, weightRealSlot, weightImagSlot, hvelR, hvelI,
      ContinuousLinearMap.zero_comp, smul_zero, sub_self]
  · intro y hy
    have hvelR : actualVelocity (I := 𝓘(ℝ, E n)) (W.weight.realField a) (e.symm y) = 0 := by
      ext u
      change (tangentSpaceCastModel (𝓡 (criticalDim n)) _)
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) (W.weight.realField a) (e.symm y) u) = 0
      rw [(hOsub y hy).1.mfderiv_eq, mfderiv_const]; simp
    have hvelI : actualVelocity (I := 𝓘(ℝ, E n)) (W.weight.imagField a) (e.symm y) = 0 := by
      ext u
      change (tangentSpaceCastModel (𝓡 (criticalDim n)) _)
        (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) (W.weight.imagField a) (e.symm y) u) = 0
      rw [(hOsub y hy).2.mfderiv_eq, mfderiv_const]; simp
    change (fullIntegerVelocityOperators tab e y (some a)).2 = 0
    simp only [fullIntegerVelocityOperators, weightRealSlot, weightImagSlot, hvelR, hvelI,
      ContinuousLinearMap.zero_comp, smul_zero, neg_zero, sub_self]

/-- **Band-0 Primary `U₀` Arbitrary-Order Coarse (`d₀`) Velocity Window (`loss = 2 * n`)**:
Using `ChargedPhaseLayout.observer_germ` to identify `src` and `srcN` on every active mode's
actual support, and `returnedVelocity_at_observer` at width `v = d₀` (ZERO width-change factor!),
produces `installed.observedVelocityWindow U₀ o J₂ d₀ P₁ τ 0 z` for ANY `J₂ : ℕ` with
`P₁.loss = (n : ℝ≥0) * 2` (completely independent of `J₂`!). -/
theorem band0_primary_highOrder_observedVelocityWindow
    {n h : ℕ} {L Hh M : Type*} {S : Type} [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner xm) tensor metric laws bodies r xm}
    (E₀ : ReachedGaussianPartition R)
    (order p J J₂ sheets slots : ℕ) (C : ℝ) {stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (step₀ : Pos) (hstep₀ : (step₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ par.β)
    (w : Pos) (hd₀LeW : Real.sqrt (site.amplitude ^ blockExponent stage) ≤ (w : ℝ))
    (hBumps : E₀.PhysicalBumps R w) (hSiteSmall : (site.scale : ℝ) ≤ 1)
    (hCount : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (hCut : ∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (hλPos : 0 < rate)
    (hDamping : ∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value)
    (hAdmits : ∀ i a, E₀.admitsBand R order par (blockExponent stage) site.amplitude i a)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (hAtomCount : ∀ i l, (atoms i l).count ≤ slots)
    (fees : ℕ → ℝ × ℝ) (μcap sheetCap : ℝ≥0)
    (hLawMass : ∀ i : ↥E₀.labels, (E₀.gaussian R order i).law₀.real univ ≤ μcap)
    (hSheetMass : ∀ (i : ↥E₀.labels) a, ((R i.val).packet.density a : ℝ) ≤ sheetCap)
    (hPaid : ∀ (i : ↥E₀.labels) a j, j ≤ p →
      WeightedJetBound (J - j) w (E₀.equation R i).domain
        (fun z => (w : ℝ) ^ j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2)
    (other : (ℕ ⊕ ℕ) → M → ℝ) (later : (ℕ ⊕ ℕ) → ℝ) :
    let d₀ : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let band₀ : blockExponent stage = blockExponent stage ∨
        blockExponent stage = blockExponent stage + 2 * par.β := Or.inl rfl
    let prim := fun i => E₀.chargedGridPrimary R order p C par band₀ i d₀ step₀
    let U₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms prim (fun _ => (d₀ : ℝ) ^ 2), sampledPrimaryLabel⟩
    let wave := chargedWaveRegister U₀.weight.count d₀ later
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let massR : ℝ≥0 := ⟨Real.sqrt μcap, Real.sqrt_nonneg _⟩
    let materialR : ℝ≥0 := ⟨Real.sqrt ((sheetCap : ℝ) * physicalDensityPolynomialFee p 0 fees), Real.sqrt_nonneg _⟩
    let tariffJ₂ : ℝ := (2 : ℝ) ^ (J₂ + 1) * materialNativeAmplitudePrice site.atlas geometry (J₂ + 1) *
      ((groundParameterMenu n rate value hλPos).positionPrice (J₂ + 1) : ℝ)
    let countRate := primaryGridCountRate n (physicalMaterialOverlap (n := n) M L * sheets * slots) 2 2
    let chartJ₂ : ℝ≥0 := returnedVelocityChartPrice
      (site.atlas.returnedVelocityTransition site.window site.closed site.inside J₂) J₂
    let sourceCapR : ℝ≥0 := (massR * materialR) * tariffJ₂.toNNReal * (1 + (2 : ℝ≥0) ^ J₂ * value.toNNReal)
    let rateJ₂ : ForcingSeedRate := ⟨countRate.coefficient * (chartJ₂ * sourceCapR), (n : ℝ≥0) * 2⟩
    ∀ (src : Fin U₀.weight.count → FixedGaussianMaterial site),
      let phase := chargedPhaseRegister src other
      let installed := site.withMaterialPhases phase wave
      ∀ (cover : MixedPrimaryCover installed U₀),
        cover.countRate = countRate.coefficient →
        cover.loss = ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩ →
        E₀.ChargedBufferedLayout R cover src
          (E₀.chargedGridPhaseData R order step₀ d₀ atoms)
          (E₀.chargedGridRoom R order step₀ atoms) →
        ∀ o : L, ∀ z ∈ site.obs o,
          installed.observedVelocityWindow U₀ o J₂ d₀ rateJ₂ (par.β + par.η) 0 z := by
  classical
  intro d₀ band₀ prim U₀ wave geometry massR materialR tariffJ₂ countRate chartJ₂ sourceCapR rateJ₂
    src phase installed cover hCntEq hLossEq hLayout o z hz
  obtain ⟨coverN, _, _, srcN, hLayoutN, hRowsN⟩ :=
    E₀.charged_sitewise_native_velocities_on_buffer R order p J₂ sheets slots C par band₀
      site.small step₀ hstep₀ w hd₀LeW hBumps hSiteSmall hCount hCut rate value hλPos hDamping
      hAdmits atoms hAtomCount other later
  let layoutU := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
    Fin 1 × Fin (atoms j.1 j.2).count
  let enum : Fin U₀.weight.count ≃ layoutU := (Fintype.equivFin layoutU).symm
  let room := fun a : Fin U₀.weight.count => (enum a).1.1
  let pick := fun a : Fin U₀.weight.count =>
    (Fintype.equivFin (E₀.chargedGridIndex R (room a) step₀)).symm (enum a).1.2
  let center := fun a : Fin U₀.weight.count => physicalLatticeSite (step₀ : ℝ) (pick a).2.val
  let jac := ((step₀ : ℝ) / (d₀ : ℝ)) ^ n
  let scalar := fun a : Fin U₀.weight.count =>
    Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac * ((R (room a).val).packet.density (pick a).1 : ℝ) *
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d₀ (center a)))
  have hMesh : (step₀ : ℝ) ≤ (d₀ : ℝ) :=
    hstep₀.le.trans (mul_le_of_le_one_right d₀.property.le
      (Real.rpow_le_one site.positive.le site.small par.beta_pos.le))
  have hScalarCap (a : Fin U₀.weight.count) : scalar a ≤ (massR * materialR : ℝ≥0) := by
    have hc : center a ∈ (E₀.equation R (room a)).domain := by
      apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
      exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₀ _).mp (pick a).2.property
    exact E₀.charged_grid_magnitude_bound R order p J C (room a) (pick a).1 d₀ w step₀ hd₀LeW hMesh
      (center a) hc fees (hPaid _ _) μcap sheetCap (hLawMass _) (hSheetMass _ _) (atoms _ _) (enum a).2.2
  have hTarget : z ∈ (site.chart o).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
  have hd₀Small : (d₀ : ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le site.small (blockExponent_pos stage).le)).trans_eq Real.sqrt_one
  let active := activeIntegerPacketModes site.chart cover.source cover.body o z
  let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside J₂
  let eachFee : ℝ := (chartJ₂ : ℝ) * (sourceCapR : ℝ)
  have hEachNN : 0 ≤ eachFee := mul_nonneg chartJ₂.property sourceCapR.property
  let tabObs := fun t : L => WeightCarrierTable.integer U₀.weight U₀.label (installed.phase t) (installed.wavelength t)
  let phaseN := chargedPhaseRegister srcN other
  let installedN := site.withMaterialPhases phaseN wave
  let tabN := fun t : L => WeightCarrierTable.integer U₀.weight U₀.label (installedN.phase t) (installedN.wavelength t)
  have hCarried (a : Fin U₀.weight.count) (hit : a ∈ active) :
      ∃ O : Set (E n), IsOpen O ∧ z ∈ O ∧
        ForcingJet J₂ d₀ O {z} (fun y => (fullIntegerVelocityOperators (tabObs o) (site.chart o) y (some a)).1) eachFee ∧
        ForcingJet J₂ d₀ O {z} (fun y => (fullIntegerVelocityOperators (tabObs o) (site.chart o) y (some a)).2) eachFee := by
    by_cases hSupp : (site.chart o).symm z ∈ tsupport (U₀.weight.realField a) ∪ tsupport (U₀.weight.imagField a)
    · -- Active in the actual support: `z` belongs to BOTH `cover.body a` and `coverN.body a`,
      -- so `ChargedPhaseLayout.observer_germ` gives exact germ agreement between `src` and `srcN`!
      obtain ⟨_, _, _, _, hFreq, hWin, Ω, opΩ, hMarked, hDom, hRe, hIm⟩ := hRowsN a
      have hInN : (site.chart o).symm z ∈ (site.chart (coverN.source a)).symm '' coverN.body a :=
        hSupp.elim (coverN.realBody a) (coverN.imagBody a)
      have hInOrig : (site.chart o).symm z ∈ (site.chart (cover.source a)).symm '' cover.body a :=
        hSupp.elim (cover.realBody a) (cover.imagBody a)
      obtain ⟨p₀, hp₀, eqp⟩ := hInN
      let eN := site.chart (coverN.source a)
      have hAtSrc : (site.chart o).symm z ∈ eN.source := eqp ▸ eN.map_target (hDom (hMarked hp₀))
      have hAtP : eN ((site.chart o).symm z) = p₀ := by rw [← eqp]; exact eN.right_inv (hDom (hMarked hp₀))
      let rawFee := scalar a * tariffJ₂ * (1 + (2 : ℝ) ^ J₂ * ‖(srcN a).frequency‖)
      have hRawCap : rawFee ≤ (sourceCapR : ℝ) := by
        have hTariffNN : 0 ≤ tariffJ₂ := by
          dsimp only [tariffJ₂]
          obtain ⟨_, hq⟩ := E₀.physical_amplitude_observer R w hBumps hSiteSmall (J₂ + 1)
            (owner (room a).val) (∅ : Set (E n)) (empty_subset _)
          exact mul_nonneg (mul_nonneg (by positivity) (hq (room a)).1) (NNReal.coe_nonneg _)
        change scalar a * tariffJ₂ * (1 + (2 : ℝ) ^ J₂ * ‖(srcN a).frequency‖) ≤
          ((massR * materialR : ℝ≥0) : ℝ) * (tariffJ₂.toNNReal : ℝ) *
            (1 + (2 : ℝ) ^ J₂ * (value.toNNReal : ℝ))
        exact mul_le_mul
          (mul_le_mul (hScalarCap a) (Real.le_coe_toNNReal _) hTariffNN (NNReal.coe_nonneg _))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hFreq.trans (Real.le_coe_toNNReal _)) (by positivity)))
          (by positivity) (by positivity)
      have hTr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside J₂
      obtain ⟨V, opV, memV, hRR, hII⟩ := returnedVelocity_at_observer U₀ site phaseN wave
        (coverN.source a) o (some a) J₂ d₀ hd₀Small Ω (coverN.body a) opΩ z hTarget hAtSrc T
        (by exact_mod_cast hTr.1)
        (by change eN ((site.chart o).symm z) ∈ Ω; rw [hAtP]; exact hMarked hp₀)
        (by change eN ((site.chart o).symm z) ∈ coverN.body a; rw [hAtP]; exact hp₀)
        (fun l hl hle => hTr.2 site.center site.scale hSiteSmall _ _ z hz
          (hWin ⟨p₀, hp₀, eqp⟩) l hl (by omega))
        rawFee ⟨hRe, hIm⟩
      have hPrice : (chartJ₂ : ℝ) * rawFee ≤ eachFee :=
        mul_le_mul_of_nonneg_left hRawCap chartJ₂.property
      have hGermOrig := hLayout.1.observer_germ other a (site.chart o) hTarget hInOrig
      have hGermN := hLayoutN.1.observer_germ other a (site.chart o) hTarget hInN
      have hSrcEq : cover.source a = coverN.source a :=
        (hLayout.1 a).1.trans (hLayoutN.1 a).1.symm
      have hPhaseGerm : installed.phase o (.inl a.val) =ᶠ[𝓝 z] installedN.phase o (.inl a.val) := by
        change chargedPhaseRegister src other (.inl a.val) ∘ ((site.chart o).symm : E n → M) =ᶠ[𝓝 z]
          chargedPhaseRegister srcN other (.inl a.val) ∘ ((site.chart o).symm : E n → M)
        refine hGermOrig.trans ?_
        rw [hSrcEq]
        exact hGermN.symm
      have hOpGerm := fullIntegerVelocityOperators_eq_of_phase_germ U₀ (site.chart o)
        (installed.phase o) (installedN.phase o) (installed.wavelength o) a (.inl a.val) rfl hPhaseGerm
      obtain ⟨W, hWsub, opW, memW⟩ := eventually_nhds_iff.mp (hOpGerm.1.and hOpGerm.2)
      let U := V ∩ W
      have opU : IsOpen U := opV.inter opW
      have memU : z ∈ U := ⟨memV, memW⟩
      have hsubz : ({z} : Set (E n)) ⊆ U := Set.singleton_subset_iff.mpr memU
      have hRR' : ForcingJet J₂ d₀ U {z}
          (fun y => (fullIntegerVelocityOperators (tabN o) (site.chart o) y (some a)).1) eachFee :=
        ⟨(hRR.increase hPrice).smooth.mono inter_subset_left,
         (hRR.increase hPrice).budget.1.mono inter_subset_left,
         (hRR.increase hPrice).budget.2.1, (hRR.increase hPrice).budget.2.2⟩
      have hII' : ForcingJet J₂ d₀ U {z}
          (fun y => (fullIntegerVelocityOperators (tabN o) (site.chart o) y (some a)).2) eachFee :=
        ⟨(hII.increase hPrice).smooth.mono inter_subset_left,
         (hII.increase hPrice).budget.1.mono inter_subset_left,
         (hII.increase hPrice).budget.2.1, (hII.increase hPrice).budget.2.2⟩
      exact ⟨U, opU, memU,
        ForcingJet.congr opU hsubz hRR' (fun y hy => (hWsub y hy.2).1),
        ForcingJet.congr opU hsubz hII' (fun y hy => (hWsub y hy.2).2)⟩
    · -- Off the actual support: velocity operators vanish identically near `z`!
      obtain ⟨O, opO, memO, _, hEqR, hEqI⟩ := fullIntegerVelocityOperators_zero_off_support U₀
        (site.chart o) (installed.phase o) (installed.wavelength o) a hTarget hSupp
      have hsubz : ({z} : Set (E n)) ⊆ O := Set.singleton_subset_iff.mpr memO
      have hzJet : ForcingJet J₂ d₀ O {z} (0 : E n → (E n →L[ℝ] E (criticalDim n))) eachFee :=
        (ForcingJet.zero).increase hEachNN
      exact ⟨O, opO, memO,
        ForcingJet.congr opO hsubz hzJet hEqR,
        ForcingJet.congr opO hsubz hzJet hEqI⟩
  have hOff (a : Fin U₀.weight.count) (hOut : a ∉ active) :
      (site.chart o).symm z ∉ tsupport (U₀.weight.realField a) ∪ tsupport (U₀.weight.imagField a) := by
    intro hHit
    exact hOut (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHit.elim (cover.realBody a) (cover.imagBody a)⟩)
  have hMean := fullIntegerVelocityOperators_mean (tabObs o) (site.chart o)
    (original_mixed_chart_maximal (site := site) o) J₂ d₀ (site.chart o).target {z}
    (site.chart o).open_target (Set.singleton_subset_iff.mpr hTarget) Subset.rfl 0 le_rfl (by
      intro j _ y _
      change (d₀ : ℝ) ^ j * ‖iteratedFDeriv ℝ (j + 1) (fun _ : E n => (0 : E (criticalDim n))) y‖ ≤ 0
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (0 : E (criticalDim n)),
        Pi.zero_apply, norm_zero, mul_zero])
  obtain ⟨O, opO, memO, subO, hTable⟩ := exists_singleton_fullVelocityJetTable (tabObs o) (site.chart o)
    z hTarget J₂ d₀ (site.chart o).target (site.chart o).open_target hTarget active (fun _ => eachFee) 0
    hOff hMean hCarried
  let list : Option (Fin U₀.weight.count) → ℝ := Option.elim' 0 (fun a => if a ∈ active then eachFee else 0)
  refine ⟨O, list, opO, memO, subO, hTable, ?_⟩
  have hTotal : (∑ a, list a) = (active.card : ℝ) * eachFee := by
    rw [Fintype.sum_option]
    have hRes : (∑ i, list (some i)) = ∑ i ∈ active, list (some i) :=
      (Finset.sum_subset (Finset.subset_univ active) (fun _ _ hi => by simp [list, hi])).symm
    have hConst : (∑ i ∈ active, list (some i)) = ∑ _i ∈ active, eachFee :=
      Finset.sum_congr rfl (fun i hi => by simp [list, hi])
    rw [hRes, hConst]
    simp [list, nsmul_eq_mul]
  rw [hTotal]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hEachNN, ?_⟩
  have hCard : (active.card : ℝ) ≤ (countRate.coefficient : ℝ) *
      site.amplitude ^ (-(((n : ℝ≥0) * 2 : ℝ≥0) : ℝ) * (par.β + par.η)) := by
    refine (cover.count o z hz).trans ?_
    rw [hCntEq, hLossEq, NNReal.coe_mul]
    apply mul_le_mul_of_nonneg_left _ countRate.coefficient.property
    apply Real.rpow_le_rpow_of_exponent_ge site.positive site.small
    have hLnn : 0 ≤ (((n : ℝ≥0) * 2 : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    nlinarith only [mul_nonneg hLnn par.eta_pos.le]
  calc
    (active.card : ℝ) * eachFee
        ≤ ((countRate.coefficient : ℝ) *
            site.amplitude ^ (-(((n : ℝ≥0) * 2 : ℝ≥0) : ℝ) * (par.β + par.η))) * eachFee :=
          mul_le_mul_of_nonneg_right hCard hEachNN
    _ = rateJ₂.value site.amplitude site.δ (par.β + par.η) 0 := by
          dsimp only [rateJ₂, eachFee, ForcingSeedRate.value]
          simp only [NNReal.coe_mul, Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one]
          ring

/-! ### 3B. Band-0 Stage-0 Mean `E₀.triangleMean`: Arbitrary-Order Coarse (`d₀`) Velocity Bound (`loss = 0`) -/

/-- **Band-0 `E₀.triangleMean` Arbitrary-Order Coarse Velocity Bound (`loss = 0`, `prior = 1`)**:
Wraps `E₀.triangleMean_observation_from_paid_sources` at ANY order `J₂ : ℕ`, using `d₀ ≤ w`
and `(33 / 128) * site.δ ^ (3 / 2) ≤ w` (so `w⁻¹ ≤ (128 / 33) * site.δ ^ (-3 / 2)` with ZERO `h`-loss!). -/
theorem band0_triangleMean_highOrder_velocity_bound
    {n h : ℕ} {L Hh M : Type*} {S : Type} [Fintype L] [DecidableEq L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := h) site (owner xm) tensor metric laws bodies r xm}
    (E₀ : ReachedGaussianPartition R)
    (stage order p J₂ depthH : ℕ) (hEnough : J₂ + 1 + p ≤ depthH) (C : ℝ)
    (par : PhysicalFeedbackParameters n stage)
    (hsiteExp : site.exponent = blockExponent stage + 2 * par.β)
    (w : Pos) (hwEq : (w : ℝ) = ((1 + 32 : ℝ) * site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640)) / 128)
    (hwOne : (w : ℝ) ≤ 1) (hBumps : E₀.PhysicalBumps R w) (hSiteSmall : (site.scale : ℝ) ≤ 1)
    (hd₀LeW : Real.sqrt (site.amplitude ^ blockExponent stage) ≤ (w : ℝ))
    (count : ℕ) (hCounts : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ count)
    (hCut : ∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value mass joint : ℝ) (hλPos : 0 < rate)
    (hDamping : ∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value)
    (hMassOne : 1 ≤ mass) (B K : ℝ) (hK : 0 ≤ K) (fee : ℕ → ℝ × ℝ)
    (hShape : ∀ i : ↥E₀.labels,
      WeightedJetBound (J₂ + 1) w (R i.val).active (R i.val).normal.row B ∧
      WeightedJetBound (J₂ + 1) w (R i.val).active (R i.val).normal.frame 2 ∧
      (∀ z ∈ (R i.val).active, FullMetricRowJetPrice metric 0 K ((R i.val).normal.row z)))
    (hLawMass : ∀ i : ↥E₀.labels, (E₀.gaussian R order i).law₀.real univ ≤ mass)
    (hSheetMass : ∀ (i : ↥E₀.labels) a, ((R i.val).packet.density a : ℝ) ≤ mass)
    (hGauss : ∀ i : ↥E₀.labels, ∀ Z ⊆ (R i.val).packet.window,
      (R i.val).packet.JointCoefficientPrice depthH w Z joint)
    (hAll : ∀ j ≤ depthH, ∀ i : ↥E₀.labels,
      WeightedJetBound (depthH - j) w (E₀.equation R i).domain
        (fun z => (w : ℝ) ^ j • (E₀.sharedTargets R order C j).chartRead i z) (fee j).1 ∧
      ∀ a, WeightedJetBound (depthH - j) w (E₀.equation R i).domain
        (fun z => (w : ℝ) ^ j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fee j).2) :
    let d₀ : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let A := materialNativeAmplitudePrice site.atlas ⟨site.window, site.closed, site.inside⟩ (J₂ + 1 + 1)
    let V := nativeMaterialCoefficientPrice n count (J₂ + 1) 0 A mass joint rate value hλPos
    let Kgeo := normalMeanGeometryPrice n J₂ ((1 + ‖materialEntryDecode tensor‖ * K)⁻¹)
      (∑ l : Fin h, ‖physicalNormalColumnRead tensor l‖ * B) 2
    let q := fun j : Fin (p + 1) => (2 : ℝ) ^ (J₂ + 1) * (2 ^ (J₂ + 1) * A * A) * (fee j.val).1 +
      ‖integerFeedbackStressRead tensor‖ * ((1 + mass * |(fee j.val).2|) * V)
    let PJ := fun j : Fin (p + 1) => |Kgeo * (‖normalMeanStressReader tensor‖ * q j)|
    let C_mean : ℝ := (128 / 33 : ℝ) * ((physicalMaterialOverlap (n := n) M L : ℝ) *
      (normalMeanChartPrice site J₂ : ℝ) * ∑ j : Fin (p + 1), PJ j)
    let rateM : ForcingSeedRate := ⟨C_mean.toNNReal, 0⟩
    ∀ τ : ℝ, ∀ o : L, ∀ z ∈ site.obs o,
      let meanFee := C_mean * site.δ ^ (-3 / 2 : ℝ)
      rateM.Pays site.amplitude site.δ τ 1 meanFee ∧
      ∀ k ≤ J₂, (d₀ : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1)
        ((E₀.triangleMean R order p C d₀).field ∘ ((site.chart o).symm : E n → M)) z‖ ≤ meanFee := by
  intro d₀ A V Kgeo q PJ C_mean rateM τ o z hz meanFee
  have hObs := (E₀.triangleMean_observation_from_paid_sources R order p J₂ depthH hEnough C
    w hwOne hBumps hSiteSmall count hCounts hCut rate value mass joint hλPos hDamping hMassOne
    B K hK fee hShape hLawMass hSheetMass hGauss hAll d₀ d₀.property.le o z hz).1
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hSumNN : 0 ≤ ∑ j : Fin (p + 1), PJ j := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hCmeanNN : 0 ≤ C_mean := by dsimp only [C_mean]; positivity
  have hInvW : (w : ℝ)⁻¹ ≤ (128 / 33 : ℝ) * site.δ ^ (-3 / 2 : ℝ) := by
    have hExpLe : blockExponent stage / 2 - blockExponent stage / 640 ≤
        (3 / 2 : ℝ) * (blockExponent stage + 2 * par.β) := by
      linarith only [blockExponent_pos stage, par.beta_pos]
    have hPow : site.δ ^ (3 / 2 : ℝ) ≤
        site.amplitude ^ (blockExponent stage / 2 - blockExponent stage / 640) := by
      change (site.amplitude ^ site.exponent) ^ (3 / 2 : ℝ) ≤ _
      rw [hsiteExp, ← Real.rpow_mul site.positive.le]
      exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [hExpLe])
    have hwGe : (33 / 128 : ℝ) * site.δ ^ (3 / 2 : ℝ) ≤ (w : ℝ) := by
      rw [hwEq]; linarith only [hPow]
    have hLhsPos : 0 < (33 / 128 : ℝ) * site.δ ^ (3 / 2 : ℝ) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos hδpos _)
    have hInv := inv_anti₀ hLhsPos hwGe
    have hRhs : ((33 / 128 : ℝ) * site.δ ^ (3 / 2 : ℝ))⁻¹ = (128 / 33 : ℝ) * site.δ ^ (-3 / 2 : ℝ) := by
      rw [mul_inv, show ((33 / 128 : ℝ))⁻¹ = 128 / 33 by norm_num, ← Real.rpow_neg hδpos.le,
        show -(3 / 2 : ℝ) = -3 / 2 by ring]
    exact hInv.trans_eq hRhs
  have hPays : rateM.Pays site.amplitude site.δ τ 1 meanFee := by
    refine ⟨mul_nonneg hCmeanNN (Real.rpow_nonneg hδpos.le _), ?_⟩
    dsimp only [rateM, meanFee, ForcingSeedRate.value]
    simp only [NNReal.coe_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one, Nat.cast_one]
    rw [show -3 * (1 : ℝ) / 2 = (-3 / 2 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C_mean) (Real.rpow_nonneg hδpos.le _)
  refine ⟨hPays, ?_⟩
  intro k hk
  have hdLeWpow : (d₀ : ℝ) ^ k ≤ (w : ℝ) ^ k := pow_le_pow_left₀ d₀.property.le hd₀LeW k
  have hRatio : ∀ j : Fin (p + 1), ((d₀ : ℝ) / (w : ℝ)) ^ j.val ≤ 1 := fun j =>
    pow_le_one₀ (div_nonneg d₀.property.le w.property.le) ((div_le_one w.property).mpr hd₀LeW)
  have hSumLe : (∑ j : Fin (p + 1), ((d₀ : ℝ) / (w : ℝ)) ^ j.val * PJ j) ≤
      ∑ j : Fin (p + 1), PJ j :=
    Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_left (abs_nonneg _) (hRatio j)
  have hStep1 := (mul_le_mul_of_nonneg_right hdLeWpow (norm_nonneg _)).trans (hObs k hk)
  refine hStep1.trans ?_
  calc
    (((physicalMaterialOverlap (n := n) M L : ℝ) * (normalMeanChartPrice site J₂ : ℝ)) / (w : ℝ)) *
        (∑ j : Fin (p + 1), ((d₀ : ℝ) / (w : ℝ)) ^ j.val * PJ j)
        = (w : ℝ)⁻¹ * (((physicalMaterialOverlap (n := n) M L : ℝ) * (normalMeanChartPrice site J₂ : ℝ)) *
            (∑ j : Fin (p + 1), ((d₀ : ℝ) / (w : ℝ)) ^ j.val * PJ j)) := by ring
    _ ≤ ((128 / 33 : ℝ) * site.δ ^ (-3 / 2 : ℝ)) *
          (((physicalMaterialOverlap (n := n) M L : ℝ) * (normalMeanChartPrice site J₂ : ℝ)) *
            (∑ j : Fin (p + 1), PJ j)) := by
          exact mul_le_mul hInvW
            (mul_le_mul_of_nonneg_left hSumLe (by positivity))
            (by positivity) (by positivity)
    _ = meanFee := by dsimp only [meanFee, C_mean]; ring

/-! ### 3C. Band-0 Multi-Letter Words of `Y_w` (`degree = 0`) and `Z_w` (`degree = 1`) -/

/-- **Band-0 Multi-Letter Words Arbitrary-Order Coarse (`d₀`) Mode Velocity Window**:
Applies `exists_rawWord_native_velocity_price_of_germ` at arbitrary `(J₂, L)` on Band-0
(`(D a).exponent = blockExponent stage`, so `Real.sqrt (h ^ (D a).exponent) = d₀`, ZERO width change!)
+ `returnedVelocity_at_observer` to prove `ModeVelocityWindow live W o J₂ d₀` with
**`loss = seedRate.loss`** (ZERO `J₂`-growth in `h`-exponent!) and `prior = degree + 1`. -/
theorem band0_multiLetter_words_highOrder_modeVelocityWindow
    {κ «ι» J S F M : Type*} {n q : ℕ} [DecidableEq κ] [Fintype «ι»]
    [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (basisX : Module.Basis J ℝ (StrongDual ℝ (E n))) (basis : Module.Basis J ℝ F)
    (R_high : MixedInverseRates) (J₂ L : ℕ) (det : ℝ≥0) :
    ∃ gain : ℝ, ∃ coeff : ℝ≥0, 1 ≤ gain ∧
      ∀ (site : MixedPhysicalSite κ «ι» n M) (phase : κ → M → ℝ) (wave : κ → ℝ)
        (stage : ℕ) (W : MixedPhysicalWeight κ n M)
        (srcChart : Fin W.weight.count → «ι»)
        (word : Fin W.weight.count → MixedIntegerWord κ «ι» S F n q)
        (seedRate : ForcingSeedRate) (degree : ℕ) (τ : ℝ),
        let live := site.withMaterialPhases phase wave
        let d₀ : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent stage),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside J₂
        let chartJ₂ : ℝ≥0 := returnedVelocityChartPrice T J₂
        let outRate : ForcingSeedRate := (ForcingSeedRate.fixed (chartJ₂ * coeff)).times seedRate
        site.δ ≤ site.amplitude ^ blockExponent stage →
        ∀ (o : «ι») (z : E n) (_hz : z ∈ site.obs o) (active : Finset (Fin W.weight.count)),
          (∀ a, a ∉ active →
            (site.chart o).symm z ∉ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a)) →
          (∀ a ∈ active,
            (word a).exponent = blockExponent stage ∧
            site.δ ^ (1 / 2 : ℝ) ≤ (det : ℝ) * (word a).determinant ∧
            gain * (site.amplitude ^ blockExponent stage /
              ((d₀ : ℝ) * (word a).determinant)) ≤ 1 ∧
            Nonempty (R_high.words j basisX basis (word a) (site.chart (srcChart a))
              site.G site.slope site.amplitude (J₂ + 3 + L)) ∧
            (site.chart o).symm z ∈ (site.chart (srcChart a)).source ∧
            (site.chart (srcChart a)) ((site.chart o).symm z) ∈ (word a).domain ∧
            (site.chart (srcChart a)) ((site.chart o).symm z) ∈ (word a).samples ∧
            (site.chart o).symm z ∈ site.window (srcChart a) ∧
            (WeightCarrierTable.integer W.weight W.label (live.phase (srcChart a)) (live.wavelength (srcChart a))).phase a =
              materialIntegerPhase (word a).label (word a).phase (word a).wavelength ∧
            (∀ y ∈ (word a).domain, ∀ c : Fin (criticalDim n),
              let geo := (word a).geometry j (site.chart (srcChart a)) site.G site.slope site.amplitude
              let A := fun d : Fin (L + 1) => (geo.envelopes (word a).forcing d.val).1
              let B := fun d : Fin (L + 1) => (geo.envelopes (word a).forcing d.val).2
              (fun x => (W.weight.realField a ((site.chart (srcChart a)).symm x) c : ℂ) +
                Complex.I * (W.weight.imagField a ((site.chart (srcChart a)).symm x) c : ℂ)) =ᶠ[𝓝 y]
                fun x => materialIntegerPhase (word a).label (word a).phase (word a).wavelength x *
                  integerComplexEnvelope (∑ d, A d) (∑ d, B d) c x)) →
          seedRate.Pays site.amplitude site.δ τ degree (∑ a ∈ active, (word a).seed) →
          ModeVelocityWindow live W o J₂ d₀ outRate τ (degree + 1) z := by
  classical
  obtain ⟨gain, slot, hgain, _, hbuy⟩ :=
    exists_rawWord_native_velocity_price_of_germ (κ := κ) (M := M) («ι» := «ι») (q := q)
      j basisX basis R_high J₂ L det
  refine ⟨gain, slot.coefficient, hgain, ?_⟩
  intro site phase wave stage W srcChart word seedRate degree τ live d₀ T chartJ₂ outRate
    hδLeCoarse o z hz active hOff hActive hSeedPays
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hTarget : z ∈ (site.chart o).target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
  have hCoarseLe1 : site.amplitude ^ blockExponent stage ≤ 1 :=
    Real.rpow_le_one site.positive.le site.small (blockExponent_pos stage).le
  have hd₀Small : (d₀ : ℝ) ≤ 1 :=
    (Real.sqrt_le_sqrt hCoarseLe1).trans_eq Real.sqrt_one
  have hTr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside J₂
  let tab := fun t : «ι» => WeightCarrierTable.integer W.weight W.label (live.phase t) (live.wavelength t)
  let feeOf : Fin W.weight.count → ℝ := fun a =>
    if a ∈ active then ((chartJ₂ * slot.coefficient : ℝ≥0) : ℝ) * site.δ ^ (-3 / 2 : ℝ) * (word a).seed else 0
  have hPatch (a : Fin W.weight.count) :
      ∃ O : Set (E n), IsOpen O ∧ z ∈ O ∧
        ForcingJet J₂ d₀ O {z} (fun y => (fullIntegerVelocityOperators (tab o) (site.chart o) y (some a)).1) (feeOf a) ∧
        ForcingJet J₂ d₀ O {z} (fun y => (fullIntegerVelocityOperators (tab o) (site.chart o) y (some a)).2) (feeOf a) := by
    by_cases ha : a ∈ active
    · obtain ⟨hExp, hFloor, hSmall, ⟨raw⟩, hHit, hDom, hSamp, hWin, hSamePhase, hGerm⟩ := hActive a ha
      have heSrc := nativeChart_mem_maximalAtlas (site.atlas.smoothChart (srcChart a)) (site.center (srcChart a)) site.scale
      have hdw : site.δ ≤ site.amplitude ^ (word a).exponent := by rw [hExp]; exact hδLeCoarse
      have hw1 : site.amplitude ^ (word a).exponent ≤ 1 := by rw [hExp]; exact hCoarseLe1
      have hSm' : gain * (site.amplitude ^ (word a).exponent /
          (Real.sqrt (site.amplitude ^ (word a).exponent) * (word a).determinant)) ≤ 1 := by
        simpa only [hExp] using hSmall
      obtain ⟨fee, hfeeNN, hfeeBound, hRead⟩ := hbuy (word a) (site.chart (srcChart a)) heSrc
        site.G (contMDiff_const_rescale site.reference site.smooth (site.scale : ℝ)⁻¹)
        site.slope site.amplitude site.δ site.slope_le site.positive hδpos
        hdw hw1 hFloor hSm' raw
      have hGerm' : ∀ y ∈ (word a).domain, ∀ c : Fin (criticalDim n),
          let geo := (word a).geometry j (site.chart (srcChart a)) site.G site.slope site.amplitude
          let A := fun d : Fin (L + 1) => (geo.envelopes (word a).forcing d.val).1
          let B := fun d : Fin (L + 1) => (geo.envelopes (word a).forcing d.val).2
          (fun x => (W.weight.realField a ((site.chart (srcChart a)).symm x) c : ℂ) +
            Complex.I * (W.weight.imagField a ((site.chart (srcChart a)).symm x) c : ℂ)) =ᶠ[𝓝 y]
            fun x => (tab (srcChart a)).phase a x * integerComplexEnvelope (∑ d, A d) (∑ d, B d) c x := by
        intro y hy c
        rw [hSamePhase]
        exact hGerm y hy c
      obtain ⟨hRe2, hIm2⟩ := hRead W.weight (tab (srcChart a)) a hSamePhase hGerm'
      have hEllEq : (⟨Real.sqrt (site.amplitude ^ (word a).exponent),
          Real.sqrt_pos.2 (Real.rpow_pos_of_pos site.positive _)⟩ : Pos) = d₀ :=
        Subtype.ext (by simp only [d₀, hExp])
      have hReD₀ : ForcingJet (J₂ + 2) d₀ (word a).domain (word a).samples
          (fun y => (fullIntegerVelocityOperators (tab (srcChart a)) (site.chart (srcChart a)) y (some a)).1) fee :=
        hEllEq ▸ hRe2
      have hImD₀ : ForcingJet (J₂ + 2) d₀ (word a).domain (word a).samples
          (fun y => (fullIntegerVelocityOperators (tab (srcChart a)) (site.chart (srcChart a)) y (some a)).2) fee :=
        hEllEq ▸ hIm2
      have hReJ₂ : ForcingJet J₂ d₀ (word a).domain (word a).samples
          (fun y => (fullIntegerVelocityOperators (tab (srcChart a)) (site.chart (srcChart a)) y (some a)).1) fee := by
        have h := hReD₀.change_width (v := d₀) (k := J₂) (Nat.le_add_right J₂ 2) Subset.rfl Subset.rfl
        simpa only [div_self d₀.property.ne', max_self, one_pow, one_mul] using h
      have hImJ₂ : ForcingJet J₂ d₀ (word a).domain (word a).samples
          (fun y => (fullIntegerVelocityOperators (tab (srcChart a)) (site.chart (srcChart a)) y (some a)).2) fee := by
        have h := hImD₀.change_width (v := d₀) (k := J₂) (Nat.le_add_right J₂ 2) Subset.rfl Subset.rfl
        simpa only [div_self d₀.property.ne', max_self, one_pow, one_mul] using h
      obtain ⟨O, opO, memO, hObsR, hObsI⟩ := returnedVelocity_at_observer W site phase wave
        (srcChart a) o (some a) J₂ d₀ hd₀Small (word a).domain (word a).samples raw.openDomain
        z hTarget hHit T (by exact_mod_cast hTr.1) hDom hSamp
        (fun l hl hle => hTr.2 site.center site.scale site.smallScale _ _ z hz hWin l hl (by omega))
        fee ⟨hReJ₂, hImJ₂⟩
      have hPrice : (chartJ₂ : ℝ) * fee ≤ feeOf a := by
        simp only [feeOf, if_pos ha, NNReal.coe_mul]
        calc
          (chartJ₂ : ℝ) * fee ≤ (chartJ₂ : ℝ) * ((slot.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ) * (word a).seed) :=
            mul_le_mul_of_nonneg_left hfeeBound chartJ₂.property
          _ = (chartJ₂ : ℝ) * (slot.coefficient : ℝ) * site.δ ^ (-3 / 2 : ℝ) * (word a).seed := by ring
      exact ⟨O, opO, memO, hObsR.increase hPrice, hObsI.increase hPrice⟩
    · obtain ⟨O, opO, memO, _, hEqR, hEqI⟩ := fullIntegerVelocityOperators_zero_off_support W
        (site.chart o) (live.phase o) (live.wavelength o) a hTarget (hOff a ha)
      have hsubz : ({z} : Set (E n)) ⊆ O := Set.singleton_subset_iff.mpr memO
      have hZero : ForcingJet J₂ d₀ O {z} (0 : E n → (E n →L[ℝ] E (criticalDim n))) (feeOf a) := by
        simp only [feeOf, if_neg ha]; exact ForcingJet.zero
      exact ⟨O, opO, memO, ForcingJet.congr opO hsubz hZero hEqR, ForcingJet.congr opO hsubz hZero hEqI⟩
  choose O_a op_a mem_a re_a im_a using hPatch
  let O := (site.chart o).target ∩ ⋂ a : Fin W.weight.count, O_a a
  have opO : IsOpen O := (site.chart o).open_target.inter (isOpen_iInter_of_finite op_a)
  have memO : z ∈ O := ⟨hTarget, mem_iInter.mpr mem_a⟩
  have subO : O ⊆ (site.chart o).target := inter_subset_left
  refine ⟨O, feeOf, opO, memO, subO, fun a => ?_, ?_⟩
  · have hSub : O ⊆ O_a a := inter_subset_right.trans (iInter_subset O_a a)
    exact ⟨⟨(re_a a).smooth.mono hSub, (re_a a).budget.1.mono hSub, (re_a a).budget.2.1, (re_a a).budget.2.2⟩,
      ⟨(im_a a).smooth.mono hSub, (im_a a).budget.1.mono hSub, (im_a a).budget.2.1, (im_a a).budget.2.2⟩⟩
  · have hSum : (∑ a : Fin W.weight.count, feeOf a) =
        ((chartJ₂ * slot.coefficient : ℝ≥0) : ℝ) * site.δ ^ (-3 / 2 : ℝ) * (∑ a ∈ active, (word a).seed) := by
      rw [Finset.mul_sum]
      calc
        ∑ a : Fin W.weight.count, feeOf a
            = ∑ a ∈ active, feeOf a :=
              (Finset.sum_subset (Finset.subset_univ active) (fun a _ ha => by simp [feeOf, ha])).symm
        _ = ∑ a ∈ active, ((chartJ₂ * slot.coefficient : ℝ≥0) : ℝ) * site.δ ^ (-3 / 2 : ℝ) * (word a).seed :=
              Finset.sum_congr rfl (fun a ha => by simp [feeOf, ha])
    have hSlotPays : (ForcingSeedRate.fixed (chartJ₂ * slot.coefficient)).Pays site.amplitude site.δ τ 1
        (((chartJ₂ * slot.coefficient : ℝ≥0) : ℝ) * site.δ ^ (-3 / 2 : ℝ)) := by
      refine ⟨mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg hδpos.le _), ?_⟩
      unfold ForcingSeedRate.value ForcingSeedRate.fixed
      simp only [NNReal.coe_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one, Nat.cast_one]
      rw [show -3 * (1 : ℝ) / 2 = (-3 / 2 : ℝ) by norm_num]
    rw [hSum]
    simpa only [add_comm 1 degree] using hSlotPays.mul site.positive hδpos hSeedPays

end Band0HighOrderVelocityWindows

/-! ## Section 4: End-to-End Stage-2 Band-1 Closure (`stage2_band1_closure_from_coarse_fourth_velocity`) -/

section EndToEndStage2Closure

/-- **End-to-End Stage-2 Band-1 Closure from Arbitrary-Order Coarse `E_40` Velocity Windows**:
Given:
- Band-0 `(U₀, Y_w, Z_w)` on `Sum.inl` with arbitrary-order `J₂` coarse (`d₀`) velocity windows
  whose `ForcingSeedRate` losses are bounded by `L_std`,
- Pre-selected Band-1 Joint-LLL packets `packets₁` on `E₀c` (chosen BEFORE `T_unit`),
- Pre-state `h`-caps absorbing `(quarticGramSeedRate J₂ P₁ P₂ P₃ 2).coefficient * h ^ (2 * τ) ≤ 1`
  and `C_mean₂ * h ^ (1 / 160) ≤ 1`,
- Universal `1 ≤ (rawCost.meanMovement 2 : ℝ)` and `(costs.meanError 0 : ℝ) ≤ (rawCost.meanError 2 : ℝ)`
  (100% independent of `J₂` and `p₂`!),
simultaneously produces on the **shared combined `(phase, wave)`**:
1. `P₀` (`Sum.inr`, `mean = 0`, smooth `imagField`), `src₂`, `cover₂`, `raw₂` (`pricedGridParameters ... raw₂ = par`),
2. Actual Stage-2 `MaterialGridMeanData ... site phase wave stage m rates rawCost U₀ (Y_w + √A_tight • P₀) (Z_w + R) 2`
   (breaking the `ker(II_F)` obstruction with ZERO `J₂`-growth in `rawCost`!),
3. Promoted Stage-1 `observedVelocityWindow` for `scaleMixedWeight P₀ (Real.sqrt A_tight)` at `prior = 1`
   with rate `(bookOut₂.2 0).times ⟨1, coarseFourthTightLoss L_std⟩`. -/
theorem stage2_band1_closure_from_coarse_fourth_velocity {n : ℕ} {M : Type u}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {«ι» : Type v} [Fintype «ι»] [DecidableEq «ι»]
    {Test : Type*} [Fintype Test]
    {codim₁ : ℕ} {BIdx F₁ : Type*} [Fintype BIdx] [DecidableEq BIdx]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (normal : Module.Basis BIdx ℝ F₁)
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    {Hh₀ : Type*}
    {laws₀ : Hh₀ → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies₀ : Hh₀ → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)}
    {own : M → «ι»} {chart : «ι» → M}
    (stage m order p₂ J₂ degree slots sheets ν : ℕ)
    (rates : Fin 3 → MixedInverseRates) (costs rawCost : NativeGridSeedCosts)
    (dimension : Test → ℕ) (exponent : Test → {s : ℝ // 0 < s})
    (meanPosition meanVelocity : ℝ≥0)
    (radius rate value mass joint M₀ γ slow rowCost inverseCost angleCost coord epsAt : ℝ)
    (hradiusNN : 0 ≤ radius) (hλPos : 0 < rate) (hMassOne : 1 ≤ mass)
    (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) (hOneSlow : 1 ≤ slow) (hOneCoord : 1 ≤ coord)
    (hmean0Loss : (costs.mean 0).loss = 0) (hmeanErr : 3 * epsAt ≤ (costs.meanError 0 : ℝ))
    (hcharts : ∀ i, (site.atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ, E n) (chart i))
    (hcover : ∀ i, originalCutoffBody site.atlas chart i ⊆ interior (site.window i))
    (par : PhysicalFeedbackParameters n stage)
    (hparEq : par = pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas
      ⟨site.window, site.closed, site.inside⟩ stage m rates
      (calibratedSpatialMomentGaussianSeedCosts costs site.atlas
        ⟨site.window, site.closed, site.inside⟩ stage m 1 1 dimension exponent 1 1 1 1))
    (hsiteExp : site.exponent = blockExponent stage + 2 * par.β)
    (hShape : quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + p₂ + 5 ≤ J₂)
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀ met
      (nativeRadialLaws laws₀) (nativeRadialBodies bodies₀) (radius * site.amplitude ^ par.β) xm)
    (d₀ : Pos) (hd₀Eq : (d₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage))
    (hd₀One : (d₀ : ℝ) ≤ 1)
    (hwide : ∀ xm : M, 256 * (d₀ : ℝ) < (R xm).radius)
    (E₀c : ReachedGaussianPartition (fun xm =>
      originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ)) (by positivity)
        (by linarith only [hwide xm, d₀.property])))
    (hBumpsC : E₀c.PhysicalBumps _ d₀)
    -- Band-0 weights `(U₀, Y_w, Z_w)` on `Sum.inl` and cross-response `R_cross` on `Sum.inr`
    (phaseL : (ℕ ⊕ ℕ) → M → ℝ) (waveL : (ℕ ⊕ ℕ) → ℝ)
    (U₀ Y_w Z_w R_cross : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
    (hU₀Left : HasOnlyLeftLabels U₀) (hYwLeft : HasOnlyLeftLabels Y_w)
    (hZwLeft : HasOnlyLeftLabels Z_w)
    (hRcrossRight : HasSomeRightLabel R_cross) (hRcrossMean : R_cross.weight.mean = 0)
    (hU₀Mean : U₀.weight.mean = 0)
    (coverU₀ : MixedPrimaryCover (site.withMaterialPhases phaseL waveL) U₀)
    -- Band-0 arbitrary-order `J₂` coarse (`d₀`) velocity windows + standard loss budget
    (P₁ P₂ P₃ : ForcingSeedRate) (L_std : ℝ≥0)
    (hUvel : ∀ o : «ι», ∀ z ∈ site.obs o,
      (site.withMaterialPhases phaseL waveL).observedVelocityWindow U₀ o J₂ d₀ P₁ (par.β + par.η) 0 z)
    (hYvel : ∀ o : «ι», ∀ z ∈ site.obs o,
      (site.withMaterialPhases phaseL waveL).observedVelocityWindow Y_w o J₂ d₀ P₂ (par.β + par.η) 1 z)
    (hZvel : ∀ o : «ι», ∀ z ∈ site.obs o,
      ModeVelocityWindow (site.withMaterialPhases phaseL waveL) Z_w o J₂ d₀ P₃ (par.β + par.η) 2 z)
    (hLossLe : (quarticGramSeedRate J₂ P₁ P₂ P₃ 2).loss ≤ L_std)
    (hβSmall : par.β < blockExponent stage / 400000)
    (hLossRes : ((L_std : ℝ) + 2) * (par.β + par.η) < blockExponent stage / 64)
    (hFourthCap : ((quarticGramSeedRate J₂ P₁ P₂ P₃ 2).coefficient : ℝ) *
      site.amplitude ^ (2 * (par.β + par.η)) ≤ 1)
    -- Room geometry & pre-selected Band-1 Joint-LLL packets
    (m₀ : ↥E₀c.labels → ℕ) (slotsEq : ∀ i, Fin (m₀ i) ≃ Fin (R i.val).packet.count)
    (hSize : ∀ i, m₀ i ≤ sheets)
    (hCount : ∀ i : ↥E₀c.labels, (R i.val).packet.count ≤ sheets)
    (hObsDom : ∀ i : ↥E₀c.labels,
      (E₀c.equation (fun xm => originalSpatialSiteRoom_shrinkRadius (R xm) (32 * (d₀ : ℝ))
        (by positivity) (by linarith only [hwide xm, d₀.property])) i).domain ⊆ site.obs (own i.val))
    (hDamping : ∀ i : ↥E₀c.labels,
      (R i.val).packet.PolynomialGaussianBounds (radius * site.amplitude ^ par.β) rate value)
    (hLawMass : ∀ i : ↥E₀c.labels,
      (compactMaterialHaar (R i.val).packet.commonBody (R i.val).packet.commonHaar).real Set.univ ≤ mass)
    (hSheetMass : ∀ (i : ↥E₀c.labels) a, ((R i.val).packet.density a : ℝ) ≤ mass)
    (hRawNorm : ∀ i : ↥E₀c.labels, ∀ z ∈ (R i.val).packet.window,
      ‖(R i.val).packet.templateRaw (slotsEq i) z‖ ≤ M₀)
    (hRawMargin : ∀ i : ↥E₀c.labels, ∀ z ∈ (R i.val).packet.window, ∀ a : Fin (m₀ i),
      ∀ u : E n, ‖u‖ = 1 →
        let p := (R i.val).packet.templateRaw (slotsEq i) z a
        ∃ q, γ ≤ inner ℝ (p.2.1 (p.1 q)) u)
    (hRawJet : ∀ i : ↥E₀c.labels,
      WeightedJetBound J₂ d₀ (R i.val).packet.window ((R i.val).packet.templateRaw (slotsEq i)) slow)
    (hGaussJet : ∀ (i : ↥E₀c.labels) K, K ⊆ (R i.val).packet.window →
      (R i.val).packet.JointCoefficientPrice J₂ d₀ K joint)
    (hRowJets : ∀ i : ↥E₀c.labels,
      let Jₘ := quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc + 2
      WeightedJetBound (Jₘ + 1) d₀ (R i.val).packet.window (R i.val).normal.row rowCost ∧
      WeightedJetBound (Jₘ + 1) d₀ (R i.val).packet.window (R i.val).normal.frame 2 ∧
      ∀ z ∈ (R i.val).packet.window, FullMetricRowJetPrice met ν inverseCost ((R i.val).normal.row z))
    (hFrozen : ∀ i : ↥E₀c.labels, ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0 : Fin 2).castSucc,
      (R i.val).packet.FrozenAngularJets (degree + 1 + k) angleCost)
    (arity : ∀ i : ↥E₀c.labels, Fin (R i.val).packet.count → ℕ)
    (layout : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (hForward : ∀ i, ‖(nativeMomentEuclidean (fun j => arity i j + 1)).toContinuousLinearMap‖ ≤ coord)
    (hBackward : ∀ i, ‖(nativeMomentEuclidean (fun j => arity i j + 1)).symm.toContinuousLinearMap‖ ≤ coord)
    (hAdmits₂ :
      let A_tight := coarseFourthTightScale site.amplitude site.δ (par.β + par.η) L_std
      let T_unit := smulSymTensor A_tight⁻¹
        (mixedFourthZeroTensor (site.withMaterialPhases phaseL waveL) U₀ Y_w Z_w)
      have hSmooth : ∀ o : «ι», ContDiffOn ℝ ∞ (chartTensorField (site.chart o) T_unit.val) (site.chart o).target :=
        fun o => (smul_mixedFourthZeroTensor_forcingJet_at_coarse site phaseL waveL U₀ Y_w Z_w
          coverU₀ hU₀Mean J₂ d₀ P₁ P₂ P₃ (add_nonneg par.beta_pos.le par.eta_pos.le) L_std
          hUvel hYvel hZvel hLossLe hFourthCap o).1
      ∀ i a, (reachedGaussianPartition_withDemand R T_unit hSmooth d₀ hwide E₀c).admitsBand
        _ order par site.exponent site.amplitude i a)
    (step₁ : Pos) (hstep₁ : (step₁ : ℝ) = Real.sqrt site.δ * site.amplitude ^ par.β)
    (packets₁ : ∀ i : ↥E₀c.labels, Fin (Fintype.card (E₀c.chargedGridIndex _ i step₁)) →
      RadialFixedMomentPacket (arity i) degree slots)
    (hBudget₂ :
      let depth := nativeGridFeedbackDepth n stage
      let grade := quarticFeedbackBase m depth (0 : Fin 2).castSucc
      let geometry : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
        (1 + ‖integerFeedbackStressRead j₀‖)
      let fees₂ := physicalSolvedSourcePrices site.atlas geometry j₀ J₂ sheets
        (‖integerFeedbackStressRead j₀‖ * 1) mass joint rate value M₀ γ slow scalar₂ hλPos hγ
      let tail₂ : ℝ := 1 + ∑ s : Fin p₂, |(fees₂ (s.val + 1)).2|
      let Ngrid := fixedPrimaryMeshOrder par p₂
      let gridFee := physicalFrozenGridPairFee site.atlas geometry p₂ grade Ngrid sheets par mass
        joint rate value hλPos (fun j => (fees₂ j).2)
      let contFee := physicalPositivePrimaryPairFee site.atlas geometry p₂ grade sheets par mass
        joint rate value hλPos (fun j => (fees₂ j).2)
      let angFee := physicalMomentPairFee site.atlas geometry p₂ grade degree sheets par rate value
        mass angleCost coord hλPos fees₂
      site.amplitude ^ par.β * tail₂ ≤ 1 / 2 ∧
      (radius * site.amplitude ^ par.β) ^ (degree + 1) * angFee ≤ epsAt * site.amplitude ^ (9 / 8 : ℝ) ∧
      ((site.amplitude ^ par.β) ^ (p₂ + 1) + (site.amplitude ^ par.β) ^ Ngrid) * gridFee +
        epsAt * site.amplitude ^ (9 / 8 : ℝ) ≤ 2 * epsAt * site.amplitude ^ (9 / 8 : ℝ) ∧
      contFee * (site.amplitude ^ par.β) ^ (p₂ + 1) ≤ epsAt * site.amplitude ^ (9 / 8 : ℝ))
    -- Universal Stage-2 `rawCost` floor & `1/160` absorption of Stage-2 mean constant
    (hMoveFloor : (1 : ℝ) ≤ (rawCost.meanMovement 2 : ℝ))
    (hErrFloor : (costs.meanError 0 : ℝ) ≤ (rawCost.meanError 2 : ℝ))
    (hMeanCap₂ :
      let depth := nativeGridFeedbackDepth n stage
      let grade := quarticFeedbackBase m depth (0 : Fin 2).castSucc
      let meanSrc₂ := stage2MeanSourceCoeff j₀ site stage m p₂ J₂ sheets rate value mass joint
        M₀ γ slow rowCost inverseCost hλPos hM₀ hγ
      let meanCoeff₂ : ℝ≥0 := max (costs.mean 0).coefficient (max meanSrc₂ (max meanPosition meanVelocity))
      let C_mean₂ : ℝ := ((((grade + 3 : ℕ) : ℝ≥0) * meanCoeff₂ : ℝ≥0) : ℝ)
      C_mean₂ * site.amplitude ^ (1 / 160 : ℝ) ≤ 1) :
    let depth := nativeGridFeedbackDepth n stage
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let A_tight := coarseFourthTightScale site.amplitude site.δ (par.β + par.η) L_std
    let T_unit := smulSymTensor A_tight⁻¹
      (mixedFourthZeroTensor (site.withMaterialPhases phaseL waveL) U₀ Y_w Z_w)
    let hSmooth : ∀ o : «ι», ContDiffOn ℝ ∞ (chartTensorField (site.chart o) T_unit.val) (site.chart o).target :=
      fun o => (smul_mixedFourthZeroTensor_forcingJet_at_coarse site phaseL waveL U₀ Y_w Z_w
        coverU₀ hU₀Mean J₂ d₀ P₁ P₂ P₃ (add_nonneg par.beta_pos.le par.eta_pos.le) L_std
        hUvel hYvel hZvel hLossLe hFourthCap o).1
    let R₂ := fun xm => originalSpatialSiteRoom_withDemand (R xm) T_unit hSmooth d₀ (hwide xm)
    let E₀₂ := reachedGaussianPartition_withDemand R T_unit hSmooth d₀ hwide E₀c
    let scalar₂ := stage2UniformReserve n sheets M₀ γ hM₀ hγ *
      (1 + ‖integerFeedbackStressRead j₀‖)
    let d₁ : Pos := ⟨Real.sqrt site.δ, Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let band₁ : site.exponent = blockExponent stage ∨ site.exponent = blockExponent stage + 2 * par.β :=
      Or.inr hsiteExp
    let atoms₂ := fun i l => E₀₂.radialSiteMomentAtoms R₂ order i (arity i) (layout i) (packets₁ i l)
    let prim₂ := fun i => E₀₂.chargedGridPrimary R₂ order p₂ scalar₂ par band₁ i d₁ step₁
    let P₀_left : MixedPhysicalWeight (ℕ ⊕ ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms₂ prim₂ (fun _ => (d₁ : ℝ) ^ 2), sampledPrimaryLabel⟩
    let P₀ : MixedPhysicalWeight (ℕ ⊕ ℕ) n M := relabelPrimaryToRight P₀_left
    ∃ (raw₂ : NativeGridSeedCosts),
      pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal site.atlas geometry stage m rates raw₂ = par ∧
      let bookOut₂ := prepaidGridBook (κ := ℕ ⊕ ℕ) («ι» := «ι») (q := codim₁) (M := M) j₀ dual normal m depth
        (fun j => (rates j).buffered) (raw₂.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
        (nativeGridCountRate «ι» n)
      ∃ (src₂ : Fin P₀.weight.count → FixedGaussianMaterial site),
        let phase : (ℕ ⊕ ℕ) → M → ℝ := fun k => match k with
          | Sum.inl a => phaseL (Sum.inl a)
          | Sum.inr b => if hb : b < P₀.weight.count then (src₂ ⟨b, hb⟩).extension.phase else phaseL (Sum.inr b)
        let wave : (ℕ ⊕ ℕ) → ℝ := fun k => match k with
          | Sum.inl a => waveL (Sum.inl a)
          | Sum.inr b => if b < P₀.weight.count then (d₁ : ℝ) ^ 2 else waveL (Sum.inr b)
        let installed := site.withMaterialPhases phase wave
        ∃ (cover₂ : MixedPrimaryCover installed P₀),
          0 < A_tight ∧
          P₀.weight.mean = 0 ∧
          HasSomeRightLabel P₀ ∧
          (∀ l : Fin P₀.weight.count, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (P₀.weight.imagField l)) ∧
          Nonempty (MaterialGridMeanData (q := codim₁) j₀ dual normal site phase wave
            stage m rates rawCost U₀
            (appendMixedWeight Y_w (scaleMixedWeight P₀ (Real.sqrt A_tight)))
            (appendMixedWeight Z_w R_cross) 2) ∧
          ∀ j : Fin 3, ∀ y : ℝ, (y = blockExponent stage ∨ y = blockExponent stage + 2 * par.β) →
            ∀ o : «ι», ∀ z ∈ site.obs o,
              let v : Pos := ⟨Real.sqrt (site.amplitude ^ y), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow (scaleMixedWeight P₀ (Real.sqrt A_tight)) o
                (quarticFeedbackSourceOrder m depth j) v
                ((bookOut₂.2 0).times ⟨1, coarseFourthTightLoss L_std⟩) (par.β + par.η) 1 z := by
  classical
  intro depth geometry A_tight T_unit hSmooth R₂ E₀₂ scalar₂ d₁ band₁ atoms₂ prim₂ P₀_left P₀
  have hτNN : 0 ≤ par.β + par.η := add_nonneg par.beta_pos.le par.eta_pos.le
  have hDemandJet : ∀ o : «ι», ForcingJet J₂ d₀ (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) T_unit.val) 1 :=
    smul_mixedFourthZeroTensor_forcingJet_at_coarse site phaseL waveL U₀ Y_w Z_w coverU₀ hU₀Mean
      J₂ d₀ P₁ P₂ P₃ hτNN L_std hUvel hYvel hZvel hLossLe hFourthCap
  -- 1. Run single-step Band-1 Stage-2 closure on `T_unit`.
  obtain ⟨raw₂, hPar₂, _, _, _, hMeanErr₂, hRawMean0Coeff, src₂, cover₂, _, _, _, hP₀Mean, hP₀Label, hP₀Imag,
      ⟨mean₀_R, hMeanVal₂⟩, hVel₂⟩ :=
    stage2_band1_primary_and_mean_of_radial_rooms (codim₁ := codim₁) dual normal
      stage m order p₂ J₂ degree slots sheets ν rates costs dimension exponent meanPosition meanVelocity
      radius rate value mass joint M₀ γ slow rowCost inverseCost angleCost coord epsAt
      hradiusNN hλPos hMassOne hM₀ hγ hOneSlow hOneCoord hmean0Loss hmeanErr hcharts hcover
      par hparEq hsiteExp hShape R T_unit d₀ hd₀Eq hd₀One hwide E₀c hBumpsC hDemandJet
      m₀ slotsEq hSize hCount hObsDom hDamping hLawMass hSheetMass hRawNorm hRawMargin
      hRawJet hGaussJet hRowJets hFrozen arity layout hForward hBackward hAdmits₂
      step₁ hstep₁ packets₁ hBudget₂ phaseL waveL
  let phase : (ℕ ⊕ ℕ) → M → ℝ := fun k => match k with
    | Sum.inl a => phaseL (Sum.inl a)
    | Sum.inr b => if hb : b < P₀.weight.count then (src₂ ⟨b, hb⟩).extension.phase else phaseL (Sum.inr b)
  let wave : (ℕ ⊕ ℕ) → ℝ := fun k => match k with
    | Sum.inl a => waveL (Sum.inl a)
    | Sum.inr b => if b < P₀.weight.count then (d₁ : ℝ) ^ 2 else waveL (Sum.inr b)
  let installed := site.withMaterialPhases phase wave
  have hP₀Right : HasSomeRightLabel P₀ := fun a => ⟨a.val, by simp [hP₀Label a]⟩
  -- 2. Identify `mixedFourthZeroTensor installed U₀ Y_w Z_w` with
  --    `mixedFourthZeroTensor (site.withMaterialPhases phaseL waveL) U₀ Y_w Z_w`
  --    because `U₀, Y_w, Z_w` use ONLY `Sum.inl` labels!
  have hFourthEq :
      mixedFourthZeroTensor installed U₀ Y_w Z_w =
        mixedFourthZeroTensor (site.withMaterialPhases phaseL waveL) U₀ Y_w Z_w := by
    let liveL := site.withMaterialPhases phaseL waveL
    have hPhaseW (W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (hLeft : HasOnlyLeftLabels W) (o : «ι»)
        (a : Fin W.weight.count) (y : E n) :
        (WeightCarrierTable.integer W.weight W.label (installed.phase o) (installed.wavelength o)).phase a y =
        (WeightCarrierTable.integer W.weight W.label (liveL.phase o) (liveL.wavelength o)).phase a y := by
      simp only [WeightCarrierTable.integer, materialIntegerPhase, materialIntegerAngle]
      congr 1; congr 1; congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      cases k with
      | inl idx => rfl
      | inr idx => exact absurd (hLeft a idx) (Finsupp.mem_support_iff.mp hk)
    have hGramEq (A B : MixedPhysicalWeight (ℕ ⊕ ℕ) n M)
        (hA : HasOnlyLeftLabels A) (hB : HasOnlyLeftLabels B) (o : «ι») (z u v : E n) :
        physicalGramCoefficients (A.carriers (installed.phase o) (installed.wavelength o))
          (B.carriers (installed.phase o) (installed.wavelength o)) (site.chart o) z u v =
        physicalGramCoefficients (A.carriers (liveL.phase o) (liveL.wavelength o))
          (B.carriers (liveL.phase o) (liveL.wavelength o)) (site.chart o) z u v := by
      rw [physicalGramCoefficients_eq_slot_sum, physicalGramCoefficients_eq_slot_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have hVelEq (W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (hW : HasOnlyLeftLabels W)
          (s : Option (Fin W.weight.count)) (w : E n) :
          realVelocityCoefficients (WeightCarrierTable.integer W.weight W.label (installed.phase o) (installed.wavelength o))
            (site.chart o) z w s =
          realVelocityCoefficients (WeightCarrierTable.integer W.weight W.label (liveL.phase o) (liveL.wavelength o))
            (site.chart o) z w s := by
        cases s with
        | none => rfl
        | some j =>
          simp only [realVelocityCoefficients, fullIntegerVelocityOperators, weightPhaseSlot,
            hPhaseW W hW o j z]
      have hSlotEq (W : MixedPhysicalWeight (ℕ ⊕ ℕ) n M) (s : Option (Fin W.weight.count)) :
          (W.carriers (installed.phase o) (installed.wavelength o)).slotLabel s =
          (W.carriers (liveL.phase o) (liveL.wavelength o)).slotLabel s := by
        cases s <;> rfl
      rw [hSlotEq A p, hSlotEq B q, hVelEq A hA p u, hVelEq B hB q v]
    have hFormEq (o : «ι») (z : E n) :
        mixedFourthZeroForm installed U₀ Y_w Z_w o z = mixedFourthZeroForm liveL U₀ Y_w Z_w o z := by
      ext u v
      have h1 := (quarticIntegerBinary_apply (U₀.carriers (installed.phase o) (installed.wavelength o))
        (Y_w.carriers (installed.phase o) (installed.wavelength o))
        (Z_w.carriers (installed.phase o) (installed.wavelength o)) (installed.chart o) z u v 0 2).1
      have h2 := (quarticIntegerBinary_apply (U₀.carriers (liveL.phase o) (liveL.wavelength o))
        (Y_w.carriers (liveL.phase o) (liveL.wavelength o))
        (Z_w.carriers (liveL.phase o) (liveL.wavelength o)) (liveL.chart o) z u v 0 2).1
      change (quarticIntegerBinary _ _ _ _ _ _ _).1 u v = (quarticIntegerBinary _ _ _ _ _ _ _).1 u v
      rw [h1, h2]
      change (-(physicalGramCoefficients _ _ _ _ _ _ + physicalGramCoefficients _ _ _ _ _ _ +
          physicalGramCoefficients _ _ _ _ _ _)).1 0 =
        (-(physicalGramCoefficients _ _ _ _ _ _ + physicalGramCoefficients _ _ _ _ _ _ +
          physicalGramCoefficients _ _ _ _ _ _)).1 0
      rw [hGramEq U₀ Z_w hU₀Left hZwLeft o z u v, hGramEq Z_w U₀ hZwLeft hU₀Left o z u v,
        hGramEq Y_w Y_w hYwLeft hYwLeft o z u v]
    apply Subtype.ext
    funext x
    unfold mixedFourthZeroTensor
    have hFun (o : «ι») : mixedFourthZeroForm installed U₀ Y_w Z_w o = mixedFourthZeroForm liveL U₀ Y_w Z_w o :=
      funext (hFormEq o)
    simp only [installed, liveL, MixedPhysicalSite.withMaterialPhases, hFun]
  -- 3. Verify all numerical hypotheses of `materialGridMeanData_stage2_of_aux_stage0_data`.
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hδEq : site.δ = site.amplitude ^ (blockExponent stage + 2 * par.β) := by
    change site.amplitude ^ site.exponent = _; rw [hsiteExp]
  have hBounds := coarseFourthTightScale_stage2_bounds (r := stage) (L_std := L_std)
    site.positive site.small par.beta_pos.le par.eta_pos.le hβSmall hLossRes
  rw [← hδEq] at hBounds
  have hApos : 0 < A_tight := hBounds.1
  have hAvel : A_tight ≤ 1 * site.amplitude ^ (-(((L_std : ℝ) + 2) * (par.β + par.η))) * site.δ ^ (-3 : ℝ) :=
    hBounds.2.1
  have hAerr : site.amplitude * A_tight ≤ 1 := hBounds.2.2.1
  have hMargin : (1 / 160 : ℝ) + ((L_std : ℝ) + 2) * (par.β + par.η) ≤ 1 / 40 := hBounds.2.2.2.1
  have hErrCap : 1 * (raw₂.meanError 0 : ℝ) ≤ (rawCost.meanError 2 : ℝ) := by
    rw [one_mul, hMeanErr₂]; exact hErrFloor
  have hMoveCap : (1 : ℝ) * 1 ≤ (rawCost.meanMovement 2 : ℝ) := by
    rw [one_mul]; exact hMoveFloor
  have hVal₀ : ∀ a z, z ∈ installed.obs a →
      site.amplitude * mean₀_R.value a z ≤
        1 * (site.amplitude ^ (1 - (1 / 160 : ℝ)) * site.δ ^ (-3 / 2 : ℝ)) := by
    intro a z _
    rw [hMeanVal₂ a z, hRawMean0Coeff, one_mul]
    have hPowSplit : site.amplitude = site.amplitude ^ (1 / 160 : ℝ) * site.amplitude ^ (1 - (1 / 160 : ℝ)) := by
      rw [← Real.rpow_add site.positive]
      norm_num
    calc
      site.amplitude * (((((quarticFeedbackBase m depth (0 : Fin 2).castSucc + 3 : ℕ) : ℝ≥0) *
          max (costs.mean 0).coefficient (max (stage2MeanSourceCoeff j₀ site stage m p₂ J₂ sheets
            rate value mass joint M₀ γ slow rowCost inverseCost hλPos hM₀ hγ)
            (max meanPosition meanVelocity)) : ℝ≥0) : ℝ) * site.δ ^ (-3 / 2 : ℝ))
          = ((((((quarticFeedbackBase m depth (0 : Fin 2).castSucc + 3 : ℕ) : ℝ≥0) *
              max (costs.mean 0).coefficient (max (stage2MeanSourceCoeff j₀ site stage m p₂ J₂ sheets
                rate value mass joint M₀ γ slow rowCost inverseCost hλPos hM₀ hγ)
                (max meanPosition meanVelocity)) : ℝ≥0) : ℝ) * site.amplitude ^ (1 / 160 : ℝ)) *
              (site.amplitude ^ (1 - (1 / 160 : ℝ)) * site.δ ^ (-3 / 2 : ℝ))) := by
            conv_lhs => rw [hPowSplit]
            ring
      _ ≤ 1 * (site.amplitude ^ (1 - (1 / 160 : ℝ)) * site.δ ^ (-3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hMeanCap₂
              (mul_nonneg (Real.rpow_nonneg site.positive.le _) (Real.rpow_nonneg hδpos.le _))
      _ = site.amplitude ^ (1 - (1 / 160 : ℝ)) * site.δ ^ (-3 / 2 : ℝ) := one_mul _
  -- 4. Cast `mean₀_R` across `hFourthEq` and construct Stage-2 `MaterialGridMeanData`!
  have hSiteEq : ({ site with demand := T_unit } : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) =
      { site with demand := smulSymTensor A_tight⁻¹ (mixedFourthZeroTensor installed U₀ Y_w Z_w) } := by
    dsimp only [T_unit]
    rw [hFourthEq]
  let mean₀_cast : MaterialGridMeanData (q := codim₁) j₀ dual normal
      { site with demand := smulSymTensor A_tight⁻¹ (mixedFourthZeroTensor installed U₀ Y_w Z_w) }
      phase wave stage m rates raw₂ P₀ P₀ P₀ 0 :=
    hSiteEq ▸ mean₀_R
  have hValCast : ∀ a z, z ∈ installed.obs a →
      site.amplitude * mean₀_cast.value a z ≤
        1 * (site.amplitude ^ (1 - (1 / 160 : ℝ)) * site.δ ^ (-3 / 2 : ℝ)) := by
    intro a z hz
    have hEqVal : mean₀_cast.value a z = mean₀_R.value a z := by
      dsimp only [mean₀_cast]
      generalize hSiteEq = heq
      cases heq
      rfl
    rw [hEqVal]
    exact hVal₀ a z hz
  let mean₂ := materialGridMeanData_stage2_of_aux_stage0_data (q := codim₁) j₀ dual normal
    site phase wave stage m rates rawCost raw₂ U₀ Y_w P₀ Z_w R_cross P₀ P₀
    hU₀Left hYwLeft hP₀Right hP₀Mean hP₀Imag hRcrossRight hRcrossMean
    hApos zero_le_one zero_le_one hAvel hAerr hMargin hMoveCap hErrCap mean₀_cast hValCast
  -- 5. Promote `P₀`'s `observedVelocityWindow` to `scaleMixedWeight P₀ (Real.sqrt A_tight)` at `prior = 1`!
  have hSqrtBound : |Real.sqrt A_tight| ≤
      (⟨1, coarseFourthTightLoss L_std⟩ : ForcingSeedRate).value installed.amplitude installed.δ (par.β + par.η) 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), sqrt_coarseFourthTightScale site.positive hδpos L_std]
  refine ⟨raw₂, hPar₂, src₂, cover₂, hApos, hP₀Mean, hP₀Right, hP₀Imag, ⟨mean₂⟩, ?_⟩
  intro j y hy o z hz v
  exact observedVelocityWindow_scale_promote installed P₀ hP₀Imag o
    (quarticFeedbackSourceOrder m depth j) v _ ⟨1, coarseFourthTightLoss L_std⟩
    (par.β + par.η) (Real.sqrt A_tight) hSqrtBound (hVel₂ j y hy o z hz)

end EndToEndStage2Closure

#print axioms coarseFourthTightScale_pos
#print axioms sqrt_coarseFourthTightScale
#print axioms quarticGramSeedRate_loss_mono
#print axioms coarseFourthTightScale_inv_mul_rate_le
#print axioms coarseFourthTightScale_stage2_bounds
#print axioms exists_rpow_absorb_cap
#print axioms modeVelocityWindow_of_observedVelocityWindow
#print axioms observedVelocityWindow_of_mean_and_modes
#print axioms modeVelocityWindow_append
#print axioms modeVelocityWindow_phase_wave_congr_left
#print axioms smul_mixedFourthZeroTensor_forcingJet_at_coarse
#print axioms band0_primary_highOrder_observedVelocityWindow
#print axioms band0_triangleMean_highOrder_velocity_bound
#print axioms band0_multiLetter_words_highOrder_modeVelocityWindow
#print axioms stage2_band1_closure_from_coarse_fourth_velocity

end CriticalEmbedding.Feedback.Neon2CoarseHighOrderFourth
