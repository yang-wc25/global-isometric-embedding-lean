import CriticalEmbedding.Feedback.Neon2TwoScaleFourthAssembly
import CriticalEmbedding.Feedback.Neon2Band0HighOrderReturn

/-!
# Zero-Coefficients/ Coarse Fourth-Order Tensor Jet & Tight Scaling (Neon2CoarseFourthJet)

Lightweight Sections 1–2 split out from Neon2CoarseHighOrderFourthBridge with **ZERO
Coefficients/ imports** (dropping NativeMatchedSheets from Neon2TwoBandDrivenClosure!):

1. **Section 1 — Universal Tight Scaling A_tight and Pure Rate / Exponent Arithmetic**:
   - coarseFourthTightLoss, coarseFourthTightScale, sqrt_coarseFourthTightScale,
     quarticGramSeedRate_loss_eq, quarticGramSeedRate_loss_mono,
     coarseFourthTightScale_inv_mul_rate_le, coarseFourthTightScale_stage2_bounds,
     exists_rpow_absorb_cap.
2. **Section 2 — ModeVelocityWindow Combinators & Global Unit ForcingJet J₂ on A_tight⁻¹ • E_40**:
   - modeVelocityWindow_of_observedVelocityWindow, modeVelocityWindow_mono_rate,
     observedVelocityWindow_of_mean_and_modes, modeVelocityWindow_append,
     modeVelocityWindow_phase_wave_congr_left,
     smul_mixedFourthZeroTensor_forcingJet_at_coarse.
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
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2Band0HighOrderReturn

export CriticalEmbedding.Feedback.Neon2Band0HighOrderReturn (ModeVelocityWindow)

private local instance cfjDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance cfjDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance cfjChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance cfjChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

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
        calc -2 * ((coarseFourthTightLoss L_std : ℝ≥0) : ℝ) * τ
            = -(2 * ((coarseFourthTightLoss L_std : ℝ≥0) : ℝ)) * τ := by ring
          _ = -((L_std : ℝ) + 2) * τ := by rw [htwo]]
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
      calc -2 * ((coarseFourthTightLoss L_std : ℝ≥0) : ℝ) * τ
          = -(2 * ((coarseFourthTightLoss L_std : ℝ≥0) : ℝ)) * τ := by ring
        _ = -(((L_std : ℝ) + 2) * τ) := by rw [htwo]; ring]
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
        (((L_std : ℝ) + 2) * (β + η)) / 2 := by
      calc ((coarseFourthTightLoss L_std : ℝ≥0) : ℝ) * (β + η)
          = (2 * ((coarseFourthTightLoss L_std : ℝ≥0) : ℝ)) * (β + η) / 2 := by ring
        _ = (((L_std : ℝ) + 2) * (β + η)) / 2 := by rw [htwo]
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

/-! `ModeVelocityWindow` is imported and re-exported from `Neon2Band0HighOrderReturn`. -/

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
    change (r₁.plus r₂).Pays L.amplitude L.δ τ prior (∑ j : Fin (W₁.weight.count + W₂.weight.count), fees j)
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
    unfold WeightCarrierTable.integer materialIntegerPhase
    refine Finset.prod_congr rfl fun k hk => ?_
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
    (U Y_w Z : MixedPhysicalWeight κ n M)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (hUmean : U.weight.mean = 0)
    (J₂ : ℕ) (ell : Pos) (P₁ P₂ P₃ : ForcingSeedRate) {τ : ℝ} (hτ : 0 ≤ τ)
    (L_std : ℝ≥0)
    (hU : ∀ o : «ι», ∀ z ∈ site.obs o,
      (site.withMaterialPhases phase wave).observedVelocityWindow U o J₂ ell P₁ τ 0 z)
    (hY : ∀ o : «ι», ∀ z ∈ site.obs o,
      (site.withMaterialPhases phase wave).observedVelocityWindow Y_w o J₂ ell P₂ τ 1 z)
    (hZ : ∀ o : «ι», ∀ z ∈ site.obs o,
      ModeVelocityWindow (site.withMaterialPhases phase wave) Z o J₂ ell P₃ τ 2 z)
    (hLoss : (quarticGramSeedRate J₂ P₁ P₂ P₃ 2).loss ≤ L_std)
    (hCap : ((quarticGramSeedRate J₂ P₁ P₂ P₃ 2).coefficient : ℝ) * site.amplitude ^ (2 * τ) ≤ 1) :
    let live := site.withMaterialPhases phase wave
    let A_tight := coarseFourthTightScale site.amplitude site.δ τ L_std
    let T_unit := smulSymTensor A_tight⁻¹ (mixedFourthZeroTensor live U Y_w Z)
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
        ForcingJet J₂ ell O {z} (A_tight⁻¹ • chartTensorField (live.chart o) (mixedFourthZeroTensor live U Y_w Z).val) 1 := by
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
    have htab₂ : FullVelocityJetTable (WeightCarrierTable.integer Y_w.weight Y_w.label (live.phase o) (live.wavelength o))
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
    have hjetRaw := quarticFourth_zero_mode_jet (kW U) (kW Y_w) (kW Z) (live.chart o) he J₂ ell O {z}
      opO hsubz subO hUmean hUnonzero a b c htab₁ htab₂ hmodes₃
    have hjetChart : ForcingJet J₂ ell O {z}
        (chartTensorField (live.chart o) (mixedFourthZeroTensor live U Y_w Z).val)
        (quarticSourcePrice (kW U) (kW Y_w) (kW Z) J₂ a b (Option.elim' 0 c) 0 2) :=
      ForcingJet.congr opO hsubz hjetRaw (fun y hy =>
        mixed_fourth_zero_tensor_chart site phase wave U Y_w Z o y (subO hy))
    let cOpt : Option (Fin Z.weight.count) → ℝ := Option.elim' 0 c
    have hcOptNN : ∀ i, 0 ≤ cOpt i := fun i => by
      cases i with
      | none => exact le_rfl
      | some j => exact (hmodes₃ j).1.budget.2.1
    have hcOptPays : P₃.Pays live.amplitude live.δ τ 2 (∑ l, cOpt l) := by
      simpa only [Fintype.sum_option, cOpt, Option.elim', zero_add] using pays₃
    have hPricePaid := quarticSourcePrice_pays (kW U) (kW Y_w) (kW Z) J₂ 2 0 a b cOpt
      live.positive live.small hδpos hτ
      ⟨fun i => (htab₁ i).1.budget.2.1, pays₁⟩
      (fun _ => ⟨fun i => (htab₂ i).1.budget.2.1, pays₂⟩)
      (fun _ => ⟨hcOptNN, hcOptPays⟩)
    have hScaled := ForcingJet.scale opO hsubz A_tight⁻¹ hjetChart
    have hBound : |A_tight⁻¹| * quarticSourcePrice (kW U) (kW Y_w) (kW Z) J₂ a b cOpt 0 2 ≤ 1 := by
      calc
        |A_tight⁻¹| * quarticSourcePrice (kW U) (kW Y_w) (kW Z) J₂ a b cOpt 0 2
            ≤ |A_tight⁻¹| * (quarticGramSeedRate J₂ P₁ P₂ P₃ 2).value live.amplitude live.δ τ 2 :=
              mul_le_mul_of_nonneg_left hPricePaid.bound (abs_nonneg _)
        _ ≤ ((quarticGramSeedRate J₂ P₁ P₂ P₃ 2).coefficient : ℝ) * site.amplitude ^ (2 * τ) :=
              coarseFourthTightScale_inv_mul_rate_le site.positive site.small hδpos hτ hLoss
        _ ≤ 1 := hCap
    exact ⟨O, opO, memO, hScaled.increase hBound⟩
  intro o
  have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart o) (site.center o) site.scale
  have hSmoothRaw : ContDiffOn ℝ ∞
      (A_tight⁻¹ • chartTensorField (site.chart o) (mixedFourthZeroTensor live U Y_w Z).val)
      (site.chart o).target :=
    mixed_fourth_zero_tensor_regular live U Y_w Z A_tight⁻¹ (fun b z hz => by
      obtain ⟨O, opO, memO, hj⟩ := hLocal b z hz
      exact ⟨O, opO, memO, hj.smooth⟩) (site.chart o) he
  have hSmooth : ContDiffOn ℝ ∞ (chartTensorField (site.chart o) T_unit.val) (site.chart o).target := by
    rw [chartTensorField_smulSymTensor]
    exact hSmoothRaw
  refine ⟨hSmooth, hSmooth.of_le (by simp), zero_le_one, ?_⟩
  intro k hk z hz
  obtain ⟨O, _, _, hj⟩ := hLocal o z hz
  rw [chartTensorField_smulSymTensor]
  exact hj.budget.2.2 k hk z (Set.mem_singleton z)

end CoarseFourthTensorJet

#print axioms coarseFourthTightScale_inv_mul_rate_le
#print axioms coarseFourthTightScale_stage2_bounds
#print axioms exists_rpow_absorb_cap
#print axioms observedVelocityWindow_of_mean_and_modes
#print axioms smul_mixedFourthZeroTensor_forcingJet_at_coarse

end CriticalEmbedding.Feedback.Neon2CoarseHighOrderFourth
