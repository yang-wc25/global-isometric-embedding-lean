import CriticalEmbedding.Feedback.Neon2FullRadialSubBall
import CriticalEmbedding.Feedback.Neon2MainStageCSetup

/-!
# Zero-`Coefficients/` Sub-Ball Joint-LLL, Lipschitz & Cone-Stability Core (`Neon2MainTransportSubBallCore`)

Pure zero-`Coefficients/` pre-state quantitative caps connecting `Neon2FullRadialSubBall`,
`Neon2TransportSubBallKernels`, and `Neon2MainStageCSetup` to the two-band resonance-free sub-ball
election:

1. **`exists_twoPartition_subBall_jointLLL_cap`**:
   Upgrades `exists_twoPartition_jointLLL_cap` to the sub-ball-scaled Haar reserve
   `reserve_h = r_sub * h ^ (par.β / 4)` produced by `subBall_exponent_reserve` +
   `convex_subBall_open_and_measure`, using the `24 * n * par.β` safety margin of
   `twoBandStageAPar_spectral_gap` (`12 * n * β + β / 2 < 36 * n * β`).
2. **`exists_subBall_spatial_lip_cap`**:
   Single pre-state cap guaranteeing `c_sep * a ≤ 1`, `t_room ≤ 2 * t_big`, and BOTH spatial
   Lipschitz inequalities `L_w * R_row₂ * (t_room / (2 * t_big)) ≤ (c_sep * a) / (4 * (B_res + 1)^3)`
   and `L_w * R_row₂ * t_room ≤ (c_sep * a) / (4 * (B_res + 1)^3)` for
   `exists_fullRadial_resonanceFree_subBall`.
3. **`dist_le_of_weightedJetBound_closedBall`** & **`dist_le_of_fderiv_bound_closedBall`**:
   Clean 1D MVT helpers on `closedBall z₀ R` converting `WeightedJetBound` on `N.row` and
   `fderiv ℝ N.row` directly into pointwise `dist` bounds on `ball z₀ t_room`.
4. **`exists_subBall_cone_perturbation_cap`**:
   Pre-state cap guaranteeing `‖P‖ * (2 * L_osc * ((r / 2) * h ^ par.β)) ≤ γ_old / 2` so
   `subBall_average_perturbation_le` + `subBall_cone_margin_of_perturbation` preserve the
   cone-spanning margin `γ / 2 → γ / 4` uniformly on every resonance-free sub-ball.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Feedback.Neon2MainStageA
open CriticalEmbedding.Feedback.Neon2MainStageCSetup
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2TransportSubBallKernels
open CriticalEmbedding.Feedback.Neon2FullRadialSubBall

local notation "Pos" => {s : ℝ // 0 < s}

private theorem subBall_strict_rpow_absorb_cap (C α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ) :
    ∃ cap : Pos, (cap : ℝ) < 1 ∧ ∀ h : ℝ, 0 < h → h ≤ (cap : ℝ) → C * h ^ α < δ := by
  let B : ℝ := max 2 (2 * max 0 C / δ + 1)
  have hB2 : 2 ≤ B := le_max_left _ _
  have hBpos : 0 < B := by linarith only [hB2]
  have hBgt1 : 1 < B := by linarith only [hB2]
  let cVal : ℝ := B⁻¹ ^ (α⁻¹)
  have hcPos : 0 < cVal := Real.rpow_pos_of_pos (inv_pos.mpr hBpos) _
  have hcLt1 : cVal < 1 :=
    Real.rpow_lt_one (inv_nonneg.mpr hBpos.le) ((inv_lt_one₀ hBpos).mpr hBgt1) (inv_pos.mpr hα)
  refine ⟨⟨cVal, hcPos⟩, hcLt1, fun h hh hle => ?_⟩
  have hPow : h ^ α ≤ B⁻¹ := by
    calc
      h ^ α ≤ cVal ^ α := Real.rpow_le_rpow hh.le hle hα.le
      _ = (B⁻¹) ^ (α⁻¹ * α) := by dsimp only [cVal]; rw [← Real.rpow_mul (inv_nonneg.mpr hBpos.le)]
      _ = B⁻¹ := by rw [inv_mul_cancel₀ hα.ne', Real.rpow_one]
  have hCB : max 0 C < B * δ := by
    have h1 : 2 * max 0 C / δ + 1 ≤ B := le_max_right _ _
    have h2 : 2 * max 0 C + δ ≤ B * δ := by
      have hm := mul_le_mul_of_nonneg_right h1 hδ.le
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hδ.ne'] at hm
    have h3 : 0 ≤ max 0 C := le_max_left 0 C
    linarith only [h2, h3, hδ]
  calc
    C * h ^ α ≤ max 0 C * h ^ α := mul_le_mul_of_nonneg_right (le_max_right 0 C) (Real.rpow_nonneg hh.le _)
    _ ≤ max 0 C * B⁻¹ := mul_le_mul_of_nonneg_left hPow (le_max_left 0 C)
    _ < (B * δ) * B⁻¹ := mul_lt_mul_of_pos_right hCB (inv_pos.mpr hBpos)
    _ = δ := by rw [mul_right_comm, mul_inv_cancel₀ hBpos.ne', one_mul]

/-- **Sub-Ball-Scaled Pre-State Joint-LLL Amplitude Cap (`exists_twoPartition_subBall_jointLLL_cap`)**:
With `reserve_h := r_sub * h ^ (par.β / 4)` (from `subBall_exponent_reserve`), produces ONE positive
ceiling `cap < 1` simultaneously discharging:
1. `h ^ (par.η / 2) < ε₀`,
2. `halo ≤ 33 * h ^ (e / 2 - e / 640) / 128` (`halo ≤ w₀`), AND
3. Lovász local lemma threshold of W2's `exists_twoPartition_open_strata_nodes`! -/
theorem exists_twoPartition_subBall_jointLLL_cap
    (n stage dv : ℕ) (hn : 1 ≤ n) (c_exp : Pos)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (single pair r_sub : ℝ≥0) (hrsub : 0 < r_sub)
    (C_span : ℝ) (hCspan : 0 ≤ C_span)
    (roomCap₀ roomBase₁ sheets₀ sheets₁ slots₀ slots₁ : ℕ) :
    let par := twoBandStageAPar n stage dv c_exp
    ∃ cap : Pos, (cap : ℝ) < 1 ∧
      ∀ (h : ℝ), 0 < h → h ≤ (cap : ℝ) →
        let e := blockExponent stage
        let d₀ : ℝ := Real.sqrt (h ^ e)
        let d₁ : ℝ := Real.sqrt (h ^ (e + 2 * par.β))
        let step₀ : ℝ := d₀ * h ^ par.β
        let step₁ : ℝ := d₁ * h ^ par.β
        let halo : ℝ := C_span * h ^ (e / 2 - par.β)
        let bound₀ := ((roomCap₀ * sheets₀ * slots₀ : ℕ) : ℝ) * (2 * (halo / step₀) + 5) ^ n
        let bound₁ := ((roomBase₁ * sheets₁ * slots₁ : ℕ) : ℝ) *
          (2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) ^ n *
          (2 * (16 * d₀ / step₁) + 5) ^ n
        let cap_deg := ⌈bound₀ + bound₁⌉₊
        let reserve_h : ℝ := (r_sub : ℝ) * h ^ (par.β / 4)
        let cost₁ := (single : ℝ) * h ^ (par.η - par.β)
        let cost₂ := (pair : ℝ) * h ^ ((c_exp : ℝ) * par.η - 2 * (dv : ℝ) * par.β)
        h ^ (par.η / 2) < ε₀ ∧
        halo ≤ 33 * h ^ (e / 2 - e / 640) / 128 ∧
        Real.exp 1 * (cost₁ / reserve_h + cost₂ / reserve_h ^ 2) *
          ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap_deg ^ 4) : ℕ) + 1 : ℝ) < 1 := by
  intro par
  let e := blockExponent stage
  have hePos : 0 < e := blockExponent_pos stage
  have hβPos : 0 < par.β := par.beta_pos
  have hηPos : 0 < par.η := par.eta_pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hGap := twoBandStageAPar_spectral_gap n stage dv c_exp
  have hHalfLt36 : 12 * (n : ℝ) * par.β + par.β / 2 ≤ 12 * (n : ℝ) * (par.β + par.β + par.β) := by
    nlinarith only [hn1, hβPos]
  have hQuarterLt36 : 12 * (n : ℝ) * par.β + par.β / 4 ≤ 12 * (n : ℝ) * (par.β + par.β + par.β) := by
    nlinarith only [hn1, hβPos]
  have hExp1Pos : 0 < (par.η - par.β) - (12 * (n : ℝ) * par.β + par.β / 4) := by
    have h1 := lt_of_le_of_lt hQuarterLt36 (lt_of_lt_of_le hGap (min_le_left _ _))
    linarith only [h1]
  have hExp2Pos : 0 < ((c_exp : ℝ) * par.η - 2 * (dv : ℝ) * par.β) - (12 * (n : ℝ) * par.β + par.β / 2) := by
    have h2 := lt_of_le_of_lt hHalfLt36 (lt_of_lt_of_le hGap (min_le_right _ _))
    linarith only [h2]
  have hHaloExpPos : 0 < e / 640 - par.β := by
    have hfw : 2 * par.β ≤ e / 4096 := par.fine_width
    linarith only [hfw, hePos]
  let B₀ : ℝ := ((roomCap₀ * sheets₀ * slots₀ : ℕ) : ℝ) * (2 * C_span + 5) ^ n
  let B₁ : ℝ := ((roomBase₁ * sheets₁ * slots₁ : ℕ) : ℝ) *
    (2 * ((n : ℝ) + 1) * (C_span + 16) + 5) ^ n * (37 : ℝ) ^ n
  let B_deg : ℝ := B₀ + B₁ + 1
  let B_tot : ℝ := 4 * (Fintype.card (Option (Fin 4 → Fin 3)) : ℝ) * B_deg ^ 4 + 1
  have hB₀NN : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hB₁NN : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hBdegNN : 0 ≤ B_deg := by dsimp only [B_deg]; linarith only [hB₀NN, hB₁NN]
  have hBtotNN : 0 ≤ B_tot := by dsimp only [B_tot]; positivity
  have hrPos : 0 < (r_sub : ℝ) := NNReal.coe_pos.mpr hrsub
  obtain ⟨c1, hc1Lt, h1⟩ := subBall_strict_rpow_absorb_cap 1 (par.η / 2) ε₀ (half_pos hηPos) hε₀
  obtain ⟨c2, hc2Lt, h2⟩ := subBall_strict_rpow_absorb_cap C_span (e / 640 - par.β) (33 / 128) hHaloExpPos (by norm_num)
  obtain ⟨c3, hc3Lt, h3⟩ := subBall_strict_rpow_absorb_cap
    (Real.exp 1 * ((single : ℝ) / (r_sub : ℝ)) * B_tot)
    ((par.η - par.β) - (12 * (n : ℝ) * par.β + par.β / 4)) (1 / 2) hExp1Pos (by norm_num)
  obtain ⟨c4, hc4Lt, h4⟩ := subBall_strict_rpow_absorb_cap
    (Real.exp 1 * ((pair : ℝ) / (r_sub : ℝ) ^ 2) * B_tot)
    (((c_exp : ℝ) * par.η - 2 * (dv : ℝ) * par.β) - (12 * (n : ℝ) * par.β + par.β / 2)) (1 / 2) hExp2Pos (by norm_num)
  let capVal : ℝ := min (c1 : ℝ) (min (c2 : ℝ) (min (c3 : ℝ) (c4 : ℝ)))
  have hcapPos : 0 < capVal := lt_min c1.property (lt_min c2.property (lt_min c3.property c4.property))
  have hcapLt1 : capVal < 1 := (min_le_left _ _).trans_lt hc1Lt
  refine ⟨⟨capVal, hcapPos⟩, hcapLt1, fun h hh hle => ?_⟩
  intro e' d₀ d₁ step₀ step₁ halo bound₀ bound₁ cap_deg reserve_h cost₁ cost₂
  have hh1 : h ≤ 1 := hle.trans hcapLt1.le
  have hle1 : h ≤ (c1 : ℝ) := hle.trans (min_le_left _ _)
  have hle2 : h ≤ (c2 : ℝ) := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle3 : h ≤ (c3 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hle4 : h ≤ (c4 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hThin : h ^ (par.η / 2) < ε₀ := by simpa only [one_mul] using h1 h hh hle1
  have hHaloW0 : halo ≤ 33 * h ^ (e / 2 - e / 640) / 128 := by
    have hsplit : h ^ (e / 2 - par.β) = h ^ (e / 640 - par.β) * h ^ (e / 2 - e / 640) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    have hstep := (h2 h hh hle2).le
    calc
      halo = (C_span * h ^ (e / 640 - par.β)) * h ^ (e / 2 - e / 640) := by
        dsimp only [halo, e']; rw [hsplit]; ring
      _ ≤ (33 / 128) * h ^ (e / 2 - e / 640) :=
        mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hh.le _)
      _ = 33 * h ^ (e / 2 - e / 640) / 128 := by ring
  have hd₀Eq : d₀ = h ^ (e / 2) := by
    dsimp only [d₀, e']; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]; congr 1; ring
  have hd₁Eq : d₁ = h ^ (e / 2 + par.β) := by
    dsimp only [d₁, e']; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]; congr 1; ring
  have hstep₀Eq : step₀ = h ^ (e / 2 + par.β) := by
    dsimp only [step₀]; rw [hd₀Eq, ← Real.rpow_add hh]
  have hstep₁Eq : step₁ = h ^ (e / 2 + 2 * par.β) := by
    dsimp only [step₁]; rw [hd₁Eq, ← Real.rpow_add hh]; congr 1; ring
  have hRatio0 : halo / step₀ = C_span * h ^ (-(2 * par.β)) := by
    dsimp only [halo, e']; rw [hstep₀Eq, mul_div_assoc, ← Real.rpow_sub hh]; congr 2; ring
  have hRatioD0 : halo / d₀ = C_span * h ^ (-par.β) := by
    dsimp only [halo, e']; rw [hd₀Eq, mul_div_assoc, ← Real.rpow_sub hh]; congr 2; ring
  have hRatio1 : 16 * d₀ / step₁ = 16 * h ^ (-(2 * par.β)) := by
    rw [hd₀Eq, hstep₁Eq, mul_div_assoc, ← Real.rpow_sub hh]; congr 2; ring
  have hGe1_1 : (1 : ℝ) ≤ h ^ (-par.β) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hh hh1 (show -par.β ≤ 0 by linarith only [hβPos])
  have hGe1_2 : (1 : ℝ) ≤ h ^ (-(2 * par.β)) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hh hh1 (show -(2 * par.β) ≤ 0 by linarith only [hβPos])
  have hGe1_3n : (1 : ℝ) ≤ h ^ (-(3 * (n : ℝ) * par.β)) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hh hh1
      (show -(3 * (n : ℝ) * par.β) ≤ 0 by nlinarith only [hn1, hβPos])
  have hGe1_12n : (1 : ℝ) ≤ h ^ (-(12 * (n : ℝ) * par.β)) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hh hh1
      (show -(12 * (n : ℝ) * par.β) ≤ 0 by nlinarith only [hn1, hβPos])
  have hBound0Le : bound₀ ≤ B₀ * h ^ (-(3 * (n : ℝ) * par.β)) := by
    have hBase : 2 * (halo / step₀) + 5 ≤ (2 * C_span + 5) * h ^ (-(2 * par.β)) := by
      rw [hRatio0]; nlinarith only [hGe1_2]
    have hPow : (2 * (halo / step₀) + 5) ^ n ≤ (2 * C_span + 5) ^ n * h ^ (-(2 * (n : ℝ) * par.β)) := by
      have h1 := pow_le_pow_left₀ (by rw [hRatio0]; positivity) hBase n
      rw [mul_pow, ← Real.rpow_mul_natCast hh.le] at h1
      have hexp : -(2 * par.β) * (n : ℝ) = -(2 * (n : ℝ) * par.β) := by ring
      rwa [hexp] at h1
    have hExpMono : h ^ (-(2 * (n : ℝ) * par.β)) ≤ h ^ (-(3 * (n : ℝ) * par.β)) :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1 (by nlinarith only [hn1, hβPos])
    calc
      bound₀ ≤ ((roomCap₀ * sheets₀ * slots₀ : ℕ) : ℝ) *
          ((2 * C_span + 5) ^ n * h ^ (-(2 * (n : ℝ) * par.β))) :=
        mul_le_mul_of_nonneg_left hPow (Nat.cast_nonneg _)
      _ = B₀ * h ^ (-(2 * (n : ℝ) * par.β)) := by dsimp only [B₀]; ring
      _ ≤ B₀ * h ^ (-(3 * (n : ℝ) * par.β)) := mul_le_mul_of_nonneg_left hExpMono hB₀NN
  have hBound1Le : bound₁ ≤ B₁ * h ^ (-(3 * (n : ℝ) * par.β)) := by
    have hBaseA : 2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5 ≤
        (2 * ((n : ℝ) + 1) * (C_span + 16) + 5) * h ^ (-par.β) := by
      rw [hRatioD0]
      have hn1' : 0 ≤ 2 * ((n : ℝ) + 1) := by positivity
      nlinarith only [hGe1_1, hn1']
    have hPowA : (2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) ^ n ≤
        (2 * ((n : ℝ) + 1) * (C_span + 16) + 5) ^ n * h ^ (-((n : ℝ) * par.β)) := by
      have h1 := pow_le_pow_left₀ (by rw [hRatioD0]; positivity) hBaseA n
      rw [mul_pow, ← Real.rpow_mul_natCast hh.le] at h1
      have hexp : (-par.β) * (n : ℝ) = -((n : ℝ) * par.β) := by ring
      rwa [hexp] at h1
    have hBaseB : 2 * (16 * d₀ / step₁) + 5 ≤ 37 * h ^ (-(2 * par.β)) := by
      rw [hRatio1]; nlinarith only [hGe1_2]
    have hPowB : (2 * (16 * d₀ / step₁) + 5) ^ n ≤ (37 : ℝ) ^ n * h ^ (-(2 * (n : ℝ) * par.β)) := by
      have h1 := pow_le_pow_left₀ (by rw [hRatio1]; positivity) hBaseB n
      rw [mul_pow, ← Real.rpow_mul_natCast hh.le] at h1
      have hexp : -(2 * par.β) * (n : ℝ) = -(2 * (n : ℝ) * par.β) := by ring
      rwa [hexp] at h1
    have hMulPow : h ^ (-((n : ℝ) * par.β)) * h ^ (-(2 * (n : ℝ) * par.β)) = h ^ (-(3 * (n : ℝ) * par.β)) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    have hProd : (2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) ^ n * (2 * (16 * d₀ / step₁) + 5) ^ n ≤
        ((2 * ((n : ℝ) + 1) * (C_span + 16) + 5) ^ n * (37 : ℝ) ^ n) * h ^ (-(3 * (n : ℝ) * par.β)) := by
      calc
        (2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) ^ n * (2 * (16 * d₀ / step₁) + 5) ^ n
            ≤ ((2 * ((n : ℝ) + 1) * (C_span + 16) + 5) ^ n * h ^ (-((n : ℝ) * par.β))) *
                ((37 : ℝ) ^ n * h ^ (-(2 * (n : ℝ) * par.β))) :=
              mul_le_mul hPowA hPowB (by rw [hRatio1]; positivity) (by positivity)
        _ = ((2 * ((n : ℝ) + 1) * (C_span + 16) + 5) ^ n * (37 : ℝ) ^ n) *
              (h ^ (-((n : ℝ) * par.β)) * h ^ (-(2 * (n : ℝ) * par.β))) := by ring
        _ = ((2 * ((n : ℝ) + 1) * (C_span + 16) + 5) ^ n * (37 : ℝ) ^ n) * h ^ (-(3 * (n : ℝ) * par.β)) := by
              rw [hMulPow]
    calc
      bound₁ = ((roomBase₁ * sheets₁ * slots₁ : ℕ) : ℝ) *
          ((2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) ^ n * (2 * (16 * d₀ / step₁) + 5) ^ n) := by
        dsimp only [bound₁]; ring
      _ ≤ ((roomBase₁ * sheets₁ * slots₁ : ℕ) : ℝ) *
            (((2 * ((n : ℝ) + 1) * (C_span + 16) + 5) ^ n * (37 : ℝ) ^ n) * h ^ (-(3 * (n : ℝ) * par.β))) :=
          mul_le_mul_of_nonneg_left hProd (Nat.cast_nonneg _)
      _ = B₁ * h ^ (-(3 * (n : ℝ) * par.β)) := by dsimp only [B₁]; ring
  have hCapLe : (cap_deg : ℝ) ≤ B_deg * h ^ (-(3 * (n : ℝ) * par.β)) := by
    have hBoundSumNN : 0 ≤ bound₀ + bound₁ := add_nonneg (by dsimp only [bound₀]; rw [hRatio0]; positivity)
      (by dsimp only [bound₁]; rw [hRatioD0, hRatio1]; positivity)
    have hCeil : (cap_deg : ℝ) < bound₀ + bound₁ + 1 := Nat.ceil_lt_add_one hBoundSumNN
    dsimp only [B_deg]
    rw [add_mul, add_mul, one_mul]
    linarith only [hCeil, hBound0Le, hBound1Le, hGe1_3n]
  have hCap4Le : (cap_deg : ℝ) ^ 4 ≤ B_deg ^ 4 * h ^ (-(12 * (n : ℝ) * par.β)) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg cap_deg) hCapLe 4
    rw [mul_pow, ← Real.rpow_mul_natCast hh.le] at h1
    have hexp : -(3 * (n : ℝ) * par.β) * ((4 : ℕ) : ℝ) = -(12 * (n : ℝ) * par.β) := by push_cast; ring
    rwa [hexp] at h1
  have hDegFactorLe : ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap_deg ^ 4) : ℕ) + 1 : ℝ) ≤
      B_tot * h ^ (-(12 * (n : ℝ) * par.β)) := by
    push_cast
    dsimp only [B_tot]
    have hCardNN : (0 : ℝ) ≤ 4 * (Fintype.card (Option (Fin 4 → Fin 3)) : ℝ) := by positivity
    have hMain := mul_le_mul_of_nonneg_left hCap4Le hCardNN
    have hEqL : 4 * ((Fintype.card (Option (Fin 4 → Fin 3)) : ℝ) * (cap_deg : ℝ) ^ 4) =
        (4 * (Fintype.card (Option (Fin 4 → Fin 3)) : ℝ)) * (cap_deg : ℝ) ^ 4 := by ring
    have hEqR : (4 * (Fintype.card (Option (Fin 4 → Fin 3)) : ℝ) * B_deg ^ 4 + 1) * h ^ (-(12 * (n : ℝ) * par.β)) =
        (4 * (Fintype.card (Option (Fin 4 → Fin 3)) : ℝ)) * (B_deg ^ 4 * h ^ (-(12 * (n : ℝ) * par.β))) +
        h ^ (-(12 * (n : ℝ) * par.β)) := by ring
    rw [hEqL, hEqR]
    linarith only [hMain, hGe1_12n]
  have hTerm1 : Real.exp 1 * (cost₁ / reserve_h) *
      ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap_deg ^ 4) : ℕ) + 1 : ℝ) < 1 / 2 := by
    have hDivEq : cost₁ / reserve_h = ((single : ℝ) / (r_sub : ℝ)) * h ^ (par.η - par.β - par.β / 4) := by
      dsimp only [cost₁, reserve_h]
      rw [mul_div_mul_comm, ← Real.rpow_sub hh]
    have hPowEq : h ^ (par.η - par.β - par.β / 4) * h ^ (-(12 * (n : ℝ) * par.β)) =
        h ^ ((par.η - par.β) - (12 * (n : ℝ) * par.β + par.β / 4)) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    have hCost1NN : 0 ≤ Real.exp 1 * (cost₁ / reserve_h) := by
      dsimp only [cost₁, reserve_h]; positivity
    calc
      Real.exp 1 * (cost₁ / reserve_h) *
          ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap_deg ^ 4) : ℕ) + 1 : ℝ)
          ≤ Real.exp 1 * (cost₁ / reserve_h) * (B_tot * h ^ (-(12 * (n : ℝ) * par.β))) :=
            mul_le_mul_of_nonneg_left hDegFactorLe hCost1NN
      _ = (Real.exp 1 * ((single : ℝ) / (r_sub : ℝ)) * B_tot) *
            (h ^ (par.η - par.β - par.β / 4) * h ^ (-(12 * (n : ℝ) * par.β))) := by
            rw [hDivEq]; ring
      _ = (Real.exp 1 * ((single : ℝ) / (r_sub : ℝ)) * B_tot) *
            h ^ ((par.η - par.β) - (12 * (n : ℝ) * par.β + par.β / 4)) := by rw [hPowEq]
      _ < 1 / 2 := h3 h hh hle3
  have hTerm2 : Real.exp 1 * (cost₂ / reserve_h ^ 2) *
      ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap_deg ^ 4) : ℕ) + 1 : ℝ) < 1 / 2 := by
    have hRes2Eq : reserve_h ^ 2 = (r_sub : ℝ) ^ 2 * h ^ (par.β / 2) := by
      dsimp only [reserve_h]
      rw [mul_pow, ← Real.rpow_mul_natCast hh.le]
      have h2 : par.β / 4 * ((2 : ℕ) : ℝ) = par.β / 2 := by push_cast; ring
      rw [h2]
    have hDivEq : cost₂ / reserve_h ^ 2 =
        ((pair : ℝ) / (r_sub : ℝ) ^ 2) * h ^ ((c_exp : ℝ) * par.η - 2 * (dv : ℝ) * par.β - par.β / 2) := by
      rw [hRes2Eq]
      dsimp only [cost₂]
      rw [mul_div_mul_comm, ← Real.rpow_sub hh]
    have hPowEq : h ^ ((c_exp : ℝ) * par.η - 2 * (dv : ℝ) * par.β - par.β / 2) *
        h ^ (-(12 * (n : ℝ) * par.β)) =
        h ^ (((c_exp : ℝ) * par.η - 2 * (dv : ℝ) * par.β) - (12 * (n : ℝ) * par.β + par.β / 2)) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    have hCost2NN : 0 ≤ Real.exp 1 * (cost₂ / reserve_h ^ 2) := by
      dsimp only [cost₂, reserve_h]; positivity
    calc
      Real.exp 1 * (cost₂ / reserve_h ^ 2) *
          ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap_deg ^ 4) : ℕ) + 1 : ℝ)
          ≤ Real.exp 1 * (cost₂ / reserve_h ^ 2) * (B_tot * h ^ (-(12 * (n : ℝ) * par.β))) :=
            mul_le_mul_of_nonneg_left hDegFactorLe hCost2NN
      _ = (Real.exp 1 * ((pair : ℝ) / (r_sub : ℝ) ^ 2) * B_tot) *
            (h ^ ((c_exp : ℝ) * par.η - 2 * (dv : ℝ) * par.β - par.β / 2) *
              h ^ (-(12 * (n : ℝ) * par.β))) := by
            rw [hDivEq]; ring
      _ = (Real.exp 1 * ((pair : ℝ) / (r_sub : ℝ) ^ 2) * B_tot) *
            h ^ (((c_exp : ℝ) * par.η - 2 * (dv : ℝ) * par.β) - (12 * (n : ℝ) * par.β + par.β / 2)) := by
            rw [hPowEq]
      _ < 1 / 2 := h4 h hh hle4
  refine ⟨hThin, hHaloW0, ?_⟩
  have hSum : Real.exp 1 * (cost₁ / reserve_h + cost₂ / reserve_h ^ 2) *
      ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap_deg ^ 4) : ℕ) + 1 : ℝ) =
      Real.exp 1 * (cost₁ / reserve_h) *
        ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap_deg ^ 4) : ℕ) + 1 : ℝ) +
      Real.exp 1 * (cost₂ / reserve_h ^ 2) *
        ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap_deg ^ 4) : ℕ) + 1 : ℝ) := by ring
  linarith only [hSum, hTerm1, hTerm2]

/-- **Pre-State Spatial Lipschitz Cap for `exists_fullRadial_resonanceFree_subBall`**:
Delivers ONE ceiling `cap_lip ≤ 1` ensuring that for `t_room = 33 * h^(e/2 - e/640)`,
`t_big = 33 * h^(e/2 - e/512)`, and `a = (r/2) * h^par.β`:
1. `c_sep * a ≤ 1`,
2. `t_room ≤ 2 * t_big`,
3. `L_w * R_row₂ * (t_room / (2 * t_big)) ≤ (c_sep * a) / (4 * (B_res + 1)^3)`, AND
4. `L_w * R_row₂ * t_room ≤ (c_sep * a) / (4 * (B_res + 1)^3)`. -/
theorem exists_subBall_spatial_lip_cap (n stage B_res : ℕ) (par : PhysicalFeedbackParameters n stage)
    (r c_sep L_w R_row₂ : ℝ) (hr : 0 < r) (hcsep : 0 < c_sep) (_hLw : 0 ≤ L_w) (_hR : 0 ≤ R_row₂) :
    ∃ cap_lip : Pos, (cap_lip : ℝ) ≤ 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ (cap_lip : ℝ) →
        let e := blockExponent stage
        let t_room : ℝ := (1 + 32 : ℝ) * h ^ (e / 2 - e / 640)
        let t_big : ℝ := (1 + 32 : ℝ) * h ^ (e / 2 - e / 512)
        let a : ℝ := (r / 2) * h ^ par.β
        c_sep * a ≤ 1 ∧
        t_room ≤ 2 * t_big ∧
        L_w * R_row₂ * (t_room / (2 * t_big)) ≤ (c_sep * a) / (4 * ((B_res : ℝ) + 1) ^ 3) ∧
        L_w * R_row₂ * t_room ≤ (c_sep * a) / (4 * ((B_res : ℝ) + 1) ^ 3) := by
  let e := blockExponent stage
  have hePos : 0 < e := blockExponent_pos stage
  have hβPos : 0 < par.β := par.beta_pos
  have hβLe : par.β ≤ e / 8192 := by have := par.fine_width; dsimp only [e]; linarith only [this]
  have hExp1 : 0 < e / 2560 - par.β := by linarith only [hePos, hβLe]
  have hExp2 : 0 < (e / 2 - e / 640) - par.β := by linarith only [hePos, hβLe]
  let c₀ : ℝ := c_sep * (r / 2)
  have hc₀Pos : 0 < c₀ := by dsimp only [c₀]; positivity
  let target : ℝ := c₀ / (4 * ((B_res : ℝ) + 1) ^ 3)
  have htgtPos : 0 < target := by dsimp only [target]; positivity
  obtain ⟨c1, hc1, h1⟩ := subBall_strict_rpow_absorb_cap c₀ par.β 1 hβPos one_pos
  obtain ⟨c2, hc2, h2⟩ := subBall_strict_rpow_absorb_cap ((L_w * R_row₂) / 2) (e / 2560 - par.β) target hExp1 htgtPos
  obtain ⟨c3, hc3, h3⟩ := subBall_strict_rpow_absorb_cap (33 * (L_w * R_row₂)) ((e / 2 - e / 640) - par.β) target hExp2 htgtPos
  let capV : ℝ := min (c1 : ℝ) (min (c2 : ℝ) (c3 : ℝ))
  have hcapPos : 0 < capV := lt_min c1.property (lt_min c2.property c3.property)
  have hcap1 : capV ≤ 1 := (min_le_left _ _).trans hc1.le
  refine ⟨⟨capV, hcapPos⟩, hcap1, fun h hh hle => ?_⟩
  intro e' t_room t_big a
  have hh1 : h ≤ 1 := hle.trans hcap1
  have hle1 : h ≤ (c1 : ℝ) := hle.trans (min_le_left _ _)
  have hle2 : h ≤ (c2 : ℝ) := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle3 : h ≤ (c3 : ℝ) := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hca : c_sep * a ≤ 1 := by
    have hEq : c_sep * a = c₀ * h ^ par.β := by dsimp only [a, c₀]; ring
    rw [hEq]; exact (h1 h hh hle1).le
  have htRatio : t_room / (2 * t_big) = (1 / 2 : ℝ) * h ^ (e / 2560) := by
    dsimp only [t_room, t_big, e']
    have hSub : h ^ (e / 2 - e / 640) = h ^ (e / 2560) * h ^ (e / 2 - e / 512) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    rw [hSub, div_eq_iff (by positivity)]
    ring
  have htLe : t_room ≤ 2 * t_big := by
    have h2tbPos : 0 < 2 * t_big := by dsimp only [t_big]; positivity
    have h1 : t_room / (2 * t_big) ≤ 1 := by
      rw [htRatio]
      have hP : h ^ (e / 2560) ≤ 1 := Real.rpow_le_one hh.le hh1 (by linarith only [hePos])
      linarith only [hP]
    exact (div_le_one h2tbPos).mp h1
  have hRhsEq : (c_sep * a) / (4 * ((B_res : ℝ) + 1) ^ 3) = target * h ^ par.β := by
    dsimp only [a, target, c₀]; ring
  have hBound1 : L_w * R_row₂ * (t_room / (2 * t_big)) ≤ (c_sep * a) / (4 * ((B_res : ℝ) + 1) ^ 3) := by
    rw [htRatio, hRhsEq]
    have hSplit : h ^ (e / 2560) = h ^ (e / 2560 - par.β) * h ^ par.β := by
      rw [← Real.rpow_add hh]; congr 1; ring
    rw [hSplit]
    have hEq : L_w * R_row₂ * ((1 / 2 : ℝ) * (h ^ (e / 2560 - par.β) * h ^ par.β)) =
        (((L_w * R_row₂) / 2) * h ^ (e / 2560 - par.β)) * h ^ par.β := by ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right (h2 h hh hle2).le (Real.rpow_nonneg hh.le _)
  have hBound2 : L_w * R_row₂ * t_room ≤ (c_sep * a) / (4 * ((B_res : ℝ) + 1) ^ 3) := by
    rw [hRhsEq]
    have hSplit : h ^ (e / 2 - e / 640) = h ^ ((e / 2 - e / 640) - par.β) * h ^ par.β := by
      rw [← Real.rpow_add hh]; congr 1; ring
    have hEq : L_w * R_row₂ * t_room = (33 * (L_w * R_row₂) * h ^ ((e / 2 - e / 640) - par.β)) * h ^ par.β := by
      dsimp only [t_room, e']; rw [hSplit]; ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right (h3 h hh hle3).le (Real.rpow_nonneg hh.le _)
  exact ⟨hca, htLe, hBound1, hBound2⟩

/-- Pointwise MVT distance bound on `ball z₀ t ⊆ closedBall z₀ R` from `WeightedJetBound 1 R`. -/
theorem dist_le_of_weightedJetBound_closedBall {n : ℕ} {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {z₀ : E n} {R t M : ℝ} (hR : 0 < R) (htR : t ≤ R)
    {O : Set (E n)} (opO : IsOpen O) (hSub : closedBall z₀ R ⊆ O)
    {f : E n → B} (hfSm : ContDiffOn ℝ ∞ f O)
    (hJet : WeightedJetBound 1 ⟨R, hR⟩ (closedBall z₀ R) f M)
    {z : E n} (hz : z ∈ ball z₀ t) :
    dist (f z) (f z₀) ≤ (M / R) * t := by
  have hzCb : z ∈ closedBall z₀ R := closedBall_subset_closedBall htR (ball_subset_closedBall hz)
  have hz₀Cb : z₀ ∈ closedBall z₀ R := mem_closedBall_self hR.le
  have hDiff : ∀ x ∈ closedBall z₀ R, DifferentiableAt ℝ f x := fun x hx =>
    (hfSm.contDiffAt (opO.mem_nhds (hSub hx))).differentiableAt (by simp)
  have hSlope : ∀ x ∈ closedBall z₀ R, ‖fderiv ℝ f x‖ ≤ M / R := fun x hx => by
    have h1 := hJet.2 1 le_rfl x hx
    rw [pow_one, norm_iteratedFDeriv_one] at h1
    exact (le_div_iff₀ hR).mpr (by rw [mul_comm]; exact h1)
  have hMvt := Convex.norm_image_sub_le_of_norm_fderiv_le hDiff hSlope (convex_closedBall z₀ R) hz₀Cb hzCb
  rw [dist_eq_norm]
  have hDistLe : ‖z - z₀‖ ≤ t := by
    rw [← dist_eq_norm]; exact (mem_ball.mp hz).le
  exact hMvt.trans (mul_le_mul_of_nonneg_left hDistLe (div_nonneg hJet.1 hR.le))

/-- Pointwise MVT distance bound on `ball z₀ t ⊆ closedBall z₀ R` from a uniform `C^0` bound on `fderiv ℝ f`. -/
theorem dist_le_of_fderiv_bound_closedBall {n : ℕ} {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {z₀ : E n} {R t M : ℝ} (hR : 0 < R) (htR : t ≤ R) (hM : 0 ≤ M)
    {O : Set (E n)} (opO : IsOpen O) (hSub : closedBall z₀ R ⊆ O)
    {f : E n → B} (hfSm : ContDiffOn ℝ ∞ f O)
    (hfDeriv : ∀ x ∈ closedBall z₀ R, ‖fderiv ℝ f x‖ ≤ M)
    {z : E n} (hz : z ∈ ball z₀ t) :
    dist (f z) (f z₀) ≤ M * t := by
  have hzCb : z ∈ closedBall z₀ R := closedBall_subset_closedBall htR (ball_subset_closedBall hz)
  have hz₀Cb : z₀ ∈ closedBall z₀ R := mem_closedBall_self hR.le
  have hDiff : ∀ x ∈ closedBall z₀ R, DifferentiableAt ℝ f x := fun x hx =>
    (hfSm.contDiffAt (opO.mem_nhds (hSub hx))).differentiableAt (by simp)
  have hMvt := Convex.norm_image_sub_le_of_norm_fderiv_le hDiff hfDeriv (convex_closedBall z₀ R) hz₀Cb hzCb
  rw [dist_eq_norm]
  have hDistLe : ‖z - z₀‖ ≤ t := by
    rw [← dist_eq_norm]; exact (mem_ball.mp hz).le
  exact hMvt.trans (mul_le_mul_of_nonneg_left hDistLe hM)

/-- **Pre-State Sub-Ball Cone-Perturbation Cap**:
Delivers ONE ceiling `cap_cone ≤ 1` ensuring that `M_P * (2 * L_osc * ((r / 2) * h ^ par.β)) ≤ γ_old / 2`,
so `subBall_average_perturbation_le` + `subBall_cone_margin_of_perturbation` preserve the
cone-spanning margin `γ / 2 → γ / 4` uniformly on every resonance-free sub-ball! -/
theorem exists_subBall_cone_perturbation_cap (n stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (r γ_old M_P L_osc : ℝ) (_hr : 0 < r) (hγ : 0 < γ_old) (_hMP : 0 ≤ M_P) (_hL : 0 ≤ L_osc) :
    ∃ cap_cone : Pos, (cap_cone : ℝ) ≤ 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ (cap_cone : ℝ) →
        M_P * (2 * L_osc * ((r / 2) * h ^ par.β)) ≤ γ_old / 2 := by
  obtain ⟨c, hcLt, hC⟩ := subBall_strict_rpow_absorb_cap (M_P * (2 * L_osc * (r / 2))) par.β (γ_old / 2)
    par.beta_pos (half_pos hγ)
  refine ⟨c, hcLt.le, fun h hh hle => ?_⟩
  have hEq : M_P * (2 * L_osc * ((r / 2) * h ^ par.β)) = (M_P * (2 * L_osc * (r / 2))) * h ^ par.β := by ring
  rw [hEq]
  exact (hC h hh hle).le

#print axioms exists_twoPartition_subBall_jointLLL_cap
#print axioms exists_subBall_spatial_lip_cap
#print axioms dist_le_of_weightedJetBound_closedBall
#print axioms dist_le_of_fderiv_bound_closedBall
#print axioms exists_subBall_cone_perturbation_cap

end CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore
