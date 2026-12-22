import CriticalEmbedding.Feedback.Neon2MainStageA
import CriticalEmbedding.Feedback.Neon2MainStageB
import CriticalEmbedding.Feedback.Neon2MainDrivenStages

/-!
# Single-Stage Pre-State Acyclic Setup (`Neon2MainStageCSetup`)

Ultra-lightweight zero-heavy-`Coefficients/` connector packaging the two per-stage pre-state
constructions invoked identically at `stage = 0` (Stage B → `request 0`) and `stage = k + 1`
(Stage C → `extraCap (k + 1)`) in `Neon2UnconditionalMain.lean`:

1. **`exists_twoPartition_jointLLL_cap`**:
   Pure pre-state positive amplitude ceiling `cap < 1` simultaneously discharging ALL THREE
   conditions of W2's `Neon2TwoPartitionJointLLL.exists_twoPartition_charged_mixed_grid_packets`:
   - `h ^ (par.η / 2) < ε₀`,
   - `halo ≤ 33 * h ^ (e / 2 - e / 640) / 128` (`halo ≤ w₀`), AND
   - Lovász local lemma threshold
     `Real.exp 1 * (cost₁ / reserve + cost₂ / reserve ^ 2) * (4 * |Option (Fin 4 → Fin 3)| * cap_deg ^ 4 + 1) < 1`,
   using the 3× safety margin of `twoBandStageAPar_spectral_gap`!
2. **`exists_threeStage_weighted_solves_and_caps`**:
   Executes the 100% acyclic Stage-0 → Stage-1 → Stage-2 Weighted Hermite pre-state ladder:
   - Stage 0 (`R_in = 2 * √n`, `R_supp = R0`) → book-independent `(K_slow_0, entryCap_0)` →
     `fixed₀_hi` → `extra₀`, `middle₁`, AND `P_Y_hi` (book-invariant by
     `attenuatedStage0RatePre_K1p_eq_cost1`!),
   - Stage 1 (`R_in = 8 * R0`, `R_supp = R1`) → book-independent `(K_slow_1, entryCap_1)` →
     `fixed₁_hi` → `extra₁`, `K₁p`, `mid₁p`, `K₂`, `K₂f`, `P_Z_hi`, `P_P_hi`, `P_R_hi`, `P_V2_hi`, `P_Z2_hi`,
   - Stage 2 (`R_in = 8 * R1`, `R_supp = R2`) → book-independent `(K_slow_2, entryCap_2)`,
   - Evaluates all 3 `(C_err, stageCap)` pairs on `(K₁p, mid₁p, K₂f)` and combines with
     `exists_twoBand_stage_combined_cap` into ONE positive `masterCap : Pos` (`< 1`)!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainStageCSetup

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2LeftRightPhases
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2StageAParameters
open CriticalEmbedding.Feedback.Neon2KeySupportGeometry
open CriticalEmbedding.Feedback.Neon2LetterAttenuation
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
open CriticalEmbedding.Feedback.Neon2Band0HighOrderReturn
open CriticalEmbedding.Feedback.Neon2TwoBandDrivenClosure
open CriticalEmbedding.Feedback.Neon2AttenuatedDrivenClosure
open CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver
open CriticalEmbedding.Feedback.Neon2WeightedHermiteClosure
open CriticalEmbedding.Feedback.Neon2MainHermiteAdapter
open CriticalEmbedding.Feedback.Neon2MainStageA
open CriticalEmbedding.Feedback.Neon2MainStageB
open CriticalEmbedding.Feedback.Neon2MainStageGlue
open CriticalEmbedding.Feedback.Neon2MainDrivenStages

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section JointLLLCap

/-- Elementary strict `rpow` absorption cap: for any `C`, `α > 0`, `δ > 0`,
`∃ cap < 1` such that `∀ 0 < h ≤ cap, C * h ^ α < δ`. -/
private theorem strict_rpow_absorb_cap (C α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ) :
    ∃ cap : Pos, (cap : ℝ) < 1 ∧ ∀ h : ℝ, 0 < h → h ≤ (cap : ℝ) → C * h ^ α < δ := by
  let B : ℝ := max 2 (2 * max 0 C / δ + 1)
  have hB2 : 2 ≤ B := le_max_left _ _
  have hBpos : 0 < B := by linarith only [hB2]
  have hBgt1 : 1 < B := by linarith only [hB2]
  let cVal : ℝ := B⁻¹ ^ (α⁻¹)
  have hcPos : 0 < cVal := Real.rpow_pos_of_pos (inv_pos.mpr hBpos) _
  have hcLt1 : cVal < 1 := by
    have hinvLt1 : B⁻¹ < 1 := (inv_lt_one₀ hBpos).mpr hBgt1
    exact Real.rpow_lt_one (inv_nonneg.mpr hBpos.le) hinvLt1 (inv_pos.mpr hα)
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

/-- **Unified Pre-State Joint-LLL Amplitude Cap (`exists_twoPartition_jointLLL_cap`)**:
Produces ONE positive ceiling `cap < 1` simultaneously discharging:
1. `h ^ (par.η / 2) < ε₀`,
2. `halo ≤ 33 * h ^ (e / 2 - e / 640) / 128` (`halo ≤ w₀`), AND
3. Lovász local lemma threshold of W2's `exists_twoPartition_charged_mixed_grid_packets`! -/
theorem exists_twoPartition_jointLLL_cap
    (n stage dv : ℕ) (c_exp : Pos)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (single pair reserve : ℝ≥0) (hres : 0 < reserve)
    (C_span : ℝ) (hCspan : 0 ≤ C_span)
    (roomCap₀ roomBase₁ sheets₀ sheets₁ slots₀ slots₁ : ℕ) :
    let par := twoBandStageAPar n stage dv c_exp
    ∃ cap : Pos, (cap : ℝ) < 1 ∧
      ∀ (h : ℝ) (hh : 0 < h), h ≤ (cap : ℝ) →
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
        let cost₁ := (single : ℝ) * h ^ (par.η - par.β)
        let cost₂ := (pair : ℝ) * h ^ ((c_exp : ℝ) * par.η - 2 * (dv : ℝ) * par.β)
        h ^ (par.η / 2) < ε₀ ∧
        halo ≤ 33 * h ^ (e / 2 - e / 640) / 128 ∧
        Real.exp 1 * (cost₁ / (reserve : ℝ) + cost₂ / (reserve : ℝ) ^ 2) *
          ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap_deg ^ 4) : ℕ) + 1 : ℝ) < 1 := by
  intro par
  let e := blockExponent stage
  have hePos : 0 < e := blockExponent_pos stage
  have hβPos : 0 < par.β := par.beta_pos
  have hηPos : 0 < par.η := par.eta_pos
  have hGap := twoBandStageAPar_spectral_gap n stage dv c_exp
  have h12le36 : 12 * (n : ℝ) * par.β ≤ 12 * (n : ℝ) * (par.β + par.β + par.β) := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith only [hn, hβPos]
  have hExp1Pos : 0 < (par.η - par.β) - 12 * (n : ℝ) * par.β := by
    have h1 := lt_of_le_of_lt h12le36 (lt_of_lt_of_le hGap (min_le_left _ _))
    linarith only [h1]
  have hExp2Pos : 0 < ((c_exp : ℝ) * par.η - 2 * (dv : ℝ) * par.β) - 12 * (n : ℝ) * par.β := by
    have h2 := lt_of_le_of_lt h12le36 (lt_of_lt_of_le hGap (min_le_right _ _))
    linarith only [h2]
  have hHaloExpPos : 0 < e / 640 - par.β := by
    have hfw : 2 * par.β ≤ e / 4096 := par.fine_width
    linarith only [hfw, hePos]
  -- Pure pre-state degree coefficient `B_tot` such that `(4 * card * cap_deg^4 + 1) ≤ B_tot * h^(-12*n*β)`
  let B₀ : ℝ := ((roomCap₀ * sheets₀ * slots₀ : ℕ) : ℝ) * (2 * C_span + 5) ^ n
  let B₁ : ℝ := ((roomBase₁ * sheets₁ * slots₁ : ℕ) : ℝ) *
    (2 * ((n : ℝ) + 1) * (C_span + 16) + 5) ^ n * (37 : ℝ) ^ n
  let B_deg : ℝ := B₀ + B₁ + 1
  let B_tot : ℝ := 4 * (Fintype.card (Option (Fin 4 → Fin 3)) : ℝ) * B_deg ^ 4 + 1
  have hB₀NN : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  have hB₁NN : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hBdegNN : 0 ≤ B_deg := by dsimp only [B_deg]; linarith only [hB₀NN, hB₁NN]
  have hBtotNN : 0 ≤ B_tot := by dsimp only [B_tot]; positivity
  have hresPos : 0 < (reserve : ℝ) := NNReal.coe_pos.mpr hres
  obtain ⟨c1, hc1Lt, h1⟩ := strict_rpow_absorb_cap 1 (par.η / 2) ε₀ (half_pos hηPos) hε₀
  obtain ⟨c2, hc2Lt, h2⟩ := strict_rpow_absorb_cap C_span (e / 640 - par.β) (33 / 128) hHaloExpPos (by norm_num)
  obtain ⟨c3, hc3Lt, h3⟩ := strict_rpow_absorb_cap
    (Real.exp 1 * ((single : ℝ) / (reserve : ℝ)) * B_tot)
    ((par.η - par.β) - 12 * (n : ℝ) * par.β) (1 / 2) hExp1Pos (by norm_num)
  obtain ⟨c4, hc4Lt, h4⟩ := strict_rpow_absorb_cap
    (Real.exp 1 * ((pair : ℝ) / (reserve : ℝ) ^ 2) * B_tot)
    (((c_exp : ℝ) * par.η - 2 * (dv : ℝ) * par.β) - 12 * (n : ℝ) * par.β) (1 / 2) hExp2Pos (by norm_num)
  let capVal : ℝ := min (c1 : ℝ) (min (c2 : ℝ) (min (c3 : ℝ) (c4 : ℝ)))
  have hcapPos : 0 < capVal := lt_min c1.property (lt_min c2.property (lt_min c3.property c4.property))
  have hcapLt1 : capVal < 1 := (min_le_left _ _).trans_lt hc1Lt
  refine ⟨⟨capVal, hcapPos⟩, hcapLt1, fun h hh hle => ?_⟩
  intro e' d₀ d₁ step₀ step₁ halo bound₀ bound₁ cap_deg cost₁ cost₂
  have hh1 : h ≤ 1 := hle.trans hcapLt1.le
  have hle1 : h ≤ (c1 : ℝ) := hle.trans (min_le_left _ _)
  have hle2 : h ≤ (c2 : ℝ) := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle3 : h ≤ (c3 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hle4 : h ≤ (c4 : ℝ) := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- 1. `h ^ (par.η / 2) < ε₀`
  have hThin : h ^ (par.η / 2) < ε₀ := by
    simpa only [one_mul] using h1 h hh hle1
  -- 2. `halo ≤ 33 * h ^ (e / 2 - e / 640) / 128`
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
  -- 3. Lovász local lemma threshold
  have hd₀Eq : d₀ = h ^ (e / 2) := by
    dsimp only [d₀, e']
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
    congr 1; ring
  have hd₁Eq : d₁ = h ^ (e / 2 + par.β) := by
    dsimp only [d₁, e']
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]
    congr 1; ring
  have hstep₀Eq : step₀ = h ^ (e / 2 + par.β) := by
    dsimp only [step₀]; rw [hd₀Eq, ← Real.rpow_add hh]
  have hstep₁Eq : step₁ = h ^ (e / 2 + 2 * par.β) := by
    dsimp only [step₁]; rw [hd₁Eq, ← Real.rpow_add hh]; congr 1; ring
  have hRatio0 : halo / step₀ = C_span * h ^ (-(2 * par.β)) := by
    dsimp only [halo, e']
    rw [hstep₀Eq, mul_div_assoc, ← Real.rpow_sub hh]
    congr 2; ring
  have hRatioD0 : halo / d₀ = C_span * h ^ (-par.β) := by
    dsimp only [halo, e']
    rw [hd₀Eq, mul_div_assoc, ← Real.rpow_sub hh]
    congr 2; ring
  have hRatio1 : 16 * d₀ / step₁ = 16 * h ^ (-(2 * par.β)) := by
    rw [hd₀Eq, hstep₁Eq, mul_div_assoc, ← Real.rpow_sub hh]
    congr 2; ring
  have hGe1_1 : (1 : ℝ) ≤ h ^ (-par.β) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hh hh1 (show -par.β ≤ 0 by linarith only [hβPos])
  have hGe1_2 : (1 : ℝ) ≤ h ^ (-(2 * par.β)) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hh hh1 (show -(2 * par.β) ≤ 0 by linarith only [hβPos])
  have hGe1_3n : (1 : ℝ) ≤ h ^ (-(3 * (n : ℝ) * par.β)) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hh hh1
      (show -(3 * (n : ℝ) * par.β) ≤ 0 by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith only [this, hβPos])
  have hGe1_12n : (1 : ℝ) ≤ h ^ (-(12 * (n : ℝ) * par.β)) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hh hh1
      (show -(12 * (n : ℝ) * par.β) ≤ 0 by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith only [this, hβPos])
  have hBound0Le : bound₀ ≤ B₀ * h ^ (-(3 * (n : ℝ) * par.β)) := by
    have hBase : 2 * (halo / step₀) + 5 ≤ (2 * C_span + 5) * h ^ (-(2 * par.β)) := by
      rw [hRatio0]; nlinarith only [hGe1_2]
    have hPow : (2 * (halo / step₀) + 5) ^ n ≤ (2 * C_span + 5) ^ n * h ^ (-(2 * (n : ℝ) * par.β)) := by
      have h1 := pow_le_pow_left₀ (by rw [hRatio0]; positivity) hBase n
      rw [mul_pow, ← Real.rpow_mul_natCast hh.le] at h1
      have hexp : -(2 * par.β) * (n : ℝ) = -(2 * (n : ℝ) * par.β) := by ring
      rwa [hexp] at h1
    have hExpMono : h ^ (-(2 * (n : ℝ) * par.β)) ≤ h ^ (-(3 * (n : ℝ) * par.β)) :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1 (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith only [this, hβPos])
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
      have hn1 : 0 ≤ 2 * ((n : ℝ) + 1) := by positivity
      nlinarith only [hGe1_1, hn1]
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
    have hProd : (2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) ^ n * (2 * (16 * d₀ / step₁) + 5) ^ n ≤
        ((2 * ((n : ℝ) + 1) * (C_span + 16) + 5) ^ n * (37 : ℝ) ^ n) * h ^ (-(3 * (n : ℝ) * par.β)) := by
      have hm := mul_le_mul hPowA hPowB (by rw [hRatio1]; positivity) (by positivity)
      have hadd : h ^ (-((n : ℝ) * par.β)) * h ^ (-(2 * (n : ℝ) * par.β)) = h ^ (-(3 * (n : ℝ) * par.β)) := by
        rw [← Real.rpow_add hh]; congr 1; ring
      calc
        _ ≤ _ := hm
        _ = ((2 * ((n : ℝ) + 1) * (C_span + 16) + 5) ^ n * (37 : ℝ) ^ n) *
              (h ^ (-((n : ℝ) * par.β)) * h ^ (-(2 * (n : ℝ) * par.β))) := by ring
        _ = _ := by rw [hadd]
    calc
      bound₁ = ((roomBase₁ * sheets₁ * slots₁ : ℕ) : ℝ) *
          ((2 * ((n : ℝ) + 1) * (halo / d₀ + 16) + 5) ^ n * (2 * (16 * d₀ / step₁) + 5) ^ n) := by
        dsimp only [bound₁]; ring
      _ ≤ ((roomBase₁ * sheets₁ * slots₁ : ℕ) : ℝ) *
          (((2 * ((n : ℝ) + 1) * (C_span + 16) + 5) ^ n * (37 : ℝ) ^ n) * h ^ (-(3 * (n : ℝ) * par.β))) :=
        mul_le_mul_of_nonneg_left hProd (Nat.cast_nonneg _)
      _ = B₁ * h ^ (-(3 * (n : ℝ) * par.β)) := by dsimp only [B₁]; ring
  have hCapDegLe : (cap_deg : ℝ) ≤ B_deg * h ^ (-(3 * (n : ℝ) * par.β)) := by
    have hbb : 0 ≤ bound₀ + bound₁ := by
      have hb0 : 0 ≤ bound₀ := by dsimp only [bound₀]; rw [hRatio0]; positivity
      have hb1 : 0 ≤ bound₁ := by dsimp only [bound₁]; rw [hRatioD0, hRatio1]; positivity
      exact add_nonneg hb0 hb1
    have hceil : (cap_deg : ℝ) ≤ (bound₀ + bound₁) + 1 := (Nat.ceil_lt_add_one hbb).le
    dsimp only [B_deg]
    rw [add_mul, add_mul, one_mul]
    linarith only [hceil, hBound0Le, hBound1Le, hGe1_3n]
  have hTotLe : ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap_deg ^ 4) : ℕ) + 1 : ℝ) ≤
      B_tot * h ^ (-(12 * (n : ℝ) * par.β)) := by
    have hPow4 : (cap_deg : ℝ) ^ 4 ≤ B_deg ^ 4 * h ^ (-(12 * (n : ℝ) * par.β)) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg cap_deg) hCapDegLe 4
      rw [mul_pow, ← Real.rpow_mul_natCast hh.le] at h1
      have hexp : -(3 * (n : ℝ) * par.β) * ((4 : ℕ) : ℝ) = -(12 * (n : ℝ) * par.β) := by push_cast; ring
      rwa [hexp] at h1
    push_cast
    have hc4 : (0 : ℝ) ≤ 4 * (Fintype.card (Option (Fin 4 → Fin 3)) : ℝ) := by positivity
    dsimp only [B_tot]
    have hMain := mul_le_mul_of_nonneg_left hPow4 hc4
    have hEqL : 4 * ((Fintype.card (Option (Fin 4 → Fin 3)) : ℝ) * (cap_deg : ℝ) ^ 4) =
        (4 * (Fintype.card (Option (Fin 4 → Fin 3)) : ℝ)) * (cap_deg : ℝ) ^ 4 := by ring
    have hEqR : (4 * (Fintype.card (Option (Fin 4 → Fin 3)) : ℝ) * B_deg ^ 4 + 1) * h ^ (-(12 * (n : ℝ) * par.β)) =
        (4 * (Fintype.card (Option (Fin 4 → Fin 3)) : ℝ)) * (B_deg ^ 4 * h ^ (-(12 * (n : ℝ) * par.β))) +
        h ^ (-(12 * (n : ℝ) * par.β)) := by ring
    rw [hEqL, hEqR]
    linarith only [hMain, hGe1_12n]
  have hLLL : Real.exp 1 * (cost₁ / (reserve : ℝ) + cost₂ / (reserve : ℝ) ^ 2) *
      ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap_deg ^ 4) : ℕ) + 1 : ℝ) < 1 := by
    have hFacNN : 0 ≤ Real.exp 1 * (cost₁ / (reserve : ℝ) + cost₂ / (reserve : ℝ) ^ 2) := by
      have hc1 : 0 ≤ cost₁ := mul_nonneg single.property (Real.rpow_nonneg hh.le _)
      have hc2 : 0 ≤ cost₂ := mul_nonneg pair.property (Real.rpow_nonneg hh.le _)
      positivity
    have hTerm1 : Real.exp 1 * (cost₁ / (reserve : ℝ)) * (B_tot * h ^ (-(12 * (n : ℝ) * par.β))) < 1 / 2 := by
      have hPow : h ^ (par.η - par.β) * h ^ (-(12 * (n : ℝ) * par.β)) =
          h ^ ((par.η - par.β) - 12 * (n : ℝ) * par.β) := by
        rw [← Real.rpow_add hh, ← sub_eq_add_neg]
      have heq : Real.exp 1 * (cost₁ / (reserve : ℝ)) * (B_tot * h ^ (-(12 * (n : ℝ) * par.β))) =
          (Real.exp 1 * ((single : ℝ) / (reserve : ℝ)) * B_tot) * h ^ ((par.η - par.β) - 12 * (n : ℝ) * par.β) := by
        dsimp only [cost₁]
        calc
          Real.exp 1 * ((single : ℝ) * h ^ (par.η - par.β) / (reserve : ℝ)) * (B_tot * h ^ (-(12 * (n : ℝ) * par.β)))
              = (Real.exp 1 * ((single : ℝ) / (reserve : ℝ)) * B_tot) *
                  (h ^ (par.η - par.β) * h ^ (-(12 * (n : ℝ) * par.β))) := by ring
          _ = (Real.exp 1 * ((single : ℝ) / (reserve : ℝ)) * B_tot) *
                  h ^ ((par.η - par.β) - 12 * (n : ℝ) * par.β) := by rw [hPow]
      rw [heq]; exact h3 h hh hle3
    have hTerm2 : Real.exp 1 * (cost₂ / (reserve : ℝ) ^ 2) * (B_tot * h ^ (-(12 * (n : ℝ) * par.β))) < 1 / 2 := by
      have hPow : h ^ ((c_exp : ℝ) * par.η - 2 * (dv : ℝ) * par.β) * h ^ (-(12 * (n : ℝ) * par.β)) =
          h ^ (((c_exp : ℝ) * par.η - 2 * (dv : ℝ) * par.β) - 12 * (n : ℝ) * par.β) := by
        rw [← Real.rpow_add hh, ← sub_eq_add_neg]
      have heq : Real.exp 1 * (cost₂ / (reserve : ℝ) ^ 2) * (B_tot * h ^ (-(12 * (n : ℝ) * par.β))) =
          (Real.exp 1 * ((pair : ℝ) / (reserve : ℝ) ^ 2) * B_tot) *
            h ^ (((c_exp : ℝ) * par.η - 2 * (dv : ℝ) * par.β) - 12 * (n : ℝ) * par.β) := by
        dsimp only [cost₂]
        calc
          Real.exp 1 * ((pair : ℝ) * h ^ ((c_exp : ℝ) * par.η - 2 * (dv : ℝ) * par.β) / (reserve : ℝ) ^ 2) *
              (B_tot * h ^ (-(12 * (n : ℝ) * par.β)))
              = (Real.exp 1 * ((pair : ℝ) / (reserve : ℝ) ^ 2) * B_tot) *
                  (h ^ ((c_exp : ℝ) * par.η - 2 * (dv : ℝ) * par.β) * h ^ (-(12 * (n : ℝ) * par.β))) := by ring
          _ = (Real.exp 1 * ((pair : ℝ) / (reserve : ℝ) ^ 2) * B_tot) *
                  h ^ (((c_exp : ℝ) * par.η - 2 * (dv : ℝ) * par.β) - 12 * (n : ℝ) * par.β) := by rw [hPow]
      rw [heq]; exact h4 h hh hle4
    calc
      Real.exp 1 * (cost₁ / (reserve : ℝ) + cost₂ / (reserve : ℝ) ^ 2) *
          ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * cap_deg ^ 4) : ℕ) + 1 : ℝ)
        ≤ Real.exp 1 * (cost₁ / (reserve : ℝ) + cost₂ / (reserve : ℝ) ^ 2) *
            (B_tot * h ^ (-(12 * (n : ℝ) * par.β))) :=
          mul_le_mul_of_nonneg_left hTotLe hFacNN
      _ = Real.exp 1 * (cost₁ / (reserve : ℝ)) * (B_tot * h ^ (-(12 * (n : ℝ) * par.β))) +
          Real.exp 1 * (cost₂ / (reserve : ℝ) ^ 2) * (B_tot * h ^ (-(12 * (n : ℝ) * par.β))) := by ring
      _ < 1 / 2 + 1 / 2 := add_lt_add hTerm1 hTerm2
      _ = 1 := by norm_num
  exact ⟨hThin, hHaloW0, hLLL⟩

end JointLLLCap

section ThreeStageAcyclicSetup

universe uM uI uHost uCut

variable {n q : ℕ} {M : Type uM} {«ι» : Type uI}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => E n
local notation "S₀" => StressCoordinateModel n
local notation "Weight" => MixedPhysicalWeight Reg n M

private lemma stageC_site_congr
    {n q : ℕ} {M : Type uM} {«ι» : Type uI}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [Fintype «ι»] [DecidableEq «ι»]
    (j : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis (Fin n) ℝ (E n))
    (stage m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (δ_cmp A_cmp : ℝ)
    {A₁ A₂ : BufferedScalarAtlas «ι» n M}
    (w₁ : MixedPriceGeometry A₁) (w₂ : MixedPriceGeometry A₂)
    (hA : A₁ = A₂) (hw : w₁.window = w₂.window) :
    (ChargedAtlasComparisonNear A₂ w₂ δ_cmp A_cmp → ChargedAtlasComparisonNear A₁ w₁ δ_cmp A_cmp) ∧
    (∀ K : NativeGridSeedCosts,
      pricedGridParameters (κ := Reg) (q := q) j dual basis A₁ w₁ stage m₀ rawRates K =
        pricedGridParameters (κ := Reg) (q := q) j dual basis A₂ w₂ stage m₀ rawRates K ∧
      K.physicalAtlasPrices A₁ w₁.window w₁.closed w₁.inside stage m₀ =
        K.physicalAtlasPrices A₂ w₂.window w₂.closed w₂.inside stage m₀) := by
  subst hA
  cases w₁
  cases w₂
  dsimp only at hw
  subst hw
  exact ⟨id, fun _ => ⟨rfl, rfl⟩⟩

/-- **Acyclic 3-Stage Weighted-Hermite Pre-State Ladder (`exists_threeStage_weighted_solves_and_caps`)**:
Runs `exists_weighted_stage_solves_of_keyWitness` cleanly in strict non-circular order
(Stage 0 → `fixed₀_hi` & `P_Y_hi` → Stage 1 → `fixed₁_hi` & `P_Z_hi, P_V2_hi, P_Z2_hi` → Stage 2)
and combines all 3 `stageCap`s with `exists_twoBand_stage_combined_cap` into ONE positive
`masterCap : Pos` (`< 1`) valid simultaneously for:
- `Neon2AttenuatedDrivenClosure.exists_twoBand_attenuated_entry_limit`,
- ALL 3 stages' `hmovGate` & `herrGate`,
- ALL 3 stages' single-letter `WeightedRawDrivenOwnerSolve` producers, AND
- ALL palette/collar/mean-width/halo/velocity/strain caps! -/
theorem exists_threeStage_weighted_solves_and_caps
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (stage dv : ℕ) (c_exp : Pos) (hc1 : (c_exp : ℝ) ≤ 1)
    (rawRates : Fin 3 → MixedInverseRates)
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (C_prim C_cnt C_mean0 C_P C_M E₀ : ℝ≥0) (fraction : Pos) (fee : ℝ) (hfee : 1 ≤ fee)
    (J₂ L₂_2 N_Y N_Z P_U P_Y P_Z : ℕ)
    (hJ₂Z : J₂ ≤ N_Z) (hL₂Z : L₂_2 ≤ N_Z)
    (hNZY : N_Z + 3 + nativeGridFeedbackDepth n stage ≤ N_Y)
    (hPZY : P_Z ≤ P_Y) (hPYU : P_Y ≤ P_U)
    (grade_hi_0 grade_hi_1 grade_hi_2 : ℕ)
    (hgr0 : quarticFeedbackBase (stageNextGrade stage) (nativeGridFeedbackDepth n stage) 0 ≤ grade_hi_0)
    (hgr1 : quarticFeedbackBase (stageNextGrade stage) (nativeGridFeedbackDepth n stage) 1 ≤ grade_hi_1)
    (hgr2 : quarticFeedbackBase (stageNextGrade stage) (nativeGridFeedbackDepth n stage) 2 ≤ grade_hi_2)
    (P₁_hi meanRate₀_hi P_P0_hi : ForcingSeedRate)
    (hP1Loss : P₁_hi.loss ≤ (twoTierBaseCost n stage (stageNextGrade stage) C_prim C_cnt
      (twoBandStageACountLoss n stage dv c_exp) C_mean0 fee hfee).primary.loss)
    (hMean0Loss : meanRate₀_hi.loss = 0)
    (hPP0Loss : P_P0_hi.loss ≤ (twoTierBaseCost n stage (stageNextGrade stage) C_prim C_cnt
      (twoBandStageACountLoss n stage dv c_exp) C_mean0 fee hfee).primary.loss)
    {C_U C_P0 : ℝ} (hCU : 0 ≤ C_U) (hCP0 : 0 ≤ C_P0)
    (floor cap_ang B_row I_row : ℝ) (freq : ℝ≥0) (Bβ cG G₀ B_gram B_comp B_left : ℝ)
    (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang)
    (hB0 : 0 ≤ B_row) (hI0 : 0 ≤ I_row) (hβ0 : 0 ≤ Bβ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hBg0 : 0 ≤ B_gram) (hBc0 : 0 ≤ B_comp) (hBl0 : 0 ≤ B_left)
    (C_nat0 C_err0 C_nat1 C_err1 : ℝ) :
    let cmp := original_charged_chart_displacement_near atlas win
    let A_cmp := cmp.choose_spec.2.choose
    let R_harm : ℝ≥0 := twoBandHarmCoeff n A_cmp
    let L_cnt := twoBandStageACountLoss n stage dv c_exp
    let par := twoBandStageAPar n stage dv c_exp
    let m₀ := stageNextGrade stage
    let depthG := nativeGridFeedbackDepth n stage
    let cost₁ := twoTierBaseCost n stage m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
    let R0 := twoBandSuppCoeff0 n A_cmp
    let R1 := twoBandSuppCoeff1 n A_cmp
    let R2 := twoBandSuppCoeff2 n A_cmp
    ∃ (K_slow_0 K_slow_1 K_slow_2 : ℝ≥0),
      let fixed₀_hi := prestateHarmonicFixedOfOrder grade_hi_0 freq K_slow_0
      let fixed₁_hi := prestateHarmonicFixedOfOrder grade_hi_1 freq K_slow_1
      let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
      let pricesOf := fun K : NativeGridSeedCosts =>
        K.physicalAtlasPrices atlas win.window win.closed win.inside stage m₀
      let bookOf := fun K : NativeGridSeedCosts =>
        prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j dual basis m₀ depthG
          ratesₛ (pricesOf K) (nativeGridCountRate «ι» n)
      let cellCount₀ := enlargedHistoryCellRate «ι» n R_harm (pricesOf cost₁).primaryCount
      let src₀ := ((bookOf cost₁).1 0).positiveRate
      let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthG 0) fixed₀_hi twoBandDrivenGrowth
      let extra₀ := (pricesOf cost₁).chart 0 * (cellCount₀.times rate₀).coefficient
      let middle₁ := historyFineReturnBook cost₁ 0 extra₀
      let cellCount₁ := enlargedHistoryCellRate «ι» n R_harm (pricesOf middle₁).primaryCount
      let src₁ := ((bookOf middle₁).1 1).positiveRate
      let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthG 1) fixed₁_hi twoBandDrivenGrowth
      let extra₁ := (pricesOf middle₁).chart 1 * (cellCount₁.times rate₁).coefficient
      let K₁p := twoTierCost₁Padded (q := q) j dual basis atlas win stage m₀ rawRates cost₁ extra₀ extra₁ C_P
      let mid₁p := twoTierMiddle₁Padded (q := q) j dual basis atlas win stage m₀ rawRates cost₁ extra₀ extra₁ C_P
      let K₂ := twoTierCost₂ (q := q) j dual basis atlas win stage m₀ rawRates cost₁ extra₀ extra₁ C_P
      let K₂f := twoTierCost₂Final (q := q) j dual basis atlas win stage m₀ rawRates cost₁ extra₀ extra₁ C_P
      let L_A := twoTierTightLoss (q := q) j dual basis atlas win stage m₀ rawRates cost₁
      let P_Y_hi := attenuatedStage0RatePre (q := q) j dual basis atlas win stage m₀ rawRates
        K₁p R_harm N_Y fixed₀_hi meanRate₀_hi P₁_hi
      let P_Z_hi := attenuatedStage1RatePre (q := q) j dual basis atlas win stage m₀ rawRates
        middle₁ mid₁p R_harm N_Z fixed₁_hi P₁_hi P_Y_hi
      let P_P_hi := P_P0_hi.times ⟨1, L_A⟩
      let P_R_hi := attenuatedCrossRatePre (q := q) j dual basis atlas win stage m₀ rawRates K₂ L₂_2 P₁_hi P_P_hi
      let P_V2_hi := P_Y_hi.plus P_P_hi
      let P_Z2_hi := P_Z_hi.plus P_R_hi
      let C_Y := max 1 (2 * max C_U (max 0 0))
      let C_Z := max 1 (2 * max C_U (max C_Y 0))
      let C_R := max 1 (2 * max C_U (max C_P0 0))
      let attenLim : Pos := (exists_twoBand_attenuated_entry_limit (q := q) j dual basis atlas win
        stage m₀ rawRates kernels cost₁ R_harm fixed₀_hi fixed₁_hi C_P C_M E₀ fraction
        J₂ N_Y N_Z L₂_2 P₁_hi P_Y_hi P_Z_hi).choose
      ∃ (masterCap : Pos),
        (masterCap : ℝ) < 1 ∧ (masterCap : ℝ) ≤ (attenLim : ℝ) ∧
        ∀ (site : MixedPhysicalSite Reg «ι» n M),
          site.atlas = atlas → site.window = win.window →
          site.exponent ≤ 1 / 16 → site.amplitude ≤ (masterCap : ℝ) →
          let e := blockExponent stage
          let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          let w : ℝ := 33 * site.amplitude ^ (e / 2 - e / 640) / 128
          let δ_cmp := cmp.choose
          -- (A) Combined palette/collar/halo/margin gates
          ((((site.scale : ℝ) * (2 * materialGridRadius n coarse) ≤ δ_cmp ∧
             (site.scale : ℝ) * ((8 * R1 + 8 * R2) * (coarse : ℝ) * site.amplitude ^ (-par.β)) ≤ δ_cmp ∧
             8 * R2 * (coarse : ℝ) * site.amplitude ^ (-par.β) ≤ w / 2) ∧
            ((coarse : ℝ) ≤ w ∧ w⁻¹ ≤ (site.amplitude ^ (e + 2 * par.β)) ^ (-3 / 2 : ℝ)) ∧
            ((2 * A_cmp * (A_cmp + 1) + 2) * ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) ≤ δ_cmp ∧
             2 * (A_cmp + 1) * ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) ≤ δ_cmp ∧
             (2 * A_cmp + 2) * ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) ≤ δ_cmp ∧
             (2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp ∧
             2 * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp ∧
             (R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) ≤ w)) ∧
           ((2 * ((n : ℝ) + 1)) * Real.sqrt (site.amplitude ^ e) ≤ δ_cmp ∧
            ((128 / 33 : ℝ) * (2 * Real.sqrt (n : ℝ) + 2 * ((n : ℝ) + 1) * A_cmp)) * site.amplitude ^ par.η ≤ 1 ∧
            C_nat0 * site.amplitude ^ (1 / 100 : ℝ) ≤ 1 ∧
            C_err0 * site.amplitude ^ (1 / 4 : ℝ) ≤ 1 ∧
            C_nat1 * site.amplitude ^ (1 / 100 : ℝ) ≤ 1 ∧
            C_err1 * site.amplitude ^ (1 / 4 : ℝ) ≤ 1)) ∧
          -- (B) Stage-0 direct `EnlargedBand0AttenuatedStage` oracle (`K₁p`, `P_Y`, `N_Y`)
          (∀ {Cut : Type uCut} [DecidableEq Cut] [Fintype Cut]
              (rim : MaterialPhaseCollar site.atlas site.window)
              (phase : Reg → M → ℝ) (wave : Reg → ℝ)
              {U : Weight}
              (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U U U 0 Cut)
              (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
              (rooms : roomPaletteBound site phase wave G cover)
              (origin : «ι» → X) (cellIdx : Cut → Fin n → ℤ)
              (uniqueCell : Injective (fun c ↦ (G.origin c, cellIdx c)))
              (sourceBody : ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c))
              (hmask : ∀ c, (G.partition c : M → ℝ) =
                physicalGridMask site.atlas site.center site.scale origin coarse (G.origin c) (cellIdx c))
              (hcarry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
              (hObsWin : ∀ o z, z ∈ site.obs o → (site.chart o).symm z ∈ site.window o)
              (charged : cover.countRate ≤
                (K₁p.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m₀).primaryCount.coefficient)
              (lossBound : (cover.loss : ℝ) ≤
                ((K₁p.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m₀).primaryCount.loss : ℝ) *
                  (par.β + par.η))
              (wPos : Pos) (scaleW : (wPos : ℝ) = w)
              (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos)
              {ord : ℕ} (hord : twoBandStageAReqRowOrd.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 0 grade_hi_0 P_Y + 1 ≤ ord)
              (hNle : N_Y ≤ grade_hi_0 + 2)
              (hWaveBand0 : ∀ key : Reg, wave key = site.amplitude ^ e)
              (hPalHit : ∀ (cell : Cut) (key : Reg), key ∈ G.palette cell →
                ∃ p₀ ∈ tsupport (G.partition cell),
                  p₀ ∈ (site.chart (keyOwner key)).symm ''
                    Metric.closedBall (keyCenter key) (2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)))
              (hKeyWit : ∀ key : Reg,
                KeySlotConditioningWitness.{uM, uI, uHost} j site rim phase wave
                  keyOwner keyCenter keyScale stage par ord wPos
                  floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key)
              (hUatt : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) U o
                  (twoBandStageAReqOrder.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 0 grade_hi_0 P_Y)
                  (twoBandStageAReqMoment.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 0 grade_hi_0 P_Y)
                  (keyScale key) P₁_hi (par.β + par.η) 0 keyOwner keyCenter keyScale key C_U z),
              let win₀ : Cut → Set M := fun c ↦
                { y : M | y ∈ (site.chart (G.origin c)).source ∧
                  site.chart (G.origin c) y ∈ closedBall (nativeGridCenter (origin (G.origin c)) coarse (cellIdx c))
                    ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) }
              Nonempty (EnlargedBand0AttenuatedStage (q := q) (t := 0) j dual basis site phase wave stage m₀
                rawRates K₁p origin coarse cellIdx R_harm keyOwner keyCenter keyScale P_Y
                (8 * R0 * (coarse : ℝ) * site.amplitude ^ (-par.β))
                N_Y fixed₀_hi twoBandDrivenGrowth G win₀)) ∧
          -- (C) Stage-1 direct `EnlargedBand0AttenuatedStage` oracle (`mid₁p`, `P_Z`, `N_Z`)
          (∀ {Cut : Type uCut} [DecidableEq Cut] [Fintype Cut]
              (rim : MaterialPhaseCollar site.atlas site.window)
              (phase : Reg → M → ℝ) (wave : Reg → ℝ)
              {U Y : Weight}
              (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U Y U 1 Cut)
              (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
              (rooms : roomPaletteBound site phase wave G cover)
              (origin : «ι» → X) (cellIdx : Cut → Fin n → ℤ)
              (uniqueCell : Injective (fun c ↦ (G.origin c, cellIdx c)))
              (sourceBody : ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c))
              (hmask : ∀ c, (G.partition c : M → ℝ) =
                physicalGridMask site.atlas site.center site.scale origin coarse (G.origin c) (cellIdx c))
              (hcarry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
              (hObsWin : ∀ o z, z ∈ site.obs o → (site.chart o).symm z ∈ site.window o)
              (charged : cover.countRate ≤
                (mid₁p.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m₀).primaryCount.coefficient)
              (lossBound : (cover.loss : ℝ) ≤
                ((mid₁p.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m₀).primaryCount.loss : ℝ) *
                  (par.β + par.η))
              (wPos : Pos) (scaleW : (wPos : ℝ) = w)
              (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos)
              {ord : ℕ} (hord : twoBandStageAReqRowOrd.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 1 grade_hi_1 P_Z + 1 ≤ ord)
              (hNle : N_Z ≤ grade_hi_1 + 2)
              (hWaveBand0 : ∀ key : Reg, wave key = site.amplitude ^ e)
              (hPalHit : ∀ (cell : Cut) (key : Reg), key ∈ G.palette cell →
                ∃ p₀ ∈ tsupport (G.partition cell),
                  p₀ ∈ (site.chart (keyOwner key)).symm ''
                    Metric.closedBall (keyCenter key) (8 * R0 * (coarse : ℝ) * site.amplitude ^ (-par.β)))
              (hKeyWit : ∀ key : Reg,
                KeySlotConditioningWitness.{uM, uI, uHost} j site rim phase wave
                  keyOwner keyCenter keyScale stage par ord wPos
                  floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key)
              (hLV : P_Y_hi.loss ≤ ((bookOf mid₁p).2 1).loss)
              (hUatt : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) U o
                  (twoBandStageAReqOrder.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 1 grade_hi_1 P_Z)
                  (twoBandStageAReqMoment.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 1 grade_hi_1 P_Z)
                  (keyScale key) P₁_hi (par.β + par.η) 0 keyOwner keyCenter keyScale key C_U z)
              (hYatt : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) Y o
                  (twoBandStageAReqOrder.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 1 grade_hi_1 P_Z)
                  (twoBandStageAReqMoment.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 1 grade_hi_1 P_Z)
                  (keyScale key) P_Y_hi (par.β + par.η) 1 keyOwner keyCenter keyScale key C_Y z),
              let win₀ : Cut → Set M := fun c ↦
                { y : M | y ∈ (site.chart (G.origin c)).source ∧
                  site.chart (G.origin c) y ∈ closedBall (nativeGridCenter (origin (G.origin c)) coarse (cellIdx c))
                    ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) }
              Nonempty (EnlargedBand0AttenuatedStage (q := q) (t := 1) j dual basis site phase wave stage m₀
                rawRates mid₁p origin coarse cellIdx R_harm keyOwner keyCenter keyScale P_Z
                (8 * R1 * (coarse : ℝ) * site.amplitude ^ (-par.β))
                N_Z fixed₁_hi twoBandDrivenGrowth G win₀)) ∧
          -- (D) Stage-2 direct `EnlargedDrivenStage` oracle (`K₂f`, two-band left-sector-orthogonal)
          (∀ {Cut : Type uCut} [DecidableEq Cut] [Fintype Cut]
              (rim : MaterialPhaseCollar site.atlas site.window)
              (phase : Reg → M → ℝ) (wave : Reg → ℝ)
              {U Y_w P Z_w R_w : Weight}
              (hUord : U.hasLetterOrder 1) (hYord : Y_w.hasLetterOrder 2) (hZord : Z_w.hasLetterOrder 3)
              (hUleft : HasOnlyLeftLabels U) (hYleft : HasOnlyLeftLabels Y_w) (hZleft : HasOnlyLeftLabels Z_w)
              (hPonly : HasOnlyRightLabels P) (hPsome : HasSomeRightLabel P) (hPmean : P.weight.mean = 0)
              (hRsome : HasSomeRightLabel R_w) (hRmean : R_w.weight.mean = 0)
              (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U
                (appendMixedWeight Y_w P) (appendMixedWeight Z_w R_w) 2 Cut)
              (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
              (rooms : roomPaletteBound site phase wave G cover)
              (origin : «ι» → X) (cellIdx : Cut → Fin n → ℤ)
              (uniqueCell : Injective (fun c ↦ (G.origin c, cellIdx c)))
              (sourceBody : ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c))
              (hmask : ∀ c, (G.partition c : M → ℝ) =
                physicalGridMask site.atlas site.center site.scale origin coarse (G.origin c) (cellIdx c))
              (hcarry : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
              (hObsWin : ∀ o z, z ∈ site.obs o → (site.chart o).symm z ∈ site.window o)
              (charged : cover.countRate ≤
                (K₂f.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m₀).primaryCount.coefficient)
              (lossBound : (cover.loss : ℝ) ≤
                ((K₂f.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m₀).primaryCount.loss : ℝ) *
                  (par.β + par.η))
              (wPos : Pos) (scaleW : (wPos : ℝ) = w)
              (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos)
              (hScaleL : ∀ u : ℕ, (keyScale (.inl u) : ℝ) = (coarse : ℝ))
              (hScaleR : ∀ v : ℕ, (keyScale (.inr v) : ℝ) = Real.sqrt (site.amplitude ^ (e + 2 * par.β)))
              {ord : ℕ} (hord : twoBandStageAReqRowOrd.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 2 grade_hi_2 0 + 1 ≤ ord)
              (hPalHit : ∀ (cell : Cut) (key : Reg), key ∈ G.palette cell →
                ∃ p₀ ∈ tsupport (G.partition cell),
                  p₀ ∈ (site.chart (keyOwner key)).symm ''
                    Metric.closedBall (keyCenter key) (8 * R1 * (coarse : ℝ) * site.amplitude ^ (-par.β)))
              (hKeyWit : ∀ key : Reg,
                KeySlotConditioningWitness.{uM, uI, uHost} j site rim phase wave
                  keyOwner keyCenter keyScale stage par ord wPos
                  floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key)
              (hLU2 : P₁_hi.loss ≤ ((bookOf K₂f).2 0).loss)
              (hLV2 : P_V2_hi.loss ≤ ((bookOf K₂f).2 1).loss)
              (hLZ2 : P_Z2_hi.loss ≤ ((bookOf K₂f).2 2).loss)
              (meshFine : Pos) (hFineEq : (meshFine : ℝ) = Real.sqrt (site.amplitude ^ (e + 2 * par.β)))
              (hUatt_fine : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) U o
                  (twoBandStageAReqOrder.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
                  (twoBandStageAReqMoment.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
                  meshFine P₁_hi (par.β + par.η) 0 keyOwner keyCenter keyScale key C_U z)
              (hVatt_fine : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) (appendMixedWeight Y_w P) o
                  (twoBandStageAReqOrder.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
                  (twoBandStageAReqMoment.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
                  meshFine P_V2_hi (par.β + par.η) 1 keyOwner keyCenter keyScale key (max C_Y C_P0) z)
              (hZatt_fine : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) (appendMixedWeight Z_w R_w) o
                  (twoBandStageAReqOrder.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
                  (twoBandStageAReqMoment.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
                  meshFine P_Z2_hi (par.β + par.η) 2 keyOwner keyCenter keyScale key (max C_Z C_R) z)
              (hUatt_coarse : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) U o
                  (twoBandStageAReqOrder.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
                  (twoBandStageAReqMoment.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
                  coarse P₁_hi (par.β + par.η) 0 keyOwner keyCenter keyScale key C_U z)
              (hYatt_coarse : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) Y_w o
                  (twoBandStageAReqOrder.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
                  (twoBandStageAReqMoment.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
                  coarse P_V2_hi (par.β + par.η) 1 keyOwner keyCenter keyScale key (max C_Y C_P0) z)
              (hZatt_coarse : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
                LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) Z_w o
                  (twoBandStageAReqOrder.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
                  (twoBandStageAReqMoment.{uM, uHost} n stage M S₀ par floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
                  coarse P_Z2_hi (par.β + par.η) 2 keyOwner keyCenter keyScale key (max C_Z C_R) z),
              let win₀ : Cut → Set M := fun c ↦
                { y : M | y ∈ (site.chart (G.origin c)).source ∧
                  site.chart (G.origin c) y ∈ closedBall (nativeGridCenter (origin (G.origin c)) coarse (cellIdx c))
                    ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) }
              Nonempty (EnlargedDrivenStage site phase wave stage m₀ G win₀)) := by
  intro cmp A_cmp R_harm L_cnt par m₀ depthG cost₁ R0 R1 R2
  have hA1 : 1 ≤ A_cmp := cmp.choose_spec.2.choose_spec.1
  have hLadder := twoBandRadiusLadder_spec n hA1
  have hGe1 := twoBandSuppCoeff_ge_one n A_cmp
  have hMono := twoBandSuppCoeff_mono n hA1
  have hCY0 : 0 ≤ max 1 (2 * max C_U (max 0 0)) := zero_le_one.trans (le_max_left _ _)
  have hCZ0 : 0 ≤ max 1 (2 * max C_U (max (max 1 (2 * max C_U (max 0 0))) 0)) := zero_le_one.trans (le_max_left _ _)
  -- Verify `twoTierBaseCost` loss profile for `twoBandStageAPar_eq_twoTierSampling`
  have hC1Loss : cost₁.primaryCount.loss = L_cnt := rfl
  have hP1CostLoss : cost₁.primary.loss = L_cnt + ((quarticFeedbackOrder m₀ depthG : ℕ) : ℝ≥0) := rfl
  have hM0CostLoss : (cost₁.mean 0).loss = 0 := rfl
  have hM1CostLoss : (cost₁.mean 1).loss = ((8 * (quarticFeedbackBase m₀ depthG 0 + 3) : ℕ) : ℝ≥0) := rfl
  -- Stage 0 (`i = 0`)
  obtain ⟨K_slow_0, entryCap_0, hS0⟩ :=
    exists_weighted_stage_solves_of_keyWitness.{uM, uI, uHost, uCut} (q := q) j dual basis atlas win
      stage m₀ 0 par (2 * Real.sqrt (n : ℝ)) R0 hGe1.1 A_cmp hA1 hLadder.1.1 hLadder.1.2
      (hMono.1.trans (by linarith only [hGe1.1])) grade_hi_0 P_Y hgr0
      floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left
      hfloor hcap_ang hB0 hI0 hβ0 hcG hG₀ hBg0 hBc0 hBl0 P₁_hi P₁_hi P₁_hi hCU hCU hCU
  let fixed₀_hi := prestateHarmonicFixedOfOrder grade_hi_0 freq K_slow_0
  let P_Y_hi_cost1 := attenuatedStage0RatePre (q := q) j dual basis atlas win stage m₀ rawRates
    cost₁ R_harm N_Y fixed₀_hi meanRate₀_hi P₁_hi
  -- Stage 1 (`i = 1`, using book-invariant `P_Y_hi_cost1`!)
  obtain ⟨K_slow_1, entryCap_1, hS1⟩ :=
    exists_weighted_stage_solves_of_keyWitness.{uM, uI, uHost, uCut} (q := q) j dual basis atlas win
      stage m₀ 1 par (8 * R0) R1 hGe1.2.1 A_cmp hA1 hLadder.2.1.1 hLadder.2.1.2
      (hMono.2.2.1.trans (by linarith only [hGe1.2.1])) grade_hi_1 P_Z hgr1
      floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left
      hfloor hcap_ang hB0 hI0 hβ0 hcG hG₀ hBg0 hBc0 hBl0 P₁_hi P_Y_hi_cost1 P₁_hi hCU hCY0 hCU
  let fixed₁_hi := prestateHarmonicFixedOfOrder grade_hi_1 freq K_slow_1
  let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
  let pricesOf := fun K : NativeGridSeedCosts =>
    K.physicalAtlasPrices atlas win.window win.closed win.inside stage m₀
  let bookOf := fun K : NativeGridSeedCosts =>
    prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j dual basis m₀ depthG
      ratesₛ (pricesOf K) (nativeGridCountRate «ι» n)
  let cellCount₀ := enlargedHistoryCellRate «ι» n R_harm (pricesOf cost₁).primaryCount
  let src₀ := ((bookOf cost₁).1 0).positiveRate
  let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthG 0) fixed₀_hi twoBandDrivenGrowth
  let extra₀ := (pricesOf cost₁).chart 0 * (cellCount₀.times rate₀).coefficient
  let middle₁ := historyFineReturnBook cost₁ 0 extra₀
  let cellCount₁ := enlargedHistoryCellRate «ι» n R_harm (pricesOf middle₁).primaryCount
  let src₁ := ((bookOf middle₁).1 1).positiveRate
  let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthG 1) fixed₁_hi twoBandDrivenGrowth
  let extra₁ := (pricesOf middle₁).chart 1 * (cellCount₁.times rate₁).coefficient
  let K₁p := twoTierCost₁Padded (q := q) j dual basis atlas win stage m₀ rawRates cost₁ extra₀ extra₁ C_P
  let mid₁p := twoTierMiddle₁Padded (q := q) j dual basis atlas win stage m₀ rawRates cost₁ extra₀ extra₁ C_P
  let K₂ := twoTierCost₂ (q := q) j dual basis atlas win stage m₀ rawRates cost₁ extra₀ extra₁ C_P
  let K₂f := twoTierCost₂Final (q := q) j dual basis atlas win stage m₀ rawRates cost₁ extra₀ extra₁ C_P
  let L_A := twoTierTightLoss (q := q) j dual basis atlas win stage m₀ rawRates cost₁
  let P_Y_hi := attenuatedStage0RatePre (q := q) j dual basis atlas win stage m₀ rawRates
    K₁p R_harm N_Y fixed₀_hi meanRate₀_hi P₁_hi
  let P_Z_hi := attenuatedStage1RatePre (q := q) j dual basis atlas win stage m₀ rawRates
    middle₁ mid₁p R_harm N_Z fixed₁_hi P₁_hi P_Y_hi
  let P_P_hi := P_P0_hi.times ⟨1, L_A⟩
  let P_R_hi := attenuatedCrossRatePre (q := q) j dual basis atlas win stage m₀ rawRates K₂ L₂_2 P₁_hi P_P_hi
  let P_V2_hi := P_Y_hi.plus P_P_hi
  let P_Z2_hi := P_Z_hi.plus P_R_hi
  let C_Y := max 1 (2 * max C_U (max 0 0))
  let C_Z := max 1 (2 * max C_U (max C_Y 0))
  let C_R := max 1 (2 * max C_U (max C_P0 0))
  -- Stage 2 (`i = 2`, two-band left-sector-orthogonal)
  obtain ⟨K_slow_2, entryCap_2, hS2⟩ :=
    exists_weighted_stage2_twoBand_solves_of_keyWitness.{uM, uI, uHost, uCut} (q := q) j dual basis atlas win
      stage m₀ par (8 * R1) R2 hGe1.2.2 A_cmp hA1 hLadder.2.2.1 hLadder.2.2.2
      (hMono.2.2.2.2.trans (by linarith only [hGe1.2.2])) grade_hi_2 0 hgr2
      floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left
      hfloor hcap_ang hB0 hI0 hβ0 hcG hG₀ hBg0 hBc0 hBl0
      P₁_hi P_V2_hi P_Z2_hi hCU (le_max_of_le_left (c := C_P0) hCY0) (le_max_of_le_left (c := C_R) hCZ0)
  have hSame := twoTier_same_sampling_eq (q := q) j dual basis atlas win stage m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hSampPar : twoTierSampling (q := q) j dual basis atlas win stage m₀ rawRates cost₁ extra₀ extra₁ C_P = par :=
    twoBandStageAPar_eq_twoTierSampling q j dual basis atlas win stage dv c_exp rawRates cost₁ extra₀ extra₁ C_P
      hC1Loss hP1CostLoss hM0CostLoss hM1CostLoss
  obtain ⟨C_err_0, cap0, _, _, hRun0⟩ := hS0 rawRates K₁p (hSame.1.trans hSampPar)
  obtain ⟨C_err_1, cap1, _, _, hRun1⟩ := hS1 rawRates mid₁p (hSame.2.1.trans hSampPar)
  obtain ⟨C_err_2, cap2, _, _, hRun2⟩ := hS2 rawRates K₂f (hSame.2.2.2.2.trans hSampPar)
  obtain ⟨_, _, hCmpAll, capComb, hCombLt1, hCombLeAtten, hCombSpec⟩ :=
    exists_twoBand_stage_combined_cap (q := q) j dual basis atlas win stage dv c_exp rawRates kernels
      C_prim C_cnt C_mean0 C_P C_M E₀ fixed₀_hi fixed₁_hi fraction fee hfee
      J₂ N_Y N_Z L₂_2 P₁_hi P_Y_hi P_Z_hi C_nat0 C_err0 C_nat1 C_err1
  let masterVal : ℝ := min (capComb : ℝ) (min (cap0 : ℝ) (min (cap1 : ℝ) (cap2 : ℝ)))
  have hMasterPos : 0 < masterVal :=
    lt_min capComb.property (lt_min cap0.property (lt_min cap1.property cap2.property))
  have hP1LossK1p : P₁_hi.loss ≤ ((bookOf K₁p).2 0).loss := hP1Loss
  have hP1LossMid1p : P₁_hi.loss ≤ ((bookOf mid₁p).2 0).loss := hP1Loss
  refine ⟨K_slow_0, K_slow_1, K_slow_2, ⟨masterVal, hMasterPos⟩,
    (min_le_left _ _).trans_lt hCombLt1, (min_le_left _ _).trans hCombLeAtten, ?_⟩
  intro site hatlas hwin hexp16 hamp
  have hComb := hCombSpec site.amplitude (site.scale : ℝ) site.positive
    (hamp.trans (min_le_left _ _)) site.scale.property site.smallScale
  have hCon := stageC_site_congr (q := q) j dual basis stage m₀ rawRates cmp.choose A_cmp
    ⟨site.window, site.closed, site.inside⟩ win hatlas hwin
  have hCmpSite : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩
      cmp.choose A_cmp := hCon.1 hCmpAll
  have hA0 := hRun0 site hatlas hwin hexp16 (hamp.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hA1Run := hRun1 site hatlas hwin hexp16 (hamp.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hA2Run := hRun2 site hatlas hwin hexp16 (hamp.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hParSiteEq (K : NativeGridSeedCosts)
      (hK : pricedGridParameters (κ := Reg) (q := q) j dual basis atlas win stage m₀ rawRates K = par) :
      pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ stage m₀ rawRates K = par :=
    (hCon.2 K).1.trans hK
  have hPricesSiteEq (K : NativeGridSeedCosts) :
      K.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m₀ = pricesOf K :=
    (hCon.2 K).2
  have hScalePowNN : 0 ≤ (site.scale : ℝ) * (Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β)) := by
    have hsp := site.scale.property
    have hsq := Real.sqrt_nonneg (site.amplitude ^ blockExponent stage)
    have hrp := Real.rpow_nonneg site.positive.le (-par.β)
    positivity
  have hPowNN : 0 ≤ Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg site.positive.le _)
  have hR0leR1 : R0 ≤ R1 := hMono.2.1.trans hMono.2.2.1
  have hR1leR2 : R1 ≤ R2 := hMono.2.2.2.1.trans hMono.2.2.2.2
  have hR0leR2 : R0 ≤ R2 := hR0leR1.trans hR1leR2
  have h2sqLe8R1 : 2 * Real.sqrt (n : ℝ) ≤ 8 * R1 := hMono.1.trans (hR0leR1.trans hMono.2.2.2.1)
  refine ⟨hComb, ?_, ?_, ?_⟩
  · -- Stage 0 (`K₁p`)
    intro Cut _ _ rim phase wave U G cover rooms origin cellIdx uniqueCell sourceBody hmask hcarry
      hObsWin charged lossBound wPos scaleW keyOwner keyCenter keyScale ord hord hNle hWaveBand0
      hPalHit hKeyWit hUatt
    have hParK1p : pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ stage m₀ rawRates K₁p = par :=
      hParSiteEq K₁p (hSame.1.trans hSampPar)
    have hOut0 : 8 * R0 * Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β) ≤ (wPos : ℝ) / 2 := by
      rw [scaleW]
      calc
        8 * R0 * Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β)
            = (8 * R0) * (Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β)) := by ring
        _ ≤ (8 * R2) * (Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hR0leR2]) hPowNN
        _ = 8 * R2 * Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β) := by ring
        _ ≤ _ := hComb.1.1.2.2
    have hCollar0 : (site.scale : ℝ) * ((2 * Real.sqrt (n : ℝ) + 8 * R0) *
        Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β)) ≤ cmp.choose := by
      calc
        (site.scale : ℝ) * ((2 * Real.sqrt (n : ℝ) + 8 * R0) *
            Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β))
            = (2 * Real.sqrt (n : ℝ) + 8 * R0) *
                ((site.scale : ℝ) * (Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β))) := by ring
        _ ≤ (8 * R1 + 8 * R2) *
                ((site.scale : ℝ) * (Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β))) :=
            mul_le_mul_of_nonneg_right (by linarith only [h2sqLe8R1, hR0leR2]) hScalePowNN
        _ = (site.scale : ℝ) * ((8 * R1 + 8 * R2) *
              Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β)) := by ring
        _ ≤ cmp.choose := hComb.1.1.2.1
    have hS0Out := hA0.2 rim phase wave G origin cellIdx hmask hCmpSite hcarry hObsWin wPos scaleW
      hOut0 hComb.1.1.1 hCollar0 keyOwner keyCenter keyScale hord hPalHit hKeyWit
      hP1LossK1p (fun h => by omega) (fun h => by omega) hUatt (fun h => by omega) (fun h => by omega)
    have hRes := enlargedBand0AttenuatedStage_of_solves (q := q) (t := 0) j dual basis site phase wave
      G stage m₀ rawRates K₁p cover rooms origin cellIdx uniqueCell sourceBody charged
      (by dsimp only; rw [hParK1p]; exact lossBound) R0 R_harm keyOwner keyCenter keyScale P_Y N_Y grade_hi_0 hgr0 hNle
      freq K_slow_0 C_err_0 _
      (by dsimp only; rw [hPricesSiteEq K₁p]; exact hA0.1.1)
      (by dsimp only; rw [hParK1p, hPricesSiteEq K₁p]; exact hA0.1.2)
      (by
        dsimp only
        intro b hb
        have hbS := hS0Out b hb
        dsimp only [HasWeightedKeySolve] at hbS
        obtain ⟨S, hOwn, hCtr, hScl, _, hRm⟩ := hbS
        exact ⟨S, hOwn, hCtr, hScl, hWaveBand0 S.key, by rw [hParK1p]; exact hRm⟩)
    simpa only [hParK1p] using hRes
  · -- Stage 1 (`mid₁p`)
    intro Cut _ _ rim phase wave U Y G cover rooms origin cellIdx uniqueCell sourceBody hmask hcarry
      hObsWin charged lossBound wPos scaleW keyOwner keyCenter keyScale ord hord hNle hWaveBand0
      hPalHit hKeyWit hLV hUatt hYatt
    have hParMid : pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ stage m₀ rawRates mid₁p = par :=
      hParSiteEq mid₁p (hSame.2.1.trans hSampPar)
    have hOut1 : 8 * R1 * Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β) ≤ (wPos : ℝ) / 2 := by
      rw [scaleW]
      calc
        8 * R1 * Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β)
            = (8 * R1) * (Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β)) := by ring
        _ ≤ (8 * R2) * (Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hR1leR2]) hPowNN
        _ = 8 * R2 * Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β) := by ring
        _ ≤ _ := hComb.1.1.2.2
    have hCollar1 : (site.scale : ℝ) * ((8 * R0 + 8 * R1) *
        Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β)) ≤ cmp.choose := by
      calc
        (site.scale : ℝ) * ((8 * R0 + 8 * R1) *
            Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β))
            = (8 * R0 + 8 * R1) *
                ((site.scale : ℝ) * (Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β))) := by ring
        _ ≤ (8 * R1 + 8 * R2) *
                ((site.scale : ℝ) * (Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β))) :=
            mul_le_mul_of_nonneg_right (by linarith only [hR0leR1, hR1leR2]) hScalePowNN
        _ = (site.scale : ℝ) * ((8 * R1 + 8 * R2) *
              Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β)) := by ring
        _ ≤ cmp.choose := hComb.1.1.2.1
    have hPYEq : P_Y_hi_cost1 = P_Y_hi :=
      (attenuatedStage0RatePre_K1p_eq_cost1 (q := q) j dual basis atlas win stage m₀ rawRates cost₁
        extra₀ extra₁ C_P R_harm N_Y fixed₀_hi meanRate₀_hi P₁_hi).symm
    have hS1Out := hA1Run.2 rim phase wave G origin cellIdx hmask hCmpSite hcarry hObsWin wPos scaleW
      hOut1 hComb.1.1.1 hCollar1 keyOwner keyCenter keyScale hord hPalHit hKeyWit
      hP1LossMid1p (fun _ => by rw [hPYEq]; exact hLV) (fun h => by omega)
      hUatt (fun _ key o z hz => by rw [hPYEq]; exact hYatt key o z hz) (fun h => by omega)
    have hRes := enlargedBand0AttenuatedStage_of_solves (q := q) (t := 1) j dual basis site phase wave
      G stage m₀ rawRates mid₁p cover rooms origin cellIdx uniqueCell sourceBody charged
      (by dsimp only; rw [hParMid]; exact lossBound) R1 R_harm keyOwner keyCenter keyScale P_Z N_Z grade_hi_1 hgr1 hNle
      freq K_slow_1 C_err_1 _
      (by dsimp only; rw [hPricesSiteEq mid₁p]; exact hA1Run.1.1)
      (by dsimp only; rw [hParMid, hPricesSiteEq mid₁p]; exact hA1Run.1.2)
      (by
        dsimp only
        intro b hb
        have hbS := hS1Out b hb
        dsimp only [HasWeightedKeySolve] at hbS
        obtain ⟨S, hOwn, hCtr, hScl, _, hRm⟩ := hbS
        exact ⟨S, hOwn, hCtr, hScl, hWaveBand0 S.key, by rw [hParMid]; exact hRm⟩)
    simpa only [hParMid] using hRes
  · -- Stage 2 (`K₂f`, two-band left-sector-orthogonal)
    intro Cut _ _ rim phase wave U Y_w P Z_w R_w hUord hYord hZord hUleft hYleft hZleft
      hPonly hPsome hPmean hRsome hRmean G cover rooms origin cellIdx uniqueCell sourceBody hmask hcarry
      hObsWin charged lossBound wPos scaleW keyOwner keyCenter keyScale hScaleL hScaleR ord hord
      hPalHit hKeyWit hLU2 hLV2 hLZ2 meshFine hFineEq
      hUatt_fine hVatt_fine hZatt_fine hUatt_coarse hYatt_coarse hZatt_coarse
    have hParK2f : pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ stage m₀ rawRates K₂f = par :=
      hParSiteEq K₂f (hSame.2.2.2.2.trans hSampPar)
    have hOut2 : 8 * R2 * Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β) ≤ (wPos : ℝ) / 2 := by
      rw [scaleW]; exact hComb.1.1.2.2
    have hCollar2 : (site.scale : ℝ) * ((8 * R1 + 8 * R2) *
        Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ (-par.β)) ≤ cmp.choose :=
      hComb.1.1.2.1
    have hS2Out := hA2Run.2 rim phase wave hUord hYord hZord hUleft hYleft hZleft
      hPonly hPsome hPmean hRsome hRmean G origin cellIdx hmask hCmpSite hcarry hObsWin wPos scaleW
      hOut2 hComb.1.1.1 hCollar2 keyOwner keyCenter keyScale hScaleL hScaleR hord hPalHit hKeyWit
      hLU2 hLV2 hLZ2 meshFine hFineEq hUatt_fine hVatt_fine hZatt_fine hUatt_coarse hYatt_coarse hZatt_coarse
    have hRes := enlargedDrivenStage_of_solves (q := q) j dual basis site phase wave
      G stage m₀ rawRates K₂f cover rooms origin cellIdx uniqueCell sourceBody charged
      (by dsimp only; rw [hParK2f]; exact lossBound) R_harm grade_hi_2 0 hgr2 freq K_slow_2 C_err_2 _
      (by dsimp only; rw [hPricesSiteEq K₂f]; exact hA2Run.1.1)
      (by dsimp only; rw [hParK2f, hPricesSiteEq K₂f]; exact hA2Run.1.2)
      hS2Out
    simpa only [hParK2f] using hRes

end ThreeStageAcyclicSetup

#print axioms exists_twoPartition_jointLLL_cap
#print axioms exists_threeStage_weighted_solves_and_caps

end CriticalEmbedding.Feedback.Neon2MainStageCSetup
