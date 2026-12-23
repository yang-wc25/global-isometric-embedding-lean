import CriticalEmbedding.Feedback.Neon2FirstArrayBudget
import CriticalEmbedding.Feedback.Neon2MainStageA
import CriticalEmbedding.Feedback.Neon2MainForwardWave

/-!
# Generic Single-Band Pre-State Transport Setup & Post-State Runner (`Neon2MainBandSetup`)

Module 4B on the unconditional `Neon2UnconditionalMain` critical path. Packages ONE reusable
pre-state price constructor + amplitude cap + post-state executor invoked verbatim for BOTH
Band 0 (`isBand1 = false`) and Band 1 (`isBand1 = true`) at any stage `stage ≥ 0`:

1. **`stageCutoffBump` & `roomEtaBump`**:
   Pure Stage-A compact smooth cutoff `χ` (`R_χ = 2`, `= 1` on `‖y‖ < 1`) and scaled room bump
   `η_room center w` (`0 ≤ η ≤ 1`, `= 1` on `ball center ((7/2) * w)`, `tsupport ⊆ ball center (4 * w)`,
   `WeightedJetBound (J_max + 1) w univ η B_η`).
2. **`exists_singleBand_transport_caps`**:
   Pure arithmetic helper computing ONE positive amplitude ceiling `bandCap < 1` simultaneously
   discharging EVERY scale, contraction, positivity, cutoff-reach, cutoff-annihilation, tail-envelope,
   quadrature/Neumann error, movement, absorption, cokernel/projection-closeness, and cone-oscillation
   inequality for `isBand1 : Bool`.
3. **`exists_singleBand_transport_pack`**:
   Aggregates ALL Stage-A/B/C transport prices (`smallMaterialBump_partition_and_guard_prices`,
   `exists_uniform_window_tensorSection_overlap_weightedJetBound`,
   `exists_room_kernelPart_graph_and_dual_jets`, `exists_room_stressArrays_segment_bound`,
   `normalSynthesisMap_jet_of_normalMeanChart`, `exists_uniform_subBall_quadrature_and_angNorm_prices`,
   `cbk_halfRadius_pullback_slow_jets`, `exists_uniform_angDim_transport_prices`,
   `exists_uniform_room_subBall_mean_prices`, `exists_sqrt_on_floor_price`) + `exists_singleBand_transport_caps`
   and returns `(C_mean_coeff, B_mean_hi, attCoeff, bandCap)` together with the post-state executor
   chaining `band_room_pack_of_uniform_prices` + `run_band_transport_with_elected_rules`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2MainBandSetup

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2StageAParameters
open CriticalEmbedding.Feedback.Neon2MainStageA
open CriticalEmbedding.Feedback.Neon2MainForwardWave
open CriticalEmbedding.Feedback.Neon2MainStageOrders

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Pure Stage-A Compact Cutoff `χ` & Scaled Room Bump `η_room` -/

section BumpHelpers

/-- Standard compact smooth cutoff `χ : E n → ℝ` with `tsupport χ ⊆ closedBall 0 2` and `χ y = 1`
on `‖y‖ < 1`. -/
def stageCutoffBump (n : ℕ) : ContDiffBump (0 : E n) :=
  ⟨1, 2, zero_lt_one, by norm_num⟩

theorem stageCutoffBump_spec (n : ℕ) :
    let χ : E n → ℝ := fun y => stageCutoffBump n y
    HasCompactSupport χ ∧ ContDiff ℝ ∞ χ ∧
    (∀ y : E n, ‖y‖ < 1 → χ y = 1) ∧
    tsupport χ ⊆ closedBall (0 : E n) 2 := by
  intro χ
  refine ⟨(stageCutoffBump n).hasCompactSupport, (stageCutoffBump n).contDiff, fun y hy => ?_, ?_⟩
  · exact (stageCutoffBump n).one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hy.le)
  · rw [tsupport, (stageCutoffBump n).support_eq, closure_ball (0 : E n) (by change (2 : ℝ) ≠ 0; norm_num)]
    exact Set.Subset.rfl

/-- Scaled room bump profile (`rIn = 7 / 2, rOut = 15 / 4`), so `tsupport ⊆ closedBall c ((15/4)*w) ⊆ ball c (4*w)`. -/
def roomEtaBump (n : ℕ) : ContDiffBump (0 : E n) :=
  ⟨7 / 2, 15 / 4, by norm_num, by norm_num⟩

/-- Pure Stage-A `WeightedJetBound J w univ` price for the scaled room bump `η_room c w`. -/
theorem exists_roomEtaBump_price (n J : ℕ) :
    ∃ B_η : ℝ, 0 ≤ B_η ∧
      ∀ (c : E n) (w : Pos),
        let η : E n → ℝ := fun z => roomEtaBump n ((w : ℝ)⁻¹ • (z - c))
        ContDiff ℝ ∞ η ∧ (∀ x, 0 ≤ η x) ∧ (∀ x, η x ≤ 1) ∧
        (∀ x ∈ ball c ((7 / 2 : ℝ) * (w : ℝ)), η x = 1) ∧
        tsupport η ⊆ ball c (4 * (w : ℝ)) ∧
        WeightedJetBound J w univ η B_η := by
  classical
  have hBd (k : Fin (J + 1)) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ u : E n, ‖iteratedFDeriv ℝ k.val (roomEtaBump n : E n → ℝ) u‖ ≤ B := by
    let f := iteratedFDeriv ℝ k.val (roomEtaBump n : E n → ℝ)
    have hC : Continuous f := ((roomEtaBump n).contDiff : ContDiff ℝ ∞ _).continuous_iteratedFDeriv (by simp)
    have hK : HasCompactSupport f := (roomEtaBump n).hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) k.val
    obtain ⟨B, hB⟩ := (hK.isCompact_range hC).bddAbove_image continuous_norm.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun u => (hB ⟨f u, ⟨u, rfl⟩, rfl⟩).trans (le_max_left _ _)⟩
  choose bnd hBnd0 hPaid using hBd
  let B_η : ℝ := (∑ k : Fin (J + 1), bnd k) + 1
  have hBpos : 0 < B_η := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ => hBnd0 k) zero_lt_one
  refine ⟨B_η, hBpos.le, ?_⟩
  intro c w η
  have hSm : ContDiff ℝ ∞ η :=
    (roomEtaBump n).contDiff.comp ((contDiff_id.sub contDiff_const).const_smul (w : ℝ)⁻¹)
  have h0 (x : E n) : 0 ≤ η x := (roomEtaBump n).nonneg
  have h1 (x : E n) : η x ≤ 1 := (roomEtaBump n).le_one
  have hOne (x : E n) (hx : x ∈ ball c ((7 / 2 : ℝ) * (w : ℝ))) : η x = 1 := by
    apply (roomEtaBump n).one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos w.property,
      ← div_eq_inv_mul, div_le_iff₀ w.property]
    exact (mem_ball.mp hx).le.trans_eq (by rw [dist_eq_norm])
  have hSupp : tsupport η ⊆ ball c (4 * (w : ℝ)) := by
    have hSub : Function.support η ⊆ ball c ((15 / 4 : ℝ) * (w : ℝ)) := by
      intro x hx
      change (w : ℝ)⁻¹ • (x - c) ∈ Function.support (roomEtaBump n) at hx
      rw [(roomEtaBump n).support_eq, mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos w.property, ← div_eq_inv_mul, div_lt_iff₀ w.property] at hx
      simpa only [mem_ball, dist_eq_norm] using hx
    exact (closure_minimal (hSub.trans ball_subset_closedBall) isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith only [w.property]))
  have hJet : WeightedJetBound J w univ η B_η := by
    refine ⟨hBpos.le, fun k hk z _ => ?_⟩
    let u : E n := (w : ℝ)⁻¹ • (z - c)
    have hResc : (fun t : E n => η (z + (w : ℝ) • t)) = fun t => roomEtaBump n (u + t) := by
      funext t
      apply congrArg (roomEtaBump n : E n → ℝ)
      change (w : ℝ)⁻¹ • (z + (w : ℝ) • t - c) = u + t
      rw [show z + (w : ℝ) • t - c = (z - c) + (w : ℝ) • t by abel,
        smul_add, smul_smul, inv_mul_cancel₀ w.property.ne', one_smul]
    have hTr : ‖iteratedFDeriv ℝ k (fun t : E n => roomEtaBump n (u + t)) 0‖ =
        ‖iteratedFDeriv ℝ k (roomEtaBump n : E n → ℝ) u‖ := by
      simpa only [one_smul, one_pow, one_mul] using
        norm_material_dilated_jet (roomEtaBump n : E n → ℝ) u ⟨1, one_pos⟩ k
    rw [← norm_material_dilated_jet η z w k, hResc, hTr]
    let idx : Fin (J + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    exact (hPaid idx u).trans
      ((Finset.single_le_sum (fun l _ => hBnd0 l) (Finset.mem_univ idx)).trans (by dsimp only [B_η]; linarith))
  exact ⟨hSm, h0, h1, hOne, hSupp, hJet⟩

/-- Convex ball mean-value displacement bound from `WeightedJetBound` at order `1`. -/
lemma norm_sub_le_of_weightedJet1 {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set (E n)} (hConv : Convex ℝ O) (opO : IsOpen O) {w : Pos} {f : E n → F} {B : ℝ}
    (hSm : ContDiffOn ℝ ∞ f O) (hJet : WeightedJetBound 1 w O f B)
    {x y : E n} (hx : x ∈ O) (hy : y ∈ O) :
    ‖f y - f x‖ ≤ (B / (w : ℝ)) * ‖y - x‖ := by
  have hDiff : ∀ z ∈ O, DifferentiableWithinAt ℝ f O z := fun z hz =>
    (hSm.contDiffAt (opO.mem_nhds hz)).differentiableAt (by simp) |>.differentiableWithinAt
  have hFder : ∀ z ∈ O, ‖fderivWithin ℝ f O z‖ ≤ B / (w : ℝ) := fun z hz => by
    rw [fderivWithin_of_isOpen opO hz, le_div_iff₀' w.property]
    simpa only [pow_one, norm_iteratedFDeriv_one] using hJet.2 1 le_rfl z hz
  exact hConv.norm_image_sub_le_of_norm_fderivWithin_le hDiff hFder hx hy

end BumpHelpers

/-! ## Section 2: Pure Pre-State Single-Band Arithmetic Absorption Caps -/

section SingleBandCaps

private lemma rpow_pos_pow_eq {h a : ℝ} (hh : 0 < h) (k : ℕ) :
    (h ^ a) ^ k = h ^ ((k : ℝ) * a) := by
  rw [← Real.rpow_mul_natCast hh.le]; congr 1; ring

private lemma sqrt_rpow_eq {h a : ℝ} (hh : 0 < h) :
    Real.sqrt (h ^ a) = h ^ (a / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]; congr 1; ring

/-- **Pure Pre-State Single-Band Amplitude Cap (`exists_singleBand_transport_caps`)**:
Computes ONE positive ceiling `bandCap < 1` simultaneously discharging ALL scale, closeness,
contraction, positivity, cutoff, tail-envelope, quadrature, Neumann-error, movement, and absorption
inequalities for EITHER Band 0 (`isBand1 = false`) OR Band 1 (`isBand1 = true`)! -/
theorem exists_singleBand_transport_caps
    (isBand1 : Bool) (n stage dv D_max : ℕ) (hn1 : 1 ≤ n) (c_exp : Pos)
    (sheetsCap overlap K J_obs J_neu S_ord Q_ord P_quad N_quad N_cut : ℕ)
    (hK : 1 ≤ K) (hNquad : (2 : ℝ) < (N_quad : ℝ) * (twoBandStageAPar n stage dv c_exp).β)
    (hKneu : (2 : ℝ) < (K : ℝ) * ((twoBandStageAPar n stage dv c_exp).β / 2))
    (hPquad : P_quad = twoBandStageASubBallDegree n stage dv D_max c_exp)
    (hSexp :
      let par := twoBandStageAPar n stage dv c_exp
      let e := blockExponent stage
      if isBand1 then (2 : ℝ) < (S_ord : ℝ) * (par.β / 2)
      else (2 : ℝ) < (S_ord : ℝ) * (e / 640 - par.β / 2))
    (hCutExp :
      let par := twoBandStageAPar n stage dv c_exp
      let e := blockExponent stage
      if isBand1 then N_cut = 2 * S_ord
      else (S_ord : ℝ) * (e / 640) < (N_cut : ℝ) * (par.β / 2))
    (hQexp :
      let par := twoBandStageAPar n stage dv c_exp
      let e := blockExponent stage
      if isBand1 then (3 : ℝ) < ((Q_ord + 1 : ℕ) : ℝ) * par.β - ((S_ord + n : ℕ) : ℝ) * (par.β / 2)
      else (3 : ℝ) < ((Q_ord + 1 : ℕ) : ℝ) * (e / 640) - ((S_ord + n : ℕ) : ℝ) * (par.β / 2))
    (r c_sub_min c_gap_min C_ratio M_ang M_mass M₀_raw γ_cone C_osc
      B_row I_row M_P M_ll c_intr B_p B_g C_gram C_wt C_tr C_ov C_scale B_demand
      C_hist R_pad P_prof_B C_env_obs M_ξ A_quad E_quad M_room C_sqrt
      P_tr_val Q_str_val B_tot_mean countRate_val : ℝ)
    (hr : 0 < r) (hcSub : 0 < c_sub_min) (hcSubHalf : c_sub_min ≤ 1 / 2) (hcGap : 0 < c_gap_min)
    (hCrat : 1 ≤ C_ratio) (hMmass : 1 ≤ M_mass) (hγ : 0 < γ_cone) (hcIntr : 0 < c_intr)
    (hBp : 0 ≤ B_p) (hBg : 0 ≤ B_g) (hCgram : 0 ≤ C_gram) (hCwt : 0 ≤ C_wt) (hCtr : 0 ≤ C_tr)
    (hCov : 0 ≤ C_ov) (hCscale : 0 ≤ C_scale) (hBdem : 0 ≤ B_demand) (hChist : 1 ≤ C_hist)
    (hRpad : 0 < R_pad) (hPprof : 0 < P_prof_B) (hCenvO : 0 ≤ C_env_obs) (hMξ : 0 ≤ M_ξ)
    (hAq : 0 ≤ A_quad) (hEq : 0 ≤ E_quad) (hMroom : 0 ≤ M_room) (hCsqrt : 0 ≤ C_sqrt)
    (hBrow : 0 ≤ B_row) (hIrow : 0 ≤ I_row) (hMP : 0 ≤ M_P) (hMll : 0 ≤ M_ll)
    (hCosc : 0 ≤ C_osc) (hM0 : 0 ≤ M₀_raw) (hBtot : 0 ≤ B_tot_mean)
    (jNorm : ℝ) (hjNorm : 0 ≤ jNorm) (m_grade : ℕ) :
    let par := twoBandStageAPar n stage dv c_exp
    let e := blockExponent stage
    let β := par.β
    let ε_cok : ℝ := min (1 / 8 : ℝ) (Real.sqrt (c_intr / (288 * (M_ll ^ 2 + 1))))
    0 < ε_cok ∧ ε_cok ≤ 1 / 8 ∧ 288 * (M_ll ^ 2 + 1) * ε_cok ^ 2 ≤ c_intr ∧
    ∃ bandCap : Pos, (bandCap : ℝ) < 1 ∧
      ∀ (h : ℝ) (hh : 0 < h), h ≤ (bandCap : ℝ) →
        let t : ℝ := (1 + 32 : ℝ) * h ^ (e / 2 - e / 640)
        let t_big : ℝ := (1 + 32 : ℝ) * h ^ (e / 2 - e / 512)
        let w_val : ℝ := if isBand1 then Real.sqrt (h ^ e) else 33 * h ^ (e / 2 - e / 640) / 128
        let d_val : ℝ := if isBand1 then Real.sqrt (h ^ (e + 2 * β)) else Real.sqrt (h ^ e)
        let step_val : ℝ := d_val * h ^ β
        let w_big_val : ℝ := 2 * t_big
        let a_scale : ℝ := (r / 2) * h ^ (β / 2)
        let gap : ℝ := c_gap_min * a_scale
        let ρ_sub : ℝ := (c_sub_min / 2) * h ^ (β / (4 * ((D_max : ℝ) + 1)))
        let δ_site : ℝ := h ^ (e + 2 * β)
        let ν : ℝ := β / 2
        let J_max := J_neu + K + 1
        let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * jNorm
        let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
        let C_R := (overlap : ℝ) * C_ov * C_room
        let θ_eff := d_val / w_val + (d_val / w_val) * (1 + gap⁻¹) + h ^ ((1 : ℕ) * ν)
        let B_base := C_scale * C_wt
        let B₀ := B_demand + C_R * θ_eff * B_base
        let q_n := C_R * C_S * θ_eff
        let M_mag : ℝ := (2 : ℝ) ^ (J_neu + 1) * B_g * C_sqrt
        let E_diff_h : ℝ := C_env_obs * (C_hist * (1 + gap⁻¹) ^ S_ord) * (d_val / w_val) ^ (Q_ord + 1)
        let err_diff : ℝ := (sheetsCap : ℝ) * (2 * (2 : ℝ) + 3) ^ n * ((h ^ ν)⁻¹) ^ n * M_mag ^ 2 *
          ((n : ℝ) ^ 2 * ((2 : ℝ) ^ J_obs * (1 + M_ξ) ^ 2 * (2 * P_prof_B + E_diff_h) * E_diff_h))
        let err_quad : ℝ := (sheetsCap : ℝ) * (A_quad * M_room * ρ_sub ^ (P_quad + 1) + E_quad * M_room * (step_val / d_val) ^ N_quad)
        -- 1. Basic scale ordering
        (w_val ≤ 1 ∧ d_val ≤ w_val ∧ step_val ≤ d_val ∧ d_val ≤ 1 ∧ w_val ≤ w_big_val ∧
         w_big_val ≤ 1 ∧ w_val ≤ 2 * t ∧ δ_site ≤ d_val ^ 2 ∧ δ_site ≤ w_val ∧ δ_site ≤ d_val ∧
         Real.sqrt δ_site ≤ w_val ∧ δ_site ≤ 1 ∧ Real.sqrt (h ^ e) ≤ w_val ∧
         w_val⁻¹ ≤ δ_site ^ (-3 / 2 : ℝ) ∧ gap ≤ 1 ∧ 8 * w_val ≤ t ∧ 8 * w_val ≤ w_big_val) ∧
        -- 2. Room closeness, ratio-gap, cone-oscillation & cutoff bounds
        (3 * C_osc * a_scale ≤ 1 ∧
         M₀_raw * (3 * C_osc * a_scale) ≤ γ_cone / (4 * M_mass) ∧
         w_val / w_big_val ≤ C_ratio * gap ∧
         (d_val / w_val) * (1 + gap⁻¹) ≤ 1 ∧
         (B_row / w_big_val) * (8 * w_val) * I_row ≤ ε_cok ∧
         (M_P / w_big_val) * (16 * w_val) * (2 * M_P + 1) ≤ 1 / 2 ∧
         (2 : ℝ) * (d_val / h ^ ν) ≤ 2 * Real.sqrt (n : ℝ) * d_val * h ^ (-β) ∧
         (h ^ ν) ^ N_cut ≤ (d_val / w_val) ^ S_ord ∧
         (2 : ℝ) * (d_val / h ^ ν) ≤ (1 / 2 : ℝ) * w_val ∧
         (d_val / h ^ ν) * R_pad ≤ (9 / 2 : ℝ) * w_val ∧
         (C_hist * (1 + gap⁻¹) ^ S_ord) * (d_val / w_val) ^ (Q_ord + 1) ≤ 1 ∧
         d_val ^ 2 * (d_val / (w_val / (1 + gap⁻¹))) ^ S_ord ≤ h ^ (2 : ℝ)) ∧
        -- 3. Neumann contraction, positivity, B_σ, error, movement & absorption bounds
        (C_R * θ_eff ≤ 1 ∧
         C_R * C_S * θ_eff ≤ 1 / 2 ∧
         C_R * C_S * θ_eff * (B_base + 2 * C_S * (B_demand + C_R * θ_eff * B_base)) ≤ 1 / 2 ∧
         h * (((quarticFeedbackBase m_grade (nativeGridFeedbackDepth n stage) 0 + 3 : ℕ) : ℝ) * B_tot_mean * w_val⁻¹) ≤
           (3 : ℝ) * (h ^ ((1 : ℝ) - 1 / 40) * δ_site ^ (-3 / 2 : ℝ)) ∧
         h * (((quarticFeedbackBase m_grade (nativeGridFeedbackDepth n stage) 0 + 3 : ℕ) : ℝ) * B_tot_mean * w_val⁻¹) ≤
           (1 : ℝ) * (h ^ ((1 : ℝ) - (0 : ℝ)) * δ_site ^ (-3 / 2 : ℝ)) ∧
         h * ((overlap : ℝ) * (C_ov * (err_quad + err_diff)) + q_n ^ K * B₀) ≤ (3 : ℝ) * h ^ (2 + 1 / 8 : ℝ) ∧
         (countRate_val * M_mag * P_tr_val) * h ^ (1 / 100 : ℝ) ≤ 1 ∧
         (countRate_val * M_mag * Q_str_val) * h ^ (1 / 4 : ℝ) ≤ 1) := by
  intro par e β ε_cok
  have he : 0 < e := blockExponent_pos stage
  have hβ : 0 < β := par.beta_pos
  have hfw : 2 * β ≤ e / 4096 := par.fine_width
  have hDenPos : 0 < 288 * (M_ll ^ 2 + 1) := by positivity
  have hεPos : 0 < ε_cok := lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos hcIntr hDenPos))
  have hε1 : ε_cok ≤ 1 / 8 := min_le_left _ _
  have hε2 : 288 * (M_ll ^ 2 + 1) * ε_cok ^ 2 ≤ c_intr := by
    have hLe : ε_cok ≤ Real.sqrt (c_intr / (288 * (M_ll ^ 2 + 1))) := min_le_right _ _
    have hSq : ε_cok ^ 2 ≤ c_intr / (288 * (M_ll ^ 2 + 1)) := by
      calc
        ε_cok ^ 2 ≤ (Real.sqrt (c_intr / (288 * (M_ll ^ 2 + 1)))) ^ 2 := pow_le_pow_left₀ hεPos.le hLe 2
        _ = c_intr / (288 * (M_ll ^ 2 + 1)) := Real.sq_sqrt (div_nonneg hcIntr.le hDenPos.le)
    calc
      288 * (M_ll ^ 2 + 1) * ε_cok ^ 2
          ≤ 288 * (M_ll ^ 2 + 1) * (c_intr / (288 * (M_ll ^ 2 + 1))) :=
            mul_le_mul_of_nonneg_left hSq hDenPos.le
      _ = c_intr := mul_div_cancel₀ c_intr hDenPos.ne'
  refine ⟨hεPos, hε1, hε2, ?_⟩
  -- Define band-uniform power exponents and upper envelopes for `w_val`, `d_val / w_val`, `w_val / w_big_val`
  let α_dw : ℝ := if isBand1 then β else e / 640
  let C_dw : ℝ := if isBand1 then 1 else 128 / 33
  let α_wb : ℝ := if isBand1 then e / 512 else e / 2560
  let g_coeff : ℝ := c_gap_min * (r / 2)
  have hgPos : 0 < g_coeff := mul_pos hcGap (half_pos hr)
  have hα_dw : 0 < α_dw := by cases isBand1 <;> simp only [Bool.false_eq_true, ↓reduceIte, α_dw] <;> linarith only [he, hβ]
  have hCdw1 : 1 ≤ C_dw := by cases isBand1 <;> dsimp only [C_dw] <;> norm_num
  have hα_wb : 0 < α_wb := by cases isBand1 <;> simp only [Bool.false_eq_true, ↓reduceIte, α_wb] <;> linarith only [he]
  have hα_dw_sub : 0 < α_dw - β / 2 := by cases isBand1 <;> simp only [Bool.false_eq_true, ↓reduceIte, α_dw] <;> linarith only [he, hβ, hfw]
  have hα_wb_sub : 0 < α_wb - β / 2 := by cases isBand1 <;> simp only [Bool.false_eq_true, ↓reduceIte, α_wb] <;> linarith only [he, hβ, hfw]
  have hα_wb_ge : β / 2 ≤ α_dw - β / 2 := by
    cases isBand1
    · simp only [Bool.false_eq_true, ↓reduceIte, α_dw]; linarith only [he, hβ, hfw]
    · simp only [Bool.false_eq_true, ↓reduceIte, α_dw]; linarith only [hβ]
  -- Useful composite constants
  let J_max := J_neu + K + 1
  let C_S := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * jNorm
  let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
  let C_R := (overlap : ℝ) * C_ov * C_room
  let B_base := C_scale * C_wt
  let M_mag : ℝ := (2 : ℝ) ^ (J_neu + 1) * B_g * C_sqrt
  let C_gap_inv : ℝ := 1 + g_coeff⁻¹
  let C_θ : ℝ := C_dw + C_dw * C_gap_inv + 1
  have hCS0 : 0 ≤ C_S := by dsimp only [C_S]; positivity
  have hCR0 : 0 ≤ C_R := by dsimp only [C_R, C_room]; positivity
  have hBbase0 : 0 ≤ B_base := mul_nonneg hCscale hCwt
  have hMmag0 : 0 ≤ M_mag := by dsimp only [M_mag]; positivity
  have hCgap1 : 1 ≤ C_gap_inv := le_add_of_nonneg_right (inv_nonneg.mpr hgPos.le)
  have hCθ0 : 0 ≤ C_θ := by dsimp only [C_θ]; positivity
  -- Collect a clean finite list of elementary `rpow_absorb_cap_le` ceilings!
  obtain ⟨c1, hc1, h1⟩ := rpow_absorb_cap_le 66 (e / 2 - e / 512) 1 (by linarith only [he]) zero_lt_one
  obtain ⟨c2, hc2, h2⟩ := rpow_absorb_cap_le (128 / 33) (e / 640) 1 (by linarith only [he]) zero_lt_one
  obtain ⟨c3, hc3, h3⟩ := rpow_absorb_cap_le g_coeff (β / 2) 1 (half_pos hβ) zero_lt_one
  obtain ⟨c4, hc4, h4⟩ := rpow_absorb_cap_le (3 * C_osc * (r / 2)) (β / 2) 1 (half_pos hβ) zero_lt_one
  obtain ⟨c5, hc5, h5⟩ := rpow_absorb_cap_le (M₀_raw * (3 * C_osc * (r / 2))) (β / 2) (γ_cone / (4 * M_mass))
    (half_pos hβ) (div_pos hγ (by positivity))
  obtain ⟨c6, hc6, h6⟩ := rpow_absorb_cap_le (g_coeff⁻¹) (α_wb - β / 2) C_ratio hα_wb_sub (by linarith only [hCrat])
  obtain ⟨c7, hc7, h7⟩ := rpow_absorb_cap_le (C_dw * C_gap_inv) (α_dw - β / 2) 1 hα_dw_sub zero_lt_one
  obtain ⟨c8, hc8, h8⟩ := rpow_absorb_cap_le (B_row * I_row * 8) α_wb ε_cok hα_wb hεPos
  obtain ⟨c9, hc9, h9⟩ := rpow_absorb_cap_le (M_P * (2 * M_P + 1) * 16) α_wb (1 / 2) hα_wb (by norm_num)
  obtain ⟨c10, hc10, h10⟩ := rpow_absorb_cap_le (max 2 (max (4 * C_dw) ((2 / 9 : ℝ) * R_pad * C_dw)))
    (min (β / 2) (α_dw - β / 2)) 1 (lt_min (half_pos hβ) hα_dw_sub) zero_lt_one
  have hCutDiffPos : 0 < if isBand1 then (1 : ℝ) else (N_cut : ℝ) * (β / 2) - (S_ord : ℝ) * (e / 640) := by
    cases isBand1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hCutExp ⊢; linarith only [hCutExp]
    · norm_num
  obtain ⟨c11, hc11, h11⟩ := rpow_absorb_cap_le ((C_dw) ^ S_ord)
    (if isBand1 then (1 : ℝ) else (N_cut : ℝ) * (β / 2) - (S_ord : ℝ) * (e / 640)) 1 hCutDiffPos zero_lt_one
  have hTailExp : 0 < ((Q_ord + 1 : ℕ) : ℝ) * α_dw - (S_ord : ℝ) * (β / 2) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    cases isBand1
    · simp only [Bool.false_eq_true, ↓reduceIte, α_dw] at hQexp ⊢; push_cast at hQexp ⊢; nlinarith only [hQexp, hn0, hβ]
    · simp only [Bool.false_eq_true, ↓reduceIte, α_dw] at hQexp ⊢; push_cast at hQexp ⊢; nlinarith only [hQexp, hn0, hβ]
  obtain ⟨c12, hc12, h12⟩ := rpow_absorb_cap_le (C_hist * C_gap_inv ^ S_ord * C_dw ^ (Q_ord + 1))
    (((Q_ord + 1 : ℕ) : ℝ) * α_dw - (S_ord : ℝ) * (β / 2)) 1 hTailExp zero_lt_one
  have hRatioExp : 0 < (S_ord : ℝ) * (α_dw - β / 2) - 2 := by
    cases isBand1 <;> simp only [Bool.false_eq_true, ↓reduceIte, α_dw] at hSexp ⊢ <;> linarith only [hSexp]
  obtain ⟨c13, hc13, h13⟩ := rpow_absorb_cap_le ((C_dw * C_gap_inv) ^ S_ord)
    ((S_ord : ℝ) * (α_dw - β / 2) - 2) 1 hRatioExp zero_lt_one
  -- Contraction & positivity caps (since `θ_eff ≤ C_θ * h^(β/2)`)
  let C_pos_coeff : ℝ := max (C_R * C_θ) (max (2 * C_R * C_S * C_θ)
    (2 * C_R * C_S * C_θ * (B_base + 2 * C_S * (B_demand + B_base))))
  obtain ⟨c14, hc14, h14⟩ := rpow_absorb_cap_le C_pos_coeff (β / 2) 1 (half_pos hβ) zero_lt_one
  -- Movement cap (`h * C_mov * w⁻¹ ≤ h * δ^(-3/2)` since `w⁻¹ / δ^(-3/2) ≤ (128/33) * h^(e + 3*β)`)
  let C_mov : ℝ := ((quarticFeedbackBase m_grade (nativeGridFeedbackDepth n stage) 0 + 3 : ℕ) : ℝ) * B_tot_mean * (128 / 33)
  obtain ⟨c15, hc15, h15⟩ := rpow_absorb_cap_le C_mov (e + 3 * β) 1 (by linarith only [he, hβ]) zero_lt_one
  -- Error caps: 4 terms (`quad_ang`, `quad_sp`, `err_diff`, `q_n^K * B₀`) each `≤ (3/4) * h^(2 + 1/8)`
  have hPquadExp : (9 / 4 : ℝ) ≤ ((P_quad + 1 : ℕ) : ℝ) * (β / (4 * ((D_max : ℝ) + 1))) := by
    rw [hPquad]
    let γ₀ : ℝ := β / (4 * ((D_max : ℝ) + 1))
    have hγ₀ : 0 < γ₀ := div_pos hβ (by positivity)
    have hc : (9 / 4 : ℝ) / γ₀ ≤ (Nat.ceil ((9 / 4 : ℝ) / γ₀) : ℝ) := Nat.le_ceil _
    have hm := mul_le_mul_of_nonneg_right hc hγ₀.le
    rw [div_mul_cancel₀ _ hγ₀.ne'] at hm
    have hGe : (Nat.ceil ((9 / 4 : ℝ) / γ₀) : ℝ) ≤ ((twoBandStageASubBallDegree n stage dv D_max c_exp + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show Nat.ceil ((9 / 4 : ℝ) / γ₀) ≤ Nat.ceil ((9 / 4 : ℝ) / γ₀) + 1 + 1 from (Nat.le_succ _).trans (Nat.le_succ _))
    exact hm.trans (mul_le_mul_of_nonneg_right hGe hγ₀.le)
  have hDiffExp : 0 < (((Q_ord + 1 : ℕ) : ℝ) * α_dw - ((S_ord + n : ℕ) : ℝ) * (β / 2)) - (9 / 8 : ℝ) := by
    cases isBand1 <;> simp only [Bool.false_eq_true, ↓reduceIte, α_dw] at hQexp ⊢ <;> linarith only [hQexp]
  let C_q1 : ℝ := (overlap : ℝ) * C_ov * (sheetsCap : ℝ) * A_quad * M_room
  let C_q2 : ℝ := (overlap : ℝ) * C_ov * (sheetsCap : ℝ) * E_quad * M_room
  let C_df : ℝ := (overlap : ℝ) * C_ov * ((sheetsCap : ℝ) * (2 * (2 : ℝ) + 3) ^ n * M_mag ^ 2 *
    ((n : ℝ) ^ 2 * ((2 : ℝ) ^ J_obs * (1 + M_ξ) ^ 2 * (2 * P_prof_B + C_env_obs) *
      (C_env_obs * C_hist * C_gap_inv ^ S_ord * C_dw ^ (Q_ord + 1)))))
  let C_qn : ℝ := (C_R * C_S * C_θ) ^ K * (B_demand + B_base)
  obtain ⟨c16, hc16, h16⟩ := rpow_absorb_cap_le C_q1 (9 / 8 : ℝ) (3 / 4) (by norm_num) (by norm_num)
  obtain ⟨c17, hc17, h17⟩ := rpow_absorb_cap_le C_q2 ((N_quad : ℝ) * β - 9 / 8) (3 / 4)
    (by linarith only [hNquad]) (by norm_num)
  obtain ⟨c18, hc18, h18⟩ := rpow_absorb_cap_le C_df
    ((((Q_ord + 1 : ℕ) : ℝ) * α_dw - ((S_ord + n : ℕ) : ℝ) * (β / 2)) - (9 / 8 : ℝ)) (3 / 4) hDiffExp (by norm_num)
  obtain ⟨c19, hc19, h19⟩ := rpow_absorb_cap_le C_qn ((K : ℝ) * (β / 2) - 9 / 8) (3 / 4)
    (by linarith only [hKneu]) (by norm_num)
  obtain ⟨c20, hc20, h20⟩ := rpow_absorb_cap_le (countRate_val * M_mag * P_tr_val) (1 / 100 : ℝ) 1 (by norm_num) zero_lt_one
  obtain ⟨c21, hc21, h21⟩ := rpow_absorb_cap_le (countRate_val * M_mag * Q_str_val) (1 / 4 : ℝ) 1 (by norm_num) zero_lt_one
  -- Intersect all 21 positive ceilings
  let mA := min (c1 : ℝ) (min (c2 : ℝ) (min (c3 : ℝ) (min (c4 : ℝ) (min (c5 : ℝ) (min (c6 : ℝ) (c7 : ℝ))))))
  let mB := min (c8 : ℝ) (min (c9 : ℝ) (min (c10 : ℝ) (min (c11 : ℝ) (min (c12 : ℝ) (min (c13 : ℝ) (c14 : ℝ))))))
  let mC := min (c15 : ℝ) (min (c16 : ℝ) (min (c17 : ℝ) (min (c18 : ℝ) (min (c19 : ℝ) (min (c20 : ℝ) (c21 : ℝ))))))
  let capVal := min mA (min mB mC)
  have hmA : 0 < mA := lt_min c1.property (lt_min c2.property (lt_min c3.property
    (lt_min c4.property (lt_min c5.property (lt_min c6.property c7.property)))))
  have hmB : 0 < mB := lt_min c8.property (lt_min c9.property (lt_min c10.property
    (lt_min c11.property (lt_min c12.property (lt_min c13.property c14.property)))))
  have hmC : 0 < mC := lt_min c15.property (lt_min c16.property (lt_min c17.property
    (lt_min c18.property (lt_min c19.property (lt_min c20.property c21.property)))))
  have hCapPos : 0 < capVal := lt_min hmA (lt_min hmB hmC)
  have hCapLt1 : capVal < 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hc1
  refine ⟨⟨capVal, hCapPos⟩, hCapLt1, fun h hh hle => ?_⟩
  intro t t_big w_val d_val step_val w_big_val a_scale gap ρ_sub δ_site ν _ _ _ _ θ_eff _ B₀ q_n _ E_diff_h err_diff err_quad
  have hh1 : h ≤ 1 := hle.trans hCapLt1.le
  have hleA : h ≤ mA := hle.trans (min_le_left _ _)
  have hleB : h ≤ mB := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hleC : h ≤ mC := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hle1 : h ≤ (c1 : ℝ) := hleA.trans (min_le_left _ _)
  have hle2 : h ≤ (c2 : ℝ) := hleA.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle3 : h ≤ (c3 : ℝ) := hleA.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hle4 : h ≤ (c4 : ℝ) := hleA.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hle5 : h ≤ (c5 : ℝ) := hleA.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hle6 : h ≤ (c6 : ℝ) := hleA.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hle7 : h ≤ (c7 : ℝ) := hleA.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  have hle8 : h ≤ (c8 : ℝ) := hleB.trans (min_le_left _ _)
  have hle9 : h ≤ (c9 : ℝ) := hleB.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle10 : h ≤ (c10 : ℝ) := hleB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hle11 : h ≤ (c11 : ℝ) := hleB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hle12 : h ≤ (c12 : ℝ) := hleB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hle13 : h ≤ (c13 : ℝ) := hleB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hle14 : h ≤ (c14 : ℝ) := hleB.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  have hle15 : h ≤ (c15 : ℝ) := hleC.trans (min_le_left _ _)
  have hle16 : h ≤ (c16 : ℝ) := hleC.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle17 : h ≤ (c17 : ℝ) := hleC.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hle18 : h ≤ (c18 : ℝ) := hleC.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hle19 : h ≤ (c19 : ℝ) := hleC.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hle20 : h ≤ (c20 : ℝ) := hleC.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hle21 : h ≤ (c21 : ℝ) := hleC.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  -- Exact closed-form power identities
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hw_big_eq : w_big_val = 66 * h ^ (e / 2 - e / 512) := by dsimp only [w_big_val, t_big]; ring
  have hw_big_le1 : w_big_val ≤ 1 := by rw [hw_big_eq]; exact h1 h hh hle1
  have hd0_eq : Real.sqrt (h ^ e) = h ^ (e / 2) := sqrt_rpow_eq hh
  have hd1_eq : Real.sqrt (h ^ (e + 2 * β)) = h ^ (e / 2 + β) := by
    rw [sqrt_rpow_eq hh]; congr 1; ring
  have hCoarseLeW0 : Real.sqrt (h ^ e) ≤ 33 * h ^ (e / 2 - e / 640) / 128 := by
    rw [hd0_eq]
    have hsplit : h ^ (e / 2) = h ^ (e / 640) * h ^ (e / 2 - e / 640) := by rw [← Real.rpow_add hh]; congr 1; ring
    have h2' := h2 h hh hle2
    have hStep : h ^ (e / 640) ≤ 33 / 128 := by linarith only [h2']
    rw [hsplit]
    calc
      h ^ (e / 640) * h ^ (e / 2 - e / 640) ≤ (33 / 128) * h ^ (e / 2 - e / 640) :=
        mul_le_mul_of_nonneg_right hStep (Real.rpow_nonneg hh.le _)
      _ = 33 * h ^ (e / 2 - e / 640) / 128 := by ring
  have hw_pos : 0 < w_val := by cases isBand1 <;> dsimp only [w_val] <;> positivity
  have hd_pos : 0 < d_val := by cases isBand1 <;> dsimp only [d_val] <;> positivity
  have hw_big_pos : 0 < w_big_val := by rw [hw_big_eq]; positivity
  have hgap_eq : gap = g_coeff * h ^ (β / 2) := by dsimp only [gap, a_scale, g_coeff]; ring
  have hgap_pos : 0 < gap := by rw [hgap_eq]; positivity
  have hgap_le1 : gap ≤ 1 := by rw [hgap_eq]; exact h3 h hh hle3
  have h1pGapInv : 1 + gap⁻¹ ≤ C_gap_inv * h ^ (-(β / 2)) := by
    have hGe1 : (1 : ℝ) ≤ h ^ (-(β / 2)) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hh hh1 (show -(β / 2) ≤ 0 by linarith only [hβ])
    have hInv : gap⁻¹ = g_coeff⁻¹ * h ^ (-(β / 2)) := by
      rw [hgap_eq, mul_inv, Real.rpow_neg hh.le]
    rw [hInv]; dsimp only [C_gap_inv]; nlinarith only [hGe1]
  have hdw_eq : d_val / w_val = C_dw * h ^ α_dw := by
    cases isBand1
    · simp only [Bool.false_eq_true, ↓reduceIte, d_val, w_val, C_dw, α_dw]
      rw [hd0_eq]
      have hdiv : h ^ (e / 2) / (33 * h ^ (e / 2 - e / 640) / 128) =
          (128 / 33) * (h ^ (e / 2) / h ^ (e / 2 - e / 640)) := by ring
      rw [hdiv, ← Real.rpow_sub hh]; congr 2; ring
    · simp only [Bool.false_eq_true, ↓reduceIte, d_val, w_val, C_dw, α_dw]
      rw [hd1_eq, hd0_eq, one_mul, ← Real.rpow_sub hh]; congr 1; ring
  have hwb_le : w_val / w_big_val ≤ h ^ α_wb := by
    cases isBand1
    · simp only [Bool.false_eq_true, ↓reduceIte, w_val, α_wb]; rw [hw_big_eq]
      have hEq : (33 * h ^ (e / 2 - e / 640) / 128) / (66 * h ^ (e / 2 - e / 512)) =
          (1 / 256) * (h ^ (e / 2 - e / 640) / h ^ (e / 2 - e / 512)) := by ring
      rw [hEq, ← Real.rpow_sub hh]
      have hE : e / 2 - e / 640 - (e / 2 - e / 512) = e / 2560 := by ring
      rw [hE]
      have hPow : 0 ≤ h ^ (e / 2560) := Real.rpow_nonneg hh.le _
      linarith only [hPow]
    · simp only [Bool.false_eq_true, ↓reduceIte, w_val, α_wb]; rw [hd0_eq, hw_big_eq]
      have hEq : h ^ (e / 2) / (66 * h ^ (e / 2 - e / 512)) =
          (1 / 66) * (h ^ (e / 2) / h ^ (e / 2 - e / 512)) := by ring
      rw [hEq, ← Real.rpow_sub hh]
      have hE : e / 2 - (e / 2 - e / 512) = e / 512 := by ring
      rw [hE]
      have hPow : 0 ≤ h ^ (e / 512) := Real.rpow_nonneg hh.le _
      linarith only [hPow]
  have hw_le_wbig : w_val ≤ w_big_val := by
    have hPow1 : h ^ α_wb ≤ 1 := Real.rpow_le_one hh.le hh1 hα_wb.le
    exact (div_le_one hw_big_pos).mp (hwb_le.trans hPow1)
  have hdw_le1 : d_val / w_val ≤ 1 := by
    rw [hdw_eq]
    cases isBand1
    · simp only [Bool.false_eq_true, ↓reduceIte, C_dw, α_dw]; exact h2 h hh hle2
    · simp only [Bool.false_eq_true, ↓reduceIte, C_dw, α_dw]; rw [one_mul]; exact Real.rpow_le_one hh.le hh1 hβ.le
  have hd_le_w : d_val ≤ w_val := (div_le_one hw_pos).mp hdw_le1
  have hCoarseW : Real.sqrt (h ^ e) ≤ w_val := by
    cases isBand1
    · exact hCoarseLeW0
    · exact le_rfl
  have h8w_le_t : 8 * w_val ≤ t := by
    cases isBand1
    · simp only [Bool.false_eq_true, ↓reduceIte, w_val, t]; linarith only [Real.rpow_nonneg hh.le (e / 2 - e / 640)]
    · calc
        8 * Real.sqrt (h ^ e) ≤ 8 * (33 * h ^ (e / 2 - e / 640) / 128) :=
          mul_le_mul_of_nonneg_left hCoarseLeW0 (by norm_num)
        _ ≤ t := by dsimp only [t]; linarith only [Real.rpow_nonneg hh.le (e / 2 - e / 640)]
  have h8w_le_wbig : 8 * w_val ≤ w_big_val := by
    have ht_le_tbig : t ≤ t_big := by
      dsimp only [t, t_big]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hh hh1 (show e / 2 - e / 512 ≤ e / 2 - e / 640 by linarith only [he])) (by norm_num)
    exact (h8w_le_t.trans ht_le_tbig).trans (le_mul_of_one_le_left ((mul_pos (by norm_num : (0 : ℝ) < 8) hw_pos).le.trans (h8w_le_t.trans ht_le_tbig)) (by norm_num))
  have hw_le1 : w_val ≤ 1 := hw_le_wbig.trans hw_big_le1
  have hd_le1 : d_val ≤ 1 := hd_le_w.trans hw_le1
  have hstep_le_d : step_val ≤ d_val :=
    mul_le_of_le_one_right hd_pos.le (Real.rpow_le_one hh.le hh1 hβ.le)
  have hδ_le1 : δ_site ≤ 1 := Real.rpow_le_one hh.le hh1 (by linarith only [he, hβ])
  have hδ_le_d2 : δ_site ≤ d_val ^ 2 := by
    cases isBand1
    · simp only [Bool.false_eq_true, ↓reduceIte, δ_site, d_val]
      rw [Real.sq_sqrt (Real.rpow_nonneg hh.le e)]
      exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith only [hβ])
    · simp only [Bool.false_eq_true, ↓reduceIte, δ_site, d_val]
      rw [Real.sq_sqrt (Real.rpow_nonneg hh.le (e + 2 * β))]
  have hδ_le_d : δ_site ≤ d_val := by
    calc
      δ_site ≤ d_val ^ 2 := hδ_le_d2
      _ = d_val * d_val := sq d_val
      _ ≤ d_val * 1 := mul_le_mul_of_nonneg_left hd_le1 hd_pos.le
      _ = d_val := mul_one _
  have hSqrtδ_le_w : Real.sqrt δ_site ≤ w_val := by
    rw [show Real.sqrt δ_site = h ^ (e / 2 + β) from hd1_eq]
    have hLe : h ^ (e / 2 + β) ≤ h ^ (e / 2) := Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith only [hβ])
    exact hLe.trans (hd0_eq ▸ hCoarseW)
  have hwInv_le : w_val⁻¹ ≤ (128 / 33) * h ^ (-(e / 2)) := by
    have hGe : (33 / 128) * h ^ (e / 2) ≤ w_val := by
      have h1 : (33 / 128 : ℝ) ≤ 1 := by norm_num
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hh.le (e / 2))
      rw [one_mul] at h2
      exact h2.trans (hd0_eq ▸ hCoarseW)
    have hInv := inv_anti₀ (by positivity) hGe
    have hEq : ((33 / 128 : ℝ) * h ^ (e / 2))⁻¹ = (128 / 33) * h ^ (-(e / 2)) := by
      rw [mul_inv, Real.rpow_neg hh.le]; norm_num
    rwa [hEq] at hInv
  have hwInv_le_δ : w_val⁻¹ ≤ δ_site ^ (-3 / 2 : ℝ) := by
    have hδNeg : δ_site ^ (-3 / 2 : ℝ) = h ^ (-(3 / 2 : ℝ) * (e + 2 * β)) := by
      dsimp only [δ_site]; rw [← Real.rpow_mul hh.le]; congr 1; ring
    rw [hδNeg]
    have hExpSplit : h ^ (-(e / 2)) = h ^ (e + 3 * β) * h ^ (-(3 / 2 : ℝ) * (e + 2 * β)) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    have h128 : (128 / 33 : ℝ) * h ^ (e + 3 * β) ≤ 1 := by
      have hGe1 : h ^ (e + 3 * β) ≤ h ^ (e / 640) :=
        Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith only [he, hβ])
      exact (mul_le_mul_of_nonneg_left hGe1 (by norm_num)).trans (h2 h hh hle2)
    calc
      w_val⁻¹ ≤ (128 / 33) * h ^ (-(e / 2)) := hwInv_le
      _ = ((128 / 33) * h ^ (e + 3 * β)) * h ^ (-(3 / 2 : ℝ) * (e + 2 * β)) := by rw [hExpSplit]; ring
      _ ≤ 1 * h ^ (-(3 / 2 : ℝ) * (e + 2 * β)) := mul_le_mul_of_nonneg_right h128 (Real.rpow_nonneg hh.le _)
      _ = h ^ (-(3 / 2 : ℝ) * (e + 2 * β)) := one_mul _
  -- Group 2 bounds
  have hPairBound : (d_val / w_val) * (1 + gap⁻¹) ≤ (C_dw * C_gap_inv) * h ^ (α_dw - β / 2) := by
    rw [hdw_eq]
    calc
      (C_dw * h ^ α_dw) * (1 + gap⁻¹) ≤ (C_dw * h ^ α_dw) * (C_gap_inv * h ^ (-(β / 2))) :=
        mul_le_mul_of_nonneg_left h1pGapInv (by positivity)
      _ = (C_dw * C_gap_inv) * (h ^ α_dw * h ^ (-(β / 2))) := by ring
      _ = (C_dw * C_gap_inv) * h ^ (α_dw - β / 2) := by
        rw [← Real.rpow_add hh]; congr 2 <;> ring
  have hPair : (d_val / w_val) * (1 + gap⁻¹) ≤ 1 := hPairBound.trans (h7 h hh hle7)
  have hRatioGap : w_val / w_big_val ≤ C_ratio * gap := by
    have hSplit : h ^ α_wb = h ^ (α_wb - β / 2) * h ^ (β / 2) := by rw [← Real.rpow_add hh]; congr 1; ring
    have h6' := h6 h hh hle6
    have h1' : h ^ (α_wb - β / 2) ≤ C_ratio * g_coeff := by
      have hm := mul_le_mul_of_nonneg_right h6' hgPos.le
      rwa [mul_comm, ← mul_assoc, mul_inv_cancel₀ hgPos.ne', one_mul] at hm
    calc
      w_val / w_big_val ≤ h ^ α_wb := hwb_le
      _ = h ^ (α_wb - β / 2) * h ^ (β / 2) := hSplit
      _ ≤ (C_ratio * g_coeff) * h ^ (β / 2) := mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hh.le _)
      _ = C_ratio * gap := by rw [hgap_eq]; ring
  have hCok : (B_row / w_big_val) * (8 * w_val) * I_row ≤ ε_cok := by
    calc
      (B_row / w_big_val) * (8 * w_val) * I_row = (B_row * I_row * 8) * (w_val / w_big_val) := by ring
      _ ≤ (B_row * I_row * 8) * h ^ α_wb := mul_le_mul_of_nonneg_left hwb_le (by positivity)
      _ ≤ ε_cok := h8 h hh hle8
  have hPcl : (M_P / w_big_val) * (16 * w_val) * (2 * M_P + 1) ≤ 1 / 2 := by
    calc
      (M_P / w_big_val) * (16 * w_val) * (2 * M_P + 1) = (M_P * (2 * M_P + 1) * 16) * (w_val / w_big_val) := by ring
      _ ≤ (M_P * (2 * M_P + 1) * 16) * h ^ α_wb := mul_le_mul_of_nonneg_left hwb_le (by positivity)
      _ ≤ 1 / 2 := h9 h hh hle9
  have h10' := h10 h hh hle10
  have hMinPow1 : h ^ (β / 2) ≤ h ^ (min (β / 2) (α_dw - β / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hh hh1 (min_le_left _ _)
  have hMinPow2 : h ^ (α_dw - β / 2) ≤ h ^ (min (β / 2) (α_dw - β / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hh hh1 (min_le_right _ _)
  have hCutReach : (2 : ℝ) * (d_val / h ^ ν) ≤ 2 * Real.sqrt (n : ℝ) * d_val * h ^ (-β) := by
    have h1n : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h1
    have hPow : (h ^ ν)⁻¹ ≤ h ^ (-β) := by
      rw [← Real.rpow_neg hh.le]
      exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by dsimp only [ν]; linarith only [hβ])
    calc
      2 * (d_val / h ^ ν) = 2 * 1 * d_val * (h ^ ν)⁻¹ := by ring
      _ ≤ 2 * Real.sqrt (n : ℝ) * d_val * h ^ (-β) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1n zero_le_two) hd_pos.le)
          hPow (inv_nonneg.mpr (Real.rpow_nonneg hh.le _)) (by positivity)
  have hCutAnn : (h ^ ν) ^ N_cut ≤ (d_val / w_val) ^ S_ord := by
    rw [hdw_eq, rpow_pos_pow_eq hh N_cut, mul_pow, rpow_pos_pow_eq hh S_ord]
    cases isBand1
    · simp only [Bool.false_eq_true, ↓reduceIte, α_dw, C_dw, ν] at hCutExp ⊢
      have hPowLe : h ^ ((N_cut : ℝ) * (β / 2)) ≤ h ^ ((S_ord : ℝ) * (e / 640)) :=
        Real.rpow_le_rpow_of_exponent_ge hh hh1 hCutExp.le
      have hCge1 : (1 : ℝ) ≤ (128 / 33 : ℝ) ^ S_ord := one_le_pow₀ (by norm_num)
      calc
        h ^ ((N_cut : ℝ) * (β / 2)) ≤ 1 * h ^ ((S_ord : ℝ) * (e / 640)) := by linarith only [hPowLe]
        _ ≤ (128 / 33 : ℝ) ^ S_ord * h ^ ((S_ord : ℝ) * (e / 640)) :=
          mul_le_mul_of_nonneg_right hCge1 (Real.rpow_nonneg hh.le _)
    · simp only [Bool.false_eq_true, ↓reduceIte, α_dw, C_dw, ν] at hCutExp ⊢
      rw [hCutExp, one_pow, one_mul]
      push_cast
      exact le_of_eq (by congr 1; ring)
  have hdwNu : d_val / h ^ ν = C_dw * h ^ (α_dw - β / 2) * w_val := by
    have h1 : d_val = (d_val / w_val) * w_val := (div_mul_cancel₀ d_val hw_pos.ne').symm
    rw [h1, hdw_eq]
    have h2 : h ^ α_dw / h ^ ν = h ^ (α_dw - β / 2) := by
      dsimp only [ν]; rw [← Real.rpow_sub hh]
    calc
      C_dw * h ^ α_dw * w_val / h ^ ν = C_dw * (h ^ α_dw / h ^ ν) * w_val := by ring
      _ = C_dw * h ^ (α_dw - β / 2) * w_val := by rw [h2]
  have hPad : (2 : ℝ) * (d_val / h ^ ν) ≤ (1 / 2 : ℝ) * w_val := by
    have hC4 : 4 * C_dw * h ^ (α_dw - β / 2) ≤ 1 := by
      have h1 : 4 * C_dw ≤ max 2 (max (4 * C_dw) ((2 / 9 : ℝ) * R_pad * C_dw)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      exact (mul_le_mul h1 hMinPow2 (Real.rpow_nonneg hh.le _) (by positivity)).trans h10'
    rw [hdwNu]
    have h2 : 2 * (C_dw * h ^ (α_dw - β / 2)) ≤ 1 / 2 := by linarith only [hC4]
    calc
      2 * (C_dw * h ^ (α_dw - β / 2) * w_val) = (2 * (C_dw * h ^ (α_dw - β / 2))) * w_val := by ring
      _ ≤ (1 / 2 : ℝ) * w_val := mul_le_mul_of_nonneg_right h2 hw_pos.le
  have hPadBig : (d_val / h ^ ν) * R_pad ≤ (9 / 2 : ℝ) * w_val := by
    have hC9 : (2 / 9 : ℝ) * R_pad * C_dw * h ^ (α_dw - β / 2) ≤ 1 := by
      have h1 : (2 / 9 : ℝ) * R_pad * C_dw ≤ max 2 (max (4 * C_dw) ((2 / 9 : ℝ) * R_pad * C_dw)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      exact (mul_le_mul h1 hMinPow2 (Real.rpow_nonneg hh.le _) (by positivity)).trans h10'
    rw [hdwNu]
    have h2 : C_dw * h ^ (α_dw - β / 2) * R_pad ≤ 9 / 2 := by linarith only [hC9]
    calc
      C_dw * h ^ (α_dw - β / 2) * w_val * R_pad = (C_dw * h ^ (α_dw - β / 2) * R_pad) * w_val := by ring
      _ ≤ (9 / 2 : ℝ) * w_val := mul_le_mul_of_nonneg_right h2 hw_pos.le
  have hTailProd : (C_hist * (1 + gap⁻¹) ^ S_ord) * (d_val / w_val) ^ (Q_ord + 1) ≤
      (C_hist * C_gap_inv ^ S_ord * C_dw ^ (Q_ord + 1)) * h ^ (((Q_ord + 1 : ℕ) : ℝ) * α_dw - (S_ord : ℝ) * (β / 2)) := by
    rw [hdw_eq, mul_pow, rpow_pos_pow_eq hh (Q_ord + 1)]
    have hGapPow : (1 + gap⁻¹) ^ S_ord ≤ C_gap_inv ^ S_ord * h ^ (-((S_ord : ℝ) * (β / 2))) := by
      calc
        (1 + gap⁻¹) ^ S_ord ≤ (C_gap_inv * h ^ (-(β / 2))) ^ S_ord :=
          pow_le_pow_left₀ (by positivity) h1pGapInv S_ord
        _ = C_gap_inv ^ S_ord * (h ^ (-(β / 2))) ^ S_ord := mul_pow _ _ _
        _ = C_gap_inv ^ S_ord * h ^ (-((S_ord : ℝ) * (β / 2))) := by
          rw [rpow_pos_pow_eq hh S_ord]; congr 2; ring
    have hExpEq : h ^ (-((S_ord : ℝ) * (β / 2))) * h ^ (((Q_ord + 1 : ℕ) : ℝ) * α_dw) =
        h ^ (((Q_ord + 1 : ℕ) : ℝ) * α_dw - (S_ord : ℝ) * (β / 2)) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    calc
      C_hist * (1 + gap⁻¹) ^ S_ord * (C_dw ^ (Q_ord + 1) * h ^ (((Q_ord + 1 : ℕ) : ℝ) * α_dw))
          ≤ C_hist * (C_gap_inv ^ S_ord * h ^ (-((S_ord : ℝ) * (β / 2)))) *
              (C_dw ^ (Q_ord + 1) * h ^ (((Q_ord + 1 : ℕ) : ℝ) * α_dw)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGapPow (by positivity)) (by positivity)
      _ = (C_hist * C_gap_inv ^ S_ord * C_dw ^ (Q_ord + 1)) *
            (h ^ (-((S_ord : ℝ) * (β / 2))) * h ^ (((Q_ord + 1 : ℕ) : ℝ) * α_dw)) := by ring
      _ = _ := by rw [hExpEq]
  have hTailEnv1 : (C_hist * (1 + gap⁻¹) ^ S_ord) * (d_val / w_val) ^ (Q_ord + 1) ≤ 1 :=
    hTailProd.trans (h12 h hh hle12)
  have hRatio : d_val ^ 2 * (d_val / (w_val / (1 + gap⁻¹))) ^ S_ord ≤ h ^ (2 : ℝ) := by
    have hEqDiv : d_val / (w_val / (1 + gap⁻¹)) = (d_val / w_val) * (1 + gap⁻¹) := by
      rw [div_div_eq_mul_div, ← div_mul_eq_mul_div]
    have hd2_le1 : d_val ^ 2 ≤ 1 := by
      calc
        d_val ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ hd_pos.le hd_le1 2
        _ = 1 := one_pow 2
    have hPow : ((d_val / w_val) * (1 + gap⁻¹)) ^ S_ord ≤ h ^ (2 : ℝ) := by
      have hSplit : h ^ ((S_ord : ℝ) * (α_dw - β / 2)) =
          h ^ ((S_ord : ℝ) * (α_dw - β / 2) - 2) * h ^ (2 : ℝ) := by
        rw [← Real.rpow_add hh]; congr 1; ring
      calc
        ((d_val / w_val) * (1 + gap⁻¹)) ^ S_ord
            ≤ ((C_dw * C_gap_inv) * h ^ (α_dw - β / 2)) ^ S_ord :=
              pow_le_pow_left₀ (by positivity) hPairBound S_ord
        _ = (C_dw * C_gap_inv) ^ S_ord * h ^ ((S_ord : ℝ) * (α_dw - β / 2)) := by
              rw [mul_pow, rpow_pos_pow_eq hh S_ord]
        _ = ((C_dw * C_gap_inv) ^ S_ord * h ^ ((S_ord : ℝ) * (α_dw - β / 2) - 2)) * h ^ (2 : ℝ) := by
              rw [hSplit]; ring
        _ ≤ 1 * h ^ (2 : ℝ) := mul_le_mul_of_nonneg_right (h13 h hh hle13) (Real.rpow_nonneg hh.le _)
        _ = h ^ (2 : ℝ) := one_mul _
    rw [hEqDiv]
    calc
      d_val ^ 2 * ((d_val / w_val) * (1 + gap⁻¹)) ^ S_ord
          ≤ 1 * h ^ (2 : ℝ) := mul_le_mul hd2_le1 hPow (by positivity) zero_le_one
      _ = h ^ (2 : ℝ) := one_mul _
  -- Group 3 bounds
  have hθ_le : θ_eff ≤ C_θ * h ^ (β / 2) := by
    have hdw_le_β : d_val / w_val ≤ C_dw * h ^ (β / 2) := by
      rw [hdw_eq]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hh hh1 (show β / 2 ≤ α_dw by linarith only [hα_dw_sub])) (by positivity)
    have hpair_le_β : (d_val / w_val) * (1 + gap⁻¹) ≤ (C_dw * C_gap_inv) * h ^ (β / 2) :=
      hPairBound.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hh hh1 hα_wb_ge) (by positivity))
    have htail_eq : h ^ ((1 : ℕ) * ν) = h ^ (β / 2) := by dsimp only [ν]; push_cast; rw [one_mul]
    dsimp only [θ_eff, C_θ]
    rw [htail_eq]
    linarith only [hdw_le_β, hpair_le_β]
  have h14' := h14 h hh hle14
  have hCRθ1 : C_R * θ_eff ≤ 1 := by
    have h1 : C_R * C_θ ≤ C_pos_coeff := le_max_left _ _
    calc
      C_R * θ_eff ≤ C_R * (C_θ * h ^ (β / 2)) := mul_le_mul_of_nonneg_left hθ_le hCR0
      _ = (C_R * C_θ) * h ^ (β / 2) := by ring
      _ ≤ C_pos_coeff * h ^ (β / 2) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hh.le _)
      _ ≤ 1 := h14'
  have hContr : C_R * C_S * θ_eff ≤ 1 / 2 := by
    have h1 : 2 * C_R * C_S * C_θ ≤ C_pos_coeff := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : 2 * (C_R * C_S * θ_eff) ≤ 1 := by
      calc
        2 * (C_R * C_S * θ_eff) ≤ 2 * (C_R * C_S * (C_θ * h ^ (β / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ_le (mul_nonneg hCR0 hCS0)) zero_le_two
        _ = (2 * C_R * C_S * C_θ) * h ^ (β / 2) := by ring
        _ ≤ C_pos_coeff * h ^ (β / 2) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hh.le _)
        _ ≤ 1 := h14'
    linarith only [h2]
  have hB0_le : B₀ ≤ B_demand + B_base := by
    dsimp only [B₀]
    have h1 : C_R * θ_eff * B_base ≤ 1 * B_base := mul_le_mul_of_nonneg_right hCRθ1 hBbase0
    linarith only [h1]
  have hPosCap : C_R * C_S * θ_eff * (B_base + 2 * C_S * (B_demand + C_R * θ_eff * B_base)) ≤ 1 / 2 := by
    have h1 : 2 * C_R * C_S * C_θ * (B_base + 2 * C_S * (B_demand + B_base)) ≤ C_pos_coeff :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hInner : B_base + 2 * C_S * (B_demand + C_R * θ_eff * B_base) ≤ B_base + 2 * C_S * (B_demand + B_base) := by
      have hB : B_demand + C_R * θ_eff * B_base ≤ B_demand + B_base := hB0_le
      nlinarith only [hB, hCS0]
    have h2 : 2 * (C_R * C_S * θ_eff * (B_base + 2 * C_S * (B_demand + C_R * θ_eff * B_base))) ≤ 1 := by
      calc
        2 * (C_R * C_S * θ_eff * (B_base + 2 * C_S * (B_demand + C_R * θ_eff * B_base)))
            ≤ 2 * (C_R * C_S * (C_θ * h ^ (β / 2)) * (B_base + 2 * C_S * (B_demand + B_base))) := by
              refine mul_le_mul_of_nonneg_left ?_ zero_le_two
              exact mul_le_mul (mul_le_mul_of_nonneg_left hθ_le (mul_nonneg hCR0 hCS0)) hInner
                (by dsimp only [θ_eff]; positivity) (by positivity)
        _ = (2 * C_R * C_S * C_θ * (B_base + 2 * C_S * (B_demand + B_base))) * h ^ (β / 2) := by ring
        _ ≤ C_pos_coeff * h ^ (β / 2) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hh.le _)
        _ ≤ 1 := h14'
    linarith only [h2]
  have hMean1Val :
      h * (((quarticFeedbackBase m_grade (nativeGridFeedbackDepth n stage) 0 + 3 : ℕ) : ℝ) * B_tot_mean * w_val⁻¹) ≤
        (1 : ℝ) * (h ^ ((1 : ℝ) - (0 : ℝ)) * δ_site ^ (-3 / 2 : ℝ)) := by
    have hδNeg : δ_site ^ (-3 / 2 : ℝ) = h ^ (-(3 / 2 : ℝ) * (e + 2 * β)) := by
      dsimp only [δ_site]; rw [← Real.rpow_mul hh.le]; congr 1; ring
    have hExpSplit : h ^ (-(e / 2)) = h ^ (e + 3 * β) * δ_site ^ (-3 / 2 : ℝ) := by
      rw [hδNeg, ← Real.rpow_add hh]; congr 1; ring
    have hInner : ((quarticFeedbackBase m_grade (nativeGridFeedbackDepth n stage) 0 + 3 : ℕ) : ℝ) * B_tot_mean * w_val⁻¹ ≤
        δ_site ^ (-3 / 2 : ℝ) := by
      calc
        ((quarticFeedbackBase m_grade (nativeGridFeedbackDepth n stage) 0 + 3 : ℕ) : ℝ) * B_tot_mean * w_val⁻¹
            ≤ ((quarticFeedbackBase m_grade (nativeGridFeedbackDepth n stage) 0 + 3 : ℕ) : ℝ) * B_tot_mean *
                ((128 / 33) * h ^ (-(e / 2))) := mul_le_mul_of_nonneg_left hwInv_le (by positivity)
        _ = (C_mov * h ^ (e + 3 * β)) * δ_site ^ (-3 / 2 : ℝ) := by rw [hExpSplit]; dsimp only [C_mov]; ring
        _ ≤ 1 * δ_site ^ (-3 / 2 : ℝ) := mul_le_mul_of_nonneg_right (h15 h hh hle15) (Real.rpow_nonneg (by dsimp only [δ_site]; positivity) _)
        _ = δ_site ^ (-3 / 2 : ℝ) := one_mul _
    rw [sub_zero, Real.rpow_one, one_mul]
    exact mul_le_mul_of_nonneg_left hInner hh.le
  have hPaidPos :
      h * (((quarticFeedbackBase m_grade (nativeGridFeedbackDepth n stage) 0 + 3 : ℕ) : ℝ) * B_tot_mean * w_val⁻¹) ≤
        (3 : ℝ) * (h ^ ((1 : ℝ) - 1 / 40) * δ_site ^ (-3 / 2 : ℝ)) := by
    have hHle : h ^ ((1 : ℝ) - (0 : ℝ)) ≤ h ^ ((1 : ℝ) - 1 / 40) :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num)
    have hStep : h ^ ((1 : ℝ) - (0 : ℝ)) * δ_site ^ (-3 / 2 : ℝ) ≤
        h ^ ((1 : ℝ) - 1 / 40) * δ_site ^ (-3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hHle (Real.rpow_nonneg (by dsimp only [δ_site]; positivity) _)
    calc
      _ ≤ (1 : ℝ) * (h ^ ((1 : ℝ) - (0 : ℝ)) * δ_site ^ (-3 / 2 : ℝ)) := hMean1Val
      _ ≤ (3 : ℝ) * (h ^ ((1 : ℝ) - 1 / 40) * δ_site ^ (-3 / 2 : ℝ)) := by
        have hNN : 0 ≤ h ^ ((1 : ℝ) - 1 / 40) * δ_site ^ (-3 / 2 : ℝ) := by dsimp only [δ_site]; positivity
        linarith only [hStep, hNN]
  have hPaidErr : h * ((overlap : ℝ) * (C_ov * (err_quad + err_diff)) + q_n ^ K * B₀) ≤ (3 : ℝ) * h ^ (2 + 1 / 8 : ℝ) := by
    have hT1 : C_q1 * ρ_sub ^ (P_quad + 1) ≤ (3 / 4 : ℝ) * h ^ (9 / 8 : ℝ) := by
      have hρLePow : ρ_sub ≤ h ^ (β / (4 * ((D_max : ℝ) + 1))) := by
        dsimp only [ρ_sub]
        have hHalf : c_sub_min / 2 ≤ 1 := by linarith only [hcSubHalf]
        calc
          c_sub_min / 2 * h ^ (β / (4 * ((D_max : ℝ) + 1)))
              ≤ 1 * h ^ (β / (4 * ((D_max : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_right hHalf (Real.rpow_nonneg hh.le _)
          _ = h ^ (β / (4 * ((D_max : ℝ) + 1))) := one_mul _
      have hρPow : ρ_sub ^ (P_quad + 1) ≤ h ^ (9 / 4 : ℝ) := by
        calc
          ρ_sub ^ (P_quad + 1) ≤ (h ^ (β / (4 * ((D_max : ℝ) + 1)))) ^ (P_quad + 1) :=
            pow_le_pow_left₀ (by dsimp only [ρ_sub]; positivity) hρLePow _
          _ = h ^ (((P_quad + 1 : ℕ) : ℝ) * (β / (4 * ((D_max : ℝ) + 1)))) := rpow_pos_pow_eq hh (P_quad + 1)
          _ ≤ h ^ (9 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hh hh1 hPquadExp
      have h94 : h ^ (9 / 4 : ℝ) = h ^ (9 / 8 : ℝ) * h ^ (9 / 8 : ℝ) := by rw [← Real.rpow_add hh]; congr 1; ring
      calc
        C_q1 * ρ_sub ^ (P_quad + 1) ≤ C_q1 * h ^ (9 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hρPow (by dsimp only [C_q1]; positivity)
        _ = (C_q1 * h ^ (9 / 8 : ℝ)) * h ^ (9 / 8 : ℝ) := by rw [h94]; ring
        _ ≤ (3 / 4 : ℝ) * h ^ (9 / 8 : ℝ) := mul_le_mul_of_nonneg_right (h16 h hh hle16) (Real.rpow_nonneg hh.le _)
    have hT2 : C_q2 * (step_val / d_val) ^ N_quad ≤ (3 / 4 : ℝ) * h ^ (9 / 8 : ℝ) := by
      have hSD : step_val / d_val = h ^ β := by dsimp only [step_val]; exact mul_div_cancel_left₀ _ hd_pos.ne'
      have hSplit : h ^ ((N_quad : ℝ) * β) = h ^ ((N_quad : ℝ) * β - 9 / 8) * h ^ (9 / 8 : ℝ) := by
        rw [← Real.rpow_add hh]; congr 1; ring
      rw [hSD, rpow_pos_pow_eq hh N_quad, hSplit, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h17 h hh hle17) (Real.rpow_nonneg hh.le _)
    have hT3 : (overlap : ℝ) * (C_ov * err_diff) ≤ (3 / 4 : ℝ) * h ^ (9 / 8 : ℝ) := by
      have hEdiffLe : E_diff_h ≤ C_env_obs := by
        dsimp only [E_diff_h]
        calc
          C_env_obs * (C_hist * (1 + gap⁻¹) ^ S_ord) * (d_val / w_val) ^ (Q_ord + 1)
              = C_env_obs * ((C_hist * (1 + gap⁻¹) ^ S_ord) * (d_val / w_val) ^ (Q_ord + 1)) := by ring
          _ ≤ C_env_obs * 1 := mul_le_mul_of_nonneg_left hTailEnv1 hCenvO
          _ = C_env_obs := mul_one _
      have hNuInv : ((h ^ ν)⁻¹) ^ n = h ^ (-((n : ℝ) * (β / 2))) := by
        dsimp only [ν]; rw [← Real.rpow_neg hh.le, rpow_pos_pow_eq hh n]; congr 1; ring
      have hProdE : ((h ^ ν)⁻¹) ^ n * E_diff_h ≤
          (C_env_obs * C_hist * C_gap_inv ^ S_ord * C_dw ^ (Q_ord + 1)) *
            h ^ (((Q_ord + 1 : ℕ) : ℝ) * α_dw - ((S_ord + n : ℕ) : ℝ) * (β / 2)) := by
        rw [hNuInv]
        have hExp : h ^ (-((n : ℝ) * (β / 2))) * h ^ (((Q_ord + 1 : ℕ) : ℝ) * α_dw - (S_ord : ℝ) * (β / 2)) =
            h ^ (((Q_ord + 1 : ℕ) : ℝ) * α_dw - ((S_ord + n : ℕ) : ℝ) * (β / 2)) := by
          rw [← Real.rpow_add hh]; congr 1; push_cast; ring
        calc
          h ^ (-((n : ℝ) * (β / 2))) * (C_env_obs * (C_hist * (1 + gap⁻¹) ^ S_ord) * (d_val / w_val) ^ (Q_ord + 1))
              = h ^ (-((n : ℝ) * (β / 2))) * (C_env_obs * ((C_hist * (1 + gap⁻¹) ^ S_ord) * (d_val / w_val) ^ (Q_ord + 1))) := by ring
          _ ≤ h ^ (-((n : ℝ) * (β / 2))) * (C_env_obs * ((C_hist * C_gap_inv ^ S_ord * C_dw ^ (Q_ord + 1)) *
                h ^ (((Q_ord + 1 : ℕ) : ℝ) * α_dw - (S_ord : ℝ) * (β / 2)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTailProd hCenvO) (Real.rpow_nonneg hh.le _)
          _ = (C_env_obs * C_hist * C_gap_inv ^ S_ord * C_dw ^ (Q_ord + 1)) *
                (h ^ (-((n : ℝ) * (β / 2))) * h ^ (((Q_ord + 1 : ℕ) : ℝ) * α_dw - (S_ord : ℝ) * (β / 2))) := by ring
          _ = _ := by rw [hExp]
      have hSplit : h ^ (((Q_ord + 1 : ℕ) : ℝ) * α_dw - ((S_ord + n : ℕ) : ℝ) * (β / 2)) =
          h ^ ((((Q_ord + 1 : ℕ) : ℝ) * α_dw - ((S_ord + n : ℕ) : ℝ) * (β / 2)) - (9 / 8 : ℝ)) * h ^ (9 / 8 : ℝ) := by
        rw [← Real.rpow_add hh]; congr 1; ring
      have hMid : (2 * P_prof_B + E_diff_h) * (((h ^ ν)⁻¹) ^ n * E_diff_h) ≤
          (2 * P_prof_B + C_env_obs) *
            ((C_env_obs * C_hist * C_gap_inv ^ S_ord * C_dw ^ (Q_ord + 1)) *
              h ^ (((Q_ord + 1 : ℕ) : ℝ) * α_dw - ((S_ord + n : ℕ) : ℝ) * (β / 2))) :=
        mul_le_mul (by linarith only [hEdiffLe]) hProdE (by dsimp only [E_diff_h]; positivity) (by positivity)
      calc
        (overlap : ℝ) * (C_ov * err_diff)
            = ((overlap : ℝ) * C_ov * ((sheetsCap : ℝ) * (2 * (2 : ℝ) + 3) ^ n * M_mag ^ 2 *
                ((n : ℝ) ^ 2 * ((2 : ℝ) ^ J_obs * (1 + M_ξ) ^ 2)))) *
                ((2 * P_prof_B + E_diff_h) * (((h ^ ν)⁻¹) ^ n * E_diff_h)) := by
              dsimp only [err_diff]; ring
        _ ≤ ((overlap : ℝ) * C_ov * ((sheetsCap : ℝ) * (2 * (2 : ℝ) + 3) ^ n * M_mag ^ 2 *
                ((n : ℝ) ^ 2 * ((2 : ℝ) ^ J_obs * (1 + M_ξ) ^ 2)))) *
                ((2 * P_prof_B + C_env_obs) *
                  ((C_env_obs * C_hist * C_gap_inv ^ S_ord * C_dw ^ (Q_ord + 1)) *
                    h ^ (((Q_ord + 1 : ℕ) : ℝ) * α_dw - ((S_ord + n : ℕ) : ℝ) * (β / 2)))) :=
              mul_le_mul_of_nonneg_left hMid (by positivity)
        _ = (C_df * h ^ ((((Q_ord + 1 : ℕ) : ℝ) * α_dw - ((S_ord + n : ℕ) : ℝ) * (β / 2)) - (9 / 8 : ℝ))) *
              h ^ (9 / 8 : ℝ) := by rw [hSplit]; dsimp only [C_df]; ring
        _ ≤ (3 / 4 : ℝ) * h ^ (9 / 8 : ℝ) := mul_le_mul_of_nonneg_right (h18 h hh hle18) (Real.rpow_nonneg hh.le _)
    have hT4 : q_n ^ K * B₀ ≤ (3 / 4 : ℝ) * h ^ (9 / 8 : ℝ) := by
      have hqnLe : q_n ≤ (C_R * C_S * C_θ) * h ^ (β / 2) := by
        dsimp only [q_n]
        calc
          C_R * C_S * θ_eff ≤ C_R * C_S * (C_θ * h ^ (β / 2)) := mul_le_mul_of_nonneg_left hθ_le (mul_nonneg hCR0 hCS0)
          _ = (C_R * C_S * C_θ) * h ^ (β / 2) := by ring
      have hSplit : h ^ ((K : ℝ) * (β / 2)) = h ^ ((K : ℝ) * (β / 2) - 9 / 8) * h ^ (9 / 8 : ℝ) := by
        rw [← Real.rpow_add hh]; congr 1; ring
      calc
        q_n ^ K * B₀ ≤ ((C_R * C_S * C_θ) * h ^ (β / 2)) ^ K * (B_demand + B_base) :=
          mul_le_mul (pow_le_pow_left₀ (by dsimp only [q_n, θ_eff]; positivity) hqnLe K) hB0_le
            (by dsimp only [B₀, θ_eff]; positivity) (by positivity)
        _ = (C_qn * h ^ ((K : ℝ) * (β / 2) - 9 / 8)) * h ^ (9 / 8 : ℝ) := by
              rw [mul_pow, rpow_pos_pow_eq hh K, hSplit]; dsimp only [C_qn]; ring
        _ ≤ (3 / 4 : ℝ) * h ^ (9 / 8 : ℝ) := mul_le_mul_of_nonneg_right (h19 h hh hle19) (Real.rpow_nonneg hh.le _)
    have hQuadSplit : (overlap : ℝ) * (C_ov * err_quad) =
        C_q1 * ρ_sub ^ (P_quad + 1) + C_q2 * (step_val / d_val) ^ N_quad := by
      dsimp only [err_quad, C_q1, C_q2]; ring
    have hSum : (overlap : ℝ) * (C_ov * (err_quad + err_diff)) + q_n ^ K * B₀ ≤ (3 : ℝ) * h ^ (9 / 8 : ℝ) := by
      have hEq : (overlap : ℝ) * (C_ov * (err_quad + err_diff)) + q_n ^ K * B₀ =
          (overlap : ℝ) * (C_ov * err_quad) + (overlap : ℝ) * (C_ov * err_diff) + q_n ^ K * B₀ := by ring
      rw [hEq, hQuadSplit]
      linarith only [hT1, hT2, hT3, hT4]
    have hMulH : h * h ^ (9 / 8 : ℝ) = h ^ (2 + 1 / 8 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one h]
      rw [← Real.rpow_add hh]; congr 1; ring
    calc
      h * ((overlap : ℝ) * (C_ov * (err_quad + err_diff)) + q_n ^ K * B₀)
          ≤ h * ((3 : ℝ) * h ^ (9 / 8 : ℝ)) := mul_le_mul_of_nonneg_left hSum hh.le
      _ = (3 : ℝ) * (h * h ^ (9 / 8 : ℝ)) := by ring
      _ = (3 : ℝ) * h ^ (2 + 1 / 8 : ℝ) := by rw [hMulH]
  refine ⟨⟨hw_le1, hd_le_w, hstep_le_d, hd_le1, hw_le_wbig, hw_big_le1, by linarith only [h8w_le_t, hw_pos],
      hδ_le_d2, hδ_le_d.trans hd_le_w, hδ_le_d, hSqrtδ_le_w, hδ_le1, hCoarseW, hwInv_le_δ, hgap_le1,
      h8w_le_t, h8w_le_wbig⟩,
    ⟨by simpa only [a_scale, mul_assoc] using h4 h hh hle4,
      by simpa only [a_scale, mul_assoc] using h5 h hh hle5,
      hRatioGap, hPair, hCok, hPcl, hCutReach, hCutAnn, hPad, hPadBig, hTailEnv1, hRatio⟩,
    ⟨hCRθ1, hContr, hPosCap, hPaidPos, hMean1Val, hPaidErr, h20 h hh hle20, h21 h hh hle21⟩⟩

end SingleBandCaps


end CriticalEmbedding.Feedback.Neon2MainBandSetup
