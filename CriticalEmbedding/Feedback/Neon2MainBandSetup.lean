import CriticalEmbedding.Feedback.Neon2MainStageOrders
import CriticalEmbedding.Feedback.Neon2MainBandBridge
import CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap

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
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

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
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2LetterAttenuation
open CriticalEmbedding.Feedback.Neon2MainStageA
open CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
open CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge
open CriticalEmbedding.Feedback.Neon2MainRoomGeometryJets
open CriticalEmbedding.Feedback.Neon2MainForwardWave
open CriticalEmbedding.Feedback.Neon2MainCbkAggregate
open CriticalEmbedding.Feedback.Neon2MainRoomSubBallData
open CriticalEmbedding.Feedback.Neon2MainRoomTransportPack
open CriticalEmbedding.Feedback.Neon2MainSingleBandSolver
open CriticalEmbedding.Feedback.Neon2MainBandExecution
open CriticalEmbedding.Feedback.Neon2MainBandBridge
open CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue
open CriticalEmbedding.Feedback.Neon2MainTransportSubBall
open CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
open CriticalEmbedding.Feedback.Neon2MainStageOrders

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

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
  · exact (stageCutoffBump n).one_of_mem_closedBall (by simpa only [mem_closedBall, dist_zero_right] using hy.le)
  · rw [tsupport, (stageCutoffBump n).support_eq, closure_ball (0 : E n) (by norm_num)]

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
  refine ⟨B_η, hBpos.le, fun c w η => ?_⟩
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
private lemma norm_sub_le_of_weightedJet1 {n : ℕ} {F : Type*}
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
  have hα_dw : 0 < α_dw := by cases isBand1 <;> dsimp only [α_dw] <;> linarith only [he, hβ]
  have hCdw1 : 1 ≤ C_dw := by cases isBand1 <;> dsimp only [C_dw] <;> norm_num
  have hα_wb : 0 < α_wb := by cases isBand1 <;> dsimp only [α_wb] <;> linarith only [he]
  have hα_dw_sub : 0 < α_dw - β / 2 := by cases isBand1 <;> dsimp only [α_dw] <;> linarith only [he, hβ, hfw]
  have hα_wb_sub : 0 < α_wb - β / 2 := by cases isBand1 <;> dsimp only [α_wb] <;> linarith only [he, hβ, hfw]
  have hα_wb_ge : β / 2 ≤ α_dw - β / 2 := by
    cases isBand1
    · dsimp only [α_dw]; linarith only [he, hβ, hfw]
    · dsimp only [α_dw]; linarith only [hβ]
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
    · dsimp only at hCutExp ⊢; linarith only [hCutExp]
    · norm_num
  obtain ⟨c11, hc11, h11⟩ := rpow_absorb_cap_le ((C_dw) ^ S_ord)
    (if isBand1 then (1 : ℝ) else (N_cut : ℝ) * (β / 2) - (S_ord : ℝ) * (e / 640)) 1 hCutDiffPos zero_lt_one
  have hTailExp : 0 < ((Q_ord + 1 : ℕ) : ℝ) * α_dw - (S_ord : ℝ) * (β / 2) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    cases isBand1
    · dsimp only [α_dw] at hQexp ⊢; push_cast at hQexp; nlinarith only [hQexp, hn0, hβ]
    · dsimp only [α_dw] at hQexp ⊢; push_cast at hQexp; nlinarith only [hQexp, hn0, hβ]
  obtain ⟨c12, hc12, h12⟩ := rpow_absorb_cap_le (C_hist * C_gap_inv ^ S_ord * C_dw ^ (Q_ord + 1))
    (((Q_ord + 1 : ℕ) : ℝ) * α_dw - (S_ord : ℝ) * (β / 2)) 1 hTailExp zero_lt_one
  have hRatioExp : 0 < (S_ord : ℝ) * (α_dw - β / 2) - 2 := by
    cases isBand1 <;> dsimp only [α_dw] at hSexp ⊢ <;> linarith only [hSexp]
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
      unfold twoBandStageASubBallDegree; dsimp only; push_cast; linarith
    exact hm.trans (mul_le_mul_of_nonneg_right hGe hγ₀.le)
  have hDiffExp : 0 < (((Q_ord + 1 : ℕ) : ℝ) * α_dw - ((S_ord + n : ℕ) : ℝ) * (β / 2)) - (9 / 8 : ℝ) := by
    cases isBand1 <;> dsimp only [α_dw] at hQexp ⊢ <;> linarith only [hQexp]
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
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith only [hβ])
    have hInv : gap⁻¹ = g_coeff⁻¹ * h ^ (-(β / 2)) := by
      rw [hgap_eq, mul_inv, Real.rpow_neg hh.le]
    rw [hInv]; dsimp only [C_gap_inv]; nlinarith only [hGe1]
  have hdw_eq : d_val / w_val = C_dw * h ^ α_dw := by
    cases isBand1
    · dsimp only [d_val, w_val, C_dw, α_dw]
      rw [hd0_eq]
      have hdiv : h ^ (e / 2) / (33 * h ^ (e / 2 - e / 640) / 128) =
          (128 / 33) * (h ^ (e / 2) / h ^ (e / 2 - e / 640)) := by ring
      rw [hdiv, ← Real.rpow_sub hh]; congr 2; ring
    · dsimp only [d_val, w_val, C_dw, α_dw]
      rw [hd1_eq, hd0_eq, one_mul, ← Real.rpow_sub hh]; congr 1; ring
  have hwb_le : w_val / w_big_val ≤ h ^ α_wb := by
    cases isBand1
    · dsimp only [w_val, α_wb]; rw [hw_big_eq]
      have hEq : (33 * h ^ (e / 2 - e / 640) / 128) / (66 * h ^ (e / 2 - e / 512)) =
          (1 / 256) * (h ^ (e / 2 - e / 640) / h ^ (e / 2 - e / 512)) := by ring
      rw [hEq, ← Real.rpow_sub hh]
      have hE : e / 2 - e / 640 - (e / 2 - e / 512) = e / 2560 := by ring
      rw [hE]
      have hPow : 0 ≤ h ^ (e / 2560) := Real.rpow_nonneg hh.le _
      linarith only [hPow]
    · dsimp only [w_val, α_wb]; rw [hd0_eq, hw_big_eq]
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
    · dsimp only [C_dw, α_dw]; exact h2 h hh hle2
    · dsimp only [C_dw, α_dw]; rw [one_mul]; exact Real.rpow_le_one hh.le hh1 hβ.le
  have hd_le_w : d_val ≤ w_val := (div_le_one hw_pos).mp hdw_le1
  have hCoarseW : Real.sqrt (h ^ e) ≤ w_val := by
    cases isBand1
    · exact hCoarseLeW0
    · exact le_rfl
  have h8w_le_t : 8 * w_val ≤ t := by
    cases isBand1
    · dsimp only [w_val, t]; linarith only [Real.rpow_nonneg hh.le (e / 2 - e / 640)]
    · calc
        8 * Real.sqrt (h ^ e) ≤ 8 * (33 * h ^ (e / 2 - e / 640) / 128) :=
          mul_le_mul_of_nonneg_left hCoarseLeW0 (by norm_num)
        _ ≤ t := by dsimp only [t]; linarith only [Real.rpow_nonneg hh.le (e / 2 - e / 640)]
  have h8w_le_wbig : 8 * w_val ≤ w_big_val := by
    have ht_le_tbig : t ≤ t_big := by
      dsimp only [t, t_big]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith only [he])) (by norm_num)
    dsimp only [w_big_val]; linarith only [h8w_le_t, ht_le_tbig]
  have hw_le1 : w_val ≤ 1 := hw_le_wbig.trans hw_big_le1
  have hd_le1 : d_val ≤ 1 := hd_le_w.trans hw_le1
  have hstep_le_d : step_val ≤ d_val :=
    mul_le_of_le_one_right hd_pos.le (Real.rpow_le_one hh.le hh1 hβ.le)
  have hδ_le1 : δ_site ≤ 1 := Real.rpow_le_one hh.le hh1 (by linarith only [he, hβ])
  have hδ_le_d2 : δ_site ≤ d_val ^ 2 := by
    cases isBand1
    · dsimp only [δ_site, d_val]
      rw [Real.sq_sqrt (Real.rpow_nonneg hh.le e)]
      exact Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith only [hβ])
    · dsimp only [δ_site, d_val]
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
        rw [← Real.rpow_add hh]; congr 2; ring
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
    · dsimp only [α_dw, C_dw, ν] at hCutExp ⊢
      have hPowLe : h ^ ((N_cut : ℝ) * (β / 2)) ≤ h ^ ((S_ord : ℝ) * (e / 640)) :=
        Real.rpow_le_rpow_of_exponent_ge hh hh1 hCutExp.le
      have hCge1 : (1 : ℝ) ≤ (128 / 33 : ℝ) ^ S_ord := one_le_pow₀ (by norm_num)
      calc
        h ^ ((N_cut : ℝ) * (β / 2)) ≤ 1 * h ^ ((S_ord : ℝ) * (e / 640)) := by linarith only [hPowLe]
        _ ≤ (128 / 33 : ℝ) ^ S_ord * h ^ ((S_ord : ℝ) * (e / 640)) :=
          mul_le_mul_of_nonneg_right hCge1 (Real.rpow_nonneg hh.le _)
    · dsimp only [α_dw, C_dw, ν] at hCutExp ⊢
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
      rw [div_div_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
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
        (Real.rpow_le_rpow_of_exponent_ge hh hh1 (by linarith only [hα_dw_sub])) (by positivity)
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
        _ ≤ 1 * δ_site ^ (-3 / 2 : ℝ) := mul_le_mul_of_nonneg_right (h15 h hh hle15) (Real.rpow_nonneg (by positivity) _)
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
      conv_lhs => rw [← Real.rpow_one h]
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

/-! ## Section 3: Generic Pre-State Single-Band Transport Pack & Post-State Executor -/

section SingleBandPack

universe uM uL

private lemma site_atlas_window_prices_eq {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    {atlas : BufferedScalarAtlas L n M} {geometry : MixedPriceGeometry atlas}
    {site : MixedPhysicalSite Reg L n M}
    (hatlas : site.atlas = atlas) (hwin : site.window = geometry.window) :
    (∀ J, normalMeanChartPrice site J =
      returnedVelocityChartPrice (atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside J) J) ∧
    (∀ N, site.atlas.returnedVelocityTransition site.window site.closed site.inside N =
      atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside N) ∧
    (∀ N, site.atlas.integerPacketTransitionCost site.window site.closed site.inside N =
      atlas.integerPacketTransitionCost geometry.window geometry.closed geometry.inside N) ∧
    (∀ N, gaussianProjectionFactor site.atlas site.window site.closed site.inside N =
      gaussianProjectionFactor atlas geometry.window geometry.closed geometry.inside N) := by
  cases site
  dsimp only at hatlas hwin
  subst hatlas
  subst hwin
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private lemma purchasedNormalRowBounds_mono_order {n k : ℕ} {M : Type uM} {S : Type}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
    {N : NormalMeanChart S k F e σ} {met : S ≃L[ℝ] StrongDual ℝ S}
    {ord₁ ord₂ : ℕ} (hle : ord₁ ≤ ord₂) {room : Set (E n)} {t B I : ℝ}
    (h : PurchasedNormalRowBounds N met ord₂ room t B I) :
    PurchasedNormalRowBounds N met ord₁ room t B I := by
  refine ⟨h.1, fun v hv Z hZ => ?_⟩
  obtain ⟨hR, hD, hF⟩ := h.2 v hv Z hZ
  exact ⟨⟨hR.1, fun m hm => hR.2 m (hm.trans hle)⟩,
    ⟨hD.1, fun m hm => hD.2 m (hm.trans hle)⟩,
    ⟨hF.1, fun m hm => hF.2 m (hm.trans hle)⟩⟩

lemma weightedJetBound_mono_order_set {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {w : Pos} {S₁ S₂ : Set (E n)} (hS : S₁ ⊆ S₂)
    {f : E n → V} {B : ℝ} (h : WeightedJetBound N₂ w S₂ f B) :
    WeightedJetBound N₁ w S₁ f B :=
  ⟨h.1, fun k hk x hx => h.2 k (hk.trans hN) x (hS hx)⟩

lemma weightedJetBound_mono_width {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} {w₁ w₂ : Pos} (hw : (w₁ : ℝ) ≤ (w₂ : ℝ)) {S : Set (E n)}
    {f : E n → V} {B : ℝ} (h : WeightedJetBound N w₂ S f B) :
    WeightedJetBound N w₁ S f B :=
  ⟨h.1, fun k hk x hx =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ w₁.property.le hw k) (norm_nonneg _)).trans (h.2 k hk x hx)⟩

lemma weightedJetBound_mono_order_scale {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {w₁ w₂ : Pos} (hw : (w₁ : ℝ) ≤ (w₂ : ℝ)) {S : Set (E n)}
    {f : E n → V} {B : ℝ} (h : WeightedJetBound N₂ w₂ S f B) :
    WeightedJetBound N₁ w₁ S f B :=
  weightedJetBound_mono_width hw (weightedJetBound_mono_order_set hN Subset.rfl h)

private lemma sheetLaw_mass_bounds_of_shape {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    {Hh : L → Type*} {site : MixedPhysicalSite Reg L n M} {o : L}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)} {a_scale : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site o j₀
      (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : Hh o) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : Hh o) k => nativeSamplingUnitBall k)) a_scale xm)
    (arity : Fin R.packet.count → ℕ)
    (hShape : R.packet.arity = fun j => arity j + 1)
    {arityCap : ℕ} (hArLe : ∀ j, arity j ≤ arityCap)
    {m_mass M_mass : ℝ}
    (hMassAll : ∀ d ≤ arityCap,
      let m_d := (compactMaterialHaar (nativeRadialBody (nativeSamplingUnitBall d))
        (nativeRadialLaw (volume : Measure (NativeMarkSource 96 d)))).real Set.univ
      m_mass ≤ m_d ∧ m_d ≤ M_mass)
    (j : Fin R.packet.count) :
    m_mass ≤ (R.packet.sheetLaw j).real Set.univ ∧
    (R.packet.sheetLaw j).real Set.univ ≤ M_mass ∧
    IsFiniteMeasure (R.packet.sheetLaw j) ∧ (R.packet.sheetLaw j) Set.univ ≠ 0 := by
  have hj : R.packet.arity j = arity j + 1 := congrFun hShape j
  have hSpec := nativeRadialHaar_sheet_spec (arity j)
  have hBd := hMassAll (arity j) (hArLe j)
  have hAux (k : ℕ) (hk : k = arity j + 1) :
      let ν := compactMaterialHaar
        (nativeRadialBodies (fun (_ : Hh o) m => nativeSamplingUnitBall m) (R.packet.sheet j) k)
        (nativeRadialLaws (fun (_ : Hh o) m => (volume : Measure (NativeMarkSource 96 m))) (R.packet.sheet j) k)
      m_mass ≤ ν.real Set.univ ∧ ν.real Set.univ ≤ M_mass ∧ IsFiniteMeasure ν ∧ ν Set.univ ≠ 0 := by
    subst hk
    exact ⟨hBd.1, hBd.2, hSpec.2.1, hSpec.2.2.1⟩
  exact hAux (R.packet.arity j) hj

private lemma uniform_window_tensorSection_overlap_all {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    (atlas : BufferedScalarAtlas L n M) (geometry : MixedPriceGeometry atlas) (J : ℕ) :
    ∃ C_ov : ℝ, 1 ≤ C_ov ∧
      ∀ j ≤ J, ∀ (center : L → E n) (scale : Pos), (scale : ℝ) ≤ 1 →
      ∀ (s b : L) (T : TensorSection (I := 𝓘(ℝ, E n)) (M := M)),
        let es := nativeChart (atlas.chart s) (center s) scale
        let eb := nativeChart (atlas.chart b) (center b) scale
        let obsB := tsupport (nativeOuterCutoff (atlas.supportCutoff b) (center b) scale)
        ContDiffOn ℝ ∞ (chartTensorField es T) es.target →
        closure {x : M | T x ≠ 0} ⊆ geometry.window s →
        ∀ (δ : Pos), (δ : ℝ) ≤ 1 → ∀ (L_jet : ℝ),
          WeightedJetBound j δ es.target (chartTensorField es T) L_jet →
          WeightedJetBound j δ obsB (chartTensorField eb T) (C_ov * L_jet) := by
  classical
  choose cAt hc1 hAt using fun j : Fin (J + 1) =>
    exists_uniform_window_tensorSection_overlap_weightedJetBound atlas geometry j.val
  have hne : (Finset.univ : Finset (Fin (J + 1))).Nonempty := ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
  let C_ov : ℝ := Finset.univ.sup' hne cAt
  have hCov1 : 1 ≤ C_ov := (hc1 ⟨0, Nat.succ_pos _⟩).trans (Finset.le_sup' cAt (Finset.mem_univ _))
  refine ⟨C_ov, hCov1, fun j hj center scale hsc s b T es eb obsB hSm hSupp δ hδ1 L_jet hL => ?_⟩
  let jF : Fin (J + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hRaw := hAt jF center scale hsc s b T hSm hSupp δ hδ1 L_jet hL
  have hCle : cAt jF ≤ C_ov := Finset.le_sup' cAt (Finset.mem_univ jF)
  exact ⟨mul_nonneg (zero_le_one.trans hCov1) hL.1, fun k hk z hz =>
    (hRaw.2 k hk z hz).trans (mul_le_mul_of_nonneg_right hCle hL.1)⟩

/-- **Generic Pre-State Single-Band Transport Pack & Post-State Executor (`exists_singleBand_transport_pack`)**:
Invoked identically for Band 0 (`isBand1 = false`) and Band 1 (`isBand1 = true`) at any stage
`stage ≥ 0`! Aggregates EVERY pure Stage-A/B/C transport price and returns:
- pure pre-state `(C_mean_coeff, B_mean_hi, attCoeff, bandCap)` (`0 < bandCap < 1`), AND
- the post-state executor chaining `band_room_pack_of_uniform_prices` +
  `run_band_transport_with_elected_rules` (with `C_att = 1`!) for ANY reached partition `E₀`! -/
theorem exists_singleBand_transport_pack
    (isBand1 : Bool) {n q : ℕ} {M : Type uM} {L : Type uL}
    {J_grid : Type*} {S_grid F_sp : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L] [Fintype J_grid] [DecidableEq J_grid]
    [NormedAddCommGroup S_grid] [InnerProductSpace ℝ S_grid] [FiniteDimensional ℝ S_grid]
    [NormedAddCommGroup F_sp] [NormedSpace ℝ F_sp]
    -- Fixed installation (`cbk`, `bank`, `atlas`, `geometry`)
    {pos : 0 < n} (hDimS : Module.finrank ℝ (StressCoordinateModel n) = (criticalDim n - n) + n)
    {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw_i : inv.Inputs → M → ℝ} {z_i : NativeInteger n pos Nmin} {m_i : MasterChoices n}
    {ρ_i sf_i : OldLine n → M → ℝ} {θ_i : Fin 2 → M → ℝ}
    {d_i ds_i : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε_i δ_i : ℝ}
    {C_i : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code_i : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f_i : M → ReferenceAmbient n} {weight_i : Fin 4 → M → ℝ}
    {weak_i : Fin 4 → M → ReferenceAmbient n} {fields_i : ReferencePulseFields (f := f_i) weight_i weak_i}
    {g_i : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B_i : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray_i : NativePhysicalSprayAt inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i (f := f_i)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B_i}
    {parameter_i : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {names : Fin (criticalDim n - n) ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M} (geometry : MixedPriceGeometry atlas)
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)}
    {chart : L → M} {r δ₁ : ℝ} {δpos : 0 < δ₁}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g_i)
      (spray := spray_i) (fields := fields_i) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart idx) j₀ g_i
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
          (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart idx) j₀ g_i
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hr : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk hr).Anchors δ₁ δpos δhalf)
    (hsmoothShape : ∀ i : L, ContinuousOn
      (fun p => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
        (originalCutoffBody atlas chart i)))
    (hsmoothJet : ∀ i : L, ContinuousOn
      (fun p => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ (Prod.fst p))
      (nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
        (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart i) j₀ g_i
        (originalCutoffBody atlas chart i)))
    (j_grid : S_grid ≃ₗ[ℝ] SymmetricSquare (E n))
    (β_grid : Module.Basis J_grid ℝ (StrongDual ℝ (E n))) (basis_grid : Module.Basis J_grid ℝ F_sp)
    -- Stage parameters & band orders
    (stage dv sheetsCap arityCap slots D_max : ℕ) (hslots : 0 < slots) (c_exp : Pos)
    (K J_obs J_neu N_Y m_prim S_ord Q_ord P_quad N_quad N_cut N_geo : ℕ)
    (hK : 1 ≤ K) (hObsLeNeu : J_obs ≤ J_neu)
    (hObsOrd : quarticFeedbackBase m_prim (nativeGridFeedbackDepth n stage) 0 + 2 ≤ J_obs)
    (hNY : N_Y ≤ J_obs)
    (hQuadLeNeu : max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1) ≤ J_neu + 1)
    (hQord : max (J_obs + 1) (m_prim + 3) ≤ Q_ord)
    (hNgeo :
      let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
      let Q_data := max (J_neu + K + 2) Q_quad
      max (max (max (S_ord + 2 + Q_data) (Q_ord + Q_data)) (S_ord + m_prim)) (J_neu + K + 2) ≤ N_geo)
    (hNquad : (2 : ℝ) < (N_quad : ℝ) * (twoBandStageAPar n stage dv c_exp).β)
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
    -- Pure Stage-A/B/C geometric & sub-ball constants
    (cG G₀ H₀ B_row I_row B_demand M₀_raw γ_cone slowFee₂ c_sub_min c_gap_min M_H_mat c_U : ℝ)
    (hcG : 0 < cG) (hG₀ : 0 ≤ G₀) (hH₀ : 0 ≤ H₀)
    (hBrow0 : 0 ≤ B_row) (hIrow0 : 0 ≤ I_row) (hBdem0 : 0 ≤ B_demand)
    (hM0 : 0 ≤ M₀_raw) (hγ : 0 < γ_cone) (hSlow2 : 0 ≤ slowFee₂)
    (hcSub : 0 < c_sub_min) (hcSubHalf : c_sub_min ≤ 1 / 2) (hcGap : 0 < c_gap_min)
    (hMHmat : 0 < M_H_mat) (hcU : 0 < c_U)
    (hCbkRat : ∀ (o : L) (room : cbk.rooms o true) (k : (cbk.template o true room).centers),
      let T := cbk.template o true room; let cell := T.cell k; let src := T.source k.val
      let Out := E (criticalDim n - n)
      let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) × (Out →L[ℝ] Out) =>
        (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart o) j₀ w.1)) q,
             outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart o) j₀ w.1)) q))
      (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
        ∀ w', dist w' (nominal z_anc.val) ≤ r / 2 →
          ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            let pt := (w', cell.sectionPoint w' + scale • t)
            ∀ r' c' : Fin n, ‖(α • cell.hessian pt) r' c'‖ ≤ M_H_mat) ∧
      (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions Out, z_anc ∈ T.window k →
        ∀ w', dist w' (nominal z_anc.val) ≤ r / 2 →
          (∃ R_inv : Out →L[ℝ] StressCoordinateModel n, w'.2.1.comp R_inv = ContinuousLinearMap.id ℝ Out ∧ ‖R_inv‖ ≤ I_row) →
          ∀ scale ∈ Icc (0 : ℝ) (r / 2), ∀ t ∈ nativeSamplingUnitBall cell.d, ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
            let pt := (w', cell.sectionPoint w' + scale • t)
            let ξ := src.chart (1, cell.angle pt)
            let pair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
              w'.2.1 w'.2.2 ξ (cell.right pt) (cell.left pt)
            let G := α • phaseRowGram pair.1 pair.2
            ∀ v : EuclideanSpace ℂ (Fin 2), c_U * ‖v‖ ^ 2 ≤ (star (fun l => v l) ⬝ᵥ G *ᵥ (fun l => v l)).re)) :
    let par := twoBandStageAPar n stage dv c_exp
    let e := blockExponent stage
    let β := par.β
    let countRate : ℝ≥0 := transportOccCountCoeff (n := n) M L sheetsCap slots
    let loss_cov : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨β, par.beta_pos.le⟩
    ∃ (C_mean_coeff : ℝ) (B_mean_hi : ℝ≥0) (attCoeff : ℕ → ℕ → ℝ) (bandCap : Pos),
      0 ≤ C_mean_coeff ∧ (bandCap : ℝ) < 1 ∧ (∀ N_att P_mom : ℕ, 1 ≤ attCoeff N_att P_mom) ∧
      ∀ (site : MixedPhysicalSite Reg L n M) (rim : MaterialPhaseCollar site.atlas site.window)
        (hatlas : site.atlas = atlas) (hwin : site.window = geometry.window)
        (hScaleSmall : (site.scale : ℝ) ≤ 1)
        (hm : 0 < site.slope) (hm1 : site.slope ≤ 1)
        (hExp : site.exponent = e + 2 * β)
        (hAmpLe : site.amplitude ≤ (bandCap : ℝ))
        (phase : Reg → M → ℝ) (wave : Reg → ℝ)
        (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
        (hCostMov : (3 : ℝ) ≤ (rawCost.meanMovement 0 : ℝ))
        (hCostErr : (3 : ℝ) ≤ (rawCost.meanError 0 : ℝ))
        (hCostMean : C_mean_coeff ≤ ((rawCost.mean 0).coefficient : ℝ))
        (T_dem : symTensorSubmodule n M)
        (V_aux Z_aux : MixedPhysicalWeight Reg n M)
        {own : M → L}
        (R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀
          (registeredStressCoordinateMetric n)
          (nativeRadialLaws (fun (_ : nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own xm)) j₀ g_i
              (originalCutoffBody atlas chart (own xm))) k => (volume : Measure (NativeMarkSource 96 k))))
          (nativeRadialBodies (fun (_ : nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
              (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own xm)) j₀ g_i
              (originalCutoffBody atlas chart (own xm))) k => nativeSamplingUnitBall k))
          ((r / 2) * site.amplitude ^ (β / 2)) xm)
        (E₀ : ReachedGaussianPartition R)
        (trace : ∀ i : ↥E₀.labels, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R i.val) true)
        (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
        (hShape : ∀ i : ↥E₀.labels, (R i.val).packet.arity = fun j => arity i j + 1)
        (hCntPos : ∀ i : ↥E₀.labels, 0 < (R i.val).packet.count)
        (hCntLe : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheetsCap)
        (hArityLe : ∀ i j, arity i j ≤ arityCap)
        (hDimLe : ∀ i : ↥E₀.labels, Module.finrank ℝ (radialMomentAmbient (arity i)) ≤ D_max),
        let h := site.amplitude
        let t : ℝ := (1 + 32 : ℝ) * h ^ (e / 2 - e / 640)
        let t_big : ℝ := (1 + 32 : ℝ) * h ^ (e / 2 - e / 512)
        let w : Pos := if isBand1
          then ⟨Real.sqrt (h ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive e)⟩
          else ⟨33 * h ^ (e / 2 - e / 640) / 128, by have := Real.rpow_pos_of_pos site.positive (e / 2 - e / 640); positivity⟩
        let d : Pos := if isBand1
          then ⟨Real.sqrt (h ^ (e + 2 * β)), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          else ⟨Real.sqrt (h ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive e)⟩
        let r_step : Pos := ⟨(d : ℝ) * h ^ β, mul_pos d.property (Real.rpow_pos_of_pos site.positive β)⟩
        let w_big : Pos := ⟨2 * t_big, by dsimp only [t_big]; have := Real.rpow_pos_of_pos site.positive (e / 2 - e / 512); positivity⟩
        let ρ_sub : ℝ := (c_sub_min / 2) * h ^ (β / (4 * ((D_max : ℝ) + 1)))
        let gap : ℝ := c_gap_min * ((r / 2) * h ^ (β / 2))
        E₀.PhysicalBumps R w →
        (∀ x, E₀.width x ≤ 16 * (w : ℝ)) →
        (∀ i : ↥E₀.labels, 4 * (w : ℝ) ≤ E₀.width i.val) →
        (∀ p : M, ∃ i : ↥E₀.labels, p ∈ (site.chart (own i.val)).source ∧
          dist (site.chart (own i.val) p) (R i.val).center < 2 * (w : ℝ)) →
        (∀ i : ↥E₀.labels, (R i.val).packet.window = ball (R i.val).center t) →
        (∀ i : ↥E₀.labels, (R i.val).packet.window ⊆ site.obs (own i.val)) →
        (∀ o : L, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o) →
        (∀ i : ↥E₀.labels, PurchasedNormalRowBounds (R i.val).normal (registeredStressCoordinateMetric n) N_geo
          (R i.val).packet.window t B_row I_row) →
        (∀ i : ↥E₀.labels,
          WeightedJetBound N_geo w_big (closedBall (R i.val).center (w_big : ℝ)) (R i.val).normal.row B_row ∧
          WeightedJetBound N_geo w_big (closedBall (R i.val).center (w_big : ℝ)) (fderiv ℝ (R i.val).normal.row) B_row ∧
          WeightedJetBound N_geo w_big (closedBall (R i.val).center (w_big : ℝ)) (R i.val).normal.frame 2) →
        (∀ o : L, ∀ z ∈ site.obs o, ∀ v : E n,
          cG * ‖v‖ ^ 2 ≤ ‖fderiv ℝ (site.G ∘ ((site.chart o).symm : E n → M)) z v‖ ^ 2) →
        (∀ o : L, ∀ m ≤ N_geo, ∀ z ∈ site.obs o,
          (w : ℝ) ^ m * ‖iteratedFDeriv ℝ (m + 1) (site.G ∘ ((site.chart o).symm : E n → M)) z‖ ≤ G₀) →
        (∀ i : ↥E₀.labels,
          ForcingJet N_geo w (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ)))
            (ShapeResponse.rawHessian (site.G ∘ ((site.chart (own i.val)).symm : E n → M))) H₀) →
        (∀ b : L, ContDiffOn ℝ ∞ (chartTensorField (site.chart b) T_dem.val) (site.chart b).target) →
        (∀ b : L, WeightedJetBound (J_neu + K) w (site.obs b)
          (chartTensorField (site.chart b) T_dem.val) B_demand) →
        ∀ (m₂ : ↥E₀.labels → ℕ) (slots₂ : ∀ i : ↥E₀.labels, Fin (m₂ i) ≃ Fin (R i.val).packet.count),
        (∀ i : ↥E₀.labels, ∀ z ∈ (R i.val).packet.window, ‖(R i.val).packet.templateRaw (slots₂ i) z‖ ≤ M₀_raw) →
        (∀ i : ↥E₀.labels, ∀ z ∈ (R i.val).packet.window, ∀ a : Fin (m₂ i), ∀ u : E n, ‖u‖ = 1 →
          ∃ qIdx, γ_cone / 2 ≤ inner ℝ (((R i.val).packet.templateRaw (slots₂ i) z a).2.1
            (((R i.val).packet.templateRaw (slots₂ i) z a).1 qIdx)) u) →
        (∀ i : ↥E₀.labels, WeightedJetBound (J_neu + K + 1) w (R i.val).packet.window
          ((R i.val).packet.templateRaw (slots₂ i)) slowFee₂) →
        ∀ (t₀ : ∀ i : ↥E₀.labels, radialMomentAmbient (arity i)),
        (∀ i : ↥E₀.labels, t₀ i ∈ (1 / 2 : ℝ) • radialMomentBody (arity i)) →
        (∀ (i : ↥E₀.labels) (j_r : Fin (R i.val).packet.count),
          ∀ z ∈ ball (R i.val).center (8 * (w : ℝ)), ∀ u ∈ radialMomentBody (arity i),
          let hj : arity i j_r + 1 = (R i.val).packet.arity j_r := (congrFun (hShape i) j_r).symm
          let θ_u : nativeRadialBodies
              (fun (_ : nominalUnitChartCore basis₀ inv raw_i z_i m_i ρ_i sf_i θ_i d_i ds_i ε_i δ_i C_i code_i weight_i
                  (fun _ _ => 1) B_i parameter_i (fun a x => (fields_i.2.1 a x).2) (chart (own i.val)) j₀ g_i
                  (originalCutoffBody atlas chart (own i.val))) k => nativeSamplingUnitBall k)
              ((R i.val).packet.sheet j_r) ((R i.val).packet.arity j_r) :=
            ⟨castMarkSource hj ((t₀ i + c_sub_min • u) j_r), by
              cases hj
              exact (convex_half_subBall_mapsTo (radialMomentBody_and_haar_spec (arity i)).2.1
                (interior_subset (radialMomentBody_and_haar_spec (arity i)).2.2.1) (‹∀ i, t₀ i ∈ _› i) hcSub hcSubHalf).1
                u ‹u ∈ _› j_r (mem_univ j_r)⟩
          let field := (R i.val).packet.original j_r
          let p_r := (z, field.offset z + ((r / 2) * h ^ (β / 2)) • θ_u.val)
          let pair_r := nativePhysicalPair (R i.val).normal.stress ((R i.val).normal.metric z) (R i.val).packet.basis
            ((R i.val).normal.row z) (fderiv ℝ (R i.val).normal.row z)
            (field.frequency p_r) (field.angular.right p_r) (field.angular.left p_r)
          let U_r := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian p_r)) pair_r.1
          ∀ u₁ ≤ 3 * S_ord + n, ∀ v₁ ≤ 3 * S_ord + n,
            gap ≤ |((u₁ : ℝ) + 1) * spectralPlus (gramCross U_r) (gramDet U_r) +
              ((v₁ : ℝ) + 1) * spectralMinus (gramCross U_r) (gramDet U_r)|) →
        ∀ (node_all : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i r_step), Fin slots → radialMomentBody (arity v.1))
          (pack_all : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i r_step),
            RadialFixedMomentPacket (arity v.1) P_quad slots)
          (_hNodePull : ∀ v l, (node_all v l).val = t₀ v.1 + ρ_sub • ((pack_all v).rule.node l).val)
          (pack_def : ∀ i : ↥E₀.labels, RadialFixedMomentPacket (arity i) P_quad slots)
          (tag : ℕ → Reg) (_hTagInj : Injective tag)
          (src : Fin (Fintype.card (Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i r_step))),
              Fin 1 × Fin slots)) → FixedGaussianMaterial site)
          (keyOwner : Reg → L) (keyCenter : Reg → E n) (keyScale : Reg → Pos),
          let lay := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i r_step))), Fin 1 × Fin slots
          let index := fun i : ↥E₀.labels => (Fintype.equivFin (E₀.chargedGridIndex R i r_step)).symm
          let roomOf := fun u : Fin (Fintype.card lay) => ((Fintype.equivFin lay).symm u).1.1
          let pickOf := fun u : Fin (Fintype.card lay) => index (roomOf u) ((Fintype.equivFin lay).symm u).1.2
          let slotOf := fun u : Fin (Fintype.card lay) => ((Fintype.equivFin lay).symm u).2.2
          (∀ u : Fin (Fintype.card lay),
            (src u).source = own (roomOf u).val ∧
            (src u).center = physicalLatticeSite (r_step : ℝ) (pickOf u).2.val ∧
            (src u).frequency =
              ((R (roomOf u).val).packet.original (pickOf u).1).frequency
                (physicalLatticeSite (r_step : ℝ) (pickOf u).2.val,
                 ((R (roomOf u).val).packet.original (pickOf u).1).offset (physicalLatticeSite (r_step : ℝ) (pickOf u).2.val) +
                   (R (roomOf u).val).packet.samplingRadius •
                     ((R (roomOf u).val).packet.key (pickOf u).1
                       (radialMomentCommonRead (R (roomOf u).val).packet.sheet (R (roomOf u).val).packet.arity
                         (arity (roomOf u)) (hShape (roomOf u)) (node_all ⟨roomOf u, pickOf u⟩ (slotOf u)))).val) ∧
            keyOwner (tag u.val) = own (roomOf u).val ∧
            keyCenter (tag u.val) = physicalLatticeSite (r_step : ℝ) (pickOf u).2.val ∧
            keyScale (tag u.val) = d ∧
            wave (tag u.val) = (d : ℝ) ^ 2 ∧
            phase (tag u.val) = rimAffineOfMat rim (src u)) →
          ∀ (τ : ℝ),
          let live := site.withMaterialPhases phase wave
          let meanRate₀_hi : ForcingSeedRate := ⟨B_mean_hi, 0⟩
          ∃ (W : MixedPhysicalWeight Reg n M) (cover : MixedPrimaryCover live W)
            (md : MaterialGridMeanData (q := q) j_grid β_grid basis_grid ({ site with demand := T_dem }) phase wave stage m_prim
              rawRates rawCost W V_aux Z_aux 0)
            (emb : Fin W.weight.count → Fin (Fintype.card lay)),
            Injective emb ∧
            W.weight.mean = 0 ∧
            (∀ u, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (W.weight.imagField u)) ∧
            (∀ u, W.label u = Finsupp.single (tag (emb u).val) 1 ∧
              cover.primary u = tag (emb u).val ∧
              cover.source u = own (roomOf (emb u)).val ∧
              cover.body u ⊆ (site.chart (cover.source u)).target ∧
              (site.chart (cover.source u)).symm '' cover.body u ⊆ site.window (cover.source u) ∧
              cover.body u ⊆ closedBall (R (roomOf (emb u)).val).center (4 * (w : ℝ)) ∩
                closedBall (src (emb u)).center (Real.sqrt (n : ℝ) * ((d : ℝ) * (2 / h ^ β)))) ∧
            cover.countRate = countRate ∧ cover.loss = loss_cov ∧
            KeyCenteredSupport site keyOwner keyCenter (2 * Real.sqrt (n : ℝ) * (d : ℝ) * h ^ (-β)) W ∧
            (∀ b z, z ∈ site.obs b →
              Nonempty (QuarticWeightPrices 0 (0 : TensorSection (I := 𝓘(ℝ, E n)) (M := M)) W.weight site.reference
                (site.chart b) z m_prim (Real.sqrt h) site.σ h site.δ 1 1)) ∧
            (∀ b z, z ∈ site.obs b →
              Nonempty (Stage0MarginPrices W.weight site.reference (site.chart b) z m_prim
                site.σ h site.δ 1 1 (1 / 80 : ℝ))) ∧
            (∀ b z, h * md.value b z ≤ (1 : ℝ) * (h ^ ((1 : ℝ) - (0 : ℝ)) * live.δ ^ (-3 / 2 : ℝ))) ∧
            (∀ b z, z ∈ site.obs b → ∃ mf : ℝ, meanRate₀_hi.Pays h site.δ τ 1 mf ∧
              ∀ k ≤ N_Y, (w : ℝ) ^ k *
                ‖iteratedFDeriv ℝ (k + 1) ((finiteNormalMean Finset.univ md.summands).field ∘
                  ((live.chart b).symm : E n → M)) z‖ ≤ mf) ∧
            (∀ (N_att P_mom : ℕ), N_att + 1 ≤ Q_ord → ∀ (rate_target : ForcingSeedRate),
              attCoeff N_att P_mom ≤ (rate_target.coefficient : ℝ) →
              (loss_cov : ℝ) ≤ (rate_target.loss : ℝ) * τ →
              ∀ (key : Reg) (b : L) (z : E n), z ∈ site.obs b →
                LetterAttenuatedVelocityWindow live W b N_att P_mom d rate_target τ 0
                  keyOwner keyCenter keyScale key 1 z) := by
  classical
  intro par e β countRate loss_cov
  have hn1 : 1 ≤ n := pos
  -- 1. Pure Stage-A cutoffs, partition/guard & uniform overlap prices
  let χ : E n → ℝ := fun y => stageCutoffBump n y
  have hχSpec := stageCutoffBump_spec n
  have compactχ : HasCompactSupport χ := hχSpec.1
  have smoothχ : ContDiff ℝ ∞ χ := hχSpec.2.1
  have plateauχ : ∀ y : E n, ‖y‖ < 1 → χ y = 1 := hχSpec.2.2.1
  have hχSupp : tsupport χ ⊆ closedBall (0 : E n) 2 := hχSpec.2.2.2
  obtain ⟨B_η, hBη0, hEtaAll⟩ := exists_roomEtaBump_price n (J_neu + K + 2)
  obtain ⟨B_p, B_g, hBp0, hBg0, hPartAll⟩ := smallMaterialBump_partition_and_guard_prices atlas geometry (J_neu + K + 2)
  obtain ⟨C_ov, hCov1, hOvAll⟩ := uniform_window_tensorSection_overlap_all atlas geometry (J_neu + K)
  -- 2. Finite `cbk` cokernel, box & ground-stress oscillation/jet bounds
  obtain ⟨c_pd, M_ξ, _M_br, M_ll, hc_pd, hMξPos, _, hMllPos, hCbkBox, hCbkIntr⟩ :=
    cbk_halfRadius_cokernel_and_box_bounds hDimS cbk hsmoothShape hsmoothJet
  obtain ⟨c_intr, hcIntr, hCbkCokAll⟩ := hCbkIntr I_row hIrow0
  obtain ⟨C_osc, B_raw_col, hCosc0, hBraw0, hCbkColAll⟩ :=
    cbk_halfRadius_groundStress_lip_and_jets cbk hsmoothShape hsmoothJet I_row B_row hIrow0 hBrow0 (J_neu + K + 1)
  -- 3. Room kernel-projector, graph, dual-frame, synthesis & segment prices
  let Q_quad := max (P_quad + 1 + J_obs) (J_obs + N_quad + n + 1)
  let Q_data := max (J_neu + K + 2) Q_quad
  let N_j := max (S_ord + 2 + Q_data) (S_ord + m_prim)
  obtain ⟨M_P, M_dP, M_incl, P₁_dual, hMP0, hMdP0, hMincl0, hP10, hKerDualAll⟩ :=
    exists_room_kernelPart_graph_and_dual_jets (n := n) (k := criticalDim n - n) (M := M)
      (registeredStressCoordinateMetric n) (registeredStressCoordinateMetric_positive n)
      N_j I_row B_row (1 + I_row * B_row) hIrow0 hBrow0 (by positivity)
  let R₀_syn : ℝ := (∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖) * B_row
  obtain ⟨E_syn, hEsyn0, hSynAll⟩ :=
    normalSynthesisMap_jet_of_normalMeanChart (n := n) (k := criticalDim n - n) (M := M) («ι» := L)
      j₀ N_geo B_row R₀_syn (1 + I_row) 2 1 hBrow0 (by dsimp only [R₀_syn]; positivity) (by linarith only [hIrow0]) (by norm_num) zero_le_one
  obtain ⟨C₀_seg, hC0seg0, hSegAll⟩ :=
    exists_room_stressArrays_segment_bound (n := n) (k := criticalDim n - n) (M := M) (κ := Fin n)
      j₀ S_ord m_prim ((n : ℝ) * M_H_mat) c_pd M_ξ M_P M_dP M_incl cG G₀ H₀
      (by positivity) hc_pd hMξPos.le hMP0 hMdP0 hMincl0 hcG hG₀ hH₀
  -- 4. Two-pass uniform quadrature, angular norm, mass, slow-jet & continuum-transport prices
  let D₀ := 3 * S_ord
  let cap := n * (D₀ + 1)
  let Uidx := Fin (S_ord + 1) × Fin 3
  let Slot := Fin (Fintype.card (NativeFrozenSlot Uidx n cap Q_ord))
  obtain ⟨M_ang, m_mass, M_mass, _, _, hMang1, hmMassPos, hMmass1, _, _, hMassAll, hAngQuadDummy⟩ :=
    exists_uniform_subBall_quadrature_and_angNorm_prices (n := n) (J := Slot) (M := M) («ι» := L)
      χ compactχ smoothχ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord)
      1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) 1 hc_pd (7 / 2 : ℝ) (by norm_num) (c_pd / 2) (half_pos hc_pd)
      P_quad N_quad J_obs sheetsCap arityCap
  let C_ratio : ℝ := max 1 (M_ang / c_gap_min)
  have hCrat1 : 1 ≤ C_ratio := le_max_left 1 _
  obtain ⟨L_hx, L_slow, hLhx1, hLslow0, hCbkSlowAll⟩ :=
    cbk_halfRadius_pullback_slow_jets cbk hsmoothShape hsmoothJet Q_data D_max B_row C_ratio hBrow0 (zero_le_one.trans hCrat1)
  obtain ⟨C_hist, M_c_box, L_q, M_room_1, E_str, R_pad, C_env, C_tr, P_prof_B, C_att_B,
      hChist1, _hMc0, _hLq1, hMr10, hRpadPos, hCenv0, hCtr0, hPprofPos, hCattPos,
      hUnifHist, hUnifHom, hUnifProj, hUnifTr, hUnifProf⟩ :=
    exists_uniform_angDim_transport_prices (n := n) (k := criticalDim n - n) (M := M) («ι» := L)
      (Module.finBasis ℝ (StressCoordinateModel n)) j₀
      S_ord Q_ord Q_quad (J_neu + K + 1) 1 m_prim N_cut (max (J_obs + 1) (m_prim + 3)) D_max
      χ compactχ smoothχ plateauχ 2 (by norm_num) hχSupp
      ((n : ℝ) * M_H_mat) c_pd M_ξ L_hx L_slow M_P M_dP M_incl C_ratio cG G₀ H₀ E_syn C₀_seg P₁_dual
      c_intr c_U B_η B_g
      (by positivity) hc_pd hMξPos.le hLhx1 hLslow0 hMP0 hMdP0 hMincl0 (zero_le_one.trans hCrat1)
      hcG hG₀ hH₀ hEsyn0 hC0seg0 hP10 hcIntr hcU hBη0 hBg0
  obtain ⟨_, _, _, A_quad, E_quad, _, _, _, hAq0, hEq0, _, hQuadAll⟩ :=
    exists_uniform_subBall_quadrature_and_angNorm_prices (n := n) (J := Slot) (M := M) («ι» := L)
      χ compactχ smoothχ frozenCoordinate (nativeSlotPowers (J := Uidx) cap Q_ord)
      1 1 M_ξ ((n : ℝ) * M_H_mat) c_pd ((n : ℝ) * M_H_mat) M_c_box hc_pd (7 / 2 : ℝ) (by norm_num) (c_pd / 2) (half_pos hc_pd)
      P_quad N_quad J_obs sheetsCap arityCap
  -- 5. Uniform room sub-ball mean prices, `B_σ_cap`, `C_sqrt`, `B_pos`, and pre-state output fees
  obtain ⟨reserve_m, hResPos, hRoomMeanAt⟩ :=
    exists_uniform_room_subBall_mean_prices (V := StrongDual ℝ (StressCoordinateModel n))
      n n sheetsCap (max (M₀_raw / m_mass + 1) M₀_raw) (γ_cone / (4 * M_mass)) (div_pos hγ (by positivity))
  obtain ⟨C_wt, C_gram, C_off, C_resp, hCwt0, hCgram0, hCoff0, hCresp0, hRoomMeanSpec⟩ :=
    hRoomMeanAt (J_neu + K + 1) (max 1 (max B_raw_col slowFee₂)) (le_max_left 1 _)
  let C_scale : ℝ := reserve_m * (1 + ‖integerFeedbackStressRead j₀‖ * B_demand)
  have hCscale0 : 0 ≤ C_scale := by dsimp only [C_scale]; positivity
  let J_max := J_neu + K + 1
  let C_S : ℝ := (2 : ℝ) ^ (2 * J_max) * B_p * C_gram * ‖integerFeedbackStressRead j₀‖
  let B_base : ℝ := C_scale * C_wt
  let B_σ_cap : ℝ := B_base + 2 * C_S * (B_demand + B_base)
  have hBσCap0 : 0 ≤ B_σ_cap := by dsimp only [B_σ_cap, B_base, C_S]; positivity
  let M_room : ℝ := B_σ_cap * M_room_1
  have hMroom0 : 0 ≤ M_room := mul_nonneg hBσCap0 hMr10
  obtain ⟨C_sqrt, hCsqrt0, hSqrtAll⟩ := exists_sqrt_on_floor_price n (J_neu + 1) B_σ_cap hBσCap0
  let B_force_base : ℝ := ‖normalMeanStressReader j₀‖ * ((2 : ℝ) ^ (2 * J_max) * C_scale * B_g ^ 2 * C_off)
  let B_force_step : ℝ := ‖normalMeanStressReader j₀‖ * ((2 : ℝ) ^ (2 * J_max) * B_p * C_resp * ‖integerFeedbackStressRead j₀‖)
  let B_force_max_cap : ℝ := max B_force_base (B_force_step * (B_demand + B_base))
  let α_src : ℝ := ((‖integerFeedbackStressRead j₀‖ + 1) * (I_row + 1))⁻¹
  let R_row_sum : ℝ := ∑ l : Fin (criticalDim n - n), ‖physicalNormalColumnRead j₀ l‖ * B_row
  let B_pos : ℝ := normalMeanGeometryPrice n J_neu α_src R_row_sum 2 * B_force_max_cap
  have hRrow0 : 0 ≤ R_row_sum := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) hBrow0
  have hBforceCap0 : 0 ≤ B_force_max_cap := le_max_of_le_left (by dsimp only [B_force_base]; positivity)
  have hBpos0 : 0 ≤ B_pos :=
    mul_nonneg (normalMeanGeometryPrice_nonneg hRrow0 (by norm_num)) hBforceCap0
  let chartMean := returnedVelocityChartPrice
    (atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside J_neu) J_neu
  let B_tot_mean : ℝ := (((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * ((chartMean : ℝ) * B_pos)
  have hBtot0 : 0 ≤ B_tot_mean := by dsimp only [B_tot_mean]; positivity
  let B_mean_hi : ℝ≥0 := ⟨B_tot_mean, hBtot0⟩
  let M_mag : ℝ := (2 : ℝ) ^ (J_neu + 1) * B_g * C_sqrt
  let C_att_tot (N_att P_mom : ℕ) : ℝ := C_att_B N_att P_mom + C_env (N_att + 1) P_mom
  let chartAtt (N_att : ℕ) := returnedVelocityChartPrice
    (atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside N_att) N_att
  let attCoeff (N_att P_mom : ℕ) : ℝ :=
    max 1 (max (countRate : ℝ) 1 * ((chartAtt N_att : ℝ) * (M_mag * C_att_tot N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ))))
  let T_pk := atlas.integerPacketTransitionCost geometry.window geometry.closed geometry.inside (m_prim + 2)
  let P_tr_val : ℝ := packetTransitionPrice T_pk (m_prim + 2) *
    spatialPrimaryNativePrice (m_prim + 2) M_ξ (P_prof_B + C_env (m_prim + 3) 0)
  let Q_str_val : ℝ := (gaussianProjectionFactor atlas geometry.window geometry.closed geometry.inside m_prim : ℝ) * (E_str : ℝ)
  -- 6. Single pre-state amplitude ceiling `bandCap < 1` via `exists_singleBand_transport_caps`
  have hCenvObs0 : 0 ≤ C_env (J_obs + 1) 0 := hCenv0 (J_obs + 1) ((le_max_left _ _).trans hQord) 0
  obtain ⟨hεPos, hε1, hε2, bandCap, hCapLt1, hCapsAll⟩ :=
    exists_singleBand_transport_caps isBand1 n stage dv D_max hn1 c_exp
      sheetsCap (physicalMaterialOverlap (n := n) M L) K J_obs J_neu S_ord Q_ord P_quad N_quad N_cut
      hK hNquad hKneu hPquad hSexp hCutExp hQexp
      r c_sub_min c_gap_min C_ratio M_ang M_mass M₀_raw γ_cone C_osc
      B_row I_row M_P M_ll c_intr B_p B_g C_gram C_wt C_tr C_ov C_scale B_demand
      C_hist R_pad P_prof_B (C_env (J_obs + 1) 0) M_ξ A_quad E_quad M_room C_sqrt
      P_tr_val Q_str_val B_tot_mean (countRate : ℝ)
      hr hcSub hcSubHalf hcGap hCrat1 hMmass1 hγ hcIntr
      hBp0 hBg0 hCgram0 hCwt0 hCtr0 (zero_le_one.trans hCov1) hCscale0 hBdem0 hChist1
      hRpadPos hPprofPos hCenvObs0 hMξPos.le hAq0 hEq0 hMroom0 hCsqrt0
      hBrow0 hIrow0 hMP0 hMllPos.le hCosc0 hM0 hBtot0
      ‖integerFeedbackStressRead j₀‖ (norm_nonneg _) m_prim
  refine ⟨B_tot_mean, B_mean_hi, attCoeff, bandCap, hBtot0, hCapLt1, fun _ _ => le_max_left 1 _, ?_⟩
  -- 7. Post-state execution for ANY reached partition `E₀`
  intro site rim hatlas hwin hScaleSmall hm hm1 hExp hAmpLe phase wave rawRates rawCost
    hCostMov hCostErr hCostMean T_dem V_aux Z_aux own R E₀ trace arity hShape hCntPos hCntLe hArityLe hDimLe
    h t t_big w d r_step w_big ρ_sub gap hBumps hWidthLe hWidthGe hCover2 hWinEq hWinObs hObsWin
    hPaidRow hBigJets hGram hPosG hRawHess hDemandSm hDemandJet m₂ slots₂ hRawNorm hRawMargin hRawJet
    t₀ ht₀ hSubBallRes node_all pack_all hNodePull pack_def tag hTagInj src keyOwner keyCenter keyScale
    lay index roomOf pickOf slotOf hSrcMatch τ live meanRate₀_hi
  obtain ⟨⟨hw1', hdw', hstepd', hd1', hwwbig', hwbig1', hw2t', hδd2', hδw', hδd', hSqrtδw',
      hδ1', hCoarseW', hwInvδ', hgap1', h8wt', h8wwbig'⟩,
    ⟨hOsc1', hOscCone', hRatioGap', hPair', hCok', hPcl', hCutReach', hCutAnn', hPad', hPadBig',
      hTailEnv1', hRatio'⟩,
    ⟨hCRθ1', hContr', hPosCap', hPaidPos0, hMean1Val0, hPaidErr0, hVelAbs0, hErrAbs0⟩⟩ :=
    hCapsAll h site.positive hAmpLe
  have hSiteδ : site.δ = h ^ (e + 2 * β) := by
    change site.amplitude ^ site.exponent = _; rw [hExp]
  have hLiveδ : live.δ = h ^ (e + 2 * β) := hSiteδ
  have hwVal : (w : ℝ) = if isBand1 then Real.sqrt (h ^ e) else 33 * h ^ (e / 2 - e / 640) / 128 := by
    cases isBand1 <;> rfl
  have hdVal : (d : ℝ) = if isBand1 then Real.sqrt (h ^ (e + 2 * β)) else Real.sqrt (h ^ e) := by
    cases isBand1 <;> rfl
  have hPriceEqs := site_atlas_window_prices_eq hatlas hwin
  -- Instantiate `partSq`, `guard`, and `η_room`
  obtain ⟨partSq, guard, hPartSpec⟩ := hPartAll hatlas hwin hScaleSmall R E₀ w hBumps hCover2
  have hEtaSpec (i : ↥E₀.labels) := hEtaAll (R i.val).center w
  have hBall8Win (i : ↥E₀.labels) : ball (R i.val).center (8 * (w : ℝ)) ⊆ (R i.val).packet.window := by
    rw [hWinEq i]; exact ball_subset_ball (by rw [hwVal]; exact h8wt')
  have hBall8Big (i : ↥E₀.labels) : ball (R i.val).center (8 * (w : ℝ)) ⊆ closedBall (R i.val).center (w_big : ℝ) :=
    (ball_subset_ball (by rw [hwVal]; exact h8wwbig')).trans ball_subset_closedBall
  have hRowBig (i : ↥E₀.labels) : WeightedJetBound N_geo w_big (ball (R i.val).center (8 * (w : ℝ))) (R i.val).normal.row B_row :=
    weightedJetBound_mono_order_set le_rfl (hBall8Big i) (hBigJets i).1
  have hDerBig (i : ↥E₀.labels) : WeightedJetBound N_geo w_big (ball (R i.val).center (8 * (w : ℝ))) (fderiv ℝ (R i.val).normal.row) B_row :=
    weightedJetBound_mono_order_set le_rfl (hBall8Big i) (hBigJets i).2.1
  have hFrBig (i : ↥E₀.labels) : WeightedJetBound N_geo w_big (ball (R i.val).center (8 * (w : ℝ))) (R i.val).normal.frame 2 :=
    weightedJetBound_mono_order_set le_rfl (hBall8Big i) (hBigJets i).2.2
  -- Cokernel closeness & projector closeness from `norm_sub_le_of_weightedJet1`
  have hNj1 : 1 ≤ N_j := by dsimp only [N_j, Q_data]; omega
  have hNjLeGeo : N_j ≤ N_geo := by
    have h1 := hNgeo; dsimp only [N_j, Q_data, Q_quad] at h1 ⊢; omega
  have hCloseCok (i : ↥E₀.labels) (z : E n) (hz : z ∈ ball (R i.val).center (8 * (w : ℝ))) :
      ‖(R i.val).normal.row z - (R i.val).normal.row (R i.val).center‖ *
        ‖metricRowRightInverse ((R i.val).normal.metric (R i.val).center) ((R i.val).normal.row (R i.val).center)‖ ≤
          min (1 / 8 : ℝ) (Real.sqrt (c_intr / (288 * (M_ll ^ 2 + 1)))) := by
    have hRow1 : WeightedJetBound 1 w_big (ball (R i.val).center (8 * (w : ℝ))) (R i.val).normal.row B_row :=
      weightedJetBound_mono_order_set (hNj1.trans hNjLeGeo) Subset.rfl (hRowBig i)
    have hDiff := norm_sub_le_of_weightedJet1 (convex_ball _ _) isOpen_ball
      ((R i.val).normal.rowSmooth.mono ((hBall8Win i).trans (R i.val).packet.inDomain)) hRow1
      (mem_ball_self (by positivity)) hz
    have hDist : ‖z - (R i.val).center‖ ≤ 8 * (w : ℝ) := by
      simpa only [mem_ball, dist_eq_norm] using (mem_ball.mp hz).le
    have hMetEq : (R i.val).normal.metric (R i.val).center = registeredStressCoordinateMetric n :=
      congrFun (R i.val).metric_eq _
    have hInv : ‖metricRowRightInverse ((R i.val).normal.metric (R i.val).center) ((R i.val).normal.row (R i.val).center)‖ ≤ I_row := by
      rw [hMetEq]; exact ((hPaidRow i).1 (R i.val).center (hBall8Win i (mem_ball_self (by positivity)))).2.2.1
    have h1 : ‖(R i.val).normal.row z - (R i.val).normal.row (R i.val).center‖ ≤ (B_row / (w_big : ℝ)) * (8 * (w : ℝ)) :=
      hDiff.trans (mul_le_mul_of_nonneg_left hDist (div_nonneg hBrow0 w_big.property.le))
    exact (mul_le_mul h1 hInv (norm_nonneg _) (by positivity)).trans (by rw [hwVal]; exact hCok')
  have hGeoJets :
      ∀ (i : ↥E₀.labels),
        let D_Obig := restrictNormalMeanChartToSiteG site (own i.val) (R i.val).normal
          (ball (R i.val).center (8 * (w : ℝ))) isOpen_ball ((hBall8Win i).trans (R i.val).packet.inDomain)
          (closure (ball (R i.val).center (4 * (w : ℝ)))) isCompact_closure
          (by rw [closure_ball _ (by positivity)]; exact closedBall_subset_ball (by linarith [w.property]))
        let graph := purchasedGlobalKernelGraph D_Obig (R i.val).center (ball (R i.val).center (8 * (w : ℝ)))
          isOpen_ball (mem_ball_self (by positivity)) Subset.rfl
          (fun z hz => (hCloseCok i z hz).trans_lt (by linarith only [hε1]))
        ForcingJet N_j w_big (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ)))
          (fun x => metricKernelProjection (registeredStressCoordinateMetric n) ((R i.val).normal.row x)) M_P ∧
        ForcingJet N_j w_big (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ)))
          (fderiv ℝ (fun x => metricKernelProjection (registeredStressCoordinateMetric n) ((R i.val).normal.row x))) M_dP ∧
        ForcingJet Q_data w_big (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ)))
          graph.inclusion M_incl ∧
        (∀ (z₀ : E n) (_hz₀ : z₀ ∈ ball (R i.val).center (8 * (w : ℝ)))
          (basisZ : Module.Basis (Fin n) ℝ ((R i.val).normal.row z₀).ker),
          (∀ a : Fin n, ‖(basisZ.coord a).toContinuousLinearMap‖ ≤ 1 + I_row * B_row) →
          ∃ dual : Fin n → E n → StrongDual ℝ (StressCoordinateModel n),
            (∀ a, ContDiffOn ℝ ∞ (dual a) (ball (R i.val).center (8 * (w : ℝ)))) ∧
            (∀ y ∈ ball (R i.val).center (8 * (w : ℝ)), ∀ t : StressCoordinateModel n,
              t - metricRowRightInverse (InnerProductSpace.toDual ℝ (StressCoordinateModel n)).toContinuousLinearEquiv
                ((R i.val).normal.row y) ((R i.val).normal.row y t) =
                ∑ a, dual a y t • materialKernelRows D_Obig z₀ basisZ y a) ∧
            ∀ (obs : Pos), (obs : ℝ) ≤ (w_big : ℝ) → ∀ x ∈ ball (R i.val).center (8 * (w : ℝ)),
              ∀ a : Fin n, ∀ t : StressCoordinateModel n,
                ForcingJet m_prim obs (ball (R i.val).center (8 * (w : ℝ))) {x} (fun y => dual a y t) (‖t‖ * P₁_dual)) ∧
        (∀ (z : E n) (_hz : z ∈ ball (R i.val).center (8 * (w : ℝ)))
          (basisZ : Module.Basis (Fin n) ℝ ((R i.val).normal.row z).ker),
          (∀ a : Fin n, ‖(basisZ a : StressCoordinateModel n)‖ ≤ M_incl) →
          ∀ (H₀ : Matrix (Fin n) (Fin n) ℂ) (hSymm : H₀.transpose = H₀) (hPos : (phaseImaginaryWeight H₀).PosDef)
            (ξ₀ : StrongDual ℝ (E n)),
            (WithLp.toLp 2 (fun rc : Fin n × Fin n => H₀ rc.1 rc.2), ξ₀) ∈ compactHessXi n ((n : ℝ) * M_H_mat) c_pd M_ξ →
            let W := physicalCoframe H₀ hSymm hPos
            let Tw := (physicalStressArrays (R i.val).normal.stress (site.G ∘ ((site.chart (own i.val)).symm : E n → M))
              (materialKernelRows D_Obig z basisZ) ξ₀).inCoframe W (nativeRoot H₀)
            ∀ x ∈ ball (R i.val).center (8 * (w : ℝ)),
              Tw.Segment m_prim S_ord 1 (W z) (primaryNormalized 1 (W z) d (W x)) d w C₀_seg) := by
    intro i D_Obig graph
    obtain ⟨hPFJ, hDFJ, hInclFJ, hDualAt⟩ := hKerDualAll D_Obig (ball (R i.val).center (8 * (w : ℝ))) isOpen_ball
      (R i.val).center (mem_ball_self (by positivity)) Subset.rfl (fun x _ => congrFun (R i.val).metric_eq x)
      w_big hwbig1'
      (weightedJetBound_mono_order_set hNjLeGeo Subset.rfl (hRowBig i))
      (weightedJetBound_mono_order_set hNjLeGeo Subset.rfl (hDerBig i))
      (fun x hx => ((hPaidRow i).1 x (hBall8Win i hx)).2.2.1)
      (fun z hz => (hCloseCok i z hz).trans (by linarith only [hε1]))
    have hQdataLeNj : Q_data ≤ N_j := by dsimp only [N_j]; omega
    have hSmLeNj : S_ord + m_prim ≤ N_j := le_max_right _ _
    have hmLeNj : m_prim ≤ N_j := (Nat.le_add_left _ _).trans hSmLeNj
    refine ⟨hPFJ, hDFJ, ⟨hInclFJ.smooth, hInclFJ.budget.1.of_le (by exact_mod_cast hQdataLeNj),
        weightedJetBound_mono_order_set hQdataLeNj Subset.rfl hInclFJ.budget.2⟩,
      fun z₀ hz₀ basisZ hCoordBd => ?_, fun z hz basisZ hBasBd H₀ hSymm hPos ξ₀ hHX W Tw x hx => ?_⟩
    · have hPclose (y : E n) (hy : y ∈ ball (R i.val).center (8 * (w : ℝ))) :
          ‖metricKernelProjection (registeredStressCoordinateMetric n) ((R i.val).normal.row y) -
            metricKernelProjection (registeredStressCoordinateMetric n) ((R i.val).normal.row z₀)‖ * (2 * M_P + 1) ≤ 1 / 2 := by
        have hP1 := weightedJetBound_mono_order_set hNj1 Subset.rfl hPFJ.budget.2
        have hDiff := norm_sub_le_of_weightedJet1 (convex_ball _ _) isOpen_ball hPFJ.smooth hP1 hz₀ hy
        have hDist : ‖y - z₀‖ ≤ 16 * (w : ℝ) := by
          have h1 : dist y (R i.val).center < 8 * (w : ℝ) := mem_ball.mp hy
          have h2 : dist z₀ (R i.val).center < 8 * (w : ℝ) := mem_ball.mp hz₀
          rw [← dist_eq_norm]
          linarith only [dist_triangle_right y z₀ (R i.val).center, h1, h2]
        have h3 : ‖metricKernelProjection (registeredStressCoordinateMetric n) ((R i.val).normal.row y) -
            metricKernelProjection (registeredStressCoordinateMetric n) ((R i.val).normal.row z₀)‖ ≤
            (M_P / (w_big : ℝ)) * (16 * (w : ℝ)) :=
          hDiff.trans (mul_le_mul_of_nonneg_left hDist (div_nonneg hMP0 w_big.property.le))
        exact (mul_le_mul_of_nonneg_right h3 (by linarith only [hMP0])).trans (by rw [hwVal]; exact hPcl')
      obtain ⟨dual, hDualSm, hDualExp, hDualJet⟩ := hDualAt z₀ hz₀ basisZ hCoordBd hPclose
      refine ⟨dual, hDualSm, hDualExp, fun obs hObsW x hx a t' => ?_⟩
      have hJ := hDualJet obs hObsW x hx a t'
      exact ⟨hJ.smooth, hJ.budget.1.of_le (by exact_mod_cast hmLeNj),
        weightedJetBound_mono_order_set hmLeNj Subset.rfl hJ.budget.2⟩
    · have hBase := room_base_sourcePrices_and_shapeSource site (own i.val) j₀ (registeredStressCoordinateMetric n)
        (R i.val).normal (R i.val).tensor_eq (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)))
        (ball (R i.val).center (4 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ))) (R i.val).packet.window
        isOpen_ball isOpen_ball (ball_subset_ball (by linarith [w.property]))
        (by rw [closure_ball _ (by positivity)]; exact closedBall_subset_ball (by linarith [w.property]))
        isCompact_closure ((hBall8Win i).trans (R i.val).packet.inDomain) (hBall8Win i)
        (closedBall (R i.val).center (2 * (w : ℝ))) (isCompact_closedBall _ _)
        (closedBall_subset_ball (by linarith [w.property])) J_neu N_geo
        (by have := hNgeo; dsimp only at this; omega) w w (by rw [hwVal]; exact hw1')
        (by rw [hwVal]; exact hw2t') (by rw [hwVal]; exact hw2t')
        (hPaidRow i) hBrow0 hIrow0 hcG hG₀ hEsyn0
        (fun z' hz' => hGram (own i.val) z' (hWinObs i (hBall8Win i hz')))
        (fun m' hm' z' hz' => hPosG (own i.val) m' hm' z' (hWinObs i (hBall8Win i hz')))
        (fun D' hDj Ω Z opΩ hZ hΩdom hGeo' hRow' => hSynAll site (own i.val) w (by rw [hwVal]; exact hw1') cG G₀ D' hDj Ω Z opΩ hZ hΩdom hGeo' hRow')
      have hSmLeGeo : S_ord + m_prim ≤ N_geo := hSmLeNj.trans hNjLeGeo
      have hGeoSm : PhysicalSourceRowGeometry j₀ site.slope (site.G ∘ ((site.chart (own i.val)).symm : E n → M))
          D_Obig.frame (fun _ => ContinuousLinearMap.id ℝ (E (criticalDim n - n)))
          (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ))) w w (S_ord + m_prim) cG G₀ R₀_syn (1 + I_row) 2 1 :=
        { hBase.2.2.2.1 with
          position := fun k hk => hBase.2.2.2.1.position k (hk.trans hSmLeGeo)
          rows := fun k h1 h2 => hBase.2.2.2.1.rows k h1 (h2.trans hSmLeGeo)
          frameJets := fun k hk => hBase.2.2.2.1.frameJets k (hk.trans hSmLeGeo) }
      have hHessSm : ForcingJet (S_ord + m_prim) w (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ)))
          (ShapeResponse.rawHessian (site.G ∘ ((site.chart (own i.val)).symm : E n → M))) H₀ :=
        ⟨(hRawHess i).smooth, (hRawHess i).budget.1.of_le (by exact_mod_cast hSmLeGeo),
          weightedJetBound_mono_order_set hSmLeGeo Subset.rfl (hRawHess i).budget.2⟩
      have hP_w : ForcingJet (S_ord + m_prim) w (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ)))
          (fun y => metricKernelProjection (registeredStressCoordinateMetric n) (D_Obig.row y)) M_P :=
        ⟨hPFJ.smooth, hPFJ.budget.1.of_le (by exact_mod_cast hSmLeNj),
          weightedJetBound_mono_width (by rw [hwVal]; exact hwwbig')
            (weightedJetBound_mono_order_set hSmLeNj Subset.rfl hPFJ.budget.2)⟩
      have hD_w : ForcingJet (S_ord + m_prim) w (ball (R i.val).center (8 * (w : ℝ))) (ball (R i.val).center (8 * (w : ℝ)))
          (fderiv ℝ (fun y => metricKernelProjection (registeredStressCoordinateMetric n) (D_Obig.row y))) M_dP :=
        ⟨hDFJ.smooth, hDFJ.budget.1.of_le (by exact_mod_cast hSmLeNj),
          weightedJetBound_mono_width (by rw [hwVal]; exact hwwbig')
            (weightedJetBound_mono_order_set hSmLeNj Subset.rfl hDFJ.budget.2)⟩
      exact hSegAll hm hm1 D_Obig (R i.val).tensor_eq (registeredStressCoordinateMetric n)
        (ball (R i.val).center (8 * (w : ℝ))) isOpen_ball Subset.rfl (fun y _ => congrFun (R i.val).metric_eq y)
        w d (by rw [hwVal]; exact hw1') R₀_syn (1 + I_row) 2 1 hGeoSm hHessSm hP_w hD_w
        z hz basisZ hBasBd H₀ hSymm hPos ξ₀ hHX x hx
        (fun s' hs' => (convex_ball (R i.val).center (8 * (w : ℝ))).segment_subset hz hx
          (by rw [segment_eq_image']; exact ⟨s', hs', rfl⟩))
  -- 8. Run `band_room_pack_of_uniform_prices`
  have hScaleGap : ((r / 2) * h ^ (β / 2)) * M_ang ≤ C_ratio * gap := by
    have h1 : M_ang / c_gap_min ≤ C_ratio := le_max_right 1 _
    have h2 : M_ang ≤ C_ratio * c_gap_min := (div_le_iff₀ hcGap).mp h1
    dsimp only [gap]
    calc
      (r / 2) * h ^ (β / 2) * M_ang ≤ (r / 2) * h ^ (β / 2) * (C_ratio * c_gap_min) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C_ratio * (c_gap_min * ((r / 2) * h ^ (β / 2))) := by ring
  have hRoomPack := band_room_pack_of_uniform_prices cbk hr bank hsmoothShape hsmoothJet
    site hm hm1 R E₀ trace arity hShape D_max hDimLe
    w d r_step w_big (β / 2) (half_pos par.beta_pos).le
    (by rw [hwVal]; exact hw1') (by rw [hwVal, hdVal]; exact hdw') (by rw [hwVal]; exact hwwbig')
    K J_obs J_neu m_prim S_ord Q_ord P_quad N_quad 1 N_cut hQuadLeNeu
    χ compactχ smoothχ plateauχ 2 (by norm_num) hχSupp
    guard (fun i z => roomEtaBump n ((w : ℝ)⁻¹ • (z - (R i.val).center))) B_g B_η hBg0 hBη0
    (fun i => ⟨hPartSpec.2.2.2.2.2.2.1 i, hPartSpec.2.2.2.2.2.2.2.1 i, hPartSpec.2.2.2.2.2.2.2.2.1 i,
      hPartSpec.2.2.2.2.2.2.2.2.2.2.1 i⟩)
    (fun i => hEtaSpec i) hBall8Win hWinObs hObsWin
    t B_row I_row cG G₀ H₀ (by rw [hwVal]; exact hw2t') hBrow0 hIrow0 hcG hG₀ hH₀
    N_geo hNgeo hPaidRow hRowBig hDerBig hFrBig hGram hPosG hRawHess
    M₀_raw γ_cone slowFee₂ hM0 hγ hSlow2 m₂ slots₂ hRawNorm hRawMargin hRawJet
    t₀ ht₀ c_sub_min ρ_sub gap hcSub hcSubHalf
    (by dsimp only [ρ_sub]; positivity)
    (by
      dsimp only [ρ_sub]
      have hPow1 : h ^ (β / (4 * ((D_max : ℝ) + 1))) ≤ 1 :=
        Real.rpow_le_one site.positive.le (hAmpLe.trans hCapLt1.le) (div_nonneg par.beta_pos.le (by positivity))
      exact mul_le_of_le_one_right (half_pos hcSub).le hPow1)
    (by dsimp only [gap]; positivity) hgap1' hSubBallRes
    M_ang m_mass M_mass M_H_mat c_pd M_ξ M_ll L_hx L_slow c_intr c_U C_osc B_raw_col
    C_ratio E_syn M_P M_dP M_incl P₁_dual C₀_seg C_hist M_c_box L_q M_room_1 C_tr R_pad B_σ_cap
    E_str C_env hmMassPos hMmass1 hMHmat hc_pd hMllPos.le hcIntr hCosc0 hBraw0 hEsyn0
    hMP0 hMincl0 hChist1 hCtr0 hBσCap0
    hOsc1' hOscCone' (by rw [hwVal]; exact hRatioGap') hScaleGap (by rw [hwVal, hdVal]; exact hPair')
    (by rw [hwVal, hdVal]; exact hPad')
    (min (1 / 8 : ℝ) (Real.sqrt (c_intr / (288 * (M_ll ^ 2 + 1))))) hεPos.le hε1 hε2 hCloseCok
    hGeoJets
    (fun o D' hDj Ω Z opΩ hZ hΩdom hGeo' hRow' => hSynAll site o w (by rw [hwVal]; exact hw1') cG G₀ D' hDj Ω Z opΩ hZ hΩdom hGeo' hRow')
    (fun o room k => ⟨fun z_anc hz w' hw' sc hsc t' ht' α hα => by
        obtain ⟨a1, a2, _, a4, a5, a6⟩ := hCbkBox o true room k z_anc hz w' hw' sc hsc t' ht' α hα
        exact ⟨a1, a2, a4, a5, a6⟩,
      hCbkCokAll o true room k⟩)
    hCbkRat
    (fun i room k z_anc hz stem hTube L_s α₀ L_α hLs hLα hSh hαM =>
      hCbkSlowAll (Module.finrank ℝ (radialMomentAmbient (arity i))) (hDimLe i) (own i.val) true room k
        z_anc hz stem (ball (R i.val).center (8 * (w : ℝ))) isOpen_ball w w_big
        (by rw [hwVal]; exact hwwbig') gap (by dsimp only [gap]; positivity)
        hgap1' (by rw [hwVal]; exact hRatioGap')
        (R i.val).normal.row ((R i.val).normal.rowSmooth.mono ((hBall8Win i).trans (R i.val).packet.inDomain))
        (weightedJetBound_mono_order_set (by have := hNgeo; dsimp only [Q_data, Q_quad] at this ⊢; omega) Subset.rfl (hRowBig i))
        (weightedJetBound_mono_order_set (by have := hNgeo; dsimp only [Q_data, Q_quad] at this ⊢; omega) Subset.rfl (hDerBig i))
        hTube (physicalLatticeSite (r_step : ℝ) (fun j => ⌊-((R i.val).center j / (r_step : ℝ))⌋))
        _ ((isOpen_ball.preimage (continuous_const.add (continuous_const.smul continuous_fst))).inter
          ((room_subBall_ang_open_nbhd (arity i) (ht₀ i) hcSub hcSubHalf (by dsimp only [ρ_sub]; positivity)
            (by dsimp only [ρ_sub]; exact mul_le_of_le_one_right (half_pos hcSub).le
              (Real.rpow_le_one site.positive.le (hAmpLe.trans hCapLt1.le) (div_nonneg par.beta_pos.le (by positivity))))).1.preimage continuous_snd))
        (fun _ hq => hq.1) 0 L_s α₀ L_α hLs hLα hSh hαM)
    (fun i room k => ⟨(hCbkColAll (own i.val) true room k).1, fun z_anc hz stem hTube =>
      (hCbkColAll (own i.val) true room k).2 z_anc hz stem (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) isOpen_ball w_big
        (R i.val).normal.row (R i.val).normal.frame
        ((R i.val).normal.rowSmooth.mono ((ball_subset_ball (by linarith [w.property])).trans ((hBall8Win i).trans (R i.val).packet.inDomain)))
        ((R i.val).normal.frameSmooth.mono ((ball_subset_ball (by linarith [w.property])).trans ((hBall8Win i).trans (R i.val).packet.inDomain)))
        (weightedJetBound_mono_order_set (by have := hNgeo; dsimp only at this; omega) (ball_subset_ball (by linarith [w.property])) (hRowBig i))
        (weightedJetBound_mono_order_set (by have := hNgeo; dsimp only at this; omega) (ball_subset_ball (by linarith [w.property])) (hDerBig i))
        (weightedJetBound_mono_order_set (by have := hNgeo; dsimp only at this; omega) (ball_subset_ball (by linarith [w.property])) (hFrBig i))
        hTube (fun x hx => ⟨_, ContinuousLinearMap.ext fun v => ((hPaidRow i).1 x (hBall8Win i (ball_subset_ball (by linarith [w.property]) hx))).2.1 v,
          ((hPaidRow i).1 x (hBall8Win i (ball_subset_ball (by linarith [w.property]) hx))).2.2.1⟩)⟩)
    (fun i j => sheetLaw_mass_bounds_of_shape (R i.val) (arity i) (hShape i) (hArityLe i) hMassAll j)
    (fun i => (hAngQuadDummy (R i.val).packet.count (hCntLe i) (arity i) (hArityLe i)).1)
    hUnifHist hUnifHom hUnifProj hUnifTr
  -- 9. Run `run_band_transport_with_elected_rules`
  have hCRθ1 :
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + h ^ (((1 : ℕ) : ℝ) * (β / 2))
      C_R * θ_eff ≤ 1 := by
    rw [hwVal, hdVal]; simpa only [Nat.cast_one] using hCRθ1'
  have hBposLe :
      let C_room := (sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_max + 1)) * B_g ^ 2) * C_tr
      let C_R := (physicalMaterialOverlap (n := n) M L : ℝ) * C_ov * C_room
      let θ_eff := (d : ℝ) / (w : ℝ) + ((d : ℝ) / (w : ℝ)) * (1 + gap⁻¹) + h ^ (((1 : ℕ) : ℝ) * (β / 2))
      let B₀ := B_demand + C_R * θ_eff * B_base
      let B_force_max := max B_force_base (B_force_step * B₀)
      2 ^ (J_neu + 1) * (2 ^ (J_neu + 1) * 2 * 1) *
        halfCoefficientJetBudget (J_neu + 1) α_src (‖bilinearEntries n‖ * R_row_sum) (‖bilinearEntries n‖ * B_force_max) ≤ B_pos := by
    intro C_room C_R θ_eff B₀ B_force_max
    have hB0Le : B₀ ≤ B_demand + B_base := by
      dsimp only [B₀]
      have h1 := mul_le_mul_of_nonneg_right hCRθ1 (mul_nonneg hCscale0 hCwt0)
      linarith only [h1]
    have hFmaxLe : B_force_max ≤ B_force_max_cap :=
      max_le_max le_rfl (mul_le_mul_of_nonneg_left hB0Le (by dsimp only [B_force_step]; positivity))
    have hEq : 2 ^ (J_neu + 1) * (2 ^ (J_neu + 1) * 2 * 1) *
        halfCoefficientJetBudget (J_neu + 1) α_src (‖bilinearEntries n‖ * R_row_sum) (‖bilinearEntries n‖ * B_force_max) =
        normalMeanGeometryPrice n J_neu α_src R_row_sum 2 * B_force_max := by
      unfold normalMeanGeometryPrice halfCoefficientJetBudget; ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hFmaxLe (normalMeanGeometryPrice_nonneg hRrow0 (by norm_num))
  have hPaidPos' :
      h * (((quarticFeedbackBase m_prim (nativeGridFeedbackDepth n stage) 0 + 3 : ℕ) : ℝ) *
        ((((K + 1) * physicalMaterialOverlap (n := n) M L : ℕ) : ℝ) * ((normalMeanChartPrice site J_neu : ℝ) * B_pos)) * (w : ℝ)⁻¹) ≤
        (rawCost.meanMovement 0 : ℝ) * (h ^ ((1 : ℝ) - 1 / 40) * live.δ ^ (-3 / 2 : ℝ)) := by
    rw [hPriceEqs.1 J_neu, hLiveδ]
    have h1 : h * (((quarticFeedbackBase m_prim (nativeGridFeedbackDepth n stage) 0 + 3 : ℕ) : ℝ) * B_tot_mean * (w : ℝ)⁻¹) ≤
        (3 : ℝ) * (h ^ ((1 : ℝ) - 1 / 40) * (h ^ (e + 2 * β)) ^ (-3 / 2 : ℝ)) := by
      rw [hwVal]; exact hPaidPos0
    exact h1.trans (mul_le_mul_of_nonneg_right hCostMov (by positivity))
  have hPaidErr' := by
    have h1 := hPaidErr0
    rw [← hwVal, ← hdVal] at h1
    simpa only [Nat.cast_one] using h1.trans (mul_le_mul_of_nonneg_right hCostErr (Real.rpow_nonneg site.positive.le _))
  obtain ⟨W, cover, md, emb, hEmbInj, hMean0, hImSm, hMeta, hCntEq, hLossEq, hKeySupp,
      hQP, hMarg, hMdVal, hMeanHi, hAtt⟩ :=
    run_band_transport_with_elected_rules (q := q) j₀ j_grid β_grid basis_grid site rim phase wave
      stage m_prim par rawRates rawCost T_dem V_aux Z_aux R E₀ arity hShape sheetsCap slots hslots hCntPos hCntLe
      w d r_step w_big (β / 2) (half_pos par.beta_pos).le rfl
      (by rw [hwVal]; exact hw1') (by rw [hwVal, hdVal]; exact hdw')
      (by rw [hdVal]; exact hstepd') (by rw [hdVal]; exact hd1')
      (by rw [hwVal]; exact hwwbig') (by rw [hSiteδ, hdVal]; exact hδd2')
      (by rw [hLiveδ, hwVal]; exact hδw') (by rw [hLiveδ, hdVal]; exact hδd')
      (by rw [hSiteδ, hwVal]; exact hSqrtδw') (by rw [hSiteδ]; exact hδ1')
      (by rw [hwVal]; exact hCoarseW') (by rw [hLiveδ, hwVal]; exact hwInvδ')
      hBumps hWidthLe hWidthGe K J_obs J_neu N_Y m_prim S_ord Q_ord P_quad N_quad 1 N_cut
      hK hObsLeNeu hObsOrd hNY hQuadLeNeu hQord
      χ compactχ smoothχ 2 (by norm_num) hχSupp (by rw [hdVal]; exact hCutReach')
      partSq guard B_p B_g hBp0 hBg0
      ⟨hPartSpec.1, hPartSpec.2.1, hPartSpec.2.2.1, hPartSpec.2.2.2.1, hPartSpec.2.2.2.2.1,
        fun i => weightedJetBound_mono_order_set (Nat.le_succ _) Subset.rfl (hPartSpec.2.2.2.2.2.1 i),
        hPartSpec.2.2.2.2.2.2.1, hPartSpec.2.2.2.2.2.2.2.1, hPartSpec.2.2.2.2.2.2.2.2.1,
        hPartSpec.2.2.2.2.2.2.2.2.2.1,
        fun i => weightedJetBound_mono_order_set (Nat.le_succ _) Subset.rfl (hPartSpec.2.2.2.2.2.2.2.2.2.2.1 i),
        hPartSpec.2.2.2.2.2.2.2.2.2.2.2.1, hPartSpec.2.2.2.2.2.2.2.2.2.2.2.2.1, hPartSpec.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      hBall8Win hWinObs hObsWin t B_row I_row cG G₀ E_syn (by rw [hwVal]; exact hw2t')
      hBrow0 hIrow0 hcG hG₀ hEsyn0 N_geo (by have := hNgeo; dsimp only at this; omega)
      hPaidRow hGram hPosG
      (fun o D' hDj Ω Z opΩ hZ hΩdom hGeo' hRow' => hSynAll site o w (by rw [hwVal]; exact hw1') cG G₀ D' hDj Ω Z opΩ hZ hΩdom hGeo' hRow')
      t₀ ρ_sub gap (by dsimp only [ρ_sub]; positivity) (by dsimp only [gap]; positivity)
      m_mass M_mass M₀_raw γ_cone slowFee₂ B_raw_col A_quad E_quad M_H_mat c_pd M_ξ
      C_hist M_c_box M_room C_tr R_pad P_prof_B B_σ_cap E_str C_env C_att_B
      C_wt C_gram C_off C_resp C_scale B_demand C_ov C_sqrt
      hAq0 hEq0 hc_pd hMξPos.le hChist1 hMroom0 hCtr0 hPprofPos hCenv0 hCattPos
      hCwt0 hCgram0 hCoff0 hCresp0 hCscale0 hBdem0 (zero_le_one.trans hCov1) hCsqrt0
      (by rw [hwVal, hdVal]; exact hCutAnn')
      (by rw [hwVal, hdVal]; exact hPad')
      (by rw [hwVal, hdVal]; exact hPadBig')
      (by rw [hwVal, hdVal]; exact hTailEnv1')
      (by
        dsimp only [B_σ_cap, B_base, C_S]
        have h1 : B_demand + ((physicalMaterialOverlap (n := n) M L : ℝ) * C_ov *
            ((sheetsCap : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * (J_neu + K + 2)) * B_g ^ 2) * C_tr)) *
            ((d : ℝ) / (w : ℝ) + (d : ℝ) / (w : ℝ) * (1 + gap⁻¹) + h ^ ((1 : ℝ) * (β / 2))) * (C_scale * C_wt) ≤
            B_demand + C_scale * C_wt := by
          have h2 := mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_one] using hCRθ1) (mul_nonneg hCscale0 hCwt0)
          linarith only [h2]
        nlinarith only [h1, hBp0, hCgram0, norm_nonneg (integerFeedbackStressRead j₀)])
      hRoomPack
      (fun i σ_tot amp hσSm hσPos hAmpSq hAmpZ q_ang hqSm hqWW hFjet L_at R_m R_def fit win =>
        let hQ := (hQuadAll (R i.val).packet.count (hCntLe i) (arity i) (hArityLe i)).2
          site (own i.val) ((radialMomentCoordEquiv (arity i)).symm (t₀ i)) ρ_sub (by dsimp only [ρ_sub]; positivity)
          (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) isOpen_ball (R i.val).center w d r_step
          ⟨h ^ (β / 2), Real.rpow_pos_of_pos site.positive _⟩
          (by rw [hdVal]; exact hstepd') (by rw [hwVal, hdVal]; exact hdw')
          (guard i) (hPartSpec.2.2.2.2.2.2.1 i) (hPartSpec.2.2.2.2.2.2.2.1 i) (hPartSpec.2.2.2.2.2.2.2.2.1 i)
          σ_tot amp hσSm hσPos hAmpSq hAmpZ q_ang hqSm hqWW M_room hMroom0 hFjet L_at R_m R_def fit win
        ⟨hQ.2.1, hQ.2.2.2⟩)
      (fun s m hm' center ρ_cut hρ1 tgt win => hUnifProf site s m hm' center d ρ_cut hρ1 tgt win)
      (fun count hPos' hLe' O opO raw hRaw hNorm hMarg' hSlow =>
        let hM := hRoomMeanSpec count hPos' hLe' O opO w w le_rfl raw hRaw hNorm hMarg'
          (fun j' hj1 hjN x hx => (hSlow j' hj1 hjN x hx).trans (le_max_right 1 _))
        ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1,
          fun m_sq hm0 hm1 x hx j H hH => hM.2.2.2.2.2 (‖integerFeedbackStressRead j₀‖ * B_demand) C_scale m_sq
            (by positivity) le_rfl hm0 hm1 x hx j H hH⟩)
      hDemandSm hDemandJet
      (fun j hj s b T hSm hSupp δ hδ1 L' hL => by
        have hOv := hOvAll j hj site.center site.scale hScaleSmall s b T
        have hEqChart (o : L) : site.chart o = nativeChart (atlas.chart o) (site.center o) site.scale := by
          change nativeChart (site.atlas.chart o) _ _ = _; rw [hatlas]
        have hObsEq : site.obs b = tsupport (nativeOuterCutoff (atlas.supportCutoff b) (site.center b) site.scale) := by
          change tsupport (nativeOuterCutoff (site.atlas.supportCutoff b) _ _) = _; rw [hatlas]
        rw [hObsEq, hEqChart b]
        rw [hEqChart s] at hSm hL
        rw [hwin] at hSupp
        exact hOv hSm hSupp δ hδ1 L' hL)
      (by rw [hwVal, hdVal]; simpa only [Nat.cast_one] using hContr')
      (by rw [hwVal, hdVal]; simpa only [Nat.cast_one] using hPosCap')
      (fun i σ hSm hJet hFl => hSqrtAll (ball (R i.val).center ((7 / 2 : ℝ) * (w : ℝ))) isOpen_ball w σ hSm hJet hFl)
      node_all pack_all hNodePull pack_def tag hTagInj src keyOwner keyCenter keyScale hSrcMatch
      (by rw [hwVal, hdVal]; exact hRatio')
      B_pos hBpos0 hBposLe B_mean_hi τ hPaidPos' hPaidErr'
      (by rw [hPriceEqs.1 J_neu]; exact hCostMean)
      (by rw [hPriceEqs.1 J_neu]; exact le_of_eq (by dsimp only [B_mean_hi, B_tot_mean]; ring))
      (by rw [hPriceEqs.2.2.1 (m_prim + 2)]; exact hVelAbs0)
      (by rw [hPriceEqs.2.2.2 m_prim]; exact hErrAbs0)
  refine ⟨W, cover, md, emb, hEmbInj, hMean0, hImSm, hMeta, hCntEq, hLossEq, hKeySupp, hQP, hMarg, ?_, hMeanHi, ?_⟩
  · intro b z
    rw [hMdVal b z, hPriceEqs.1 J_neu, hLiveδ]
    rw [hwVal]; exact hMean1Val0
  · intro N_att P_mom hNatt rate_target hCoeff hLoss key b z hz
    have hChEq : returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside N_att) N_att =
        chartAtt N_att := by
      dsimp only [chartAtt]; rw [hPriceEqs.2.1 N_att]
    have hUnitNN : 0 ≤ (chartAtt N_att : ℝ) * (M_mag * C_att_tot N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ)) := by
      have hCenvN : 0 ≤ C_env (N_att + 1) P_mom := hCenv0 (N_att + 1) hNatt P_mom
      dsimp only [M_mag, C_att_tot]; positivity
    have hBound1 : (countRate : ℝ) * ((chartAtt N_att : ℝ) * (M_mag * C_att_tot N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ))) ≤
        (rate_target.coefficient : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left (countRate : ℝ) 1) hUnitNN).trans
        ((le_max_right 1 _).trans hCoeff)
    have hBound2 : (chartAtt N_att : ℝ) * (M_mag * C_att_tot N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ)) ≤
        1 * (rate_target.coefficient : ℝ) := by
      rw [one_mul]
      calc
        _ = 1 * ((chartAtt N_att : ℝ) * (M_mag * C_att_tot N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ))) := (one_mul _).symm
        _ ≤ max (countRate : ℝ) 1 * ((chartAtt N_att : ℝ) * (M_mag * C_att_tot N_att P_mom * (1 + (2 : ℝ) ^ N_att * M_ξ))) :=
            mul_le_mul_of_nonneg_right (le_max_right (countRate : ℝ) 1) hUnitNN
        _ ≤ attCoeff N_att P_mom := le_max_right 1 _
        _ ≤ (rate_target.coefficient : ℝ) := hCoeff
    exact hAtt N_att P_mom hNatt rate_target 1 (by rw [hChEq]; exact hBound1) hLoss (by rw [hChEq]; exact hBound2) key b z hz

end SingleBandPack

#print axioms stageCutoffBump_spec
#print axioms exists_roomEtaBump_price
#print axioms exists_singleBand_transport_caps
#print axioms exists_singleBand_transport_pack

end CriticalEmbedding.Feedback.Neon2MainBandSetup
