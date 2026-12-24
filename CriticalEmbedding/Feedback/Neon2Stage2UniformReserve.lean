import CriticalEmbedding.Coefficients.NativeMeasuredNormalCalibration
import CriticalEmbedding.Coefficients.NativeElectionRadialCharges
import CriticalEmbedding.Coefficients.NativePolarOperatorPrice
import CriticalEmbedding.Coefficients.NativeActiveMaterialPartition
import CriticalEmbedding.Convergence.PhysicalPricedQuarticChain
import CriticalEmbedding.Convergence.PhysicalCarrierObservationWindows
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets
import GlobalEmbedding.Paper.FinitePositiveSpanStability

/-! A common positive reserve over the possible room sheet counts. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge

open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

section Stage2Band1

private theorem stage2_signed_of_margin {n c : ℕ} (v : Fin c → E n) {r : ℝ} (hr : 0 < r)
    (hmargin : ∀ u : E n, ‖u‖ = 1 → ∃ j, r ≤ inner ℝ (v j) u) :
    ∀ u : E n, u ≠ 0 → ∃ j, 0 < inner ℝ (v j) u := by
  intro u hu
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hunit : ‖(‖u‖⁻¹ : ℝ) • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  obtain ⟨j, hj⟩ := hmargin _ hunit
  refine ⟨j, ?_⟩
  have hpos : 0 < ‖u‖⁻¹ * inner ℝ (v j) u := by
    simpa only [real_inner_smul_right] using hr.trans_le hj
  by_contra! hle
  exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hn).le hle) hpos

theorem exists_stage2_single_count_reserve (n c : ℕ) (hc : 0 < c)
    (M₀ γ : ℝ) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) :
    ∃ R_res : ℝ, 0 < R_res ∧
      ∀ (p : Fin c → E n), (∀ j, ‖p j‖ ≤ M₀ ^ 2) →
        (∀ u : E n, ‖u‖ = 1 → ∃ j, γ ≤ inner ℝ (p j) u) →
        ∀ (a : Fin c) (bound C : ℝ), 0 ≤ bound → R_res * (1 + bound) ≤ C →
          ∀ (vH : E n), ‖vH‖ ≤ M₀ * bound →
            (1 : ℝ) ≤ C * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) +
              inner ℝ (p a) ((matrixExponentialHessian p 0).inverse vH) := by
  classical
  letI : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  let W : Set (Fin c → E n) := {p | ∀ u : E n, u ≠ 0 → ∃ j, 0 < inner ℝ (p j) u}
  let K : Set (Fin c → E n) :=
    {p | (∀ j, ‖p j‖ ≤ M₀ ^ 2) ∧ ∀ u : E n, ‖u‖ = 1 → ∃ j, γ ≤ inner ℝ (p j) u}
  have hWopen : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hsign : ∀ u : E n, u ≠ 0 → ∃ j, 0 < inner ℝ u (p j) := fun u hu => by
      obtain ⟨j, hj⟩ := hp u hu
      exact ⟨j, by rwa [real_inner_comm]⟩
    obtain ⟨ε, r, hε, hr, hstab⟩ := finite_positive_span_stable p hsign
    filter_upwards [Metric.ball_mem_nhds p hε] with q hq
    have hdist : ‖q - p‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm] using hq
    have hclose (j : Fin c) : ‖q j - p j‖ ≤ ε := (norm_le_pi_norm (q - p) j).trans hdist.le
    exact stage2_signed_of_margin q hr fun u hu => by
      obtain ⟨j, hj⟩ := (hstab q hclose).1 u hu
      exact ⟨j, by rwa [real_inner_comm]⟩
  have hKcompact : IsCompact K := by
    let margins : Set (Fin c → E n) :=
      ⋂ u : {w : E n // ‖w‖ = 1}, ⋃ j : Fin c, {p : Fin c → E n | γ ≤ inner ℝ (p j) u.1}
    have hclosed : IsClosed margins :=
      isClosed_iInter fun u => isClosed_iUnion_of_finite fun j =>
        isClosed_le continuous_const ((continuous_apply j).inner continuous_const)
    have hEq : K = Metric.closedBall (0 : Fin c → E n) (M₀ ^ 2) ∩ margins := by
      ext p
      simp only [K, margins, Set.mem_setOf_eq, Set.mem_inter_iff, Metric.mem_closedBall,
        dist_zero_right, pi_norm_le_iff_of_nonneg (sq_nonneg M₀), Set.mem_iInter, Set.mem_iUnion,
        Subtype.forall]
    rw [hEq]
    exact (isCompact_closedBall _ _).inter_right hclosed
  have hKsub : K ⊆ W := fun p hp => stage2_signed_of_margin p hγ hp.2
  have coord (j : Fin c) : ContDiffOn ℝ ∞ (fun p : Fin c → E n => p j) W := by
    let ev : (Fin c → E n) →L[ℝ] E n := ContinuousLinearMap.proj (R := ℝ) j
    exact ev.contDiff.contDiffOn
  have hInvMomCont : ContinuousOn (fun p : Fin c → E n => matrixExponentialMomentInverse p 0) W :=
    (matrixExponentialMomentInverse_contDiffOn W hWopen id (fun _ => (0 : E n))
      coord contDiffOn_const
      (fun p hp => hp)).continuousOn
  have hGramSmooth : ContDiffOn ℝ ∞ (fun p : Fin c → E n => matrixExponentialHessian p 0) W := by
    have hterm (j : Fin c) : ContDiffOn ℝ ∞
        (fun p : Fin c → E n => InnerProductSpace.rankOne ℝ (p j) (p j)) W := by
      have hpj : ContDiffOn ℝ ∞ (fun p : Fin c → E n => p j) W :=
        coord j
      have hdual := (innerSL ℝ).contDiff.comp_contDiffOn hpj
      have hrow := ((ContinuousLinearMap.smulRightL ℝ (E n) (E n)).contDiff.comp_contDiffOn hdual).clm_apply hpj
      exact hrow.congr fun p _ => ContinuousLinearMap.ext fun _ => rfl
    exact (ContDiffOn.sum (s := Finset.univ) (fun j _ => hterm j)).congr fun p _ => by
      simp only [matrixExponentialHessian, inner_zero_right, Real.exp_zero, one_smul]
  have hInvHessCont : ContinuousOn (fun p : Fin c → E n => (matrixExponentialHessian p 0).inverse) W := by
    intro p hp
    have hreg := hGramSmooth.contDiffAt (hWopen.mem_nhds hp)
    have hinv := (matrixExponentialHessian_isInvertible p hp 0).contDiffAt_map_inverse (n := ∞)
    exact (hinv.comp p hreg).continuousAt.continuousWithinAt
  have hQ_ex (a : Fin c) : ∃ Q : ℝ, 0 ≤ Q ∧ ∀ p ∈ K,
      (Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)))⁻¹ ≤ Q := by
    have hcont : ContinuousOn (fun p : Fin c → E n =>
        (Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)))⁻¹) K := by
      have hinner : ContinuousOn (fun p : Fin c → E n =>
          inner ℝ (p a) (matrixExponentialMomentInverse p 0)) W :=
        (coord a).continuousOn.inner hInvMomCont
      have hexp : ContinuousOn (fun p : Fin c → E n =>
          Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0))) W :=
        Real.continuous_exp.comp_continuousOn hinner
      exact (hexp.inv₀ (fun p _ => (Real.exp_pos _).ne')).mono hKsub
    obtain ⟨B, hB⟩ := hKcompact.exists_bound_of_continuousOn hcont
    refine ⟨max 0 B, le_max_left _ _, fun p hp => ?_⟩
    have hb := hB p hp
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.exp_pos _))] at hb
    exact hb.trans (le_max_right _ _)
  choose Q hQnn hQbound using hQ_ex
  have hH_ex : ∃ Hmax : ℝ, 0 ≤ Hmax ∧ ∀ p ∈ K, ‖(matrixExponentialHessian p 0).inverse‖ ≤ Hmax := by
    obtain ⟨B, hB⟩ := hKcompact.exists_bound_of_continuousOn (hInvHessCont.mono hKsub)
    exact ⟨max 0 B, le_max_left _ _, fun p hp => (hB p hp).trans (le_max_right _ _)⟩
  obtain ⟨Hmax, hHnn, hHbound⟩ := hH_ex
  let Qmax : ℝ := ∑ a : Fin c, Q a
  have hQmaxNN : 0 ≤ Qmax := Finset.sum_nonneg fun a _ => hQnn a
  let R_res : ℝ := (1 + Qmax) * (1 + M₀ ^ 2 * Hmax * M₀)
  have hRpos : 0 < R_res := by dsimp only [R_res]; positivity
  refine ⟨R_res, hRpos, fun p hpN hpM a bound C hbound hC vH hvH => ?_⟩
  have hpK : p ∈ K := ⟨hpN, hpM⟩
  have hwPos : 0 < Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) := Real.exp_pos _
  have hQa : Q a ≤ Qmax := Finset.single_le_sum (fun b _ => hQnn b) (Finset.mem_univ a)
  have hInvLe : (Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)))⁻¹ ≤ Qmax :=
    (hQbound a p hpK).trans hQa
  have hOneLe : 1 ≤ (1 + Qmax) * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) := by
    have h1 : 1 ≤ Qmax * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) := by
      calc (1 : ℝ) = (Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)))⁻¹ *
            Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) := (inv_mul_cancel₀ hwPos.ne').symm
        _ ≤ Qmax * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) :=
            mul_le_mul_of_nonneg_right hInvLe hwPos.le
    nlinarith only [h1, hwPos]
  have hPaid : (1 + M₀ ^ 2 * Hmax * M₀) * (1 + bound) ≤
      C * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) := by
    calc (1 + M₀ ^ 2 * Hmax * M₀) * (1 + bound)
        = (1 + M₀ ^ 2 * Hmax * M₀) * (1 + bound) * 1 := (mul_one _).symm
      _ ≤ (1 + M₀ ^ 2 * Hmax * M₀) * (1 + bound) *
            ((1 + Qmax) * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0))) :=
          mul_le_mul_of_nonneg_left hOneLe (by positivity)
      _ = R_res * (1 + bound) * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) := by
          dsimp only [R_res]; ring
      _ ≤ C * Real.exp (inner ℝ (p a) (matrixExponentialMomentInverse p 0)) :=
          mul_le_mul_of_nonneg_right hC hwPos.le
  have hResp : |inner ℝ (p a) ((matrixExponentialHessian p 0).inverse vH)| ≤
      M₀ ^ 2 * Hmax * M₀ * bound := by
    calc |inner ℝ (p a) ((matrixExponentialHessian p 0).inverse vH)|
        ≤ ‖p a‖ * ‖(matrixExponentialHessian p 0).inverse vH‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖p a‖ * (‖(matrixExponentialHessian p 0).inverse‖ * ‖vH‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ M₀ ^ 2 * (Hmax * (M₀ * bound)) :=
          mul_le_mul (hpN a) (mul_le_mul (hHbound p hpK) hvH (norm_nonneg _) hHnn)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg M₀)
      _ = M₀ ^ 2 * Hmax * M₀ * bound := by ring
  have hMargin : 1 + M₀ ^ 2 * Hmax * M₀ * bound ≤ (1 + M₀ ^ 2 * Hmax * M₀) * (1 + bound) := by
    nlinarith only [hbound, show 0 ≤ M₀ ^ 2 * Hmax * M₀ by positivity]
  linarith only [hPaid, hMargin, hResp,
    neg_abs_le (inner ℝ (p a) ((matrixExponentialHessian p 0).inverse vH))]

/-- Pure pre-state positive reserve constant covering every room sheet count `1 ≤ c ≤ sheets`,
depending strictly on `(n, sheets, M₀, γ)`. -/
def stage2UniformReserve (n sheets : ℕ) (M₀ γ : ℝ) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) : ℝ :=
  1 + ∑ c : Fin sheets,
    (exists_stage2_single_count_reserve n (c.val + 1) (Nat.succ_pos c.val) M₀ γ hM₀ hγ).choose

theorem stage2UniformReserve_pos (n sheets : ℕ) (M₀ γ : ℝ) (hM₀ : 0 ≤ M₀) (hγ : 0 < γ) :
    0 < stage2UniformReserve n sheets M₀ γ hM₀ hγ := by
  unfold stage2UniformReserve
  have hsum : 0 ≤ ∑ c : Fin sheets,
      (exists_stage2_single_count_reserve n (c.val + 1) (Nat.succ_pos c.val) M₀ γ hM₀ hγ).choose :=
    Finset.sum_nonneg fun c _ =>
      (exists_stage2_single_count_reserve n (c.val + 1) (Nat.succ_pos c.val) M₀ γ hM₀ hγ).choose_spec.1.le
  linarith

end Stage2Band1

end CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge
