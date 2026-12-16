import CriticalEmbedding.Feedback.PhysicalMomentCells
import CriticalEmbedding.Feedback.Neon2TwoScaleCarrierBridge
import CriticalEmbedding.Feedback.HistoryLayerNeighbors
import CriticalEmbedding.Convergence.PhysicalSamplingParameterChoice
import CriticalEmbedding.Convergence.ReferenceCoefficientThresholds
import CriticalEmbedding.CompactParametrix.FiniteLocalLemmaIncidence
import CriticalEmbedding.NewBatch04.SphereGaussianMoments

/-!
# Fast Two-Schedule Sampling Entry, Disjoint-Union LLL, & Direct Carrier Discharge

Self-contained, zero-conflict bridge (avoiding `NativeSmoothedShapeElection` and the 8 duplicate
`Feedback/` files on `origin/main`) that compiles fast and directly connects TWO independent
refinement schedules `(levelsL, levelsR)` sharing ONE `par : PhysicalFeedbackParameters n stage`
into `Neon2TwoScaleCarrierBridge.twoScale_visible_carrier_all_four_stages`:

1. **Two-Schedule Arithmetic & LLL Sampling Entry (`TwoScheduleArithmetic`)**:
   - `twoSchedule_bandWidth_sq_bounds`, `twoSchedule_band_coefficients`, `twoSchedule_det_exponent`,
     `card_option_fin4_fin3`, and `exists_twoSchedule_quartic_cluster_sampling_entry`
     (proves `Real.exp 1 * p * ((4 * (82 * (mL + mR) ^ 4) : ℕ) + 1 : ℝ) < 1` under the exact
     same `par` gap `12 * n * (3 * par.β) < min (par.η - par.β) (c * par.η - 2 * dv * par.β)`!).
2. **Relaxed-Origin Two-Schedule Neighbor Count (`TwoScheduleNeighbors`)**:
   - `history_layer_neighbors_at_origin` and `twoSchedule_layer_neighbors_sum`: bounds the
     combined `Left ⊕ Right` visible neighborhood of ANY anchor by `mL + mR`!
3. **Self-Contained Joint LLL on `KeyL ⊕ KeyR` (`TwoScheduleJointLLL`)**:
   - `twoSchedule_quartic_joint_avoidance_direct`: invokes
     `CompactParametrix.finite_local_lemma_avoidance_of_coordinate_incidence` directly on the
     conditioned stratum product law over `KeyL ⊕ KeyR` with dependency bound
     `4 * 82 * (mL + mR) ^ 4 + 1`, producing ONE joint draw `ω : ∀ a : KeyL ⊕ KeyR, ↥(U a)`
     satisfying BOTH ordinary avoidance AND the existential anchor-determinant lower bound
     `∀ full, 2 ≤ full.support.card → mass ≤ 4 → visible → ∃ a ∈ full.support, tol < |det (pencil a ...)|`!
4. **Direct End-to-End Discharge of `twoScale_visible_carrier_all_four_stages` (`DirectCarrierDischarge`)**:
   - `twoScale_visible_carrier_all_four_stages_of_joint_lll`: takes ONLY single-sheet & pairwise
     bad-event probability bounds on `KeyL ⊕ KeyR` (plus the LLL numeric inequality paid by
     `exists_twoSchedule_quartic_cluster_sampling_entry`), runs the joint LLL on `KeyL ⊕ KeyR`,
     and directly produces ALL FOUR STAGES' `MaterialGridCarrierSource` (`Stage 0`, `Stage 1`,
     `Cross-stage R`, `Stage 2 U₄`) from ONE pre-state `(rawRates, kernels, det ≥ 1)`!
-/

noncomputable section
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

open Set Function Filter Metric Module Manifold IsManifold Bundle MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint CriticalEmbedding.Installation
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2PrimarySplitGlue
open CriticalEmbedding.Feedback.Neon2TwoScaleCarrier
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal RealInnerProductSpace

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

namespace CriticalEmbedding.Feedback.Neon2TwoScheduleSampling

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => ℕ ⊕ ℕ

/-! ## Section 1: Two-Schedule Band Coefficients & Sampling Entry -/

section TwoScheduleArithmetic

/-- Every layer `0 ≤ i ≤ levels` of a `bandWidth` schedule has squared wavelength lying in
`[h ^ (blockExponent stage + 2 * par.β), h ^ (blockExponent stage)]`. -/
theorem twoSchedule_bandWidth_sq_bounds {n stage levels : ℕ}
    (par : PhysicalFeedbackParameters n stage) (pos : 0 < levels)
    {h : ℝ} (hp : 0 < h) (h1 : h ≤ 1) {i : ℕ} (hi : i ≤ levels) :
    h ^ (blockExponent stage + 2 * par.β) ≤ (bandWidth par levels h i) ^ 2 ∧
      (bandWidth par levels h i) ^ 2 ≤ h ^ (blockExponent stage) := by
  have hlevels : (0 : ℝ) < levels := by exact_mod_cast pos
  have hsq : (bandWidth par levels h i) ^ 2 =
      h ^ (blockExponent stage + 2 * stepExponent par levels * (i : ℝ)) := by
    unfold bandWidth
    exact Real.sq_sqrt (Real.rpow_nonneg hp.le _)
  rw [hsq]
  have hstep_nn : 0 ≤ stepExponent par levels := (step_range par pos).1.le
  have hlow : 0 ≤ 2 * stepExponent par levels * (i : ℝ) := by positivity
  have hhi : 2 * stepExponent par levels * (i : ℝ) ≤ 2 * par.β := by
    calc
      2 * stepExponent par levels * (i : ℝ)
          ≤ 2 * stepExponent par levels * (levels : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by positivity)
      _ = 2 * par.β := by
        unfold stepExponent
        rw [mul_assoc, div_mul_cancel₀ _ hlevels.ne']
  exact ⟨Real.rpow_le_rpow_of_exponent_ge hp h1 (add_le_add_right hhi _),
    Real.rpow_le_rpow_of_exponent_ge hp h1 (by linarith)⟩

/-- Uniform coefficient bounds for ANY word of mass `≤ 4` whose active wavelengths all lie in
`[h ^ (e + 2 * B), h ^ e]` with common reference `ref = h ^ (e + 2 * B)`. -/
theorem twoSchedule_band_coefficients {Key : Type*} [DecidableEq Key]
    {h e B : ℝ} (hp : 0 < h)
    (word : Key →₀ ℤ) (mass : (∑ a ∈ word.support, |(word a : ℝ)|) ≤ 4)
    (wave : Key → ℝ)
    (band : ∀ a ∈ word.support, h ^ (e + 2 * B) ≤ wave a ∧ wave a ≤ h ^ e) :
    let ref := h ^ (e + 2 * B)
    let coeff := fun a => (word a : ℝ) * (ref / wave a)
    (∀ a ∈ word.support, 0 < ref ∧ ref ≤ wave a ∧
        h ^ (2 * B) ≤ |coeff a| ∧ |coeff a| ≤ 4) ∧
    (∑ a ∈ word.support, |coeff a|) ≤ 4 := by
  intro ref coeff
  have each (a : Key) (ha : a ∈ word.support) :
      0 < ref ∧ ref ≤ wave a ∧ h ^ (2 * B) ≤ |coeff a| ∧ |coeff a| ≤ |(word a : ℝ)| := by
    have lower : 1 ≤ |(word a : ℝ)| := by
      have nz := Finsupp.mem_support_iff.mp ha
      rcases lt_or_gt_of_ne nz with neg | pos
      · rw [abs_of_neg (by exact_mod_cast neg)]
        exact_mod_cast (show 1 ≤ -(word a) by omega)
      · rw [abs_of_pos (by exact_mod_cast pos)]
        exact_mod_cast (show 1 ≤ word a by omega)
    have hrp : 0 < ref := Real.rpow_pos_of_pos hp _
    have hlo : ref ≤ wave a := (band a ha).1
    have hhi : wave a ≤ h ^ e := (band a ha).2
    have hwp : 0 < wave a := lt_of_lt_of_le hrp hlo
    have hfloor : h ^ (2 * B) ≤ ref / wave a := by
      calc
        h ^ (2 * B) = h ^ (e + 2 * B) / h ^ e := by
          rw [Real.rpow_add hp]
          field_simp [(Real.rpow_pos_of_pos hp e).ne']
        _ ≤ h ^ (e + 2 * B) / wave a :=
          div_le_div_of_nonneg_left hrp.le hwp hhi
    refine ⟨hrp, hlo, ?_, ?_⟩
    · dsimp only [coeff]
      rw [abs_mul, abs_of_nonneg (div_pos hrp hwp).le]
      exact hfloor.trans (le_mul_of_one_le_left (div_pos hrp hwp).le lower)
    · dsimp only [coeff]
      rw [abs_mul, abs_of_nonneg (div_pos hrp hwp).le]
      exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hwp).mpr hlo)
  refine ⟨?_, (Finset.sum_le_sum fun a ha => (each a ha).2.2.2).trans mass⟩
  intro a ha
  obtain ⟨hrp, hlo, hfl, hub⟩ := each a ha
  have hsingle : |(word a : ℝ)| ≤ ∑ b ∈ word.support, |(word b : ℝ)| :=
    Finset.single_le_sum (fun b _ => abs_nonneg (word b : ℝ)) ha
  exact ⟨hrp, hlo, hfl, hub.trans (hsingle.trans mass)⟩

/-- Exact determinant exponent paid under common `B = par.β`: `gain * (h^(2*B))^n * h^η = gain * h^(η + 2*n*B)`. -/
theorem twoSchedule_det_exponent {h : ℝ} (hp : 0 < h) (n : ℕ) (B η gain : ℝ) :
    gain * (h ^ (2 * B)) ^ n * h ^ η = gain * h ^ (η + 2 * (n : ℝ) * B) := by
  rw [← Real.rpow_mul_natCast hp.le, mul_assoc, ← Real.rpow_add hp]
  congr 2; ring

/-- Exact cardinality of the local test-shape index `Option (Fin 4 → Fin 3)`. -/
theorem card_option_fin4_fin3 : Fintype.card (Option (Fin 4 → Fin 3)) = 82 := by
  simp

/-- **Two-Schedule Quartic Cluster Sampling Entry (`4 * 82 * (mL + mR)^4 + 1`)**:
Generalizes `exists_quartic_cluster_sampling_entry` to TWO independent schedules `Fin levelsL` and
`Fin levelsR` sharing ONE `par : PhysicalFeedbackParameters n stage`, under the EXACT SAME gap
`12 * n * (3 * par.β) < min (par.η - par.β) (c * par.η - 2 * dv * par.β)`! -/
theorem exists_twoSchedule_quartic_cluster_sampling_entry {n stage levelsL levelsR : ℕ}
    (par : PhysicalFeedbackParameters n stage) (posL : 0 < levelsL) (posR : 0 < levelsR)
    (c : ℝ) (dv roomCapL sheetsL slotsL roomCapR sheetsR slotsR : ℕ)
    (span ordinary mixed : ℝ≥0)
    (gap : 12 * (n : ℝ) * (par.β + par.β + par.β) <
      min (par.η - par.β) (c * par.η - 2 * (dv : ℝ) * par.β)) :
    let e := blockExponent stage
    ∃ entry > 0, entry ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
      let halo := (span : ℝ) * h ^ (e / 2 - par.β)
      let w := 33 * h ^ (e / 2 - e / 640) / 128
      let stepL := fun t : Fin levelsL => bandWidth par levelsL h (t.val + 1) * h ^ par.β
      let stepR := fun t : Fin levelsR => bandWidth par levelsR h (t.val + 1) * h ^ par.β
      let mL := ⌈∑ t : Fin levelsL, ((roomCapL * sheetsL * slotsL : ℕ) : ℝ) *
        (2 * (halo / stepL t) + 5) ^ n⌉₊
      let mR := ⌈∑ t : Fin levelsR, ((roomCapR * sheetsR * slotsR : ℕ) : ℝ) *
        (2 * (halo / stepR t) + 5) ^ n⌉₊
      let p := (ordinary : ℝ) * h ^ (par.η - par.β) +
        (mixed : ℝ) * h ^ (c * par.η - 2 * (dv : ℝ) * par.β)
      0 ≤ halo ∧ halo ≤ w ∧ (∀ t, 0 < stepL t) ∧ (∀ t, 0 < stepR t) ∧
        Real.exp 1 * p * ((4 * (82 * (mL + mR) ^ 4) : ℕ) + 1 : ℝ) < 1 := by
  intro e
  let tagsL : ℕ := roomCapL * sheetsL * slotsL
  let tagsR : ℕ := roomCapR * sheetsR * slotsR
  let CL : ℝ≥0 := (levelsL : ℝ≥0) * (tagsL : ℝ≥0) * (2 * span + 5) ^ n + 1
  let CR : ℝ≥0 := (levelsR : ℝ≥0) * (tagsR : ℝ≥0) * (2 * span + 5) ^ n + 1
  let C : ℝ≥0 := CL + CR
  let dep : ℝ≥0 := 4 * 82 * C ^ 4
  let weight : ℝ≥0 := ⟨Real.exp 1, (Real.exp_pos _).le⟩
  obtain ⟨cap, pos, small, paid⟩ :=
    exists_sampling_power_cap par c dv gap (weight * ordinary) (weight * mixed) dep
  have gain : 0 < e / 640 - par.β := by
    have bounds := par.fine_width
    have ep := blockExponent_pos stage
    dsimp only [e]
    linarith only [bounds, ep]
  let flight := fixedSourceThreshold (128 * (span : ℝ)) (e / 640 - par.β) 33
  have bought := fixedSourceThreshold_spec (show 0 ≤ 128 * (span : ℝ) by positivity)
    gain (by norm_num : (0 : ℝ) < 33)
  refine ⟨min cap flight, lt_min pos bought.1, (min_le_left _ _).trans small.le, ?_⟩
  intro h hp under halo w stepL stepR mL mR p
  have h1 : h ≤ 1 := (under.trans (min_le_left _ _)).trans small.le
  have first := bought.2.2 h 1 hp (under.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl
    (128 * (span : ℝ)) (by positivity) le_rfl
  have absorb : h ^ (e / 640 - par.β) * (128 * (span : ℝ)) ≤ 33 := by
    simpa only [mul_one, one_mul, pow_one] using first
  have partialPow : h ^ (e / 2 - par.β) = h ^ (e / 640 - par.β) * h ^ (e / 2 - e / 640) := by
    rw [← Real.rpow_add hp]; congr 1; ring
  have haloSmall : halo ≤ w := by
    dsimp only [halo, w]
    rw [partialPow]
    nlinarith only [mul_le_mul_of_nonneg_right absorb (Real.rpow_nonneg hp.le (e / 2 - e / 640))]
  have hStepPosL (t : Fin levelsL) : 0 < stepL t :=
    mul_pos (band_range par posL hp h1 (t.val + 1) t.isLt).1 (Real.rpow_pos_of_pos hp _)
  have hStepPosR (t : Fin levelsR) : 0 < stepR t :=
    mul_pos (band_range par posR hp h1 (t.val + 1) t.isLt).1 (Real.rpow_pos_of_pos hp _)
  let A := h ^ (-(par.β + par.β + par.β))
  have Aone : 1 ≤ A := by
    simpa only [A, Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hp h1
      (show -(par.β + par.β + par.β) ≤ 0 by linarith only [par.beta_pos])
  have hHaloNN : 0 ≤ halo := mul_nonneg span.property (Real.rpow_nonneg hp.le _)
  have hRatioBound : ∀ {lv : ℕ} (hlv : 0 < lv) (t : Fin lv),
      halo / (bandWidth par lv h (t.val + 1) * h ^ par.β) ≤ (span : ℝ) * A := by
    intro lv hlv t
    have hbwLo : h ^ (e / 2 + par.β) ≤ bandWidth par lv h (t.val + 1) := by
      have hsq := (twoSchedule_bandWidth_sq_bounds par hlv hp h1 t.isLt).1
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (band_range par hlv hp h1 (t.val + 1) t.isLt).1.le] at hsqrt
      have heq : Real.sqrt (h ^ (e + 2 * par.β)) = h ^ (e / 2 + par.β) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
        congr 1; ring
      exact heq ▸ hsqrt
    have hdenLo : h ^ (e / 2 + 2 * par.β) ≤ bandWidth par lv h (t.val + 1) * h ^ par.β := by
      have hmul := mul_le_mul_of_nonneg_right hbwLo (Real.rpow_nonneg hp.le par.β)
      refine le_trans (le_of_eq ?_) hmul
      rw [← Real.rpow_add hp]; congr 1; ring
    have hdenPos : 0 < h ^ (e / 2 + 2 * par.β) := Real.rpow_pos_of_pos hp _
    calc
      halo / (bandWidth par lv h (t.val + 1) * h ^ par.β)
          ≤ halo / h ^ (e / 2 + 2 * par.β) :=
        div_le_div_of_nonneg_left hHaloNN hdenPos hdenLo
      _ = (span : ℝ) * (h ^ (e / 2 - par.β) / h ^ (e / 2 + 2 * par.β)) := by
        dsimp only [halo]; rw [mul_div_assoc]
      _ = (span : ℝ) * A := by
        rw [← Real.rpow_sub hp]; congr 2; ring
  have hBoundSide : ∀ {lv : ℕ} (hlv : 0 < lv) (tags : ℕ),
      (⌈∑ t : Fin lv, (tags : ℝ) *
        (2 * (halo / (bandWidth par lv h (t.val + 1) * h ^ par.β)) + 5) ^ n⌉₊ : ℝ) ≤
        (((lv : ℝ≥0) * (tags : ℝ≥0) * (2 * span + 5) ^ n + 1 : ℝ≥0) : ℝ) * A ^ n := by
    intro lv hlv tags
    have hStepP (t : Fin lv) : 0 < bandWidth par lv h (t.val + 1) * h ^ par.β :=
      mul_pos (band_range par hlv hp h1 (t.val + 1) t.isLt).1 (Real.rpow_pos_of_pos hp _)
    have hsNN (t : Fin lv) :
        0 ≤ 2 * (halo / (bandWidth par lv h (t.val + 1) * h ^ par.β)) + 5 := by
      have := hStepP t
      positivity
    have hsumNN : 0 ≤ ∑ t : Fin lv, (tags : ℝ) *
        (2 * (halo / (bandWidth par lv h (t.val + 1) * h ^ par.β)) + 5) ^ n :=
      Finset.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg tags) (pow_nonneg (hsNN t) n)
    have hsumLe : ∑ t : Fin lv, (tags : ℝ) *
        (2 * (halo / (bandWidth par lv h (t.val + 1) * h ^ par.β)) + 5) ^ n ≤
        (lv : ℝ) * (tags : ℝ) * (2 * (span : ℝ) + 5) ^ n * A ^ n := by
      calc
        _ ≤ ∑ _t : Fin lv, (tags : ℝ) * ((2 * (span : ℝ) + 5) * A) ^ n := by
          apply Finset.sum_le_sum
          intro t _
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg tags)
          apply pow_le_pow_left₀ (hsNN t) _ n
          have hrt := hRatioBound hlv t
          nlinarith only [hrt, Aone]
        _ = (lv : ℝ) * (tags : ℝ) * (2 * (span : ℝ) + 5) ^ n * A ^ n := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
          ring
    have hceil := (Nat.ceil_lt_add_one hsumNN).le
    have hAn : 1 ≤ A ^ n := one_le_pow₀ Aone
    push_cast
    linarith only [hceil, hsumLe, hAn]
  have hmL : (mL : ℝ) ≤ (CL : ℝ) * A ^ n := hBoundSide posL tagsL
  have hmR : (mR : ℝ) ≤ (CR : ℝ) * A ^ n := hBoundSide posR tagsR
  have hSumInt : ((mL + mR : ℕ) : ℝ) ≤ (C : ℝ) * A ^ n := by
    push_cast [C]
    linarith only [hmL, hmR]
  have An : 1 ≤ A ^ n := one_le_pow₀ Aone
  have coarse : (A ^ n) ^ 4 ≤ (A ^ n) ^ 12 := pow_le_pow_right₀ An (by norm_num)
  have power : (A ^ n) ^ 12 = h ^ (-(12 * (n : ℝ) * (par.β + par.β + par.β))) := by
    dsimp only [A]
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le]
    congr 1; push_cast; ring
  have neighbor : ((4 * (82 * (mL + mR) ^ 4) : ℕ) : ℝ) ≤
      (dep : ℝ) * h ^ (-(12 * (n : ℝ) * (par.β + par.β + par.β))) := by
    have lift := pow_le_pow_left₀ (Nat.cast_nonneg (mL + mR)) hSumInt 4
    rw [mul_pow] at lift
    have lift12 := lift.trans (mul_le_mul_of_nonneg_left coarse (pow_nonneg C.property _))
    rw [power] at lift12
    have hmul := mul_le_mul_of_nonneg_left lift12 (show (0 : ℝ) ≤ 4 * 82 by norm_num)
    dsimp only [dep]
    push_cast at hmul ⊢
    linarith only [hmul]
  refine ⟨hHaloNN, haloSmall, hStepPosL, hStepPosR, ?_⟩
  have pNN : 0 ≤ p := add_nonneg (mul_nonneg ordinary.property (Real.rpow_nonneg hp.le _))
    (mul_nonneg mixed.property (Real.rpow_nonneg hp.le _))
  have reserve := paid h hp (under.trans (min_le_left _ _))
  have spend : Real.exp 1 * p *
      (1 + (dep : ℝ) * h ^ (-(12 * (n : ℝ) * (par.β + par.β + par.β)))) ≤ 1 / 4 := by
    calc
      _ = (((weight * ordinary : ℝ≥0) : ℝ) * h ^ (par.η - par.β) +
          ((weight * mixed : ℝ≥0) : ℝ) * h ^ (c * par.η - 2 * (dv : ℝ) * par.β)) *
          (1 + (dep : ℝ) * h ^ (-(12 * (n : ℝ) * (par.β + par.β + par.β)))) := by
        have hw : (weight : ℝ) = Real.exp 1 := rfl
        dsimp only [p]
        rw [NNReal.coe_mul weight ordinary, NNReal.coe_mul weight mixed, hw]
        ring
      _ ≤ 1 / 4 := reserve
  apply lt_of_le_of_lt _ (by norm_num : (1 / 4 : ℝ) < 1)
  refine (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le pNN)).trans spend
  simpa only [add_comm] using add_le_add_right neighbor 1

end TwoScheduleArithmetic

/-! ## Section 2: Relaxed-Origin Layer Neighbor Count on `Left ⊕ Right` (`mL + mR`) -/

section TwoScheduleNeighbors

variable {n : ℕ} {Room L : Type*} [Fintype Room] [Fintype L]
local notation "X" => CriticalEmbedding.E n

/-- Relaxes `HistoryLayerNeighbors.history_layer_neighbors` to ANY fixed chart origin `origin : L → X`
(so left anchors can count right neighbors and vice versa at the exact same chart origin!). -/
theorem history_layer_neighbors_at_origin {levels : ℕ}
    (owner : Room → L) (center : Room → X) (w : Pos) (overlap : ℕ)
    (bound : ∀ b : L, ∀ x : X, (Finset.univ.filter (fun i : Room =>
      owner i = b ∧ dist x (center i) ≤ (w : ℝ))).card ≤ overlap)
    (K : Room → Set X) (compact : ∀ i, IsCompact (K i))
    (inner : ∀ i, K i ⊆ closedBall (center i) (16 * (w : ℝ)))
    (sheets slots : Room → ℕ) (maxSheet maxSlot : ℕ)
    (hs : ∀ i, sheets i ≤ maxSheet) (ha : ∀ i, slots i ≤ maxSlot)
    (step : Fin levels → Pos) (halo : ℝ) (nn : 0 ≤ halo) (small : halo ≤ w) :
    let Bank := fun t => HistoryLayerLabels K compact sheets slots (step t)
    let Key := Σ t : Fin levels, Bank t
    let point := fun a : Key => physicalLatticeSite (step a.1 : ℝ) a.2.2.2.1.val
    let roomCap := Fintype.card L * (history_room_net n).choose.card * overlap
    ∀ (origin : L → X) (S : Finset Key),
    (∀ b ∈ S, dist (point b) (origin (owner b.2.1)) ≤ halo) →
    S.card ≤ ⌈∑ t : Fin levels, ((roomCap * maxSheet * maxSlot : ℕ) : ℝ) *
      (2 * (halo / (step t : ℝ)) + 5) ^ n⌉₊ := by
  intro Bank Key point roomCap origin S hS
  by_cases hEmpty : IsEmpty Key
  · have hS0 : S = ∅ := Finset.eq_empty_of_isEmpty S
    simp [hS0]
  · obtain ⟨a₀⟩ := not_isEmpty_iff.mp hEmpty
    exact history_layer_neighbors owner center w overlap bound K compact inner
      sheets slots maxSheet maxSlot hs ha step halo nn small
      (fun _ => origin) (fun _ => S) (fun _ b hb => hS b hb) a₀

/-- Combined `mL + mR` neighbor bound on the disjoint union `KeyL ⊕ KeyR` for arbitrary
`(levelsL, levelsR)` and arbitrary anchor-dependent chart origins `origin : (KeyL ⊕ KeyR) → L → X`. -/
theorem twoSchedule_layer_neighbors_sum {RoomL RoomR : Type*} [Fintype RoomL] [Fintype RoomR]
    {levelsL levelsR : ℕ}
    (ownerL : RoomL → L) (centerL : RoomL → X) (wL : Pos) (overlapL : ℕ)
    (boundL : ∀ b : L, ∀ x : X, (Finset.univ.filter (fun i : RoomL =>
      ownerL i = b ∧ dist x (centerL i) ≤ (wL : ℝ))).card ≤ overlapL)
    (KL : RoomL → Set X) (compactL : ∀ i, IsCompact (KL i))
    (innerL : ∀ i, KL i ⊆ closedBall (centerL i) (16 * (wL : ℝ)))
    (sheetsL slotsL : RoomL → ℕ) (maxSheetL maxSlotL : ℕ)
    (hsL : ∀ i, sheetsL i ≤ maxSheetL) (haL : ∀ i, slotsL i ≤ maxSlotL)
    (stepL : Fin levelsL → Pos)
    (ownerR : RoomR → L) (centerR : RoomR → X) (wR : Pos) (overlapR : ℕ)
    (boundR : ∀ b : L, ∀ x : X, (Finset.univ.filter (fun i : RoomR =>
      ownerR i = b ∧ dist x (centerR i) ≤ (wR : ℝ))).card ≤ overlapR)
    (KR : RoomR → Set X) (compactR : ∀ i, IsCompact (KR i))
    (innerR : ∀ i, KR i ⊆ closedBall (centerR i) (16 * (wR : ℝ)))
    (sheetsR slotsR : RoomR → ℕ) (maxSheetR maxSlotR : ℕ)
    (hsR : ∀ i, sheetsR i ≤ maxSheetR) (haR : ∀ i, slotsR i ≤ maxSlotR)
    (stepR : Fin levelsR → Pos)
    (halo : ℝ) (nn : 0 ≤ halo) (smallL : halo ≤ wL) (smallR : halo ≤ wR) :
    let KeyL := Σ t : Fin levelsL, HistoryLayerLabels KL compactL sheetsL slotsL (stepL t)
    let KeyR := Σ t : Fin levelsR, HistoryLayerLabels KR compactR sheetsR slotsR (stepR t)
    let Key := KeyL ⊕ KeyR
    let point : Key → X := Sum.elim
      (fun a => physicalLatticeSite (stepL a.1 : ℝ) a.2.2.2.1.val)
      (fun b => physicalLatticeSite (stepR b.1 : ℝ) b.2.2.2.1.val)
    let owner : Key → L := Sum.elim (fun a => ownerL a.2.1) (fun b => ownerR b.2.1)
    let roomCapL := Fintype.card L * (history_room_net n).choose.card * overlapL
    let roomCapR := Fintype.card L * (history_room_net n).choose.card * overlapR
    let mL := ⌈∑ t : Fin levelsL, ((roomCapL * maxSheetL * maxSlotL : ℕ) : ℝ) *
      (2 * (halo / (stepL t : ℝ)) + 5) ^ n⌉₊
    let mR := ⌈∑ t : Fin levelsR, ((roomCapR * maxSheetR * maxSlotR : ℕ) : ℝ) *
      (2 * (halo / (stepR t : ℝ)) + 5) ^ n⌉₊
    ∀ (origin : Key → L → X) (zone : Key → Finset Key),
    (∀ a b, b ∈ zone a → dist (point b) (origin a (owner b)) ≤ halo) →
    ∀ a, (zone a).card ≤ mL + mR := by
  intro KeyL KeyR Key point owner roomCapL roomCapR mL mR origin zone hzone a
  let zL : Finset KeyL := Finset.univ.filter fun b => Sum.inl b ∈ zone a
  let zR : Finset KeyR := Finset.univ.filter fun b => Sum.inr b ∈ zone a
  let iL : KeyL ↪ Key := ⟨Sum.inl, Sum.inl_injective⟩
  let iR : KeyR ↪ Key := ⟨Sum.inr, Sum.inr_injective⟩
  have hEq : zone a = zL.map iL ∪ zR.map iR := by
    ext x
    cases x with
    | inl b => simp [zL, iL, iR]
    | inr b => simp [zR, iL, iR]
  have hDisj : Disjoint (zL.map iL) (zR.map iR) := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    simp only [Finset.mem_map, iL, iR, Function.Embedding.coeFn_mk] at hxL hxR
    rcases hxL with ⟨b, _, rfl⟩
    rcases hxR with ⟨c, _, hc⟩
    cases hc
  have hL : zL.card ≤ mL :=
    history_layer_neighbors_at_origin ownerL centerL wL overlapL boundL KL compactL innerL
      sheetsL slotsL maxSheetL maxSlotL hsL haL stepL halo nn smallL (origin a) zL
      (fun b hb => hzone a (Sum.inl b) (Finset.mem_filter.mp hb).2)
  have hR : zR.card ≤ mR :=
    history_layer_neighbors_at_origin ownerR centerR wR overlapR boundR KR compactR innerR
      sheetsR slotsR maxSheetR maxSlotR hsR haR stepR halo nn smallR (origin a) zR
      (fun b hb => hzone a (Sum.inr b) (Finset.mem_filter.mp hb).2)
  rw [hEq, Finset.card_union_of_disjoint hDisj, Finset.card_map, Finset.card_map]
  exact Nat.add_le_add hL hR

end TwoScheduleNeighbors

/-! ## Section 3: Self-Contained Conditioned-Stratum Joint LLL on `Key` -/

section TwoScheduleJointLLL

/-- Sign table for 4-slot signed quartic occurrence words (`0 ↦ 0, 1 ↦ +1, 2 ↦ -1`). -/
def twoScaleOccSign (c : Fin 3) : ℤ :=
  match c.val with
  | 0 => 0
  | 1 => 1
  | _ => -1

/-- Four-slot signed occurrence word on any key type `Key`. -/
def twoScaleOccWord {Key : Type*} [DecidableEq Key]
    (s : Fin 4 → Fin 3) (l : Fin 4 → Key) : Key →₀ ℤ :=
  ∑ i : Fin 4, Finsupp.single (l i) (twoScaleOccSign (s i))

/-- Local cluster test index: `none` = single-label ordinary test; `some s` = 4-slot mixed word test. -/
abbrev TwoScaleClusterTest (Key : Type*) := Option (Fin 4 → Fin 3) × (Fin 4 → Key)

/-- Deterministic set of all local ordinary and mixed cluster tests inside `zone`. -/
def twoScaleClusterTests {Key : Type*} [Fintype Key] [DecidableEq Key]
    (zone : Key → Finset Key) : Finset (TwoScaleClusterTest Key) :=
  Finset.univ.filter fun e =>
    (∀ i j, e.2 j ∈ zone (e.2 i)) ∧
    match e.1 with
    | none => ∀ i, e.2 i = e.2 0
    | some s => 2 ≤ (twoScaleOccWord s e.2).support.card

private theorem twoScaleOccWord_read {Key V : Type*} [DecidableEq Key]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Fin 4 → Fin 3) (l : Fin 4 → Key) (field : Key → V) :
    let m := twoScaleOccWord s l
    ∑ a ∈ m.support, (m a : ℝ) • field a =
      ∑ i : Fin 4, ((twoScaleOccSign (s i) : ℤ) : ℝ) • field (l i) := by
  intro m
  have move := congrArg (Finsupp.linearCombination ℤ field)
    (show m = ∑ i : Fin 4, Finsupp.single (l i) (twoScaleOccSign (s i)) from rfl)
  rw [map_sum] at move
  simp only [Finsupp.linearCombination_single] at move
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Int.cast_smul_eq_zsmul] using move

private theorem list_sum_fin {α : Type*} (L : List α) (f : α → ℤ) :
    (∑ i : Fin L.length, f L[i.val]) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    change (∑ i : Fin (tl.length + 1), f (hd :: tl)[i.val]) = f hd + (tl.map f).sum
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]

private theorem finset_sum_toList_map {α β : Type*} [AddCommMonoid β] (s : Finset α) (f : α → β) :
    (s.toList.map f).sum = ∑ a ∈ s, f a := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private theorem list_flatMap_length {α β : Type*} (L : List α) (g : α → List β) :
    (L.flatMap g).length = (L.map fun a => (g a).length).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp [List.flatMap_cons, List.length_append, ih]

private theorem list_flatMap_map_sum {α β : Type*} (L : List α) (g : α → List β) (f : β → ℤ) :
    ((L.flatMap g).map f).sum = (L.map fun a => ((g a).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem twoScaleOccWord_of_mass {Key : Type*} [DecidableEq Key]
    (m : Key →₀ ℤ) (hm : m ≠ 0) (mass : (∑ a ∈ m.support, |(m a : ℝ)|) ≤ 4) :
    ∃ s : Fin 4 → Fin 3, ∃ l : Fin 4 → Key,
      twoScaleOccWord s l = m ∧ ∀ i, l i ∈ m.support := by
  have hAbsCast (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
    rcases Int.natAbs_eq z with h | h
    · conv_rhs => rw [h]
      simp
    · conv_rhs => rw [h]
      simp
  have hNatMass : (∑ a ∈ m.support, (m a).natAbs) ≤ 4 :=
    (Nat.cast_le (α := ℝ)).mp (by push_cast; simpa only [hAbsCast] using mass)
  obtain ⟨a₀, ha₀⟩ := Finsupp.support_nonempty_iff.mpr hm
  let oneKey (a : Key) : List (Key × Fin 3) :=
    List.replicate (m a).natAbs (a, if 0 ≤ m a then ⟨1, by decide⟩ else ⟨2, by decide⟩)
  let entries : List (Key × Fin 3) := m.support.toList.flatMap oneKey
  have hLen : entries.length ≤ 4 := by
    have hEq : entries.length = ∑ a ∈ m.support, (m a).natAbs := by
      dsimp only [entries]
      rw [list_flatMap_length]
      have hmap : (m.support.toList.map fun a => (oneKey a).length) =
          m.support.toList.map (fun a => (m a).natAbs) := by
        apply List.map_congr_left
        intro a _
        exact List.length_replicate
      rw [hmap]
      exact finset_sum_toList_map m.support (fun a => (m a).natAbs)
    exact hEq ▸ hNatMass
  let s : Fin 4 → Fin 3 := fun i =>
    if h : i.val < entries.length then entries[i.val].2 else ⟨0, by decide⟩
  let l : Fin 4 → Key := fun i =>
    if h : i.val < entries.length then entries[i.val].1 else a₀
  refine ⟨s, l, ?_, ?_⟩
  · ext x
    have hEval : (twoScaleOccWord s l) x =
        ∑ i : Fin 4, if l i = x then twoScaleOccSign (s i) else 0 := by
      simp only [twoScaleOccWord, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [hEval]
    let f : Key × Fin 3 → ℤ := fun p => if p.1 = x then twoScaleOccSign p.2 else 0
    have hFin4 : (∑ i : Fin 4, if l i = x then twoScaleOccSign (s i) else 0) =
        (entries.map f).sum := by
      have hSplit : (∑ i : Fin 4, if l i = x then twoScaleOccSign (s i) else 0) =
          ∑ i : Fin entries.length, f entries[i.val] := by
        have hSub : (∑ i : Fin 4, if l i = x then twoScaleOccSign (s i) else 0) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i.val < entries.length),
              if l i = x then twoScaleOccSign (s i) else 0 := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro i _ hi
          have hge : ¬ i.val < entries.length := by simpa using hi
          simp [s, hge, twoScaleOccSign]
        rw [hSub]
        refine Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin entries.length))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (fun k : Fin entries.length => k.val) h))
          (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hLen⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
          (fun i hi => by
            have hlt : i.val < entries.length := (Finset.mem_filter.mp hi).2
            simp [l, s, hlt, f])
      rw [hSplit, list_sum_fin]
    rw [hFin4]
    dsimp only [entries]
    rw [list_flatMap_map_sum]
    have hEach (a : Key) : ((oneKey a).map f).sum = if a = x then m a else 0 := by
      dsimp only [oneKey, f]
      rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
      by_cases hax : a = x
      · subst hax
        by_cases hpos : 0 ≤ m a
        · simp only [ite_true, hpos, twoScaleOccSign, mul_one]
          rcases Int.natAbs_eq (m a) with h | h <;> linarith
        · simp only [ite_true, hpos, ite_false, twoScaleOccSign, mul_neg_one]
          rcases Int.natAbs_eq (m a) with h | h <;> linarith
      · simp [hax]
    have hMapEq : (m.support.toList.map fun a => ((oneKey a).map f).sum) =
        m.support.toList.map (fun a => if a = x then m a else 0) :=
      List.map_congr_left fun a _ => hEach a
    rw [hMapEq, finset_sum_toList_map]
    by_cases hx : x ∈ m.support
    · simp [hx]
    · simp [hx, Finsupp.notMem_support_iff.mp hx]
  · intro i
    dsimp only [l]
    split_ifs with h
    · have hmem : entries[i.val] ∈ entries := List.getElem_mem h
      rw [List.mem_flatMap] at hmem
      obtain ⟨a, ha, hrep⟩ := hmem
      rw [List.mem_replicate] at hrep
      rw [hrep.2]
      exact Finset.mem_toList.mp ha
    · exact ha₀

private theorem twoScaleClusterTests_complete {Key : Type*} [Fintype Key] [DecidableEq Key]
    (zone : Key → Finset Key) (m : Key →₀ ℤ) (hmany : 2 ≤ m.support.card)
    (mass : (∑ a ∈ m.support, |(m a : ℝ)|) ≤ 4)
    (nearby : ∀ a ∈ m.support, ∀ b ∈ m.support, b ∈ zone a) :
    ∃ s : Fin 4 → Fin 3, ∃ l : Fin 4 → Key,
      (some s, l) ∈ twoScaleClusterTests zone ∧
      twoScaleOccWord s l = m ∧ ∀ i, l i ∈ m.support := by
  have nz : m ≠ 0 := by rintro rfl; simp at hmany
  obtain ⟨s, l, heq, hkeep⟩ := twoScaleOccWord_of_mass m nz mass
  refine ⟨s, l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => nearby _ (hkeep i) _ (hkeep j), ?_⟩,
    heq, hkeep⟩
  simpa only [heq] using hmany

private def condProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Measure Ω :=
  (μ univ)⁻¹ • μ

private theorem condProb_isProbability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (hpos : μ univ ≠ 0) : IsProbabilityMeasure (condProb μ) := by
  constructor
  simp only [condProb, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hpos (measure_ne_top μ univ)

private theorem comap_subtype_coe_univ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {U : Set Ω} (hU : MeasurableSet U) :
    (μ.comap ((↑) : U → Ω)) univ = μ U := by
  have hemb := MeasurableEmbedding.subtype_coe hU
  rw [Measure.comap_apply _ hemb.injective (fun _ hs => hemb.measurableSet_image.mpr hs) _ MeasurableSet.univ]
  simp

private theorem raw_stratum_product_measure' {I : Type*} [Fintype I]
    (X : I → Type*) [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    (U : ∀ i, Set (X i)) (meas : ∀ i, MeasurableSet (U i)) (positive : ∀ i, 0 < μ i (U i)) :
    let fiber := fun i => (μ i).comap ((↑) : U i → X i)
    let law := fun i => condProb (fiber i)
    let read : ((i : I) → ↥(U i)) → ((i : I) → X i) := fun x i => (x i).val
    (∏ i, μ i (U i)) • (Measure.pi law).map read =
      (Measure.pi μ).restrict (Set.univ.pi U) := by
  intro fiber law read
  have total (i : I) : fiber i univ = μ i (U i) := comap_subtype_coe_univ (μ i) (meas i)
  have (i : I) : IsFiniteMeasure (fiber i) := ⟨(total i).trans_lt (measure_lt_top (μ i) (U i))⟩
  have (i : I) : IsProbabilityMeasure (law i) :=
    condProb_isProbability (fiber i) ((total i).trans_ne (positive i).ne')
  have hread : Measurable read :=
    measurable_pi_iff.mpr fun i => measurable_subtype_coe.comp (measurable_pi_apply i)
  rw [Measure.restrict_pi_pi]
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hread (MeasurableSet.univ_pi hs)]
  have pre : read ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun i => ((↑) : U i → X i) ⁻¹' s i) := rfl
  rw [pre, Measure.pi_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change μ i (U i) * (((fiber i univ)⁻¹ • fiber i) (((↑) : U i → X i) ⁻¹' s i)) = _
  rw [Measure.smul_apply, smul_eq_mul, total i, ← mul_assoc,
    ENNReal.mul_inv_cancel (positive i).ne' (measure_ne_top _ _), one_mul, Measure.restrict_apply (hs i)]
  have hemb := MeasurableEmbedding.subtype_coe (meas i)
  rw [Measure.comap_apply _ hemb.injective (fun _ h => hemb.measurableSet_image.mpr h) _ (hemb.measurable (hs i))]
  have himg : ((↑) : U i → X i) '' (((↑) : U i → X i) ⁻¹' s i) = s i ∩ U i := by
    ext x; simp [and_comm]
  rw [himg]

private theorem raw_stratum_rectangle_bound' {I : Type*} [Fintype I]
    (X : I → Type*) [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    (U : ∀ i, Set (X i)) (meas : ∀ i, MeasurableSet (U i)) (reserve : ℝ≥0) (rp : 0 < reserve)
    (floor : ∀ i, (reserve : ℝ≥0∞) ≤ μ i (U i)) (A : Set ((i : I) → X i)) (ha : MeasurableSet A) :
    let law := fun i => condProb ((μ i).comap ((↑) : U i → X i))
    let read : ((i : I) → ↥(U i)) → ((i : I) → X i) := fun x i => (x i).val
    (Measure.pi law).real (read ⁻¹' A) ≤ (Measure.pi μ).real A / (reserve : ℝ) ^ Fintype.card I := by
  intro law read
  have hr : (0 : ℝ≥0∞) < reserve := by exact_mod_cast rp
  have hp (i : I) : 0 < μ i (U i) := hr.trans_le (floor i)
  have eqn := raw_stratum_product_measure' X μ U meas hp
  have hread : Measurable read :=
    measurable_pi_iff.mpr fun i => measurable_subtype_coe.comp (measurable_pi_apply i)
  have price : (reserve : ℝ≥0∞) ^ Fintype.card I * (Measure.pi law) (read ⁻¹' A) ≤ (Measure.pi μ) A := by
    have counted : (reserve : ℝ≥0∞) ^ Fintype.card I ≤ ∏ i, μ i (U i) := by
      simpa only [Finset.prod_const, Finset.card_univ] using
        (Finset.prod_le_prod (s := Finset.univ) fun i _ => floor i)
    calc
      _ ≤ (∏ i, μ i (U i)) * (Measure.pi law) (read ⁻¹' A) := mul_le_mul' counted le_rfl
      _ = ((∏ i, μ i (U i)) • (Measure.pi law).map read) A := by
        rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hread ha]
      _ = ((Measure.pi μ).restrict (Set.univ.pi U)) A :=
        congrArg (fun ν : Measure ((i : I) → X i) => ν A) eqn
      _ ≤ (Measure.pi μ) A := by rw [Measure.restrict_apply ha]; exact measure_mono inter_subset_left
  have realPrice := ENNReal.toReal_mono (measure_ne_top (Measure.pi μ) A) price
  rw [le_div_iff₀ (pow_pos (by exact_mod_cast rp) _)]
  simpa only [MeasureTheory.measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.coe_toReal, mul_comm] using realPrice

private theorem joint_sampled_section_bound' {Key : Type*} [Fintype Key]
    (X : Key → Type*) [∀ i, MeasurableSpace (X i)] (law : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (law i)]
    (p : Key → Prop) [DecidablePred p] (bad : Set ((i : Key) → X i))
    (meas : MeasurableSet bad) (price : ℝ≥0)
    (bound : ∀ y : (i : {j : Key // ¬ p j}) → X i.val,
      (Measure.pi (fun i : {j : Key // p j} => law i.val)).real
        {x | (MeasurableEquiv.piEquivPiSubtypeProd X p).symm (x, y) ∈ bad} ≤ (price : ℝ)) :
    (Measure.pi law).real bad ≤ price := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd X p
  let inner := Measure.pi (fun i : {j : Key // p j} => law i.val)
  let outer := Measure.pi (fun i : {j : Key // ¬ p j} => law i.val)
  let event := e.symm ⁻¹' bad
  have eventMeas : MeasurableSet event := e.symm.measurable meas
  have map : MeasurePreserving e (Measure.pi law) (inner.prod outer) :=
    measurePreserving_piEquivPiSubtypeProd law p
  have pair : (Measure.pi law) bad = (inner.prod outer) event := by
    rw [← map.map_eq, Measure.map_apply e.measurable eventMeas]
    congr 1; ext x; simp only [event, Set.mem_preimage, e.symm_apply_apply]
  have priceBound : (Measure.pi law) bad ≤ (price : ℝ≥0∞) := by
    rw [pair, Measure.prod_apply_symm eventMeas]
    calc
      _ ≤ ∫⁻ _y, (price : ℝ≥0∞) ∂outer := lintegral_mono fun y => by
        have cost := ENNReal.ofReal_le_ofReal (bound y)
        rwa [ofReal_measureReal, ENNReal.ofReal_coe_nnreal] at cost
      _ = _ := by simp [outer]
  simpa only [measureReal_def, ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top priceBound

private theorem actual_raw_strata_sections' {Key : Type*} [Fintype Key]
    (X : Key → Type*) [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]
    (U : ∀ i, Set (X i)) (meas : ∀ i, MeasurableSet (U i)) (reserve : ℝ≥0) (rp : 0 < reserve)
    (floor : ∀ i, (reserve : ℝ≥0∞) ≤ μ i (U i)) (p : Key → Prop) [DecidablePred p]
    (B : Set ((i : Key) → X i)) (badMeas : MeasurableSet B) (price : ℝ≥0)
    (sections : ∀ y : (i : {j : Key // ¬ p j}) → ↥(U i.val),
      (Measure.pi (fun i : {j : Key // p j} => μ i.val)).real
        {x | (MeasurableEquiv.piEquivPiSubtypeProd X p).symm
          (x, fun i => (y i).val) ∈ B} ≤ price) :
    let law := fun i => condProb ((μ i).comap ((↑) : U i → X i))
    (Measure.pi law).real {x | (fun i => (x i).val) ∈ B} ≤
      (price : ℝ) / (reserve : ℝ) ^ Fintype.card {j : Key // p j} := by
  intro law
  let fiber (i : Key) := (μ i).comap ((↑) : U i → X i)
  have total (i : Key) : fiber i univ = μ i (U i) := comap_subtype_coe_univ (μ i) (meas i)
  have (i : Key) : IsFiniteMeasure (fiber i) := ⟨(total i).trans_lt (measure_lt_top (μ i) (U i))⟩
  have hr : (0 : ℝ≥0∞) < reserve := by exact_mod_cast rp
  have (i : Key) : IsProbabilityMeasure (law i) :=
    condProb_isProbability (fiber i) ((total i).trans_ne ((hr.trans_le (floor i)).ne'))
  let e := MeasurableEquiv.piEquivPiSubtypeProd X p
  let eU := MeasurableEquiv.piEquivPiSubtypeProd (fun i => ↥(U i)) p
  let read : ((i : Key) → ↥(U i)) → ((i : Key) → X i) := fun x i => (x i).val
  have hread : Measurable read :=
    measurable_pi_iff.mpr fun i => measurable_subtype_coe.comp (measurable_pi_apply i)
  apply joint_sampled_section_bound' (fun i => ↥(U i)) law p (read ⁻¹' B)
    (hread badMeas) (price / reserve ^ Fintype.card {j : Key // p j})
  intro y
  let test : Set ((i : {j : Key // p j}) → X i.val) := {x | e.symm (x, fun i => (y i).val) ∈ B}
  have testMeas : MeasurableSet test :=
    (e.symm.measurable.comp (measurable_id.prodMk measurable_const)) badMeas
  have fromRaw := raw_stratum_rectangle_bound' (fun i : {j : Key // p j} => X i.val)
    (fun i => μ i.val) (fun i => U i.val) (fun i => meas i.val)
    reserve rp (fun i => floor i.val) test testMeas
  have rule : (fun x : (i : {j : Key // p j}) → ↥(U i.val) => read (eU.symm (x, y))) =
      (fun x => e.symm (fun i => (x i).val, fun i => (y i).val)) := by
    funext x j
    by_cases hj : p j <;>
      simp [read, eU, e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hj]
  have hPreEq : (fun x : (i : {j : Key // p j}) → ↥(U i.val) => read (eU.symm (x, y))) ⁻¹' B =
      (fun x : (i : {j : Key // p j}) → ↥(U i.val) => fun i => (x i).val) ⁻¹' test := by
    rw [rule]; rfl
  change (Measure.pi (fun i : {j : Key // p j} => law i.val)).real
    ((fun x => read (eU.symm (x, y))) ⁻¹' B) ≤ _
  rw [hPreEq]
  simpa only [NNReal.coe_div, NNReal.coe_pow] using
    fromRaw.trans (div_le_div_of_nonneg_right (sections y) (pow_nonneg reserve.property _))

private def twoRawLabels' {Key : Type*} (a b : Key) (ne : a ≠ b) :
    Fin 2 ≃ {x : Key // x = a ∨ x = b} :=
  Equiv.ofBijective (Fin.cases (⟨a, Or.inl rfl⟩ : {x : Key // x = a ∨ x = b}) (fun _ => ⟨b, Or.inr rfl⟩)) (by
    constructor
    · intro i j eqn
      fin_cases i <;> fin_cases j <;> first | rfl | exact (ne (congrArg Subtype.val eqn)).elim |
        exact (ne (congrArg Subtype.val eqn).symm).elim
    · rintro ⟨x, h | h⟩
      · exact ⟨0, Subtype.ext h.symm⟩
      · exact ⟨1, Subtype.ext h.symm⟩)

private theorem two_raw_labels_law' {Key : Type*} [Fintype Key] [DecidableEq Key] (X : Key → Type*)
    [∀ a, MeasurableSpace (X a)] (μ : ∀ a, Measure (X a)) [∀ a, IsFiniteMeasure (μ a)]
    (a b : Key) (ne : a ≠ b) :
    MeasurePreserving (fun f : (x : {j : Key // j = a ∨ j = b}) → X x.val =>
        (f ⟨a, Or.inl rfl⟩, f ⟨b, Or.inr rfl⟩))
      (Measure.pi (fun x : {j : Key // j = a ∨ j = b} => μ x.val)) ((μ a).prod (μ b)) := by
  let name : Fin 2 ≃ {j : Key // j = a ∨ j = b} := twoRawLabels' a b ne
  let Y := fun j : {j : Key // j = a ∨ j = b} => X j.val
  let reindex := MeasurableEquiv.piCongrLeft Y name
  have h₁ := measurePreserving_piCongrLeft (fun i : {j : Key // j = a ∨ j = b} => μ i.val) name
  have h₂ := measurePreserving_piFinTwo (fun i : Fin 2 => μ (name i).val)
  have read (f : (x : {j : Key // j = a ∨ j = b}) → X x.val) (k : Fin 2) : reindex.symm f k = f (name k) := by
    have value := MeasurableEquiv.piCongrLeft_apply_apply name (reindex.symm f) k
    change reindex (reindex.symm f) (name k) = _ at value
    rw [reindex.apply_symm_apply] at value
    exact value.symm
  have exactRead : (fun f : (x : {j : Key // j = a ∨ j = b}) → X x.val =>
        (f ⟨a, Or.inl rfl⟩, f ⟨b, Or.inr rfl⟩)) =
      (MeasurableEquiv.piFinTwo (fun j : Fin 2 => Y (name j))) ∘ reindex.symm := by
    funext f
    exact Prod.ext (read f 0).symm (read f 1).symm
  rw [exactRead]
  exact h₂.comp (h₁.symm reindex)

/-- One independent draw. The chosen anchor carries its own time scale and determinant
floor. Its nomination is fixed when the shifted two-label estimate is supplied,
not after the draw. -/
theorem twoSchedule_quartic_joint_avoidance_nominated
    {Key V J : Type*} [Fintype Key] [DecidableEq Key] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (Θ : Key → Type*) [∀ a, MeasurableSpace (Θ a)]
    (μ : ∀ a, Measure (Θ a)) [∀ a, IsFiniteMeasure (μ a)]
    (U : ∀ a, Set (Θ a)) (opened : ∀ a, MeasurableSet (U a))
    (reserve : ℝ≥0) (rp : 0 < reserve) (floor : ∀ a, (reserve : ℝ≥0∞) ≤ μ a (U a))
    (pencil : Key → V → Matrix J J ℝ) (hPencilCont : ∀ a, Continuous (fun v => (pencil a v).det))
    (ordBad : ∀ a, Set (Θ a))
    (frozen : ∀ a b : Key, Θ b → V) (hFrozenMeas : ∀ a b, Measurable (frozen a b))
    (wave : Key → ℝ) (ref tol : Key → ℝ) (chosen : (Key →₀ ℤ) → Key → Prop)
    (zone : Key → Finset Key) (m : ℕ) (hZoneCard : ∀ a, (zone a).card ≤ m)
    (single pair : ℝ≥0)
    (ordinary : ∀ a, (μ a).real (ordBad a) ≤ single)
    (mixed : ∀ (s : Fin 4 → Fin 3) (letters : Fin 4 → Key),
      (some s, letters) ∈ twoScaleClusterTests zone →
      let w := twoScaleOccWord s letters
      let c := fun a i => (w i : ℝ) * (ref a / wave i)
      ∃ a ∈ w.support, chosen w a ∧ ∃ b ∈ w.support, a ≠ b ∧ ∀ shift : V,
        ((μ a).prod (μ b)).real {x : Θ a × Θ b |
          |(pencil a (shift + c a a • frozen a a x.1 + c a b • frozen a b x.2)).det| ≤ tol a} ≤ pair)
    (hLLL : Real.exp 1 * ((single : ℝ) / reserve + (pair : ℝ) / (reserve : ℝ) ^ 2) *
      ((4 * (82 * m ^ 4) : ℕ) + 1 : ℝ) < 1) :
    ∃ pick : (a : Key) → ↥(U a),
      (∀ a, a ∈ zone a → (pick a).val ∉ ordBad a) ∧
      ∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ a ∈ full.support, |(full a : ℝ)|) ≤ 4 →
        (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
        ∃ a ∈ full.support, chosen full a ∧
          let coeff := fun b : Key => (full b : ℝ) * (ref a / wave b)
          tol a < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b (pick b).val)).det| := by
  let tests := twoScaleClusterTests zone
  let fiber (a : Key) := (μ a).comap ((↑) : U a → Θ a)
  have total (a : Key) : fiber a univ = μ a (U a) := comap_subtype_coe_univ (μ a) (opened a)
  have (a : Key) : IsFiniteMeasure (fiber a) := ⟨(total a).trans_lt (measure_lt_top (μ a) (U a))⟩
  have hr : (0 : ℝ≥0∞) < reserve := by exact_mod_cast rp
  let law (a : Key) := condProb (fiber a)
  have (a : Key) : IsProbabilityMeasure (law a) :=
    condProb_isProbability (fiber a) ((total a).trans_ne ((hr.trans_le (floor a)).ne'))
  let anchorOf (e : TwoScaleClusterTest Key) : Key := match e.1 with
    | none => e.2 0
    | some s => if ok : (some s, e.2) ∈ tests then (mixed s e.2 ok).choose else e.2 0
  let badLocal (e : TwoScaleClusterTest Key) : Set ((i : Fin 4) → ↥(U (e.2 i))) :=
    match e.1 with
    | none => {t | (t 0).val ∈ toMeasurable (μ (e.2 0)) (ordBad (e.2 0))}
    | some s => {t | 2 ≤ (twoScaleOccWord s e.2).support.card ∧
        |(pencil (anchorOf e) (∑ i : Fin 4,
          ((twoScaleOccSign (s i) : ℝ) * (ref (anchorOf e) / wave (e.2 i))) •
            frozen (anchorOf e) (e.2 i) (t i).val)).det| ≤ tol (anchorOf e)}
  have hBadMeas (e : TwoScaleClusterTest Key) : MeasurableSet (badLocal e) := by
    rcases e with ⟨tag, letters⟩
    cases tag with
    | none =>
      exact (measurable_subtype_coe.comp (measurable_pi_apply 0)) (measurableSet_toMeasurable _ _)
    | some s =>
      change MeasurableSet {t : (i : Fin 4) → ↥(U (letters i)) | _ ∧ _}
      by_cases enough : 2 ≤ (twoScaleOccWord s letters).support.card
      · simp only [enough, true_and]
        apply measurableSet_le _ measurable_const
        exact continuous_abs.measurable.comp ((hPencilCont _).measurable.comp
          (Finset.measurable_sum _ fun i _ =>
            ((hFrozenMeas _ _).comp (measurable_subtype_coe.comp (measurable_pi_apply i))).const_smul _))
      · simp [enough]
  let Ω := (a : Key) → ↥(U a)
  let mu := Measure.pi law
  let A (e : TwoScaleClusterTest Key) : Set Ω := {pick | (fun i => pick (e.2 i)) ∈ badLocal e}
  have hMarg (e : TwoScaleClusterTest Key) (he : e ∈ tests) :
      mu.real (A e) ≤ (single : ℝ) / reserve + (pair : ℝ) / (reserve : ℝ) ^ 2 := by
    rcases e with ⟨tag, letters⟩
    cases tag with
    | none =>
      let a := letters 0
      let B : Set (Θ a) := toMeasurable (μ a) (ordBad a)
      have hBmeas : MeasurableSet B := measurableSet_toMeasurable _ _
      have hBprice : (μ a).real B ≤ single := by
        simpa only [B, measureReal_def, measure_toMeasurable] using ordinary a
      have heval := MeasureTheory.measurePreserving_eval law a
      have hpre : A (none, letters) = Function.eval a ⁻¹' (((↑) : U a → Θ a) ⁻¹' B) := rfl
      have hsetMeas : MeasurableSet (((↑) : U a → Θ a) ⁻¹' B) := measurable_subtype_coe hBmeas
      have hlawEq : mu.real (A (none, letters)) = (law a).real (((↑) : U a → Θ a) ⁻¹' B) := by
        rw [hpre]
        exact heval.measureReal_preimage hsetMeas.nullMeasurableSet
      have hfval : fiber a (((↑) : U a → Θ a) ⁻¹' B) ≤ μ a B := by
        have hemb := MeasurableEmbedding.subtype_coe (opened a)
        rw [Measure.comap_apply _ hemb.injective (fun _ h => hemb.measurableSet_image.mpr h) _ hsetMeas]
        exact measure_mono (Set.image_preimage_subset _ _)
      have hsub : (reserve : ℝ≥0∞) * law a (((↑) : U a → Θ a) ⁻¹' B) ≤ μ a B := by
        change (reserve : ℝ≥0∞) * (((fiber a univ)⁻¹ • fiber a) (((↑) : U a → Θ a) ⁻¹' B)) ≤ μ a B
        rw [Measure.smul_apply, smul_eq_mul, total a, ← mul_assoc]
        calc
          (reserve : ℝ≥0∞) * (μ a (U a))⁻¹ * fiber a (((↑) : U a → Θ a) ⁻¹' B)
              ≤ (μ a (U a)) * (μ a (U a))⁻¹ * fiber a (((↑) : U a → Θ a) ⁻¹' B) :=
            mul_le_mul' (mul_le_mul' (floor a) le_rfl) le_rfl
          _ = fiber a (((↑) : U a → Θ a) ⁻¹' B) := by
            rw [ENNReal.mul_inv_cancel ((hr.trans_le (floor a)).ne') (measure_ne_top _ _), one_mul]
          _ ≤ μ a B := hfval
      have hReal : mu.real (A (none, letters)) ≤ (single : ℝ) / reserve := by
        rw [hlawEq, le_div_iff₀ (show (0 : ℝ) < reserve by exact_mod_cast rp), mul_comm]
        have hToReal := ENNReal.toReal_mono (measure_ne_top (μ a) B) hsub
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hToReal
        exact hToReal.trans hBprice
      exact hReal.trans (le_add_of_nonneg_right (div_nonneg pair.property (sq_nonneg _)))
    | some s =>
      let e : TwoScaleClusterTest Key := (some s, letters)
      let w := twoScaleOccWord s letters
      let a := (mixed s letters he).choose
      let c := fun i => (w i : ℝ) * (ref a / wave i)
      have haSpec := (mixed s letters he).choose_spec
      obtain ⟨b, hb, hne, hPairBd⟩ := haSpec.2.2
      have hAnc : anchorOf e = a := by
        show (if ok : (some s, letters) ∈ tests then (mixed s letters ok).choose else letters 0) = a
        split_ifs with h
        · rfl
        · exact absurd he h
      let B : Set ((i : Key) → Θ i) :=
        {v | |(pencil a (∑ i ∈ w.support, c i • frozen a i (v i))).det| ≤ tol a}
      have hBmeas : MeasurableSet B := by
        apply measurableSet_le _ measurable_const
        exact continuous_abs.measurable.comp ((hPencilCont a).measurable.comp
          (Finset.measurable_sum _ fun i _ =>
            ((hFrozenMeas a i).comp (measurable_pi_apply i)).const_smul (c i)))
      let pS : Key → Prop := fun x => x = a ∨ x = b
      have hne' : a ≠ b := hne
      have hCard : Fintype.card {j : Key // pS j} = 2 :=
        (Fintype.card_congr (twoRawLabels' a b hne')).symm.trans (Fintype.card_fin 2)
      have hSec := actual_raw_strata_sections' Θ μ U opened reserve rp floor pS B hBmeas pair (by
        intro y
        let tail := (w.support.erase a).erase b
        have hirrel (i : Key) (hi : i ∈ tail) : ¬ pS i := by
          have d1 := Finset.mem_erase.mp hi
          have d2 := Finset.mem_erase.mp d1.2
          rintro (rfl | rfl)
          · exact d2.1 rfl
          · exact d1.1 rfl
        let shift := ∑ i ∈ tail.attach, c i.val • frozen a i.val (y ⟨i.val, hirrel _ i.property⟩).val
        let read := fun x : (i : {j : Key // pS j}) → Θ i.val => (x ⟨a, Or.inl rfl⟩, x ⟨b, Or.inr rfl⟩)
        let tested : Set (Θ a × Θ b) :=
          {z | |(pencil a (shift + c a • frozen a a z.1 + c b • frozen a b z.2)).det| ≤ tol a}
        have htm : MeasurableSet tested := by
          apply measurableSet_le _ measurable_const
          exact continuous_abs.measurable.comp ((hPencilCont a).measurable.comp
            ((measurable_const.add (((hFrozenMeas a a).comp measurable_fst).const_smul (c a))).add
              (((hFrozenMeas a b).comp measurable_snd).const_smul (c b))))
        have hcoords (x : (i : {j : Key // pS j}) → Θ i.val) :
            (∑ i ∈ w.support, c i • frozen a i
              ((MeasurableEquiv.piEquivPiSubtypeProd Θ pS).symm (x, fun i => (y i).val) i)) =
              shift + c a • frozen a a (read x).1 + c b • frozen a b (read x).2 := by
          let g := fun i => c i • frozen a i
            ((MeasurableEquiv.piEquivPiSubtypeProd Θ pS).symm (x, fun i => (y i).val) i)
          have haS : pS a := Or.inl rfl
          have hbS : pS b := Or.inr rfl
          have hga : g a = c a • frozen a a (read x).1 := by
            simp [g, read, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, haS]
          have hgb : g b = c b • frozen a b (read x).2 := by
            simp [g, read, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hbS]
          have hgt : (∑ i ∈ tail, g i) = shift := by
            rw [← Finset.sum_attach]
            apply Finset.sum_congr rfl
            intro i _
            simp [g, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hirrel i.val i.property]
          have hba : b ∈ w.support.erase a := Finset.mem_erase.mpr ⟨hne'.symm, hb⟩
          have s0 := Finset.sum_erase_add _ g haSpec.1
          have s1 := Finset.sum_erase_add _ g hba
          change (∑ i ∈ w.support, g i) = _
          rw [← s0, ← s1]
          change (∑ i ∈ tail, g i) + g b + g a = _
          rw [hgt, hga, hgb]; abel
        have hsame : {x : (i : {j : Key // pS j}) → Θ i.val |
            (MeasurableEquiv.piEquivPiSubtypeProd Θ pS).symm (x, fun i => (y i).val) ∈ B} =
            read ⁻¹' tested := by
          ext x
          change |(pencil a _).det| ≤ tol a ↔ |(pencil a _).det| ≤ tol a
          rw [hcoords x]
        have hpres := two_raw_labels_law' Θ μ a b hne'
        rw [hsame, hpres.measureReal_preimage htm.nullMeasurableSet]
        exact hPairBd shift)
      rw [hCard] at hSec
      have hSub : A e ⊆ {x : Ω | (fun i => (x i).val) ∈ B} := by
        intro x hx
        have hid := twoScaleOccWord_read s letters (fun i => (ref a / wave i) • frozen a i (x i).val)
        dsimp only at hid
        simp only [smul_smul] at hid
        have hdet := hx.2
        rw [hAnc] at hdet
        change |(pencil a (∑ i ∈ w.support, c i • frozen a i (x i).val)).det| ≤ tol a
        rw [show (∑ i ∈ w.support, c i • frozen a i (x i).val) =
          ∑ i : Fin 4, ((twoScaleOccSign (s i) : ℝ) * (ref a / wave (letters i))) •
            frozen a (letters i) (x (letters i)).val from hid]
        exact hdet
      exact (measureReal_mono hSub).trans
        (hSec.trans (le_add_of_nonneg_left (div_nonneg single.property reserve.property)))
  let source (a : Key) : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun pick : Ω => pick a) inferInstance
  have sourceMeas (a : Key) : source a ≤ (inferInstance : MeasurableSpace Ω) :=
    measurable_iff_comap_le.mp (measurable_pi_apply a)
  have independent : ProbabilityTheory.iIndep source mu :=
    (ProbabilityTheory.iIndepFun_pi (μ := law) (X := fun _ => id)
      fun _ => aemeasurable_id).iIndep
  let leaves (e : TwoScaleClusterTest Key) : Finset Key := Finset.univ.image e.2
  let hits (a : Key) : Finset (TwoScaleClusterTest Key) := tests.filter fun e => a ∈ leaves e
  have readable (e : TwoScaleClusterTest Key) :
      MeasurableSet[⨆ a ∈ (leaves e : Set Key), source a] (A e) := by
    let Z := ⨆ a ∈ (leaves e : Set Key), source a
    have singleM (a : Key) (ha : a ∈ leaves e) :
        @Measurable Ω ↥(U a) Z inferInstance (fun pick => pick a) :=
      measurable_iff_comap_le.mpr (le_iSup₂_of_le a (Finset.mem_coe.mpr ha) le_rfl)
    have tupleM : @Measurable Ω ((j : Fin 4) → ↥(U (e.2 j))) Z inferInstance
        (fun pick j => pick (e.2 j)) :=
      measurable_pi_iff.mpr fun j => singleM _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exact tupleM (hBadMeas e)
  have hLeafCard (e : TwoScaleClusterTest Key) : (leaves e).card ≤ 4 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_image_le (s := (Finset.univ : Finset (Fin 4))) (f := e.2)
  have hWithin (e : TwoScaleClusterTest Key) (he : e ∈ tests) (j k : Fin 4) :
      e.2 k ∈ zone (e.2 j) := (Finset.mem_filter.mp he).2.1 j k
  have hHitsCard (a : Key) : (hits a).card ≤ 82 * m ^ 4 := by
    have localLeaf (e : ↥(hits a)) (k : Fin 4) : e.val.2 k ∈ zone a := by
      have he := Finset.mem_filter.mp e.property
      obtain ⟨j, _, eqn⟩ := Finset.mem_image.mp he.2
      exact Eq.mp (congrArg (fun S => e.val.2 k ∈ S) (congrArg zone eqn)) (hWithin e.val he.1 j k)
    let encode (e : ↥(hits a)) : Option (Fin 4 → Fin 3) × (Fin 4 → ↥(zone a)) :=
      (e.val.1, fun k => ⟨e.val.2 k, localLeaf e k⟩)
    have inj : Injective encode := by
      intro e f eqn
      apply Subtype.ext
      refine Prod.ext (congrArg (fun v : Option (Fin 4 → Fin 3) × (Fin 4 → ↥(zone a)) => v.1) eqn) ?_
      funext k
      exact congrArg (fun v : Option (Fin 4 → Fin 3) × (Fin 4 → ↥(zone a)) => (v.2 k).val) eqn
    have hcard := Fintype.card_le_of_injective encode inj
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      card_option_fin4_fin3] at hcard
    exact hcard.trans (Nat.mul_le_mul_left 82 (Nat.pow_le_pow_left (hZoneCard a) 4))
  have hInc (e : TwoScaleClusterTest Key) (he : e ∈ tests) (a : Key) (ha : a ∈ leaves e) :
      e ∈ hits a ∧ (hits a).card ≤ 82 * m ^ 4 + 1 :=
    ⟨Finset.mem_filter.mpr ⟨he, ha⟩, (hHitsCard a).trans (Nat.le_succ _)⟩
  have hMass := CompactParametrix.finite_local_lemma_avoidance_of_coordinate_incidence
    mu source sourceMeas independent tests A leaves hits 4 (82 * m ^ 4)
    ((single : ℝ) / reserve + (pair : ℝ) / (reserve : ℝ) ^ 2)
    (fun e _ => readable e) (fun e _ => hLeafCard e) hInc hMarg hLLL
  have hNZ : mu (⋂ e ∈ tests, (A e)ᶜ) ≠ 0 := by
    intro hzero
    rw [measureReal_def, hzero, ENNReal.toReal_zero] at hMass
    exact not_le_of_gt (Real.exp_pos _) hMass
  obtain ⟨pick, hGood⟩ := nonempty_of_measure_ne_zero hNZ
  have hAvoid (e : TwoScaleClusterTest Key) (he : e ∈ tests) : (fun j => pick (e.2 j)) ∉ badLocal e :=
    Set.mem_iInter₂.mp hGood e he
  refine ⟨pick, ?_, ?_⟩
  · intro a ha hfail
    let e : TwoScaleClusterTest Key := (none, fun _ => a)
    have he : e ∈ tests := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => ha, fun _ => rfl⟩
    exact hAvoid e he (subset_toMeasurable _ _ hfail)
  · intro full hmany hmass hvis
    obtain ⟨s, l, he, heq, _⟩ := twoScaleClusterTests_complete zone full hmany hmass hvis
    let e : TwoScaleClusterTest Key := (some s, l)
    let a := (mixed s l he).choose
    have ha : a ∈ (twoScaleOccWord s l).support := (mixed s l he).choose_spec.1
    have hAnc : anchorOf e = a := by
      show (if ok : (some s, l) ∈ tests then (mixed s l ok).choose else l 0) = a
      split_ifs with h
      · rfl
      · exact absurd he h
    have designated : chosen (twoScaleOccWord s l) a := (mixed s l he).choose_spec.2.1
    refine ⟨a, heq ▸ ha, heq ▸ designated, ?_⟩
    apply lt_of_not_ge
    intro hfail
    apply hAvoid e he
    refine ⟨heq ▸ hmany, ?_⟩
    rw [hAnc]
    have hid := twoScaleOccWord_read s l (fun i => (ref a / wave i) • frozen a i (pick i).val)
    dsimp only at hid
    simp only [smul_smul, heq] at hid
    rw [← hid]
    exact hfail
#print axioms twoSchedule_quartic_joint_avoidance_nominated

/-- **Self-Contained Joint LLL Avoidance on `Key` (for `Key = KeyL ⊕ KeyR` with `m = mL + mR`)**:
Given single-coordinate ordinary failure bounds `≤ single` and pairwise mixed-pencil determinant
failure bounds `≤ pair` on the unconditioned laws `μ a`, plus the conditioned stratum floor
`reserve ≤ μ a (U a)` and the LLL inequality
`Real.exp 1 * (single / reserve + pair / reserve^2) * ((4 * (82 * m^4) : ℕ) + 1 : ℝ) < 1`,
produces ONE joint draw `ω : ∀ a : Key, ↥(U a)` simultaneously satisfying:
1. Ordinary avoidance `∀ a, a ∈ zone a → (ω a).val ∉ ordBad a`, AND
2. Existential anchor-determinant lower bound for EVERY local mixed word `full : Key →₀ ℤ`:
   `2 ≤ full.support.card → (∑ a ∈ full.support, |(full a : ℝ)|) ≤ 4 → (∀ a b ∈ full.support, b ∈ zone a) →
     ∃ a ∈ full.support, tol < |(pencil a (∑ b ∈ full.support, ((full b : ℝ) * (ref / wave b)) • frozen a b (ω b).val)).det|`! -/
theorem twoSchedule_quartic_joint_avoidance_direct
    {Key V J : Type*} [Fintype Key] [DecidableEq Key] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (Θ : Key → Type*) [∀ a, MeasurableSpace (Θ a)]
    (μ : ∀ a, Measure (Θ a)) [∀ a, IsFiniteMeasure (μ a)]
    (U : ∀ a, Set (Θ a)) (opened : ∀ a, MeasurableSet (U a))
    (reserve : ℝ≥0) (rp : 0 < reserve) (floor : ∀ a, (reserve : ℝ≥0∞) ≤ μ a (U a))
    (pencil : Key → V → Matrix J J ℝ) (hPencilCont : ∀ a, Continuous (fun v => (pencil a v).det))
    (ordBad : ∀ a, Set (Θ a))
    (frozen : ∀ a b : Key, Θ b → V) (hFrozenMeas : ∀ a b, Measurable (frozen a b))
    (wave : Key → ℝ) (ref tol : ℝ)
    (zone : Key → Finset Key) (m : ℕ) (hZoneCard : ∀ a, (zone a).card ≤ m)
    (single pair : ℝ≥0)
    (ordinary : ∀ a, (μ a).real (ordBad a) ≤ single)
    (mixed : ∀ (s : Fin 4 → Fin 3) (letters : Fin 4 → Key),
      (some s, letters) ∈ twoScaleClusterTests zone →
      let w := twoScaleOccWord s letters
      let c := fun i => (w i : ℝ) * (ref / wave i)
      ∃ a ∈ w.support, ∃ b ∈ w.support, a ≠ b ∧ ∀ shift : V,
        ((μ a).prod (μ b)).real {x : Θ a × Θ b |
          |(pencil a (shift + c a • frozen a a x.1 + c b • frozen a b x.2)).det| ≤ tol} ≤ pair)
    (hLLL : Real.exp 1 * ((single : ℝ) / reserve + (pair : ℝ) / (reserve : ℝ) ^ 2) *
      ((4 * (82 * m ^ 4) : ℕ) + 1 : ℝ) < 1) :
    ∃ pick : (a : Key) → ↥(U a),
      (∀ a, a ∈ zone a → (pick a).val ∉ ordBad a) ∧
      ∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ a ∈ full.support, |(full a : ℝ)|) ≤ 4 →
        (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
        ∃ a ∈ full.support,
          let coeff := fun b : Key => (full b : ℝ) * (ref / wave b)
          tol < |(pencil a (∑ b ∈ full.support, coeff b • frozen a b (pick b).val)).det| := by
  obtain ⟨pick,singleton,avoids⟩ :=
    twoSchedule_quartic_joint_avoidance_nominated Θ μ U opened reserve rp floor
      pencil hPencilCont ordBad frozen hFrozenMeas wave (fun _ => ref) (fun _ => tol)
      (fun _ _ => True) zone m hZoneCard single pair ordinary (fun s l h => by
        obtain ⟨a,ha,rest⟩ := mixed s l h
        exact ⟨a,ha,trivial,rest⟩) hLLL
  refine ⟨pick,singleton,?_⟩
  intro full many size visible
  obtain ⟨a,ha,_,good⟩ := avoids full many size visible
  exact ⟨a,ha,good⟩

/-- One draw on the two old schedules plus a separate short clock.
Only words whose *reduced* support contains a fresh station use the
new clock and its stronger, separately purchased test. -/
theorem twoSchedule_joint_with_short
    {Old Fresh V J : Type*} [Fintype Old] [DecidableEq Old]
    [Fintype Fresh] [DecidableEq Fresh] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (Θ : Old ⊕ Fresh → Type*) [∀ a, MeasurableSpace (Θ a)]
    (μ : ∀ a, Measure (Θ a)) [∀ a, IsFiniteMeasure (μ a)]
    (U : ∀ a, Set (Θ a)) (opened : ∀ a, MeasurableSet (U a))
    (reserve : ℝ≥0) (rp : 0 < reserve) (floor : ∀ a, (reserve : ℝ≥0∞) ≤ μ a (U a))
    (pencil : Old ⊕ Fresh → V → Matrix J J ℝ)
    (hPencilCont : ∀ a, Continuous (fun v => (pencil a v).det))
    (frozen : ∀ a b : Old ⊕ Fresh, Θ b → V)
    (hFrozenMeas : ∀ a b, Measurable (frozen a b))
    {n stage : ℕ} (par : PhysicalFeedbackParameters n stage)
    (h slope gain : ℝ) (oldWave : Old → ℝ)
    (oldZone : Old → Finset Old) (zone : Old ⊕ Fresh → Finset (Old ⊕ Fresh))
    (included : ∀ a b, b ∈ oldZone a → Sum.inl b ∈ zone (Sum.inl a))
    (m : ℕ) (hZoneCard : ∀ a, (zone a).card ≤ m)
    (pair : ℝ≥0) (hLLL : Real.exp 1 * ((pair:ℝ) / (reserve:ℝ)^2) *
      ((4 * (82 * m^4) : ℕ) + 1 : ℝ) < 1) :
    let ref := h^(blockExponent stage+2*par.β)
    let fast := h^(blockExponent stage+2*slope)
    let tol := gain*h^(par.η+4*slope)
    let wave : Old ⊕ Fresh → ℝ := Sum.elim oldWave (fun _ => fast)
    let atTime : Old ⊕ Fresh → ℝ := Sum.elim (fun _ => ref) (fun _ => fast)
    let atFloor : Old ⊕ Fresh → ℝ := Sum.elim (fun _ => h^par.detLoss) (fun _ => tol)
    let tagged := fun w : (Old ⊕ Fresh) →₀ ℤ => ∃ k : Fresh, Sum.inr k ∈ w.support
    let fresh := fun a : Old ⊕ Fresh => ∃ k : Fresh, a = Sum.inr k
    (∀ (s : Fin 4 → Fin 3) (letters : Fin 4 → Old ⊕ Fresh),
      (some s, letters) ∈ twoScaleClusterTests zone →
      let w := twoScaleOccWord s letters
      let c := fun a i => (w i:ℝ) * (atTime a / wave i)
      ∃ a ∈ w.support, (tagged w → fresh a) ∧ ∃ b ∈ w.support, a ≠ b ∧ ∀ shift : V,
        ((μ a).prod (μ b)).real {x : Θ a × Θ b |
          |(pencil a (shift + c a a • frozen a a x.1 + c a b • frozen a b x.2)).det| ≤
            atFloor a} ≤ pair) →
    ∃ pick : ∀ a, ↥(U a),
      (∀ w : Old →₀ ℤ, 2 ≤ w.support.card → (∑ i ∈ w.support, |(w i:ℝ)|) ≤ 4 →
        (∀ a ∈ w.support, ∀ b ∈ w.support, b ∈ oldZone a) →
        ∃ a ∈ w.support, h^par.detLoss <
          |(pencil (.inl a) (∑ b ∈ w.support, ((w b:ℝ) * (ref / oldWave b)) •
            frozen (.inl a) (.inl b) (pick (.inl b)).val)).det|) ∧
      ∀ w : (Old ⊕ Fresh) →₀ ℤ, tagged w → 2 ≤ w.support.card →
        (∑ i ∈ w.support, |(w i:ℝ)|) ≤ 4 →
        (∀ a ∈ w.support, ∀ b ∈ w.support, b ∈ zone a) →
        ∃ k : Fresh, Sum.inr k ∈ w.support ∧ tol <
          |(pencil (.inr k) (∑ b ∈ w.support, ((w b:ℝ) * (fast / wave b)) •
            frozen (.inr k) b (pick b).val)).det| := by
  intro ref fast tol wave atTime atFloor tagged fresh pairTest
  have noExtra (a) : (μ a).real (∅ : Set (Θ a)) ≤ ((0:ℝ≥0):ℝ) := by simp
  obtain ⟨pick,_,tests⟩ := twoSchedule_quartic_joint_avoidance_nominated
    Θ μ U opened reserve rp floor pencil hPencilCont (fun _ => ∅) frozen hFrozenMeas
    wave atTime atFloor (fun w a => tagged w → fresh a) zone m hZoneCard
    0 pair noExtra pairTest (by simpa only [NNReal.coe_zero,zero_div,zero_add] using hLLL)
  refine ⟨pick,?_,?_⟩
  · intro w many size visible
    let inc : Old ↪ (Old ⊕ Fresh) := ⟨Sum.inl,Sum.inl_injective⟩
    let full := w.embDomain inc
    have supp : full.support = w.support.map inc := rfl
    have coeff (x : Old) : full (inc x) = w x := by simp [full]
    have enough : 2 ≤ full.support.card := by rw [supp,Finset.card_map]; exact many
    have bill : (∑ i ∈ full.support, |(full i:ℝ)|) ≤ 4 := by
      rw [supp,Finset.sum_map]
      simpa only [coeff] using size
    have see : ∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a := by
      rw [supp]
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
      exact included x y (visible x hx y hy)
    obtain ⟨a,ha,_,good⟩ := tests full enough bill see
    rw [supp] at ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    refine ⟨x,hx,?_⟩
    dsimp only at good
    rw [supp,Finset.sum_map] at good
    have oldTime : atTime (inc x) = ref := rfl
    have oldFloor : atFloor (inc x) = h^par.detLoss := rfl
    have oldClock (b : Old) : wave (inc b) = oldWave b := rfl
    simp only [coeff, oldTime, oldFloor, oldClock] at good
    exact good
  · intro w hit many size visible
    obtain ⟨a,ha,chosen,good⟩ := tests w many size visible
    obtain ⟨k,rfl⟩ := chosen hit
    exact ⟨k,ha,good⟩
#print axioms twoSchedule_joint_with_short

private theorem twoScaleOccWord_mass {Key : Type*} [DecidableEq Key]
    (s : Fin 4 → Fin 3) (l : Fin 4 → Key) :
    let w := twoScaleOccWord s l
    (∑ a ∈ w.support, |(w a:ℝ)|) ≤ 4 := by
  intro w
  let ε := fun a => if (0:ℝ) ≤ w a then (1:ℝ) else -1
  have code (a : Key) : |(w a:ℝ)| = (w a:ℝ) • ε a := by
    dsimp only [ε]
    split_ifs with good
    · rw [smul_eq_mul,mul_one,abs_of_nonneg good]
    · rw [smul_eq_mul,mul_neg_one,abs_of_neg (lt_of_not_ge good)]
  calc
    _ = ∑ a ∈ w.support, (w a:ℝ) • ε a := Finset.sum_congr rfl (fun a _ => code a)
    _ = ∑ i : Fin 4, (twoScaleOccSign (s i):ℝ) • ε (l i) := twoScaleOccWord_read s l ε
    _ ≤ ∑ _i : Fin 4, (1:ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have sign (d : Fin 3) : (twoScaleOccSign d:ℝ) * ε (l i) ≤ 1 := by
        dsimp only [ε]
        split_ifs <;> fin_cases d <;> norm_num [twoScaleOccSign]
      exact sign (s i)
    _ = 4 := by norm_num

theorem short_schedule_coefficients {n stage levelsL levelsR : ℕ}
    (par : PhysicalFeedbackParameters n stage)
    (BankL : Fin levelsL → Type*) (BankR : Fin levelsR → Type*) (Extra : Type*)
    (posL : 0 < levelsL) (posR : 0 < levelsR)
    {h : ℝ} (hp : 0 < h) (small : h ≤ 1) :
    let Key := (Σ t, BankL t) ⊕ (Σ t, BankR t)
    let e := blockExponent stage
    let slope := e / 8192
    let fast := h^(e+2*slope)
    let width := twoScaleKeyWidth par h (BankL:=BankL) (BankR:=BankR)
    let wave : Key ⊕ Extra → ℝ := Sum.elim (fun a => (width a)^2) (fun _ => fast)
    (∀ a : Key, h^(e+2*par.β) ≤ (width a)^2 ∧ (width a)^2 ≤ h^e) ∧
    ∀ w : (Key ⊕ Extra) →₀ ℤ, (∑ a ∈ w.support, |(w a:ℝ)|) ≤ 4 →
      let c := fun a => (w a:ℝ)*(fast/wave a)
      (∑ a ∈ w.support, |c a|) ≤ 4 ∧
      (∀ a ∈ w.support, h^(2*slope) ≤ |c a|) ∧
      (∀ j : Extra, Sum.inr j ∈ w.support → 1 ≤ |c (.inr j)|) := by
  classical
  intro Key e slope fast width wave
  have old (a : Key) : h^(e+2*par.β) ≤ (width a)^2 ∧ (width a)^2 ≤ h^e := by
    rcases a with (⟨t,_⟩|⟨t,_⟩)
    · exact twoSchedule_bandWidth_sq_bounds par posL hp small t.isLt
    · exact twoSchedule_bandWidth_sq_bounds par posR hp small t.isLt
  have fine : 2*par.β ≤ e/4096 := par.fine_width
  have beta : par.β ≤ slope := by dsimp only [slope]; linarith only [fine]
  have wide : ∀ a, fast ≤ wave a ∧ wave a ≤ h^e := by
    rintro (a|j)
    · exact ⟨(Real.rpow_le_rpow_of_exponent_ge hp small
        (show e+2*par.β ≤ e+2*slope by linarith only [beta])).trans (old a).1,(old a).2⟩
    · exact ⟨le_rfl,Real.rpow_le_rpow_of_exponent_ge hp small
        (show e ≤ e+2*slope by linarith only [beta,par.beta_pos])⟩
  refine ⟨old,?_⟩
  intro w mass c
  obtain ⟨each,total⟩ := twoSchedule_band_coefficients (e:=e) (B:=slope) hp w mass wave
    (fun a _ => wide a)
  refine ⟨total,fun a ha => (each a ha).2.2.1,?_⟩
  intro j hj
  have pos : 0 < fast := Real.rpow_pos_of_pos hp _
  change 1 ≤ |(w (Sum.inr j):ℝ)*(fast/fast)|
  rw [div_self pos.ne',mul_one]
  rcases lt_or_gt_of_ne (Finsupp.mem_support_iff.mp hj) with neg|gt
  · rw [abs_of_neg (by exact_mod_cast neg)]
    exact_mod_cast (show 1 ≤ -(w (.inr j)) by omega)
  · rw [abs_of_pos (by exact_mod_cast gt)]
    exact_mod_cast (show 1 ≤ w (.inr j) by omega)
#print axioms short_schedule_coefficients

end TwoScheduleJointLLL

/-! ## Section 4: Direct End-to-End Discharge of `twoScale_visible_carrier_all_four_stages` -/

section DirectCarrierDischarge

variable {n k stage levelsL levelsR : ℕ} {M L : Type*} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (E n) M] [T2Space M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Cov" => StrongDual ℝ X

/-- **End-to-End Joint-LLL Two-Schedule Four-Stage Carrier Producer**:
Directly wires `twoSchedule_quartic_joint_avoidance_direct` into
`Neon2TwoScaleCarrier.twoScale_visible_carrier_all_four_stages`!
Produces ONE pre-state `(rawRates : Fin 3 → MixedInverseRates, kernels : Fin 3 → MaterialGridKernelCosts,
hstable, det ≥ 1)` strictly BEFORE `par`. Then for ANY `par` and ANY two-schedule family
`(levelsL, levelsR)` on `Key := KeyL ⊕ KeyR` with conditioned stratum laws `(Θ, μ, U, reserve)`
satisfying ONLY the single-sheet + pairwise mixed-pencil probability bounds and
`Real.exp 1 * (single / reserve + pair / reserve^2) * ((4 * (82 * m^4) : ℕ) + 1 : ℝ) < 1`
(paid by `exists_twoSchedule_quartic_cluster_sampling_entry` with `m = mL + mR`!),
**JOINTLY ELECTS ONE DRAW `ω : ∀ a : Key, ↥(U a)`** satisfying ordinary avoidance AND simultaneously
producing `MaterialGridCarrierSource` for ALL 4 STAGES (`Stage 0`, `Stage 1`, `Cross-stage R`,
and `Stage 2 U₄`) on the SAME `site` and SAME `par`! -/
theorem twoScale_visible_carrier_all_four_stages_of_joint_lll
    [MeasurableSpace Cov] [BorelSpace Cov]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ i, tsupport (atlas.part i) ⊆ win.window i)
    (collar : MaterialPhaseCollar atlas win.window)
    (posL : 0 < levelsL) (posR : 0 < levelsR) (m₀ : ℕ)
    {A ε fee value graph row inverse α feeG : ℝ}
    (big : 1 ≤ A) (ep : 0 < ε) (fnn : 0 ≤ fee) (vn : 0 ≤ value)
    (hg : 1 ≤ graph) (rn : 0 ≤ row) (up : 0 ≤ inverse) (ap : 0 < α) :
    let depth := nativeGridFeedbackDepth n stage
    let Jmax := quarticFeedbackOrder m₀ depth
    ∃ rawRates : Fin 3 → MixedInverseRates,
    ∃ kernels : Fin 3 → MaterialGridKernelCosts,
    (∀ i : Fin 3, MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i) ∧
    ∃ det : ℝ, 1 ≤ det ∧
    ∀ (par : PhysicalFeedbackParameters n stage),
    ∃ limit : Pos,
    ∀ base : MixedPhysicalSite Reg L n M, base.atlas = atlas → base.window = win.window →
    base.amplitude ≤ (limit : ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ base.window j → p ∈ base.window i → y ∈ (base.chart i).source →
      (base.scale : ℝ) * dist (base.chart i y) (base.chart i p) ≤ ε →
      y ∈ (base.chart j).source ∧
        dist (base.chart j y) (base.chart j p) ≤ A * dist (base.chart i y) (base.chart i p)) →
    let h := base.amplitude
    let e := blockExponent stage
    let halo := ((A + 1) * 2) * h ^ (e / 2 - par.β)
    let ref := h ^ (e + 2 * par.β)
    ∀ u : Pos, (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
    ∀ (familyL : Fin levelsL → PhysicalBand n M)
      (familyR : Fin levelsR → PhysicalBand n M)
      (sL : Fin levelsL → ℝ) (sR : Fin levelsR → ℝ)
      {BankL : Fin levelsL → Type*} {BankR : Fin levelsR → Type*}
      [∀ t, Fintype (BankL t)] [∀ t, Fintype (BankR t)]
      (slotL : ∀ t, Fin (familyL t).count ↪ BankL t)
      (slotR : ∀ t, Fin (familyR t).count ↪ BankR t),
    let Key := (Σ t, BankL t) ⊕ (Σ t, BankR t)
    let idx := twoScaleRetainedIndex familyL familyR slotL slotR
    let width := twoScaleKeyWidth par h (BankL := BankL) (BankR := BankR)
    let U := PhysicalBand.total familyL sL
    let P₀ := relabelToRight (PhysicalBand.total familyR sR)
    ∀ (owner : Key → L) (center point : Key → X) (active : Key → Set X)
      (pencil : Key → Cov → Matrix (Fin n) (Fin n) ℝ),
    (∀ a, Continuous (fun ξ => (pencil a ξ).det)) →
    ∀ (Θ : Key → Type*) [∀ a, MeasurableSpace (Θ a)]
      (μ : ∀ a, Measure (Θ a)) [∀ a, IsFiniteMeasure (μ a)]
      (stratum : ∀ a, Set (Θ a)),
    (∀ a, MeasurableSet (stratum a)) →
    ∀ (reserve : ℝ≥0), 0 < reserve →
    (∀ a, (reserve : ℝ≥0∞) ≤ μ a (stratum a)) →
    ∀ (ordBad : ∀ a, Set (Θ a))
      (drawField : ∀ a : Key, Θ a → X → Cov),
    let zone := historyVisibleZone base.chart owner point active halo
    let chart := fun a => base.chart (owner a)
    let frozenOf := fun a b (θ : Θ b) =>
      let cross := ((chart b) : M → X) ∘ ((chart a).symm : X → M)
      (drawField b θ (cross (point a))).comp (fderiv ℝ cross (point a))
    (∀ a b, Measurable (frozenOf a b)) →
    (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆ active a) →
    (∀ a, closedBall (center a) (8 * (u : ℝ)) ⊆
      (chart a).target ∩ (chart a).symm ⁻¹' base.window (owner a)) →
    (∀ t j, (familyL t).wavelength j = (bandWidth par levelsL h (t.val + 1)) ^ 2) →
    (∀ t j, (familyR t).wavelength j = (bandWidth par levelsR h (t.val + 1)) ^ 2) →
    ∀ (m : ℕ) (single pair : ℝ≥0),
    (∀ a, (zone a).card ≤ m) →
    (∀ a, (μ a).real (ordBad a) ≤ single) →
    (∀ (s : Fin 4 → Fin 3) (letters : Fin 4 → Key),
      (some s, letters) ∈ twoScaleClusterTests zone →
      let w := twoScaleOccWord s letters
      let c := fun i => (w i : ℝ) * (ref / (width i) ^ 2)
      ∃ a ∈ w.support, ∃ b ∈ w.support, a ≠ b ∧ ∀ shift : Cov,
        ((μ a).prod (μ b)).real {x : Θ a × Θ b |
          |(pencil a (shift + c a • frozenOf a a x.1 + c b • frozenOf a b x.2)).det| ≤
            h ^ par.detLoss} ≤ pair) →
    Real.exp 1 * ((single : ℝ) / reserve + (pair : ℝ) / (reserve : ℝ) ^ 2) *
      ((4 * (82 * m ^ 4) : ℕ) + 1 : ℝ) < 1 →
    ∃ pick : (a : Key) → ↥(stratum a),
      (∀ a, a ∈ zone a → (pick a).val ∉ ordBad a) ∧
      let draw := fun a => drawField a (pick a).val
      let srcL := fun j => owner (idx (Sum.inl j))
      let srcR := fun j => owner (idx (Sum.inr j))
      let letterL := fun j => draw (idx (Sum.inl j)) (point (idx (Sum.inl j)))
      let letterR := fun j => draw (idx (Sum.inr j)) (point (idx (Sum.inr j)))
      let offsetL := fun j => -(letterL j (point (idx (Sum.inl j))))
      let offsetR := fun j => -(letterR j (point (idx (Sum.inr j))))
      let φ := twoScalePad
        (fun j => (collar.affine base.center base.scale (srcL j) (letterL j) (offsetL j)).phase)
        (fun j => (collar.affine base.center base.scale (srcR j) (letterR j) (offsetR j)).phase) 0
      let tune := twoScalePad (PhysicalBand.wave familyL) (PhysicalBand.wave familyR) 1
      let site := base.withMaterialPhases φ tune
      ∀ (coverU : MixedPrimaryCover site U) (coverP : MixedPrimaryCover site P₀),
      (∀ j, let a := idx (Sum.inl j)
        point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
        (∀ x ∈ (site.chart (coverU.source j)).symm '' coverU.body j,
          x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (2 / h ^ par.β)) ∧
        ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
          ‖letterL j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p) →
      (∀ j, let a := idx (Sum.inr j)
        point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
        (∀ x ∈ (site.chart (coverP.source j)).symm '' coverP.body j,
          x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (2 / h ^ par.β)) ∧
        ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
          ‖letterR j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p) →
      ∀ {order Q : ℕ}, Jmax ≤ order → Jmax ≤ Q →
      ∀ (N : ∀ a, NormalMeanChart S k base.reference (chart a) base.σ)
        (metric : S ≃L[ℝ] StrongDual ℝ S) (domain : Key → Set X),
      (∀ a, (N a).stress = tensor ∧
        PurchasedNormalRowBounds (N a) metric order (domain a) (128 * (u : ℝ)) row inverse ∧
        closedBall (center a) (8 * (u : ℝ)) ⊆ domain a ∧ domain a ⊆ (N a).domain) →
      (∀ a : Key,
        ∃ old : ((N a).row (point a)).ker ≃ₗᵢ[ℝ] X, ∀ ξ : Cov,
          |(pencil a ξ).det| ≤ graph * |(materialGridCenterMatrix tensor dual basis
            ((N a).row (point a)) old ξ).det|) →
      (∀ o : L, let G := site.G ∘ ((site.chart o).symm : X → M)
        (∀ z ∈ site.obs o, ∀ w : X, α ^ 2 * ‖w‖ ^ 2 ≤ ‖fderiv ℝ G z w‖ ^ 2) ∧
        (∀ j ≤ Q, ∀ z ∈ site.obs o, (Real.sqrt ref) ^ j * ‖iteratedFDeriv ℝ (j + 1) G z‖ ≤ feeG)) →
      ∀ (c : ℝ) (Y Z R : MixedPhysicalWeight Reg n M),
      let P := scaleMixedWeight P₀ c
      site.uses Y (site.forcing U U U 0) →
      site.uses Z (site.forcing U Y U 1) →
      site.uses R (site.forcing U P U 1) →
      ∀ (origins : L → X) (mesh : Pos), (mesh : ℝ) = Real.sqrt (h ^ e) →
      ∀ (o : L) (cell : Fin n → ℤ),
      let z := nativeGridCenter (origins o) mesh cell
      let ball₀ := closedBall z (materialGridRadius n mesh)
      let mask := physicalGridSourceBody site.atlas site.center site.scale origins mesh o cell
      let winCell := nativeGridPaletteWindow site origins mesh o cell
      let palU := fourierCellPrimaryPalette site U coverU o winCell
      let palP := fourierCellPrimaryPalette site P₀ coverP o winCell
      ball₀ ⊆ site.obs o →
      (∀ l ∈ selectedReturnWordSet palU 2 mask (site.forcing U U U 0 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 0) (kernels 0)
          (quarticFeedbackSourceOrder m₀ depth 0) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) ∧
      (∀ l ∈ selectedReturnWordSet palU 3 mask (site.forcing U Y U 1 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 1) (kernels 1)
          (quarticFeedbackSourceOrder m₀ depth 1) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) ∧
      (∀ l ∈ selectedReturnWordSet (palU ∪ palP) 3 mask (site.forcing U P U 1 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 1) (kernels 1)
          (quarticFeedbackSourceOrder m₀ depth 1) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) ∧
      (∀ l ∈ selectedReturnWordSet (palU ∪ palP) 4 mask
          (site.forcing U (appendMixedWeight Y P) (appendMixedWeight Z R) 2 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 2) (kernels 2)
          (quarticFeedbackSourceOrder m₀ depth 2) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) := by
  intro depth Jmax
  obtain ⟨rawRates, kernels, hstable, det, hdet, hCarrier⟩ :=
    twoScale_visible_carrier_all_four_stages (k := k) (stage := stage)
      (levelsL := levelsL) (levelsR := levelsR) (feeG := feeG)
      tensor dual basis atlas win carried collar posL posR m₀
      big ep fnn vn hg rn up ap
  refine ⟨rawRates, kernels, hstable, det, hdet, ?_⟩
  intro par
  obtain ⟨limit, hRealize⟩ := hCarrier par
  refine ⟨limit, ?_⟩
  intro base hAtlas hWin hAmp hComp h e halo ref u hU
    familyL familyR sL sR BankL BankR _ _ slotL slotR Key idx width U P₀
    owner center point active pencil hPencilCont Θ _ μ _ stratum hStratumMeas
    reserve hResPos hFloor ordBad drawField zone chart frozenOf hFrozenMeas
    hRoom hFits hSchedL hSchedR m single pair hZoneCard hOrd hPair hLLL
  obtain ⟨pick, hOrdOk, hDetTests⟩ := twoSchedule_quartic_joint_avoidance_direct
    Θ μ stratum hStratumMeas reserve hResPos hFloor pencil hPencilCont ordBad
    frozenOf hFrozenMeas (fun a => (width a) ^ 2) ref (h ^ par.detLoss)
    zone m hZoneCard single pair hOrd hPair hLLL
  refine ⟨pick, hOrdOk, ?_⟩
  exact hRealize base hAtlas hWin hAmp hComp u hU
    familyL familyR sL sR slotL slotR owner center point active pencil
    (fun a => drawField a (pick a).val) hRoom hFits hSchedL hSchedR hDetTests


open CriticalEmbedding.Endpoint.PhysicalAngles
open CriticalEmbedding.Phase1 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Endpoint.GaussianPrimary

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxSize 4096 in
/-- Fix the *actual* paid filter before reading a right-hand tensor.
For an assigned cover the guard is one; `realize_joint_room` then
bounds the sole history factor from below. No nonvanishing of a cut,
density, Jacobian, or uncharged mark weight is required. -/
theorem scheduled_paid_points
    {I P : Type*} [Fintype I]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] {Kθ : Set P}
    {site : MixedPhysicalSite Reg L n M} {i : L} {σ : ℝ}
    {F : M → CriticalEmbedding.E (criticalDim n)}
    {chart₀ : NormalMeanChart S k F (site.chart i) σ}
    {A : (z : chart₀.domain) → PhysicalMeanCover chart₀ z.1 z.2 Kθ}
    (G : SpatialGaussianFamily A I)
    (pol : ∀ a, GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))
    (C : ℝ) (degree : ℕ) (r d : Pos) (W : X → ℝ)
    (family : I → PhysicalStencil (samplingProbability G.law₀) n r)
    (plateau : ∀ z b, (A z).guard b = 1)
    (cover : ∀ a, tsupport (family a).cut ⊆ chart₀.domain)
    (active : ∀ a, tsupport (family a).cut ⊆ (G.plan a).tube.centerWindow) :
    let bill (p : PhysicalStencil.Labels family) : ℝ :=
      let a := p.1
      let x := (family a).centre p.2
      let θ := (family a).angle p.2
      ((r:ℝ) / d)^n * ((family a).weight p.2 *
        (G.law₀.real univ * (W x * (family a).cut x) * (G.weights a x θ : ℝ) *
          (G.jacobian a x * ((G.menu a).mark θ ((d:ℝ),x)).weight)))
    let fixed := Finset.univ.filter (fun p => bill p ≠ 0)
    ∀ T : SymmetricTensorSection (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M),
    (∀ (z : chart₀.domain) b j, (A z).guard b = 1 →
      1/2 ≤ G.historyIntensity pol T C degree d z b j) →
    G.paidPoints pol T C degree r d W family = fixed := by
  intro bill fixed T live
  apply Finset.ext
  intro p
  have hx := (family p.1).centre_mem p.2
  have hz := cover p.1 hx
  have link := G.history_multipliers pol T C degree p.1 d
    ((family p.1).centre p.2) hz (active p.1 hx) ((family p.1).angle p.2)
  let z : chart₀.domain := ⟨(family p.1).centre p.2,hz⟩
  have nz := ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
    (live z (G.labels z p.1).1 (G.labels z p.1).2 (plateau z _)))
  dsimp only at link
  dsimp only [z] at nz
  simp only [fixed, SpatialGaussianFamily.paidPoints, Finset.mem_filter,
    SpatialGaussianFamily.stencilMass, SpatialGaussianFamily.siteMass,
    SpatialGaussianFamily.siteFactor, bill, link, ne_eq, mul_eq_zero, nz, false_or]

/-- The common paid filters determine the full sigma enumeration used
for a band. In particular, after the count cast, the original room and
its *entire* input label (sheet, lattice site, node) agree pointwise. -/
theorem scheduled_paid_order {cnt : ℕ} {Label₀ : Fin cnt → Type*}
    (fixed kept : ∀ i, Finset (Label₀ i)) (same : ∀ i, kept i = fixed i) :
    let count := fun (f : ∀ i, Finset (Label₀ i)) =>
      Fintype.card (Σ i : Fin cnt, ↥(f i))
    let read₀ : ∀ f : ∀ i, Finset (Label₀ i), Fin (count f) → Σ i, Label₀ i :=
      fun f j =>
        let p := (Fintype.equivFin (Σ i : Fin cnt, ↥(f i))).symm j
        ⟨p.1,p.2.val⟩
    ∃ eq : count kept = count fixed,
      ∀ j, read₀ kept j = read₀ fixed (Fin.cast eq j) := by
  intro count read₀
  have e : kept = fixed := funext same
  subst kept
  exact ⟨rfl,fun _ => rfl⟩

#print axioms scheduled_paid_points
#print axioms scheduled_paid_order

/-- Load the two actual smooth fields on preassigned slots, with no
change to the wavelength or the ordering of those slots. -/
def scheduledReload (seed actualBand : PhysicalBand n M) (same : actualBand.count = seed.count) :
    PhysicalBand n M where
  count := seed.count
  primary := {
    realPosition := fun j => actualBand.primary.realPosition (Fin.cast same.symm j)
    imagPosition := fun j => actualBand.primary.imagPosition (Fin.cast same.symm j)
    realSmooth := fun j => actualBand.primary.realSmooth (Fin.cast same.symm j)
    imagSmooth := fun j => actualBand.primary.imagSmooth (Fin.cast same.symm j) }
  wavelength := seed.wavelength
  normals := actualBand.normals
  field := actualBand.field

/-- Not a replacement source: the reloaded band is the actual response,
including both spatial positions and every normal. -/
theorem scheduled_reload_eq (seed actualBand : PhysicalBand n M)
    (same : actualBand.count = seed.count)
    (clocks : ∀ j, actualBand.wavelength (Fin.cast same.symm j) = seed.wavelength j) :
    scheduledReload seed actualBand same = actualBand := by
  rcases seed with ⟨z,pk,wv,r,g⟩
  rcases actualBand with ⟨z',pk',wv',r',g'⟩
  change z' = z at same
  subst z'
  have waves : wv' = wv := funext clocks
  subst wv'
  rfl
#print axioms scheduled_reload_eq

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1200000 in
private theorem scheduled_common_sources
    (site : MixedPhysicalSite Reg L n M) (U P₀ : MixedPhysicalWeight Reg n M)
    (coverU : MixedPrimaryCover site U) (coverP : MixedPrimaryCover site P₀)
    (o : L) (palU palP : Finset Reg) (mask : Set X)
    (hMaskIn : mask ⊆ (site.chart o).target)
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X)
    (rates : MixedInverseRates) (kernel : MaterialGridKernelCosts)
    (m₀ depth : ℕ) (z : X) (radius exponent Δ : ℝ)
    (mkWord : ∀ (l : Reg →₀ ℤ), 2 ≤ l.support.card → (∑ a ∈ l.support, |(l a : ℝ)|) ≤ 4 →
      (∃ y ∈ mask, ∀ j ∈ l.support,
        (∃ a, coverU.primary a = j ∧ (site.chart o).symm y ∈ (site.chart (coverU.source a)).symm '' coverU.body a) ∨
        (∃ a, coverP.primary a = j ∧ (site.chart o).symm y ∈ (site.chart (coverP.source a)).symm '' coverP.body a)) →
      Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis rates kernel
        (quarticFeedbackOrder m₀ depth) o l z radius exponent Δ)) :
    let read := fun (order : ℕ) (l : Reg →₀ ℤ) =>
      Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis rates kernel
        order o l z radius exponent Δ)
    ((∀ l ∈ selectedReturnWordSet palU 2 mask (site.forcing U U U 0 o),
        2 ≤ l.support.card → read (quarticFeedbackSourceOrder m₀ depth 0) l) ∧
      (∀ Y : MixedPhysicalWeight Reg n M, site.uses Y (site.forcing U U U 0) →
       ∀ l ∈ selectedReturnWordSet palU 3 mask (site.forcing U Y U 1 o),
        2 ≤ l.support.card → read (quarticFeedbackSourceOrder m₀ depth 1) l)) ∧
      ∀ c : ℝ, let P := scaleMixedWeight P₀ c
      (∀ l ∈ selectedReturnWordSet (palU ∪ palP) 3 mask (site.forcing U P U 1 o),
        2 ≤ l.support.card → read (quarticFeedbackSourceOrder m₀ depth 1) l) ∧
      (∀ Y Z R : MixedPhysicalWeight Reg n M,
        site.uses Y (site.forcing U U U 0) →
        site.uses Z (site.forcing U Y U 1) →
        site.uses R (site.forcing U P U 1) →
        ∀ l ∈ selectedReturnWordSet (palU ∪ palP) 4 mask
          (site.forcing U (appendMixedWeight Y P) (appendMixedWeight Z R) 2 o),
        2 ≤ l.support.card → read (quarticFeedbackSourceOrder m₀ depth 2) l) := by
  intro read
  constructor
  · constructor
    · intro l hsel hmany
      obtain ⟨y,hy,hmass,htouch⟩ := twoScale_common_primary_point_stage0 site U P₀ coverU coverP
        o palU mask hMaskIn l hsel
      exact Nonempty.map
        (materialGridCarrierSource_lower_order (quarticFeedbackSourceOrder_le m₀ depth 0))
        (mkWord l hmany hmass ⟨y,hy,htouch⟩)
    · intro Y hY l hsel hmany
      obtain ⟨y,hy,hmass,htouch⟩ := twoScale_common_primary_point_stage1 site U Y P₀ coverU coverP
        hY o palU mask hMaskIn l hsel
      exact Nonempty.map
        (materialGridCarrierSource_lower_order (quarticFeedbackSourceOrder_le m₀ depth 1))
        (mkWord l hmany hmass ⟨y,hy,htouch⟩)
  intro c P
  constructor
  · intro l hsel hmany
    obtain ⟨y,hy,hmass,htouch⟩ := twoScale_common_primary_point_crossR site U P₀ c
      coverU coverP o (palU ∪ palP) mask hMaskIn l hsel
    exact Nonempty.map
      (materialGridCarrierSource_lower_order (quarticFeedbackSourceOrder_le m₀ depth 1))
      (mkWord l hmany hmass ⟨y,hy,htouch⟩)
  · intro Y Z R hY hZ hR l hsel hmany
    obtain ⟨y,hy,hmass,htouch⟩ := twoScale_common_primary_point_stage2 site U P₀ Y Z R c
      coverU coverP hY hZ hR o (palU ∪ palP) mask hMaskIn l hsel
    exact Nonempty.map
      (materialGridCarrierSource_lower_order (quarticFeedbackSourceOrder_le m₀ depth 2))
      (mkWord l hmany hmass ⟨y,hy,htouch⟩)

/-- A returned lower field does not acquire new primary letters on its support.
The condition is on its actual two real fields, not on the whole solving cell. -/
def SignedLeftSupport (site : MixedPhysicalSite Reg L n M)
    {U : MixedPhysicalWeight Reg n M} (cover : MixedPrimaryCover site U)
    (W : MixedPhysicalWeight Reg n M) (degree : ℕ) : Prop :=
  W.hasLetterOrder degree ∧
    ∀ a, ∀ p ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a),
      ∀ j ∈ (W.label a).support, ∃ b, cover.primary b = j ∧
        p ∈ (site.chart (cover.source b)).symm '' cover.body b

private theorem signed_selected_left_contact
    (site : MixedPhysicalSite Reg L n M) (U V Z : MixedPhysicalWeight Reg n M)
    (cover : MixedPrimaryCover site U) (i : Fin 3)
    (hV : 1 ≤ i.val → SignedLeftSupport site cover V 2)
    (hZ : 2 ≤ i.val → SignedLeftSupport site cover Z 3)
    (o : L) {pal : Finset Reg} {mask : Set X} {l : Reg →₀ ℤ}
    (selected : l ∈ selectedReturnWordSet pal (i.val + 2) mask (site.forcing U V Z i o)) :
    ∃ z ∈ mask, ∀ j ∈ l.support, ∃ b, cover.primary b = j ∧
      (site.chart o).symm z ∈ (site.chart (cover.source b)).symm '' cover.body b := by
  classical
  obtain ⟨_,_,_,z,hz,u,v,folded⟩ := selectedReturnWordSet_spec selected
  let p := (site.chart o).symm z
  let B := {p}
  let P := occupiedFeedbackPalette U V Z i B
  have native := occupied_integer_feedback site U V Z i cover.hasLetterOrder
    (fun h => (hV h).1) (fun h => (hZ h).1) B o z u v (by simp [B,p])
  have word : l ∈ integerPrimaryWords P (i.val + 2) := by
    by_contra absent
    have opposite : -l ∉ integerPrimaryWords P (i.val + 2) := fun yes =>
      absent (by simpa using integerPrimaryWords_neg yes)
    obtain ⟨p₁,q₁⟩ := native _ absent
    obtain ⟨p₂,q₂⟩ := native _ opposite
    have present := (foldedIntegerSource_ne_zero_iff _ _).1 folded
    simp [p₁,p₂,q₁,q₂] at present
  have primary (a : Fin U.weight.count) (x : M)
      (here : x ∈ tsupport (U.weight.realField a) ∪ tsupport (U.weight.imagField a))
      (j : Reg) (key : j ∈ (U.label a).support) :
      ∃ b, cover.primary b = j ∧ x ∈ (site.chart (cover.source b)).symm '' cover.body b := by
    refine ⟨a,?_,here.elim (fun h => cover.realBody a h) (fun h => cover.imagBody a h)⟩
    by_contra ne
    apply (Finsupp.mem_support_iff.mp key)
    rcases cover.label a with h | h
    · rw [h,Finsupp.single_eq_of_ne (Ne.symm ne)]
    · rw [h,Finsupp.single_eq_of_ne (Ne.symm ne)]
  refine ⟨z,hz,?_⟩
  intro j hj
  have used : j ∈ occupiedFeedbackPalette U V Z i B := (integerPrimaryWords_support_mass word).1 hj
  have atKey (W : MixedPhysicalWeight Reg n M)
      (preserve : ∀ a, ∀ x ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a),
        ∀ l ∈ (W.label a).support, ∃ b, cover.primary b = l ∧
          x ∈ (site.chart (cover.source b)).symm '' cover.body b)
      (hit : j ∈ W.occupiedLetters B) :
      ∃ b, cover.primary b = j ∧ p ∈ (site.chart (cover.source b)).symm '' cover.body b := by
    obtain ⟨a,ha,key⟩ := Finset.mem_biUnion.mp hit
    obtain ⟨x,hx,live⟩ := (Finset.mem_filter.mp ha).2
    have same : x = p := hx
    subst x
    exact preserve a p live j key
  unfold occupiedFeedbackPalette at used
  rcases Finset.mem_union.mp used with uv | hz'
  · rcases Finset.mem_union.mp uv with hu | hv
    · exact atKey U primary hu
    · split_ifs at hv with yes
      · exact atKey V (hV yes).2 hv
      · simp at hv
  · split_ifs at hz' with yes
    · exact atKey Z (hZ yes).2 hz'
    · simp at hz'

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 5000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4400000 in
/-- Use the *actual* positive rule at each (level, room, sheet, lattice
point). Each column witnesses one LLL coordinate, never a new independent
copy of a marked angle. The incoming cells are those of the original
product body, before weighting. Remove the ordinary forbidden sets first.
Position fields and the late right response may depend on the resulting
rules. The right load has to justify its own cover, count and clocks.
Old schedules stay fixed; a separate short family uses the lower clock only
for words with surviving short support. The two-column common-shift determinant estimate is still an input on
these exact laws; an estimate on a radial extension is not enough. The second-grade
carrier uses the same installed left cover at a true common point and does not read
the future right response. -/
theorem twoSchedule_signed_room_carriers_with_old_and_contact
    [MeasurableSpace Cov] [BorelSpace Cov]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ i, tsupport (atlas.part i) ⊆ win.window i)
    (collar : MaterialPhaseCollar atlas win.window)
    (posL : 0 < levelsL) (posR : 0 < levelsR) (m₀ : ℕ)
    {A ε fee value graph row inverse α feeG : ℝ}
    (big : 1 ≤ A) (ep : 0 < ε) (fnn : 0 ≤ fee) (vn : 0 ≤ value)
    (hg : 1 ≤ graph) (rn : 0 ≤ row) (up : 0 ≤ inverse) (ap : 0 < α) :
    let depth := nativeGridFeedbackDepth n stage
    let Jmax := quarticFeedbackOrder m₀ depth
    ∃ rawRates : Fin 3 → MixedInverseRates,
    ∃ kernels : Fin 3 → MaterialGridKernelCosts,
    (∀ i : Fin 3, MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i) ∧
    ∃ det : ℝ, 1 ≤ det ∧
    ∀ (par : PhysicalFeedbackParameters n stage),
    ∀ (qL capL qR capR qW capW : ℕ) (gain : ℝ) (gainPos : 0 < gain) (reserve : ℝ≥0), 0 < reserve →
    ∃ limit : Pos,
    ∀ base : MixedPhysicalSite Reg L n M, base.atlas = atlas → base.window = win.window →
    base.amplitude ≤ (limit : ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ base.window j → p ∈ base.window i → y ∈ (base.chart i).source →
      (base.scale : ℝ) * dist (base.chart i y) (base.chart i p) ≤ ε →
      y ∈ (base.chart j).source ∧
        dist (base.chart j y) (base.chart j p) ≤ A * dist (base.chart i y) (base.chart i p)) →
    let h := base.amplitude
    let e := blockExponent stage
    let halo := ((A + 1) * 2) * h ^ (e / 2 - par.β)
    let ref := h ^ (e + 2 * par.β)
    ∀ u : Pos, (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
    ∀ {StationL : Fin levelsL → Type*} {StationR : Fin levelsR → Type*}
      [∀ t, Fintype (StationL t)] [∀ t, Fintype (StationR t)] {StationW : Type*} [Fintype StationW],
    let Addr := ((Σ t, StationL t) ⊕ (Σ t, StationR t)) ⊕ StationW
    let degree : Addr → ℕ := Sum.elim (Sum.elim (fun _ => qL) (fun _ => qR)) (fun _ => qW)
    let cap : Addr → ℕ := Sum.elim (Sum.elim (fun _ => capL) (fun _ => capR)) (fun _ => capW)
    ∀ (size : ∀ i, Fin (cap i + 1)),
    let slots := fun i => (size i).val
    let BankL := fun t => Σ i : StationL t, Fin (slots (.inl (.inl ⟨t,i⟩)))
    let BankR := fun t => Σ i : StationR t, Fin (slots (.inl (.inr ⟨t,i⟩)))
    let Key := (Σ t, BankL t) ⊕ (Σ t, BankR t)
    let Extra := Σ i : StationW, Fin (slots (.inr i))
    let Full := Key ⊕ Extra
    let ticket : Full → Σ i, Fin (slots i) := Sum.elim (Sum.elim
      (fun a => ⟨.inl (.inl ⟨a.1,a.2.1⟩),a.2.2⟩) (fun a => ⟨.inl (.inr ⟨a.1,a.2.1⟩),a.2.2⟩))
      (fun b => ⟨.inr b.1,b.2⟩)
    let width := twoScaleKeyWidth par h (BankL := BankL) (BankR := BankR)
    ∀ (V : Addr → Type*) [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
      [∀ i, FiniteDimensional ℝ (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
      (body : ∀ i, Set (V i)) (law : ∀ i, Measure (body i)) [∀ i, IsFiniteMeasure (law i)]
      (cells : ∀ i, Fin (slots i) → Set (body i)),
    (∀ i l, MeasurableSet (cells i l) ∧ 2 * (reserve : ℝ) ≤ (law i).real (cells i l)) →
    (∀ i, JointMomentCells (body i) (law i) (degree i) (slots i) (cells i)) →
    let Rule := fun i => PositiveMomentRule (samplingProbability (law i))
      (polynomialMoments (polynomialMomentExponent (σ := Axes (V i)) (degree i))
        (coords (body i))) (slots i)
    let Θ := fun a : Full => ↥(body (ticket a).1)
    let μ := fun a : Full => law (ticket a).1
    ∀ (owner₀ : Full → L) (center₀ point₀ : Full → X) (active₀ : Full → Set X)
      (pencil₀ : Full → Cov → Matrix (Fin n) (Fin n) ℝ),
    (∀ a, Continuous (fun ξ => (pencil₀ a ξ).det)) →
    ∀ (ordBad : ∀ a, Set (Θ a))
      (drawField : ∀ a : Full, Θ a → X → Cov),
    let zone := historyVisibleZone base.chart owner₀ point₀ active₀ halo
    let chart₀ := fun a => base.chart (owner₀ a)
    let frozenOf := fun a b (θ : Θ b) =>
      let cross := ((chart₀ b) : M → X) ∘ ((chart₀ a).symm : X → M)
      (drawField b θ (cross (point₀ a))).comp (fderiv ℝ cross (point₀ a))
    (∀ a b, Measurable (frozenOf a b)) →
    (∀ a, closedBall (center₀ a) (8 * (u : ℝ)) ⊆ active₀ a) →
    (∀ a, closedBall (center₀ a) (8 * (u : ℝ)) ⊆
      (chart₀ a).target ∩ (chart₀ a).symm ⁻¹' base.window (owner₀ a)) →
    ∀ (m : ℕ) (pair : ℝ≥0),
    (∀ a, (zone a).card ≤ m) →
    (∀ a, (μ a).real (ordBad a) ≤ reserve) →
    let slope := e/8192
    let fast := h^(e + 2*slope)
    let tol := gain*h^(par.η+4*slope)
    let wave : Full → ℝ := Sum.elim (fun b => (width b)^2) (fun _ => fast)
    let atTime : Full → ℝ := Sum.elim (fun _ => ref) (fun _ => fast)
    let atFloor : Full → ℝ := Sum.elim (fun _ => h^par.detLoss) (fun _ => tol)
    let tagged := fun w : Full →₀ ℤ => ∃ k : Extra, Sum.inr k ∈ w.support
    let fresh := fun a : Full => ∃ k : Extra, a = Sum.inr k
    (∀ a b : Key, Sum.inl a ∈ zone (.inl a) → Sum.inl b ∈ zone (.inl a) →
      a ≠ b → ref ≤ (width a)^2 → (width a)^2 ≤ h^e →
      ref ≤ (width b)^2 → (width b)^2 ≤ h^e →
      ∀ u v : ℤ, u ≠ 0 → v ≠ 0 → ∀ shift : Cov,
        ((μ (.inl a)).prod (μ (.inl b))).real {x : Θ (.inl a) × Θ (.inl b) |
          |(pencil₀ (.inl a) (shift +
             ((u:ℝ)*(ref/(width a)^2)) • frozenOf (.inl a) (.inl a) x.1 +
             ((v:ℝ)*(ref/(width b)^2)) • frozenOf (.inl a) (.inl b) x.2)).det| ≤
            h^par.detLoss} ≤ pair) →
    (∀ k : Extra, ∀ b : Full, Sum.inr k ∈ zone (.inr k) → b ∈ zone (.inr k) →
      Sum.inr k ≠ b → ∀ c₁ c₂ : ℝ, 1 ≤ |c₁| → h^(2*slope) ≤ |c₂| → ∀ shift : Cov,
        ((μ (.inr k)).prod (μ b)).real {x : Θ (.inr k) × Θ b |
          |(pencil₀ (.inr k) (shift + c₁ • frozenOf (.inr k) (.inr k) x.1 +
            c₂ • frozenOf (.inr k) b x.2)).det| ≤ tol} ≤ pair) →
    Real.exp 1 * ((pair : ℝ) / (reserve : ℝ) ^ 2) *
      ((4 * (82 * m ^ 4) : ℕ) + 1 : ℝ) < 1 →
    ∃ pick : ∀ a : Full, Θ a, ∃ packet : ∀ i, Rule i,
      (∀ i, slots i ≤ cap i ∧
        (∑ j, (law i).real univ * (packet i).weight j) = (law i).real univ ∧
        ∀ j, (packet i).node j ∈ cells i j) ∧
      (∀ a, (packet (ticket a).1).node (ticket a).2 = pick a ∧ pick a ∉ ordBad a) ∧
      (∀ w : Key →₀ ℤ, 2 ≤ w.support.card →
        (∑ i ∈ w.support, |(w i:ℝ)|) ≤ 4 →
        (∀ a ∈ w.support, ∀ b ∈ w.support, Sum.inl b ∈ zone (Sum.inl a)) →
        ∃ a ∈ w.support, h^par.detLoss <
          |(pencil₀ (.inl a) (∑ b ∈ w.support, ((w b:ℝ)*(ref / (width b)^2)) •
            frozenOf (.inl a) (.inl b)
              ((packet (ticket (.inl b)).1).node (ticket (.inl b)).2))).det|) ∧
      (∀ w : Full →₀ ℤ, tagged w → 2 ≤ w.support.card →
        (∑ i ∈ w.support, |(w i:ℝ)|) ≤ 4 →
        (∀ a ∈ w.support, ∀ b ∈ w.support, b ∈ zone a) →
        (∑ b ∈ w.support, |(w b:ℝ) * (fast / wave b)|) ≤ 4 ∧
        ∃ k : Extra, Sum.inr k ∈ w.support ∧ tol <
          |(pencil₀ (.inr k) (∑ b ∈ w.support, ((w b:ℝ) * (fast / wave b)) •
            frozenOf (.inr k) b ((packet (ticket b).1).node (ticket b).2))).det|) ∧
      let owner := fun b : Key => owner₀ (.inl b)
      let center := fun b : Key => center₀ (.inl b)
      let point := fun b : Key => point₀ (.inl b)
      let active := fun b : Key => active₀ (.inl b)
      let pencil := fun b : Key => pencil₀ (.inl b)
      let chart := fun b : Key => chart₀ (.inl b)
      let draw := fun b : Key => drawField (.inl b) (pick (.inl b))
      ∀ (familyL : Fin levelsL → PhysicalBand n M)
        (sL : Fin levelsL → ℝ) (countR : Fin levelsR → ℕ)
        (slotL : ∀ t, Fin (familyL t).count ↪ BankL t)
        (slotR : ∀ t, Fin (countR t) ↪ BankR t),
      (∀ t j, (familyL t).wavelength j = (bandWidth par levelsL h (t.val + 1)) ^ 2) →
      let familyR : Fin levelsR → PhysicalBand n M := fun t =>
        { count := countR t
          primary := {
            realPosition := fun _ _ => 0
            imagPosition := fun _ _ => 0
            realSmooth := fun _ => contMDiff_const
            imagSmooth := fun _ => contMDiff_const }
          wavelength := fun _ => (bandWidth par levelsR h (t.val + 1)) ^ 2
          normals := 0
          field := Fin.elim0 }
      let idx := twoScaleRetainedIndex familyL familyR slotL slotR
      let U := PhysicalBand.total familyL sL
      let srcL := fun j => owner (idx (Sum.inl j))
      let srcR := fun j => owner (idx (Sum.inr j))
      let letterL := fun j => draw (idx (Sum.inl j)) (point (idx (Sum.inl j)))
      let letterR := fun j => draw (idx (Sum.inr j)) (point (idx (Sum.inr j)))
      let offsetL := fun j => -(letterL j (point (idx (Sum.inl j))))
      let offsetR := fun j => -(letterR j (point (idx (Sum.inr j))))
      let φ := twoScalePad
        (fun j => (collar.affine base.center base.scale (srcL j) (letterL j) (offsetL j)).phase)
        (fun j => (collar.affine base.center base.scale (srcR j) (letterR j) (offsetR j)).phase) 0
      let tune := twoScalePad (PhysicalBand.wave familyL) (PhysicalBand.wave familyR) 1
      let site := base.withMaterialPhases φ tune
      ∀ (coverU : MixedPrimaryCover site U),
      (∀ j, let a := idx (Sum.inl j)
        point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
        (∀ x ∈ (site.chart (coverU.source j)).symm '' coverU.body j,
          x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (2 / h ^ par.β)) ∧
        ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
          ‖letterL j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p) →
      (∀ j, let a := idx (Sum.inr j)
        point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
        ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
          ‖letterR j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p) →
      ∀ {order Q : ℕ}, Jmax ≤ order → Jmax ≤ Q →
      ∀ (N : ∀ a, NormalMeanChart S k base.reference (chart a) base.σ)
        (metric : S ≃L[ℝ] StrongDual ℝ S) (domain : Key → Set X),
      (∀ a, (N a).stress = tensor ∧
        PurchasedNormalRowBounds (N a) metric order (domain a) (128 * (u : ℝ)) row inverse ∧
        closedBall (center a) (8 * (u : ℝ)) ⊆ domain a ∧ domain a ⊆ (N a).domain) →
      (∀ a : Key,
        ∃ old : ((N a).row (point a)).ker ≃ₗᵢ[ℝ] X, ∀ ξ : Cov,
          |(pencil a ξ).det| ≤ graph * |(materialGridCenterMatrix tensor dual basis
            ((N a).row (point a)) old ξ).det|) →
      (∀ o : L, let G := site.G ∘ ((site.chart o).symm : X → M)
        (∀ z ∈ site.obs o, ∀ w : X, α ^ 2 * ‖w‖ ^ 2 ≤ ‖fderiv ℝ G z w‖ ^ 2) ∧
        (∀ j ≤ Q, ∀ z ∈ site.obs o, (Real.sqrt ref) ^ j * ‖iteratedFDeriv ℝ (j + 1) G z‖ ≤ feeG)) →
      ∀ (origins : L → X) (mesh : Pos), (mesh : ℝ) = Real.sqrt (h ^ e) →
      ∀ (o : L) (cell : Fin n → ℤ),
      let z := nativeGridCenter (origins o) mesh cell
      let ball₀ := closedBall z (materialGridRadius n mesh)
      let mask := physicalGridSourceBody site.atlas site.center site.scale origins mesh o cell
      let winCell := nativeGridPaletteWindow site origins mesh o cell
      let palU := fourierCellPrimaryPalette site U coverU o winCell
      ball₀ ⊆ site.obs o →
      ((∀ l ∈ selectedReturnWordSet palU 2 mask (site.forcing U U U 0 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 0) (kernels 0)
          (quarticFeedbackSourceOrder m₀ depth 0) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) ∧
      (∀ Y : MixedPhysicalWeight Reg n M, site.uses Y (site.forcing U U U 0) →
       ∀ l ∈ selectedReturnWordSet palU 3 mask (site.forcing U Y U 1 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 1) (kernels 1)
          (quarticFeedbackSourceOrder m₀ depth 1) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det)))) ∧
      (∀ (i : Fin 3) (V Z : MixedPhysicalWeight Reg n M),
        (1 ≤ i.val → SignedLeftSupport site coverU V 2) →
        (2 ≤ i.val → SignedLeftSupport site coverU Z 3) →
        ∀ l ∈ selectedReturnWordSet palU (i.val + 2) mask (site.forcing U V Z i o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates i) (kernels i)
          (quarticFeedbackSourceOrder m₀ depth i) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) ∧
      ∀ (sR : Fin levelsR → ℝ)
        (response : Fin levelsR → PhysicalBand n M)
        (same : ∀ t, (response t).count = (familyR t).count),
      (∀ t j, (response t).wavelength j = (bandWidth par levelsR h (t.val + 1)) ^ 2) →
      let loaded := fun t => scheduledReload (familyR t) (response t) (same t)
      let installedIndex := twoScaleRetainedIndex familyL loaded slotL slotR
      let fromKey := fun a => (collar.affine base.center base.scale (owner a)
        (draw a (point a)) (-(draw a (point a) (point a)))).phase
      loaded = response ∧
      PhysicalBand.read loaded = PhysicalBand.read familyR ∧
      historyRetainedIndex loaded slotR = historyRetainedIndex familyR slotR ∧
      installedIndex = idx ∧
      (∀ j, let a := installedIndex j
        (packet (ticket (.inl a)).1).node (ticket (.inl a)).2 = pick (.inl (idx j))) ∧
      (twoScalePad (fun j => fromKey (installedIndex (Sum.inl j)))
        (fun j => fromKey (installedIndex (Sum.inr j))) 0 = φ) ∧
      (twoScalePad (PhysicalBand.wave familyL) (PhysicalBand.wave loaded) 1 = tune) ∧
      let P₀ := relabelToRight (PhysicalBand.total loaded sR)
      ∀ (coverP : MixedPrimaryCover site P₀),
      (∀ j, let a := idx (Sum.inr j)
        ∀ x ∈ (site.chart (coverP.source j)).symm '' coverP.body j,
          x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (2 / h ^ par.β)) →
      let palP := fourierCellPrimaryPalette site P₀ coverP o winCell
      ∀ c : ℝ, let P := scaleMixedWeight P₀ c
      (∀ l ∈ selectedReturnWordSet (palU ∪ palP) 3 mask (site.forcing U P U 1 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 1) (kernels 1)
          (quarticFeedbackSourceOrder m₀ depth 1) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) ∧
      (∀ Y Z R : MixedPhysicalWeight Reg n M,
        site.uses Y (site.forcing U U U 0) →
        site.uses Z (site.forcing U Y U 1) →
        site.uses R (site.forcing U P U 1) →
        ∀ l ∈ selectedReturnWordSet (palU ∪ palP) 4 mask
          (site.forcing U (appendMixedWeight Y P) (appendMixedWeight Z R) 2 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 2) (kernels 2)
          (quarticFeedbackSourceOrder m₀ depth 2) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) := by
  intro depth Jmax
  have hJp : 1 ≤ Jmax := by
    unfold Jmax quarticFeedbackOrder
    omega
  obtain ⟨request, quote, stable, det, one, build⟩ :=
    twoScale_visible_carrier_paid_of_word (k := k) (stage := stage) (feeG := feeG)
      (levelsL := levelsL) (levelsR := levelsR)
      tensor dual basis atlas win carried collar posL posR Jmax hJp
      big ep fnn vn hg rn up ap
  refine ⟨fun _ => request,fun _ => quote,fun _ => stable,det,one,?_⟩
  intro par qL capL qR capR qW capW gain gainPos reserve rp
  obtain ⟨limit, hRealize⟩ := build request quote (mixedInverseRates_paidBy_refl request) le_rfl le_rfl le_rfl par
  refine ⟨limit, ?_⟩
  intro base hAtlas hWin hAmp hComp h e halo ref u hU
    StationL StationR _ _ StationW _ Addr degree cap size slots BankL BankR Key Extra Full ticket width
    V _ _ _ _ _ body law lawFinite cells openCost exactness Rule Θ μ
    owner₀ center₀ point₀ active₀ pencil₀ hPencilCont ordBad drawField zone chart₀ frozenOf
    hFrozenMeas hRoom hFits m pair hZone hOrd slope fast tol wave atTime atFloor tagged fresh oldPair shortPair hLLL
  let cell := fun a : Full => cells (ticket a).1 (ticket a).2
  letI (a : Full) : IsFiniteMeasure (μ a) := lawFinite (ticket a).1
  let W := fun a : Full => cell a \ toMeasurable (μ a) (ordBad a)
  have clippedMeas (a : Full) : MeasurableSet (W a) :=
    (openCost (ticket a).1 (ticket a).2).1.diff
      (measurableSet_toMeasurable _ _)
  have floor (a : Full) : (reserve:ℝ≥0∞) ≤ μ a (W a) := by
    let B := toMeasurable (μ a) (ordBad a)
    have sub : cell a ⊆ W a ∪ B := by
      intro z hz
      by_cases hit : z ∈ B
      · exact Or.inr hit
      · exact Or.inl ⟨hz,hit⟩
    have bound : μ a (cell a) ≤ μ a (W a) + μ a (ordBad a) := by
      have p := (measure_mono (μ := μ a) sub).trans (measure_union_le _ _)
      dsimp only [B] at p
      rwa [measure_toMeasurable (μ := μ a) (ordBad a)] at p
    have total := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩) bound
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at total
    have lower : 2 * (reserve : ℝ) ≤ (μ a (cell a)).toReal :=
      (openCost (ticket a).1 (ticket a).2).2
    have high : (μ a (ordBad a)).toReal ≤ (reserve : ℝ) := hOrd a
    have low : (reserve : ℝ≥0∞).toReal ≤ (μ a (W a)).toReal := by
      rw [ENNReal.coe_toReal]
      linarith only [total,lower,high]
    simpa only [ENNReal.ofReal_toReal ENNReal.coe_ne_top,
      ENNReal.ofReal_toReal (measure_ne_top (μ a) (W a))] using ENNReal.ofReal_le_ofReal low
  obtain ⟨oldScale,shortScale⟩ := short_schedule_coefficients par BankL BankR Extra
    posL posR base.positive base.small
  have hPair : ∀ (s : Fin 4 → Fin 3) (letters : Fin 4 → Full),
      (some s, letters) ∈ twoScaleClusterTests zone →
      let w := twoScaleOccWord s letters
      let c := fun a i => (w i:ℝ) * (atTime a / wave i)
      ∃ a ∈ w.support, (tagged w → fresh a) ∧ ∃ b ∈ w.support, a ≠ b ∧ ∀ shift : Cov,
        ((μ a).prod (μ b)).real {x : Θ a × Θ b |
          |(pencil₀ a (shift + c a a • frozenOf a a x.1 + c a b • frozenOf a b x.2)).det| ≤
            atFloor a} ≤ pair := by
    intro sign labels legal w c
    have many : 2 ≤ w.support.card := (Finset.mem_filter.mp legal).2.2
    have occurs (p : Full) (hp : p ∈ w.support) : ∃ i, labels i = p := by
      by_contra! miss
      apply Finsupp.mem_support_iff.mp hp
      simp only [w,twoScaleOccWord,Finsupp.finsetSum_apply,Finsupp.single_apply]
      exact Finset.sum_eq_zero fun i _ => if_neg (miss i)
    have nearBoth (p : Full) (hp : p ∈ w.support) (q : Full) (hq : q ∈ w.support) :
        q ∈ zone p := by
      obtain ⟨i,rfl⟩ := occurs p hp
      obtain ⟨j,rfl⟩ := occurs q hq
      exact (Finset.mem_filter.mp legal).2.1 i j
    obtain ⟨a,ha,b,hb,diff⟩ := Finset.one_lt_card.mp many
    by_cases short : tagged w
    · obtain ⟨j,hj⟩ := short
      obtain ⟨k,hk,ne⟩ : ∃ k ∈ w.support, Sum.inr j ≠ k := by
        by_cases eq : Sum.inr j = a
        · exact ⟨b,hb,fun same => diff (eq.symm.trans same)⟩
        · exact ⟨a,ha,eq⟩
      obtain ⟨_,bound,unit⟩ := shortScale w (twoScaleOccWord_mass sign labels)
      exact ⟨.inr j,hj,fun _ => ⟨j,rfl⟩,k,hk,ne,
        shortPair j k (nearBoth _ hj _ hj) (nearBoth _ hj _ hk) ne
          (c (.inr j) (.inr j)) (c (.inr j) k) (unit j hj) (bound k hk)⟩
    · have left (p : Full) (hp : p ∈ w.support) : ∃ k : Key, p = Sum.inl k := by
        cases p with
        | inl k => exact ⟨k,rfl⟩
        | inr k => exact False.elim (short ⟨k,hp⟩)
      obtain ⟨i,rfl⟩ := left a ha
      obtain ⟨j,rfl⟩ := left b hb
      have dis : i ≠ j := fun eq => diff (congrArg Sum.inl eq)
      exact ⟨.inl i,ha,fun h₀ => False.elim (short h₀),.inl j,hb,diff,
        oldPair i j (nearBoth _ ha _ ha) (nearBoth _ ha _ hb) dis
          (oldScale i).1 (oldScale i).2 (oldScale j).1 (oldScale j).2
          (w (.inl i)) (w (.inl j)) (Finsupp.mem_support_iff.mp ha)
            (Finsupp.mem_support_iff.mp hb)⟩
  let olderZone := historyVisibleZone base.chart
    (fun a : Key => owner₀ (.inl a)) (fun a : Key => point₀ (.inl a))
    (fun a : Key => active₀ (.inl a)) halo
  have included : ∀ a b, b ∈ olderZone a → Sum.inl b ∈ zone (Sum.inl a) := by
    intro a b hit
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hit).2⟩
  obtain ⟨x,detTests,shortTests⟩ := twoSchedule_joint_with_short (Old:=Key) (Fresh:=Extra)
    Θ μ W clippedMeas reserve rp floor pencil₀ hPencilCont frozenOf hFrozenMeas
    par h slope gain (fun a => (width a)^2) olderZone zone included m hZone pair hLLL hPair
  let pick : ∀ a : Full, Θ a := fun a => (x a).val
  let node : ∀ i, Fin (slots i) → body i := fun i => by
    rcases i with ((⟨t,d⟩|⟨t,d⟩)|b)
    · exact fun l => pick (.inl (.inl ⟨t,d,l⟩))
    · exact fun l => pick (.inl (.inr ⟨t,d,l⟩))
    · exact fun l => pick (.inr ⟨b,l⟩)
  have hit : ∀ i, ∀ l, node i l ∈ cells i l := by
    rintro ((⟨t,d⟩|⟨t,d⟩)|b) l
    · exact (x (.inl (.inl ⟨t,d,l⟩))).property.1
    · exact (x (.inl (.inr ⟨t,d,l⟩))).property.1
    · exact (x (.inr ⟨b,l⟩)).property.1
  have existsRule (i : Addr) : ∃ P : Rule i, P.node = node i ∧
      (∑ j, (law i).real univ * P.weight j) = (law i).real univ := by
    obtain ⟨P,eq,_,mass,_⟩ := exactness i (node i) (hit i)
    exact ⟨P,eq,mass⟩
  choose packet sameNode mass using existsRule
  have aligned (a : Full) : (packet (ticket a).1).node (ticket a).2 = pick a := by
    rw [sameNode]
    rcases a with ((⟨t,d,l⟩|⟨t,d,l⟩)|⟨b,l⟩) <;> rfl
  refine ⟨pick,packet,fun i => ⟨Nat.le_of_lt_succ (size i).isLt,mass i,
    fun j => by rw [sameNode i]; exact hit i j⟩,
    fun a => ⟨aligned a, fun ha => (x a).property.2 (subset_toMeasurable _ _ ha)⟩,?_,?_,?_⟩
  · intro w many sizeW visible
    have seen : ∀ a ∈ w.support, ∀ b ∈ w.support, b ∈ olderZone a := by
      intro a ha b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (visible a ha b hb)).2⟩
    obtain ⟨a,ha,good⟩ := detTests w many sizeW seen
    refine ⟨a,ha,?_⟩
    have same : (∑ b ∈ w.support, ((w b:ℝ)*(ref / (width b)^2)) •
        frozenOf (.inl a) (.inl b) ((packet (ticket (.inl b)).1).node (ticket (.inl b)).2)) =
        ∑ b ∈ w.support, ((w b:ℝ)*(ref / (width b)^2)) •
          frozenOf (.inl a) (.inl b) (pick (.inl b)) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [aligned (.inl b)]
    rw [same]
    exact good
  · intro w taggedW countW massW visibleW
    obtain ⟨k,hk,proof⟩ := shortTests w taggedW countW massW visibleW
    refine ⟨(shortScale w massW).1,k,hk,?_⟩
    have same : (∑ b ∈ w.support, ((w b:ℝ) * (fast / wave b)) •
        frozenOf (.inr k) b ((packet (ticket b).1).node (ticket b).2)) =
        ∑ b ∈ w.support, ((w b:ℝ) * (fast / wave b)) •
          frozenOf (.inr k) b (pick b) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [aligned b]
    rw [same]
    exact proof
  intro owner center point active pencil chart draw familyL sL countR slotL slotR hSchedL familyR
    idx U srcL srcR letterL letterR offsetL offsetR φ tune site coverU heldL preR
    order Q high hj N metric domain bought frames mapPrice
    origins mesh wide o cell₀ z ball₀ mask winCell palU seen
  have hSchedR : ∀ t j, (familyR t).wavelength j =
      (bandWidth par levelsR h (t.val + 1))^2 := fun _ _ => rfl
  have hMaskIn : mask ⊆ (site.chart o).target :=
    (nativeGridPaletteWindow_spec site origins mesh o cell₀).2.2.trans
      (nativeGridPaletteWindow_spec site origins mesh o cell₀).2.1
  -- Before either cubic field is available, only the right-hand
  -- addresses and phase clocks have been reserved. Both right positions
  -- vanish, so the support witness in stages 0 and 1 must be on the left.
  constructor
  · let zeroMass : Fin levelsR → ℝ := fun _ => 0
    let emptyR := relabelToRight (PhysicalBand.total familyR zeroMass)
    have vanished (j : Fin emptyR.weight.count) :
        emptyR.weight.realField j = 0 ∧ emptyR.weight.imagField j = 0 := by
      have pos := PhysicalBand.positions familyR zeroMass (fun _ => le_rfl)
      have er := congrArg (fun T : GlobalSamplingPrimary (Fin (Fintype.card (PhysicalBand.Label familyR))) n M => T.realPosition j) pos
      have ei := congrArg (fun T : GlobalSamplingPrimary (Fin (Fintype.card (PhysicalBand.Label familyR))) n M => T.imagPosition j) pos
      constructor
      · exact er.trans (by simp [GlobalSamplingPrimary.reweight,PhysicalBand.mass,zeroMass])
      · exact ei.trans (by simp [GlobalSamplingPrimary.reweight,PhysicalBand.mass,zeroMass])
    let vacant : MixedPrimaryCover site emptyR :=
      { source := srcR
        body := fun _ => ∅
        primary := fun a => Sum.inr a.val
        closed := fun _ => by simp
        realBody := fun j => by rw [(vanished j).1]; simp [tsupport]
        imagBody := fun j => by rw [(vanished j).2]; simp [tsupport]
        label := fun _ => Or.inl rfl
        countRate := 0
        loss := 0
        count := fun b y _ => by simp [activeIntegerPacketModes] }
    have early := hRealize base hAtlas hWin hAmp hComp u hU
      familyL familyR sL zeroMass slotL slotR owner center point active pencil
      draw (fun a => hRoom (.inl a)) (fun a => hFits (.inl a)) hSchedL hSchedR detTests coverU vacant heldL
      (fun j => ⟨(preR j).1,(preR j).2.1,
        fun _ hx => False.elim (by obtain ⟨_,hy,_⟩ := hx; exact hy),(preR j).2.2⟩)
      high hj N metric domain bought frames mapPrice origins mesh wide o cell₀ seen
    refine ⟨(scheduled_common_sources (k := k) site U emptyR coverU vacant o palU ∅ mask
      hMaskIn tensor dual basis request quote m₀ depth z (materialGridRadius n mesh)
      (e + 2 * par.β) (materialCenterReserve h par.detLoss det) early).1, ?_⟩
    intro i V Z hV hZ l selected many
    have mass : (∑ a ∈ l.support, |(l a : ℝ)|) ≤ 4 :=
      (selectedReturnWordSet_spec selected).2.2.1.trans
        (by exact_mod_cast (show i.val + 2 ≤ 4 by omega))
    obtain ⟨y, hy, touch⟩ := signed_selected_left_contact site U V Z coverU i hV hZ o selected
    exact Nonempty.map
      (materialGridCarrierSource_lower_order (quarticFeedbackSourceOrder_le m₀ depth i))
      (early l many mass ⟨y, hy, fun b hb => Or.inl (touch b hb)⟩)
  intro sR response same clock loaded installedIndex fromKey
  have actual : loaded = response := by
    apply funext
    intro t
    exact scheduled_reload_eq (familyR t) (response t) (same t)
      (fun j => (clock t _).trans (hSchedR t j).symm)
  refine ⟨actual, rfl, rfl, rfl, (fun j => aligned (.inl (installedIndex j))), rfl, rfl, ?_⟩
  intro P₀ coverP supported palP
  have mkWord := hRealize base hAtlas hWin hAmp hComp u hU
    familyL loaded sL sR slotL slotR owner center point active pencil
    draw (fun a => hRoom (.inl a)) (fun a => hFits (.inl a)) hSchedL hSchedR detTests coverU coverP heldL
    (fun j => ⟨(preR j).1,(preR j).2.1,supported j,(preR j).2.2⟩)
    high hj N metric domain bought frames mapPrice origins mesh wide o cell₀ seen
  exact (scheduled_common_sources (k := k) site U P₀ coverU coverP o palU palP mask
      hMaskIn tensor dual basis request quote m₀ depth z (materialGridRadius n mesh)
      (e + 2 * par.β) (materialCenterReserve h par.detLoss det) mkWord).2

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 5000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4400000 in
/-- Compatibility projection of the same draw, omitting the direct left carrier. -/
theorem twoSchedule_signed_room_carriers_with_old
    [MeasurableSpace Cov] [BorelSpace Cov]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ i, tsupport (atlas.part i) ⊆ win.window i)
    (collar : MaterialPhaseCollar atlas win.window)
    (posL : 0 < levelsL) (posR : 0 < levelsR) (m₀ : ℕ)
    {A ε fee value graph row inverse α feeG : ℝ}
    (big : 1 ≤ A) (ep : 0 < ε) (fnn : 0 ≤ fee) (vn : 0 ≤ value)
    (hg : 1 ≤ graph) (rn : 0 ≤ row) (up : 0 ≤ inverse) (ap : 0 < α) :
    let depth := nativeGridFeedbackDepth n stage
    let Jmax := quarticFeedbackOrder m₀ depth
    ∃ rawRates : Fin 3 → MixedInverseRates,
    ∃ kernels : Fin 3 → MaterialGridKernelCosts,
    (∀ i : Fin 3, MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i) ∧
    ∃ det : ℝ, 1 ≤ det ∧
    ∀ (par : PhysicalFeedbackParameters n stage),
    ∀ (qL capL qR capR qW capW : ℕ) (gain : ℝ) (gainPos : 0 < gain) (reserve : ℝ≥0), 0 < reserve →
    ∃ limit : Pos,
    ∀ base : MixedPhysicalSite Reg L n M, base.atlas = atlas → base.window = win.window →
    base.amplitude ≤ (limit : ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ base.window j → p ∈ base.window i → y ∈ (base.chart i).source →
      (base.scale : ℝ) * dist (base.chart i y) (base.chart i p) ≤ ε →
      y ∈ (base.chart j).source ∧
        dist (base.chart j y) (base.chart j p) ≤ A * dist (base.chart i y) (base.chart i p)) →
    let h := base.amplitude
    let e := blockExponent stage
    let halo := ((A + 1) * 2) * h ^ (e / 2 - par.β)
    let ref := h ^ (e + 2 * par.β)
    ∀ u : Pos, (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
    ∀ {StationL : Fin levelsL → Type*} {StationR : Fin levelsR → Type*}
      [∀ t, Fintype (StationL t)] [∀ t, Fintype (StationR t)] {StationW : Type*} [Fintype StationW],
    let Addr := ((Σ t, StationL t) ⊕ (Σ t, StationR t)) ⊕ StationW
    let degree : Addr → ℕ := Sum.elim (Sum.elim (fun _ => qL) (fun _ => qR)) (fun _ => qW)
    let cap : Addr → ℕ := Sum.elim (Sum.elim (fun _ => capL) (fun _ => capR)) (fun _ => capW)
    ∀ (size : ∀ i, Fin (cap i + 1)),
    let slots := fun i => (size i).val
    let BankL := fun t => Σ i : StationL t, Fin (slots (.inl (.inl ⟨t,i⟩)))
    let BankR := fun t => Σ i : StationR t, Fin (slots (.inl (.inr ⟨t,i⟩)))
    let Key := (Σ t, BankL t) ⊕ (Σ t, BankR t)
    let Extra := Σ i : StationW, Fin (slots (.inr i))
    let Full := Key ⊕ Extra
    let ticket : Full → Σ i, Fin (slots i) := Sum.elim (Sum.elim
      (fun a => ⟨.inl (.inl ⟨a.1,a.2.1⟩),a.2.2⟩) (fun a => ⟨.inl (.inr ⟨a.1,a.2.1⟩),a.2.2⟩))
      (fun b => ⟨.inr b.1,b.2⟩)
    let width := twoScaleKeyWidth par h (BankL := BankL) (BankR := BankR)
    ∀ (V : Addr → Type*) [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
      [∀ i, FiniteDimensional ℝ (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
      (body : ∀ i, Set (V i)) (law : ∀ i, Measure (body i)) [∀ i, IsFiniteMeasure (law i)]
      (cells : ∀ i, Fin (slots i) → Set (body i)),
    (∀ i l, MeasurableSet (cells i l) ∧ 2 * (reserve : ℝ) ≤ (law i).real (cells i l)) →
    (∀ i, JointMomentCells (body i) (law i) (degree i) (slots i) (cells i)) →
    let Rule := fun i => PositiveMomentRule (samplingProbability (law i))
      (polynomialMoments (polynomialMomentExponent (σ := Axes (V i)) (degree i))
        (coords (body i))) (slots i)
    let Θ := fun a : Full => ↥(body (ticket a).1)
    let μ := fun a : Full => law (ticket a).1
    ∀ (owner₀ : Full → L) (center₀ point₀ : Full → X) (active₀ : Full → Set X)
      (pencil₀ : Full → Cov → Matrix (Fin n) (Fin n) ℝ),
    (∀ a, Continuous (fun ξ => (pencil₀ a ξ).det)) →
    ∀ (ordBad : ∀ a, Set (Θ a))
      (drawField : ∀ a : Full, Θ a → X → Cov),
    let zone := historyVisibleZone base.chart owner₀ point₀ active₀ halo
    let chart₀ := fun a => base.chart (owner₀ a)
    let frozenOf := fun a b (θ : Θ b) =>
      let cross := ((chart₀ b) : M → X) ∘ ((chart₀ a).symm : X → M)
      (drawField b θ (cross (point₀ a))).comp (fderiv ℝ cross (point₀ a))
    (∀ a b, Measurable (frozenOf a b)) →
    (∀ a, closedBall (center₀ a) (8 * (u : ℝ)) ⊆ active₀ a) →
    (∀ a, closedBall (center₀ a) (8 * (u : ℝ)) ⊆
      (chart₀ a).target ∩ (chart₀ a).symm ⁻¹' base.window (owner₀ a)) →
    ∀ (m : ℕ) (pair : ℝ≥0),
    (∀ a, (zone a).card ≤ m) →
    (∀ a, (μ a).real (ordBad a) ≤ reserve) →
    let slope := e/8192
    let fast := h^(e + 2*slope)
    let tol := gain*h^(par.η+4*slope)
    let wave : Full → ℝ := Sum.elim (fun b => (width b)^2) (fun _ => fast)
    let atTime : Full → ℝ := Sum.elim (fun _ => ref) (fun _ => fast)
    let atFloor : Full → ℝ := Sum.elim (fun _ => h^par.detLoss) (fun _ => tol)
    let tagged := fun w : Full →₀ ℤ => ∃ k : Extra, Sum.inr k ∈ w.support
    let fresh := fun a : Full => ∃ k : Extra, a = Sum.inr k
    (∀ a b : Key, Sum.inl a ∈ zone (.inl a) → Sum.inl b ∈ zone (.inl a) →
      a ≠ b → ref ≤ (width a)^2 → (width a)^2 ≤ h^e →
      ref ≤ (width b)^2 → (width b)^2 ≤ h^e →
      ∀ u v : ℤ, u ≠ 0 → v ≠ 0 → ∀ shift : Cov,
        ((μ (.inl a)).prod (μ (.inl b))).real {x : Θ (.inl a) × Θ (.inl b) |
          |(pencil₀ (.inl a) (shift +
             ((u:ℝ)*(ref/(width a)^2)) • frozenOf (.inl a) (.inl a) x.1 +
             ((v:ℝ)*(ref/(width b)^2)) • frozenOf (.inl a) (.inl b) x.2)).det| ≤
            h^par.detLoss} ≤ pair) →
    (∀ k : Extra, ∀ b : Full, Sum.inr k ∈ zone (.inr k) → b ∈ zone (.inr k) →
      Sum.inr k ≠ b → ∀ c₁ c₂ : ℝ, 1 ≤ |c₁| → h^(2*slope) ≤ |c₂| → ∀ shift : Cov,
        ((μ (.inr k)).prod (μ b)).real {x : Θ (.inr k) × Θ b |
          |(pencil₀ (.inr k) (shift + c₁ • frozenOf (.inr k) (.inr k) x.1 +
            c₂ • frozenOf (.inr k) b x.2)).det| ≤ tol} ≤ pair) →
    Real.exp 1 * ((pair : ℝ) / (reserve : ℝ) ^ 2) *
      ((4 * (82 * m ^ 4) : ℕ) + 1 : ℝ) < 1 →
    ∃ pick : ∀ a : Full, Θ a, ∃ packet : ∀ i, Rule i,
      (∀ i, slots i ≤ cap i ∧
        (∑ j, (law i).real univ * (packet i).weight j) = (law i).real univ ∧
        ∀ j, (packet i).node j ∈ cells i j) ∧
      (∀ a, (packet (ticket a).1).node (ticket a).2 = pick a ∧ pick a ∉ ordBad a) ∧
      (∀ w : Key →₀ ℤ, 2 ≤ w.support.card →
        (∑ i ∈ w.support, |(w i:ℝ)|) ≤ 4 →
        (∀ a ∈ w.support, ∀ b ∈ w.support, Sum.inl b ∈ zone (Sum.inl a)) →
        ∃ a ∈ w.support, h^par.detLoss <
          |(pencil₀ (.inl a) (∑ b ∈ w.support, ((w b:ℝ)*(ref / (width b)^2)) •
            frozenOf (.inl a) (.inl b)
              ((packet (ticket (.inl b)).1).node (ticket (.inl b)).2))).det|) ∧
      (∀ w : Full →₀ ℤ, tagged w → 2 ≤ w.support.card →
        (∑ i ∈ w.support, |(w i:ℝ)|) ≤ 4 →
        (∀ a ∈ w.support, ∀ b ∈ w.support, b ∈ zone a) →
        (∑ b ∈ w.support, |(w b:ℝ) * (fast / wave b)|) ≤ 4 ∧
        ∃ k : Extra, Sum.inr k ∈ w.support ∧ tol <
          |(pencil₀ (.inr k) (∑ b ∈ w.support, ((w b:ℝ) * (fast / wave b)) •
            frozenOf (.inr k) b ((packet (ticket b).1).node (ticket b).2))).det|) ∧
      let owner := fun b : Key => owner₀ (.inl b)
      let center := fun b : Key => center₀ (.inl b)
      let point := fun b : Key => point₀ (.inl b)
      let active := fun b : Key => active₀ (.inl b)
      let pencil := fun b : Key => pencil₀ (.inl b)
      let chart := fun b : Key => chart₀ (.inl b)
      let draw := fun b : Key => drawField (.inl b) (pick (.inl b))
      ∀ (familyL : Fin levelsL → PhysicalBand n M)
        (sL : Fin levelsL → ℝ) (countR : Fin levelsR → ℕ)
        (slotL : ∀ t, Fin (familyL t).count ↪ BankL t)
        (slotR : ∀ t, Fin (countR t) ↪ BankR t),
      (∀ t j, (familyL t).wavelength j = (bandWidth par levelsL h (t.val + 1)) ^ 2) →
      let familyR : Fin levelsR → PhysicalBand n M := fun t =>
        { count := countR t
          primary := {
            realPosition := fun _ _ => 0
            imagPosition := fun _ _ => 0
            realSmooth := fun _ => contMDiff_const
            imagSmooth := fun _ => contMDiff_const }
          wavelength := fun _ => (bandWidth par levelsR h (t.val + 1)) ^ 2
          normals := 0
          field := Fin.elim0 }
      let idx := twoScaleRetainedIndex familyL familyR slotL slotR
      let U := PhysicalBand.total familyL sL
      let srcL := fun j => owner (idx (Sum.inl j))
      let srcR := fun j => owner (idx (Sum.inr j))
      let letterL := fun j => draw (idx (Sum.inl j)) (point (idx (Sum.inl j)))
      let letterR := fun j => draw (idx (Sum.inr j)) (point (idx (Sum.inr j)))
      let offsetL := fun j => -(letterL j (point (idx (Sum.inl j))))
      let offsetR := fun j => -(letterR j (point (idx (Sum.inr j))))
      let φ := twoScalePad
        (fun j => (collar.affine base.center base.scale (srcL j) (letterL j) (offsetL j)).phase)
        (fun j => (collar.affine base.center base.scale (srcR j) (letterR j) (offsetR j)).phase) 0
      let tune := twoScalePad (PhysicalBand.wave familyL) (PhysicalBand.wave familyR) 1
      let site := base.withMaterialPhases φ tune
      ∀ (coverU : MixedPrimaryCover site U),
      (∀ j, let a := idx (Sum.inl j)
        point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
        (∀ x ∈ (site.chart (coverU.source j)).symm '' coverU.body j,
          x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (2 / h ^ par.β)) ∧
        ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
          ‖letterL j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p) →
      (∀ j, let a := idx (Sum.inr j)
        point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
        ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
          ‖letterR j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p) →
      ∀ {order Q : ℕ}, Jmax ≤ order → Jmax ≤ Q →
      ∀ (N : ∀ a, NormalMeanChart S k base.reference (chart a) base.σ)
        (metric : S ≃L[ℝ] StrongDual ℝ S) (domain : Key → Set X),
      (∀ a, (N a).stress = tensor ∧
        PurchasedNormalRowBounds (N a) metric order (domain a) (128 * (u : ℝ)) row inverse ∧
        closedBall (center a) (8 * (u : ℝ)) ⊆ domain a ∧ domain a ⊆ (N a).domain) →
      (∀ a : Key,
        ∃ old : ((N a).row (point a)).ker ≃ₗᵢ[ℝ] X, ∀ ξ : Cov,
          |(pencil a ξ).det| ≤ graph * |(materialGridCenterMatrix tensor dual basis
            ((N a).row (point a)) old ξ).det|) →
      (∀ o : L, let G := site.G ∘ ((site.chart o).symm : X → M)
        (∀ z ∈ site.obs o, ∀ w : X, α ^ 2 * ‖w‖ ^ 2 ≤ ‖fderiv ℝ G z w‖ ^ 2) ∧
        (∀ j ≤ Q, ∀ z ∈ site.obs o, (Real.sqrt ref) ^ j * ‖iteratedFDeriv ℝ (j + 1) G z‖ ≤ feeG)) →
      ∀ (origins : L → X) (mesh : Pos), (mesh : ℝ) = Real.sqrt (h ^ e) →
      ∀ (o : L) (cell : Fin n → ℤ),
      let z := nativeGridCenter (origins o) mesh cell
      let ball₀ := closedBall z (materialGridRadius n mesh)
      let mask := physicalGridSourceBody site.atlas site.center site.scale origins mesh o cell
      let winCell := nativeGridPaletteWindow site origins mesh o cell
      let palU := fourierCellPrimaryPalette site U coverU o winCell
      ball₀ ⊆ site.obs o →
      ((∀ l ∈ selectedReturnWordSet palU 2 mask (site.forcing U U U 0 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 0) (kernels 0)
          (quarticFeedbackSourceOrder m₀ depth 0) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) ∧
      (∀ Y : MixedPhysicalWeight Reg n M, site.uses Y (site.forcing U U U 0) →
       ∀ l ∈ selectedReturnWordSet palU 3 mask (site.forcing U Y U 1 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 1) (kernels 1)
          (quarticFeedbackSourceOrder m₀ depth 1) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det)))) ∧
      ∀ (sR : Fin levelsR → ℝ)
        (response : Fin levelsR → PhysicalBand n M)
        (same : ∀ t, (response t).count = (familyR t).count),
      (∀ t j, (response t).wavelength j = (bandWidth par levelsR h (t.val + 1)) ^ 2) →
      let loaded := fun t => scheduledReload (familyR t) (response t) (same t)
      let installedIndex := twoScaleRetainedIndex familyL loaded slotL slotR
      let fromKey := fun a => (collar.affine base.center base.scale (owner a)
        (draw a (point a)) (-(draw a (point a) (point a)))).phase
      loaded = response ∧
      PhysicalBand.read loaded = PhysicalBand.read familyR ∧
      historyRetainedIndex loaded slotR = historyRetainedIndex familyR slotR ∧
      installedIndex = idx ∧
      (∀ j, let a := installedIndex j
        (packet (ticket (.inl a)).1).node (ticket (.inl a)).2 = pick (.inl (idx j))) ∧
      (twoScalePad (fun j => fromKey (installedIndex (Sum.inl j)))
        (fun j => fromKey (installedIndex (Sum.inr j))) 0 = φ) ∧
      (twoScalePad (PhysicalBand.wave familyL) (PhysicalBand.wave loaded) 1 = tune) ∧
      let P₀ := relabelToRight (PhysicalBand.total loaded sR)
      ∀ (coverP : MixedPrimaryCover site P₀),
      (∀ j, let a := idx (Sum.inr j)
        ∀ x ∈ (site.chart (coverP.source j)).symm '' coverP.body j,
          x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (2 / h ^ par.β)) →
      let palP := fourierCellPrimaryPalette site P₀ coverP o winCell
      ∀ c : ℝ, let P := scaleMixedWeight P₀ c
      (∀ l ∈ selectedReturnWordSet (palU ∪ palP) 3 mask (site.forcing U P U 1 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 1) (kernels 1)
          (quarticFeedbackSourceOrder m₀ depth 1) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) ∧
      (∀ Y Z R : MixedPhysicalWeight Reg n M,
        site.uses Y (site.forcing U U U 0) →
        site.uses Z (site.forcing U Y U 1) →
        site.uses R (site.forcing U P U 1) →
        ∀ l ∈ selectedReturnWordSet (palU ∪ palP) 4 mask
          (site.forcing U (appendMixedWeight Y P) (appendMixedWeight Z R) 2 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 2) (kernels 2)
          (quarticFeedbackSourceOrder m₀ depth 2) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) := by
  intro depth Jmax
  obtain ⟨raw,kernels,stable,det,one,serve⟩ :=
    twoSchedule_signed_room_carriers_with_old_and_contact (k := k) (stage := stage) (feeG := feeG)
      tensor dual basis atlas win carried collar posL posR m₀ big ep fnn vn hg rn up ap
  refine ⟨raw,kernels,stable,det,one,?_⟩
  intro par qL capL qR capR qW capW gain good reserve rp
  obtain ⟨limit,work⟩ := serve par qL capL qR capR qW capW gain good reserve rp
  refine ⟨limit,?_⟩
  intro base eq₁ eq₂ small near₀ h e halo ref u fixed
    StationL StationR _ _ StationW _ Addr degree cap size slots BankL BankR Key Extra Full ticket width
    V _ _ _ _ _ body law lawFinite cells paid exactness Rule Θ μ
    owner₀ center₀ point₀ active₀ pencil₀ cont ordBad drawField zone chart₀ frozenOf
    meas window₈ onChart m pair neighbors ordinary slope fast tol wave atTime atFloor tagged fresh
    oldPair shortPair hLLL
  obtain ⟨pick,packet,bill,nodes,tests,short,carrier⟩ :=
    work base eq₁ eq₂ small near₀ u fixed (StationL:=StationL) (StationR:=StationR)
      (StationW:=StationW) size V body law cells paid exactness owner₀ center₀ point₀ active₀ pencil₀
      cont ordBad drawField meas window₈ onChart m pair neighbors ordinary oldPair shortPair hLLL
  refine ⟨pick,packet,bill,nodes,tests,short,?_⟩
  intro owner center point active pencil chart draw familyL sL countR slotL slotR hSchedL familyR
    idx U srcL srcR letterL letterR offsetL offsetR φ tune site coverU heldL preR
    order Q high hj N metric domain bought frames mapPrice
    origins mesh wide o cell₀ z ball₀ mask winCell palU seen
  obtain ⟨before,_,after⟩ :=
    carrier familyL sL countR slotL slotR hSchedL coverU heldL preR
      (order:=order) (Q:=Q) high hj N metric domain bought frames mapPrice origins mesh wide o cell₀ seen
  exact ⟨before,after⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 5000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4400000 in
/-- Original four-stage interface, keeping the same joint witnesses. -/
theorem twoSchedule_signed_room_carriers
    [MeasurableSpace Cov] [BorelSpace Cov]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ i, tsupport (atlas.part i) ⊆ win.window i)
    (collar : MaterialPhaseCollar atlas win.window)
    (posL : 0 < levelsL) (posR : 0 < levelsR) (m₀ : ℕ)
    {A ε fee value graph row inverse α feeG : ℝ}
    (big : 1 ≤ A) (ep : 0 < ε) (fnn : 0 ≤ fee) (vn : 0 ≤ value)
    (hg : 1 ≤ graph) (rn : 0 ≤ row) (up : 0 ≤ inverse) (ap : 0 < α) :
    let depth := nativeGridFeedbackDepth n stage
    let Jmax := quarticFeedbackOrder m₀ depth
    ∃ rawRates : Fin 3 → MixedInverseRates,
    ∃ kernels : Fin 3 → MaterialGridKernelCosts,
    (∀ i : Fin 3, MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i) ∧
    ∃ det : ℝ, 1 ≤ det ∧
    ∀ (par : PhysicalFeedbackParameters n stage),
    ∀ (qL capL qR capR qW capW : ℕ) (gain : ℝ) (gainPos : 0 < gain) (reserve : ℝ≥0), 0 < reserve →
    ∃ limit : Pos,
    ∀ base : MixedPhysicalSite Reg L n M, base.atlas = atlas → base.window = win.window →
    base.amplitude ≤ (limit : ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ base.window j → p ∈ base.window i → y ∈ (base.chart i).source →
      (base.scale : ℝ) * dist (base.chart i y) (base.chart i p) ≤ ε →
      y ∈ (base.chart j).source ∧
        dist (base.chart j y) (base.chart j p) ≤ A * dist (base.chart i y) (base.chart i p)) →
    let h := base.amplitude
    let e := blockExponent stage
    let halo := ((A + 1) * 2) * h ^ (e / 2 - par.β)
    let ref := h ^ (e + 2 * par.β)
    ∀ u : Pos, (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
    ∀ {StationL : Fin levelsL → Type*} {StationR : Fin levelsR → Type*}
      [∀ t, Fintype (StationL t)] [∀ t, Fintype (StationR t)] {StationW : Type*} [Fintype StationW],
    let Addr := ((Σ t, StationL t) ⊕ (Σ t, StationR t)) ⊕ StationW
    let degree : Addr → ℕ := Sum.elim (Sum.elim (fun _ => qL) (fun _ => qR)) (fun _ => qW)
    let cap : Addr → ℕ := Sum.elim (Sum.elim (fun _ => capL) (fun _ => capR)) (fun _ => capW)
    ∀ (size : ∀ i, Fin (cap i + 1)),
    let slots := fun i => (size i).val
    let BankL := fun t => Σ i : StationL t, Fin (slots (.inl (.inl ⟨t,i⟩)))
    let BankR := fun t => Σ i : StationR t, Fin (slots (.inl (.inr ⟨t,i⟩)))
    let Key := (Σ t, BankL t) ⊕ (Σ t, BankR t)
    let Extra := Σ i : StationW, Fin (slots (.inr i))
    let Full := Key ⊕ Extra
    let ticket : Full → Σ i, Fin (slots i) := Sum.elim (Sum.elim
      (fun a => ⟨.inl (.inl ⟨a.1,a.2.1⟩),a.2.2⟩) (fun a => ⟨.inl (.inr ⟨a.1,a.2.1⟩),a.2.2⟩))
      (fun b => ⟨.inr b.1,b.2⟩)
    let width := twoScaleKeyWidth par h (BankL := BankL) (BankR := BankR)
    ∀ (V : Addr → Type*) [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
      [∀ i, FiniteDimensional ℝ (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
      (body : ∀ i, Set (V i)) (law : ∀ i, Measure (body i)) [∀ i, IsFiniteMeasure (law i)]
      (cells : ∀ i, Fin (slots i) → Set (body i)),
    (∀ i l, MeasurableSet (cells i l) ∧ 2 * (reserve : ℝ) ≤ (law i).real (cells i l)) →
    (∀ i, JointMomentCells (body i) (law i) (degree i) (slots i) (cells i)) →
    let Rule := fun i => PositiveMomentRule (samplingProbability (law i))
      (polynomialMoments (polynomialMomentExponent (σ := Axes (V i)) (degree i))
        (coords (body i))) (slots i)
    let Θ := fun a : Full => ↥(body (ticket a).1)
    let μ := fun a : Full => law (ticket a).1
    ∀ (owner₀ : Full → L) (center₀ point₀ : Full → X) (active₀ : Full → Set X)
      (pencil₀ : Full → Cov → Matrix (Fin n) (Fin n) ℝ),
    (∀ a, Continuous (fun ξ => (pencil₀ a ξ).det)) →
    ∀ (ordBad : ∀ a, Set (Θ a))
      (drawField : ∀ a : Full, Θ a → X → Cov),
    let zone := historyVisibleZone base.chart owner₀ point₀ active₀ halo
    let chart₀ := fun a => base.chart (owner₀ a)
    let frozenOf := fun a b (θ : Θ b) =>
      let cross := ((chart₀ b) : M → X) ∘ ((chart₀ a).symm : X → M)
      (drawField b θ (cross (point₀ a))).comp (fderiv ℝ cross (point₀ a))
    (∀ a b, Measurable (frozenOf a b)) →
    (∀ a, closedBall (center₀ a) (8 * (u : ℝ)) ⊆ active₀ a) →
    (∀ a, closedBall (center₀ a) (8 * (u : ℝ)) ⊆
      (chart₀ a).target ∩ (chart₀ a).symm ⁻¹' base.window (owner₀ a)) →
    ∀ (m : ℕ) (pair : ℝ≥0),
    (∀ a, (zone a).card ≤ m) →
    (∀ a, (μ a).real (ordBad a) ≤ reserve) →
    let slope := e/8192
    let fast := h^(e + 2*slope)
    let tol := gain*h^(par.η+4*slope)
    let wave : Full → ℝ := Sum.elim (fun b => (width b)^2) (fun _ => fast)
    let atTime : Full → ℝ := Sum.elim (fun _ => ref) (fun _ => fast)
    let atFloor : Full → ℝ := Sum.elim (fun _ => h^par.detLoss) (fun _ => tol)
    let tagged := fun w : Full →₀ ℤ => ∃ k : Extra, Sum.inr k ∈ w.support
    let fresh := fun a : Full => ∃ k : Extra, a = Sum.inr k
    (∀ a b : Key, Sum.inl a ∈ zone (.inl a) → Sum.inl b ∈ zone (.inl a) →
      a ≠ b → ref ≤ (width a)^2 → (width a)^2 ≤ h^e →
      ref ≤ (width b)^2 → (width b)^2 ≤ h^e →
      ∀ u v : ℤ, u ≠ 0 → v ≠ 0 → ∀ shift : Cov,
        ((μ (.inl a)).prod (μ (.inl b))).real {x : Θ (.inl a) × Θ (.inl b) |
          |(pencil₀ (.inl a) (shift +
             ((u:ℝ)*(ref/(width a)^2)) • frozenOf (.inl a) (.inl a) x.1 +
             ((v:ℝ)*(ref/(width b)^2)) • frozenOf (.inl a) (.inl b) x.2)).det| ≤
            h^par.detLoss} ≤ pair) →
    (∀ k : Extra, ∀ b : Full, Sum.inr k ∈ zone (.inr k) → b ∈ zone (.inr k) →
      Sum.inr k ≠ b → ∀ c₁ c₂ : ℝ, 1 ≤ |c₁| → h^(2*slope) ≤ |c₂| → ∀ shift : Cov,
        ((μ (.inr k)).prod (μ b)).real {x : Θ (.inr k) × Θ b |
          |(pencil₀ (.inr k) (shift + c₁ • frozenOf (.inr k) (.inr k) x.1 +
            c₂ • frozenOf (.inr k) b x.2)).det| ≤ tol} ≤ pair) →
    Real.exp 1 * ((pair : ℝ) / (reserve : ℝ) ^ 2) *
      ((4 * (82 * m ^ 4) : ℕ) + 1 : ℝ) < 1 →
    ∃ pick : ∀ a : Full, Θ a, ∃ packet : ∀ i, Rule i,
      (∀ i, slots i ≤ cap i ∧
        (∑ j, (law i).real univ * (packet i).weight j) = (law i).real univ ∧
        ∀ j, (packet i).node j ∈ cells i j) ∧
      (∀ a, (packet (ticket a).1).node (ticket a).2 = pick a ∧ pick a ∉ ordBad a) ∧
      (∀ w : Full →₀ ℤ, tagged w → 2 ≤ w.support.card →
        (∑ i ∈ w.support, |(w i:ℝ)|) ≤ 4 →
        (∀ a ∈ w.support, ∀ b ∈ w.support, b ∈ zone a) →
        (∑ b ∈ w.support, |(w b:ℝ) * (fast / wave b)|) ≤ 4 ∧
        ∃ k : Extra, Sum.inr k ∈ w.support ∧ tol <
          |(pencil₀ (.inr k) (∑ b ∈ w.support, ((w b:ℝ) * (fast / wave b)) •
            frozenOf (.inr k) b ((packet (ticket b).1).node (ticket b).2))).det|) ∧
      let owner := fun b : Key => owner₀ (.inl b)
      let center := fun b : Key => center₀ (.inl b)
      let point := fun b : Key => point₀ (.inl b)
      let active := fun b : Key => active₀ (.inl b)
      let pencil := fun b : Key => pencil₀ (.inl b)
      let chart := fun b : Key => chart₀ (.inl b)
      let draw := fun b : Key => drawField (.inl b) (pick (.inl b))
      ∀ (familyL : Fin levelsL → PhysicalBand n M)
        (sL : Fin levelsL → ℝ) (countR : Fin levelsR → ℕ)
        (slotL : ∀ t, Fin (familyL t).count ↪ BankL t)
        (slotR : ∀ t, Fin (countR t) ↪ BankR t),
      (∀ t j, (familyL t).wavelength j = (bandWidth par levelsL h (t.val + 1)) ^ 2) →
      let familyR : Fin levelsR → PhysicalBand n M := fun t =>
        { count := countR t
          primary := {
            realPosition := fun _ _ => 0
            imagPosition := fun _ _ => 0
            realSmooth := fun _ => contMDiff_const
            imagSmooth := fun _ => contMDiff_const }
          wavelength := fun _ => (bandWidth par levelsR h (t.val + 1)) ^ 2
          normals := 0
          field := Fin.elim0 }
      let idx := twoScaleRetainedIndex familyL familyR slotL slotR
      let U := PhysicalBand.total familyL sL
      let srcL := fun j => owner (idx (Sum.inl j))
      let srcR := fun j => owner (idx (Sum.inr j))
      let letterL := fun j => draw (idx (Sum.inl j)) (point (idx (Sum.inl j)))
      let letterR := fun j => draw (idx (Sum.inr j)) (point (idx (Sum.inr j)))
      let offsetL := fun j => -(letterL j (point (idx (Sum.inl j))))
      let offsetR := fun j => -(letterR j (point (idx (Sum.inr j))))
      let φ := twoScalePad
        (fun j => (collar.affine base.center base.scale (srcL j) (letterL j) (offsetL j)).phase)
        (fun j => (collar.affine base.center base.scale (srcR j) (letterR j) (offsetR j)).phase) 0
      let tune := twoScalePad (PhysicalBand.wave familyL) (PhysicalBand.wave familyR) 1
      let site := base.withMaterialPhases φ tune
      ∀ (coverU : MixedPrimaryCover site U),
      (∀ j, let a := idx (Sum.inl j)
        point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
        (∀ x ∈ (site.chart (coverU.source j)).symm '' coverU.body j,
          x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (2 / h ^ par.β)) ∧
        ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
          ‖letterL j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p) →
      (∀ j, let a := idx (Sum.inr j)
        point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
        ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
          ‖letterR j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p) →
      ∀ {order Q : ℕ}, Jmax ≤ order → Jmax ≤ Q →
      ∀ (N : ∀ a, NormalMeanChart S k base.reference (chart a) base.σ)
        (metric : S ≃L[ℝ] StrongDual ℝ S) (domain : Key → Set X),
      (∀ a, (N a).stress = tensor ∧
        PurchasedNormalRowBounds (N a) metric order (domain a) (128 * (u : ℝ)) row inverse ∧
        closedBall (center a) (8 * (u : ℝ)) ⊆ domain a ∧ domain a ⊆ (N a).domain) →
      (∀ a : Key,
        ∃ old : ((N a).row (point a)).ker ≃ₗᵢ[ℝ] X, ∀ ξ : Cov,
          |(pencil a ξ).det| ≤ graph * |(materialGridCenterMatrix tensor dual basis
            ((N a).row (point a)) old ξ).det|) →
      (∀ o : L, let G := site.G ∘ ((site.chart o).symm : X → M)
        (∀ z ∈ site.obs o, ∀ w : X, α ^ 2 * ‖w‖ ^ 2 ≤ ‖fderiv ℝ G z w‖ ^ 2) ∧
        (∀ j ≤ Q, ∀ z ∈ site.obs o, (Real.sqrt ref) ^ j * ‖iteratedFDeriv ℝ (j + 1) G z‖ ≤ feeG)) →
      ∀ (origins : L → X) (mesh : Pos), (mesh : ℝ) = Real.sqrt (h ^ e) →
      ∀ (o : L) (cell : Fin n → ℤ),
      let z := nativeGridCenter (origins o) mesh cell
      let ball₀ := closedBall z (materialGridRadius n mesh)
      let mask := physicalGridSourceBody site.atlas site.center site.scale origins mesh o cell
      let winCell := nativeGridPaletteWindow site origins mesh o cell
      let palU := fourierCellPrimaryPalette site U coverU o winCell
      ball₀ ⊆ site.obs o →
      ((∀ l ∈ selectedReturnWordSet palU 2 mask (site.forcing U U U 0 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 0) (kernels 0)
          (quarticFeedbackSourceOrder m₀ depth 0) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) ∧
      (∀ Y : MixedPhysicalWeight Reg n M, site.uses Y (site.forcing U U U 0) →
       ∀ l ∈ selectedReturnWordSet palU 3 mask (site.forcing U Y U 1 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 1) (kernels 1)
          (quarticFeedbackSourceOrder m₀ depth 1) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det)))) ∧
      ∀ (sR : Fin levelsR → ℝ)
        (response : Fin levelsR → PhysicalBand n M)
        (same : ∀ t, (response t).count = (familyR t).count),
      (∀ t j, (response t).wavelength j = (bandWidth par levelsR h (t.val + 1)) ^ 2) →
      let loaded := fun t => scheduledReload (familyR t) (response t) (same t)
      let installedIndex := twoScaleRetainedIndex familyL loaded slotL slotR
      let fromKey := fun a => (collar.affine base.center base.scale (owner a)
        (draw a (point a)) (-(draw a (point a) (point a)))).phase
      loaded = response ∧
      PhysicalBand.read loaded = PhysicalBand.read familyR ∧
      historyRetainedIndex loaded slotR = historyRetainedIndex familyR slotR ∧
      installedIndex = idx ∧
      (∀ j, let a := installedIndex j
        (packet (ticket (.inl a)).1).node (ticket (.inl a)).2 = pick (.inl (idx j))) ∧
      (twoScalePad (fun j => fromKey (installedIndex (Sum.inl j)))
        (fun j => fromKey (installedIndex (Sum.inr j))) 0 = φ) ∧
      (twoScalePad (PhysicalBand.wave familyL) (PhysicalBand.wave loaded) 1 = tune) ∧
      let P₀ := relabelToRight (PhysicalBand.total loaded sR)
      ∀ (coverP : MixedPrimaryCover site P₀),
      (∀ j, let a := idx (Sum.inr j)
        ∀ x ∈ (site.chart (coverP.source j)).symm '' coverP.body j,
          x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (2 / h ^ par.β)) →
      let palP := fourierCellPrimaryPalette site P₀ coverP o winCell
      ∀ c : ℝ, let P := scaleMixedWeight P₀ c
      (∀ l ∈ selectedReturnWordSet (palU ∪ palP) 3 mask (site.forcing U P U 1 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 1) (kernels 1)
          (quarticFeedbackSourceOrder m₀ depth 1) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) ∧
      (∀ Y Z R : MixedPhysicalWeight Reg n M,
        site.uses Y (site.forcing U U U 0) →
        site.uses Z (site.forcing U Y U 1) →
        site.uses R (site.forcing U P U 1) →
        ∀ l ∈ selectedReturnWordSet (palU ∪ palP) 4 mask
          (site.forcing U (appendMixedWeight Y P) (appendMixedWeight Z R) 2 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 2) (kernels 2)
          (quarticFeedbackSourceOrder m₀ depth 2) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) := by
  intro depth Jmax
  obtain ⟨raw,kernels,stable,det,one,serve⟩ :=
    twoSchedule_signed_room_carriers_with_old (k := k) (stage := stage) (feeG := feeG)
      tensor dual basis atlas win carried collar posL posR m₀ big ep fnn vn hg rn up ap
  refine ⟨raw,kernels,stable,det,one,?_⟩
  intro par qL capL qR capR qW capW gain good reserve rp
  obtain ⟨limit,work⟩ := serve par qL capL qR capR qW capW gain good reserve rp
  refine ⟨limit,?_⟩
  intro base eq₁ eq₂ small near₀ h e halo ref u fixed
    StationL StationR _ _ StationW _ Addr degree cap size slots BankL BankR Key Extra Full ticket width
    V _ _ _ _ _ body law lawFinite cells paid exactness Rule Θ μ
    owner center point active pencil cont ordBad draw zone chart₀ frozen
    meas window₈ onChart m pair neighbors ordinary slope fast tol wave atTime atFloor tagged fresh
    oldPair shortPair hLLL
  obtain ⟨pick,packet,bill,nodes,_,short,carrier⟩ :=
    work base eq₁ eq₂ small near₀ u fixed (StationL:=StationL) (StationR:=StationR)
      (StationW:=StationW) size V body law cells paid exactness owner center point active pencil
      cont ordBad draw meas window₈ onChart m pair neighbors ordinary oldPair shortPair hLLL
  exact ⟨pick,packet,bill,nodes,short,carrier⟩

#print axioms twoSchedule_signed_room_carriers_with_old_and_contact
#print axioms twoSchedule_signed_room_carriers_with_old
#print axioms twoSchedule_signed_room_carriers

/-- The exact fourth-power incidence charge for the already measured joint
law. Both the exponent and the radius reserve are fixed before the lattice
and remain the same for the old and short determinant arms. -/
theorem twoSchedule_aperture_incidence_limit
    (par aperture : PhysicalFeedbackParameters n stage)
    (geometryCount invoice : ℝ≥0) (reserve : ℝ≥0) (rp : 0 < reserve) :
    let growth := (n : ℝ) * (aperture.β + 2*par.β)
    let power := 4*growth+par.β
    ∃ entry : Pos, (entry : ℝ) ≤ 1 ∧
    ∀ h : ℝ, 0 < h → h ≤ (entry : ℝ) →
    ∀ (m : ℕ) (pair : ℝ≥0),
      (m : ℝ) ≤ (geometryCount : ℝ)*h^(-growth) →
      (pair : ℝ) ≤ (invoice : ℝ)*h^power →
      Real.exp 1 * ((pair : ℝ)/(reserve : ℝ)^2) *
        ((4*(82*m^4):ℕ)+1:ℝ) < 1 := by
  intro growth power
  let D : ℝ := 4*82*(geometryCount : ℝ)^4+1
  let total : ℝ := Real.exp 1*((invoice : ℝ)/(reserve : ℝ)^2)*D
  have totalNN : 0 ≤ total := by dsimp only [total,D]; positivity
  obtain ⟨positive,small,certificate⟩ := fixedSourceThreshold_spec totalNN
    par.beta_pos (show (0 : ℝ) < 1/2 by norm_num)
  let entry : Pos := ⟨fixedSourceThreshold total par.β (1/2),positive⟩
  have entryUnit : (entry : ℝ) ≤ 1 := by first | exact small | exact small.le
  refine ⟨entry,entryUnit,?_⟩
  intro h hp allowed m pair count fee
  have unit : h ≤ 1 := allowed.trans entryUnit
  have growthNN : 0 ≤ growth := by dsimp only [growth]; positivity
  have large : 1 ≤ h^(-4*growth) := by
    simpa only [Real.rpow_zero] using (Real.rpow_le_rpow_of_exponent_ge hp unit
      (show -4*growth ≤ 0 by linarith only [growthNN]))
  have dependency : ((4*(82*m^4):ℕ)+1:ℝ) ≤ D*h^(-4*growth) := by
    have pow := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) m) count 4
    rw [mul_pow,← Real.rpow_mul_natCast hp.le] at pow
    have four : -growth * (↑(4:ℕ) : ℝ) = -4*growth := by push_cast; ring
    rw [four] at pow
    push_cast
    dsimp only [D]
    nlinarith only [pow,large]
  have first : Real.exp 1 * ((pair : ℝ)/(reserve : ℝ)^2) ≤
      Real.exp 1 * (((invoice : ℝ)*h^power)/(reserve : ℝ)^2) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right fee (sq_nonneg _))
      (Real.exp_pos _).le
  have bound := mul_le_mul first dependency (by positivity : 0 ≤ ((4*(82*m^4):ℕ)+1:ℝ))
    (by positivity : 0 ≤ Real.exp 1 * (((invoice : ℝ)*h^power)/(reserve : ℝ)^2))
  have eq : Real.exp 1 * (((invoice : ℝ)*h^power)/(reserve : ℝ)^2) *
      (D*h^(-4*growth)) = h^par.β*total := by
    have rate : h^power*h^(-4*growth) = h^par.β := by
      rw [← Real.rpow_add hp,show power + -4*growth = par.β by dsimp only [power]; ring]
    unfold total
    rw [←rate]
    ring
  have spend : h^par.β*total ≤ 1/2 := by
    simpa only [one_mul,mul_one,pow_one] using
      certificate h 1 hp allowed one_pos le_rfl 1 le_rfl total totalNN le_rfl
  exact (bound.trans (eq.le.trans spend)).trans_lt (by norm_num)

/-- Early absorption of a fixed cover multiplier on the actual positive
levels. The width is not replaced by a widened clock. -/
theorem twoSchedule_aperture_positive_layer_contact {levels : ℕ}
    (par aperture : PhysicalFeedbackParameters n stage) (pos : 0 < levels)
    (R : ℝ) (nonnegative : 0 ≤ R) :
    ∃ entry : Pos, (entry : ℝ) ≤ 1 ∧
    ∀ h : ℝ, 0 < h → h ≤ (entry : ℝ) → ∀ t : Fin levels,
      bandWidth par levels h (t.val+1) * (R/h^aperture.β) ≤
        2*h^(blockExponent stage/2-aperture.β) := by
  have ep := (step_range par pos).1
  obtain ⟨positive,small,certificate⟩ := fixedSourceThreshold_spec nonnegative ep
    (show (0 : ℝ) < 2 by norm_num)
  let entry : Pos := ⟨fixedSourceThreshold R (stepExponent par levels) 2,positive⟩
  have entryUnit : (entry : ℝ) ≤ 1 := by first | exact small | exact small.le
  refine ⟨entry,entryUnit,?_⟩
  intro h hp allowed t
  have unit : h ≤ 1 := allowed.trans entryUnit
  have price : h^(stepExponent par levels)*R ≤ 2 := by
    simpa only [one_mul,mul_one,pow_one] using
      certificate h 1 hp allowed one_pos le_rfl 1 le_rfl R nonnegative le_rfl
  let E := blockExponent stage
  let p := stepExponent par levels
  have narrow : bandWidth par levels h (t.val+1) ≤ h^(E/2+p) := by
    unfold bandWidth
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    apply Real.rpow_le_rpow_of_exponent_ge hp unit
    have one : (1 : ℝ) ≤ (↑(t.val+1) : ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le _))
    dsimp only [E,p] at *
    nlinarith only [mul_le_mul_of_nonneg_left one ep.le]
  have np := Real.rpow_nonneg hp.le aperture.β
  calc
    bandWidth par levels h (t.val+1)*(R/h^aperture.β)
        ≤ h^(E/2+p)*(R/h^aperture.β) :=
      mul_le_mul_of_nonneg_right narrow (div_nonneg nonnegative np)
    _ = (h^p*R)*h^(E/2-aperture.β) := by
      rw [Real.rpow_add hp,Real.rpow_sub hp]
      ring
    _ ≤ 2*h^(E/2-aperture.β) :=
      mul_le_mul_of_nonneg_right price (Real.rpow_nonneg hp.le _)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 5000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 4400000 in
/-- Use the *actual* positive rule at each (level, room, sheet, lattice
point). Each column witnesses one LLL coordinate, never a new independent
copy of a marked angle. The incoming cells are those of the original
product body, before weighting. Remove the ordinary forbidden sets first.
Position fields and the late right response may depend on the resulting
rules. The right load has to justify its own cover, count and clocks.
Old schedules stay fixed; a separate short family uses the lower clock only
for words with surviving short support. The two-column common-shift determinant estimate is still an input on
these exact laws; an estimate on a radial extension is not enough. The second-grade
carrier uses the same installed left cover at a true common point and does not read
the future right response. -/
theorem twoSchedule_signed_room_carriers_at_aperture
    [MeasurableSpace Cov] [BorelSpace Cov]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Basis (Fin n) ℝ Cov) (basis : Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas L n M) (win : MixedPriceGeometry atlas)
    (carried : ∀ i, tsupport (atlas.part i) ⊆ win.window i)
    (collar : MaterialPhaseCollar atlas win.window)
    (posL : 0 < levelsL) (posR : 0 < levelsR) (m₀ : ℕ)
    {A ε fee value graph row inverse α feeG : ℝ}
    (big : 1 ≤ A) (ep : 0 < ε) (fnn : 0 ≤ fee) (vn : 0 ≤ value)
    (hg : 1 ≤ graph) (rn : 0 ≤ row) (up : 0 ≤ inverse) (ap : 0 < α) :
    let depth := nativeGridFeedbackDepth n stage
    let Jmax := quarticFeedbackOrder m₀ depth
    ∃ request : MixedInverseRates, ∃ quote : MaterialGridKernelCosts,
    MaterialGridKernelCosts.rates basis request = request ∧
    ∃ det : ℝ, 1 ≤ det ∧
    ∀ (rates : MixedInverseRates) (kernel : MaterialGridKernelCosts),
    request.PaidBy rates → quote.angles ≤ kernel.angles →
    quote.rowSlope ≤ kernel.rowSlope → quote.hessian ≤ kernel.hessian →
    let rawRates : Fin 3 → MixedInverseRates := fun _ => rates
    let kernels : Fin 3 → MaterialGridKernelCosts := fun _ => kernel
    ∀ (par aperture : PhysicalFeedbackParameters n stage),
    par.β ≤ aperture.β → aperture.detLoss = par.detLoss →
    ∀ (bound : ℝ), 0 ≤ bound →
    ∀ (qL capL qR capR qW capW : ℕ) (gain : ℝ) (gainPos : 0 < gain) (reserve : ℝ≥0), 0 < reserve →
    ∀ (geometryCount invoice : ℝ≥0),
    ∃ limit : Pos,
    ∀ base : MixedPhysicalSite Reg L n M, base.atlas = atlas → base.window = win.window →
    base.amplitude ≤ (limit : ℝ) →
    (∀ (i j : L) (p y : M),
      p ∈ base.window j → p ∈ base.window i → y ∈ (base.chart i).source →
      (base.scale : ℝ) * dist (base.chart i y) (base.chart i p) ≤ ε →
      y ∈ (base.chart j).source ∧
        dist (base.chart j y) (base.chart j p) ≤ A * dist (base.chart i y) (base.chart i p)) →
    let h := base.amplitude
    let e := blockExponent stage
    let halo := ((A + 1) * 2) * h ^ (e / 2 - aperture.β)
    let ref := h ^ (e + 2 * par.β)
    ∀ u : Pos, (u : ℝ) = 33 * h ^ (e / 2 - e / 640) / 128 →
    ∀ {StationL : Fin levelsL → Type*} {StationR : Fin levelsR → Type*}
      [∀ t, Fintype (StationL t)] [∀ t, Fintype (StationR t)] {StationW : Type*} [Fintype StationW],
    let Addr := ((Σ t, StationL t) ⊕ (Σ t, StationR t)) ⊕ StationW
    let degree : Addr → ℕ := Sum.elim (Sum.elim (fun _ => qL) (fun _ => qR)) (fun _ => qW)
    let cap : Addr → ℕ := Sum.elim (Sum.elim (fun _ => capL) (fun _ => capR)) (fun _ => capW)
    ∀ (size : ∀ i, Fin (cap i + 1)),
    let slots := fun i => (size i).val
    let BankL := fun t => Σ i : StationL t, Fin (slots (.inl (.inl ⟨t,i⟩)))
    let BankR := fun t => Σ i : StationR t, Fin (slots (.inl (.inr ⟨t,i⟩)))
    let Key := (Σ t, BankL t) ⊕ (Σ t, BankR t)
    let Extra := Σ i : StationW, Fin (slots (.inr i))
    let Full := Key ⊕ Extra
    let ticket : Full → Σ i, Fin (slots i) := Sum.elim (Sum.elim
      (fun a => ⟨.inl (.inl ⟨a.1,a.2.1⟩),a.2.2⟩) (fun a => ⟨.inl (.inr ⟨a.1,a.2.1⟩),a.2.2⟩))
      (fun b => ⟨.inr b.1,b.2⟩)
    let width := twoScaleKeyWidth par h (BankL := BankL) (BankR := BankR)
    ∀ (V : Addr → Type*) [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
      [∀ i, FiniteDimensional ℝ (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, BorelSpace (V i)]
      (body : ∀ i, Set (V i)) (law : ∀ i, Measure (body i)) [∀ i, IsFiniteMeasure (law i)]
      (cells : ∀ i, Fin (slots i) → Set (body i)),
    (∀ i l, MeasurableSet (cells i l) ∧ 2 * (reserve : ℝ) ≤ (law i).real (cells i l)) →
    (∀ i, JointMomentCells (body i) (law i) (degree i) (slots i) (cells i)) →
    let Rule := fun i => PositiveMomentRule (samplingProbability (law i))
      (polynomialMoments (polynomialMomentExponent (σ := Axes (V i)) (degree i))
        (coords (body i))) (slots i)
    let Θ := fun a : Full => ↥(body (ticket a).1)
    let μ := fun a : Full => law (ticket a).1
    ∀ (owner₀ : Full → L) (center₀ point₀ : Full → X) (active₀ : Full → Set X)
      (pencil₀ : Full → Cov → Matrix (Fin n) (Fin n) ℝ),
    (∀ a, Continuous (fun ξ => (pencil₀ a ξ).det)) →
    ∀ (ordBad : ∀ a, Set (Θ a))
      (drawField : ∀ a : Full, Θ a → X → Cov),
    let zone := historyVisibleZone base.chart owner₀ point₀ active₀ halo
    let chart₀ := fun a => base.chart (owner₀ a)
    let frozenOf := fun a b (θ : Θ b) =>
      let cross := ((chart₀ b) : M → X) ∘ ((chart₀ a).symm : X → M)
      (drawField b θ (cross (point₀ a))).comp (fderiv ℝ cross (point₀ a))
    (∀ a b, Measurable (frozenOf a b)) →
    (∀ a, closedBall (center₀ a) (8 * (u : ℝ)) ⊆ active₀ a) →
    (∀ a, closedBall (center₀ a) (8 * (u : ℝ)) ⊆
      (chart₀ a).target ∩ (chart₀ a).symm ⁻¹' base.window (owner₀ a)) →
    ∀ (m : ℕ) (pair : ℝ≥0),
    (∀ a, (zone a).card ≤ m) →
    (∀ a, (μ a).real (ordBad a) ≤ reserve) →
    let slope := e/8192
    let fast := h^(e + 2*slope)
    let tol := gain*h^(par.η+4*slope)
    let wave : Full → ℝ := Sum.elim (fun b => (width b)^2) (fun _ => fast)
    let atTime : Full → ℝ := Sum.elim (fun _ => ref) (fun _ => fast)
    let atFloor : Full → ℝ := Sum.elim (fun _ => h^par.detLoss) (fun _ => tol)
    let tagged := fun w : Full →₀ ℤ => ∃ k : Extra, Sum.inr k ∈ w.support
    let fresh := fun a : Full => ∃ k : Extra, a = Sum.inr k
    (∀ a b : Key, Sum.inl a ∈ zone (.inl a) → Sum.inl b ∈ zone (.inl a) →
      a ≠ b → ref ≤ (width a)^2 → (width a)^2 ≤ h^e →
      ref ≤ (width b)^2 → (width b)^2 ≤ h^e →
      ∀ u v : ℤ, u ≠ 0 → v ≠ 0 → ∀ shift : Cov,
        ((μ (.inl a)).prod (μ (.inl b))).real {x : Θ (.inl a) × Θ (.inl b) |
          |(pencil₀ (.inl a) (shift +
             ((u:ℝ)*(ref/(width a)^2)) • frozenOf (.inl a) (.inl a) x.1 +
             ((v:ℝ)*(ref/(width b)^2)) • frozenOf (.inl a) (.inl b) x.2)).det| ≤
            h^par.detLoss} ≤ pair) →
    (∀ k : Extra, ∀ b : Full, Sum.inr k ∈ zone (.inr k) → b ∈ zone (.inr k) →
      Sum.inr k ≠ b → ∀ c₁ c₂ : ℝ, 1 ≤ |c₁| → h^(2*slope) ≤ |c₂| → ∀ shift : Cov,
        ((μ (.inr k)).prod (μ b)).real {x : Θ (.inr k) × Θ b |
          |(pencil₀ (.inr k) (shift + c₁ • frozenOf (.inr k) (.inr k) x.1 +
            c₂ • frozenOf (.inr k) b x.2)).det| ≤ tol} ≤ pair) →
    (m : ℝ) ≤ (geometryCount : ℝ)*h^(-((n:ℝ)*(aperture.β+2*par.β))) →
    (pair : ℝ) ≤ (invoice : ℝ)*h^(4*((n:ℝ)*(aperture.β+2*par.β))+par.β) →
    ∃ pick : ∀ a : Full, Θ a, ∃ packet : ∀ i, Rule i,
      (∀ i, slots i ≤ cap i ∧
        (∑ j, (law i).real univ * (packet i).weight j) = (law i).real univ ∧
        ∀ j, (packet i).node j ∈ cells i j) ∧
      (∀ a, (packet (ticket a).1).node (ticket a).2 = pick a ∧ pick a ∉ ordBad a) ∧
      (∀ w : Key →₀ ℤ, 2 ≤ w.support.card →
        (∑ i ∈ w.support, |(w i:ℝ)|) ≤ 4 →
        (∀ a ∈ w.support, ∀ b ∈ w.support, Sum.inl b ∈ zone (Sum.inl a)) →
        ∃ a ∈ w.support, h^par.detLoss <
          |(pencil₀ (.inl a) (∑ b ∈ w.support, ((w b:ℝ)*(ref / (width b)^2)) •
            frozenOf (.inl a) (.inl b)
              ((packet (ticket (.inl b)).1).node (ticket (.inl b)).2))).det|) ∧
      (∀ w : Full →₀ ℤ, tagged w → 2 ≤ w.support.card →
        (∑ i ∈ w.support, |(w i:ℝ)|) ≤ 4 →
        (∀ a ∈ w.support, ∀ b ∈ w.support, b ∈ zone a) →
        (∑ b ∈ w.support, |(w b:ℝ) * (fast / wave b)|) ≤ 4 ∧
        ∃ k : Extra, Sum.inr k ∈ w.support ∧ tol <
          |(pencil₀ (.inr k) (∑ b ∈ w.support, ((w b:ℝ) * (fast / wave b)) •
            frozenOf (.inr k) b ((packet (ticket b).1).node (ticket b).2))).det|) ∧
      let owner := fun b : Key => owner₀ (.inl b)
      let center := fun b : Key => center₀ (.inl b)
      let point := fun b : Key => point₀ (.inl b)
      let active := fun b : Key => active₀ (.inl b)
      let pencil := fun b : Key => pencil₀ (.inl b)
      let chart := fun b : Key => chart₀ (.inl b)
      let draw := fun b : Key => drawField (.inl b) (pick (.inl b))
      ∀ (familyL : Fin levelsL → PhysicalBand n M)
        (sL : Fin levelsL → ℝ) (countR : Fin levelsR → ℕ)
        (slotL : ∀ t, Fin (familyL t).count ↪ BankL t)
        (slotR : ∀ t, Fin (countR t) ↪ BankR t),
      (∀ t j, (familyL t).wavelength j = (bandWidth par levelsL h (t.val + 1)) ^ 2) →
      let familyR : Fin levelsR → PhysicalBand n M := fun t =>
        { count := countR t
          primary := {
            realPosition := fun _ _ => 0
            imagPosition := fun _ _ => 0
            realSmooth := fun _ => contMDiff_const
            imagSmooth := fun _ => contMDiff_const }
          wavelength := fun _ => (bandWidth par levelsR h (t.val + 1)) ^ 2
          normals := 0
          field := Fin.elim0 }
      let idx := twoScaleRetainedIndex familyL familyR slotL slotR
      let U := PhysicalBand.total familyL sL
      let srcL := fun j => owner (idx (Sum.inl j))
      let srcR := fun j => owner (idx (Sum.inr j))
      let letterL := fun j => draw (idx (Sum.inl j)) (point (idx (Sum.inl j)))
      let letterR := fun j => draw (idx (Sum.inr j)) (point (idx (Sum.inr j)))
      let offsetL := fun j => -(letterL j (point (idx (Sum.inl j))))
      let offsetR := fun j => -(letterR j (point (idx (Sum.inr j))))
      let φ := twoScalePad
        (fun j => (collar.affine base.center base.scale (srcL j) (letterL j) (offsetL j)).phase)
        (fun j => (collar.affine base.center base.scale (srcR j) (letterR j) (offsetR j)).phase) 0
      let tune := twoScalePad (PhysicalBand.wave familyL) (PhysicalBand.wave familyR) 1
      let site := base.withMaterialPhases φ tune
      ∀ (coverU : MixedPrimaryCover site U),
      (∀ j, let a := idx (Sum.inl j)
        point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
        (∀ x ∈ (site.chart (coverU.source j)).symm '' coverU.body j,
          x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (bound / h ^ aperture.β)) ∧
        ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
          ‖letterL j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p) →
      (∀ j, let a := idx (Sum.inr j)
        point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
        ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
          ‖letterR j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p) →
      ∀ {order Q : ℕ}, Jmax ≤ order → Jmax ≤ Q →
      ∀ (N : ∀ a, NormalMeanChart S k base.reference (chart a) base.σ)
        (metric : S ≃L[ℝ] StrongDual ℝ S) (domain : Key → Set X),
      (∀ a, (N a).stress = tensor ∧
        PurchasedNormalRowBounds (N a) metric order (domain a) (128 * (u : ℝ)) row inverse ∧
        closedBall (center a) (8 * (u : ℝ)) ⊆ domain a ∧ domain a ⊆ (N a).domain) →
      (∀ a : Key,
        ∃ old : ((N a).row (point a)).ker ≃ₗᵢ[ℝ] X, ∀ ξ : Cov,
          |(pencil a ξ).det| ≤ graph * |(materialGridCenterMatrix tensor dual basis
            ((N a).row (point a)) old ξ).det|) →
      (∀ o : L, let G := site.G ∘ ((site.chart o).symm : X → M)
        (∀ z ∈ site.obs o, ∀ w : X, α ^ 2 * ‖w‖ ^ 2 ≤ ‖fderiv ℝ G z w‖ ^ 2) ∧
        (∀ j ≤ Q, ∀ z ∈ site.obs o, (Real.sqrt ref) ^ j * ‖iteratedFDeriv ℝ (j + 1) G z‖ ≤ feeG)) →
      ∀ (origins : L → X) (mesh : Pos), (mesh : ℝ) ≤ h ^ (e / 2 - aperture.β) →
      ∀ (o : L) (cell : Fin n → ℤ),
      let z := nativeGridCenter (origins o) mesh cell
      let ball₀ := closedBall z (materialGridRadius n mesh)
      let mask := physicalGridSourceBody site.atlas site.center site.scale origins mesh o cell
      let winCell := nativeGridPaletteWindow site origins mesh o cell
      let palU := fourierCellPrimaryPalette site U coverU o winCell
      ball₀ ⊆ site.obs o →
      ((∀ l ∈ selectedReturnWordSet palU 2 mask (site.forcing U U U 0 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 0) (kernels 0)
          (quarticFeedbackSourceOrder m₀ depth 0) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) ∧
      (∀ Y : MixedPhysicalWeight Reg n M, site.uses Y (site.forcing U U U 0) →
       ∀ l ∈ selectedReturnWordSet palU 3 mask (site.forcing U Y U 1 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 1) (kernels 1)
          (quarticFeedbackSourceOrder m₀ depth 1) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det)))) ∧
      (∀ (i : Fin 3) (V Z : MixedPhysicalWeight Reg n M),
        (1 ≤ i.val → SignedLeftSupport site coverU V 2) →
        (2 ≤ i.val → SignedLeftSupport site coverU Z 3) →
        ∀ l ∈ selectedReturnWordSet palU (i.val + 2) mask (site.forcing U V Z i o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates i) (kernels i)
          (quarticFeedbackSourceOrder m₀ depth i) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) ∧
      ∀ (sR : Fin levelsR → ℝ)
        (response : Fin levelsR → PhysicalBand n M)
        (same : ∀ t, (response t).count = (familyR t).count),
      (∀ t j, (response t).wavelength j = (bandWidth par levelsR h (t.val + 1)) ^ 2) →
      let loaded := fun t => scheduledReload (familyR t) (response t) (same t)
      let installedIndex := twoScaleRetainedIndex familyL loaded slotL slotR
      let fromKey := fun a => (collar.affine base.center base.scale (owner a)
        (draw a (point a)) (-(draw a (point a) (point a)))).phase
      loaded = response ∧
      PhysicalBand.read loaded = PhysicalBand.read familyR ∧
      historyRetainedIndex loaded slotR = historyRetainedIndex familyR slotR ∧
      installedIndex = idx ∧
      (∀ j, let a := installedIndex j
        (packet (ticket (.inl a)).1).node (ticket (.inl a)).2 = pick (.inl (idx j))) ∧
      (twoScalePad (fun j => fromKey (installedIndex (Sum.inl j)))
        (fun j => fromKey (installedIndex (Sum.inr j))) 0 = φ) ∧
      (twoScalePad (PhysicalBand.wave familyL) (PhysicalBand.wave loaded) 1 = tune) ∧
      let P₀ := relabelToRight (PhysicalBand.total loaded sR)
      ∀ (coverP : MixedPrimaryCover site P₀),
      (∀ j, let a := idx (Sum.inr j)
        ∀ x ∈ (site.chart (coverP.source j)).symm '' coverP.body j,
          x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ width a * (bound / h ^ aperture.β)) →
      let palP := fourierCellPrimaryPalette site P₀ coverP o winCell
      ∀ c : ℝ, let P := scaleMixedWeight P₀ c
      (∀ l ∈ selectedReturnWordSet (palU ∪ palP) 3 mask (site.forcing U P U 1 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 1) (kernels 1)
          (quarticFeedbackSourceOrder m₀ depth 1) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) ∧
      (∀ Y Z R : MixedPhysicalWeight Reg n M,
        site.uses Y (site.forcing U U U 0) →
        site.uses Z (site.forcing U Y U 1) →
        site.uses R (site.forcing U P U 1) →
        ∀ l ∈ selectedReturnWordSet (palU ∪ palP) 4 mask
          (site.forcing U (appendMixedWeight Y P) (appendMixedWeight Z R) 2 o),
        2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := k) site tensor dual basis (rawRates 2) (kernels 2)
          (quarticFeedbackSourceOrder m₀ depth 2) o l z
          (materialGridRadius n mesh) (e + 2 * par.β) (materialCenterReserve h par.detLoss det))) := by
  intro depth Jmax
  have hJp : 1 ≤ Jmax := by
    unfold Jmax quarticFeedbackOrder
    omega
  obtain ⟨request, quote, stable, det, one, build⟩ :=
    twoScale_visible_carrier_paid_at_aperture (k := k) (stage := stage) (feeG := feeG)
      (levelsL := levelsL) (levelsR := levelsR)
      tensor dual basis atlas win carried collar posL posR Jmax hJp
      big ep fnn vn hg rn up ap
  refine ⟨request,quote,stable,det,one,?_⟩
  intro rates kernel upgraded angles rowsPaid hessian rawRates kernels par aperture pitch sameFloor bound boundNN qL capL qR capR qW capW gain gainPos reserve rp geometryCount invoice
  obtain ⟨limit, hRealize⟩ := build rates kernel upgraded angles rowsPaid hessian par aperture pitch sameFloor
  obtain ⟨leftLimit,_,leftFlight⟩ := twoSchedule_aperture_positive_layer_contact par aperture posL bound boundNN
  obtain ⟨rightLimit,_,rightFlight⟩ := twoSchedule_aperture_positive_layer_contact par aperture posR bound boundNN
  obtain ⟨lllLimit,_,invoicePaid⟩ := twoSchedule_aperture_incidence_limit par aperture geometryCount invoice reserve rp
  refine ⟨⟨min (lllLimit : ℝ) (min (limit : ℝ) (min (leftLimit : ℝ) (rightLimit : ℝ))),
    lt_min lllLimit.property (lt_min limit.property (lt_min leftLimit.property rightLimit.property))⟩, ?_⟩
  intro base hAtlas hWin hAmp hComp h e halo ref u hU
    StationL StationR _ _ StationW _ Addr degree cap size slots BankL BankR Key Extra Full ticket width
    V _ _ _ _ _ body law lawFinite cells openCost exactness Rule Θ μ
    owner₀ center₀ point₀ active₀ pencil₀ hPencilCont ordBad drawField zone chart₀ frozenOf
    hFrozenMeas hRoom hFits m pair hZone hOrd slope fast tol wave atTime atFloor tagged fresh oldPair shortPair mCount pairFee
  have lllEntry : h ≤ (lllLimit : ℝ) := hAmp.trans (min_le_left _ _)
  have hLLL := invoicePaid h base.positive lllEntry m pair mCount pairFee
  have hGeometricEntry : h ≤ min (limit : ℝ) (min (leftLimit : ℝ) (rightLimit : ℝ)) :=
    hAmp.trans (min_le_right _ _)
  let cell := fun a : Full => cells (ticket a).1 (ticket a).2
  letI (a : Full) : IsFiniteMeasure (μ a) := lawFinite (ticket a).1
  let W := fun a : Full => cell a \ toMeasurable (μ a) (ordBad a)
  have clippedMeas (a : Full) : MeasurableSet (W a) :=
    (openCost (ticket a).1 (ticket a).2).1.diff
      (measurableSet_toMeasurable _ _)
  have floor (a : Full) : (reserve:ℝ≥0∞) ≤ μ a (W a) := by
    let B := toMeasurable (μ a) (ordBad a)
    have sub : cell a ⊆ W a ∪ B := by
      intro z hz
      by_cases hit : z ∈ B
      · exact Or.inr hit
      · exact Or.inl ⟨hz,hit⟩
    have bound : μ a (cell a) ≤ μ a (W a) + μ a (ordBad a) := by
      have p := (measure_mono (μ := μ a) sub).trans (measure_union_le _ _)
      dsimp only [B] at p
      rwa [measure_toMeasurable (μ := μ a) (ordBad a)] at p
    have total := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩) bound
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at total
    have lower : 2 * (reserve : ℝ) ≤ (μ a (cell a)).toReal :=
      (openCost (ticket a).1 (ticket a).2).2
    have high : (μ a (ordBad a)).toReal ≤ (reserve : ℝ) := hOrd a
    have low : (reserve : ℝ≥0∞).toReal ≤ (μ a (W a)).toReal := by
      rw [ENNReal.coe_toReal]
      linarith only [total,lower,high]
    simpa only [ENNReal.ofReal_toReal ENNReal.coe_ne_top,
      ENNReal.ofReal_toReal (measure_ne_top (μ a) (W a))] using ENNReal.ofReal_le_ofReal low
  obtain ⟨oldScale,shortScale⟩ := short_schedule_coefficients par BankL BankR Extra
    posL posR base.positive base.small
  have hPair : ∀ (s : Fin 4 → Fin 3) (letters : Fin 4 → Full),
      (some s, letters) ∈ twoScaleClusterTests zone →
      let w := twoScaleOccWord s letters
      let c := fun a i => (w i:ℝ) * (atTime a / wave i)
      ∃ a ∈ w.support, (tagged w → fresh a) ∧ ∃ b ∈ w.support, a ≠ b ∧ ∀ shift : Cov,
        ((μ a).prod (μ b)).real {x : Θ a × Θ b |
          |(pencil₀ a (shift + c a a • frozenOf a a x.1 + c a b • frozenOf a b x.2)).det| ≤
            atFloor a} ≤ pair := by
    intro sign labels legal w c
    have many : 2 ≤ w.support.card := (Finset.mem_filter.mp legal).2.2
    have occurs (p : Full) (hp : p ∈ w.support) : ∃ i, labels i = p := by
      by_contra! miss
      apply Finsupp.mem_support_iff.mp hp
      simp only [w,twoScaleOccWord,Finsupp.finsetSum_apply,Finsupp.single_apply]
      exact Finset.sum_eq_zero fun i _ => if_neg (miss i)
    have nearBoth (p : Full) (hp : p ∈ w.support) (q : Full) (hq : q ∈ w.support) :
        q ∈ zone p := by
      obtain ⟨i,rfl⟩ := occurs p hp
      obtain ⟨j,rfl⟩ := occurs q hq
      exact (Finset.mem_filter.mp legal).2.1 i j
    obtain ⟨a,ha,b,hb,diff⟩ := Finset.one_lt_card.mp many
    by_cases short : tagged w
    · obtain ⟨j,hj⟩ := short
      obtain ⟨k,hk,ne⟩ : ∃ k ∈ w.support, Sum.inr j ≠ k := by
        by_cases eq : Sum.inr j = a
        · exact ⟨b,hb,fun same => diff (eq.symm.trans same)⟩
        · exact ⟨a,ha,eq⟩
      obtain ⟨_,bound,unit⟩ := shortScale w (twoScaleOccWord_mass sign labels)
      exact ⟨.inr j,hj,fun _ => ⟨j,rfl⟩,k,hk,ne,
        shortPair j k (nearBoth _ hj _ hj) (nearBoth _ hj _ hk) ne
          (c (.inr j) (.inr j)) (c (.inr j) k) (unit j hj) (bound k hk)⟩
    · have left (p : Full) (hp : p ∈ w.support) : ∃ k : Key, p = Sum.inl k := by
        cases p with
        | inl k => exact ⟨k,rfl⟩
        | inr k => exact False.elim (short ⟨k,hp⟩)
      obtain ⟨i,rfl⟩ := left a ha
      obtain ⟨j,rfl⟩ := left b hb
      have dis : i ≠ j := fun eq => diff (congrArg Sum.inl eq)
      exact ⟨.inl i,ha,fun h₀ => False.elim (short h₀),.inl j,hb,diff,
        oldPair i j (nearBoth _ ha _ ha) (nearBoth _ ha _ hb) dis
          (oldScale i).1 (oldScale i).2 (oldScale j).1 (oldScale j).2
          (w (.inl i)) (w (.inl j)) (Finsupp.mem_support_iff.mp ha)
            (Finsupp.mem_support_iff.mp hb)⟩
  let olderZone := historyVisibleZone base.chart
    (fun a : Key => owner₀ (.inl a)) (fun a : Key => point₀ (.inl a))
    (fun a : Key => active₀ (.inl a)) halo
  have included : ∀ a b, b ∈ olderZone a → Sum.inl b ∈ zone (Sum.inl a) := by
    intro a b hit
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hit).2⟩
  obtain ⟨x,detTests,shortTests⟩ := twoSchedule_joint_with_short (Old:=Key) (Fresh:=Extra)
    Θ μ W clippedMeas reserve rp floor pencil₀ hPencilCont frozenOf hFrozenMeas
    par h slope gain (fun a => (width a)^2) olderZone zone included m hZone pair hLLL hPair
  let pick : ∀ a : Full, Θ a := fun a => (x a).val
  let node : ∀ i, Fin (slots i) → body i := fun i => by
    rcases i with ((⟨t,d⟩|⟨t,d⟩)|b)
    · exact fun l => pick (.inl (.inl ⟨t,d,l⟩))
    · exact fun l => pick (.inl (.inr ⟨t,d,l⟩))
    · exact fun l => pick (.inr ⟨b,l⟩)
  have hit : ∀ i, ∀ l, node i l ∈ cells i l := by
    rintro ((⟨t,d⟩|⟨t,d⟩)|b) l
    · exact (x (.inl (.inl ⟨t,d,l⟩))).property.1
    · exact (x (.inl (.inr ⟨t,d,l⟩))).property.1
    · exact (x (.inr ⟨b,l⟩)).property.1
  have existsRule (i : Addr) : ∃ P : Rule i, P.node = node i ∧
      (∑ j, (law i).real univ * P.weight j) = (law i).real univ := by
    obtain ⟨P,eq,_,mass,_⟩ := exactness i (node i) (hit i)
    exact ⟨P,eq,mass⟩
  choose packet sameNode mass using existsRule
  have aligned (a : Full) : (packet (ticket a).1).node (ticket a).2 = pick a := by
    rw [sameNode]
    rcases a with ((⟨t,d,l⟩|⟨t,d,l⟩)|⟨b,l⟩) <;> rfl
  refine ⟨pick,packet,fun i => ⟨Nat.le_of_lt_succ (size i).isLt,mass i,
    fun j => by rw [sameNode i]; exact hit i j⟩,
    fun a => ⟨aligned a, fun ha => (x a).property.2 (subset_toMeasurable _ _ ha)⟩,?_,?_,?_⟩
  · intro w many sizeW visible
    have seen : ∀ a ∈ w.support, ∀ b ∈ w.support, b ∈ olderZone a := by
      intro a ha b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (visible a ha b hb)).2⟩
    obtain ⟨a,ha,good⟩ := detTests w many sizeW seen
    refine ⟨a,ha,?_⟩
    have same : (∑ b ∈ w.support, ((w b:ℝ)*(ref / (width b)^2)) •
        frozenOf (.inl a) (.inl b) ((packet (ticket (.inl b)).1).node (ticket (.inl b)).2)) =
        ∑ b ∈ w.support, ((w b:ℝ)*(ref / (width b)^2)) •
          frozenOf (.inl a) (.inl b) (pick (.inl b)) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [aligned (.inl b)]
    rw [same]
    exact good
  · intro w taggedW countW massW visibleW
    obtain ⟨k,hk,proof⟩ := shortTests w taggedW countW massW visibleW
    refine ⟨(shortScale w massW).1,k,hk,?_⟩
    have same : (∑ b ∈ w.support, ((w b:ℝ) * (fast / wave b)) •
        frozenOf (.inr k) b ((packet (ticket b).1).node (ticket b).2)) =
        ∑ b ∈ w.support, ((w b:ℝ) * (fast / wave b)) •
          frozenOf (.inr k) b (pick b) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [aligned b]
    rw [same]
    exact proof
  intro owner center point active pencil chart draw familyL sL countR slotL slotR hSchedL familyR
    idx U srcL srcR letterL letterR offsetL offsetR φ tune site coverU heldL preR
    order Q high hj N metric domain bought frames mapPrice
    origins mesh wide o cell₀ z ball₀ mask winCell palU seen
  have hCore : base.amplitude ≤ (limit : ℝ) := hGeometricEntry.trans (min_le_left _ _)
  have hLeftScale := leftFlight h base.positive
    (hGeometricEntry.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hRightScale := rightFlight h base.positive
    (hGeometricEntry.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have heldWideL (j : Fin U.weight.count) :
      let a := idx (Sum.inl j)
      point a ∈ (chart a).target ∧ point a ∈ closedBall (center a) (4 * (u : ℝ)) ∧
      (∀ x ∈ (site.chart (coverU.source j)).symm '' coverU.body j,
        x ∈ site.window (owner a) ∧ ‖chart a x - point a‖ ≤ 2*h^(e/2-aperture.β)) ∧
      ∀ p ∈ closedBall (center a) (8 * (u : ℝ)), ‖draw a p‖ ≤ value ∧
        ‖letterL j - draw a p‖ ≤ (fee / (u : ℝ)) * dist (point a) p := by
    intro a
    obtain ⟨target,hit,support,price⟩ := heldL j
    refine ⟨target,hit,?_,price⟩
    intro x hx
    have paid := support x hx
    exact ⟨paid.1,paid.2.trans (hLeftScale (historyRetainedIndex familyL slotL j).1)⟩
  have hSchedR : ∀ t j, (familyR t).wavelength j =
      (bandWidth par levelsR h (t.val + 1))^2 := fun _ _ => rfl
  have hMaskIn : mask ⊆ (site.chart o).target :=
    (nativeGridPaletteWindow_spec site origins mesh o cell₀).2.2.trans
      (nativeGridPaletteWindow_spec site origins mesh o cell₀).2.1
  -- Before either cubic field is available, only the right-hand
  -- addresses and phase clocks have been reserved. Both right positions
  -- vanish, so the support witness in stages 0 and 1 must be on the left.
  constructor
  · let zeroMass : Fin levelsR → ℝ := fun _ => 0
    let emptyR := relabelToRight (PhysicalBand.total familyR zeroMass)
    have vanished (j : Fin emptyR.weight.count) :
        emptyR.weight.realField j = 0 ∧ emptyR.weight.imagField j = 0 := by
      have pos := PhysicalBand.positions familyR zeroMass (fun _ => le_rfl)
      have er := congrArg (fun T : GlobalSamplingPrimary (Fin (Fintype.card (PhysicalBand.Label familyR))) n M => T.realPosition j) pos
      have ei := congrArg (fun T : GlobalSamplingPrimary (Fin (Fintype.card (PhysicalBand.Label familyR))) n M => T.imagPosition j) pos
      constructor
      · exact er.trans (by simp [GlobalSamplingPrimary.reweight,PhysicalBand.mass,zeroMass])
      · exact ei.trans (by simp [GlobalSamplingPrimary.reweight,PhysicalBand.mass,zeroMass])
    let vacant : MixedPrimaryCover site emptyR :=
      { source := srcR
        body := fun _ => ∅
        primary := fun a => Sum.inr a.val
        closed := fun _ => by simp
        realBody := fun j => by rw [(vanished j).1]; simp [tsupport]
        imagBody := fun j => by rw [(vanished j).2]; simp [tsupport]
        label := fun _ => Or.inl rfl
        countRate := 0
        loss := 0
        count := fun b y _ => by simp [activeIntegerPacketModes] }
    have early := hRealize base hAtlas hWin hCore hComp u hU
      familyL familyR sL zeroMass slotL slotR owner center point active pencil
      draw (fun a => hRoom (.inl a)) (fun a => hFits (.inl a)) hSchedL hSchedR detTests coverU vacant heldWideL
      (fun j => ⟨(preR j).1,(preR j).2.1,
        fun _ hx => False.elim (by obtain ⟨_,hy,_⟩ := hx; exact hy),(preR j).2.2⟩)
      high hj N metric domain bought frames mapPrice origins mesh wide o cell₀ seen
    refine ⟨(scheduled_common_sources (k := k) site U emptyR coverU vacant o palU ∅ mask
      hMaskIn tensor dual basis rates kernel m₀ depth z (materialGridRadius n mesh)
      (e + 2 * par.β) (materialCenterReserve h par.detLoss det) early).1, ?_⟩
    intro i V Z hV hZ l selected many
    have mass : (∑ a ∈ l.support, |(l a : ℝ)|) ≤ 4 :=
      (selectedReturnWordSet_spec selected).2.2.1.trans
        (by exact_mod_cast (show i.val + 2 ≤ 4 by omega))
    obtain ⟨y, hy, touch⟩ := signed_selected_left_contact site U V Z coverU i hV hZ o selected
    exact Nonempty.map
      (materialGridCarrierSource_lower_order (quarticFeedbackSourceOrder_le m₀ depth i))
      (early l many mass ⟨y, hy, fun b hb => Or.inl (touch b hb)⟩)
  intro sR response same clock loaded installedIndex fromKey
  have actual : loaded = response := by
    apply funext
    intro t
    exact scheduled_reload_eq (familyR t) (response t) (same t)
      (fun j => (clock t _).trans (hSchedR t j).symm)
  refine ⟨actual, rfl, rfl, rfl, (fun j => aligned (.inl (installedIndex j))), rfl, rfl, ?_⟩
  intro P₀ coverP supported palP
  have mkWord := hRealize base hAtlas hWin hCore hComp u hU
    familyL loaded sL sR slotL slotR owner center point active pencil
    draw (fun a => hRoom (.inl a)) (fun a => hFits (.inl a)) hSchedL hSchedR detTests coverU coverP heldWideL
    (fun j => ⟨(preR j).1,(preR j).2.1,
      (fun x hx => let paid := supported j x hx
        ⟨paid.1,paid.2.trans (hRightScale (historyRetainedIndex familyR slotR j).1)⟩),(preR j).2.2⟩)
    high hj N metric domain bought frames mapPrice origins mesh wide o cell₀ seen
  exact (scheduled_common_sources (k := k) site U P₀ coverU coverP o palU palP mask
      hMaskIn tensor dual basis rates kernel m₀ depth z (materialGridRadius n mesh)
      (e + 2 * par.β) (materialCenterReserve h par.detLoss det) mkWord).2

#print axioms twoSchedule_signed_room_carriers_at_aperture
#print axioms twoSchedule_aperture_incidence_limit

end DirectCarrierDischarge

#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleSampling.twoSchedule_bandWidth_sq_bounds
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleSampling.twoSchedule_band_coefficients
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleSampling.twoSchedule_det_exponent
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleSampling.card_option_fin4_fin3
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleSampling.exists_twoSchedule_quartic_cluster_sampling_entry
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleSampling.history_layer_neighbors_at_origin
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleSampling.twoSchedule_layer_neighbors_sum
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleSampling.twoScaleOccSign
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleSampling.twoScaleOccWord
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleSampling.twoScaleClusterTests
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleSampling.twoSchedule_quartic_joint_avoidance_direct
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleSampling.twoScale_visible_carrier_all_four_stages_of_joint_lll

end CriticalEmbedding.Feedback.Neon2TwoScheduleSampling
