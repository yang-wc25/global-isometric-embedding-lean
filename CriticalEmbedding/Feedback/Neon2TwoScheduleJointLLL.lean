import CriticalEmbedding.Feedback.BandSchedule
import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection

/-!
# Two-Schedule Joint Radial Moment Grid & LLL Selection (`Left ⊕ Right`)

Provides the complete Step 2 cross-tier joint LLL selection bridge connecting
`BandSchedule` + `NativeSmoothedShapeElection` directly to the `tests` determinant
hypothesis of `Neon2TwoScaleCarrierBridge.twoScale_visible_carrier_all_four_stages`:

1. **Two-Schedule Coefficient & Sampling Entry (`TwoScheduleSamplingEntry`)**:
   - `twoSchedule_bandWidth_sq_bounds` and `twoSchedule_band_coefficients`: uniform
     `h ^ (2 * par.β) ≤ |(word a : ℝ) * (ref / wave a)| ≤ 4` for arbitrary `(levelsL, levelsR)`
     sharing ONE `par : PhysicalFeedbackParameters n stage` and common reference
     `ref = h ^ (blockExponent stage + 2 * par.β)`.
   - `exists_twoSchedule_quartic_cluster_sampling_entry` and
     `calibrated_twoSchedule_quartic_cluster_entry`: proves
     `Real.exp 1 * p * ((4 * (82 * (mL + mR) ^ 4) : ℕ) + 1 : ℝ) < 1` under the exact
     same `par` gap condition as single-schedule `exists_quartic_cluster_sampling_entry`!
2. **Joint Radial Moment Grids on `KeyL ⊕ KeyR` (`TwoScheduleRadialGrids`)**:
   - `twoSchedule_joint_radial_moment_grids`, `twoSchedule_registered_radial_moment_subzones`,
     `twoSchedule_registered_visible_radial_moment_grids`, and
     `twoSchedule_visible_pencil_tests_of_joint_draw`: runs ONE joint LLL selection over
     `Key := KeyL ⊕ KeyR` with neighbor count `mL + mR`, producing `(packetL, packetR)` BEFORE
     Stage 0 that simultaneously satisfy ordinary avoidance and every mixed local determinant
     lower bound across Left-Left, Right-Right, and Left-Right words!
3. **End-to-End Two-Schedule Registered Pencil Packet Election (`TwoScheduleChargedPackets`)**:
   - `twoSchedule_registered_moment_word_cost` and `exists_twoSchedule_registered_pencil_packets`:
     wires `OriginalTerminalTemplates.registered_room_pair_cost`,
     `OriginalRadialRoomTrace.ordinary_moment_word_cost`, `finite_radial_sheet_masses`,
     and `twoSchedule_registered_visible_radial_moment_grids` into one pre-Stage-0 joint draw
     on `KeyL ⊕ KeyR` matching `twoScale_visible_carrier_all_four_stages`'s exact `tests` shape!

Intentionally imports ONLY `BandSchedule` and `NativeSmoothedShapeElection` (avoiding both
`AbsoluteEndpointThreshold` and the 8 duplicate `Feedback/` files on `origin/main`).
-/

noncomputable section
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

open Set Function Filter Metric Module Manifold IsManifold Bundle MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open CriticalEmbedding.Convergence CriticalEmbedding.Installation CriticalEmbedding.Feedback
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open scoped BigOperators Classical ContDiff Topology NNReal RealInnerProductSpace

namespace CriticalEmbedding.Feedback.Neon2TwoScheduleJointLLL

local notation "Pos" => {s : ℝ // 0 < s}

/-! ## Section 1: Two-Schedule Band Coefficients & Sampling Entry (`4 * 82 * (mL + mR)^4 + 1`) -/

section TwoScheduleSamplingEntry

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
    {h e B : ℝ} (hp : 0 < h) (h1 : h ≤ 1)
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

/-- Exact cardinality of the local test-shape index `Option (Fin 4 → Fin 3)`. -/
theorem card_option_fin4_fin3 : Fintype.card (Option (Fin 4 → Fin 3)) = 82 := by
  simp

/-- **Two-Schedule Quartic Cluster Sampling Entry**:
Generalizes `exists_quartic_cluster_sampling_entry` from `Fin 2` to TWO independent refinement
schedules `Fin levelsL` and `Fin levelsR` sharing ONE approved `par : PhysicalFeedbackParameters n stage`.
Under the EXACT SAME gap condition
`12 * n * (3 * par.β) < min (par.η - par.β) (c * par.η - 2 * dv * par.β)`,
pays `Real.exp 1 * p * ((4 * (82 * (mL + mR) ^ 4) : ℕ) + 1 : ℝ) < 1` with zero change to `par`! -/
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
    rw [mul_pow, ← power] at lift
    have lift12 := lift.trans (mul_le_mul_of_nonneg_left coarse (pow_nonneg C.property _))
    dsimp only [dep]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left lift12 (show (0 : ℝ) ≤ 4 * 82 by norm_num)]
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
        dsimp only [p, weight]; push_cast; ring
      _ ≤ 1 / 4 := reserve
  apply lt_of_le_of_lt _ (by norm_num : (1 / 4 : ℝ) < 1)
  refine (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le pNN)).trans spend
  simpa only [add_comm] using add_le_add_right neighbor 1

/-- **Calibrated Two-Schedule Quartic Cluster Entry**:
Discharges the gap condition of `exists_twoSchedule_quartic_cluster_sampling_entry` unconditionally
from `original_calibrated_spatial_moment_window`, so the pre-state `par = pricedGridParameters ... start`
automatically pays `h ^ (par.η / 2) < ε₀` AND
`Real.exp 1 * (one / reserve + two / reserve ^ 2) * ((4 * (82 * (mL + mR) ^ 4) : ℕ) + 1 : ℝ) < 1`
for arbitrary `(levelsL, levelsR)`! -/
theorem calibrated_twoSchedule_quartic_cluster_entry {n codim₁ : ℕ}
    {M L JIdx F₁ : Type*} {S : Type}
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [CompactSpace M]
    [Fintype L] [Fintype JIdx] [DecidableEq JIdx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Basis JIdx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (normal : Basis JIdx ℝ F₁)
    (atlas : Convergence.Smoothing.BufferedScalarAtlas L n M)
    (geo : MixedPriceGeometry atlas) (stage grade levelsL levelsR : ℕ)
    (posL : 0 < levelsL) (posR : 0 < levelsR)
    (rates : Fin 3 → MixedInverseRates) (costs : NativeGridSeedCosts)
    (dᵥ : ℕ) (exponent : Pos) (ε₀ : ℝ) (thin : 0 < ε₀)
    (roomCapL sheetsL slotsL roomCapR sheetsR slotsR : ℕ)
    (span ordinary mixed reserve : ℝ≥0) (positive : 0 < reserve) :
    let dim := fun _ : Unit => dᵥ
    let power := fun _ : Unit => exponent
    let start := calibratedSpatialMomentGaussianSeedCosts costs atlas geo stage grade
      1 1 dim power 1 1 1 1
    let par := pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal atlas geo
      stage grade rates start
    (∀ N nodes : ℕ, ∀ mass intensity shape frequency : ℝ≥0,
      let actual := calibratedSpatialMomentGaussianSeedCosts costs atlas geo stage grade
        N nodes dim power mass intensity shape frequency
      pricedGridParameters (κ := ℕ ⊕ ℕ) (q := codim₁) j₀ dual normal atlas geo
        stage grade rates actual = par) ∧
    ∃ entry > 0, entry ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ entry →
      let e := blockExponent stage
      let halo := (span : ℝ) * h ^ (e / 2 - par.β)
      let w := 33 * h ^ (e / 2 - e / 640) / 128
      let stepL := fun t : Fin levelsL => bandWidth par levelsL h (t.val + 1) * h ^ par.β
      let stepR := fun t : Fin levelsR => bandWidth par levelsR h (t.val + 1) * h ^ par.β
      let mL := ⌈∑ t : Fin levelsL, ((roomCapL * sheetsL * slotsL : ℕ) : ℝ) *
        (2 * (halo / stepL t) + 5) ^ n⌉₊
      let mR := ⌈∑ t : Fin levelsR, ((roomCapR * sheetsR * slotsR : ℕ) : ℝ) *
        (2 * (halo / stepR t) + 5) ^ n⌉₊
      let one := (ordinary : ℝ) * h ^ (par.η - par.β)
      let two := (mixed : ℝ) * h ^ ((exponent : ℝ) * par.η - 2 * (dᵥ : ℝ) * par.β)
      h ^ (par.η / 2) < ε₀ ∧ 0 ≤ halo ∧ halo ≤ w ∧ (∀ t, 0 < stepL t) ∧ (∀ t, 0 < stepR t) ∧
        Real.exp 1 * (one / (reserve : ℝ) + two / (reserve : ℝ) ^ 2) *
          ((4 * (82 * (mL + mR) ^ 4) : ℕ) + 1 : ℝ) < 1 := by
  intro dim power start par
  have calibrated := original_calibrated_spatial_moment_window (Key₁ := ℕ ⊕ ℕ) (codim₁ := codim₁)
    j₀ dual normal atlas geo stage grade rates costs 1 1 dim power 1 1 1 1
  have gap := calibrated.2.2.2.2 ()
  obtain ⟨cluster, pos, unit, buy⟩ :=
    exists_twoSchedule_quartic_cluster_sampling_entry par posL posR exponent dᵥ
      roomCapL sheetsL slotsL roomCapR sheetsR slotsR span (ordinary / reserve) (mixed / reserve ^ 2) gap
  obtain ⟨tube, good, _, atTube⟩ := exists_registered_cluster_transfer_entry par 0 0 1 ε₀
    le_rfl le_rfl zero_lt_one thin
  refine ⟨?_, min cluster tube, lt_min pos good, (min_le_left _ _).trans unit, ?_⟩
  · intro N nodes mass intensity shape frequency actual
    exact original_calibrated_spatial_moment_grid_parameters (Key₁ := ℕ ⊕ ℕ) (codim₁ := codim₁)
      j₀ dual normal atlas geo stage grade rates costs costs dim power (fun _ => rfl)
      N nodes 1 1 mass intensity shape frequency 1 1 1 1
  · intro h hp bounded e halo w stepL stepR mL mR one two
    obtain ⟨nonneg, width, hSL, hSR, ok⟩ := buy h hp (bounded.trans (min_le_left _ _))
    refine ⟨(atTube h hp (bounded.trans (min_le_right _ _))).1, nonneg, width, hSL, hSR, ?_⟩
    convert ok using 2 <;> dsimp only [one, two] <;> push_cast <;> ring

end TwoScheduleSamplingEntry

/-! ## Section 2: Joint Radial Moment Grids on `KeyL ⊕ KeyR` (Independent Schedules & Partitions) -/

section TwoScheduleRadialGrids

variable {n hL hR levelsL levelsR : ℕ} {M L : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M] [CompactSpace M]
  [Fintype L] [DecidableEq L]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)}
  {metric : S ≃L[ℝ] StrongDual ℝ S}
  {HL HR : L → Type*} {ownL ownR : M → L} {rL rR : ℝ}

local notation "X" => CriticalEmbedding.E n

/-- **Two-Schedule Joint Radial Moment Grids (`KeyL ⊕ KeyR`)**:
Generalizes `ReachedGaussianPartition.joint_radial_moment_grids` from `Fin 2` on one partition
to the disjoint union `Key := KeyL ⊕ KeyR` across TWO schedules `(levelsL, stepL, E_L, R_L)`
and `(levelsR, stepR, E_R, R_R)` (covering both `E_L = E_R` and separate partitions!),
bounding every cluster neighborhood by `mL + mR` and executing ONE joint LLL avoidance draw! -/
theorem twoSchedule_joint_radial_moment_grids
    (R_L : ∀ xm : M, OriginalSpatialSiteRoom (h := hL) (Hh := HL (ownL xm)) site (ownL xm)
      tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) rL xm)
    (E_L : ReachedGaussianPartition R_L)
    (R_R : ∀ xm : M, OriginalSpatialSiteRoom (h := hR) (Hh := HR (ownR xm)) site (ownR xm)
      tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) rR xm)
    (E_R : ReachedGaussianPartition R_R)
    (wL wR : ℝ)
    (bumpsL : E_L.PhysicalBumps R_L wL) (widthsL : ∀ x, E_L.width x ≤ 16 * wL)
    (bumpsR : E_R.PhysicalBumps R_R wR) (widthsR : ∀ x, E_R.width x ≤ 16 * wR)
    (stepL : Fin levelsL → Pos) (stepR : Fin levelsR → Pos)
    (degreeL slotsL sheetsL degreeR slotsR sheetsR : ℕ) {rejection : ℝ}
    (sheetBoundL : ∀ i : ↥E_L.labels, (R_L i.val).packet.count ≤ sheetsL)
    (sheetBoundR : ∀ i : ↥E_R.labels, (R_R i.val).packet.count ≤ sheetsR)
    (arityL : ∀ i : ↥E_L.labels, Fin (R_L i.val).packet.count → ℕ)
    (arityR : ∀ i : ↥E_R.labels, Fin (R_R i.val).packet.count → ℕ)
    (selectedL : ∀ i, (R_L i.val).packet.arity = fun j => arityL i j + 1)
    (selectedR : ∀ i, (R_R i.val).packet.arity = fun j => arityR i j + 1)
    (positive : 0 < rejection)
    (strataL : ∀ i : ↥E_L.labels, RadialMomentStrata (arityL i) degreeL slotsL rejection)
    (strataR : ∀ i : ↥E_R.labels, RadialMomentStrata (arityR i) degreeR slotsR rejection) :
    let SitesL := fun t : Fin levelsL => Σ i : ↥E_L.labels, E_L.chargedGridIndex R_L i (stepL t)
    let SitesR := fun t : Fin levelsR => Σ i : ↥E_R.labels, E_R.chargedGridIndex R_R i (stepR t)
    let BankL := fun t : Fin levelsL =>
      Σ i : ↥E_L.labels, E_L.chargedGridIndex R_L i (stepL t) × Fin slotsL
    let BankR := fun t : Fin levelsR =>
      Σ i : ↥E_R.labels, E_R.chargedGridIndex R_R i (stepR t) × Fin slotsR
    let KeyL := Σ t : Fin levelsL, BankL t
    let KeyR := Σ t : Fin levelsR, BankR t
    let Key := KeyL ⊕ KeyR
    let Θ : Key → Type _ := Sum.elim (fun a => radialMomentBody (arityL a.2.1))
      (fun b => radialMomentBody (arityR b.2.1))
    let μ : ∀ a : Key, Measure (Θ a) := fun a => match a with
      | .inl aL => radialMomentHaar (arityL aL.2.1)
      | .inr aR => radialMomentHaar (arityR aR.2.1)
    let roomCap := materialClusterRoomPrice (n := n) M L
    ∃ windows : ∀ a : Key, Set (Θ a),
      (∀ a, IsOpen (windows a) ∧ 0 < μ a (windows a) ∧ ENNReal.ofReal rejection ≤ μ a (windows a)) ∧
      (∀ a, IsProbabilityMeasure (samplingProbability ((μ a).comap ((↑) : windows a → Θ a)))) ∧
      ∀ (origin : Key → L → X) (halo : ℝ), 0 ≤ halo → halo ≤ wL → halo ≤ wR →
      let centers : Key → X := Sum.elim
        (fun a => physicalLatticeSite (stepL a.1 : ℝ) a.2.2.1.2.val)
        (fun b => physicalLatticeSite (stepR b.1 : ℝ) b.2.2.1.2.val)
      let owner : Key → L := Sum.elim (fun a => ownL a.2.1.val) (fun b => ownR b.2.1.val)
      let zone := fun a : Key => Finset.univ.filter (fun b : Key =>
        dist (centers b) (origin a (owner b)) ≤ halo)
      let mL := ⌈∑ t : Fin levelsL, ((roomCap * sheetsL * slotsL : ℕ) : ℝ) *
        (2 * (halo / (stepL t : ℝ)) + 5) ^ n⌉₊
      let mR := ⌈∑ t : Fin levelsR, ((roomCap * sheetsR * slotsR : ℕ) : ℝ) *
        (2 * (halo / (stepR t : ℝ)) + 5) ^ n⌉₊
      (∀ a, (zone a).card ≤ mL + mR) ∧
      ∀ tests : Finset (QuarticStratumTest Key),
      (∀ e ∈ tests, ∀ j k, e.2 k ∈ zone (e.2 j)) →
      let law := fun a : Key => samplingProbability ((μ a).comap ((↑) : windows a → Θ a))
      ∀ (bad : (e : QuarticStratumTest Key) → Set ((j : Fin 4) → ↥(windows (e.2 j)))),
        (∀ e ∈ tests, MeasurableSet (bad e)) → ∀ p : ℝ,
        (∀ e ∈ tests, (Measure.pi law).real {ω | (fun j => ω (e.2 j)) ∈ bad e} ≤ p) →
        Real.exp 1 * p * ((4 * (82 * (mL + mR) ^ 4) : ℕ) + 1 : ℝ) < 1 →
        ∃ (packetL : ∀ t : Fin levelsL, ∀ v : SitesL t,
            RadialFixedMomentPacket (arityL v.1) degreeL slotsL)
          (packetR : ∀ t : Fin levelsR, ∀ v : SitesR t,
            RadialFixedMomentPacket (arityR v.1) degreeR slotsR)
          (raw : ∀ a : Key, ↥(windows a)),
          (∀ a : KeyL, (packetL a.1 ⟨a.2.1, a.2.2.1⟩).rule.node a.2.2.2 = (raw (.inl a)).val) ∧
          (∀ b : KeyR, (packetR b.1 ⟨b.2.1, b.2.2.1⟩).rule.node b.2.2.2 = (raw (.inr b)).val) ∧
          ∀ e ∈ tests, (fun j => raw (e.2 j)) ∉ bad e := by
  classical
  intro SitesL SitesR BankL BankR KeyL KeyR Key Θ μ roomCap
  have gridL := E_L.enlarged_cluster_grid_count R_L
  have gridR := E_R.enlarged_cluster_grid_count R_R
  choose UL lowerL correctL using strataL
  choose UR lowerR correctR using strataR
  let windows : ∀ a : Key, Set (Θ a) := fun a => match a with
    | .inl aL => UL aL.2.1 aL.2.2.2
    | .inr aR => UR aR.2.1 aR.2.2.2
  have win (a : Key) : IsOpen (windows a) ∧ 0 < μ a (windows a) ∧
      ENNReal.ofReal rejection ≤ μ a (windows a) := by
    cases a with
    | inl aL =>
      have room := lowerL aL.2.1 aL.2.2.2
      exact ⟨room.1, (ENNReal.ofReal_pos.mpr positive).trans_le room.2, room.2⟩
    | inr aR =>
      have room := lowerR aR.2.1 aR.2.2.2
      exact ⟨room.1, (ENNReal.ofReal_pos.mpr positive).trans_le room.2, room.2⟩
  let law (a : Key) : Measure ↥(windows a) :=
    samplingProbability ((μ a).comap ((↑) : windows a → Θ a))
  have prob (a : Key) : IsProbabilityMeasure (law a) := by
    cases a with
    | inl aL => exact radialMomentStratumLaw_probability (arityL aL.2.1) (windows (.inl aL))
        (win (.inl aL)).1 (win (.inl aL)).2.1
    | inr aR => exact radialMomentStratumLaw_probability (arityR aR.2.1) (windows (.inr aR))
        (win (.inr aR)).1 (win (.inr aR)).2.1
  letI : ∀ a : Key, IsProbabilityMeasure (law a) := prob
  refine ⟨windows, win, prob, ?_⟩
  intro origin halo nonneg smallL smallR centers owner zone mL mR
  have bound (a : Key) : (zone a).card ≤ mL + mR := by
    let rowL (t : Fin levelsL) : Finset (BankL t) := Finset.univ.filter fun b : BankL t =>
      dist (physicalLatticeSite (stepL t : ℝ) b.2.1.2.val) (origin a (ownL b.1.val)) ≤ halo
    let rowR (t : Fin levelsR) : Finset (BankR t) := Finset.univ.filter fun b : BankR t =>
      dist (physicalLatticeSite (stepR t : ℝ) b.2.1.2.val) (origin a (ownR b.1.val)) ≤ halo
    let zL : Finset KeyL := (Finset.univ : Finset (Fin levelsL)).sigma rowL
    let zR : Finset KeyR := (Finset.univ : Finset (Fin levelsR)).sigma rowR
    have hEq : zone a = zL.disjSum zR := by
      ext x
      cases x with
      | inl xL =>
        rcases xL with ⟨t, b⟩
        simp [zone, zL, rowL, centers, owner]
      | inr xR =>
        rcases xR with ⟨t, b⟩
        simp [zone, zR, rowR, centers, owner]
    have hLcard : zL.card ≤ mL := by
      apply Nat.cast_le.mp (α := ℝ)
      calc
        (zL.card : ℝ) = ∑ t : Fin levelsL, ((rowL t).card : ℝ) := by
          simp only [zL, Finset.card_sigma, Nat.cast_sum]
        _ ≤ ∑ t : Fin levelsL, ((roomCap * sheetsL * slotsL : ℕ) : ℝ) *
            (2 * (halo / (stepL t : ℝ)) + 5) ^ n :=
          Finset.sum_le_sum fun t _ =>
            gridL wL bumpsL widthsL sheetsL slotsL sheetBoundL (stepL t) (origin a) halo nonneg smallL
        _ ≤ (mL : ℝ) := Nat.le_ceil _
    have hRcard : zR.card ≤ mR := by
      apply Nat.cast_le.mp (α := ℝ)
      calc
        (zR.card : ℝ) = ∑ t : Fin levelsR, ((rowR t).card : ℝ) := by
          simp only [zR, Finset.card_sigma, Nat.cast_sum]
        _ ≤ ∑ t : Fin levelsR, ((roomCap * sheetsR * slotsR : ℕ) : ℝ) *
            (2 * (halo / (stepR t : ℝ)) + 5) ^ n :=
          Finset.sum_le_sum fun t _ =>
            gridR wR bumpsR widthsR sheetsR slotsR sheetBoundR (stepR t) (origin a) halo nonneg smallR
        _ ≤ (mR : ℝ) := Nat.le_ceil _
    rw [hEq, Finset.card_disjSum]
    exact Nat.add_le_add hLcard hRcard
  refine ⟨bound, ?_⟩
  intro tests within _ bad meas p marginal numeric
  have hnum : Real.exp 1 * p *
      ((4 * (Fintype.card (Option (Fin 4 → Fin 3)) * (mL + mR) ^ 4) : ℕ) + 1 : ℝ) < 1 := by
    rw [card_option_fin4_fin3]
    exact numeric
  obtain ⟨x, avoids⟩ := quartic_stratum_joint_avoidance (fun a : Key => ↥(windows a)) law
    tests zone within (mL + mR) bound bad meas p marginal hnum
  have solveL (t : Fin levelsL) (v : SitesL t) :
      ∃ Q : RadialFixedMomentPacket (arityL v.1) degreeL slotsL,
        Q.rule.node = fun j => (x (.inl ⟨t, ⟨v.1, v.2, j⟩⟩)).val :=
    correctL v.1 _ fun j => (x (.inl ⟨t, ⟨v.1, v.2, j⟩⟩)).property
  have solveR (t : Fin levelsR) (v : SitesR t) :
      ∃ Q : RadialFixedMomentPacket (arityR v.1) degreeR slotsR,
        Q.rule.node = fun j => (x (.inr ⟨t, ⟨v.1, v.2, j⟩⟩)).val :=
    correctR v.1 _ fun j => (x (.inr ⟨t, ⟨v.1, v.2, j⟩⟩)).property
  choose packetL pointsL using solveL
  choose packetR pointsR using solveR
  refine ⟨packetL, packetR, x, ?_, ?_, avoids⟩
  · rintro ⟨t, i, l, j⟩
    exact congrFun (pointsL t ⟨i, l⟩) j
  · rintro ⟨t, i, l, j⟩
    exact congrFun (pointsR t ⟨i, l⟩) j

/-- Subzone version of `twoSchedule_joint_radial_moment_grids` applying `registered_quartic_test_prices`
and `registeredClusterTests_complete` on `Key := KeyL ⊕ KeyR`. -/
theorem twoSchedule_registered_radial_moment_subzones {I : Type*} [Fintype I] [DecidableEq I]
    (R_L : ∀ xm : M, OriginalSpatialSiteRoom (h := hL) (Hh := HL (ownL xm)) site (ownL xm)
      tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) rL xm)
    (E_L : ReachedGaussianPartition R_L)
    (R_R : ∀ xm : M, OriginalSpatialSiteRoom (h := hR) (Hh := HR (ownR xm)) site (ownR xm)
      tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) rR xm)
    (E_R : ReachedGaussianPartition R_R)
    (wL wR : ℝ)
    (bumpsL : E_L.PhysicalBumps R_L wL) (widthsL : ∀ x, E_L.width x ≤ 16 * wL)
    (bumpsR : E_R.PhysicalBumps R_R wR) (widthsR : ∀ x, E_R.width x ≤ 16 * wR)
    (stepL : Fin levelsL → Pos) (stepR : Fin levelsR → Pos)
    (degreeL slotsL sheetsL degreeR slotsR sheetsR : ℕ) (reserve : ℝ≥0)
    (sheetBoundL : ∀ i : ↥E_L.labels, (R_L i.val).packet.count ≤ sheetsL)
    (sheetBoundR : ∀ i : ↥E_R.labels, (R_R i.val).packet.count ≤ sheetsR)
    (arityL : ∀ i : ↥E_L.labels, Fin (R_L i.val).packet.count → ℕ)
    (arityR : ∀ i : ↥E_R.labels, Fin (R_R i.val).packet.count → ℕ)
    (selectedL : ∀ i, (R_L i.val).packet.arity = fun j => arityL i j + 1)
    (selectedR : ∀ i, (R_R i.val).packet.arity = fun j => arityR i j + 1)
    (positive : 0 < reserve)
    (strataL : ∀ i : ↥E_L.labels, RadialMomentStrata (arityL i) degreeL slotsL reserve)
    (strataR : ∀ i : ↥E_R.labels, RadialMomentStrata (arityR i) degreeR slotsR reserve) :
    let SitesL := fun t : Fin levelsL => Σ i : ↥E_L.labels, E_L.chargedGridIndex R_L i (stepL t)
    let SitesR := fun t : Fin levelsR => Σ i : ↥E_R.labels, E_R.chargedGridIndex R_R i (stepR t)
    let KeyL := Σ t : Fin levelsL,
      Σ i : ↥E_L.labels, E_L.chargedGridIndex R_L i (stepL t) × Fin slotsL
    let KeyR := Σ t : Fin levelsR,
      Σ i : ↥E_R.labels, E_R.chargedGridIndex R_R i (stepR t) × Fin slotsR
    let Key := KeyL ⊕ KeyR
    let Θ : Key → Type _ := Sum.elim (fun a => radialMomentBody (arityL a.2.1))
      (fun b => radialMomentBody (arityR b.2.1))
    let μ : ∀ a : Key, Measure (Θ a) := fun a => match a with
      | .inl aL => radialMomentHaar (arityL aL.2.1)
      | .inr aR => radialMomentHaar (arityR aR.2.1)
    let roomCap := materialClusterRoomPrice (n := n) M L
    let centers : Key → X := Sum.elim
      (fun a => physicalLatticeSite (stepL a.1 : ℝ) a.2.2.1.2.val)
      (fun b => physicalLatticeSite (stepR b.1 : ℝ) b.2.2.1.2.val)
    let owner : Key → L := Sum.elim (fun a => ownL a.2.1.val) (fun b => ownR b.2.1.val)
    ∀ (origin : Key → L → X) (halo : ℝ), 0 ≤ halo → halo ≤ wL → halo ≤ wR →
    let parent := fun a : Key => Finset.univ.filter (fun b : Key =>
      dist (centers b) (origin a (owner b)) ≤ halo)
    ∀ (zone : Key → Finset Key), (∀ a, zone a ⊆ parent a) →
    let mL := ⌈∑ t : Fin levelsL, ((roomCap * sheetsL * slotsL : ℕ) : ℝ) *
      (2 * (halo / (stepL t : ℝ)) + 5) ^ n⌉₊
    let mR := ⌈∑ t : Fin levelsR, ((roomCap * sheetsR * slotsR : ℕ) : ℝ) *
      (2 * (halo / (stepR t : ℝ)) + 5) ^ n⌉₊
    ∀ (basis : QuarticStratumTest Key → I → StrongDual ℝ X)
      (rows : QuarticStratumTest Key → I → S)
      (ratio : ∀ a, Θ a → ℝ)
      (freq : ∀ e : QuarticStratumTest Key, ∀ a, Θ a → StrongDual ℝ X)
      (wave : Key → ℝ) (fast : QuarticStratumTest Key → ℝ)
      (ordinary mixed : ℝ) (one two : ℝ≥0),
      (∀ e a, Measurable (freq e a)) →
      (∀ a, (μ a).real (spectralFailure (ratio a) ordinary) ≤ one) →
      (∀ (s : Fin 4 → Fin 3) (l : Fin 4 → Key), (some s, l) ∈ registeredClusterTests zone →
        let e : QuarticStratumTest Key := (some s, l)
        let m := quarticOccurrenceWord s l
        let c := fun i => (m i : ℝ) * (fast e / wave i)
        ∃ a ∈ m.support, ∃ b ∈ m.support, a ≠ b ∧ ∀ shift : StrongDual ℝ X,
          ((μ a).prod (μ b)).real {x : Θ a × Θ b | |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (shift + c a • freq e a x.1 + c b • freq e b x.2)).det| ≤ mixed} ≤ two) →
      Real.exp 1 * ((one : ℝ) / reserve + (two : ℝ) / (reserve : ℝ) ^ 2) *
        ((4 * (82 * (mL + mR) ^ 4) : ℕ) + 1 : ℝ) < 1 →
      ∃ (packetL : ∀ t : Fin levelsL, ∀ v : SitesL t,
          RadialFixedMomentPacket (arityL v.1) degreeL slotsL)
        (packetR : ∀ t : Fin levelsR, ∀ v : SitesR t,
          RadialFixedMomentPacket (arityR v.1) degreeR slotsR),
        let draw : ∀ a : Key, Θ a := fun a => match a with
          | .inl aL => (packetL aL.1 ⟨aL.2.1, aL.2.2.1⟩).rule.node aL.2.2.2
          | .inr aR => (packetR aR.1 ⟨aR.2.1, aR.2.2.1⟩).rule.node aR.2.2.2
        (∀ a, a ∈ zone a → draw a ∉ spectralFailure (ratio a) ordinary) ∧
        (∀ (s : Fin 4 → Fin 3) (l : Fin 4 → Key), (some s, l) ∈ registeredClusterTests zone →
          let e : QuarticStratumTest Key := (some s, l)
          let m := quarticOccurrenceWord s l
          mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (∑ a ∈ m.support, ((m a : ℝ) * (fast e / wave a)) • freq e a (draw a))).det|) ∧
        ∀ m : Key →₀ ℤ, 2 ≤ m.support.card → (∑ a ∈ m.support, |(m a : ℝ)|) ≤ 4 →
          (∀ a ∈ m.support, ∀ b ∈ m.support, b ∈ zone a) →
          ∃ s : Fin 4 → Fin 3, ∃ l : Fin 4 → Key,
            (some s, l) ∈ registeredClusterTests zone ∧ quarticOccurrenceWord s l = m ∧
            (∀ j, l j ∈ m.support) ∧
            let e : QuarticStratumTest Key := (some s, l)
            mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
              (∑ a ∈ m.support, ((m a : ℝ) * (fast e / wave a)) • freq e a (draw a))).det| := by
  classical
  intro SitesL SitesR KeyL KeyR Key Θ μ roomCap centers owner
    origin halo zero smallL smallR parent zone sub mL mR
    basis rows ratio freq wave fast ordinary mixed one two
    freqMeas ordPaid mixedPaid numeric
  obtain ⟨U, openU, _, localGrid⟩ := twoSchedule_joint_radial_moment_grids
    R_L E_L R_R E_R wL wR bumpsL widthsL bumpsR widthsR stepL stepR
    degreeL slotsL sheetsL degreeR slotsR sheetsR
    sheetBoundL sheetBoundR arityL arityR selectedL selectedR
    (show (0 : ℝ) < (reserve : ℝ) by exact_mod_cast positive) strataL strataR
  letI (a : Key) : IsFiniteMeasure (μ a) := by
    cases a with
    | inl aL =>
      exact (compactMaterialHaar_spec _ _
        (isCompact_univ_pi fun j => nativeRadialBody_compact (nativeSamplingUnitBall_compact (arityL aL.2.1 j)))).1
    | inr aR =>
      exact (compactMaterialHaar_spec _ _
        (isCompact_univ_pi fun j => nativeRadialBody_compact (nativeSamplingUnitBall_compact (arityR aR.2.1 j)))).1
  have floor (a : Key) : (reserve : ℝ≥0∞) ≤ μ a (U a) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using (openU a).2.2
  let tests := registeredClusterTests zone
  let bad := fun e : QuarticStratumTest Key =>
    (fun x : (j : Fin 4) → ↥(U (e.2 j)) => fun j => (x j).val) ⁻¹'
      registeredQuarticFailure Θ tensor basis rows ratio freq wave fast ordinary mixed e
        (fun a => toMeasurable (μ a) (spectralFailure (ratio a) ordinary))
  have within : ∀ e ∈ tests, ∀ j k, e.2 k ∈ parent (e.2 j) := fun e he j k =>
    sub _ ((Finset.mem_filter.mp he).2.1 j k)
  have prices := registered_quartic_test_prices Θ μ U (fun a => (openU a).1.measurableSet)
    reserve positive floor tensor basis rows ratio freq wave fast ordinary mixed zone
    freqMeas one two ordPaid mixedPaid
  obtain ⟨packetL, packetR, raw, nodesL, nodesR, avoid⟩ :=
    (localGrid origin halo zero smallL smallR).2 tests within bad
      (fun e _ => prices.1 e) _ prices.2 numeric
  refine ⟨packetL, packetR, ?_⟩
  intro draw
  have same (a : Key) : draw a = (raw a).val := by
    cases a with
    | inl aL => exact nodesL aL
    | inr aR => exact nodesR aR
  have passed (s : Fin 4 → Fin 3) (l : Fin 4 → Key) (tested : (some s, l) ∈ tests) :
      let e : QuarticStratumTest Key := (some s, l)
      let m := quarticOccurrenceWord s l
      mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
        (∑ a ∈ m.support, ((m a : ℝ) * (fast e / wave a)) • freq e a (draw a))).det| := by
    intro e m
    apply lt_of_not_ge
    intro failure
    apply avoid e tested
    apply (registeredQuarticFailure_word Θ tensor basis rows ratio freq wave fast ordinary mixed s l
      (fun a => (raw a).val)).mpr
    refine ⟨(Finset.mem_filter.mp tested).2.2, ?_⟩
    simpa only [same] using failure
  refine ⟨?_, passed, ?_⟩
  · intro a self failure
    let e : QuarticStratumTest Key := (none, fun _ => a)
    have tested : e ∈ tests := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => self, fun _ => rfl⟩
    exact avoid e tested ((subset_toMeasurable _ _) (by simpa only [same] using failure))
  · intro m multiple mass nearby
    obtain ⟨s, l, contained, eqn, hkeep⟩ := registeredClusterTests_complete zone m multiple mass nearby
    exact ⟨s, l, contained, eqn, hkeep, by simpa only [eqn] using passed s l contained⟩

/-- **Two-Schedule Registered Visible Radial Moment Grids**:
Exact two-schedule counterpart of `ReachedGaussianPartition.registered_visible_radial_moment_grids`
on `zone := chargedVisibleClusterZone site.chart owner centers window halo` (`= historyVisibleZone`). -/
theorem twoSchedule_registered_visible_radial_moment_grids {I : Type*} [Fintype I] [DecidableEq I]
    (R_L : ∀ xm : M, OriginalSpatialSiteRoom (h := hL) (Hh := HL (ownL xm)) site (ownL xm)
      tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) rL xm)
    (E_L : ReachedGaussianPartition R_L)
    (R_R : ∀ xm : M, OriginalSpatialSiteRoom (h := hR) (Hh := HR (ownR xm)) site (ownR xm)
      tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) rR xm)
    (E_R : ReachedGaussianPartition R_R)
    (wL wR : ℝ)
    (bumpsL : E_L.PhysicalBumps R_L wL) (widthsL : ∀ x, E_L.width x ≤ 16 * wL)
    (bumpsR : E_R.PhysicalBumps R_R wR) (widthsR : ∀ x, E_R.width x ≤ 16 * wR)
    (stepL : Fin levelsL → Pos) (stepR : Fin levelsR → Pos)
    (degreeL slotsL sheetsL degreeR slotsR sheetsR : ℕ) (reserve : ℝ≥0)
    (sheetBoundL : ∀ i : ↥E_L.labels, (R_L i.val).packet.count ≤ sheetsL)
    (sheetBoundR : ∀ i : ↥E_R.labels, (R_R i.val).packet.count ≤ sheetsR)
    (arityL : ∀ i : ↥E_L.labels, Fin (R_L i.val).packet.count → ℕ)
    (arityR : ∀ i : ↥E_R.labels, Fin (R_R i.val).packet.count → ℕ)
    (selectedL : ∀ i, (R_L i.val).packet.arity = fun j => arityL i j + 1)
    (selectedR : ∀ i, (R_R i.val).packet.arity = fun j => arityR i j + 1)
    (positive : 0 < reserve)
    (strataL : ∀ i : ↥E_L.labels, RadialMomentStrata (arityL i) degreeL slotsL reserve)
    (strataR : ∀ i : ↥E_R.labels, RadialMomentStrata (arityR i) degreeR slotsR reserve) :
    let SitesL := fun t : Fin levelsL => Σ i : ↥E_L.labels, E_L.chargedGridIndex R_L i (stepL t)
    let SitesR := fun t : Fin levelsR => Σ i : ↥E_R.labels, E_R.chargedGridIndex R_R i (stepR t)
    let KeyL := Σ t : Fin levelsL,
      Σ i : ↥E_L.labels, E_L.chargedGridIndex R_L i (stepL t) × Fin slotsL
    let KeyR := Σ t : Fin levelsR,
      Σ i : ↥E_R.labels, E_R.chargedGridIndex R_R i (stepR t) × Fin slotsR
    let Key := KeyL ⊕ KeyR
    let Θ : Key → Type _ := Sum.elim (fun a => radialMomentBody (arityL a.2.1))
      (fun b => radialMomentBody (arityR b.2.1))
    let μ : ∀ a : Key, Measure (Θ a) := fun a => match a with
      | .inl aL => radialMomentHaar (arityL aL.2.1)
      | .inr aR => radialMomentHaar (arityR aR.2.1)
    let roomCap := materialClusterRoomPrice (n := n) M L
    let centers : Key → X := Sum.elim
      (fun a => physicalLatticeSite (stepL a.1 : ℝ) a.2.2.1.2.val)
      (fun b => physicalLatticeSite (stepR b.1 : ℝ) b.2.2.1.2.val)
    let owner : Key → L := Sum.elim (fun a => ownL a.2.1.val) (fun b => ownR b.2.1.val)
    let window : Key → Set X := Sum.elim
      (fun a => (R_L a.2.1.val).packet.window) (fun b => (R_R b.2.1.val).packet.window)
    ∀ (halo : ℝ), 0 ≤ halo → halo ≤ wL → halo ≤ wR →
    let zone := chargedVisibleClusterZone site.chart owner centers window halo
    let mL := ⌈∑ t : Fin levelsL, ((roomCap * sheetsL * slotsL : ℕ) : ℝ) *
      (2 * (halo / (stepL t : ℝ)) + 5) ^ n⌉₊
    let mR := ⌈∑ t : Fin levelsR, ((roomCap * sheetsR * slotsR : ℕ) : ℝ) *
      (2 * (halo / (stepR t : ℝ)) + 5) ^ n⌉₊
    ∀ (basis : QuarticStratumTest Key → I → StrongDual ℝ X)
      (rows : QuarticStratumTest Key → I → S)
      (ratio : ∀ a, Θ a → ℝ)
      (freq : ∀ e : QuarticStratumTest Key, ∀ a, Θ a → StrongDual ℝ X)
      (wave : Key → ℝ) (fast : QuarticStratumTest Key → ℝ)
      (ordinary mixed : ℝ) (one two : ℝ≥0),
      (∀ e a, Measurable (freq e a)) →
      (∀ a, (μ a).real (spectralFailure (ratio a) ordinary) ≤ one) →
      (∀ (s : Fin 4 → Fin 3) (l : Fin 4 → Key), (some s, l) ∈ registeredClusterTests zone →
        let e : QuarticStratumTest Key := (some s, l)
        let m := quarticOccurrenceWord s l
        let c := fun i => (m i : ℝ) * (fast e / wave i)
        ∃ a ∈ m.support, ∃ b ∈ m.support, a ≠ b ∧ ∀ shift : StrongDual ℝ X,
          ((μ a).prod (μ b)).real {x : Θ a × Θ b | |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (shift + c a • freq e a x.1 + c b • freq e b x.2)).det| ≤ mixed} ≤ two) →
      Real.exp 1 * ((one : ℝ) / reserve + (two : ℝ) / (reserve : ℝ) ^ 2) *
        ((4 * (82 * (mL + mR) ^ 4) : ℕ) + 1 : ℝ) < 1 →
      ∃ (packetL : ∀ t : Fin levelsL, ∀ v : SitesL t,
          RadialFixedMomentPacket (arityL v.1) degreeL slotsL)
        (packetR : ∀ t : Fin levelsR, ∀ v : SitesR t,
          RadialFixedMomentPacket (arityR v.1) degreeR slotsR),
        let draw : ∀ a : Key, Θ a := fun a => match a with
          | .inl aL => (packetL aL.1 ⟨aL.2.1, aL.2.2.1⟩).rule.node aL.2.2.2
          | .inr aR => (packetR aR.1 ⟨aR.2.1, aR.2.2.1⟩).rule.node aR.2.2.2
        (∀ a, a ∈ zone a → draw a ∉ spectralFailure (ratio a) ordinary) ∧
        (∀ (s : Fin 4 → Fin 3) (l : Fin 4 → Key), (some s, l) ∈ registeredClusterTests zone →
          let e : QuarticStratumTest Key := (some s, l)
          let m := quarticOccurrenceWord s l
          mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
            (∑ a ∈ m.support, ((m a : ℝ) * (fast e / wave a)) • freq e a (draw a))).det|) ∧
        ∀ m : Key →₀ ℤ, 2 ≤ m.support.card → (∑ a ∈ m.support, |(m a : ℝ)|) ≤ 4 →
          (∀ a ∈ m.support, ∀ b ∈ m.support, b ∈ zone a) →
          ∃ s : Fin 4 → Fin 3, ∃ l : Fin 4 → Key,
            (some s, l) ∈ registeredClusterTests zone ∧ quarticOccurrenceWord s l = m ∧
            (∀ j, l j ∈ m.support) ∧
            let e : QuarticStratumTest Key := (some s, l)
            mixed < |(nativeRegisteredPencilMatrix tensor (basis e) (rows e)
              (∑ a ∈ m.support, ((m a : ℝ) * (fast e / wave a)) • freq e a (draw a))).det| := by
  classical
  intro SitesL SitesR KeyL KeyR Key Θ μ roomCap centers owner window halo nonneg smallL smallR zone
  let origin (a : Key) (l : L) := site.chart l ((site.chart (owner a)).symm (centers a))
  exact twoSchedule_registered_radial_moment_subzones R_L E_L R_R E_R wL wR
    bumpsL widthsL bumpsR widthsR stepL stepR degreeL slotsL sheetsL degreeR slotsR sheetsR
    reserve sheetBoundL sheetBoundR arityL arityR selectedL selectedR positive strataL strataR
    origin halo nonneg smallL smallR zone
    (fun a b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.2.2⟩)

/-- **Direct Plug-In for `Neon2TwoScaleCarrierBridge.twoScale_visible_carrier_all_four_stages`**:
Produces `(packetL, packetR)` whose draw satisfies the exact existential anchor-determinant test
`∀ full, 2 ≤ full.support.card → mass ≤ 4 → visible → ∃ a ∈ full.support, mixed < |det(pencil a ...)|`! -/
theorem twoSchedule_visible_pencil_tests_of_joint_draw {I : Type*} [Fintype I] [DecidableEq I]
    (R_L : ∀ xm : M, OriginalSpatialSiteRoom (h := hL) (Hh := HL (ownL xm)) site (ownL xm)
      tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) rL xm)
    (E_L : ReachedGaussianPartition R_L)
    (R_R : ∀ xm : M, OriginalSpatialSiteRoom (h := hR) (Hh := HR (ownR xm)) site (ownR xm)
      tensor metric
      (nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun _ k => nativeSamplingUnitBall k)) rR xm)
    (E_R : ReachedGaussianPartition R_R)
    (wL wR : ℝ)
    (bumpsL : E_L.PhysicalBumps R_L wL) (widthsL : ∀ x, E_L.width x ≤ 16 * wL)
    (bumpsR : E_R.PhysicalBumps R_R wR) (widthsR : ∀ x, E_R.width x ≤ 16 * wR)
    (stepL : Fin levelsL → Pos) (stepR : Fin levelsR → Pos)
    (degreeL slotsL sheetsL degreeR slotsR sheetsR : ℕ) (reserve : ℝ≥0)
    (sheetBoundL : ∀ i : ↥E_L.labels, (R_L i.val).packet.count ≤ sheetsL)
    (sheetBoundR : ∀ i : ↥E_R.labels, (R_R i.val).packet.count ≤ sheetsR)
    (arityL : ∀ i : ↥E_L.labels, Fin (R_L i.val).packet.count → ℕ)
    (arityR : ∀ i : ↥E_R.labels, Fin (R_R i.val).packet.count → ℕ)
    (selectedL : ∀ i, (R_L i.val).packet.arity = fun j => arityL i j + 1)
    (selectedR : ∀ i, (R_R i.val).packet.arity = fun j => arityR i j + 1)
    (positive : 0 < reserve)
    (strataL : ∀ i : ↥E_L.labels, RadialMomentStrata (arityL i) degreeL slotsL reserve)
    (strataR : ∀ i : ↥E_R.labels, RadialMomentStrata (arityR i) degreeR slotsR reserve) :
    let SitesL := fun t : Fin levelsL => Σ i : ↥E_L.labels, E_L.chargedGridIndex R_L i (stepL t)
    let SitesR := fun t : Fin levelsR => Σ i : ↥E_R.labels, E_R.chargedGridIndex R_R i (stepR t)
    let KeyL := Σ t : Fin levelsL,
      Σ i : ↥E_L.labels, E_L.chargedGridIndex R_L i (stepL t) × Fin slotsL
    let KeyR := Σ t : Fin levelsR,
      Σ i : ↥E_R.labels, E_R.chargedGridIndex R_R i (stepR t) × Fin slotsR
    let Key := KeyL ⊕ KeyR
    let Θ : Key → Type _ := Sum.elim (fun a => radialMomentBody (arityL a.2.1))
      (fun b => radialMomentBody (arityR b.2.1))
    let μ : ∀ a : Key, Measure (Θ a) := fun a => match a with
      | .inl aL => radialMomentHaar (arityL aL.2.1)
      | .inr aR => radialMomentHaar (arityR aR.2.1)
    let roomCap := materialClusterRoomPrice (n := n) M L
    let centers : Key → X := Sum.elim
      (fun a => physicalLatticeSite (stepL a.1 : ℝ) a.2.2.1.2.val)
      (fun b => physicalLatticeSite (stepR b.1 : ℝ) b.2.2.1.2.val)
    let owner : Key → L := Sum.elim (fun a => ownL a.2.1.val) (fun b => ownR b.2.1.val)
    let window : Key → Set X := Sum.elim
      (fun a => (R_L a.2.1.val).packet.window) (fun b => (R_R b.2.1.val).packet.window)
    ∀ (halo : ℝ), 0 ≤ halo → halo ≤ wL → halo ≤ wR →
    let zone := chargedVisibleClusterZone site.chart owner centers window halo
    let mL := ⌈∑ t : Fin levelsL, ((roomCap * sheetsL * slotsL : ℕ) : ℝ) *
      (2 * (halo / (stepL t : ℝ)) + 5) ^ n⌉₊
    let mR := ⌈∑ t : Fin levelsR, ((roomCap * sheetsR * slotsR : ℕ) : ℝ) *
      (2 * (halo / (stepR t : ℝ)) + 5) ^ n⌉₊
    ∀ (basisAt : Key → I → StrongDual ℝ X) (rowsAt : Key → I → S)
      (ratio : ∀ a, Θ a → ℝ) (frozenAt : ∀ a b : Key, Θ b → StrongDual ℝ X)
      (wave : Key → ℝ) (ref ordinary mixed : ℝ) (one two : ℝ≥0),
      (∀ a b, Measurable (frozenAt a b)) →
      (∀ a, (μ a).real (spectralFailure (ratio a) ordinary) ≤ one) →
      (∀ (s : Fin 4 → Fin 3) (l : Fin 4 → Key), (some s, l) ∈ registeredClusterTests zone →
        let m := quarticOccurrenceWord s l
        let c := fun i => (m i : ℝ) * (ref / wave i)
        ∃ a ∈ m.support, ∃ b ∈ m.support, a ≠ b ∧ ∀ shift : StrongDual ℝ X,
          ((μ a).prod (μ b)).real {x : Θ a × Θ b |
            |(nativeRegisteredPencilMatrix tensor (basisAt a) (rowsAt a)
              (shift + c a • frozenAt a a x.1 + c b • frozenAt a b x.2)).det| ≤ mixed} ≤ two) →
      Real.exp 1 * ((one : ℝ) / reserve + (two : ℝ) / (reserve : ℝ) ^ 2) *
        ((4 * (82 * (mL + mR) ^ 4) : ℕ) + 1 : ℝ) < 1 →
      ∃ (packetL : ∀ t : Fin levelsL, ∀ v : SitesL t,
          RadialFixedMomentPacket (arityL v.1) degreeL slotsL)
        (packetR : ∀ t : Fin levelsR, ∀ v : SitesR t,
          RadialFixedMomentPacket (arityR v.1) degreeR slotsR),
        let draw : ∀ a : Key, Θ a := fun a => match a with
          | .inl aL => (packetL aL.1 ⟨aL.2.1, aL.2.2.1⟩).rule.node aL.2.2.2
          | .inr aR => (packetR aR.1 ⟨aR.2.1, aR.2.2.1⟩).rule.node aR.2.2.2
        (∀ a, a ∈ zone a → draw a ∉ spectralFailure (ratio a) ordinary) ∧
        ∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ a ∈ full.support, |(full a : ℝ)|) ≤ 4 →
          (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
          ∃ a ∈ full.support,
            let coeff := fun b : Key => (full b : ℝ) * (ref / wave b)
            mixed < |(nativeRegisteredPencilMatrix tensor (basisAt a) (rowsAt a)
              (∑ b ∈ full.support, coeff b • frozenAt a b (draw b))).det| := by
  classical
  intro SitesL SitesR KeyL KeyR Key Θ μ roomCap centers owner window halo nonneg smallL smallR zone
    mL mR basisAt rowsAt ratio frozenAt wave ref ordinary mixed one two
    hmeas hord hpair hLLL
  let anchorOf (e : QuarticStratumTest Key) : Key := match e.1 with
    | none => e.2 0
    | some s => if ok : (some s, e.2) ∈ registeredClusterTests zone then
        (hpair s e.2 ok).choose else e.2 0
  obtain ⟨packetL, packetR, hOrdPass, _, hWordPass⟩ :=
    twoSchedule_registered_visible_radial_moment_grids R_L E_L R_R E_R wL wR
      bumpsL widthsL bumpsR widthsR stepL stepR degreeL slotsL sheetsL degreeR slotsR sheetsR
      reserve sheetBoundL sheetBoundR arityL arityR selectedL selectedR positive strataL strataR
      halo nonneg smallL smallR
      (fun e => basisAt (anchorOf e)) (fun e => rowsAt (anchorOf e))
      ratio (fun e => frozenAt (anchorOf e)) wave (fun _ => ref) ordinary mixed one two
      (fun e b => hmeas (anchorOf e) b) hord
      (fun s l ok => by
        let a := (hpair s l ok).choose
        have ha := (hpair s l ok).choose_spec
        obtain ⟨b, hb, hne, hbd⟩ := ha.2
        have hEq : anchorOf (some s, l) = a := by simp only [anchorOf, dif_pos ok, a]
        refine ⟨a, ha.1, b, hb, hne, fun shift => ?_⟩
        simpa only [hEq] using hbd shift) hLLL
  refine ⟨packetL, packetR, hOrdPass, ?_⟩
  intro full hmany hmass hvis
  obtain ⟨s, l, ok, heq, _, hdet⟩ := hWordPass full hmany hmass hvis
  let a := (hpair s l ok).choose
  have ha : a ∈ (quarticOccurrenceWord s l).support := (hpair s l ok).choose_spec.1
  have hEq : anchorOf (some s, l) = a := by simp only [anchorOf, dif_pos ok, a]
  refine ⟨a, heq ▸ ha, ?_⟩
  simpa only [hEq] using hdet

end TwoScheduleRadialGrids

/-! ## Section 3: End-to-End Two-Schedule Registered Pencil Packet Election (`Left ⊕ Right`) -/

section TwoScheduleChargedPackets

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch09
open Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1
open scoped AtlasParameterInstances

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb

variable {b : Module.Basis (Fin n) ℝ Model} {«D» : NativeInventory IM M n pos}
  {Nmin : Fin 2 → ℕ} {raw : «D».Inputs → M → ℝ} {z : NativeInteger n pos Nmin}
  {m : MasterChoices n} {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((«D».beforePulse + 1) * colors n) → ℝ}
  {lo hi : ℝ} {f : M → Amb} {seed : UnitReferenceSeed (E := Model) f}
  {g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _)}
  {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → Amb}
  {fields : ReferencePulseFields (f := f) weight weak}
  {B : M × ℝ → Arr}
  {spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) orderₚ radius₁ B}
  {q : Parameter}
  {«ι» : Type*} [Fintype «ι»] [DecidableEq «ι»] {atlas : BufferedScalarAtlas «ι» n M}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
  {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀ : Vg ≃ₗ[ℝ] SymmetricSquare Model} {basis₀ : Basis (Fin n) ℝ Model}
  {met : Vg ≃L[ℝ] StrongDual ℝ Vg} {eb : Basis (Fin n) ℝ Model} {chart : «ι» → M} {r : ℝ}

local notation "momentCore" idx =>
  nominalUnitChartCore basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1)
    B q (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx =>
  (fun (_ : momentCore idx) k => (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx =>
  (fun (_ : momentCore idx) k => nativeSamplingUnitBall k)

/-- Self-contained mass bound `≤ 4` for any `quarticOccurrenceWord`. -/
private theorem twoSchedule_four_occurrences_mass {Letter : Type*} [DecidableEq Letter]
    (sign : Fin 4 → Fin 3) (letters : Fin 4 → Letter) :
    let word := quarticOccurrenceWord sign letters
    (∑ a ∈ word.support, |(word a : ℝ)|) ≤ 4 := by
  classical
  intro word
  let term := fun (a : Letter) (i : Fin 4) =>
    if letters i = a then (quarticOccurrenceSign (sign i) : ℝ) else 0
  have evaluate (a : Letter) : (word a : ℝ) = ∑ i : Fin 4, term a i := by
    simp only [word, quarticOccurrenceWord, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Int.cast_sum, term]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  have each (i : Fin 4) : ∑ a ∈ word.support, |term a i| ≤ 1 := by
    have one : |(quarticOccurrenceSign (sign i) : ℝ)| ≤ 1 := by
      generalize sign i = sg
      fin_cases sg <;> norm_num [quarticOccurrenceSign]
    have value (a : Letter) :
        |term a i| = if letters i = a then |(quarticOccurrenceSign (sign i) : ℝ)| else 0 := by
      by_cases same : letters i = a <;> simp [term, same]
    simp_rw [value]
    by_cases present : letters i ∈ word.support
    · simpa [present] using one
    · simp [present]
  calc
    _ ≤ ∑ a ∈ word.support, ∑ i : Fin 4, |term a i| := by
      apply Finset.sum_le_sum
      intro a _
      rw [evaluate]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin 4, ∑ a ∈ word.support, |term a i| := Finset.sum_comm
    _ ≤ ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun i _ => each i
    _ = 4 := by norm_num

/-- Frequency reading of one registered sheet on the full radial moment body (zero dependency
on `CriticalEmbedding.lean`). -/
def twoScheduleMomentFrequency
    {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (fields := fields) j₀ basis₀ chart met eb (fun i => ordinaryLaw i) (fun i => ordinaryBody i) r}
    {i : «ι»} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {xm : M} {radius : ℝ}
    {R : OriginalSpatialSiteRoom (h := qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
      (nativeRadialBodies (ordinaryBody i)) radius xm} {j : Fin R.packet.count}
    (reading : OriginalRadialSheetReading (book := cbk) R j) (z₀ : Model)
    (arity : Fin R.packet.count → ℕ) (shape : R.packet.arity = fun k => arity k + 1)
    (node : radialMomentBody arity) : StrongDual ℝ Model :=
  let angle := radialMomentCommonRead R.packet.sheet R.packet.arity arity shape
  let u := nativeRadialSourceSplit _ (reading.take (R.packet.key j (angle node))).val
  let jet := frozen_mean_jet R.normal (reading.frozen.mark, reading.frozen.action) z₀
  (1 + radius * (u.2 + 1 / 2)) • reading.live.directionAt (book := cbk) jet radius u.1

theorem twoScheduleMomentFrequency_measurable
    {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (fields := fields) j₀ basis₀ chart met eb (fun i => ordinaryLaw i) (fun i => ordinaryBody i) r}
    {i : «ι»} {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {xm : M} {radius : ℝ}
    {R : OriginalSpatialSiteRoom (h := qFrame) site i j₀ met (nativeRadialLaws (ordinaryLaw i))
      (nativeRadialBodies (ordinaryBody i)) radius xm} {j : Fin R.packet.count}
    (reading : OriginalRadialSheetReading (book := cbk) R j) (z₀ : Model) (hz : z₀ ∈ R.packet.window)
    (arity : Fin R.packet.count → ℕ) (shape : R.packet.arity = fun k => arity k + 1) :
    Measurable (twoScheduleMomentFrequency reading z₀ arity shape) :=
  (reading.reference z₀ hz).2.2.1.comp ((materialSheetKey_continuous _ _ j).measurable.comp
    (radialMomentCommonRead R.packet.sheet R.packet.arity arity shape).measurable)

/-- **Two-Schedule Pairwise Bad-Event Measure Bound** (`registered_room_pair_cost` +
`material_radial_moment_pair_price` + `twoSchedule_band_coefficients`):
Works for ANY `Key` and ANY wavelength map `wave : Key → ℝ` lying in
`[h ^ (blockExponent stage + 2 * par.β), h ^ (blockExponent stage)]` (including arbitrary
two-schedule `(levelsL, levelsR)` on `KeyL ⊕ KeyR`), with exact exponent `gain * h ^ par.detLoss`. -/
theorem twoSchedule_registered_moment_word_cost
    {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (fields := fields) j₀ basis₀ chart met eb (fun i => ordinaryLaw i) (fun i => ordinaryBody i) r}
    {δ₁ : ℝ} {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
    (bank : cbk.Anchors δ₁ δpos δsmall)
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (rp : 0 < r) (spatial : 2 ≤ n) :
    let Idx := Σ i : «ι», Σ side : Bool, Σ room : cbk.rooms i side, (cbk.template i side room).centers
    let templ := fun u : Idx => cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧ ∃ β : Idx → Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃ rowBasis : (u : Idx) → Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
      ∀ inverseBound gain : ℝ, 0 ≤ inverseBound → 0 ≤ gain → ∃ fee > 0,
      ∀ stage : ℕ, ∀ par : PhysicalFeedbackParameters n stage,
      ∀ h : ℝ, 0 < h → h ≤ 1 → h ^ (par.η / 2) < ε₀ →
      let radius := r * h ^ par.β
      let ref := h ^ (blockExponent stage + 2 * par.β)
      ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M} {i₁ i₂ : «ι»} {xm₁ xm₂ : M}
        (R₁ : OriginalSpatialSiteRoom (h := qFrame) site i₁ j₀ met (nativeRadialLaws (ordinaryLaw i₁))
          (nativeRadialBodies (ordinaryBody i₁)) radius xm₁)
        (R₂ : OriginalSpatialSiteRoom (h := qFrame) site i₂ j₀ met (nativeRadialLaws (ordinaryLaw i₂))
          (nativeRadialBodies (ordinaryBody i₂)) radius xm₂)
        (tr₁ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₁ true)
        (tr₂ : OriginalRadialRoomTrace (δ₁ := δ₁) bank R₂ true)
        (j : Fin R₁.packet.count) (k : Fin R₂.packet.count),
      let A := tr₁.registered_sheet (anchors := bank) j
      let B₂ := tr₂.registered_sheet (anchors := bank) k
      ∀ z₁ ∈ R₁.packet.window, ∀ z₂ ∈ R₂.packet.window,
      ∀ (L : StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model), ‖L.symm.toContinuousLinearMap‖ ≤ inverseBound →
      ∀ (arity₁ : Fin R₁.packet.count → ℕ) (arity₂ : Fin R₂.packet.count → ℕ)
        (shape₁ : R₁.packet.arity = fun j => arity₁ j + 1)
        (shape₂ : R₂.packet.arity = fun j => arity₂ j + 1),
      ∀ {Key : Type*} [DecidableEq Key] (word : Key →₀ ℤ) (wave : Key → ℝ),
        (∑ l ∈ word.support, |(word l : ℝ)|) ≤ 4 →
        (∀ l ∈ word.support, ref ≤ wave l ∧ wave l ≤ h ^ (blockExponent stage)) →
        ∀ a ∈ word.support, ∀ b ∈ word.support, a ≠ b →
        let coeff := fun l => (word l : ℝ) * (ref / wave l)
        let raw₁ := frozen_mean_jet R₁.normal (A.frozen.mark, A.frozen.action) z₁
        let idx : Idx := ⟨i₁, true, A.live.room, A.live.center⟩
        let rows := fun l => rankQKernelGraph ((templ idx).nominatedShape A.live.center) raw₁.2.1 (rowBasis idx l)
        let f₁ := twoScheduleMomentFrequency A z₁ arity₁ shape₁
        let f₂ := fun θ => L (twoScheduleMomentFrequency B₂ z₂ arity₂ shape₂ θ)
        ∀ shift : StrongDual ℝ Model,
          ((radialMomentHaar arity₁).prod (radialMomentHaar arity₂)).real
            {x | |(nativeRegisteredPencilMatrix j₀ (β idx) rows
              (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ gain * h ^ par.detLoss} ≤
            ((radialOtherSheetMass arity₁ j).toReal * (radialOtherSheetMass arity₂ k).toReal) *
              (fee * h ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)) := by
  classical
  intro Idx templ
  obtain ⟨ε₀, hε, m₀, d₀, hm, hd, he, β₀, basis, menu⟩ :=
    OriginalTerminalTemplates.registered_room_pair_cost (book := cbk) (anchors := bank)
      windows (fun _ _ _ => inferInstance) (fun _ _ _ => nativeSamplingUnitBall_compact _) rp spatial
  refine ⟨ε₀, hε, m₀, d₀, hm, hd, he, β₀, basis, ?_⟩
  intro inverseBound gain nonneg gainNonnegative
  obtain ⟨fee, hfee, applyPrice⟩ := menu inverseBound gain nonneg gainNonnegative
  refine ⟨fee, hfee, ?_⟩
  intro stage par h hp one thin radius ref site i₁ i₂ xm₁ xm₂ R₁ R₂ tr₁ tr₂ j k A B₂
    z₁ h₁ z₂ h₂ L hL arity₁ arity₂ shape₁ shape₂ Key inst word wave mass hband a ha b hb _ne
    coeff raw₁ idx rows f₁ f₂ shift
  let ρ₀ := h ^ (2 * par.β)
  have magnitudes := (twoSchedule_band_coefficients hp one word mass wave hband).1
  have paid := applyPrice stage par h hp one thin R₁ R₂ tr₁ tr₂ j k z₁ h₁ z₂ h₂ L hL
    shift (coeff a) (coeff b) ρ₀ (Real.rpow_pos_of_pos hp _) (magnitudes a ha).2.2.1 (magnitudes b hb).2.2.1
  let event : Set ((nativeRadialBodies (ordinaryBody i₁) (R₁.packet.sheet j) (R₁.packet.arity j)) ×
      (nativeRadialBodies (ordinaryBody i₂) (R₂.packet.sheet k) (R₂.packet.arity k))) := {u |
    let u₁ := nativeRadialSourceSplit _ (A.take u.1).val
    let u₂ := nativeRadialSourceSplit _ (B₂.take u.2).val
    let raw₂ := frozen_mean_jet R₂.normal (B₂.frozen.mark, B₂.frozen.action) z₂
    |(nativeRegisteredPencilMatrix j₀ (β₀ idx) rows
      (shift + ((1 + radius * (u₁.2 + 1 / 2)) * coeff a) • A.live.directionAt (book := cbk) raw₁ radius u₁.1 +
        ((1 + radius * (u₂.2 + 1 / 2)) * coeff b) • L (B₂.live.directionAt (book := cbk) raw₂ radius u₂.1))).det| ≤
      gain * ρ₀ ^ n * h ^ par.η}
  have proj := material_radial_moment_pair_price R₁.packet.sheet R₂.packet.sheet
    R₁.packet.arity arity₁ R₂.packet.arity arity₂ shape₁ shape₂ j k event
  have power : gain * ρ₀ ^ n * h ^ par.η = gain * h ^ par.detLoss := by
    dsimp only [ρ₀, PhysicalFeedbackParameters.detLoss]
    rw [← Real.rpow_mul_natCast hp.le, mul_assoc, ← Real.rpow_add hp]
    congr 2 <;> ring
  let angle₁ := radialMomentCommonRead R₁.packet.sheet R₁.packet.arity arity₁ shape₁
  let angle₂ := radialMomentCommonRead R₂.packet.sheet R₂.packet.arity arity₂ shape₂
  let key₁ := R₁.packet.key j ∘ angle₁
  let key₂ := R₂.packet.key k ∘ angle₂
  have same : {x : radialMomentBody arity₁ × radialMomentBody arity₂ |
      |(nativeRegisteredPencilMatrix j₀ (β₀ idx) rows
        (shift + coeff a • f₁ x.1 + coeff b • f₂ x.2)).det| ≤ gain * h ^ par.detLoss} =
      Prod.map key₁ key₂ ⁻¹' event := by
    ext x
    simp only [event, Set.mem_preimage, Set.mem_setOf_eq, Prod.map_apply, f₁, f₂,
      twoScheduleMomentFrequency, map_smul, smul_smul, mul_comm (coeff a), mul_comm (coeff b),
      power, key₁, key₂, angle₁, angle₂, Function.comp_apply]
  rw [same]
  exact proj.trans (mul_le_mul_of_nonneg_left paid
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))

/-- **END-TO-END JOINT PRE-STAGE-0 TWO-SCHEDULE PACKET ELECTION (`Left ⊕ Right`)**:
Generalizes `CriticalEmbedding.lean:2227` (`exists_charged_mixed_grid_packets`) to TWO INDEPENDENT
refinement schedules `(levelsL, stepL, E_L, R_L, traceL)` and `(levelsR, stepR, E_R, R_R, traceR)`
sharing ONE `site` and ONE approved `par : PhysicalFeedbackParameters n stage` (with
`levelsL = (refinement_depth stage).choose` and `levelsR = stage2RefinementDepth stage`),
producing `(packetL, packetR)` jointly BEFORE Stage 0 that satisfy:
1. Ordinary ratio avoidance on EVERY `a : KeyL ⊕ KeyR` with `a ∈ zone a`, AND
2. Exact existential mixed determinant lower bound
   `gain * h₀ ^ par.detLoss < |(nativeRegisteredPencilMatrix j₀ (β (idx a)) (rowsAt a) (∑ k ∈ full.support, ((full k : ℝ) * (ref / wave k)) • rf a k (draw k))).det|`
   for EVERY local mixed word `full : (KeyL ⊕ KeyR) →₀ ℤ` (Left-Left, Right-Right, AND Left-Right)!
The LLL inequality `Real.exp 1 * (cost₁ / reserve + cost₂ / reserve^2) * ((4 * (82 * (mL + mR)^4) : ℕ) + 1 : ℝ) < 1`
is discharged unconditionally by `calibrated_twoSchedule_quartic_cluster_entry`! -/
theorem exists_twoSchedule_registered_pencil_packets
    {cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g) (spray := spray)
      (fields := fields) j₀ basis₀ chart met eb (fun i => ordinaryLaw i) (fun i => ordinaryBody i) r}
    {δ₁ : ℝ} {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
    (bank : cbk.Anchors δ₁ δpos δsmall)
    (windows : ∀ i side room, (cbk.template i side room).QuadraticWindows)
    (rp : 0 < r) (spatial : 2 ≤ n)
    (sheetsL sheetsR arityCap : ℕ) (inverseBound gain : ℝ)
    (boundOne : 1 ≤ inverseBound) (gainNN : 0 ≤ gain) :
    let Idx := Σ i : «ι», Σ side : Bool, Σ room : cbk.rooms i side, (cbk.template i side room).centers
    let templ := fun u : Idx => cbk.template u.1 u.2.1 u.2.2.1
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ m₀ dᵥ : ℕ, 0 < m₀ ∧ 0 < dᵥ ∧
    let exponent := min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ)))
    0 < exponent ∧ ∃ β : Idx → Basis (Fin n) ℝ (StrongDual ℝ Model),
      ∃ rowBasis : (u : Idx) → Basis (Fin n) ℝ ((templ u).nominatedShape u.2.2.2).ker,
      ∃ single pair : ℝ≥0,
      ∀ stage levelsL levelsR : ℕ, 0 < levelsL → 0 < levelsR →
      ∀ par : PhysicalFeedbackParameters n stage,
      ∀ {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}, site.amplitude ^ (par.η / 2) < ε₀ →
      let h₀ := site.amplitude
      let ref := h₀ ^ (blockExponent stage + 2 * par.β)
      ∀ (ownL ownR : M → «ι»)
        (R_L : ∀ p : M, OriginalSpatialSiteRoom (h := qFrame) site (ownL p) j₀ met
          (nativeRadialLaws (ordinaryLaw (ownL p))) (nativeRadialBodies (ordinaryBody (ownL p)))
          (r * h₀ ^ par.β) p)
        (E_L : ReachedGaussianPartition R_L)
        (traceL : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R_L p) true)
        (R_R : ∀ p : M, OriginalSpatialSiteRoom (h := qFrame) site (ownR p) j₀ met
          (nativeRadialLaws (ordinaryLaw (ownR p))) (nativeRadialBodies (ordinaryBody (ownR p)))
          (r * h₀ ^ par.β) p)
        (E_R : ReachedGaussianPartition R_R)
        (traceR : ∀ p, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R_R p) true)
        (wL wR : ℝ)
        (bumpsL : E_L.PhysicalBumps R_L wL) (widthsL : ∀ x, E_L.width x ≤ 16 * wL)
        (bumpsR : E_R.PhysicalBumps R_R wR) (widthsR : ∀ x, E_R.width x ≤ 16 * wR)
        (stepL : Fin levelsL → Pos) (stepR : Fin levelsR → Pos)
        (degreeL slotsL degreeR slotsR : ℕ) (reserve : ℝ≥0),
        0 < reserve →
        (∀ i : ↥E_L.labels, (R_L i.val).packet.count ≤ sheetsL) →
        (∀ i : ↥E_R.labels, (R_R i.val).packet.count ≤ sheetsR) →
        ∀ (arityL : ∀ i : ↥E_L.labels, Fin (R_L i.val).packet.count → ℕ)
          (arityR : ∀ i : ↥E_R.labels, Fin (R_R i.val).packet.count → ℕ)
          (shapeL : ∀ i, (R_L i.val).packet.arity = fun j => arityL i j + 1)
          (shapeR : ∀ i, (R_R i.val).packet.arity = fun j => arityR i j + 1),
          (∀ i j, arityL i j ≤ arityCap) → (∀ i j, arityR i j ≤ arityCap) →
          (∀ i, RadialMomentStrata (arityL i) degreeL slotsL reserve) →
          (∀ i, RadialMomentStrata (arityR i) degreeR slotsR reserve) →
        ∀ halo : ℝ, 0 ≤ halo → halo ≤ wL → halo ≤ wR →
        let SitesL := fun t : Fin levelsL => Σ i : ↥E_L.labels, E_L.chargedGridIndex R_L i (stepL t)
        let SitesR := fun t : Fin levelsR => Σ i : ↥E_R.labels, E_R.chargedGridIndex R_R i (stepR t)
        let KeyL := Σ t : Fin levelsL,
          Σ i : ↥E_L.labels, E_L.chargedGridIndex R_L i (stepL t) × Fin slotsL
        let KeyR := Σ t : Fin levelsR,
          Σ i : ↥E_R.labels, E_R.chargedGridIndex R_R i (stepR t) × Fin slotsR
        let Key := KeyL ⊕ KeyR
        let centers : Key → Model := Sum.elim
          (fun a => physicalLatticeSite (stepL a.1 : ℝ) a.2.2.1.2.val)
          (fun b => physicalLatticeSite (stepR b.1 : ℝ) b.2.2.1.2.val)
        let owner : Key → «ι» := Sum.elim (fun a => ownL a.2.1.val) (fun b => ownR b.2.1.val)
        let anchor : Key → M := Sum.elim (fun a => a.2.1.val) (fun b => b.2.1.val)
        let R_of : ∀ a : Key, OriginalSpatialSiteRoom (h := qFrame) site (owner a) j₀ met
          (nativeRadialLaws (ordinaryLaw (owner a))) (nativeRadialBodies (ordinaryBody (owner a)))
          (r * h₀ ^ par.β) (anchor a) := fun a => match a with
            | .inl aL => R_L aL.2.1.val
            | .inr aR => R_R aR.2.1.val
        let tr_of : ∀ a : Key, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R_of a) true := fun a => match a with
            | .inl aL => traceL aL.2.1.val
            | .inr aR => traceR aR.2.1.val
        let ticket : ∀ a : Key, Fin (R_of a).packet.count := fun a => match a with
            | .inl aL => aL.2.2.1.1
            | .inr aR => aR.2.2.1.1
        let arity_of : ∀ a : Key, Fin (R_of a).packet.count → ℕ := fun a => match a with
            | .inl aL => arityL aL.2.1
            | .inr aR => arityR aR.2.1
        let shape_of : ∀ a : Key, (R_of a).packet.arity = fun j => arity_of a j + 1 := fun a => match a with
            | .inl aL => shapeL aL.2.1
            | .inr aR => shapeR aR.2.1
        let zone := chargedVisibleClusterZone site.chart owner centers
          (fun a => (R_of a).packet.window) halo
        let refPt := fun a k : Key => (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
        let reading := fun a : Key => (tr_of a).registered_sheet (anchors := bank) (ticket a)
        let idxAt := fun a : Key => (⟨owner a, true, (reading a).live.room, (reading a).live.center⟩ : Idx)
        let rowsAt := fun a : Key => fun l =>
          let rawA := frozen_mean_jet (R_of a).normal ((reading a).frozen.mark, (reading a).frozen.action) (refPt a a)
          rankQKernelGraph ((templ (idxAt a)).nominatedShape (reading a).live.center) rawA.2.1 (rowBasis (idxAt a) l)
        let ratio : ∀ a : Key, radialMomentBody (arity_of a) → ℝ := fun a =>
          (R_of a).packet.fieldRatio (ticket a) (centers a) ∘
            (R_of a).packet.key (ticket a) ∘
            radialMomentCommonRead (R_of a).packet.sheet (R_of a).packet.arity (arity_of a) (shape_of a)
        let wave : Key → ℝ := Sum.elim
          (fun a => (bandWidth par levelsL h₀ (a.1.val + 1)) ^ 2)
          (fun b => (bandWidth par levelsR h₀ (b.1.val + 1)) ^ 2)
        let roomCap := materialClusterRoomPrice (n := n) M «ι»
        let mL := ⌈∑ t : Fin levelsL, ((roomCap * sheetsL * slotsL : ℕ) : ℝ) *
          (2 * (halo / (stepL t : ℝ)) + 5) ^ n⌉₊
        let mR := ⌈∑ t : Fin levelsR, ((roomCap * sheetsR * slotsR : ℕ) : ℝ) *
          (2 * (halo / (stepR t : ℝ)) + 5) ^ n⌉₊
        let cost₁ := (single : ℝ) * h₀ ^ (par.η - par.β)
        let cost₂ := (pair : ℝ) * h₀ ^ (exponent * par.η - 2 * (dᵥ : ℝ) * par.β)
        Real.exp 1 * (cost₁ / reserve + cost₂ / (reserve : ℝ) ^ 2) *
          ((4 * (82 * (mL + mR) ^ 4) : ℕ) + 1 : ℝ) < 1 →
        ∀ (coord : Key → Key → StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model),
        let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ Model)
        let chartRead := fun a k => if a = k then idv else
          if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ inverseBound then coord a k else idv
        let rf : ∀ a k : Key, radialMomentBody (arity_of k) → StrongDual ℝ Model := fun a k =>
          if refPt a k ∈ (R_of k).packet.window then
            fun t => chartRead a k (twoScheduleMomentFrequency (reading k) (refPt a k) (arity_of k) (shape_of k) t)
          else fun _ => 0
        ∃ (packetL : ∀ t : Fin levelsL, ∀ v : SitesL t,
            RadialFixedMomentPacket (arityL v.1) degreeL slotsL)
          (packetR : ∀ t : Fin levelsR, ∀ v : SitesR t,
            RadialFixedMomentPacket (arityR v.1) degreeR slotsR),
          let draw : ∀ a : Key, radialMomentBody (arity_of a) := fun a => match a with
            | .inl aL => (packetL aL.1 ⟨aL.2.1, aL.2.2.1⟩).rule.node aL.2.2.2
            | .inr aR => (packetR aR.1 ⟨aR.2.1, aR.2.2.1⟩).rule.node aR.2.2.2
          (∀ a, a ∈ zone a → draw a ∉ spectralFailure (ratio a) (h₀ ^ par.η)) ∧
          ∀ full : Key →₀ ℤ, 2 ≤ full.support.card → (∑ a ∈ full.support, |(full a : ℝ)|) ≤ 4 →
            (∀ a ∈ full.support, ∀ b ∈ full.support, b ∈ zone a) →
            ∃ a ∈ full.support,
              let coeff := fun k : Key => (full k : ℝ) * (ref / wave k)
              gain * h₀ ^ par.detLoss < |(nativeRegisteredPencilMatrix j₀ (β (idxAt a)) (rowsAt a)
                (∑ k ∈ full.support, coeff k • rf a k (draw k))).det| := by
  classical
  intro Idx templ
  obtain ⟨ε₀, hε, m₀, dᵥ, hm, hd, hexp, β, rowBasis, hWordPrice⟩ :=
    twoSchedule_registered_moment_word_cost bank windows rp spatial
  obtain ⟨fee, hfee, hPair⟩ := hWordPrice inverseBound gain (zero_le_one.trans boundOne) gainNN
  obtain ⟨sheetMass, massOne, upper⟩ := finite_radial_sheet_masses (max sheetsL sheetsR) arityCap
  let single : ℝ≥0 := (sheetMass * (bank.ordinaryRatioBudget / r)).toNNReal
  let pair : ℝ≥0 := ((sheetMass * sheetMass) * fee).toNNReal
  refine ⟨ε₀, hε, m₀, dᵥ, hm, hd, hexp, β, rowBasis, single, pair, ?_⟩
  intro stage levelsL levelsR posL posR par site thin h₀ ref ownL ownR
    R_L E_L traceL R_R E_R traceR wL wR bumpsL widthsL bumpsR widthsR stepL stepR
    degreeL slotsL degreeR slotsR reserve reservePos countL countR arityL arityR shapeL shapeR
    withinL withinR strataL strataR halo haloNN haloL haloR
    SitesL SitesR KeyL KeyR Key centers owner anchor R_of tr_of ticket arity_of shape_of
    zone refPt reading idxAt rowsAt ratio wave roomCap mL mR cost₁ cost₂ hLLL
    coord idv chartRead rf
  let pow₁ := h₀ ^ (par.η - par.β)
  let pow₂ := h₀ ^ (min (1 / (2 * (m₀ : ℝ))) (1 / (4 * (n : ℝ))) * par.η - 2 * (dᵥ : ℝ) * par.β)
  have p₁ : 0 ≤ pow₁ := Real.rpow_nonneg site.positive.le _
  have p₂ : 0 ≤ pow₂ := Real.rpow_nonneg site.positive.le _
  let one : ℝ≥0 := ⟨cost₁, mul_nonneg single.property p₁⟩
  let two : ℝ≥0 := ⟨cost₂, mul_nonneg pair.property p₂⟩
  have hCountAll (a : Key) : (R_of a).packet.count ≤ max sheetsL sheetsR := by
    cases a with
    | inl aL => exact (countL aL.2.1).trans (le_max_left _ _)
    | inr aR => exact (countR aR.2.1).trans (le_max_right _ _)
  have hWithinAll (a : Key) (j : Fin (R_of a).packet.count) : arity_of a j ≤ arityCap := by
    cases a with
    | inl aL => exact withinL aL.2.1 j
    | inr aR => exact withinR aR.2.1 j
  have hWaveBand (a : Key) : ref ≤ wave a ∧ wave a ≤ h₀ ^ (blockExponent stage) := by
    cases a with
    | inl aL => exact twoSchedule_bandWidth_sq_bounds par posL site.positive site.small aL.1.isLt
    | inr aR => exact twoSchedule_bandWidth_sq_bounds par posR site.positive site.small aR.1.isLt
  have hMeas (a k : Key) : Measurable (rf a k) := by
    by_cases vis : refPt a k ∈ (R_of k).packet.window
    · simpa only [rf, if_pos vis] using
        (chartRead a k).continuous.measurable.comp
          (twoScheduleMomentFrequency_measurable (reading k) (refPt a k) vis (arity_of k) (shape_of k))
    · simp only [rf, if_neg vis]
      exact measurable_const
  have hOrd (a : Key) :
      (radialMomentHaar (arity_of a)).real (spectralFailure (ratio a) (h₀ ^ par.η)) ≤ one := by
    have centerIn : centers a ∈ (R_of a).packet.window := by
      cases a with
      | inl aL =>
        apply (R_L aL.2.1.val).subset
        apply ((E_L.buffer aL.2.1.val).2 ?_).1
        exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) (stepL aL.1) _).mp aL.2.2.1.2.property
      | inr aR =>
        apply (R_R aR.2.1.val).subset
        apply ((E_R.buffer aR.2.1.val).2 ?_).1
        exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) (stepR aR.1) _).mp aR.2.2.1.2.property
    have paid := (tr_of a).ordinary_moment_word_cost (bank := bank) par site.positive site.small rp
      (ticket a) (arity_of a) (shape_of a) (centers a) centerIn
    have hmass := (upper (arity_of a) (hCountAll a) (hWithinAll a) (ticket a)).1
    have hq : 0 ≤ bank.ordinaryRatioBudget / r :=
      div_nonneg (zero_le_one.trans bank.ordinaryRatioBudget_spec.1) rp.le
    exact paid.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hmass hq).trans (Real.le_coe_toNNReal _)) p₁)
  have hPairTest (s : Fin 4 → Fin 3) (letters : Fin 4 → Key)
      (ok : (some s, letters) ∈ registeredClusterTests zone) :
      let word := quarticOccurrenceWord s letters
      let c := fun i => (word i : ℝ) * (ref / wave i)
      ∃ a ∈ word.support, ∃ b ∈ word.support, a ≠ b ∧ ∀ shift : StrongDual ℝ Model,
        ((radialMomentHaar (arity_of a)).prod (radialMomentHaar (arity_of b))).real
          {x | |(nativeRegisteredPencilMatrix j₀ (β (idxAt a)) (rowsAt a)
            (shift + c a • rf a a x.1 + c b • rf a b x.2)).det| ≤ gain * h₀ ^ par.detLoss} ≤ two := by
    intro word c
    have multiple : 1 < word.support.card := (Finset.mem_filter.mp ok).2.2
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp multiple
    have visible (l k : Key) (hl : l ∈ word.support) (hk : k ∈ word.support) :
        refPt l k ∈ (R_of k).packet.window := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support s letters hl)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (quarticOccurrenceWord_support s letters hk)
      exact (Finset.mem_filter.mp ((Finset.mem_filter.mp ok).2.1 i j)).2.2.1
    have va := visible a a ha ha
    have vb := visible a b ha hb
    have capped : ‖(chartRead a b).symm.toContinuousLinearMap‖ ≤ inverseBound := by
      dsimp only [chartRead]
      rw [if_neg hne]
      split
      · assumption
      · exact (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := StrongDual ℝ Model)).trans boundOne
    refine ⟨a, ha, b, hb, hne, fun shift => ?_⟩
    have sold := hPair stage par h₀ site.positive site.small thin
      (R_of a) (R_of b) (tr_of a) (tr_of b) (ticket a) (ticket b)
      (refPt a a) va (refPt a b) vb (chartRead a b) capped
      (arity_of a) (arity_of b) (shape_of a) (shape_of b)
      word wave (twoSchedule_four_occurrences_mass s letters)
      (fun l _ => hWaveBand l) a ha b hb hne shift
    have aCap := (upper (arity_of a) (hCountAll a) (hWithinAll a) (ticket a)).1
    have bCap := (upper (arity_of b) (hCountAll b) (hWithinAll b) (ticket b)).1
    have hprod := mul_le_mul aCap bCap ENNReal.toReal_nonneg (zero_le_one.trans massOne)
    have hsame :
        ((radialMomentHaar (arity_of a)).prod (radialMomentHaar (arity_of b))).real
          {x | |(nativeRegisteredPencilMatrix j₀ (β (idxAt a)) (rowsAt a)
            (shift + c a • rf a a x.1 + c b • rf a b x.2)).det| ≤ gain * h₀ ^ par.detLoss} ≤
          ((radialOtherSheetMass (arity_of a) (ticket a)).toReal *
            (radialOtherSheetMass (arity_of b) (ticket b)).toReal) * (fee * pow₂) := by
      simpa only [rf, if_pos va, if_pos vb, chartRead, if_pos rfl, idv,
        ContinuousLinearEquiv.refl_apply, c, idxAt, rowsAt, pow₂] using sold
    refine hsame.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hprod hfee.le).trans (Real.le_coe_toNNReal _)) p₂
  have hWinEq : (fun a : Key => (R_of a).packet.window) =
      Sum.elim (fun a : KeyL => (R_L a.2.1.val).packet.window)
        (fun b : KeyR => (R_R b.2.1.val).packet.window) := by
    funext a; cases a <;> rfl
  have hZoneEq : zone = chargedVisibleClusterZone site.chart owner centers
      (Sum.elim (fun a : KeyL => (R_L a.2.1.val).packet.window)
        (fun b : KeyR => (R_R b.2.1.val).packet.window)) halo := by
    simp only [zone, hWinEq]
  let Θ_elim : Key → Type _ := Sum.elim (fun a => radialMomentBody (arityL a.2.1))
    (fun b => radialMomentBody (arityR b.2.1))
  have hDraw := twoSchedule_visible_pencil_tests_of_joint_draw
    R_L E_L R_R E_R wL wR bumpsL widthsL bumpsR widthsR stepL stepR
    degreeL slotsL sheetsL degreeR slotsR sheetsR reserve
    countL countR arityL arityR shapeL shapeR reservePos strataL strataR
    halo haloNN haloL haloR
    (fun a => β (idxAt a)) rowsAt
    (fun a => match a with
      | .inl aL => ratio (.inl aL)
      | .inr aR => ratio (.inr aR))
    (fun a b => match b with
      | .inl bL => rf a (.inl bL)
      | .inr bR => rf a (.inr bR))
    wave ref (h₀ ^ par.η) (gain * h₀ ^ par.detLoss) one two
    (fun a b => by cases b <;> exact hMeas a _)
    (fun a => by cases a <;> exact hOrd _)
    (fun s l ok => by
      have ok' : (some s, l) ∈ registeredClusterTests zone := hZoneEq ▸ ok
      obtain ⟨a, ha, b, hb, hne, hbd⟩ := hPairTest s l ok'
      refine ⟨a, ha, b, hb, hne, fun shift => ?_⟩
      cases a <;> cases b <;> exact hbd shift)
    hLLL
  obtain ⟨packetL, packetR, hOrdOut, hWordOut⟩ := hDraw
  refine ⟨packetL, packetR, ?_, ?_⟩
  · intro a ha
    have ha' := hZoneEq ▸ ha
    have h := hOrdOut a ha'
    cases a <;> exact h
  · intro full hmany hmass hvis
    have hvis' : ∀ a ∈ full.support, ∀ b ∈ full.support,
        b ∈ chargedVisibleClusterZone site.chart owner centers
          (Sum.elim (fun a : KeyL => (R_L a.2.1.val).packet.window)
            (fun b : KeyR => (R_R b.2.1.val).packet.window)) halo a :=
      fun a ha b hb => hZoneEq ▸ hvis a ha b hb
    obtain ⟨a, ha, hdet⟩ := hWordOut full hmany hmass hvis'
    refine ⟨a, ha, ?_⟩
    convert hdet using 4
    apply Finset.sum_congr rfl
    intro k _
    cases k <;> rfl

end TwoScheduleChargedPackets

#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleJointLLL.twoSchedule_bandWidth_sq_bounds
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleJointLLL.twoSchedule_band_coefficients
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleJointLLL.card_option_fin4_fin3
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleJointLLL.exists_twoSchedule_quartic_cluster_sampling_entry
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleJointLLL.calibrated_twoSchedule_quartic_cluster_entry
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleJointLLL.twoSchedule_joint_radial_moment_grids
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleJointLLL.twoSchedule_registered_radial_moment_subzones
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleJointLLL.twoSchedule_registered_visible_radial_moment_grids
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleJointLLL.twoSchedule_visible_pencil_tests_of_joint_draw
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleJointLLL.twoScheduleMomentFrequency
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleJointLLL.twoScheduleMomentFrequency_measurable
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleJointLLL.twoSchedule_registered_moment_word_cost
#print axioms CriticalEmbedding.Feedback.Neon2TwoScheduleJointLLL.exists_twoSchedule_registered_pencil_packets

end CriticalEmbedding.Feedback.Neon2TwoScheduleJointLLL
