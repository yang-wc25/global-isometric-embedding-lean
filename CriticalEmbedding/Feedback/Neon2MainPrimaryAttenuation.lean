import CriticalEmbedding.Feedback.Neon2LetterAttenuation
import CriticalEmbedding.Endpoint.GaussianGrowingTail
import CriticalEmbedding.Convergence.PhysicalFixedMomentPrimary
import CriticalEmbedding.Convergence.PhysicalPrimaryGrowingProfiles

/-!
# Primary Gaussian Leaf Attenuation (`Neon2MainPrimaryAttenuation`)

Ultra-lightweight zero-`Coefficients/` leaf producer upgrading standard `observedVelocityWindow`
into arbitrary-order, arbitrary-moment `LetterAttenuatedVelocityWindow` for BOTH Band-0 `U`
and Band-1 `P₀` with **ZERO extra rate loss**:

1. **`letterAttenuatedVelocityWindow_of_observed_and_singleMode`**:
   For any primary weight `W` with injective single-letter labels `W.label a = Finsupp.single (keyOf a) 1`,
   upgrades any `L.observedVelocityWindow W o N ell rate τ prior z` into
   `∀ key : Reg, LetterAttenuatedVelocityWindow L W o N P ell rate τ prior keyOwner keyCenter keyScale key C_att z`
   by clamping the unique matching mode's fee via `min (fees (some a)) f_a` (and `0` off its support
   via `fullIntegerVelocityOperators_zero_off_positions`), preserving `∑ fees' ≤ ∑ fees` identically.
2. **`letterAttenuatedVelocityWindow_of_observed_and_nativeSlow`**:
   Combines (1) with `returnedVelocity_at_observer` and `atlas.integerPacketTransitionCost_spec`,
   reducing `LetterAttenuatedVelocityWindow` at every observer chart `o` to each mode's own native
   chart `keyOwner (keyOf a)` (where `keyAttenWeight = 1 + dist x c / d` verbatim).
3. **`gaussianSlowPair_attenuated_at_offset`**:
   Uses `gaussian_envelope_forcingJet_at_offset n (P + D + 1) N` to prove the exact
   `(1 + ‖y‖) ^ (-P)` attenuated `ForcingJet N oneWidth univ {y}` bound on `gaussianSlowPair ξ a b d`,
   which directly combines with `forcingJet_of_normalized_offset` and `fixedGaussianMaterial_slow_read`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Manifold IsManifold Bundle Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainPrimaryAttenuation

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Feedback.Neon2LetterAttenuation

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

private def oneWidth : Pos := ⟨1, zero_lt_one⟩

section SingleModeAttenuationUpgrade

private lemma single_letter_attenuated_sum_le
    {N : ℕ} {K : Type*} [DecidableEq K]
    (keyOf : Fin N → K) (hInj : Injective keyOf)
    (lab : Fin N → K →₀ ℤ) (hLab : ∀ a, lab a = Finsupp.single (keyOf a) 1)
    (key : K) (w : ℝ) (f : Fin N → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hEach : ∀ a, key ∈ (lab a).support → w * f a ≤ B) :
    w * (∑ a ∈ Finset.univ.filter (fun a : Fin N => key ∈ (lab a).support), f a) ≤ B := by
  classical
  by_cases hex : ∃ a : Fin N, keyOf a = key
  · obtain ⟨a, rfl⟩ := hex
    have hFilt : Finset.univ.filter (fun b : Fin N => keyOf a ∈ (lab b).support) = {a} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hLab b]
      constructor
      · intro hb
        exact hInj (Finset.mem_singleton.mp (Finsupp.support_single_subset hb)).symm
      · rintro rfl
        exact Finsupp.mem_support_iff.mpr (by simp)
    rw [hFilt, Finset.sum_singleton]
    exact hEach a (by rw [hLab a]; exact Finsupp.mem_support_iff.mpr (by simp))
  · have hFilt : Finset.univ.filter (fun b : Fin N => key ∈ (lab b).support) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun b _ hb =>
        hex ⟨b, (Finset.mem_singleton.mp (Finsupp.support_single_subset (by rwa [hLab b] at hb))).symm⟩
    rw [hFilt, Finset.sum_empty, mul_zero]
    exact hB

universe uM uI

variable {n : ℕ} {M : Type uM} {«ι» : Type uI}
  [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [Fintype «ι»]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- **Universal Zero-Loss Single-Mode Upgrade (`letterAttenuatedVelocityWindow_of_observed_and_singleMode`)**:
Given `L.observedVelocityWindow W o N ell rate τ prior z` for a primary weight `W` with injective
single-letter labels `W.label a = Finsupp.single (keyOf a) 1`, if every active mode `a` (whose
support contains `(L.chart o).symm z`) admits a single-mode attenuated `ForcingJet N ell O_a {z}`
with `(keyAttenWeight ...)^P * f_a ≤ C_att * rate.value`, then `W` satisfies
`LetterAttenuatedVelocityWindow` for EVERY `key : Reg` with the **EXACT SAME** `rate`! -/
theorem letterAttenuatedVelocityWindow_of_observed_and_singleMode
    (L : MixedPhysicalSite Reg «ι» n M) (W : Weight)
    (o : «ι») (N P : ℕ) (ell : Pos) (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos)
    (C_att : ℝ) (hCatt : 0 ≤ C_att) (z : X) (hzTgt : z ∈ (L.chart o).target)
    (hobs : L.observedVelocityWindow W o N ell rate τ prior z)
    (keyOf : Fin W.weight.count → Reg) (hInj : Injective keyOf)
    (hLab : ∀ a, W.label a = Finsupp.single (keyOf a) 1)
    (hSingle : ∀ a : Fin W.weight.count,
      (L.chart o).symm z ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) →
      let tab := WeightCarrierTable.integer W.weight W.label (L.phase o) (L.wavelength o)
      ∃ (O_a : Set X) (f_a : ℝ), IsOpen O_a ∧ z ∈ O_a ∧ 0 ≤ f_a ∧
        ForcingJet N ell O_a {z} (fun y => (fullIntegerVelocityOperators tab (L.chart o) y (some a)).1) f_a ∧
        ForcingJet N ell O_a {z} (fun y => (fullIntegerVelocityOperators tab (L.chart o) y (some a)).2) f_a ∧
        (keyAttenWeight L keyOwner keyCenter keyScale (keyOf a) ((L.chart o).symm z)) ^ P * f_a ≤
          C_att * rate.value L.amplitude L.δ τ prior) :
    ∀ key : Reg, LetterAttenuatedVelocityWindow L W o N P ell rate τ prior
      keyOwner keyCenter keyScale key C_att z := by
  classical
  intro key
  obtain ⟨O, fees, hOopen, hzO, hOtgt, htab, hpays⟩ := hobs
  let tab := WeightCarrierTable.integer W.weight W.label (L.phase o) (L.wavelength o)
  have hδpos : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  have hRateNN : 0 ≤ C_att * rate.value L.amplitude L.δ τ prior :=
    mul_nonneg hCatt (rate.value_nonneg L.positive.le hδpos.le τ prior)
  by_cases hex : ∃ a : Fin W.weight.count, keyOf a = key
  · obtain ⟨a, haKey⟩ := hex
    have hUnique : ∀ b : Fin W.weight.count, key ∈ (W.label b).support → b = a := by
      intro b hb
      rw [hLab b] at hb
      have hkb : key = keyOf b := Finset.mem_singleton.mp (Finsupp.support_single_subset hb)
      exact hInj (hkb.symm.trans haKey.symm)
    -- Obtain a single-mode attenuated bound `(O_a, f_a)` on `a` (zero if `z` is off `a`'s support).
    have hMode : ∃ (O_a : Set X) (f_a : ℝ), IsOpen O_a ∧ z ∈ O_a ∧ 0 ≤ f_a ∧
        ForcingJet N ell O_a {z} (fun y => (fullIntegerVelocityOperators tab (L.chart o) y (some a)).1) f_a ∧
        ForcingJet N ell O_a {z} (fun y => (fullIntegerVelocityOperators tab (L.chart o) y (some a)).2) f_a ∧
        (keyAttenWeight L keyOwner keyCenter keyScale key ((L.chart o).symm z)) ^ P * f_a ≤
          C_att * rate.value L.amplitude L.δ τ prior := by
      by_cases hIn : (L.chart o).symm z ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a)
      · obtain ⟨O_a, f_a, hOa, hzOa, hf0, hj1, hj2, hatt⟩ := hSingle a hIn
        rw [haKey] at hatt
        exact ⟨O_a, f_a, hOa, hzOa, hf0, hj1, hj2, hatt⟩
      · let B := tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a)
        have hBclosed : IsClosed B := (isClosed_tsupport _).union (isClosed_tsupport _)
        have hNear := (L.chart o).continuousAt_symm hzTgt (hBclosed.isOpen_compl.mem_nhds hIn)
        obtain ⟨O_a, hSub, hOa, hzOa⟩ := _root_.mem_nhds_iff.mp hNear
        have hBoth (y : X) (hy : y ∈ O_a) : fullIntegerVelocityOperators tab (L.chart o) y (some a) = 0 :=
          fullIntegerVelocityOperators_zero_off_positions tab (L.chart o) y a
            (fun hr => hSub hy (Or.inl hr)) (fun hi => hSub hy (Or.inr hi))
        have hzSing : ({z} : Set X) ⊆ O_a := Set.singleton_subset_iff.mpr hzOa
        refine ⟨O_a, 0, hOa, hzOa, le_rfl,
          ForcingJet.congr hOa hzSing ForcingJet.zero (fun y hy => congrArg Prod.fst (hBoth y hy)),
          ForcingJet.congr hOa hzSing ForcingJet.zero (fun y hy => congrArg Prod.snd (hBoth y hy)), ?_⟩
        simpa only [mul_zero] using hRateNN
    obtain ⟨O_a, f_a, hOa, hzOa, hf0, hj1, hj2, hatt⟩ := hMode
    let O' := O ∩ O_a
    have hO'open : IsOpen O' := hOopen.inter hOa
    have hzO' : z ∈ O' := ⟨hzO, hzOa⟩
    have hO'tgt : O' ⊆ (L.chart o).target := Set.inter_subset_left.trans hOtgt
    let fees' : Option (Fin W.weight.count) → ℝ :=
      fun b => if b = some a then min (fees (some a)) f_a else fees b
    have hFeesNN : ∀ b, 0 ≤ fees' b := by
      intro b
      by_cases hb : b = some a
      · simp only [fees', hb, ↓reduceIte]
        exact le_min (htab (some a)).1.budget.2.1 hf0
      · simp only [fees', hb, ↓reduceIte]
        exact (htab b).1.budget.2.1
    have hFeesLe : ∀ b, fees' b ≤ fees b := by
      intro b
      by_cases hb : b = some a
      · subst hb
        simp only [fees', ↓reduceIte]
        exact min_le_left _ _
      · simp only [fees', hb, ↓reduceIte]
        exact le_rfl
    have hTab' : FullVelocityJetTable tab (L.chart o) N ell O' {z} fees' := by
      intro b
      by_cases hb : b = some a
      · subst hb
        simp only [fees', ↓reduceIte]
        by_cases hle : fees (some a) ≤ f_a
        · rw [min_eq_left hle]
          exact ⟨(htab (some a)).1.restrict_domain Set.inter_subset_left,
            (htab (some a)).2.restrict_domain Set.inter_subset_left⟩
        · rw [min_eq_right (le_of_not_ge hle)]
          exact ⟨hj1.restrict_domain Set.inter_subset_right,
            hj2.restrict_domain Set.inter_subset_right⟩
      · simp only [fees', hb, ↓reduceIte]
        exact ⟨(htab b).1.restrict_domain Set.inter_subset_left,
          (htab b).2.restrict_domain Set.inter_subset_left⟩
    have hPays' : rate.Pays L.amplitude L.δ τ prior (∑ b, fees' b) :=
      ⟨Finset.sum_nonneg (fun b _ => hFeesNN b),
        (Finset.sum_le_sum (fun b _ => hFeesLe b)).trans hpays.2⟩
    refine ⟨O', fees', hO'open, hzO', hO'tgt, hTab', hPays', ?_⟩
    apply single_letter_attenuated_sum_le keyOf hInj W.label hLab key _ _ hRateNN
    intro b hb
    have hba : b = a := hUnique b hb
    subst hba
    have hfb : fees' (some b) ≤ f_a := by simp only [fees', ↓reduceIte]; exact min_le_right _ _
    exact (mul_le_mul_of_nonneg_left hfb
      (pow_nonneg (keyAttenWeight_pos L keyOwner keyCenter keyScale key ((L.chart o).symm z)).le P)).trans hatt
  · -- No mode carries `key`: the filtered sum is identically `0`!
    refine ⟨O, fees, hOopen, hzO, hOtgt, htab, hpays, ?_⟩
    apply single_letter_attenuated_sum_le keyOf hInj W.label hLab key _ _ hRateNN
    intro b hb
    rw [hLab b] at hb
    exact False.elim (hex ⟨b, (Finset.mem_singleton.mp (Finsupp.support_single_subset hb)).symm⟩)

/-- **Native-Chart-to-Observer Single-Mode Attenuation Upgrade**:
Combines `letterAttenuatedVelocityWindow_of_observed_and_singleMode` with
`returnedVelocity_at_observer` and `L.atlas.integerPacketTransitionCost_spec`, so the caller
only verifies each mode `a`'s attenuated `ForcingJet N ell Ω_a {x}` in its OWN native chart
`keyOwner (keyOf a)`! -/
theorem letterAttenuatedVelocityWindow_of_observed_and_nativeSlow
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (W : Weight)
    (o : «ι») (N P : ℕ) (ell : Pos) (hell1 : (ell : ℝ) ≤ 1)
    (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos)
    (C_native : ℝ) (hCnat : 0 ≤ C_native) (z : X) (hzObs : z ∈ site.obs o)
    (hzTgt : z ∈ (site.chart o).target)
    (_hzWin : (site.chart o).symm z ∈ site.window o)
    (hobs : (site.withMaterialPhases phase wave).observedVelocityWindow W o N ell rate τ prior z)
    (keyOf : Fin W.weight.count → Reg) (hInj : Injective keyOf)
    (hLab : ∀ a, W.label a = Finsupp.single (keyOf a) 1)
    (hSuppWin : ∀ a, tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆
      site.window (keyOwner (keyOf a)))
    (hNative : ∀ a : Fin W.weight.count,
      let s := keyOwner (keyOf a)
      let x := site.chart s ((site.chart o).symm z)
      (site.chart o).symm z ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) →
      let L := site.withMaterialPhases phase wave
      let tabS := WeightCarrierTable.integer W.weight W.label (L.phase s) (L.wavelength s)
      ∃ (Ω_a : Set X) (f_a : ℝ), IsOpen Ω_a ∧ x ∈ Ω_a ∧ 0 ≤ f_a ∧
        ForcingJet N ell Ω_a {x} (fun y => (fullIntegerVelocityOperators tabS (site.chart s) y (some a)).1) f_a ∧
        ForcingJet N ell Ω_a {x} (fun y => (fullIntegerVelocityOperators tabS (site.chart s) y (some a)).2) f_a ∧
        (1 + dist x (keyCenter (keyOf a)) / (keyScale (keyOf a) : ℝ)) ^ P * f_a ≤
          C_native * rate.value site.amplitude site.δ τ prior) :
    let L := site.withMaterialPhases phase wave
    let T_tr := site.atlas.returnedVelocityTransition site.window site.closed site.inside N
    let C_att : ℝ := (returnedVelocityChartPrice T_tr N : ℝ) * C_native
    ∀ key : Reg, LetterAttenuatedVelocityWindow L W o N P ell rate τ prior
      keyOwner keyCenter keyScale key C_att z := by
  intro L T_tr C_att
  have hT1 : (1 : ℝ≥0) ≤ T_tr := by
    rw [← NNReal.coe_le_coe]
    exact (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N).1
  have hCattNN : 0 ≤ C_att := mul_nonneg (NNReal.coe_nonneg _) hCnat
  refine letterAttenuatedVelocityWindow_of_observed_and_singleMode L W o N P ell rate τ prior
    keyOwner keyCenter keyScale C_att hCattNN z hzTgt hobs keyOf hInj hLab ?_
  intro a hIn
  let s := keyOwner (keyOf a)
  let x := site.chart s ((site.chart o).symm z)
  have hyWinS : (site.chart o).symm z ∈ site.window s := hSuppWin a hIn
  have hySrcS : (site.chart o).symm z ∈ (site.chart s).source := site.inside s hyWinS
  have hTrSpec := (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N).2
    site.center site.scale site.smallScale s o z hzObs hyWinS
  obtain ⟨Ω_a, f_a, hΩopen, hxΩ, hf0, hj1, hj2, hatt⟩ := hNative a hIn
  obtain ⟨O_a, hOa, hzOa, hObs1, hObs2⟩ :=
    returnedVelocity_at_observer W site phase wave s o (some a) N ell hell1 Ω_a {x} hΩopen z
      hzTgt hySrcS T_tr hT1 hxΩ (Set.mem_singleton x) (fun k hk1 hk2 => hTrSpec k hk1 (by omega)) f_a ⟨hj1, hj2⟩
  refine ⟨O_a, (returnedVelocityChartPrice T_tr N : ℝ) * f_a, hOa, hzOa,
    mul_nonneg (NNReal.coe_nonneg _) hf0, hObs1, hObs2, ?_⟩
  have hW : keyAttenWeight L keyOwner keyCenter keyScale (keyOf a) ((L.chart o).symm z) =
      1 + dist x (keyCenter (keyOf a)) / (keyScale (keyOf a) : ℝ) := by
    unfold keyAttenWeight
    change (if (site.chart o).symm z ∈ (site.chart s).source then
        1 + dist x (keyCenter (keyOf a)) / (keyScale (keyOf a) : ℝ) else 1) = _
    simp only [hySrcS, ↓reduceIte]
  rw [hW]
  calc
    (1 + dist x (keyCenter (keyOf a)) / (keyScale (keyOf a) : ℝ)) ^ P *
        ((returnedVelocityChartPrice T_tr N : ℝ) * f_a)
        = (returnedVelocityChartPrice T_tr N : ℝ) *
            ((1 + dist x (keyCenter (keyOf a)) / (keyScale (keyOf a) : ℝ)) ^ P * f_a) := by ring
    _ ≤ (returnedVelocityChartPrice T_tr N : ℝ) * (C_native * rate.value site.amplitude site.δ τ prior) :=
          mul_le_mul_of_nonneg_left hatt (NNReal.coe_nonneg _)
    _ = C_att * rate.value L.amplitude L.δ τ prior := by
          change _ = ((returnedVelocityChartPrice T_tr N : ℝ) * C_native) *
            rate.value site.amplitude site.δ τ prior
          ring

/-- When `W.weight.mean = 0`, the `none` velocity operator vanishes identically everywhere. -/
theorem fullIntegerVelocityOperators_zero_mean
    {W : Weight} (hMean : W.weight.mean = 0)
    (tab : WeightCarrierTable W.weight) (e : OpenPartialHomeomorph M X) (y : X) :
    fullIntegerVelocityOperators tab e y none = 0 := by
  have hzeroI : actualVelocity (I := 𝓘(ℝ, E n)) (0 : M → E (criticalDim n)) (e.symm y) = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    change (tangentSpaceCastModel (𝓡 (criticalDim n)) (0 : E (criticalDim n)))
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) (fun _ : M => (0 : E (criticalDim n))) (e.symm y) w) = 0
    rw [mfderiv_const]
    simp
  have hzero : actualVelocity (I := 𝓘(ℝ, E n)) W.weight.mean (e.symm y) = 0 := by
    rw [hMean]
    exact hzeroI
  simp only [fullIntegerVelocityOperators, weightRealSlot, weightImagSlot, hzero, hzeroI]
  exact Prod.ext (ContinuousLinearMap.ext fun v => by simp) (ContinuousLinearMap.ext fun v => by simp)

/-- **Direct Cover-to-Attenuated-Window Builder (`letterAttenuatedVelocityWindow_of_cover_and_nativeSlow`)**:
Constructs `LetterAttenuatedVelocityWindow L W o N P ell rate τ 0 ...` at **ARBITRARY** order `N`
and **ARBITRARY** moment `P` directly from `cover : MixedPrimaryCover L W` + per-mode native
attenuated `ForcingJet N ell Ω_a {x}` bounds (`(1 + dist / d)^P * f_a ≤ M_mode`), with **ZERO**
prior `observedVelocityWindow` at order `N`!
Directly discharges high-order `N_U` (`U`) and `N_P` (`P₀`) windows in `Neon2AttenuatedDrivenClosure`. -/
theorem letterAttenuatedVelocityWindow_of_cover_and_nativeSlow
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (W : Weight) (hMean : W.weight.mean = 0)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W)
    (o : «ι») (N P : ℕ) (ell : Pos) (hell1 : (ell : ℝ) ≤ 1)
    (rate : ForcingSeedRate) (τ : ℝ) (hτ : 0 ≤ τ)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos)
    (M_mode : ℝ) (hM0 : 0 ≤ M_mode) (z : X) (hzObs : z ∈ site.obs o)
    (hzTgt : z ∈ (site.chart o).target)
    (_hzWin : (site.chart o).symm z ∈ site.window o)
    (keyOf : Fin W.weight.count → Reg) (hInj : Injective keyOf)
    (hLab : ∀ a, W.label a = Finsupp.single (keyOf a) 1)
    (hSuppWin : ∀ a, tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆
      site.window (keyOwner (keyOf a)))
    (hNative : ∀ a : Fin W.weight.count,
      let s := keyOwner (keyOf a)
      let x := site.chart s ((site.chart o).symm z)
      (site.chart o).symm z ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) →
      let L := site.withMaterialPhases phase wave
      let tabS := WeightCarrierTable.integer W.weight W.label (L.phase s) (L.wavelength s)
      ∃ (Ω_a : Set X) (f_a : ℝ), IsOpen Ω_a ∧ x ∈ Ω_a ∧ 0 ≤ f_a ∧
        ForcingJet N ell Ω_a {x} (fun y => (fullIntegerVelocityOperators tabS (site.chart s) y (some a)).1) f_a ∧
        ForcingJet N ell Ω_a {x} (fun y => (fullIntegerVelocityOperators tabS (site.chart s) y (some a)).2) f_a ∧
        (1 + dist x (keyCenter (keyOf a)) / (keyScale (keyOf a) : ℝ)) ^ P * f_a ≤ M_mode)
    (C_att : ℝ) (hCatt : 0 ≤ C_att)
    (hRateCoeff : (cover.countRate : ℝ) * ((returnedVelocityChartPrice
      (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N : ℝ) * M_mode) ≤
      (rate.coefficient : ℝ))
    (hRateLoss : (cover.loss : ℝ) ≤ (rate.loss : ℝ) * τ)
    (hModeLeAtt : ((returnedVelocityChartPrice
      (site.atlas.returnedVelocityTransition site.window site.closed site.inside N) N : ℝ) * M_mode) ≤
      C_att * (rate.coefficient : ℝ)) :
    let L := site.withMaterialPhases phase wave
    ∀ key : Reg, LetterAttenuatedVelocityWindow L W o N P ell rate τ 0
      keyOwner keyCenter keyScale key C_att z := by
  classical
  intro L key
  let T_tr := site.atlas.returnedVelocityTransition site.window site.closed site.inside N
  have hT1 : (1 : ℝ≥0) ≤ T_tr := by
    rw [← NNReal.coe_le_coe]
    exact (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N).1
  let C_tr : ℝ := (returnedVelocityChartPrice T_tr N : ℝ)
  let C_mode : ℝ := C_tr * M_mode
  have hCtrNN : 0 ≤ C_tr := NNReal.coe_nonneg _
  have hCmodeNN : 0 ≤ C_mode := mul_nonneg hCtrNN hM0
  let tab := WeightCarrierTable.integer W.weight W.label (L.phase o) (L.wavelength o)
  let act : Finset (Fin W.weight.count) := Finset.univ.filter fun a =>
    (site.chart o).symm z ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a)
  have hBuild : ∀ a : Fin W.weight.count,
      ∃ (O_a : Set X) (g_a : ℝ), IsOpen O_a ∧ z ∈ O_a ∧ 0 ≤ g_a ∧ g_a ≤ C_mode ∧
        (a ∈ act →
          ForcingJet N ell O_a {z} (fun y => (fullIntegerVelocityOperators tab (site.chart o) y (some a)).1) g_a ∧
          ForcingJet N ell O_a {z} (fun y => (fullIntegerVelocityOperators tab (site.chart o) y (some a)).2) g_a ∧
          (keyAttenWeight L keyOwner keyCenter keyScale (keyOf a) ((site.chart o).symm z)) ^ P * g_a ≤ C_mode) := by
    intro a
    by_cases ha : a ∈ act
    · have hIn : (site.chart o).symm z ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) :=
        (Finset.mem_filter.mp ha).2
      let s := keyOwner (keyOf a)
      let x := site.chart s ((site.chart o).symm z)
      have hyWinS : (site.chart o).symm z ∈ site.window s := hSuppWin a hIn
      have hySrcS : (site.chart o).symm z ∈ (site.chart s).source := site.inside s hyWinS
      have hTrSpec := (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N).2
        site.center site.scale site.smallScale s o z hzObs hyWinS
      obtain ⟨Ω_a, f_a, hΩopen, hxΩ, hf0, hj1, hj2, hatt⟩ := hNative a hIn
      obtain ⟨O_a, hOa, hzOa, hObs1, hObs2⟩ :=
        returnedVelocity_at_observer W site phase wave s o (some a) N ell hell1 Ω_a {x} hΩopen z
          hzTgt hySrcS T_tr hT1 hxΩ (Set.mem_singleton x) (fun k hk1 hk2 => hTrSpec k hk1 (by omega)) f_a ⟨hj1, hj2⟩
      have hW : keyAttenWeight L keyOwner keyCenter keyScale (keyOf a) ((site.chart o).symm z) =
          1 + dist x (keyCenter (keyOf a)) / (keyScale (keyOf a) : ℝ) := by
        unfold keyAttenWeight
        change (if (site.chart o).symm z ∈ (site.chart s).source then
            1 + dist x (keyCenter (keyOf a)) / (keyScale (keyOf a) : ℝ) else 1) = _
        simp only [hySrcS, ↓reduceIte]
      have hWge1 : (1 : ℝ) ≤ (1 + dist x (keyCenter (keyOf a)) / (keyScale (keyOf a) : ℝ)) ^ P :=
        one_le_pow₀ (le_add_of_nonneg_right (div_nonneg dist_nonneg (keyScale (keyOf a)).property.le))
      have hfLeM : f_a ≤ M_mode :=
        (le_mul_of_one_le_left hf0 hWge1).trans hatt
      refine ⟨O_a, C_tr * f_a, hOa, hzOa, mul_nonneg hCtrNN hf0,
        mul_le_mul_of_nonneg_left hfLeM hCtrNN, fun _ => ⟨hObs1, hObs2, ?_⟩⟩
      rw [hW]
      calc
        (1 + dist x (keyCenter (keyOf a)) / (keyScale (keyOf a) : ℝ)) ^ P * (C_tr * f_a)
            = C_tr * ((1 + dist x (keyCenter (keyOf a)) / (keyScale (keyOf a) : ℝ)) ^ P * f_a) := by ring
        _ ≤ C_tr * M_mode := mul_le_mul_of_nonneg_left hatt hCtrNN
    · exact ⟨Set.univ, 0, isOpen_univ, Set.mem_univ _, le_rfl, hCmodeNN, fun h => False.elim (ha h)⟩
  choose O_a g_a hOaOpen hzOa hg0 hgLe hActJet using hBuild
  have hZeroSlot :
      ForcingJet N ell (site.chart o).target {z}
        (fun y => (fullIntegerVelocityOperators tab (site.chart o) y none).1) 0 ∧
      ForcingJet N ell (site.chart o).target {z}
        (fun y => (fullIntegerVelocityOperators tab (site.chart o) y none).2) 0 := by
    have hzSing : ({z} : Set X) ⊆ (site.chart o).target := Set.singleton_subset_iff.mpr hzTgt
    exact ⟨ForcingJet.congr (site.chart o).open_target hzSing ForcingJet.zero
        (fun y _ => congrArg Prod.fst (fullIntegerVelocityOperators_zero_mean hMean tab (site.chart o) y)),
      ForcingJet.congr (site.chart o).open_target hzSing ForcingJet.zero
        (fun y _ => congrArg Prod.snd (fullIntegerVelocityOperators_zero_mean hMean tab (site.chart o) y))⟩
  obtain ⟨O, hOopen, hzO, hOtgt, hTab⟩ :=
    exists_singleton_fullVelocityJetTable tab (site.chart o) z hzTgt N ell
      (site.chart o).target (site.chart o).open_target hzTgt act g_a 0
      (fun a ha => by simpa only [act, Finset.mem_filter, Finset.mem_univ, true_and] using ha)
      hZeroSlot (fun a ha => ⟨O_a a, hOaOpen a, hzOa a, (hActJet a ha).1, (hActJet a ha).2.1⟩)
  let fees : Option (Fin W.weight.count) → ℝ := Option.elim' 0 (fun a => if a ∈ act then g_a a else 0)
  have hδpos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hRateVal : rate.value site.amplitude site.δ τ 0 =
      (rate.coefficient : ℝ) * site.amplitude ^ (-((rate.loss : ℝ) * τ)) := by
    simp only [ForcingSeedRate.value, Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one, neg_mul]
  have hPowGe1 : (1 : ℝ) ≤ site.amplitude ^ (-((rate.loss : ℝ) * τ)) := by
    rw [← Real.rpow_zero site.amplitude]
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (neg_nonpos.mpr (mul_nonneg rate.loss.property hτ))
  have hSumEq : ∑ b : Option (Fin W.weight.count), fees b = ∑ a ∈ act, g_a a := by
    rw [Fintype.sum_option]
    simp only [fees, Option.elim'_none, Option.elim'_some, zero_add, ← Finset.sum_filter]
    congr 1; ext a; simp
  have hActSub : act ⊆ Finset.univ.filter (fun a : Fin W.weight.count =>
      (site.chart o).symm z ∈ (site.chart (cover.source a)).symm '' cover.body a) := by
    intro a ha
    have hIn : (site.chart o).symm z ∈ tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) :=
      (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hIn.elim (fun hr => cover.realBody a hr) (fun hi => cover.imagBody a hi)⟩
  have hCardLe : (act.card : ℝ) ≤ (cover.countRate : ℝ) * site.amplitude ^ (-(cover.loss : ℝ)) := by
    have h1 : (act.card : ℝ) ≤
        ((Finset.univ.filter (fun a : Fin W.weight.count =>
          (site.chart o).symm z ∈ (site.chart (cover.source a)).symm '' cover.body a)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hActSub
    exact h1.trans (cover.count o z hzObs)
  have hPowLoss : site.amplitude ^ (-(cover.loss : ℝ)) ≤ site.amplitude ^ (-((rate.loss : ℝ) * τ)) :=
    Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_le_neg hRateLoss)
  have hPays : rate.Pays L.amplitude L.δ τ 0 (∑ b, fees b) := by
    refine ⟨?_, ?_⟩
    · rw [hSumEq]; exact Finset.sum_nonneg fun a _ => hg0 a
    · rw [hSumEq]
      change (∑ a ∈ act, g_a a) ≤ rate.value site.amplitude site.δ τ 0
      rw [hRateVal]
      calc
        ∑ a ∈ act, g_a a ≤ ∑ _a ∈ act, C_mode := Finset.sum_le_sum fun a _ => hgLe a
        _ = (act.card : ℝ) * C_mode := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((cover.countRate : ℝ) * site.amplitude ^ (-(cover.loss : ℝ))) * C_mode :=
              mul_le_mul_of_nonneg_right hCardLe hCmodeNN
        _ = ((cover.countRate : ℝ) * C_mode) * site.amplitude ^ (-(cover.loss : ℝ)) := by ring
        _ ≤ (rate.coefficient : ℝ) * site.amplitude ^ (-((rate.loss : ℝ) * τ)) :=
              mul_le_mul hRateCoeff hPowLoss (Real.rpow_nonneg site.positive.le _) rate.coefficient.property
  have hRateNN : 0 ≤ C_att * rate.value L.amplitude L.δ τ 0 :=
    mul_nonneg hCatt (rate.value_nonneg site.positive.le hδpos.le τ 0)
  have hCmodeLe : C_mode ≤ C_att * rate.value L.amplitude L.δ τ 0 := by
    change C_mode ≤ C_att * rate.value site.amplitude site.δ τ 0
    rw [hRateVal, ← mul_assoc]
    exact hModeLeAtt.trans (le_mul_of_one_le_right (mul_nonneg hCatt rate.coefficient.property) hPowGe1)
  refine ⟨O, fees, hOopen, hzO, hOtgt, hTab, hPays, ?_⟩
  apply single_letter_attenuated_sum_le keyOf hInj W.label hLab key _ _ hRateNN
  intro a haLab
  rw [hLab a] at haLab
  have hKeyEq : key = keyOf a := Finset.mem_singleton.mp (Finsupp.support_single_subset haLab)
  rw [hKeyEq]
  by_cases ha : a ∈ act
  · simp only [fees, Option.elim'_some, ha, ↓reduceIte]
    exact (hActJet a ha).2.2.trans hCmodeLe
  · simp only [fees, Option.elim'_some, ha, ↓reduceIte, mul_zero]
    exact hRateNN

end SingleModeAttenuationUpgrade

section GaussianSlowPairAttenuation

private local instance paLinNorm {n : ℕ} :
    NormedAddCommGroup (E (criticalDim n) →L[ℝ] E n →L[ℝ] E (criticalDim n)) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance paLinSpace {n : ℕ} :
    NormedSpace ℝ (E (criticalDim n) →L[ℝ] E n →L[ℝ] E (criticalDim n)) :=
  ContinuousLinearMap.toNormedSpace

/-- Pointwise `ForcingJet N oneWidth univ {y}` for `innerSL ℝ : E n → StrongDual ℝ (E n)`:
order 0 has norm `‖y‖`, order 1 has norm `≤ 1`, and orders `≥ 2` vanish identically. -/
theorem forcingJet_innerSL_at_point {n : ℕ} (N : ℕ) (y : E n) :
    ForcingJet N oneWidth Set.univ {y} (innerSL ℝ : E n → StrongDual ℝ (E n)) (1 + ‖y‖) := by
  have hsm : ContDiff ℝ ∞ (innerSL ℝ : E n → StrongDual ℝ (E n)) :=
    (innerSL ℝ : E n →L[ℝ] StrongDual ℝ (E n)).contDiff
  refine ⟨hsm.contDiffOn, hsm.contDiffOn.of_le (by simp), by positivity, ?_⟩
  intro k _ x hx
  have hxEq : x = y := Set.mem_singleton_iff.mp hx
  subst hxEq
  change (1 : ℝ) ^ k * ‖iteratedFDeriv ℝ k (innerSL ℝ : E n → StrongDual ℝ (E n)) x‖ ≤ 1 + ‖x‖
  rw [one_pow, one_mul]
  rcases k with _ | _ | m
  · rw [norm_iteratedFDeriv_zero]
    have hle : ‖innerSL ℝ x‖ ≤ ‖x‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) (fun w => by
        simpa only [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm x w)
    linarith only [hle]
  · rw [norm_iteratedFDeriv_one, (innerSL ℝ : E n →L[ℝ] StrongDual ℝ (E n)).fderiv]
    have hop : ‖(innerSL ℝ : E n →L[ℝ] StrongDual ℝ (E n))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) (fun w => by
          simpa only [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm v w))
    linarith only [hop, norm_nonneg x]
  · have hfderiv : fderiv ℝ (innerSL ℝ : E n → StrongDual ℝ (E n)) =
        fun _ => (innerSL ℝ : E n →L[ℝ] StrongDual ℝ (E n)) :=
      funext fun y => (innerSL ℝ : E n →L[ℝ] StrongDual ℝ (E n)).fderiv
    rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ), hfderiv,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
    positivity

private def primaryGaussianEnvelopeSchwartz (n : ℕ) : SchwartzMap (E n) ℝ :=
  GaussianPrimary.polynomialGaussian
    (fun _ : E n => (1 : ℝ))
    (fun y : E n => (1 / 2 : ℝ) * inner ℝ y y)
    (Function.HasTemperateGrowth.const (1 : ℝ))
    ((Function.HasTemperateGrowth.const (1 / 2 : ℝ)).mul
      ((innerSL ℝ).bilinear_hasTemperateGrowth
        (ContinuousLinearMap.id ℝ (E n)).hasTemperateGrowth
        (ContinuousLinearMap.id ℝ (E n)).hasTemperateGrowth))
    (by norm_num : (0 : ℝ) < 1 / 2)
    (fun y => by rw [real_inner_self_eq_norm_sq])

private theorem primaryGaussianEnvelopeSchwartz_apply (n : ℕ) (y : E n) :
    primaryGaussianEnvelopeSchwartz n y = GaussianPrimary.envelope y := by
  change (1 : ℝ) * Real.exp (-((1 / 2 : ℝ) * inner ℝ y y)) = Real.exp ((-(1 / 2 : ℝ)) * ‖y‖ ^ 2)
  rw [one_mul, real_inner_self_eq_norm_sq]
  congr 1
  ring

private theorem primary_gaussian_envelope_decay (n P L : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ l ≤ L, ∀ y : E n,
        (1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ l (GaussianPrimary.envelope (n := n)) y‖ ≤ C := by
  let g : SchwartzMap (E n) ℝ := primaryGaussianEnvelopeSchwartz n
  have hg_eq : (g : E n → ℝ) = GaussianPrimary.envelope :=
    funext (primaryGaussianEnvelopeSchwartz_apply n)
  let C : ℝ := 1 + (2 : ℝ) ^ P *
    ∑ l ∈ Finset.range (L + 1), (SchwartzMap.seminorm ℝ 0 l g + SchwartzMap.seminorm ℝ P l g)
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (L + 1),
      (SchwartzMap.seminorm ℝ 0 l g + SchwartzMap.seminorm ℝ P l g) :=
    Finset.sum_nonneg fun l _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun l hl y => ?_⟩
  have h1p : (1 + ‖y‖) ^ P ≤ (2 : ℝ) ^ P * (1 + ‖y‖ ^ P) := by
    by_cases hy : ‖y‖ ≤ 1
    · calc
        (1 + ‖y‖) ^ P ≤ (2 : ℝ) ^ P := pow_le_pow_left₀ (by positivity) (by linarith) P
        _ = (2 : ℝ) ^ P * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ P * (1 + ‖y‖ ^ P) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) P)) (by positivity)
    · have hy1 : 1 < ‖y‖ := not_le.mp hy
      calc
        (1 + ‖y‖) ^ P ≤ (2 * ‖y‖) ^ P := pow_le_pow_left₀ (by positivity) (by linarith) P
        _ = (2 : ℝ) ^ P * ‖y‖ ^ P := mul_pow 2 ‖y‖ P
        _ ≤ (2 : ℝ) ^ P * (1 + ‖y‖ ^ P) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  have h0 : ‖iteratedFDeriv ℝ l (g : E n → ℝ) y‖ ≤ SchwartzMap.seminorm ℝ 0 l g := by
    simpa only [pow_zero, one_mul] using SchwartzMap.le_seminorm ℝ 0 l g y
  have hP : ‖y‖ ^ P * ‖iteratedFDeriv ℝ l (g : E n → ℝ) y‖ ≤ SchwartzMap.seminorm ℝ P l g :=
    SchwartzMap.le_seminorm ℝ P l g y
  have hmem : l ∈ Finset.range (L + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hl)
  have hle_sum : SchwartzMap.seminorm ℝ 0 l g + SchwartzMap.seminorm ℝ P l g ≤
      ∑ j ∈ Finset.range (L + 1), (SchwartzMap.seminorm ℝ 0 j g + SchwartzMap.seminorm ℝ P j g) :=
    Finset.single_le_sum (fun j _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) hmem
  rw [← hg_eq]
  calc
    (1 + ‖y‖) ^ P * ‖iteratedFDeriv ℝ l (g : E n → ℝ) y‖
        ≤ ((2 : ℝ) ^ P * (1 + ‖y‖ ^ P)) * ‖iteratedFDeriv ℝ l (g : E n → ℝ) y‖ :=
          mul_le_mul_of_nonneg_right h1p (norm_nonneg _)
    _ = (2 : ℝ) ^ P * (‖iteratedFDeriv ℝ l (g : E n → ℝ) y‖ +
          ‖y‖ ^ P * ‖iteratedFDeriv ℝ l (g : E n → ℝ) y‖) := by ring
    _ ≤ (2 : ℝ) ^ P * (SchwartzMap.seminorm ℝ 0 l g + SchwartzMap.seminorm ℝ P l g) :=
          mul_le_mul_of_nonneg_left (add_le_add h0 hP) (by positivity)
    _ ≤ (2 : ℝ) ^ P * ∑ j ∈ Finset.range (L + 1),
          (SchwartzMap.seminorm ℝ 0 j g + SchwartzMap.seminorm ℝ P j g) :=
          mul_le_mul_of_nonneg_left hle_sum (by positivity)
    _ ≤ C := by dsimp only [C]; linarith

private theorem primary_gaussian_envelope_forcingJet_at_offset (n P L : ℕ) :
    ∃ C_env : ℝ, 0 < C_env ∧
      ∀ y : E n, ForcingJet L oneWidth Set.univ {y} (GaussianPrimary.envelope (n := n))
        (C_env / (1 + ‖y‖) ^ P) := by
  obtain ⟨C_env, hCpos, hDec⟩ := primary_gaussian_envelope_decay n P L
  refine ⟨C_env, hCpos, fun y => ?_⟩
  have hDenPos : 0 < (1 + ‖y‖) ^ P := pow_pos (by positivity) P
  refine ⟨GaussianPrimary.envelope_smooth.contDiffOn,
    GaussianPrimary.envelope_smooth.contDiffOn.of_le (by simp),
    div_nonneg hCpos.le hDenPos.le, fun k hk x hx => ?_⟩
  rcases Set.mem_singleton_iff.mp hx with rfl
  change (1 : ℝ) ^ k * ‖iteratedFDeriv ℝ k (GaussianPrimary.envelope (n := n)) x‖ ≤
    C_env / (1 + ‖x‖) ^ P
  rw [one_pow, one_mul, le_div_iff₀ hDenPos, mul_comm]
  exact hDec k hk x

/-- Pointwise attenuated `ForcingJet N oneWidth univ {y}` for `gaussianSlowPair ξ a b d` at any
offset `y : E n`, given polynomial-growth `(1 + ‖y‖) ^ deg * M_shape` jet bounds on `a, b`!
Uses `primary_gaussian_envelope_forcingJet_at_offset n (P + deg + 1) N` to absorb both `(1 + ‖y‖) ^ deg`
and the linear `innerSL ℝ y` factor simultaneously. -/
theorem gaussianSlowPair_attenuated_at_offset (n P deg N : ℕ) :
    ∃ C_env : ℝ, 0 < C_env ∧
      ∀ (ξ : StrongDual ℝ (E n)) (a b : E n → E (criticalDim n)) (d : ℝ) (y : E n) (B_freq M_shape : ℝ),
        0 ≤ d → d ≤ 1 → ‖ξ‖ ≤ B_freq → 0 ≤ B_freq → 0 ≤ M_shape →
        ForcingJet (N + 1) oneWidth Set.univ {y} a ((1 + ‖y‖) ^ deg * M_shape) →
        ForcingJet (N + 1) oneWidth Set.univ {y} b ((1 + ‖y‖) ^ deg * M_shape) →
        let C_slow : ℝ := C_env * (2 : ℝ) ^ N * (1 + (2 : ℝ) ^ N + B_freq) * M_shape
        ForcingJet N oneWidth Set.univ {y} (fun u => (gaussianSlowPair ξ a b d u).1)
          (C_slow / (1 + ‖y‖) ^ P) ∧
        ForcingJet N oneWidth Set.univ {y} (fun u => (gaussianSlowPair ξ a b d u).2)
          (C_slow / (1 + ‖y‖) ^ P) := by
  obtain ⟨C_env, hCpos, hEnv⟩ := primary_gaussian_envelope_forcingJet_at_offset n (P + deg + 1) N
  refine ⟨C_env, hCpos, ?_⟩
  intro ξ a b d y B_freq M_shape hd0 hd1 hξ hBf0 hMs0 ha hb C_slow
  have h1y : (1 : ℝ) ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have h1yPos : 0 < 1 + ‖y‖ := zero_lt_one.trans_le h1y
  have hPowD : (1 + ‖y‖) ^ deg ≤ (1 + ‖y‖) ^ (deg + 1) := pow_le_pow_right₀ h1y (Nat.le_succ deg)
  have hOp : IsOpen (Set.univ : Set (E n)) := isOpen_univ
  have hSub : ({y} : Set (E n)) ⊆ Set.univ := Set.subset_univ _
  have mkGrad (f : E n → E (criticalDim n))
      (hf : ForcingJet (N + 1) oneWidth Set.univ {y} f ((1 + ‖y‖) ^ deg * M_shape)) :
      ForcingJet N oneWidth Set.univ {y} (fun u => fderiv ℝ f u - (innerSL ℝ u).smulRight (f u))
        ((1 + (2 : ℝ) ^ N) * ((1 + ‖y‖) ^ (deg + 1) * M_shape)) := by
    have hFderiv : ForcingJet N oneWidth Set.univ {y} (fderiv ℝ f) ((1 + ‖y‖) ^ deg * M_shape) := by
      refine ForcingJet.derivative hOp hf.smooth (mul_nonneg (pow_nonneg h1yPos.le deg) hMs0) ?_
      intro k hk x hx
      have h1 := hf.budget.2.2 (k + 1) (by omega) x hx
      simpa only [oneWidth, one_pow, one_mul] using h1
    have hF0 : ForcingJet N oneWidth Set.univ {y} f ((1 + ‖y‖) ^ deg * M_shape) :=
      ⟨hf.smooth, hf.budget.1.of_le (by simp), hf.budget.2.1, fun k hk x hx => hf.budget.2.2 k (by omega) x hx⟩
    have hSmulR := ForcingJet.bilinear hOp hSub
      (ContinuousLinearMap.smulRightL ℝ (E n) (E (criticalDim n)))
      (by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun φ => ?_)
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) (fun v => ?_)
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg φ) (norm_nonneg v)) (fun w => ?_)
        change ‖φ w • v‖ ≤ ‖φ‖ * ‖v‖ * ‖w‖
        rw [norm_smul, mul_right_comm]
        exact mul_le_mul_of_nonneg_right (φ.le_opNorm w) (norm_nonneg v))
      (forcingJet_innerSL_at_point N y) hF0
    have hSubJet := ForcingJet.sub hOp hSub hFderiv hSmulR
    refine ⟨hSubJet.smooth, hSubJet.budget.1, by positivity, fun k hk x hx => ?_⟩
    have hpt := hSubJet.budget.2.2 k hk x hx
    have hBoundLe : (1 + ‖y‖) ^ deg * M_shape + (2 : ℝ) ^ N * (1 + ‖y‖) * ((1 + ‖y‖) ^ deg * M_shape) ≤
        (1 + (2 : ℝ) ^ N) * ((1 + ‖y‖) ^ (deg + 1) * M_shape) := by
      rw [pow_succ']
      have h1 : (1 + ‖y‖) ^ deg * M_shape ≤ (1 + ‖y‖) * (1 + ‖y‖) ^ deg * M_shape := by
        rw [← pow_succ']
        exact mul_le_mul_of_nonneg_right hPowD hMs0
      nlinarith only [h1]
    exact hpt.trans hBoundLe
  have mkRank (f : E n → E (criticalDim n))
      (hf : ForcingJet (N + 1) oneWidth Set.univ {y} f ((1 + ‖y‖) ^ deg * M_shape)) :
      ForcingJet N oneWidth Set.univ {y} (fun u => ξ.smulRight (f u))
        (B_freq * ((1 + ‖y‖) ^ (deg + 1) * M_shape)) := by
    have hF0 : ForcingJet N oneWidth Set.univ {y} f ((1 + ‖y‖) ^ deg * M_shape) :=
      ⟨hf.smooth, hf.budget.1.of_le (by simp), hf.budget.2.1, fun k hk x hx => hf.budget.2.2 k (by omega) x hx⟩
    have hLin : ForcingJet N oneWidth Set.univ {y}
        (fun u => (ContinuousLinearMap.smulRightL ℝ (E n) (E (criticalDim n)) ξ) (f u))
        (‖ContinuousLinearMap.smulRightL ℝ (E n) (E (criticalDim n)) ξ‖ * ((1 + ‖y‖) ^ deg * M_shape)) :=
      ForcingJet.linear hOp hSub (ContinuousLinearMap.smulRightL ℝ (E n) (E (criticalDim n)) ξ) hF0
    have hNormLe : ‖ContinuousLinearMap.smulRightL ℝ (E n) (E (criticalDim n)) ξ‖ ≤ B_freq := by
      refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) (fun v => ?_)).trans hξ
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg ξ) (norm_nonneg v)) (fun w => ?_)
      change ‖ξ w • v‖ ≤ ‖ξ‖ * ‖v‖ * ‖w‖
      rw [norm_smul, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (ξ.le_opNorm w) (norm_nonneg v)
    refine ⟨hLin.smooth, hLin.budget.1, by positivity, fun k hk x hx => ?_⟩
    exact (hLin.budget.2.2 k hk x hx).trans
      (mul_le_mul hNormLe (mul_le_mul_of_nonneg_right hPowD hMs0)
        (mul_nonneg (pow_nonneg h1yPos.le deg) hMs0) hBf0)
  have hCore1 : ForcingJet N oneWidth Set.univ {y}
      (fun u => d • (fderiv ℝ a u - (innerSL ℝ u).smulRight (a u)) - ξ.smulRight (b u))
      ((1 + (2 : ℝ) ^ N + B_freq) * ((1 + ‖y‖) ^ (deg + 1) * M_shape)) := by
    have h1 := ForcingJet.scale hOp hSub d (mkGrad a ha)
    have h2 := mkRank b hb
    have h3 := ForcingJet.sub hOp hSub h1 h2
    refine ⟨h3.smooth, h3.budget.1, by positivity, fun k hk x hx => ?_⟩
    have hdAbs : |d| ≤ 1 := by rwa [abs_of_nonneg hd0]
    have hpt := h3.budget.2.2 k hk x hx
    have hLe : |d| * ((1 + (2 : ℝ) ^ N) * ((1 + ‖y‖) ^ (deg + 1) * M_shape)) +
        B_freq * ((1 + ‖y‖) ^ (deg + 1) * M_shape) ≤
        (1 + (2 : ℝ) ^ N + B_freq) * ((1 + ‖y‖) ^ (deg + 1) * M_shape) := by
      have hterm := mul_le_mul_of_nonneg_right hdAbs
        (show 0 ≤ (1 + (2 : ℝ) ^ N) * ((1 + ‖y‖) ^ (deg + 1) * M_shape) by positivity)
      linarith only [hterm]
    exact hpt.trans hLe
  have hCore2 : ForcingJet N oneWidth Set.univ {y}
      (fun u => d • (fderiv ℝ b u - (innerSL ℝ u).smulRight (b u)) + ξ.smulRight (a u))
      ((1 + (2 : ℝ) ^ N + B_freq) * ((1 + ‖y‖) ^ (deg + 1) * M_shape)) := by
    have h1 := ForcingJet.scale hOp hSub d (mkGrad b hb)
    have h2 := mkRank a ha
    have h3 := ForcingJet.add hOp hSub h1 h2
    refine ⟨h3.smooth, h3.budget.1, by positivity, fun k hk x hx => ?_⟩
    have hdAbs : |d| ≤ 1 := by rwa [abs_of_nonneg hd0]
    have hpt := h3.budget.2.2 k hk x hx
    have hLe : |d| * ((1 + (2 : ℝ) ^ N) * ((1 + ‖y‖) ^ (deg + 1) * M_shape)) +
        B_freq * ((1 + ‖y‖) ^ (deg + 1) * M_shape) ≤
        (1 + (2 : ℝ) ^ N + B_freq) * ((1 + ‖y‖) ^ (deg + 1) * M_shape) := by
      have hterm := mul_le_mul_of_nonneg_right hdAbs
        (show 0 ≤ (1 + (2 : ℝ) ^ N) * ((1 + ‖y‖) ^ (deg + 1) * M_shape) by positivity)
      linarith only [hterm]
    exact hpt.trans hLe
  have hCancel : (2 : ℝ) ^ N * (C_env / (1 + ‖y‖) ^ (P + deg + 1)) *
      ((1 + (2 : ℝ) ^ N + B_freq) * ((1 + ‖y‖) ^ (deg + 1) * M_shape)) =
      C_slow / (1 + ‖y‖) ^ P := by
    dsimp only [C_slow]
    rw [show P + deg + 1 = P + (deg + 1) by omega, pow_add]
    field_simp [h1yPos.ne']
  have hP1 := ForcingJet.product hOp hSub (hEnv y) hCore1
  have hP2 := ForcingJet.neg hOp hSub (ForcingJet.product hOp hSub (hEnv y) hCore2)
  rw [hCancel] at hP1 hP2
  exact ⟨hP1, hP2⟩

/-- Pulling back a unit-scale `ForcingJet N oneWidth univ {offset c d x}` along the affine map
`y ↦ GaussianPrimary.offset c d y` yields `ForcingJet N ell Ω {x}` at any scale `ell` with
`(ell : ℝ) / (d : ℝ) ≤ H` (`1 ≤ H`) and bound `H ^ N * M`! -/
theorem forcingJet_comp_offset_at_width {n : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {N : ℕ} {c : E n} {d ell : Pos} {Ω : Set (E n)} {x : E n} {g : E n → B} {M H : ℝ}
    (hH : 1 ≤ H) (hRatio : (ell : ℝ) / (d : ℝ) ≤ H)
    (hg : ForcingJet N oneWidth Set.univ {GaussianPrimary.offset c (d : ℝ) x} g M) :
    ForcingJet N ell Ω {x} (fun y => g (GaussianPrimary.offset c (d : ℝ) y)) (H ^ N * M) := by
  have hdPos : 0 < (d : ℝ) := d.property
  have hM0 : 0 ≤ M := hg.budget.2.1
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hAff : ContDiff ℝ ∞ (GaussianPrimary.offset c (d : ℝ)) :=
    (contDiff_id.sub contDiff_const).const_smul (d : ℝ)⁻¹
  have hgFull : ContDiff ℝ ∞ g := contDiffOn_univ.mp hg.smooth
  have hSm : ContDiff ℝ ∞ (fun y => g (GaussianPrimary.offset c (d : ℝ) y)) := hgFull.comp hAff
  refine ⟨hSm.contDiffOn, hSm.contDiffOn.of_le (by simp), mul_nonneg (pow_nonneg hH0 N) hM0, ?_⟩
  intro k hk z hz
  rcases Set.mem_singleton_iff.mp hz with rfl
  have hFunEq : (fun y : E n => g (GaussianPrimary.offset c (d : ℝ) y)) =
      (fun y : E n => g ((-(d : ℝ)⁻¹ • c) + (d : ℝ)⁻¹ • y)) := by
    funext y; congr 1
    rw [GaussianPrimary.offset, smul_sub, sub_eq_add_neg, add_comm, ← neg_smul]
  have hAffJet := affine_material_source_jet isOpen_univ k
    (hg.smooth.of_le (by simp)) (-(d : ℝ)⁻¹ • c) (d : ℝ)⁻¹ z (Set.mem_univ _)
  have hArgEq : (-(d : ℝ)⁻¹ • c) + (d : ℝ)⁻¹ • z = GaussianPrimary.offset c (d : ℝ) z := by
    rw [GaussianPrimary.offset, smul_sub, sub_eq_add_neg, add_comm, ← neg_smul]
  rw [hFunEq, hAffJet, hArgEq, norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hdPos.le) k)]
  have hJetPt : ‖iteratedFDeriv ℝ k g (GaussianPrimary.offset c (d : ℝ) z)‖ ≤ M := by
    simpa only [oneWidth, one_pow, one_mul] using hg.budget.2.2 k hk _ (Set.mem_singleton _)
  have hPowLe : ((ell : ℝ) / (d : ℝ)) ^ k ≤ H ^ N :=
    (pow_le_pow_left₀ (div_nonneg ell.property.le hdPos.le) hRatio k).trans (pow_le_pow_right₀ hH hk)
  calc
    (ell : ℝ) ^ k * ((d : ℝ)⁻¹ ^ k * ‖iteratedFDeriv ℝ k g (GaussianPrimary.offset c (d : ℝ) z)‖)
        = ((ell : ℝ) / (d : ℝ)) ^ k * ‖iteratedFDeriv ℝ k g (GaussianPrimary.offset c (d : ℝ) z)‖ := by
          rw [div_pow, div_eq_mul_inv]; ring
    _ ≤ H ^ N * M := mul_le_mul hPowLe hJetPt (norm_nonneg _) (pow_nonneg hH0 N)

/-- Complete physical-space attenuated slow-pair `ForcingJet` at `(ell, Ω, {x})`:
for ANY mode agreeing on an open neighborhood `Ω` of `x` with `scale • gaussianSlowPair ξ a b d (offset c d y)`
(matching `fixedGaussianMaterial_slow_read` verbatim!), yields the exact
`(1 + dist x c / d) ^ (-P)` attenuated `ForcingJet N ell Ω {x}` ready for
`letterAttenuatedVelocityWindow_of_observed_and_nativeSlow` and
`letterAttenuatedVelocityWindow_of_cover_and_nativeSlow`! -/
theorem gaussianSlowPair_comp_offset_attenuated (n P deg N : ℕ) :
    ∃ C_env : ℝ, 0 < C_env ∧
      ∀ (ξ : StrongDual ℝ (E n)) (a b : E n → E (criticalDim n)) (c : E n) (d ell : Pos) (Ω : Set (E n)) (x : E n)
        (scale B_freq M_shape H : ℝ) (f₁ f₂ : E n → E n →L[ℝ] E (criticalDim n)),
        IsOpen Ω → x ∈ Ω →
        (d : ℝ) ≤ 1 → ‖ξ‖ ≤ B_freq → 0 ≤ B_freq → 0 ≤ M_shape → 1 ≤ H → (ell : ℝ) / (d : ℝ) ≤ H →
        ForcingJet (N + 1) oneWidth Set.univ {GaussianPrimary.offset c (d : ℝ) x} a
          ((1 + ‖GaussianPrimary.offset c (d : ℝ) x‖) ^ deg * M_shape) →
        ForcingJet (N + 1) oneWidth Set.univ {GaussianPrimary.offset c (d : ℝ) x} b
          ((1 + ‖GaussianPrimary.offset c (d : ℝ) x‖) ^ deg * M_shape) →
        (∀ y ∈ Ω, f₁ y = scale • (gaussianSlowPair ξ a b (d : ℝ) (GaussianPrimary.offset c (d : ℝ) y)).1 ∧
          f₂ y = scale • (gaussianSlowPair ξ a b (d : ℝ) (GaussianPrimary.offset c (d : ℝ) y)).2) →
        let M_mode : ℝ := |scale| * (H ^ N * (C_env * (2 : ℝ) ^ N * (1 + (2 : ℝ) ^ N + B_freq) * M_shape))
        let f_a : ℝ := M_mode / (1 + dist x c / (d : ℝ)) ^ P
        0 ≤ f_a ∧
          ForcingJet N ell Ω {x} f₁ f_a ∧
          ForcingJet N ell Ω {x} f₂ f_a ∧
          (1 + dist x c / (d : ℝ)) ^ P * f_a ≤ M_mode := by
  obtain ⟨C_env, hCpos, hSlow⟩ := gaussianSlowPair_attenuated_at_offset n P deg N
  refine ⟨C_env, hCpos, ?_⟩
  intro ξ a b c d ell Ω x scale B_freq M_shape H f₁ f₂ hΩ hxΩ hd1 hξ hBf0 hMs0 hH hRatio ha hb hEq
    M_mode f_a
  have hdPos : 0 < (d : ℝ) := d.property
  have hNormOff : ‖GaussianPrimary.offset c (d : ℝ) x‖ = dist x c / (d : ℝ) := by
    rw [GaussianPrimary.offset, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdPos.le),
      ← dist_eq_norm, div_eq_inv_mul]
  have hDenPos : 0 < (1 + dist x c / (d : ℝ)) ^ P := pow_pos (by positivity) P
  obtain ⟨hS1, hS2⟩ := hSlow ξ a b (d : ℝ) (GaussianPrimary.offset c (d : ℝ) x) B_freq M_shape
    hdPos.le hd1 hξ hBf0 hMs0 ha hb
  have hC1 := forcingJet_comp_offset_at_width (Ω := Ω) hH hRatio hS1
  have hC2 := forcingJet_comp_offset_at_width (Ω := Ω) hH hRatio hS2
  have hxSing : ({x} : Set (E n)) ⊆ Ω := Set.singleton_subset_iff.mpr hxΩ
  have hSc1 := ForcingJet.scale hΩ hxSing scale hC1
  have hSc2 := ForcingJet.scale hΩ hxSing scale hC2
  have hF1 := ForcingJet.congr hΩ hxSing hSc1 (fun y hy => (hEq y hy).1)
  have hF2 := ForcingJet.congr hΩ hxSing hSc2 (fun y hy => (hEq y hy).2)
  have hBdEq : |scale| * (H ^ N * (C_env * (2 : ℝ) ^ N * (1 + (2 : ℝ) ^ N + B_freq) * M_shape /
      (1 + ‖GaussianPrimary.offset c (d : ℝ) x‖) ^ P)) = f_a := by
    rw [hNormOff]; dsimp only [f_a, M_mode]; ring
  rw [hBdEq] at hF1 hF2
  refine ⟨hF1.budget.2.1, hF1, hF2, ?_⟩
  dsimp only [f_a]
  rw [mul_div_cancel₀ _ hDenPos.ne']

end GaussianSlowPairAttenuation

section GrowingMenuAttenuation

/-- **Arbitrary-`(N, P)` Pointwise Attenuated `ForcingJet` for `GrowingPrimaryMenu`**:
Combines `growingPrimary_position_moments` at moments `0` and `P` with
`(1 + ‖y‖) ^ P ≤ 2 ^ P * (1 + ‖y‖ ^ P)` to yield a uniform pre-state constant `C > 0`
such that EVERY `(ρ ∈ [0, 1], p ∈ A.parameters, cut, im, y : E n)` satisfies
`ForcingJet N oneWidth univ {y} (growingPrimaryProfile ...) (C / (1 + ‖y‖) ^ P)`.
Plugs directly into `ForcingJet.product` (with `frozen`) + `sampled_gaussian_native_velocity` at
singleton `{z}` → `letterAttenuatedVelocityWindow_of_cover_and_nativeSlow` for BOTH Band 0 & Band 1! -/
theorem growingPrimaryMenu_attenuated_forcingJet {n : ℕ} {J P_param : Type*}
    [Fintype J] [NormedAddCommGroup P_param] [NormedSpace ℝ P_param]
    [FiniteDimensional ℝ P_param]
    (A : GrowingPrimaryMenu J P_param n) (N P : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ρ ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ A.parameters, ∀ cut im : Bool, ∀ y : E n,
        ForcingJet N oneWidth Set.univ {y}
          (growingPrimaryProfile (A.mark p) A.cutoff A.coordinate A.grade A.powers cut im ρ)
          (C / (1 + ‖y‖) ^ P) := by
  obtain ⟨C₀, hC₀, h0⟩ := growingPrimary_position_moments A.mark A.smoothMark A.cutoff
    A.compactCutoff A.smoothCutoff A.coordinate A.grade A.powers A.parameters
    A.compactParameters A.dampingFloor A.positive A.coercive N 0
  obtain ⟨CP, hCP, hP⟩ := growingPrimary_position_moments A.mark A.smoothMark A.cutoff
    A.compactCutoff A.smoothCutoff A.coordinate A.grade A.powers A.parameters
    A.compactParameters A.dampingFloor A.positive A.coercive N P
  let C : ℝ := (2 : ℝ) ^ P * (C₀ + CP)
  have hCpos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hCpos, fun ρ hρ p hp cut im y => ?_⟩
  have hDenPos : 0 < (1 + ‖y‖) ^ P := pow_pos (by positivity) P
  have hReg := growingPrimaryProfile_smooth (A.mark p) A.cutoff A.smoothCutoff
    A.coordinate A.grade A.powers cut im ρ
  refine ⟨hReg.contDiffOn, hReg.contDiffOn.of_le (by simp),
    div_nonneg hCpos.le hDenPos.le, fun k hk x hx => ?_⟩
  rcases Set.mem_singleton_iff.mp hx with rfl
  change (1 : ℝ) ^ k * ‖iteratedFDeriv ℝ k
      (growingPrimaryProfile (A.mark p) A.cutoff A.coordinate A.grade A.powers cut im ρ) x‖ ≤
    C / (1 + ‖x‖) ^ P
  rw [one_pow, one_mul, le_div_iff₀ hDenPos, mul_comm]
  have hexp : Real.exp (-(A.dampingFloor / 4) * ‖x‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := sq_nonneg ‖x‖; have := A.positive; nlinarith)
  have h1p : (1 + ‖x‖) ^ P ≤ (2 : ℝ) ^ P * (1 + ‖x‖ ^ P) := by
    by_cases hy : ‖x‖ ≤ 1
    · calc
        (1 + ‖x‖) ^ P ≤ (2 : ℝ) ^ P := pow_le_pow_left₀ (by positivity) (by linarith) P
        _ = (2 : ℝ) ^ P * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ P * (1 + ‖x‖ ^ P) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) P)) (by positivity)
    · have hy1 : 1 < ‖x‖ := not_le.mp hy
      calc
        (1 + ‖x‖) ^ P ≤ (2 * ‖x‖) ^ P := pow_le_pow_left₀ (by positivity) (by linarith) P
        _ = (2 : ℝ) ^ P * ‖x‖ ^ P := mul_pow 2 ‖x‖ P
        _ ≤ (2 : ℝ) ^ P * (1 + ‖x‖ ^ P) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hb0 : ‖iteratedFDeriv ℝ k
      (growingPrimaryProfile (A.mark p) A.cutoff A.coordinate A.grade A.powers cut im ρ) x‖ ≤ C₀ := by
    simpa only [pow_zero, one_mul] using (h0 cut im ρ hρ p hp x k hk).trans (mul_le_of_le_one_right hC₀.le hexp)
  have hbP : ‖x‖ ^ P * ‖iteratedFDeriv ℝ k
      (growingPrimaryProfile (A.mark p) A.cutoff A.coordinate A.grade A.powers cut im ρ) x‖ ≤ CP :=
    (hP cut im ρ hρ p hp x k hk).trans (mul_le_of_le_one_right hCP.le hexp)
  calc
    (1 + ‖x‖) ^ P * ‖iteratedFDeriv ℝ k
        (growingPrimaryProfile (A.mark p) A.cutoff A.coordinate A.grade A.powers cut im ρ) x‖
        ≤ ((2 : ℝ) ^ P * (1 + ‖x‖ ^ P)) * ‖iteratedFDeriv ℝ k
            (growingPrimaryProfile (A.mark p) A.cutoff A.coordinate A.grade A.powers cut im ρ) x‖ :=
          mul_le_mul_of_nonneg_right h1p (norm_nonneg _)
    _ = (2 : ℝ) ^ P * (‖iteratedFDeriv ℝ k
          (growingPrimaryProfile (A.mark p) A.cutoff A.coordinate A.grade A.powers cut im ρ) x‖ +
          ‖x‖ ^ P * ‖iteratedFDeriv ℝ k
            (growingPrimaryProfile (A.mark p) A.cutoff A.coordinate A.grade A.powers cut im ρ) x‖) := by ring
    _ ≤ (2 : ℝ) ^ P * (C₀ + CP) :=
          mul_le_mul_of_nonneg_left (add_le_add hb0 hbP) (by positivity)
    _ = C := rfl

/-- **Singleton Attenuated Native Velocity (`attenuated_native_velocity_of_growing_profile`)**:
Combines `growingPrimaryMenu_attenuated_forcingJet` with any smooth local amplitude mask `frozen`
(`ForcingJet (N + 1) oneWidth univ {offset c d z} frozen base`) and `sampled_gaussian_native_velocity`
at `Z := {z}` to produce exact `(1 + dist z center / d) ^ (-P)` attenuated `ForcingJet N d U {z}`
bounds on BOTH `.1` and `.2` of `fullIntegerVelocityOperators tab e · (some i)` — works identically
for BOTH Band-0 (`key = .inl i.val`) and Band-1 (`key = .inr i.val`)! -/
theorem attenuated_native_velocity_of_growing_profile
    {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    {J P_param : Type*} [Fintype J] [NormedAddCommGroup P_param] [NormedSpace ℝ P_param]
    [FiniteDimensional ℝ P_param]
    (A : GrowingPrimaryMenu J P_param n) (N P : ℕ) :
    ∃ C_menu : ℝ, 0 < C_menu ∧
      ∀ {W : QuarticWeight n M} (i : Fin W.count) (key : Reg)
        (tab : WeightCarrierTable W) (φ : Reg → E n → ℝ) (wave : Reg → ℝ),
        tab.phase i = materialIntegerPhase (Finsupp.single key 1) φ wave →
        ∀ (e : OpenPartialHomeomorph M (E n)), e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M →
        ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ (W.imagField i) →
        ∀ (d : Pos), (d : ℝ) ≤ 1 → wave key = (d : ℝ) ^ 2 →
        ∀ (U : Set (E n)), IsOpen U → U ⊆ e.target →
        ∀ (center : E n) (ξ : StrongDual ℝ (E n)) (frozen : E n → ℝ)
          (ρ_scale base : ℝ) (ρ_cut : ℝ), ρ_cut ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (p : P_param), p ∈ A.parameters →
        let a : E n → E (criticalDim n) := fun y =>
          frozen y • (A.mark p).chartAmplitude A.cutoff A.coordinate A.grade A.powers true false ρ_cut y
        let b : E n → E (criticalDim n) := fun y =>
          frozen y • (A.mark p).chartAmplitude A.cutoff A.coordinate A.grade A.powers true true ρ_cut y
        Set.EqOn (φ key) (GaussianPrimary.phase ξ center) U →
        Set.EqOn (W.realField i ∘ (e.symm : E n → M)) (ρ_scale • GaussianPrimary.realPosition ξ a b center d) U →
        Set.EqOn (W.imagField i ∘ (e.symm : E n → M)) (ρ_scale • GaussianPrimary.imagPosition ξ a b center d) U →
        ∀ z ∈ U,
        ForcingJet (N + 1) oneWidth Set.univ {GaussianPrimary.offset center (d : ℝ) z} frozen base →
        let fee_att : ℝ := |ρ_scale| * ((2 : ℝ) ^ (N + 1) * base * C_menu) * (1 + (2 : ℝ) ^ N * ‖ξ‖)
        ForcingJet N d U {z} (fun x => (fullIntegerVelocityOperators tab e x (some i)).1)
          (fee_att / (1 + dist z center / (d : ℝ)) ^ P) ∧
        ForcingJet N d U {z} (fun x => (fullIntegerVelocityOperators tab e x (some i)).2)
          (fee_att / (1 + dist z center / (d : ℝ)) ^ P) := by
  obtain ⟨C_menu, hCpos, hMenu⟩ := growingPrimaryMenu_attenuated_forcingJet A (N + 1) P
  refine ⟨C_menu, hCpos, ?_⟩
  intro W i key tab φ wave hKey e he hIm d hd1 hWave U hU hUtarg center ξ frozen
    ρ_scale base ρ_cut hρCut p hp a b hPhase hReal hImag z hzU hFrozen fee_att
  let y : E n := GaussianPrimary.offset center (d : ℝ) z
  have hNormY : ‖y‖ = dist z center / (d : ℝ) := by
    dsimp only [y]
    rw [GaussianPrimary.offset, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr d.property.le),
      ← dist_eq_norm, div_eq_inv_mul]
  have hdPos : 0 < (d : ℝ) := d.property
  have hDenPos : 0 < (1 + dist z center / (d : ℝ)) ^ P := pow_pos (by positivity) P
  have hProf (im : Bool) :
      ForcingJet (N + 1) oneWidth Set.univ {y}
        (fun u => GaussianPrimary.envelope u •
          (frozen u • (A.mark p).chartAmplitude A.cutoff A.coordinate A.grade A.powers true im ρ_cut u))
        (((2 : ℝ) ^ (N + 1) * base * C_menu) / (1 + dist z center / (d : ℝ)) ^ P) := by
    have hM := hMenu ρ_cut hρCut p hp true im y
    have hProd := ForcingJet.product isOpen_univ (Set.subset_univ {y}) hFrozen hM
    have hEqFun : (fun u => frozen u •
        growingPrimaryProfile (A.mark p) A.cutoff A.coordinate A.grade A.powers true im ρ_cut u) =
        (fun u => GaussianPrimary.envelope u •
          (frozen u • (A.mark p).chartAmplitude A.cutoff A.coordinate A.grade A.powers true im ρ_cut u)) := by
      funext u
      change frozen u • (GaussianPrimary.envelope u • _) = _
      exact smul_comm _ _ _
    have hBd : (2 : ℝ) ^ (N + 1) * base * (C_menu / (1 + ‖y‖) ^ P) =
        ((2 : ℝ) ^ (N + 1) * base * C_menu) / (1 + dist z center / (d : ℝ)) ^ P := by
      rw [hNormY]; ring
    rw [hBd] at hProd
    exact ForcingJet.congr isOpen_univ (Set.subset_univ {y}) hProd (fun u _ => (congrFun hEqFun u).symm)
  have hImg : GaussianPrimary.offset center (d : ℝ) '' {z} = {y} := Set.image_singleton
  have hRes := sampled_gaussian_native_velocity i key tab φ wave hKey e he hIm N d hd1 hWave
    U Set.univ {z} hU isOpen_univ (Set.singleton_subset_iff.mpr hzU) hUtarg
    center ξ a b ρ_scale (((2 : ℝ) ^ (N + 1) * base * C_menu) / (1 + dist z center / (d : ℝ)) ^ P)
    (fun _ _ => Set.mem_univ _) hPhase hReal hImag
    (by rw [hImg]; exact hProf false) (by rw [hImg]; exact hProf true)
  have hFeeEq : |ρ_scale| * (((2 : ℝ) ^ (N + 1) * base * C_menu) / (1 + dist z center / (d : ℝ)) ^ P) *
      (1 + (2 : ℝ) ^ N * ‖ξ‖) = fee_att / (1 + dist z center / (d : ℝ)) ^ P := by
    dsimp only [fee_att]; ring
  simpa only [hFeeEq] using hRes

end GrowingMenuAttenuation

#print axioms letterAttenuatedVelocityWindow_of_observed_and_singleMode
#print axioms letterAttenuatedVelocityWindow_of_observed_and_nativeSlow
#print axioms fullIntegerVelocityOperators_zero_mean
#print axioms letterAttenuatedVelocityWindow_of_cover_and_nativeSlow
#print axioms forcingJet_innerSL_at_point
#print axioms gaussianSlowPair_attenuated_at_offset
#print axioms forcingJet_comp_offset_at_width
#print axioms gaussianSlowPair_comp_offset_attenuated
#print axioms growingPrimaryMenu_attenuated_forcingJet
#print axioms attenuated_native_velocity_of_growing_profile

end CriticalEmbedding.Feedback.Neon2MainPrimaryAttenuation
