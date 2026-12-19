import CriticalEmbedding.Feedback.Neon2TwoBandDrivenClosure
import CriticalEmbedding.Feedback.Neon2HighOrderAttenuationBridge

/-!
# End-to-End Attenuated Two-Band Driven Closure (`Neon2AttenuatedDrivenClosure`)

Zero-`Coefficients/` (ZERO `NativeMatchedSheets`, ZERO `MaterialHaarRoom`) end-to-end orchestration
module upgrading `Neon2TwoBandDrivenClosure.physicalQuarticPacketSolve_of_twoBand_enlarged_driven`
to propagate **arbitrary-order `LetterAttenuatedVelocityWindow`** across ALL stages (`Stage 0`,
`Stage 1`, `Cross Stage`, and `Stage 2`) with **ZERO circularity** and **ZERO order-growth in any
`h`-exponent**:

1. **Section 1 — Clean Attenuation Combinators & Stage Packaging**:
   - `letterAttenuatedVelocityWindow_scale_prior`: scales a `MixedPhysicalWeight` across distinct
     prior degrees (`0 → 1` for `P = √A_tight • P₀`).
   - `letterAttenuatedVelocityWindow_to_modeVelocityWindow`: drops the mean slot into
     `ModeVelocityWindow` (directly feeding `smul_mixedFourthZeroTensor_forcingJet_at_coarse`).
   - `letterAttenuatedVelocityWindow_mergeLeftRight_left`: transports left-register attenuated
     windows from `live_L` (with left key metadata) to `live_both` (with merged left+right key
     metadata, even for right keys `Sum.inr k` whose filtered mode sum vanishes!).
   - `enlargedBand0AttenuatedHarmonicReceipts_lower_order`: lowers `J₂' ≤ J₂` on
     `EnlargedBand0AttenuatedHarmonicReceipts` so ONE unified W3 receipt at `max (grade_t + 2) N_out`
     serves BOTH standard feedback return AND arbitrary-order attenuated return.
   - `twoTier_attenuated_scale_P`: promotes `P₀` (`prior = 0`, `loss ≤ cost₁.primary.loss`) to
     `P = √A_tight • P₀` (`prior = 1`, `loss ≤ ((bookOf K₂).2 1).loss`).
   - `EnlargedBand0AttenuatedStage`: unified single-letter harmonic package for Stages 0 & 1.
2. **Section 2 — Pre-State Attenuated Rates & Entry Limit**:
   - `attenuatedStage0RatePre`, `attenuatedStage1RatePre`, `attenuatedCrossRatePre`, and
     `exists_twoBand_attenuated_entry_limit` (100% pure pre-state, ZERO dependence on `p`!).
3. **Section 3 — Master Theorem (`physicalQuarticPacketSolve_of_twoBand_attenuated_driven`)**:
   - Chains Band-0 `U` → Stage 0 `A₀ = Y_w` → Stage 1 `A₁ = Z_w` → unit `ForcingJet J₂ coarse` on
     `A_tight⁻¹ • E_40` → Stage-2 Band-1 producer `(φ_R, tune_R, P₀, coverP₀, mean₀_R, ...)` →
     Cross Stage `A_R` → appended `V₂ = Y_w + P`, `Z₂ = Z_w + R` (all carrying arbitrary-order
     `LetterAttenuatedVelocityWindow` with `loss ≤ ((bookOf K₂f).2 k).loss`) → Stage 2 `A_{U_4}` →
     **`PhysicalQuarticPacketSolve`** inside the `16`-book!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2AttenuatedDrivenClosure

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2TwoScaleCrossResponse hiding HasOnlyLeftLabels HasSomeRightLabel
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
open CriticalEmbedding.Feedback.Neon2UnifiedFourthClosure
open CriticalEmbedding.Feedback.Neon2LeftRightPhases
open CriticalEmbedding.Feedback.Neon2CoarseHighOrderFourth
open CriticalEmbedding.Feedback.Neon2Band0HighOrderReturn
open CriticalEmbedding.Feedback.Neon2TwoBandSplitWithGerm
open CriticalEmbedding.Feedback.Neon2LetterAttenuation
open CriticalEmbedding.Feedback.Neon2StageAttenuationBridge
open CriticalEmbedding.Feedback.Neon2HighOrderAttenuationBridge
open CriticalEmbedding.Feedback.Neon2TwoBandDrivenClosure

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Clean Attenuation Combinators & Stage Packaging -/

section Combinators

variable {«ι» Cut M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]

local notation "X" => E n
local notation "IM" => 𝓘(ℝ, E n)
local notation "IY" => 𝓘(ℝ, E (criticalDim n))
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- Opaque parameter transport for `LetterAttenuatedVelocityWindow`, avoiding `whnf` unfolding
of `ForcingSeedRate` / `NativeGridSeedCosts` `let` bindings. -/
theorem letterAttenuatedVelocityWindow_congr_params
    {L : MixedPhysicalSite Reg «ι» n M} {W : Weight}
    {o : «ι»} {N P : ℕ} {ell₁ ell₂ : Pos} {r₁ r₂ : ForcingSeedRate} {τ₁ τ₂ : ℝ} {prior : ℕ}
    {keyOwner : Reg → «ι»} {keyCenter : Reg → X} {keyScale : Reg → Pos}
    {key : Reg} {C_att : ℝ} {z : X}
    (hv : ell₁ = ell₂) (hr : r₁ = r₂) (hτ : τ₁ = τ₂)
    (h : LetterAttenuatedVelocityWindow L W o N P ell₁ r₁ τ₁ prior keyOwner keyCenter keyScale key C_att z) :
    LetterAttenuatedVelocityWindow L W o N P ell₂ r₂ τ₂ prior keyOwner keyCenter keyScale key C_att z := by
  subst hv; subst hr; subst hτ; exact h

/-- Scaling a `MixedPhysicalWeight` by `c ≥ 0` preserves `LetterAttenuatedVelocityWindow` across
distinct prior degrees `prior₁ → prior₂` (e.g., `0 → 1` for `P = √A_tight • P₀`). -/
theorem letterAttenuatedVelocityWindow_scale_prior
    {L : MixedPhysicalSite Reg «ι» n M} {W : Weight}
    {o : «ι»} {N P : ℕ} {ell : Pos} {rate rateOut : ForcingSeedRate} {τ : ℝ} {prior₁ prior₂ : ℕ}
    {keyOwner : Reg → «ι»} {keyCenter : Reg → X} {keyScale : Reg → Pos}
    {key : Reg} {c C_att : ℝ} {z : X} (hc : 0 ≤ c) (hCnn : 0 ≤ C_att)
    (hImag : ∀ l, ContMDiff IM IY ∞ (W.weight.imagField l))
    (hRate : c * rate.value L.amplitude L.δ τ prior₁ ≤ rateOut.value L.amplitude L.δ τ prior₂)
    (h : LetterAttenuatedVelocityWindow L W o N P ell rate τ prior₁ keyOwner keyCenter keyScale key C_att z) :
    LetterAttenuatedVelocityWindow L (scaleMixedWeight W c) o N P ell rateOut τ prior₂
      keyOwner keyCenter keyScale key C_att z := by
  have hδPos : 0 < L.δ := Real.rpow_pos_of_pos L.positive _
  let val₁ : ℝ := c * rate.value L.amplitude L.δ τ prior₁
  have hval₁NN : 0 ≤ val₁ := mul_nonneg hc (rate.value_nonneg L.positive.le hδPos.le τ prior₁)
  let cAdj : ℝ := val₁ * L.δ ^ (3 * (prior₁ : ℝ) / 2)
  have hcAdjNN : 0 ≤ cAdj := mul_nonneg hval₁NN (Real.rpow_nonneg hδPos.le _)
  let rTmp : ForcingSeedRate := ⟨cAdj.toNNReal, 0⟩
  have hrTmpEq : rTmp.value L.amplitude L.δ τ prior₁ = val₁ := by
    unfold rTmp ForcingSeedRate.value
    simp only [NNReal.coe_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one, Real.coe_toNNReal _ hcAdjNN]
    dsimp only [cAdj]
    rw [mul_assoc, ← Real.rpow_add hδPos]
    have hexp : 3 * (prior₁ : ℝ) / 2 + -3 * (prior₁ : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero, mul_one]
  obtain ⟨O, fees, hO, hz, hsub, htab, hpays, hatt⟩ :=
    h.scale hc hCnn hImag (rateOut := rTmp) (le_of_eq hrTmpEq.symm)
  rw [hrTmpEq] at hatt
  refine ⟨O, fees, hO, hz, hsub, htab, ?_, ?_⟩
  · exact ⟨hpays.nonneg, (hpays.bound.trans_eq hrTmpEq).trans hRate⟩
  · exact hatt.trans (mul_le_mul_of_nonneg_left hRate hCnn)

/-- Any `LetterAttenuatedVelocityWindow` directly implies `ModeVelocityWindow` (dropping the mean slot). -/
theorem letterAttenuatedVelocityWindow_to_modeVelocityWindow
    {L : MixedPhysicalSite Reg «ι» n M} {W : Weight}
    {o : «ι»} {N P : ℕ} {ell : Pos} {rate : ForcingSeedRate} {τ : ℝ} {prior : ℕ}
    {keyOwner : Reg → «ι»} {keyCenter : Reg → X} {keyScale : Reg → Pos}
    {key : Reg} {C_att : ℝ} {z : X}
    (h : LetterAttenuatedVelocityWindow L W o N P ell rate τ prior keyOwner keyCenter keyScale key C_att z) :
    ModeVelocityWindow L W o N ell rate τ prior z := by
  obtain ⟨O, fees, hO, hz, hsub, htab, hpays, _⟩ := h
  refine ⟨O, fun a => fees (some a), hO, hz, hsub, fun a => htab (some a), ?_⟩
  have hsumNN : 0 ≤ ∑ a : Fin W.weight.count, fees (some a) :=
    Finset.sum_nonneg fun a _ => (htab (some a)).1.budget.2.1
  have hnoneNN : 0 ≤ fees none := (htab none).1.budget.2.1
  have hsumLe : (∑ a : Fin W.weight.count, fees (some a)) ≤ ∑ a : Option (Fin W.weight.count), fees a := by
    rw [Fintype.sum_option]; linarith only [hnoneNN]
  exact hpays.down hsumNN hsumLe

/-- Merge left and right key-metadata tables on `ℕ ⊕ ℕ`, leaving `Sum.inl` untouched. -/
def mergeLeftRightKeys {α : Type*} (fL fR : Reg → α) : Reg → α
  | .inl k => fL (.inl k)
  | .inr k => fR (.inl k)

/-- **Left-to-Both Attenuated Transport (ZERO circularity with Stage-2 right keys!)**:
For ANY left-labelled weight `W` (`HasOnlyLeftLabels W`), replacing right phases/waves AND right
key metadata `(keyOwner_R, keyCenter_R, keyScale_R)` preserves `LetterAttenuatedVelocityWindow`
for **EVERY `key : Reg`** (both `Sum.inl k` and `Sum.inr k`!) with **ZERO rate change**! -/
theorem letterAttenuatedVelocityWindow_mergeLeftRight_left
    (site : MixedPhysicalSite Reg «ι» n M)
    (φ_L φ_R : Reg → M → ℝ) (tune_L tune_R : Reg → ℝ)
    (W : Weight) (hleft : HasOnlyLeftLabels W)
    (o : «ι») (N P : ℕ) (ell : Pos) (rate : ForcingSeedRate) (τ : ℝ) (prior : ℕ)
    (keyOwner_L keyOwner_R : Reg → «ι»)
    (keyCenter_L keyCenter_R : Reg → X)
    (keyScale_L keyScale_R : Reg → Pos)
    {C_att : ℝ} (hCnn : 0 ≤ C_att) (z : X)
    (hL : ∀ key : Reg, LetterAttenuatedVelocityWindow (site.withMaterialPhases φ_L tune_L) W
      o N P ell rate τ prior keyOwner_L keyCenter_L keyScale_L key C_att z) :
    ∀ key : Reg, LetterAttenuatedVelocityWindow
      (site.withMaterialPhases (mergeLeftRightPhases φ_L φ_R) (mergeLeftRightWaves tune_L tune_R))
      W o N P ell rate τ prior
      (mergeLeftRightKeys keyOwner_L keyOwner_R)
      (mergeLeftRightKeys keyCenter_L keyCenter_R)
      (mergeLeftRightKeys keyScale_L keyScale_R) key C_att z := by
  intro key
  have hφ : ∀ a : Fin W.weight.count, ∀ k ∈ (W.label a).support,
      φ_L k = mergeLeftRightPhases φ_L φ_R k := by
    intro a k hk
    cases k with
    | inl m => rfl
    | inr m => exact False.elim ((Finsupp.mem_support_iff.mp hk) (hleft a m))
  have hw : ∀ a : Fin W.weight.count, ∀ k ∈ (W.label a).support,
      tune_L k = mergeLeftRightWaves tune_L tune_R k := by
    intro a k hk
    cases k with
    | inl m => rfl
    | inr m => exact False.elim ((Finsupp.mem_support_iff.mp hk) (hleft a m))
  cases key with
  | inl m =>
    have htr := letterAttenuatedVelocityWindow_congr_phases site φ_L (mergeLeftRightPhases φ_L φ_R)
      tune_L (mergeLeftRightWaves tune_L tune_R) W hφ hw o N P ell rate τ prior
      keyOwner_L keyCenter_L keyScale_L (Sum.inl m) C_att z (hL (Sum.inl m))
    simpa only [LetterAttenuatedVelocityWindow, keyAttenWeight, mergeLeftRightKeys] using htr
  | inr m =>
    have htr := letterAttenuatedVelocityWindow_congr_phases site φ_L (mergeLeftRightPhases φ_L φ_R)
      tune_L (mergeLeftRightWaves tune_L tune_R) W hφ hw o N P ell rate τ prior
      keyOwner_L keyCenter_L keyScale_L (Sum.inl 0) C_att z (hL (Sum.inl 0))
    obtain ⟨O, fees, hO, hz, hsub, htab, hpays, _⟩ := htr
    refine ⟨O, fees, hO, hz, hsub, htab, hpays, ?_⟩
    have hempty : Finset.univ.filter (fun a : Fin W.weight.count => Sum.inr m ∈ (W.label a).support) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp ha).2) (hleft a m)
    rw [hempty, Finset.sum_empty, mul_zero]
    exact mul_nonneg hCnn (rate.value_nonneg site.positive.le (Real.rpow_pos_of_pos site.positive _).le τ prior)

omit [CompactSpace M] in
/-- Lower derivative order `J' ≤ J` on `EnlargedBand0AttenuatedHarmonicReceipts` with ZERO rate change! -/
theorem enlargedBand0AttenuatedHarmonicReceipts_lower_order
    [DecidableEq Cut] [Fintype Cut]
    {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {β : Module.Basis (Fin n) ℝ (StrongDual ℝ X)}
    {basis : Module.Basis (Fin n) ℝ X}
    {U V Z : Weight} {t : Fin 2}
    {site : MixedPhysicalSite Reg «ι» n M} {phase : Reg → M → ℝ} {wave : Reg → ℝ}
    {r m₀ : ℕ} {rawRates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z t.castSucc Cut}
    {origin : «ι» → X} {mesh : Pos} {cellIdx : Cut → Fin n → ℤ}
    {R_harm : ℝ≥0}
    {keyOwner : Reg → «ι»} {keyCenter : Reg → X} {keyScale : Reg → Pos} {P_mom : ℕ}
    {J' J : ℕ} (hle : J' ≤ J) {fixed growth : ℝ≥0}
    (h : EnlargedBand0AttenuatedHarmonicReceipts (q := q) j β basis site phase wave r m₀ rawRates cost
      A origin mesh cellIdx R_harm keyOwner keyCenter keyScale P_mom J fixed growth) :
    EnlargedBand0AttenuatedHarmonicReceipts (q := q) j β basis site phase wave r m₀ rawRates cost
      A origin mesh cellIdx R_harm keyOwner keyCenter keyScale P_mom J' fixed growth := by
  intro a ha
  obtain ⟨owner, domain, sample, u, f, h1, h2, h3, h4, h5, h6, h7, hre, him, hatt, hcube⟩ := h a ha
  have hre' := hre.change_width (v := u) hle Subset.rfl Subset.rfl
  have him' := him.change_width (v := u) hle Subset.rfl Subset.rfl
  simp only [div_self u.property.ne', max_self, one_pow, one_mul] at hre' him'
  refine ⟨owner, domain, sample, u, f, h1, h2, h3, h4, h5, h6, h7, hre', him', ?_, hcube⟩
  intro key hkey z hz
  have h1' := (hatt key hkey z hz).1.change_width (v := u) hle Subset.rfl Subset.rfl
  have h2' := (hatt key hkey z hz).2.change_width (v := u) hle Subset.rfl Subset.rfl
  simp only [div_self u.property.ne', max_self, one_pow, one_mul] at h1' h2'
  exact ⟨h1', h2'⟩

/-- Promote `P₀`'s attenuated stage-0 velocity window (at `P_P0`, `P_P0.loss ≤ cost₁.primary.loss`)
to `P = scaleMixedWeight P₀ (√A_tight)` at `P_P := P_P0.times ⟨1, L_A⟩` (`prior = 1`) with
`P_P.loss ≤ ((bookOf K₂).2 1).loss`! -/
theorem twoTier_attenuated_scale_P
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (cost₁ : NativeGridSeedCosts) (extra₀ extra₁ C_P : ℝ≥0)
    (hwidth : site.exponent = blockExponent r +
      2 * (twoTierSampling (q := q) j β basis site.atlas
        ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost₁ extra₀ extra₁ C_P).β)
    (P₀ : Weight) (hP₀imag : ∀ l, ContMDiff IM IY ∞ (P₀.weight.imagField l))
    (N P_mom : ℕ) (P_P0 : ForcingSeedRate) (hLossP0 : P_P0.loss ≤ cost₁.primary.loss)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos)
    {C_P0 : ℝ} (hCP0 : 0 ≤ C_P0) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let depthₛ := nativeGridFeedbackDepth n r
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ
        (K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀) (nativeGridCountRate «ι» n)
    let K₂ := twoTierCost₂ (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let L_A := twoTierTightLoss (q := q) j β basis site.atlas win r m₀ rawRates cost₁
    let A_tight := site.δ ^ (-3 : ℝ) * site.amplitude ^ (-2 * (L_A : ℝ) * τ)
    let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
    let P_P := P_P0.times ⟨1, L_A⟩
    let live := site.withMaterialPhases phase wave
    (∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live P₀ a N P_mom meshFine P_P0 τ 0
        keyOwner keyCenter keyScale key C_P0 z) →
    P_P.loss ≤ ((bookOf K₂).2 1).loss ∧
    (∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live P a N P_mom meshFine P_P τ 1
        keyOwner keyCenter keyScale key C_P0 z) := by
  intro win depthₛ ratesₛ bookOf K₂ samp τ meshFine L_A A_tight P P_P live hP₀att
  have hsc := twoTier_tightScale_bounds (q := q) j β basis site r m₀ rawRates cost₁ extra₀ extra₁ C_P hwidth
  have hdom := twoTier_slot1_and_slot2_dominance (q := q) j β basis site.atlas win
    r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hδPos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have hLossLe : P_P.loss ≤ ((bookOf K₂).2 1).loss := by
    have h1 : P_P.loss ≤ twoTierAuxPrimaryLoss (q := q) j β basis site.atlas win r m₀ rawRates cost₁ :=
      add_le_add hLossP0 le_rfl
    exact h1.trans hdom.2.2.2.2.2.2.2.2.1
  refine ⟨hLossLe, fun key a z hz => ?_⟩
  have hRateEq : Real.sqrt A_tight * P_P0.value site.amplitude site.δ τ 0 =
      P_P.value site.amplitude site.δ τ 1 := by
    have h1 : Real.sqrt A_tight = (⟨1, L_A⟩ : ForcingSeedRate).value site.amplitude site.δ τ 1 := by
      rw [← abs_of_pos hsc.2.1]; exact hsc.2.2.1
    rw [h1, mul_comm]
    exact (ForcingSeedRate.value_times P_P0 ⟨1, L_A⟩ site.positive hδPos τ 0 1).symm
  exact letterAttenuatedVelocityWindow_scale_prior hsc.2.1.le hCP0 hP₀imag
    (le_of_eq hRateEq) (hP₀att key a z hz)

/-- Unified enlarged-room attenuated single-letter harmonic stage for Band-0 Stages 0 & 1 (`t : Fin 2`):
carries ONE `EnlargedBand0AttenuatedHarmonicReceipts` at `max (grade_t + 2) N_out` and `P_mom`
(matching W3's `weighted_driven_harmonic_complete_split_package` +
`weighted_driven_enlarged_band0_attenuated_receipts` verbatim!). -/
structure EnlargedBand0AttenuatedStage
    [DecidableEq Cut] [Fintype Cut]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (K_actual : NativeGridSeedCosts)
    (origin : «ι» → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (R_harm : ℝ≥0)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos) (P_mom : ℕ)
    (R_key : ℝ)
    (N_out : ℕ) (fixed_hi growth : ℝ≥0)
    {U V Z : Weight} {t : Fin 2}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut)
    (windows : Cut → Set M)
    extends EnlargedDrivenStage site phase wave r m₀ G windows where
  hsingleKeySupp : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
    ∀ key ∈ (mixedGridLabel G.labels a).support,
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆
        (site.chart (keyOwner key)).symm '' Metric.closedBall (keyCenter key) R_key
  hreceiptAtt : ∀ (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K_actual U V Z t.castSucc Cut),
    A.spectrum = G →
    (∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
      ∃ b : Fin G.count, mixedGridCell A.spectrum.labels a = mixedGridCell G.labels b ∧
        mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels b ∧
        A.modes a = p b ∧ A.data.wavelength a = harm.wavelength b) →
    EnlargedBand0AttenuatedHarmonicReceipts (q := q) j β basis site phase wave r m₀ rawRates K_actual A
      origin mesh cellIdx R_harm keyOwner keyCenter keyScale P_mom
      (max (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) t.castSucc + 2) N_out)
      fixed_hi growth

end Combinators

/-! ## Section 2: Pre-State Attenuated Rate Builders & Entry Limit -/

section PreStateLimits

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis (Fin n) ℝ (E n))

local notation "X" => E n

/-- Pure pre-state arbitrary-order Stage-0 (`A₀ = Y_w`) attenuated return rate. -/
def attenuatedStage0RatePre
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (K₁p : NativeGridSeedCosts)
    (R_harm : ℝ≥0) (N_Y : ℕ) (fixed₀_hi : ℝ≥0)
    (meanRate₀_hi R_U : ForcingSeedRate) : ForcingSeedRate :=
  let depthₛ := nativeGridFeedbackDepth n r
  let N_in := N_Y + 3 + depthₛ
  let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
  let pricesₛ := K₁p.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
  let cut_in := ForcingSeedRate.fixed (carrierObservationCutoffPrice atlas N_in)
  let ret := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
    (ratesₛ 0) N_Y depthₛ (pricesₛ.det 0)
  let rate_in := foldedPhysicalSeedRate j N_in 1 cut_in R_U (ForcingSeedRate.fixed 0) (ForcingSeedRate.fixed 0) 0
  let mixedRate := highOrderMultiRate rate_in ret.2.coefficient
  meanRate₀_hi.plus (enlargedBand0HighOrderModeRatePre (q := q) j β basis atlas win r m₀ rawRates
    K₁p 0 R_harm N_Y fixed₀_hi twoBandDrivenGrowth mixedRate)

/-- Pure pre-state arbitrary-order Stage-1 (`A₁ = Z_w`, zero mean) attenuated return rate, using
UNPADDED `middle₁.mean 1` so `P_Z_hi.loss ≤ ((bookOf cost₁).2 2).loss` with ZERO padding contamination! -/
def attenuatedStage1RatePre
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (middle₁ mid₁p : NativeGridSeedCosts)
    (R_harm : ℝ≥0) (N_Z : ℕ) (fixed₁_hi : ℝ≥0)
    (R_U R_Y : ForcingSeedRate) : ForcingSeedRate :=
  let depthₛ := nativeGridFeedbackDepth n r
  let N_in := N_Z + 3 + depthₛ
  let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
  let pricesₛ := mid₁p.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
  let cut_in := ForcingSeedRate.fixed (carrierObservationCutoffPrice atlas N_in)
  let ret := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
    (ratesₛ 1) N_Z depthₛ (pricesₛ.det 1)
  let rate_in := foldedPhysicalSeedRate j N_in 1 cut_in R_U R_Y (ForcingSeedRate.fixed 0) 1
  let mixedRate := highOrderMultiRate rate_in ret.2.coefficient
  (middle₁.mean 1).plus (enlargedBand0HighOrderModeRatePre (q := q) j β basis atlas win r m₀ rawRates
    mid₁p 1 R_harm N_Z fixed₁_hi twoBandDrivenGrowth mixedRate)

/-- Pure pre-state arbitrary-order Cross-Stage (`A_R`, zero mean) attenuated return rate. -/
def attenuatedCrossRatePre
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (K₂ : NativeGridSeedCosts) (N_R : ℕ)
    (R_U R_P : ForcingSeedRate) : ForcingSeedRate :=
  let depthₛ := nativeGridFeedbackDepth n r
  let N_in := N_R + 3 + depthₛ
  let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
  let pricesₛ := K₂.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
  let cut_in := ForcingSeedRate.fixed (carrierObservationCutoffPrice atlas N_in)
  let ret := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
    (ratesₛ 1) N_R depthₛ (pricesₛ.det 1)
  let rate_in := foldedPhysicalSeedRate j N_in 1 cut_in R_U R_P (ForcingSeedRate.fixed 0) 1
  let mixedRate := highOrderMultiRate rate_in ret.2.coefficient
  let chartN : ℝ≥0 := returnedVelocityChartPrice
    (atlas.returnedVelocityTransition win.window win.closed win.inside N_R) N_R
  let many_R := mixedActiveSeedRate 3 pricesₛ.primaryCount
    (ForcingSeedRate.fixed (nativeGridCountRate «ι» n)) mixedRate
  (K₂.mean 1).plus ((ForcingSeedRate.fixed chartN).times many_R)

/-- **Pure Pre-State Attenuated Entry Limit (`exists_twoBand_attenuated_entry_limit`)**:
Shrinks `exists_twoTier_full_entry_limit` (at `extra₀, extra₁` using `fixed₀_hi, fixed₁_hi`)
so that ONE pure pre-state threshold `limit : Pos` simultaneously funds:
1. All base two-tier + enlarged caps (`exists_twoTier_full_entry_limit`),
2. `subsetGermReturn` gain caps for Stage 0 (at `N_Y`), Stage 1 (at `N_Z`), and Cross Stage (at `N_R`),
3. Global unit `ForcingJet J₂ coarse` on `A_tight⁻¹ • E_40` using `(P₁_hi, P_Y_hi, P_Z_hi)`! -/
theorem exists_twoBand_attenuated_entry_limit
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (cost₁ : NativeGridSeedCosts)
    (R_harm fixed₀_hi fixed₁_hi C_P C_M E₀ : ℝ≥0) (fraction : Pos)
    (J₂ N_Y N_Z N_R : ℕ) (P₁_hi P_Y_hi P_Z_hi : ForcingSeedRate) :
    let depthₛ := nativeGridFeedbackDepth n r
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let pricesOf := fun K : NativeGridSeedCosts =>
      K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
    let cellCount₀ := enlargedHistoryCellRate «ι» n R_harm (pricesOf cost₁).primaryCount
    let src₀ := ((bookOf cost₁).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀_hi twoBandDrivenGrowth
    let extra₀ := (pricesOf cost₁).chart 0 * (cellCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let cellCount₁ := enlargedHistoryCellRate «ι» n R_harm (pricesOf middle₁).primaryCount
    let src₁ := ((bookOf middle₁).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁_hi twoBandDrivenGrowth
    let extra₁ := (pricesOf middle₁).chart 1 * (cellCount₁.times rate₁).coefficient
    let K₁p := twoTierCost₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let mid₁p := twoTierMiddle₁Padded (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let K₂ := twoTierCost₂ (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let fullLim : Pos := (exists_twoTier_full_entry_limit (q := q) j β basis atlas win r m₀ rawRates
      kernels cost₁ extra₀ extra₁ C_P fraction C_M E₀).choose
    let ret₀ := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ 0) N_Y depthₛ ((pricesOf K₁p).det 0)
    let ret₁ := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ 1) N_Z depthₛ ((pricesOf mid₁p).det 1)
    let retR_std := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ 1) (quarticFeedbackBase m₀ depthₛ 1) depthₛ ((pricesOf K₂).det 1)
    let retR := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ 1) N_R depthₛ ((pricesOf K₂).det 1)
    ∃ limit : Pos, (limit : ℝ) ≤ (fullLim : ℝ) ∧ (limit : ℝ) < 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ (limit : ℝ) →
        ret₀.1 * (((pricesOf K₁p).det 0 : ℝ) * h ^ (physicalFeedbackGain r)) ≤ 1 ∧
        ret₁.1 * (((pricesOf mid₁p).det 1 : ℝ) * h ^ (physicalFeedbackGain r)) ≤ 1 ∧
        retR_std.1 * (((pricesOf K₂).det 1 : ℝ) * h ^ (physicalFeedbackGain r)) ≤ 1 ∧
        retR.1 * (((pricesOf K₂).det 1 : ℝ) * h ^ (physicalFeedbackGain r)) ≤ 1 ∧
        ((quarticGramSeedRate J₂ P₁_hi P_Y_hi P_Z_hi 2).coefficient : ℝ) * h ^ (2 * τ) ≤ 1 := by
  intro depthₛ ratesₛ cutsₛ pricesOf bookOf cellCount₀ src₀ rate₀ extra₀ middle₁ cellCount₁ src₁ rate₁
    extra₁ K₁p mid₁p K₂ samp τ fullLim ret₀ ret₁ retR_std retR
  have hgainPos : 0 < physicalFeedbackGain r := physicalFeedbackGain_pos r
  have hτPos : 0 < 2 * τ := by
    have := add_pos samp.beta_pos samp.eta_pos
    linarith only [this]
  have hdet0NN : 0 ≤ ((pricesOf K₁p).det 0 : ℝ) := ((pricesOf K₁p).det 0).2
  have hdet1NN : 0 ≤ ((pricesOf mid₁p).det 1 : ℝ) := ((pricesOf mid₁p).det 1).2
  have hdetRNN : 0 ≤ ((pricesOf K₂).det 1 : ℝ) := ((pricesOf K₂).det 1).2
  have hret0NN : 0 ≤ ret₀.1 := zero_le_one.trans
    (subsetGermReturn_bounds (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (ratesₛ 0) N_Y depthₛ _).1
  have hret1NN : 0 ≤ ret₁.1 := zero_le_one.trans
    (subsetGermReturn_bounds (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (ratesₛ 1) N_Z depthₛ _).1
  have hretRstdNN : 0 ≤ retR_std.1 := zero_le_one.trans
    (subsetGermReturn_bounds (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (ratesₛ 1) _ depthₛ _).1
  have hretRNN : 0 ≤ retR.1 := zero_le_one.trans
    (subsetGermReturn_bounds (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis (ratesₛ 1) N_R depthₛ _).1
  have hC0 : 0 < ret₀.1 * ((pricesOf K₁p).det 0 : ℝ) + 1 := by positivity
  have hC1 : 0 < ret₁.1 * ((pricesOf mid₁p).det 1 : ℝ) + 1 := by positivity
  have hCRstd : 0 < retR_std.1 * ((pricesOf K₂).det 1 : ℝ) + 1 := by positivity
  have hCR : 0 < retR.1 * ((pricesOf K₂).det 1 : ℝ) + 1 := by positivity
  have hCg : 0 < ((quarticGramSeedRate J₂ P₁_hi P_Y_hi P_Z_hi 2).coefficient : ℝ) + 1 := by positivity
  let cap0 : ℝ := (ret₀.1 * ((pricesOf K₁p).det 0 : ℝ) + 1)⁻¹ ^ ((physicalFeedbackGain r)⁻¹)
  let cap1 : ℝ := (ret₁.1 * ((pricesOf mid₁p).det 1 : ℝ) + 1)⁻¹ ^ ((physicalFeedbackGain r)⁻¹)
  let capRstd : ℝ := (retR_std.1 * ((pricesOf K₂).det 1 : ℝ) + 1)⁻¹ ^ ((physicalFeedbackGain r)⁻¹)
  let capR : ℝ := (retR.1 * ((pricesOf K₂).det 1 : ℝ) + 1)⁻¹ ^ ((physicalFeedbackGain r)⁻¹)
  let capG : ℝ := (((quarticGramSeedRate J₂ P₁_hi P_Y_hi P_Z_hi 2).coefficient : ℝ) + 1)⁻¹ ^ ((2 * τ)⁻¹)
  have hcap0Pos : 0 < cap0 := Real.rpow_pos_of_pos (inv_pos.mpr hC0) _
  have hcap1Pos : 0 < cap1 := Real.rpow_pos_of_pos (inv_pos.mpr hC1) _
  have hcapRstdPos : 0 < capRstd := Real.rpow_pos_of_pos (inv_pos.mpr hCRstd) _
  have hcapRPos : 0 < capR := Real.rpow_pos_of_pos (inv_pos.mpr hCR) _
  have hcapGPos : 0 < capG := Real.rpow_pos_of_pos (inv_pos.mpr hCg) _
  let limVal : ℝ := min (min (fullLim : ℝ) (1 / 2)) (min (min cap0 cap1) (min (min capRstd capR) capG))
  have hlimPos : 0 < limVal := lt_min (lt_min fullLim.property (by norm_num))
    (lt_min (lt_min hcap0Pos hcap1Pos) (lt_min (lt_min hcapRstdPos hcapRPos) hcapGPos))
  refine ⟨⟨limVal, hlimPos⟩, (min_le_left _ _).trans (min_le_left _ _),
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num), ?_⟩
  intro h hh hle
  have hpower {A e_exp : ℝ} (hA : 0 ≤ A) (he : 0 < e_exp)
      (hcap : h ≤ (A + 1)⁻¹ ^ e_exp⁻¹) : A * h ^ e_exp ≤ 1 := by
    have h1 : h ^ e_exp ≤ ((A + 1)⁻¹ ^ e_exp⁻¹) ^ e_exp := Real.rpow_le_rpow hh.le hcap he.le
    rw [← Real.rpow_mul (inv_nonneg.mpr (by linarith only [hA])), inv_mul_cancel₀ he.ne', Real.rpow_one] at h1
    calc
      A * h ^ e_exp ≤ (A + 1) * (A + 1)⁻¹ :=
        mul_le_mul (by linarith only [hA]) h1 (Real.rpow_nonneg hh.le _) (by linarith only [hA])
      _ = 1 := mul_inv_cancel₀ (by linarith only [hA])
  have hle0 : h ≤ cap0 := hle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hle1 : h ≤ cap1 := hle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hleRstd : h ≤ capRstd := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hleR : h ≤ capR := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hleG : h ≤ capG := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc]; exact hpower (mul_nonneg hret0NN hdet0NN) hgainPos hle0
  · rw [← mul_assoc]; exact hpower (mul_nonneg hret1NN hdet1NN) hgainPos hle1
  · rw [← mul_assoc]; exact hpower (mul_nonneg hretRstdNN hdetRNN) hgainPos hleRstd
  · rw [← mul_assoc]; exact hpower (mul_nonneg hretRNN hdetRNN) hgainPos hleR
  · exact hpower (NNReal.coe_nonneg _) hτPos hleG

end PreStateLimits

/-! ## Section 3: Attenuated Stage Drivers & Master Closure Theorem -/

section AttenuatedClosure

variable {«ι» M : Type*} {S : Type} {n q : ℕ}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (β : Module.Basis (Fin n) ℝ (StrongDual ℝ (E n)))
  (basis : Module.Basis (Fin n) ℝ (E n))

local notation "X" => E n
local notation "Target" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, E n)
local notation "IY" => 𝓘(ℝ, E (criticalDim n))
local notation "Weight" => MixedPhysicalWeight Reg n M

private theorem att_quarticWeightPrices_of_stage
    {Cut : Type*} [Fintype Cut]
    {site : MixedPhysicalSite Reg «ι» n M} {phase : Reg → M → ℝ} {wave : Reg → ℝ}
    {r m₀ m_exit : ℕ} (hm : m_exit ≤ m₀)
    {rawRates : Fin 3 → MixedInverseRates} {cost : NativeGridSeedCosts}
    {U V Z : Weight} {i : Fin 3}
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates cost U V Z i Cut) :
    ∀ a z, z ∈ site.obs a →
      Nonempty (QuarticWeightPrices i.succ
        (mixedLowerForcing site.demand U.weight V.weight Z.weight i)
        A.output.weight site.reference (site.chart a) z m_exit
        (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 5 5) := by
  obtain ⟨W, hW, hprice⟩ := QuarticComponentSolve.exists_weight A.solve
  have hWeq : W = A.output.weight := hW
  subst hWeq
  intro a z hz
  exact ⟨(hprice a z hz).some.lower_order hm⟩

private lemma att_blanks_of_carrier
    {Cut : Type*} [Fintype Cut]
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r : ℕ) (rawRates : Fin 3 → MixedInverseRates) (kernels : Fin 3 → MaterialGridKernelCosts)
    {i : Fin 3} (hstable : MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i)
    (cost : NativeGridSeedCosts) (par : PhysicalFeedbackParameters n r) (x : ℝ) (N : ℕ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    {U V Z : Weight}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (hcells : ∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (hmasks : ∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin mesh (G.origin c) (idx c))
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hcollar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    (hdetRadius : ∀ Δ : ℝ,
      site.amplitude ^ par.detLoss ≤ (commonMaterialDeterminantPrice cost.determinant : ℝ) * Δ →
      materialGridRadius n mesh ≤
        (commonMaterialSpectralFraction
          (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)) : ℝ) * Δ)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdetCharge : 2 * fee ≤ (cost.det i : ℝ))
    {high : ℕ} (hOrder : N ≤ high)
    (hcarrier : ∀ c : Cut,
      let z := nativeGridCenter (origin (G.origin c)) mesh (idx c)
      closedBall z (materialGridRadius n mesh) ⊆ site.obs (G.origin c) →
      ∀ l ∈ G.labels c, 2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases phase wave)
        j β basis (rawRates i) (kernels i) high (G.origin c) l z (materialGridRadius n mesh)
        x (materialCenterReserve site.amplitude par.detLoss fee))) :
    let live := site.withMaterialPhases phase wave
    let keep := fun a : Fin G.count => 2 ≤ (mixedGridLabel G.labels a).support.card
    (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1) ∨
    ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q, ∀ a, keep a →
      let W := mixedGridWord live G.labels G.origin geometry a
      let maskAt := fun y : X => G.partition (mixedGridCell G.labels a)
        ((live.chart (G.origin (mixedGridCell G.labels a))).symm y)
      (rawRates i).buffered.words j β basis ({W.blank with seed := 1})
        (site.chart W.source) site.G site.slope site.amplitude N ∧
      W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧
      G.body (mixedGridCell G.labels a) ⊆ W.domain ∧
      (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧
      W.exponent = x ∧
      site.amplitude ^ par.detLoss ≤ (cost.buffered.det i : ℝ) * W.determinant ∧
      W.samples = G.body (mixedGridCell G.labels a) := by
  intro live keep
  have hwords := twoBand_words_of_carrier (q := q) G j β basis rawRates kernels cost par x
    origin mesh idx hcells hmasks hcarry hcollar hdetRadius hOrder
  have hres := materialCenterReserve_spec site.positive site.small
    (show 0 ≤ par.detLoss from add_nonneg par.eta_pos.le
      (mul_nonneg (by positivity) par.beta_pos.le)) hfee
  have hfloor : site.amplitude ^ par.detLoss ≤
      (cost.det i : ℝ) * materialCenterReserve site.amplitude par.detLoss fee :=
    hres.2.2.1.le.trans (mul_le_mul_of_nonneg_right hdetCharge hres.1.le)
  have hraw := hwords (by
    intro a ha hseen
    have hsel : mixedGridLabel G.labels a ∈ G.labels (mixedGridCell G.labels a) :=
      (mixedGridIndex G.labels a).2.property
    refine ⟨materialCenterReserve site.amplitude par.detLoss fee, hres.2.1, hfloor, ?_⟩
    exact hcarrier (mixedGridCell G.labels a) hseen (mixedGridLabel G.labels a) hsel ha)
  rcases hraw with hpure | ⟨shape, hshape⟩
  · exact Or.inl hpure
  · refine Or.inr ⟨shape, fun a ha => ?_⟩
    have hrow := hshape a ha
    refine ⟨?_, hrow.2⟩
    have h1 := hrow.1
    rw [hstable] at h1
    exact h1

/-- Pure loss equality for `historyFineReturnBook` (preserving all book slot losses). -/
private theorem att_historyFineReturnBook_loss_eq
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates)
    (cost : NativeGridSeedCosts) (t : Fin 2) (extra : ℝ≥0) :
    let depthₛ := nativeGridFeedbackDepth n r
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ
        (K.physicalAtlasPrices atlas win.window win.closed win.inside r m₀) cutsₛ
    let K' := historyFineReturnBook cost t extra
    ∀ k : Fin 3, ((bookOf K').1 k).loss = ((bookOf cost).1 k).loss ∧
      ((bookOf K').2 k).loss = ((bookOf cost).2 k).loss := by
  intro depthₛ ratesₛ cutsₛ bookOf K' k
  have hmean : ∀ s : Fin 2, (K'.mean s).loss = (cost.mean s).loss := by
    intro s; by_cases h : s = t <;> simp [K', historyFineReturnBook, h]
  have hprim : K'.primary.loss = cost.primary.loss := rfl
  have hcnt : K'.primaryCount.loss = cost.primaryCount.loss := rfl
  have hslot0 : ((bookOf K').2 0).loss = ((bookOf cost).2 0).loss := hprim
  have hsrc0 : ((bookOf K').1 0).loss = ((bookOf cost).1 0).loss := by
    change (0 + 0) + max (0 + K'.primary.loss + K'.primary.loss) (0 + K'.primary.loss + K'.primary.loss) =
      (0 + 0) + max (0 + cost.primary.loss + cost.primary.loss) (0 + cost.primary.loss + cost.primary.loss)
    rw [hprim]
  have hslot1 : ((bookOf K').2 1).loss = ((bookOf cost).2 1).loss := by
    change max (K'.mean 0).loss ((0 + (2 : ℕ) * K'.primaryCount.loss) + (0 + (((bookOf K').1 0).loss + _))) =
      max (cost.mean 0).loss ((0 + (2 : ℕ) * cost.primaryCount.loss) + (0 + (((bookOf cost).1 0).loss + _)))
    rw [hmean 0, hcnt, hsrc0]; rfl
  have hsrc1 : ((bookOf K').1 1).loss = ((bookOf cost).1 1).loss := by
    change (0 + 0) + max
      (max (0 + K'.primary.loss + ((bookOf K').2 1).loss) (0 + ((bookOf K').2 1).loss + K'.primary.loss))
      (max (0 + K'.primary.loss + ((bookOf K').2 1).loss) (0 + ((bookOf K').2 1).loss + K'.primary.loss)) =
      (0 + 0) + max
      (max (0 + cost.primary.loss + ((bookOf cost).2 1).loss) (0 + ((bookOf cost).2 1).loss + cost.primary.loss))
      (max (0 + cost.primary.loss + ((bookOf cost).2 1).loss) (0 + ((bookOf cost).2 1).loss + cost.primary.loss))
    rw [hprim, hslot1]
  have hslot2 : ((bookOf K').2 2).loss = ((bookOf cost).2 2).loss := by
    change max (K'.mean 1).loss ((0 + (3 : ℕ) * K'.primaryCount.loss) + (0 + (((bookOf K').1 1).loss + _))) =
      max (cost.mean 1).loss ((0 + (3 : ℕ) * cost.primaryCount.loss) + (0 + (((bookOf cost).1 1).loss + _)))
    rw [hmean 1, hcnt, hsrc1]; rfl
  have hsrc2 : ((bookOf K').1 2).loss = ((bookOf cost).1 2).loss := by
    change (0 + 0) + max
      (max (max (0 + K'.primary.loss + ((bookOf K').2 2).loss) (0 + ((bookOf K').2 2).loss + K'.primary.loss))
           (0 + ((bookOf K').2 1).loss + ((bookOf K').2 1).loss))
      (max (max (0 + K'.primary.loss + ((bookOf K').2 2).loss) (0 + ((bookOf K').2 2).loss + K'.primary.loss))
           (0 + ((bookOf K').2 1).loss + ((bookOf K').2 1).loss)) =
      (0 + 0) + max
      (max (max (0 + cost.primary.loss + ((bookOf cost).2 2).loss) (0 + ((bookOf cost).2 2).loss + cost.primary.loss))
           (0 + ((bookOf cost).2 1).loss + ((bookOf cost).2 1).loss))
      (max (max (0 + cost.primary.loss + ((bookOf cost).2 2).loss) (0 + ((bookOf cost).2 2).loss + cost.primary.loss))
           (0 + ((bookOf cost).2 1).loss + ((bookOf cost).2 1).loss))
    rw [hprim, hslot1, hslot2]
  fin_cases k
  · exact ⟨hsrc0, hslot0⟩
  · exact ⟨hsrc1, hslot1⟩
  · exact ⟨hsrc2, hslot2⟩

/-- Non-circular single/multi support decomposition of a Band-0 split stage output `A.output`,
directly matching `Neon2StageSupportBridge.keyCenteredSupport_of_stage_decomp`:
- single-letter modes (`card ≤ 1`) inherit `hsingleKeySupp` at `R_key`,
- multi-letter modes (`2 ≤ card`) lie inside `tsupport (G.partition cell)` via
  `mixedWordBody_subset_material_support` with ZERO dependence on enlarged `R_harm`. -/
private theorem stage_output_single_multi_decomp
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    {site : MixedPhysicalSite Reg «ι» n M} {phase : Reg → M → ℝ} {wave : Reg → ℝ}
    {r m₀ : ℕ} {rawRates : Fin 3 → MixedInverseRates} {K : NativeGridSeedCosts}
    {U V Z : Weight} {t : Fin 2}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut)
    (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K U V Z t.castSucc Cut)
    (hspec : A.spectrum = G)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (R_key : ℝ)
    (p : Fin G.count → QuarticModeField n M)
    (hsingleKeySupp : ∀ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 →
      ∀ key ∈ (mixedGridLabel G.labels b).support,
        tsupport (p b).realField ∪ tsupport (p b).imagField ⊆
          (site.chart (keyOwner key)).symm '' Metric.closedBall (keyCenter key) R_key)
    (hret : ∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1 →
      ∃ b : Fin G.count, mixedGridCell A.spectrum.labels a = mixedGridCell G.labels b ∧
        mixedGridLabel A.spectrum.labels a = mixedGridLabel G.labels b ∧
        A.modes a = p b)
    (ord : ℕ) (mR r0 r1 r2 : ForcingSeedRate) (τ : ℝ)
    (hmulti :
      let live := site.withMaterialPhases phase wave
      (∀ a : Fin A.spectrum.count, (mixedGridLabel A.spectrum.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q,
        ∀ a : Fin A.spectrum.count, 2 ≤ (mixedGridLabel A.spectrum.labels a).support.card →
          let base := mixedGridWord live A.spectrum.labels A.spectrum.origin geometry a
          let mask := fun y : X => A.spectrum.partition (mixedGridCell A.spectrum.labels a)
            ((site.chart base.source).symm y)
          let D₀ := base.prepaidMaterialCell j live U V Z t.castSucc mask ord mR r0 r1 r2 τ
          ((rawRates t.castSucc).buffered.words j β basis ({base.blank with seed := 1})
              (site.chart base.source) site.G site.slope site.amplitude ord ∧
            base.domain ∩ tsupport mask ⊆ base.outerBody) ∧
          tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body) :
    (∀ a : Fin A.output.weight.count, (A.output.label a).support.card ≤ 1 →
      ∀ key ∈ (A.output.label a).support,
        tsupport (A.output.weight.realField a) ∪ tsupport (A.output.weight.imagField a) ⊆
          (site.chart (keyOwner key)).symm '' Metric.closedBall (keyCenter key) R_key) ∧
    (∀ a : Fin A.output.weight.count, 2 ≤ (A.output.label a).support.card →
      ∃ cell : Cut, (A.output.label a).support ⊆ G.palette cell ∧
        tsupport (A.output.weight.realField a) ∪ tsupport (A.output.weight.imagField a) ⊆
          tsupport (G.partition cell)) := by
  constructor
  · intro a ha key hkey
    obtain ⟨b, _, hlab, hmode⟩ := hret a ha
    change tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ _
    rw [hmode]
    exact hsingleKeySupp b (by rw [← hlab]; exact ha) key (by rw [← hlab]; exact hkey)
  · intro a ha
    rcases hmulti with hpure | ⟨geometry, hgeom⟩
    · exact False.elim (Nat.not_succ_le_self 1 (ha.trans (hpure a)))
    · let live := site.withMaterialPhases phase wave
      let base := mixedGridWord live A.spectrum.labels A.spectrum.origin geometry a
      let c := mixedGridCell A.spectrum.labels a
      let e := site.chart base.source
      let mask := fun y : X => A.spectrum.partition c (e.symm y)
      let D₀ := base.prepaidMaterialCell j live U V Z t.castSucc mask ord mR r0 r1 r2 τ
      obtain ⟨⟨hblank, houter⟩, hcarried⟩ := hgeom a ha
      have killed (y : X) (dead : mask y = 0) : D₀.forcing.1 y = 0 ∧ D₀.forcing.2 y = 0 := by
        simp only [D₀, MixedIntegerWord.prepaidMaterialCell, MixedIntegerWord.withFoldedSource,
          quarticFoldedSourceRows, dead, zero_smul, and_self]
      have placed : D₀.body ⊆ D₀.outerBody := by
        apply mixedWordBody_subset D₀.forcing hblank.compact.isClosed
        intro y hy outside
        exact killed y (notMem_tsupport_iff_eventuallyEq.mp (fun h => outside (houter ⟨hy, h⟩))).eq_of_nhds
      have htarget : D₀.body ⊆ e.target := placed.trans (hblank.sampledBody.trans (hblank.sample.trans hblank.inChart))
      have hmaskSupp : e.symm '' D₀.body ⊆ tsupport (A.spectrum.partition c) :=
        mixedWordBody_subset_material_support e D₀ (A.spectrum.partition c) htarget
          (fun y _ zero => killed y zero)
      have hsubA : (A.output.label a).support ⊆ A.spectrum.palette c :=
        (selectedReturnWordSet_spec (mixedGridIndex A.spectrum.labels a).2.property).2.1
      have hGeq : A.spectrum.palette c = G.palette c ∧
          tsupport (A.spectrum.partition c) = tsupport (G.partition c) := by
        have htr : ∀ (G' : RegisteredGridSpectrum live U V Z t.castSucc Cut), G' = G →
            G'.palette c = G.palette c ∧ tsupport (G'.partition c) = tsupport (G.partition c) := by
          rintro _ rfl; exact ⟨rfl, rfl⟩
        exact htr A.spectrum hspec
      refine ⟨c, hGeq.1 ▸ hsubA, ?_⟩
      change tsupport (A.modes a).realField ∪ tsupport (A.modes a).imagField ⊆ tsupport (G.partition c)
      rw [← hGeq.2]
      exact hcarried.trans hmaskSupp

/-- Opaque `τ`-transport for prepaid slot germ + velocity bounds, preventing `isDefEq` unfolding
of `prepaidGridBook` / `twoTierCost₁Padded`. -/
private lemma att_slot_germ_congr_tau
    {live : MixedPhysicalSite Reg «ι» n M} {U V Z : Weight} {i : Fin 3}
    (base : MixedIntegerWord Reg «ι» S X n q) (mask : X → ℝ) (ord : ℕ)
    (mR r0 r1 r2 : ForcingSeedRate) {τ₁ τ₂ : ℝ} (hτ : τ₁ = τ₂)
    (W : Weight) (a : Fin W.weight.count)
    (mode : QuarticModeField n M) (depthₛ grade : ℕ) (offerVal : ℝ)
    (h :
      let cell := base.prepaidMaterialCell j live U V Z i mask ord mR r0 r1 r2 τ₁
      let T := WeightCarrierTable.integer W.weight W.label (live.phase cell.source) (live.wavelength cell.source)
      tsupport mode.realField ∪ tsupport mode.imagField ⊆ (live.chart cell.source).symm '' cell.body ∧
      (∀ y ∈ cell.domain, ∀ c : Fin (criticalDim n),
        let geo := cell.geometry j (live.chart cell.source) live.G live.slope live.amplitude
        let envA := fun d : Fin (depthₛ + 1) => (geo.envelopes cell.forcing d.val).1
        let envB := fun d : Fin (depthₛ + 1) => (geo.envelopes cell.forcing d.val).2
        (fun x => (mode.realField ((live.chart cell.source).symm x) c : ℂ) +
          Complex.I * (mode.imagField ((live.chart cell.source).symm x) c : ℂ)) =ᶠ[𝓝 y]
          fun x => materialIntegerPhase cell.label cell.phase cell.wavelength x *
            integerComplexEnvelope (∑ d, envA d) (∑ d, envB d) c x) ∧
      ∃ f : ℝ, 0 ≤ f ∧ f ≤ cell.seed * offerVal ∧
        ∀ N ≤ grade + 2, ∀ v : Pos,
          let fee := (max 1 ((v : ℝ) / Real.sqrt (live.amplitude ^ cell.exponent))) ^ N * f
          let e_ch := live.chart cell.source
          ForcingJet N v cell.domain cell.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).1) fee ∧
          ForcingJet N v cell.domain cell.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).2) fee) :
    let cell := base.prepaidMaterialCell j live U V Z i mask ord mR r0 r1 r2 τ₂
    let T := WeightCarrierTable.integer W.weight W.label (live.phase cell.source) (live.wavelength cell.source)
    tsupport mode.realField ∪ tsupport mode.imagField ⊆ (live.chart cell.source).symm '' cell.body ∧
    (∀ y ∈ cell.domain, ∀ c : Fin (criticalDim n),
      let geo := cell.geometry j (live.chart cell.source) live.G live.slope live.amplitude
      let envA := fun d : Fin (depthₛ + 1) => (geo.envelopes cell.forcing d.val).1
      let envB := fun d : Fin (depthₛ + 1) => (geo.envelopes cell.forcing d.val).2
      (fun x => (mode.realField ((live.chart cell.source).symm x) c : ℂ) +
        Complex.I * (mode.imagField ((live.chart cell.source).symm x) c : ℂ)) =ᶠ[𝓝 y]
        fun x => materialIntegerPhase cell.label cell.phase cell.wavelength x *
          integerComplexEnvelope (∑ d, envA d) (∑ d, envB d) c x) ∧
    ∃ f : ℝ, 0 ≤ f ∧ f ≤ cell.seed * offerVal ∧
      ∀ N ≤ grade + 2, ∀ v : Pos,
        let fee := (max 1 ((v : ℝ) / Real.sqrt (live.amplitude ^ cell.exponent))) ^ N * f
        let e_ch := live.chart cell.source
        ForcingJet N v cell.domain cell.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).1) fee ∧
        ForcingJet N v cell.domain cell.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).2) fee := by
  subst hτ
  exact h

/-- **Stage-0 Attenuated Split Driver (`tb_attenuated_stage0`)**:
Produces `A₀` (`Y_w`) with standard `order₁`/`order₂` velocity windows AND arbitrary-order `N_Y`
`LetterAttenuatedVelocityWindow` at `P_Y_hi := attenuatedStage0RatePre ...` (`loss ≤ ((bookOf cost₁).2 1).loss`)! -/
private theorem tb_attenuated_stage0
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (site : MixedPhysicalSite Reg «ι» n M) (φ_L : Reg → M → ℝ) (tune_L : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (kernels : Fin 3 → MaterialGridKernelCosts)
    (hstable0 : MaterialGridKernelCosts.rates basis (rawRates 0) = rawRates 0)
    (cost₁ : NativeGridSeedCosts)
    (hCnt : (n : ℝ≥0) + (nativeGridFeedbackDepth n r : ℝ≥0) ≤ cost₁.primaryCount.loss)
    (hmove0 : (cost₁.meanMovement 0 : ℝ) ≤ 3) (herr0 : (cost₁.meanError 0 : ℝ) ≤ 3)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdet0 : 2 * fee ≤ (cost₁.det 0 : ℝ))
    (R_harm fixed₀_hi fixed₁_hi C_P : ℝ≥0) (fraction : Pos) (N_Y : ℕ)
    (P₁_hi meanRate₀_hi : ForcingSeedRate)
    (hP1Loss : P₁_hi.loss ≤ cost₁.primary.loss) (hMean0Loss : meanRate₀_hi.loss = 0)
    (keyOwner_L : Reg → «ι») (keyCenter_L : Reg → X) (keyScale_L : Reg → Pos) (P_mom : ℕ)
    (R_key : ℝ)
    {C_U : ℝ} (hCU0 : 0 ≤ C_U)
    (origin : «ι» → X) (coarse : Pos) (idx : Cut → Fin n → ℤ)
    {U : Weight} (coverU : MixedPrimaryCover (site.withMaterialPhases φ_L tune_L) U)
    (hleftLabelsU : HasOnlyLeftLabels U)
    {C L' : ℝ≥0} (hCU : coverU.countRate ≤ C) (hLU : coverU.loss ≤ L')
    (hmany : C ≤ cost₁.primaryCount.coefficient) :
    let depthₛ := nativeGridFeedbackDepth n r
    let order₀ := quarticFeedbackSourceOrder m₀ depthₛ 0
    let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let N_in0 := N_Y + 3 + depthₛ
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let pricesOf := fun K : NativeGridSeedCosts =>
      K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
    let cellCount₀ := enlargedHistoryCellRate «ι» n R_harm (pricesOf cost₁).primaryCount
    let src₀ := ((bookOf cost₁).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀_hi twoBandDrivenGrowth
    let extra₀ := (pricesOf cost₁).chart 0 * (cellCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let cellCount₁ := enlargedHistoryCellRate «ι» n R_harm (pricesOf middle₁).primaryCount
    let src₁ := ((bookOf middle₁).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁_hi twoBandDrivenGrowth
    let extra₁ := (pricesOf middle₁).chart 1 * (cellCount₁.times rate₁).coefficient
    let K₁p := twoTierCost₁Padded (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let e := blockExponent r
    let fine := e + 2 * samp.β
    let live_L := site.withMaterialPhases φ_L tune_L
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let P_Y_hi := attenuatedStage0RatePre (q := q) j β basis site.atlas win r m₀ rawRates
      K₁p R_harm N_Y fixed₀_hi meanRate₀_hi P₁_hi
    let ret₀ := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ 0) N_Y depthₛ ((pricesOf K₁p).det 0)
    let C_Y := max 1 (2 * max C_U (max 0 0))
    ∀ (G₀ : RegisteredGridSpectrum live_L U U U 0 Cut) (win₀ : Cut → Set M)
      (mean₀ : MaterialGridMeanData (q := q) j β basis site φ_L tune_L r m₀ rawRates K₁p U U U 0)
      (pkg₀ : EnlargedBand0AttenuatedStage (q := q) (t := 0) j β basis site φ_L tune_L r m₀
        rawRates K₁p origin coarse idx R_harm keyOwner_L keyCenter_L keyScale_L P_mom R_key
        N_Y fixed₀_hi twoBandDrivenGrowth G₀ win₀),
      (L' : ℝ) ≤ (cost₁.primaryCount.loss : ℝ) * τ →
      site.exponent = fine →
      (coarse : ℝ) = Real.sqrt (site.amplitude ^ e) →
      (coarse : ℝ) ≤ 1 →
      Real.sqrt (site.amplitude ^ fine) ≤ (coarse : ℝ) →
      (∀ a, tsupport (site.atlas.part a) ⊆ site.window a) →
      2 * materialGridRadius n coarse ≤ site.atlas.radius →
      (∀ Δ : ℝ, site.amplitude ^ samp.detLoss ≤ (commonMaterialDeterminantPrice K₁p.determinant : ℝ) * Δ →
        materialGridRadius n coarse ≤
          (commonMaterialSpectralFraction (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)) : ℝ) * Δ) →
      ∀ {cap : ℝ},
        (∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1) →
        historyFineWeightQuote (q := q) j β basis site.atlas win r m₀ rawRates K₁p ≤ cap →
        site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas win r m₀ rawRates K₁p fraction →
        ret₀.1 * (((pricesOf K₁p).det 0 : ℝ) * site.amplitude ^ (physicalFeedbackGain r)) ≤ 1 →
        Injective (fun c => (G₀.origin c, idx c)) →
        (∀ x, (G₀.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) →
        (∀ c, G₀.body c = physicalGridSourceBody site.atlas site.center site.scale origin coarse (G₀.origin c) (idx c)) →
        (∀ c, (G₀.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin coarse (G₀.origin c) (idx c)) →
        (∀ c, G₀.body c = site.chart (G₀.origin c) '' tsupport (G₀.partition c)) →
        (∀ c, G₀.palette c = U.occupiedLetters (tsupport (G₀.partition c))) →
        (∀ c, tsupport (G₀.partition c) ⊆ win₀ c) →
        roomPaletteBound site φ_L tune_L G₀ (enlargePrimaryCover live_L coverU C L' hCU hLU) →
        (∀ c : Cut,
          let z := nativeGridCenter (origin (G₀.origin c)) coarse (idx c)
          closedBall z (materialGridRadius n coarse) ⊆ site.obs (G₀.origin c) →
          ∀ l ∈ G₀.labels c, 2 ≤ l.support.card →
          Nonempty (MaterialGridCarrierSource (q := q) live_L j β basis (rawRates 0) (kernels 0)
            (max order₀ N_in0) (G₀.origin c) l z (materialGridRadius n coarse) e
            (materialCenterReserve site.amplitude samp.detLoss fee))) →
        (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₀ coarse ((bookOf cost₁).2 0) τ 0 z) →
        (∀ key : Reg, ∀ a z, z ∈ site.obs a →
          LetterAttenuatedVelocityWindow live_L U a N_in0 P_mom coarse P₁_hi τ 0
            keyOwner_L keyCenter_L keyScale_L key C_U z) →
        (∀ a z, z ∈ site.obs a → ∃ mf : ℝ, meanRate₀_hi.Pays site.amplitude site.δ τ 1 mf ∧
          ∀ k ≤ N_Y, (coarse : ℝ) ^ k *
            ‖iteratedFDeriv ℝ (k + 1) ((finiteNormalMean Finset.univ mean₀.summands).field ∘
              ((live_L.chart a).symm : X → M)) z‖ ≤ mf) →
        ∃ A₀ : RegisteredSplitStage (q := q) j β basis site φ_L tune_L r m₀ rawRates K₁p U U U 0 Cut,
          A₀.spectrum = G₀ ∧
          A₀.output.hasLetterOrder 2 ∧
          A₀.output.carriedByRooms win₀ G₀.palette ∧
          (∀ a : Fin A₀.output.weight.count, (A₀.output.label a).support.card ≤ 1 →
            ∀ key ∈ (A₀.output.label a).support,
              tsupport (A₀.output.weight.realField a) ∪ tsupport (A₀.output.weight.imagField a) ⊆
                (site.chart (keyOwner_L key)).symm '' Metric.closedBall (keyCenter_L key) R_key) ∧
          (∀ a : Fin A₀.output.weight.count, 2 ≤ (A₀.output.label a).support.card →
            ∃ cell : Cut, (A₀.output.label a).support ⊆ G₀.palette cell ∧
              tsupport (A₀.output.weight.realField a) ∪ tsupport (A₀.output.weight.imagField a) ⊆
                tsupport (G₀.partition cell)) ∧
          HasOnlyLeftLabels A₀.output ∧
          (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow A₀.output a order₁ coarse ((bookOf middle₁).2 1) τ 1 z) ∧
          (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow A₀.output a order₂ meshFine ((bookOf middle₁).2 1) τ 1 z) ∧
          (∀ key : Reg, ∀ a z, z ∈ site.obs a →
            LetterAttenuatedVelocityWindow live_L A₀.output a N_Y P_mom coarse P_Y_hi τ 1
              keyOwner_L keyCenter_L keyScale_L key C_Y z) ∧
          P_Y_hi.loss ≤ ((bookOf cost₁).2 1).loss := by
  intro depthₛ order₀ order₁ order₂ N_in0 ratesₛ cutsₛ win pricesOf bookOf
    cellCount₀ src₀ rate₀ extra₀ middle₁ cellCount₁ src₁ rate₁ extra₁ K₁p samp τ e fine live_L meshFine
    P_Y_hi ret₀ C_Y G₀ win₀ mean₀ pkg₀ hloss hwidth hcoarseEq hmeshSize hfitsFine hcarry hcollar hdetAll
    cap hGate hQuote hsmall hgain0Cap hinj₀ hov₀ hbody₀ hmask₀ hsrcBody₀ hpal₀ hpartWin₀ hrooms₀
    hcarrier0 hvelU₀ hUatt hMean0_hi
  have hparEq := twoTier_same_sampling_eq (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hearly := twoTier_padded_preserves_early_stages (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hgrowth : twoBandDrivenGrowth ≤ ((2 * depthₛ + 3 : ℕ) : ℝ≥0) := twoBandDrivenGrowth_le_budget n r
  have hparK1p : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas win r m₀ rawRates K₁p = samp := hparEq.1
  let coverXP_L := enlargePrimaryCover live_L coverU C L' hCU hLU
  have hfitsCoarse : Real.sqrt (site.amplitude ^ e) ≤ (coarse : ℝ) := hcoarseEq.ge
  have hcoarsePos : (⟨Real.sqrt (site.amplitude ^ blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos) = coarse :=
    Subtype.ext hcoarseEq.symm
  have hcoarsePosL : (⟨Real.sqrt (live_L.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos live_L.positive _)⟩ : Pos) = coarse :=
    Subtype.ext hcoarseEq.symm
  have hblanks₀ := att_blanks_of_carrier (q := q) j β basis site φ_L tune_L r rawRates
    kernels hstable0 K₁p samp e (max order₀ N_in0) origin coarse idx G₀
    hbody₀ hmask₀ hcarry hcollar hdetAll hfee hdet0 le_rfl hcarrier0
  have hvelU₀_K1p : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow U a order₀ coarse ((bookOf K₁p).2 0) τ 0 z := by
    rw [hearly.1]; exact hvelU₀
  have hA₀pack :
      ∃ A₀ : RegisteredSplitStage (q := q) j β basis site φ_L tune_L r m₀ rawRates K₁p U U U 0 Cut,
        A₀.spectrum = G₀ ∧ A₀.mean = mean₀ ∧ A₀.output.hasLetterOrder 2 ∧
        A₀.output.carriedByRooms win₀ G₀.palette ∧
        (∀ a : Fin A₀.spectrum.count, (mixedGridLabel A₀.spectrum.labels a).support.card ≤ 1 →
          ∃ t : Fin G₀.count, mixedGridCell A₀.spectrum.labels a = mixedGridCell G₀.labels t ∧
            mixedGridLabel A₀.spectrum.labels a = mixedGridLabel G₀.labels t ∧
            A₀.modes a = pkg₀.p t ∧ A₀.data.wavelength a = pkg₀.harm.wavelength t) ∧
        ((∀ a : Fin A₀.spectrum.count, (mixedGridLabel A₀.spectrum.labels a).support.card ≤ 1) ∨
        ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q,
          ∀ a : Fin A₀.spectrum.count, 2 ≤ (mixedGridLabel A₀.spectrum.labels a).support.card →
            let base := mixedGridWord live_L A₀.spectrum.labels A₀.spectrum.origin geometry a
            let mask := fun y : X => A₀.spectrum.partition (mixedGridCell A₀.spectrum.labels a)
              ((site.chart base.source).symm y)
            let D₀ := base.prepaidMaterialCell j live_L U U U 0 mask order₀
              ((pricesOf K₁p).mask 0) ((bookOf K₁p).2 0) ((bookOf K₁p).2 1) ((bookOf K₁p).2 2) τ
            let T := WeightCarrierTable.integer A₀.output.weight A₀.output.label (live_L.phase D₀.source) (live_L.wavelength D₀.source)
            ((ratesₛ 0).words j β basis ({base.blank with seed := 1})
                (site.chart base.source) site.G site.slope site.amplitude (max order₀ N_in0) ∧
              base.domain ∩ tsupport mask ⊆ base.outerBody ∧
              (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
              base.exponent = e ∧
              site.amplitude ^ samp.detLoss ≤ ((pricesOf K₁p).det 0 : ℝ) * base.determinant ∧
              base.samples = A₀.spectrum.body (mixedGridCell A₀.spectrum.labels a)) ∧
            tsupport (A₀.modes a).realField ∪ tsupport (A₀.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
            (∀ y ∈ D₀.domain, ∀ c : Fin (criticalDim n),
              let geo := D₀.geometry j (site.chart D₀.source) site.G site.slope site.amplitude
              let envA := fun d : Fin (depthₛ + 1) => (geo.envelopes D₀.forcing d.val).1
              let envB := fun d : Fin (depthₛ + 1) => (geo.envelopes D₀.forcing d.val).2
              (fun x => ((A₀.modes a).realField ((site.chart D₀.source).symm x) c : ℂ) +
                Complex.I * ((A₀.modes a).imagField ((site.chart D₀.source).symm x) c : ℂ)) =ᶠ[𝓝 y]
                fun x => materialIntegerPhase D₀.label D₀.phase D₀.wavelength x *
                  integerComplexEnvelope (∑ d, envA d) (∑ d, envB d) c x) ∧
            ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
                (ratesₛ 0) (quarticFeedbackBase m₀ depthₛ 0) depthₛ ((pricesOf K₁p).det 0)).2.value site.amplitude site.δ 0 1 ∧
              ∀ N ≤ quarticFeedbackBase m₀ depthₛ 0 + 2, ∀ v : Pos,
                let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N * f
                let e_ch := site.chart D₀.source
                ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).1) fee ∧
                ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).2) fee) := by
    rcases hblanks₀ with hpure | ⟨geom₀, hmixed₀⟩
    · obtain ⟨A₀, hspec, hmeanEq, hord, hcar, _, _, hret, hallPure⟩ :=
        history_pure_split (q := q) j β basis site φ_L tune_L G₀ r m₀ rawRates K₁p
          mean₀ hmove0 herr0 pkg₀.harm pkg₀.p pkg₀.hsingle pkg₀.hbill hpure
      exact ⟨A₀, hspec, hmeanEq, hord, hcar win₀ hpartWin₀ pkg₀.hwin, fun a _ => hret a, Or.inl hallPure⟩
    · have hlow₀ : ∀ a, 2 ≤ (mixedGridLabel G₀.labels a).support.card →
          (ratesₛ 0).words j β basis ({(mixedGridWord live_L G₀.labels G₀.origin geom₀ a).blank with seed := 1})
            (site.chart (mixedGridWord live_L G₀.labels G₀.origin geom₀ a).source) site.G site.slope site.amplitude order₀ :=
        fun a ha => MixedIntegerWord.Raw.forcingOrder (hmixed₀ a ha).1 (le_max_left order₀ N_in0)
      have hpts₀ := twoBand_tables_of_words (q := q) j β basis G₀ origin coarse idx
        hbody₀ hmask₀ e hmeshSize hfitsCoarse geom₀ (ratesₛ 0) order₀
        hlow₀ (fun a ha => (hmixed₀ a ha).2.2.2.2.1) (fun a ha => (hmixed₀ a ha).2.2.2.2.2.2)
        order₀ ((bookOf K₁p).2 0) ((bookOf K₁p).2 1) ((bookOf K₁p).2 2) τ
        (fun a z hz => by rw [hcoarsePosL]; exact hvelU₀_K1p a z hz)
        (fun h => by omega) (fun h => by omega)
      obtain ⟨A₀, hspec, hmeanEq, hord, hcar, hret, hslots⟩ :=
        exists_twoBand_split_stage_with_germ (q := q) j β basis site φ_L tune_L G₀ geom₀ r m₀ rawRates K₁p
          mean₀ hmove0 herr0 pkg₀.harm pkg₀.p pkg₀.hsingle pkg₀.hbill coverXP_L hrooms₀ hmany
          (by rw [hparK1p]; exact hloss)
          (cap := cap) (u := 1) le_rfl hGate hQuote (by rw [hparK1p]; exact hwidth) fraction hsmall hov₀
          hlow₀ (fun a ha => (hmixed₀ a ha).2.1) (by rw [hparK1p]; exact hpts₀)
          (fun a ha => (hmixed₀ a ha).2.2.1) (fun a ha => (hmixed₀ a ha).2.2.2.1)
          (fun a ha => Or.inl (hmixed₀ a ha).2.2.2.2.1)
          (fun a ha => by rw [hparK1p]; exact (hmixed₀ a ha).2.2.2.2.2.1)
      have htransAll : ∀ (G' : RegisteredGridSpectrum live_L U U U 0 Cut), G' = G₀ →
          ∀ a : Fin G'.count, 2 ≤ (mixedGridLabel G'.labels a).support.card →
            let base := mixedGridWord live_L G'.labels G'.origin geom₀ a
            let mask := fun y : X => G'.partition (mixedGridCell G'.labels a)
              ((site.chart base.source).symm y)
            (ratesₛ 0).words j β basis ({base.blank with seed := 1})
              (site.chart base.source) site.G site.slope site.amplitude (max order₀ N_in0) ∧
            base.domain ∩ tsupport mask ⊆ base.outerBody ∧
            (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
            base.exponent = e ∧
            site.amplitude ^ samp.detLoss ≤ ((pricesOf K₁p).det 0 : ℝ) * base.determinant ∧
            base.samples = G'.body (mixedGridCell G'.labels a) := by
        rintro _ rfl a ha
        exact ⟨(hmixed₀ a ha).1, (hmixed₀ a ha).2.1, (hmixed₀ a ha).2.2.2.1,
          (hmixed₀ a ha).2.2.2.2.1, (hmixed₀ a ha).2.2.2.2.2.1, (hmixed₀ a ha).2.2.2.2.2.2⟩
      refine ⟨A₀, hspec, hmeanEq, hord, hcar win₀ hpartWin₀ pkg₀.hwin, hret,
        Or.inr ⟨geom₀, fun a ha => ?_⟩⟩
      have hs := hslots a ha
      exact ⟨htransAll A₀.spectrum hspec a ha,
        att_slot_germ_congr_tau (q := q) j _ _ order₀ ((pricesOf K₁p).mask 0)
          ((bookOf K₁p).2 0) ((bookOf K₁p).2 1) ((bookOf K₁p).2 2)
          (congrArg (fun p => p.β + p.η) hparK1p) A₀.output a (A₀.modes a) depthₛ
          (quarticFeedbackBase m₀ depthₛ 0) _ hs⟩
  obtain ⟨A₀, hA₀spec, hA₀mean, hA₀ord, hA₀car, hret₀, hactual₀⟩ := hA₀pack
  have hleftY : HasOnlyLeftLabels A₀.output := by
    refine hasOnlyLeftLabels_of_stage_palette A₀.spectrum ?_ A₀.output rfl (fun _ => rfl)
    rw [hA₀spec]
    intro c l hl
    rw [hpal₀ c] at hl
    exact occupiedLetters_left_of_hasOnlyLeftLabels hleftLabelsU _ l hl
  have hroomsA₀ : roomPaletteBound site φ_L tune_L A₀.spectrum coverXP_L := by rw [hA₀spec]; exact hrooms₀
  have hovA₀ : ∀ x, (A₀.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n := by rw [hA₀spec]; exact hov₀
  have hinjA₀ : Injective (fun c => (A₀.spectrum.origin c, idx c)) := by rw [hA₀spec]; exact hinj₀
  have hsrcBodyA₀ : ∀ c, A₀.spectrum.body c = site.chart (A₀.spectrum.origin c) '' tsupport (A₀.spectrum.partition c) := by
    rw [hA₀spec]; exact hsrcBody₀
  have hbodyA₀ : ∀ c, A₀.spectrum.body c = physicalGridSourceBody site.atlas site.center site.scale origin coarse
      (A₀.spectrum.origin c) (idx c) := by rw [hA₀spec]; exact hbody₀
  have hmaskA₀ : ∀ c, (A₀.spectrum.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin coarse
      (A₀.spectrum.origin c) (idx c) := by rw [hA₀spec]; exact hmask₀
  have hrecFull := pkg₀.hreceiptAtt A₀ hA₀spec hret₀
  have hrecStd₀ := enlargedBand0AttenuatedHarmonicReceipts_to_highOrder
    (enlargedBand0AttenuatedHarmonicReceipts_lower_order (le_max_left _ N_Y) hrecFull)
  have hrecNY := enlargedBand0AttenuatedHarmonicReceipts_lower_order (le_max_right _ N_Y) hrecFull
  -- Standard Stage-0 velocity windows (`order₁` on `coarse`, `order₂` on `meshFine`)
  let cellCount₀_K1p := enlargedHistoryCellRate «ι» n R_harm (pricesOf K₁p).primaryCount
  let rate₀_K1p := historyFineSingleRate (((bookOf K₁p).1 0).positiveRate) (quarticFeedbackBase m₀ depthₛ 0)
    fixed₀_hi twoBandDrivenGrowth
  have hbookUp₀ := history_fine_return_book (q := q) j β basis site.atlas win r m₀ rawRates K₁p 0
    cellCount₀_K1p rate₀_K1p
  have hloss₀ := enlarged_history_fine_return_loss (q := q) (t := (0 : Fin 2)) j β basis site
    r m₀ rawRates K₁p hCnt R_harm hgrowth
  have hfeeEq₀ :
      (K₁p.mean 0).plus ((ForcingSeedRate.fixed ((pricesOf K₁p).chart 0)).times
        ((cellCount₀_K1p.times rate₀_K1p).plus
          (mixedActiveSeedRate 2 (pricesOf K₁p).primaryCount (ForcingSeedRate.fixed cutsₛ)
            (((bookOf K₁p).1 0).positiveRate.times
              (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
                (ratesₛ 0) (quarticFeedbackBase m₀ depthₛ 0) depthₛ ((pricesOf K₁p).det 0)).2)))) =
      (bookOf middle₁).2 1 := by
    have h1 := (hbookUp₀.2.2.2 hloss₀).symm
    have hchartEq : (pricesOf K₁p).chart 0 = (pricesOf cost₁).chart 0 := rfl
    have hcellEq : cellCount₀_K1p = cellCount₀ := rfl
    have hrateEq : rate₀_K1p = rate₀ := by
      dsimp only [rate₀_K1p, rate₀, src₀]; rw [hearly.2.1]
    have hextraEq : (pricesOf K₁p).chart 0 * (cellCount₀_K1p.times rate₀_K1p).coefficient = extra₀ := by
      dsimp only [extra₀]; rw [hchartEq, hcellEq, hrateEq]
    rw [hextraEq] at h1
    exact h1.trans hearly.2.2.2.2.2.1
  have hactualStd :
      let offer₀ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
        (ratesₛ 0) (quarticFeedbackBase m₀ depthₛ 0) depthₛ ((pricesOf K₁p).det 0)
      (∀ a : Fin A₀.spectrum.count, (mixedGridLabel A₀.spectrum.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q,
        ∀ a : Fin A₀.spectrum.count, 2 ≤ (mixedGridLabel A₀.spectrum.labels a).support.card →
          let base := mixedGridWord live_L A₀.spectrum.labels A₀.spectrum.origin geometry a
          let mask := fun y : X => A₀.spectrum.partition (mixedGridCell A₀.spectrum.labels a)
            ((site.chart base.source).symm y)
          ((ratesₛ 0).words j β basis ({base.blank with seed := 1})
              (site.chart base.source) site.G site.slope site.amplitude order₀ ∧
            base.domain ∩ tsupport mask ⊆ base.outerBody ∧
            (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
            base.exponent = e) ∧
          let D₀ := base.prepaidMaterialCell j live_L U U U 0 mask order₀
            ((pricesOf K₁p).mask 0) ((bookOf K₁p).2 0) ((bookOf K₁p).2 1) ((bookOf K₁p).2 2) τ
          let T := WeightCarrierTable.integer A₀.output.weight A₀.output.label (live_L.phase D₀.source) (live_L.wavelength D₀.source)
          tsupport (A₀.modes a).realField ∪ tsupport (A₀.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
          ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * offer₀.2.value site.amplitude site.δ 0 1 ∧
            ∀ N ≤ quarticFeedbackBase m₀ depthₛ 0 + 2, ∀ v : Pos,
              let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N * f
              let e_ch := site.chart D₀.source
              ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).1) fee ∧
              ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).2) fee := by
    rcases hactual₀ with hp | ⟨g, hg⟩
    · exact Or.inl hp
    · refine Or.inr ⟨g, fun a ha => ?_⟩
      obtain ⟨⟨hw, h1, h2, h3, _, _⟩, h4, _, h6⟩ := hg a ha
      exact ⟨⟨MixedIntegerWord.Raw.forcingOrder hw (le_max_left order₀ N_in0), h1, h2, h3⟩, h4, h6⟩
  have hvelY_k (k : Fin 3) (hk : (0 : Fin 3) < k) :
      ∀ a z, z ∈ site.obs a →
        live_L.observedVelocityWindow A₀.output a (quarticFeedbackSourceOrder m₀ depthₛ k) coarse
          ((bookOf middle₁).2 1) τ 1 z := by
    intro a z hz
    have hraw := enlarged_band0_coarse_return_read (q := q) (t := (0 : Fin 2)) j β basis site φ_L tune_L
      r m₀ rawRates K₁p A₀ (by dsimp only; rw [hparK1p]; exact hactualStd) coverXP_L hroomsA₀ hovA₀ hmany
      (by rw [hparK1p]; exact hloss) origin coarse idx hinjA₀ hsrcBodyA₀
      (by rw [hparK1p]; exact hwidth) R_harm fixed₀_hi twoBandDrivenGrowth hrecStd₀ k hk a z hz
    exact observedVelocityWindow_congr_params hcoarsePos hfeeEq₀ (congrArg (fun p => p.β + p.η) hparK1p) hraw
  have hvelY₁_d0 := hvelY_k 1 (by decide)
  have hvelY₂_fine : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow A₀.output a order₂ meshFine ((bookOf middle₁).2 1) τ 1 z :=
    fun a z hz => observedVelocityWindow_mono_width live_L A₀.output a order₂ hfitsFine _ τ 1 z
      (hvelY_k 2 (by decide) a z hz)
  -- Arbitrary-order `N_Y` attenuated velocity window for `A₀` via `stage_band0_highOrder_attenuated_return_window`!
  have hactualHi :
      let cut_in := ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas N_in0)
      (∀ a : Fin A₀.spectrum.count, (mixedGridLabel A₀.spectrum.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q,
        ∀ a : Fin A₀.spectrum.count, 2 ≤ (mixedGridLabel A₀.spectrum.labels a).support.card →
          let base := mixedGridWord live_L A₀.spectrum.labels A₀.spectrum.origin geometry a
          let mask := fun y : X => A₀.spectrum.partition (mixedGridCell A₀.spectrum.labels a)
            ((site.chart base.source).symm y)
          ((ratesₛ 0).words j β basis ({base.blank with seed := 1})
              (site.chart base.source) site.G site.slope site.amplitude N_in0 ∧
            base.domain ∩ tsupport mask ⊆ base.outerBody ∧
            (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
            base.exponent = e ∧
            site.amplitude ^ samp.detLoss ≤ ((pricesOf K₁p).det 0 : ℝ) * base.determinant ∧
            base.samples = A₀.spectrum.body (mixedGridCell A₀.spectrum.labels a)) ∧
          let D_hi := base.prepaidMaterialCell j live_L U U U 0 mask N_in0 cut_in P₁_hi (ForcingSeedRate.fixed 0) (ForcingSeedRate.fixed 0) τ
          tsupport (A₀.modes a).realField ∪ tsupport (A₀.modes a).imagField ⊆ (site.chart D_hi.source).symm '' D_hi.body ∧
          (∀ y ∈ D_hi.domain, ∀ c : Fin (criticalDim n),
            let geo := D_hi.geometry j (site.chart D_hi.source) site.G site.slope site.amplitude
            let envA := fun d : Fin (depthₛ + 1) => (geo.envelopes D_hi.forcing d.val).1
            let envB := fun d : Fin (depthₛ + 1) => (geo.envelopes D_hi.forcing d.val).2
            (fun x => ((A₀.modes a).realField ((site.chart D_hi.source).symm x) c : ℂ) +
              Complex.I * ((A₀.modes a).imagField ((site.chart D_hi.source).symm x) c : ℂ)) =ᶠ[𝓝 y]
              fun x => materialIntegerPhase D_hi.label D_hi.phase D_hi.wavelength x *
                integerComplexEnvelope (∑ d, envA d) (∑ d, envB d) c x) := by
    rcases hactual₀ with hp | ⟨g, hg⟩
    · exact Or.inl hp
    · refine Or.inr ⟨g, fun a ha => ?_⟩
      obtain ⟨⟨hw, h1, h2, h3, h4, h5⟩, h6, h7, _⟩ := hg a ha
      exact ⟨⟨MixedIntegerWord.Raw.forcingOrder hw (le_max_right order₀ N_in0), h1, h2, h3, h4, h5⟩, h6, h7⟩
  have hMeanEq : A₀.output.weight.mean = (finiteNormalMean Finset.univ mean₀.summands).field := by
    change (finiteNormalMean Finset.univ A₀.mean.summands).field = _; rw [hA₀mean]
  have hYatt : ∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live_L A₀.output a N_Y P_mom coarse P_Y_hi τ 1
        keyOwner_L keyCenter_L keyScale_L key C_Y z := by
    intro key a z hz
    have hraw := stage_band0_highOrder_attenuated_return_window (q := q) (t := (0 : Fin 2))
      j β basis site φ_L tune_L r m₀ rawRates K₁p A₀ origin coarse idx hmeshSize hfitsCoarse
      hbodyA₀ hmaskA₀ N_Y P₁_hi (ForcingSeedRate.fixed 0)
      (by dsimp only; rw [hparK1p]; exact hactualHi)
      coverXP_L hroomsA₀ hovA₀ hmany (by rw [hparK1p]; exact hloss)
      hinjA₀ hsrcBodyA₀ (by rw [hparK1p]; exact hwidth) R_harm fixed₀_hi twoBandDrivenGrowth
      keyOwner_L keyCenter_L keyScale_L P_mom hrecNY hCU0 le_rfl meanRate₀_hi hgain0Cap
      (by dsimp only; rw [hMeanEq, hparK1p, ← hcoarseEq]; exact hMean0_hi)
      (fun k' o' z' hz' => letterAttenuatedVelocityWindow_congr_params hcoarsePos.symm rfl
        (congrArg (fun p => p.β + p.η) hparK1p).symm (hUatt k' o' z' hz'))
      (fun h => absurd h (by decide)) key a z hz
    exact letterAttenuatedVelocityWindow_congr_params hcoarsePos
      (congrArg (meanRate₀_hi.plus) (enlargedBand0HighOrderModeRate_eq_pre (q := q) (t := (0 : Fin 2))
        j β basis site r m₀ rawRates K₁p R_harm N_Y fixed₀_hi twoBandDrivenGrowth _))
      (congrArg (fun p => p.β + p.η) hparK1p) hraw
  have hPYLoss : P_Y_hi.loss ≤ ((bookOf cost₁).2 1).loss := by
    have h1 := band0HighOrderAttenuatedRate_loss_le (q := q) (t := (0 : Fin 2)) j β basis site r m₀ rawRates
      K₁p hCnt R_harm N_Y fixed₀_hi twoBandDrivenGrowth hgrowth meanRate₀_hi P₁_hi (ForcingSeedRate.fixed 0)
      (by rw [hMean0Loss]; exact bot_le)
      (by change P₁_hi.loss ≤ K₁p.primary.loss; exact hP1Loss)
      (fun h => absurd h (by decide))
    rw [enlargedBand0HighOrderModeRate_eq_pre] at h1
    exact h1.trans_eq (congrArg ForcingSeedRate.loss hearly.2.2.1)
  have hDecomp₀ := stage_output_single_multi_decomp (q := q) (t := (0 : Fin 2)) j β basis G₀ A₀ hA₀spec
    keyOwner_L keyCenter_L R_key pkg₀.p pkg₀.hsingleKeySupp
    (fun a ha => let ⟨b, h1, h2, h3, _⟩ := hret₀ a ha; ⟨b, h1, h2, h3⟩)
    order₀ ((pricesOf K₁p).mask 0) ((bookOf K₁p).2 0) ((bookOf K₁p).2 1) ((bookOf K₁p).2 2) τ
    (by
      rcases hactualStd with hp | ⟨g, hg⟩
      · exact Or.inl hp
      · exact Or.inr ⟨g, fun a ha => ⟨⟨(hg a ha).1.1, (hg a ha).1.2.1⟩, (hg a ha).2.1⟩⟩)
  exact ⟨A₀, hA₀spec, hA₀ord, hA₀car, hDecomp₀.1, hDecomp₀.2, hleftY, hvelY₁_d0, hvelY₂_fine, hYatt, hPYLoss⟩

/-- **Stage-1 Attenuated Split Driver (`tb_attenuated_stage1`)**:
Produces zero-mean `A₁` (`Z_w`) with UNPADDED `order₂` fine velocity window AND arbitrary-order `N_Z`
`LetterAttenuatedVelocityWindow` at `P_Z_hi := attenuatedStage1RatePre ...` (`loss ≤ ((bookOf cost₁).2 2).loss`)! -/
private theorem tb_attenuated_stage1
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (site : MixedPhysicalSite Reg «ι» n M) (φ_L : Reg → M → ℝ) (tune_L : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (kernels : Fin 3 → MaterialGridKernelCosts)
    (hstable1 : MaterialGridKernelCosts.rates basis (rawRates 1) = rawRates 1)
    (cost₁ : NativeGridSeedCosts)
    (hCnt : (n : ℝ≥0) + (nativeGridFeedbackDepth n r : ℝ≥0) ≤ cost₁.primaryCount.loss)
    (hmove1 : (cost₁.meanMovement 1 : ℝ) ≤ 3) (herr1 : (cost₁.meanError 1 : ℝ) ≤ 3)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdet1 : 2 * fee ≤ (cost₁.det 1 : ℝ))
    (R_harm fixed₀_hi fixed₁_hi C_P : ℝ≥0) (fraction : Pos) (N_Z : ℕ)
    (P₁_hi P_Y_hi : ForcingSeedRate)
    (hP1Loss : P₁_hi.loss ≤ cost₁.primary.loss)
    (keyOwner_L : Reg → «ι») (keyCenter_L : Reg → X) (keyScale_L : Reg → Pos) (P_mom : ℕ)
    (R_key : ℝ)
    {C_U C_Y : ℝ} (hCU0 : 0 ≤ C_U) (hCY0 : 0 ≤ C_Y)
    (origin : «ι» → X) (coarse : Pos) (idx : Cut → Fin n → ℤ)
    {U : Weight} (coverU : MixedPrimaryCover (site.withMaterialPhases φ_L tune_L) U)
    (hzeroU : U.weight.mean = 0) (hleftLabelsU : HasOnlyLeftLabels U)
    {C L' : ℝ≥0} (hCU : coverU.countRate ≤ C) (hLU : coverU.loss ≤ L')
    (hmany : C ≤ cost₁.primaryCount.coefficient) :
    let depthₛ := nativeGridFeedbackDepth n r
    let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let N_in1 := N_Z + 3 + depthₛ
    let ratesₛ := fun s : Fin 3 => (rawRates s).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let pricesOf := fun K : NativeGridSeedCosts =>
      K.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
    let cellCount₀ := enlargedHistoryCellRate «ι» n R_harm (pricesOf cost₁).primaryCount
    let src₀ := ((bookOf cost₁).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀_hi twoBandDrivenGrowth
    let extra₀ := (pricesOf cost₁).chart 0 * (cellCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let cellCount₁ := enlargedHistoryCellRate «ι» n R_harm (pricesOf middle₁).primaryCount
    let src₁ := ((bookOf middle₁).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁_hi twoBandDrivenGrowth
    let extra₁ := (pricesOf middle₁).chart 1 * (cellCount₁.times rate₁).coefficient
    let last₁ := historyFineReturnBook middle₁ 1 extra₁
    let K₁p := twoTierCost₁Padded (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let mid₁p := twoTierMiddle₁Padded (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let e := blockExponent r
    let fine := e + 2 * samp.β
    let live_L := site.withMaterialPhases φ_L tune_L
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let P_Z_hi := attenuatedStage1RatePre (q := q) j β basis site.atlas win r m₀ rawRates
      middle₁ mid₁p R_harm N_Z fixed₁_hi P₁_hi P_Y_hi
    let ret₁ := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ 1) N_Z depthₛ ((pricesOf mid₁p).det 1)
    let C_Z := max 1 (2 * max C_U (max C_Y 0))
    P_Y_hi.loss ≤ ((bookOf cost₁).2 1).loss →
    ∀ (A₀ : RegisteredSplitStage (q := q) j β basis site φ_L tune_L r m₀ rawRates K₁p U U U 0 Cut)
      (hleftY : HasOnlyLeftLabels A₀.output)
      (G₁ : RegisteredGridSpectrum live_L U A₀.output U 1 Cut) (win₀ : Cut → Set M)
      (pkg₁ : EnlargedBand0AttenuatedStage (q := q) (t := 1) j β basis site φ_L tune_L r m₀
        rawRates mid₁p origin coarse idx R_harm keyOwner_L keyCenter_L keyScale_L P_mom R_key
        N_Z fixed₁_hi twoBandDrivenGrowth G₁ win₀),
      (L' : ℝ) ≤ (cost₁.primaryCount.loss : ℝ) * τ →
      site.exponent = fine →
      (coarse : ℝ) = Real.sqrt (site.amplitude ^ e) →
      (coarse : ℝ) ≤ 1 →
      Real.sqrt (site.amplitude ^ fine) ≤ (coarse : ℝ) →
      (∀ a, tsupport (site.atlas.part a) ⊆ site.window a) →
      2 * materialGridRadius n coarse ≤ site.atlas.radius →
      (∀ Δ : ℝ, site.amplitude ^ samp.detLoss ≤ (commonMaterialDeterminantPrice mid₁p.determinant : ℝ) * Δ →
        materialGridRadius n coarse ≤
          (commonMaterialSpectralFraction (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)) : ℝ) * Δ) →
      ∀ {cap : ℝ},
        (∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1) →
        historyFineWeightQuote (q := q) j β basis site.atlas win r m₀ rawRates mid₁p ≤ cap →
        site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas win r m₀ rawRates mid₁p fraction →
        ret₁.1 * (((pricesOf mid₁p).det 1 : ℝ) * site.amplitude ^ (physicalFeedbackGain r)) ≤ 1 →
        Injective (fun c => (G₁.origin c, idx c)) →
        (∀ x, (G₁.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n) →
        (∀ c, G₁.body c = physicalGridSourceBody site.atlas site.center site.scale origin coarse (G₁.origin c) (idx c)) →
        (∀ c, (G₁.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin coarse (G₁.origin c) (idx c)) →
        (∀ c, G₁.body c = site.chart (G₁.origin c) '' tsupport (G₁.partition c)) →
        (∀ c, G₁.palette c = U.occupiedLetters (tsupport (G₁.partition c)) ∪ A₀.output.occupiedLetters (tsupport (G₁.partition c))) →
        (∀ c, tsupport (G₁.partition c) ⊆ win₀ c) →
        roomPaletteBound site φ_L tune_L G₁ (enlargePrimaryCover live_L coverU C L' hCU hLU) →
        (∀ c : Cut,
          let z := nativeGridCenter (origin (G₁.origin c)) coarse (idx c)
          closedBall z (materialGridRadius n coarse) ⊆ site.obs (G₁.origin c) →
          ∀ l ∈ G₁.labels c, 2 ≤ l.support.card →
          Nonempty (MaterialGridCarrierSource (q := q) live_L j β basis (rawRates 1) (kernels 1)
            (max order₁ N_in1) (G₁.origin c) l z (materialGridRadius n coarse) e
            (materialCenterReserve site.amplitude samp.detLoss fee))) →
        (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₁ coarse ((bookOf cost₁).2 0) τ 0 z) →
        (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow A₀.output a order₁ coarse ((bookOf middle₁).2 1) τ 1 z) →
        (∀ key : Reg, ∀ a z, z ∈ site.obs a →
          LetterAttenuatedVelocityWindow live_L U a N_in1 P_mom coarse P₁_hi τ 0
            keyOwner_L keyCenter_L keyScale_L key C_U z) →
        (∀ key : Reg, ∀ a z, z ∈ site.obs a →
          LetterAttenuatedVelocityWindow live_L A₀.output a N_in1 P_mom coarse P_Y_hi τ 1
            keyOwner_L keyCenter_L keyScale_L key C_Y z) →
        ∃ A₁ : RegisteredSplitStage (q := q) j β basis site φ_L tune_L r m₀ rawRates mid₁p U A₀.output U 1 Cut,
          A₁.spectrum = G₁ ∧
          A₁.output.hasLetterOrder 3 ∧
          A₁.output.carriedByRooms win₀ G₁.palette ∧
          (∀ a : Fin A₁.output.weight.count, (A₁.output.label a).support.card ≤ 1 →
            ∀ key ∈ (A₁.output.label a).support,
              tsupport (A₁.output.weight.realField a) ∪ tsupport (A₁.output.weight.imagField a) ⊆
                (site.chart (keyOwner_L key)).symm '' Metric.closedBall (keyCenter_L key) R_key) ∧
          (∀ a : Fin A₁.output.weight.count, 2 ≤ (A₁.output.label a).support.card →
            ∃ cell : Cut, (A₁.output.label a).support ⊆ G₁.palette cell ∧
              tsupport (A₁.output.weight.realField a) ∪ tsupport (A₁.output.weight.imagField a) ⊆
                tsupport (G₁.partition cell)) ∧
          HasOnlyLeftLabels A₁.output ∧
          (∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow A₁.output a order₂ meshFine ((bookOf last₁).2 2) τ 2 z) ∧
          (∀ key : Reg, ∀ a z, z ∈ site.obs a →
            LetterAttenuatedVelocityWindow live_L A₁.output a N_Z P_mom coarse P_Z_hi τ 2
              keyOwner_L keyCenter_L keyScale_L key C_Z z) ∧
          P_Z_hi.loss ≤ ((bookOf cost₁).2 2).loss := by
  intro depthₛ order₁ order₂ N_in1 ratesₛ cutsₛ win pricesOf bookOf
    cellCount₀ src₀ rate₀ extra₀ middle₁ cellCount₁ src₁ rate₁ extra₁ last₁ K₁p mid₁p samp τ e fine live_L meshFine
    P_Z_hi ret₁ C_Z hPYLoss A₀ hleftY G₁ win₀ pkg₁ hloss hwidth hcoarseEq hmeshSize hfitsFine hcarry hcollar hdetAll
    cap hGate hQuote hsmall hgain1Cap hinj₁ hov₁ hbody₁ hmask₁ hsrcBody₁ hpal₁ hpartWin₁ hrooms₁
    hcarrier1 hvelU₁ hvelY₁ hUatt hYatt
  have hparEq := twoTier_same_sampling_eq (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hearly := twoTier_padded_preserves_early_stages (q := q) j β basis site.atlas win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hgrowth : twoBandDrivenGrowth ≤ ((2 * depthₛ + 3 : ℕ) : ℝ≥0) := twoBandDrivenGrowth_le_budget n r
  have hparMid : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas win r m₀ rawRates mid₁p = samp := hparEq.2.1
  let coverXP_L := enlargePrimaryCover live_L coverU C L' hCU hLU
  have hfitsCoarse : Real.sqrt (site.amplitude ^ e) ≤ (coarse : ℝ) := hcoarseEq.ge
  have hcoarsePos : (⟨Real.sqrt (site.amplitude ^ blockExponent r),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩ : Pos) = coarse :=
    Subtype.ext hcoarseEq.symm
  have hcoarsePosL : (⟨Real.sqrt (live_L.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos live_L.positive _)⟩ : Pos) = coarse :=
    Subtype.ext hcoarseEq.symm
  have hselA₀ : ∀ a, ∃ (b : «ι») (alphabet : Finset Reg) (O : Set X),
      A₀.output.label a ∈ selectedReturnWordSet alphabet 2 O (live_L.forcing U U U 0 b) := by
    intro a
    exact ⟨A₀.spectrum.origin (mixedGridCell A₀.spectrum.labels a),
      A₀.spectrum.palette (mixedGridCell A₀.spectrum.labels a),
      A₀.spectrum.body (mixedGridCell A₀.spectrum.labels a),
      (mixedGridIndex A₀.spectrum.labels a).2.property⟩
  let mean₁ : MaterialGridMeanData (q := q) j β basis site φ_L tune_L r m₀ rawRates mid₁p U A₀.output U 1 :=
    selectedQuadratic_cubicMeanData (q := q) j β basis site φ_L tune_L r m₀ rawRates mid₁p
      U A₀.output U coverU hzeroU hselA₀
  have hblanks₁ := att_blanks_of_carrier (q := q) j β basis site φ_L tune_L r rawRates
    kernels hstable1 mid₁p samp e (max order₁ N_in1) origin coarse idx G₁
    hbody₁ hmask₁ hcarry hcollar hdetAll hfee hdet1 le_rfl hcarrier1
  have hvelU₁_mid1p : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow U a order₁ coarse ((bookOf mid₁p).2 0) τ 0 z := by
    rw [hearly.2.2.2.2.1]
    have hprior0 := history_fine_return_prior (q := q) j β basis site.atlas win r m₀ rawRates cost₁ 0 extra₀
    rw [hprior0.1 0 (by decide)]
    exact hvelU₁
  have hvelY₁_mid1p : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow A₀.output a order₁ coarse ((bookOf mid₁p).2 1) τ 1 z := by
    rw [hearly.2.2.2.2.2.1]; exact hvelY₁
  have hA₁pack :
      ∃ A₁ : RegisteredSplitStage (q := q) j β basis site φ_L tune_L r m₀ rawRates mid₁p U A₀.output U 1 Cut,
        A₁.spectrum = G₁ ∧ A₁.mean.count = 0 ∧ A₁.output.hasLetterOrder 3 ∧
        A₁.output.carriedByRooms win₀ G₁.palette ∧
        (∀ a : Fin A₁.spectrum.count, (mixedGridLabel A₁.spectrum.labels a).support.card ≤ 1 →
          ∃ t : Fin G₁.count, mixedGridCell A₁.spectrum.labels a = mixedGridCell G₁.labels t ∧
            mixedGridLabel A₁.spectrum.labels a = mixedGridLabel G₁.labels t ∧
            A₁.modes a = pkg₁.p t ∧ A₁.data.wavelength a = pkg₁.harm.wavelength t) ∧
        ((∀ a : Fin A₁.spectrum.count, (mixedGridLabel A₁.spectrum.labels a).support.card ≤ 1) ∨
        ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q,
          ∀ a : Fin A₁.spectrum.count, 2 ≤ (mixedGridLabel A₁.spectrum.labels a).support.card →
            let base := mixedGridWord live_L A₁.spectrum.labels A₁.spectrum.origin geometry a
            let mask := fun y : X => A₁.spectrum.partition (mixedGridCell A₁.spectrum.labels a)
              ((site.chart base.source).symm y)
            let D₀ := base.prepaidMaterialCell j live_L U A₀.output U 1 mask order₁
              ((pricesOf mid₁p).mask 1) ((bookOf mid₁p).2 0) ((bookOf mid₁p).2 1) ((bookOf mid₁p).2 2) τ
            let T := WeightCarrierTable.integer A₁.output.weight A₁.output.label (live_L.phase D₀.source) (live_L.wavelength D₀.source)
            ((ratesₛ 1).words j β basis ({base.blank with seed := 1})
                (site.chart base.source) site.G site.slope site.amplitude (max order₁ N_in1) ∧
              base.domain ∩ tsupport mask ⊆ base.outerBody ∧
              (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
              base.exponent = e ∧
              site.amplitude ^ samp.detLoss ≤ ((pricesOf mid₁p).det 1 : ℝ) * base.determinant ∧
              base.samples = A₁.spectrum.body (mixedGridCell A₁.spectrum.labels a)) ∧
            tsupport (A₁.modes a).realField ∪ tsupport (A₁.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
            (∀ y ∈ D₀.domain, ∀ c : Fin (criticalDim n),
              let geo := D₀.geometry j (site.chart D₀.source) site.G site.slope site.amplitude
              let envA := fun d : Fin (depthₛ + 1) => (geo.envelopes D₀.forcing d.val).1
              let envB := fun d : Fin (depthₛ + 1) => (geo.envelopes D₀.forcing d.val).2
              (fun x => ((A₁.modes a).realField ((site.chart D₀.source).symm x) c : ℂ) +
                Complex.I * ((A₁.modes a).imagField ((site.chart D₀.source).symm x) c : ℂ)) =ᶠ[𝓝 y]
                fun x => materialIntegerPhase D₀.label D₀.phase D₀.wavelength x *
                  integerComplexEnvelope (∑ d, envA d) (∑ d, envB d) c x) ∧
            ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * (prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
                (ratesₛ 1) (quarticFeedbackBase m₀ depthₛ 1) depthₛ ((pricesOf mid₁p).det 1)).2.value site.amplitude site.δ 0 1 ∧
              ∀ N ≤ quarticFeedbackBase m₀ depthₛ 1 + 2, ∀ v : Pos,
                let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N * f
                let e_ch := site.chart D₀.source
                ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).1) fee ∧
                ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).2) fee) := by
    rcases hblanks₁ with hpure | ⟨geom₁, hmixed₁⟩
    · obtain ⟨A₁, hspec, hmeanEq, hord, hcar, _, _, hret, hallPure⟩ :=
        history_pure_split (q := q) j β basis site φ_L tune_L G₁ r m₀ rawRates mid₁p
          mean₁ hmove1 herr1 pkg₁.harm pkg₁.p pkg₁.hsingle pkg₁.hbill hpure
      have hcnt : A₁.mean.count = 0 := by rw [hmeanEq]; rfl
      exact ⟨A₁, hspec, hcnt, hord, hcar win₀ hpartWin₁ pkg₁.hwin, fun a _ => hret a, Or.inl hallPure⟩
    · have hlow₁ : ∀ a, 2 ≤ (mixedGridLabel G₁.labels a).support.card →
          (ratesₛ 1).words j β basis ({(mixedGridWord live_L G₁.labels G₁.origin geom₁ a).blank with seed := 1})
            (site.chart (mixedGridWord live_L G₁.labels G₁.origin geom₁ a).source) site.G site.slope site.amplitude order₁ :=
        fun a ha => MixedIntegerWord.Raw.forcingOrder (hmixed₁ a ha).1 (le_max_left order₁ N_in1)
      have hpts₁ := twoBand_tables_of_words (q := q) j β basis G₁ origin coarse idx
        hbody₁ hmask₁ e hmeshSize hfitsCoarse geom₁ (ratesₛ 1) order₁
        hlow₁ (fun a ha => (hmixed₁ a ha).2.2.2.2.1) (fun a ha => (hmixed₁ a ha).2.2.2.2.2.2)
        order₁ ((bookOf mid₁p).2 0) ((bookOf mid₁p).2 1) ((bookOf mid₁p).2 2) τ
        (fun a z hz => by rw [hcoarsePosL]; exact hvelU₁_mid1p a z hz)
        (fun _ a z hz => by rw [hcoarsePosL]; exact hvelY₁_mid1p a z hz)
        (fun h => by omega)
      obtain ⟨A₁, hspec, hmeanEq, hord, hcar, hret, hslots⟩ :=
        exists_twoBand_split_stage_with_germ (q := q) j β basis site φ_L tune_L G₁ geom₁ r m₀ rawRates mid₁p
          mean₁ hmove1 herr1 pkg₁.harm pkg₁.p pkg₁.hsingle pkg₁.hbill coverXP_L hrooms₁ hmany
          (by rw [hparMid]; exact hloss)
          (cap := cap) (u := 1) le_rfl hGate hQuote (by rw [hparMid]; exact hwidth) fraction hsmall hov₁
          hlow₁ (fun a ha => (hmixed₁ a ha).2.1) (by rw [hparMid]; exact hpts₁)
          (fun a ha => (hmixed₁ a ha).2.2.1) (fun a ha => (hmixed₁ a ha).2.2.2.1)
          (fun a ha => Or.inl (hmixed₁ a ha).2.2.2.2.1)
          (fun a ha => by rw [hparMid]; exact (hmixed₁ a ha).2.2.2.2.2.1)
      have hcnt : A₁.mean.count = 0 := by rw [hmeanEq]; rfl
      have htransAll : ∀ (G' : RegisteredGridSpectrum live_L U A₀.output U 1 Cut), G' = G₁ →
          ∀ a : Fin G'.count, 2 ≤ (mixedGridLabel G'.labels a).support.card →
            let base := mixedGridWord live_L G'.labels G'.origin geom₁ a
            let mask := fun y : X => G'.partition (mixedGridCell G'.labels a)
              ((site.chart base.source).symm y)
            (ratesₛ 1).words j β basis ({base.blank with seed := 1})
              (site.chart base.source) site.G site.slope site.amplitude (max order₁ N_in1) ∧
            base.domain ∩ tsupport mask ⊆ base.outerBody ∧
            (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
            base.exponent = e ∧
            site.amplitude ^ samp.detLoss ≤ ((pricesOf mid₁p).det 1 : ℝ) * base.determinant ∧
            base.samples = G'.body (mixedGridCell G'.labels a) := by
        rintro _ rfl a ha
        exact ⟨(hmixed₁ a ha).1, (hmixed₁ a ha).2.1, (hmixed₁ a ha).2.2.2.1,
          (hmixed₁ a ha).2.2.2.2.1, (hmixed₁ a ha).2.2.2.2.2.1, (hmixed₁ a ha).2.2.2.2.2.2⟩
      refine ⟨A₁, hspec, hcnt, hord, hcar win₀ hpartWin₁ pkg₁.hwin, hret,
        Or.inr ⟨geom₁, fun a ha => ?_⟩⟩
      have hs := hslots a ha
      exact ⟨htransAll A₁.spectrum hspec a ha,
        att_slot_germ_congr_tau (q := q) j _ _ order₁ ((pricesOf mid₁p).mask 1)
          ((bookOf mid₁p).2 0) ((bookOf mid₁p).2 1) ((bookOf mid₁p).2 2)
          (congrArg (fun p => p.β + p.η) hparMid) A₁.output a (A₁.modes a) depthₛ
          (quarticFeedbackBase m₀ depthₛ 1) _ hs⟩
  obtain ⟨A₁, hA₁spec, hA₁cnt, hA₁ord, hA₁car, hret₁, hactual₁⟩ := hA₁pack
  have hleftZ : HasOnlyLeftLabels A₁.output := by
    refine hasOnlyLeftLabels_of_stage_palette A₁.spectrum ?_ A₁.output rfl (fun _ => rfl)
    rw [hA₁spec]
    intro c l hl
    rw [hpal₁ c, Finset.mem_union] at hl
    rcases hl with hU | hY
    · exact occupiedLetters_left_of_hasOnlyLeftLabels hleftLabelsU _ l hU
    · exact occupiedLetters_left_of_hasOnlyLeftLabels hleftY _ l hY
  have hroomsA₁ : roomPaletteBound site φ_L tune_L A₁.spectrum coverXP_L := by rw [hA₁spec]; exact hrooms₁
  have hovA₁ : ∀ x, (A₁.spectrum.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n := by rw [hA₁spec]; exact hov₁
  have hinjA₁ : Injective (fun c => (A₁.spectrum.origin c, idx c)) := by rw [hA₁spec]; exact hinj₁
  have hsrcBodyA₁ : ∀ c, A₁.spectrum.body c = site.chart (A₁.spectrum.origin c) '' tsupport (A₁.spectrum.partition c) := by
    rw [hA₁spec]; exact hsrcBody₁
  have hbodyA₁ : ∀ c, A₁.spectrum.body c = physicalGridSourceBody site.atlas site.center site.scale origin coarse
      (A₁.spectrum.origin c) (idx c) := by rw [hA₁spec]; exact hbody₁
  have hmaskA₁ : ∀ c, (A₁.spectrum.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin coarse
      (A₁.spectrum.origin c) (idx c) := by rw [hA₁spec]; exact hmask₁
  have hrecFull := pkg₁.hreceiptAtt A₁ hA₁spec hret₁
  have hrecStd₁ := enlargedBand0AttenuatedHarmonicReceipts_to_highOrder
    (enlargedBand0AttenuatedHarmonicReceipts_lower_order (le_max_left _ N_Z) hrecFull)
  have hrecNZ := enlargedBand0AttenuatedHarmonicReceipts_lower_order (le_max_right _ N_Z) hrecFull
  -- Unpadded Stage-1 fine-width velocity window (`A₁.mean.count = 0`)
  have hactualStd :
      let offer₁ := prepaidGridReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
        (ratesₛ 1) (quarticFeedbackBase m₀ depthₛ 1) depthₛ ((pricesOf mid₁p).det 1)
      (∀ a : Fin A₁.spectrum.count, (mixedGridLabel A₁.spectrum.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q,
        ∀ a : Fin A₁.spectrum.count, 2 ≤ (mixedGridLabel A₁.spectrum.labels a).support.card →
          let base := mixedGridWord live_L A₁.spectrum.labels A₁.spectrum.origin geometry a
          let mask := fun y : X => A₁.spectrum.partition (mixedGridCell A₁.spectrum.labels a)
            ((site.chart base.source).symm y)
          ((ratesₛ 1).words j β basis ({base.blank with seed := 1})
              (site.chart base.source) site.G site.slope site.amplitude order₁ ∧
            base.domain ∩ tsupport mask ⊆ base.outerBody ∧
            (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
            base.exponent = e) ∧
          let D₀ := base.prepaidMaterialCell j live_L U A₀.output U 1 mask order₁
            ((pricesOf mid₁p).mask 1) ((bookOf mid₁p).2 0) ((bookOf mid₁p).2 1) ((bookOf mid₁p).2 2) τ
          let T := WeightCarrierTable.integer A₁.output.weight A₁.output.label (live_L.phase D₀.source) (live_L.wavelength D₀.source)
          tsupport (A₁.modes a).realField ∪ tsupport (A₁.modes a).imagField ⊆ (site.chart D₀.source).symm '' D₀.body ∧
          ∃ f : ℝ, 0 ≤ f ∧ f ≤ D₀.seed * offer₁.2.value site.amplitude site.δ 0 1 ∧
            ∀ N ≤ quarticFeedbackBase m₀ depthₛ 1 + 2, ∀ v : Pos,
              let fee := (max 1 ((v : ℝ) / Real.sqrt (site.amplitude ^ D₀.exponent))) ^ N * f
              let e_ch := site.chart D₀.source
              ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).1) fee ∧
              ForcingJet N v D₀.domain D₀.samples (fun x => (fullIntegerVelocityOperators T e_ch x (some a)).2) fee := by
    rcases hactual₁ with hp | ⟨g, hg⟩
    · exact Or.inl hp
    · refine Or.inr ⟨g, fun a ha => ?_⟩
      obtain ⟨⟨hw, h1, h2, h3, _, _⟩, h4, _, h6⟩ := hg a ha
      exact ⟨⟨MixedIntegerWord.Raw.forcingOrder hw (le_max_left order₁ N_in1), h1, h2, h3⟩, h4, h6⟩
  have hvelZ₂_d0 : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow A₁.output a order₂ coarse ((bookOf last₁).2 2) τ 2 z := by
    intro a z hz
    have hraw := enlarged_zeroMean_stage1_return_window (q := q) j β basis site φ_L tune_L r m₀ rawRates
      mid₁p middle₁ samp hparMid hearly.2.2.2.2.2.2.1 rfl rfl rfl hCnt R_harm fixed₁_hi twoBandDrivenGrowth
      hgrowth A₁ hA₁cnt hactualStd coverXP_L hroomsA₁ hovA₁ hmany hloss origin coarse idx hinjA₁ hsrcBodyA₁
      hwidth hrecStd₁ a z hz
    exact observedVelocityWindow_congr_params hcoarsePos rfl rfl hraw
  have hvelZ₂_fine : ∀ a z, z ∈ site.obs a →
      live_L.observedVelocityWindow A₁.output a order₂ meshFine ((bookOf last₁).2 2) τ 2 z :=
    fun a z hz => observedVelocityWindow_mono_width live_L A₁.output a order₂ hfitsFine _ τ 2 z (hvelZ₂_d0 a z hz)
  -- Arbitrary-order `N_Z` attenuated velocity window for zero-mean `A₁`
  have hactualHi :
      let cut_in := ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas N_in1)
      (∀ a : Fin A₁.spectrum.count, (mixedGridLabel A₁.spectrum.labels a).support.card ≤ 1) ∨
      ∃ geometry : Cut → (Reg →₀ ℤ) → MixedIntegerWord Reg «ι» S X n q,
        ∀ a : Fin A₁.spectrum.count, 2 ≤ (mixedGridLabel A₁.spectrum.labels a).support.card →
          let base := mixedGridWord live_L A₁.spectrum.labels A₁.spectrum.origin geometry a
          let mask := fun y : X => A₁.spectrum.partition (mixedGridCell A₁.spectrum.labels a)
            ((site.chart base.source).symm y)
          ((ratesₛ 1).words j β basis ({base.blank with seed := 1})
              (site.chart base.source) site.G site.slope site.amplitude N_in1 ∧
            base.domain ∩ tsupport mask ⊆ base.outerBody ∧
            (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
            base.exponent = e ∧
            site.amplitude ^ samp.detLoss ≤ ((pricesOf mid₁p).det 1 : ℝ) * base.determinant ∧
            base.samples = A₁.spectrum.body (mixedGridCell A₁.spectrum.labels a)) ∧
          let D_hi := base.prepaidMaterialCell j live_L U A₀.output U 1 mask N_in1 cut_in P₁_hi P_Y_hi (ForcingSeedRate.fixed 0) τ
          tsupport (A₁.modes a).realField ∪ tsupport (A₁.modes a).imagField ⊆ (site.chart D_hi.source).symm '' D_hi.body ∧
          (∀ y ∈ D_hi.domain, ∀ c : Fin (criticalDim n),
            let geo := D_hi.geometry j (site.chart D_hi.source) site.G site.slope site.amplitude
            let envA := fun d : Fin (depthₛ + 1) => (geo.envelopes D_hi.forcing d.val).1
            let envB := fun d : Fin (depthₛ + 1) => (geo.envelopes D_hi.forcing d.val).2
            (fun x => ((A₁.modes a).realField ((site.chart D_hi.source).symm x) c : ℂ) +
              Complex.I * ((A₁.modes a).imagField ((site.chart D_hi.source).symm x) c : ℂ)) =ᶠ[𝓝 y]
              fun x => materialIntegerPhase D_hi.label D_hi.phase D_hi.wavelength x *
                integerComplexEnvelope (∑ d, envA d) (∑ d, envB d) c x) := by
    rcases hactual₁ with hp | ⟨g, hg⟩
    · exact Or.inl hp
    · refine Or.inr ⟨g, fun a ha => ?_⟩
      obtain ⟨⟨hw, h1, h2, h3, h4, h5⟩, h6, h7, _⟩ := hg a ha
      exact ⟨⟨MixedIntegerWord.Raw.forcingOrder hw (le_max_right order₁ N_in1), h1, h2, h3, h4, h5⟩, h6, h7⟩
  have hMean1Zero : A₁.output.weight.mean = 0 := by
    change (∑ l ∈ (Finset.univ : Finset (Fin A₁.mean.count)), (A₁.mean.summands l).field) = 0
    exact Finset.sum_eq_zero fun i _ => False.elim (Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt hA₁cnt))
  have hZatt : ∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live_L A₁.output a N_Z P_mom coarse P_Z_hi τ 2
        keyOwner_L keyCenter_L keyScale_L key C_Z z := by
    intro key a z hz
    have hδPos : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
    have hraw := stage_band0_highOrder_attenuated_return_window (q := q) (t := (1 : Fin 2))
      j β basis site φ_L tune_L r m₀ rawRates mid₁p A₁ origin coarse idx hmeshSize hfitsCoarse
      hbodyA₁ hmaskA₁ N_Z P₁_hi P_Y_hi
      (by dsimp only; rw [hparMid]; exact hactualHi)
      coverXP_L hroomsA₁ hovA₁ hmany (by rw [hparMid]; exact hloss)
      hinjA₁ hsrcBodyA₁ (by rw [hparMid]; exact hwidth) R_harm fixed₁_hi twoBandDrivenGrowth
      keyOwner_L keyCenter_L keyScale_L P_mom hrecNZ hCU0 hCY0 (middle₁.mean 1) hgain1Cap
      (fun b z' _ => ⟨0, ⟨le_rfl, (middle₁.mean 1).value_nonneg site.positive.le hδPos.le _ _⟩,
        fun l _ => by
          have hcomp : A₁.output.weight.mean ∘ ((site.chart b).symm : X → M) = fun _ => (0 : Target) := by
            funext y; simp [hMean1Zero]
          rw [hcomp, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l), Pi.zero_apply, norm_zero, mul_zero]⟩)
      (fun k' o' z' hz' => letterAttenuatedVelocityWindow_congr_params hcoarsePos.symm rfl
        (congrArg (fun p => p.β + p.η) hparMid).symm (hUatt k' o' z' hz'))
      (fun _ k' o' z' hz' => letterAttenuatedVelocityWindow_congr_params hcoarsePos.symm rfl
        (congrArg (fun p => p.β + p.η) hparMid).symm (hYatt k' o' z' hz')) key a z hz
    exact letterAttenuatedVelocityWindow_congr_params hcoarsePos
      (congrArg ((middle₁.mean 1).plus) (enlargedBand0HighOrderModeRate_eq_pre (q := q) (t := (1 : Fin 2))
        j β basis site r m₀ rawRates mid₁p R_harm N_Z fixed₁_hi twoBandDrivenGrowth _))
      (congrArg (fun p => p.β + p.η) hparMid) hraw
  -- Loss bound via UNPADDED `middle₁` (ZERO padding contamination!)
  have hPZLoss : P_Z_hi.loss ≤ ((bookOf cost₁).2 2).loss := by
    have hPZEq : P_Z_hi =
        (middle₁.mean 1).plus (enlargedBand0HighOrderModeRatePre (q := q) j β basis site.atlas win r m₀ rawRates
          middle₁ 1 R_harm N_Z fixed₁_hi twoBandDrivenGrowth
          (highOrderMultiRate
            (foldedPhysicalSeedRate j N_in1 1 (ForcingSeedRate.fixed (carrierObservationCutoffPrice site.atlas N_in1))
              P₁_hi P_Y_hi (ForcingSeedRate.fixed 0) 1)
            (subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
              (ratesₛ 1) N_Z depthₛ ((pricesOf middle₁).det 1)).2.coefficient)) := by
      unfold P_Z_hi attenuatedStage1RatePre enlargedBand0HighOrderModeRatePre
      dsimp only [Fin.castSucc_one]
      rw [hearly.2.2.2.2.2.2.1]
      rfl
    have h1 := band0HighOrderAttenuatedRate_loss_le (q := q) (t := (1 : Fin 2)) j β basis site r m₀ rawRates
      middle₁ hCnt R_harm N_Z fixed₁_hi twoBandDrivenGrowth hgrowth (middle₁.mean 1) P₁_hi P_Y_hi le_rfl
      (by
        have hprior0 := att_historyFineReturnBook_loss_eq (q := q) j β basis site.atlas win r m₀ rawRates cost₁ 0 extra₀ 0
        rw [hprior0.2]; exact hP1Loss)
      (fun _ => by
        have hprior1 := att_historyFineReturnBook_loss_eq (q := q) j β basis site.atlas win r m₀ rawRates cost₁ 0 extra₀ 1
        rw [hprior1.2]; exact hPYLoss)
    rw [enlargedBand0HighOrderModeRate_eq_pre] at h1
    rw [hPZEq]
    exact h1.trans_eq (att_historyFineReturnBook_loss_eq (q := q) j β basis site.atlas win r m₀ rawRates cost₁ 0 extra₀ 2).2
  have hDecomp₁ := stage_output_single_multi_decomp (q := q) (t := (1 : Fin 2)) j β basis G₁ A₁ hA₁spec
    keyOwner_L keyCenter_L R_key pkg₁.p pkg₁.hsingleKeySupp
    (fun a ha => let ⟨b, h1, h2, h3, _⟩ := hret₁ a ha; ⟨b, h1, h2, h3⟩)
    order₁ ((pricesOf mid₁p).mask 1) ((bookOf mid₁p).2 0) ((bookOf mid₁p).2 1) ((bookOf mid₁p).2 2) τ
    (by
      rcases hactualStd with hp | ⟨g, hg⟩
      · exact Or.inl hp
      · exact Or.inr ⟨g, fun a ha => ⟨⟨(hg a ha).1.1, (hg a ha).1.2.1⟩, (hg a ha).2.1⟩⟩)
  exact ⟨A₁, hA₁spec, hA₁ord, hA₁car, hDecomp₁.1, hDecomp₁.2, hleftZ, hvelZ₂_fine, hZatt, hPZLoss⟩

/-- **Cross-Stage Attenuated Driver (`tb_attenuated_cross`)**:
Constructs zero-mean `A_R` on `live_both` (`K₂`) with BOTH standard `order₂` (`(bookOf K₂).2 2`)
velocity window AND arbitrary-order `N_R` `LetterAttenuatedVelocityWindow` at
`P_R_hi := attenuatedCrossRatePre ...` (`P_R_hi.loss ≤ ((bookOf K₂).2 2).loss`)! -/
private theorem tb_attenuated_cross
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (K₂ : NativeGridSeedCosts)
    (kernel : MaterialGridKernelCosts)
    (hstable : MaterialGridKernelCosts.rates basis (rawRates 1) = rawRates 1)
    (hmove : (K₂.meanMovement 1 : ℝ) ≤ 3) (herr : (K₂.meanError 1 : ℝ) ≤ 3)
    (origin : «ι» → X) (mesh : Pos) (box : Finset (Fin n → ℤ))
    (enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
      gridCardinalStencil (nativeChart (site.chart a) (origin a) mesh x) ⊆ box)
    (U P : Weight)
    (coverU : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (coverP : MixedPrimaryCover (site.withMaterialPhases phase wave) P)
    (hzeroU : U.weight.mean = 0) (hzeroP : P.weight.mean = 0)
    (hleftU : ∀ a, ∃ k, coverU.primary a = Sum.inl k)
    (hrightP : ∀ b, ∃ j', coverP.primary b = Sum.inr j')
    (CU CP LU LP C L' : ℝ≥0)
    (hroomU : ∀ x : M, ∃ PU : Finset Reg,
      (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
      ∀ t : ↥(Finset.univ ×ˢ box),
        x ∈ tsupport (physicalGridPartition site.atlas site.center site.scale origin mesh box enough t) →
        fourierCellPrimaryPalette (site.withMaterialPhases phase wave) U coverU t.val.1
          (nativeGridPaletteWindow (site.withMaterialPhases phase wave) origin mesh t.val.1 t.val.2) ⊆ PU)
    (hroomP : ∀ x : M, ∃ PP : Finset Reg,
      (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
      ∀ t : ↥(Finset.univ ×ˢ box),
        x ∈ tsupport (physicalGridPartition site.atlas site.center site.scale origin mesh box enough t) →
        fourierCellPrimaryPalette (site.withMaterialPhases phase wave) P coverP t.val.1
          (nativeGridPaletteWindow (site.withMaterialPhases phase wave) origin mesh t.val.1 t.val.2) ⊆ PP)
    (hCU : coverU.countRate ≤ C) (hLU : coverU.loss ≤ L')
    (hCsum : CU + CP ≤ C) (hLU' : LU ≤ L') (hLP' : LP ≤ L')
    (hmany : C ≤ K₂.primaryCount.coefficient)
    {cap : ℝ} (fraction : Pos)
    (hpaid : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hmeshSize : (mesh : ℝ) ≤ 1)
    (hcollar : 2 * materialGridRadius n mesh ≤ site.atlas.radius)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdetCharge : 2 * fee ≤ (K₂.det 1 : ℝ))
    (N_R : ℕ) (R_U R_P : ForcingSeedRate)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos) (P_mom : ℕ)
    {C_U C_P : ℝ} (hCU0 : 0 ≤ C_U) (hCP0 : 0 ≤ C_P) :
    let live := site.withMaterialPhases phase wave
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let depthₛ := nativeGridFeedbackDepth n r
    let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let N_inR := N_R + 3 + depthₛ
    let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
    let pricesₛ := K₂.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
    let par := pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas win r m₀ rawRates K₂
    let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      m₀ depthₛ ratesₛ pricesₛ (nativeGridCountRate «ι» n)
    let retR_std := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ 1) (quarticFeedbackBase m₀ depthₛ 1) depthₛ (pricesₛ.det 1)
    let retR := subsetGermReturn (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis
      (ratesₛ 1) N_R depthₛ (pricesₛ.det 1)
    let fine := blockExponent r + 2 * par.β
    let τ := par.β + par.η
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
    let G := twoScaleCrossSpectrum live origin mesh box enough U P coverU coverP
    let P_R_hi := attenuatedCrossRatePre (q := q) j β basis site.atlas win r m₀ rawRates K₂ N_R R_U R_P
    let C_R := max 1 (2 * max C_U (max C_P 0))
    (L' : ℝ) ≤ (K₂.primaryCount.loss : ℝ) * τ →
    historyFineWeightQuote (q := q) j β basis site.atlas win r m₀ rawRates K₂ ≤ cap →
    site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas win r m₀ rawRates K₂ fraction →
    site.exponent = fine →
    Real.sqrt (site.amplitude ^ fine) ≤ (mesh : ℝ) →
    retR_std.1 * ((pricesₛ.det 1 : ℝ) * site.amplitude ^ (physicalFeedbackGain r)) ≤ 1 →
    retR.1 * ((pricesₛ.det 1 : ℝ) * site.amplitude ^ (physicalFeedbackGain r)) ≤ 1 →
    R_U.loss ≤ (book.2 0).loss →
    R_P.loss ≤ (book.2 1).loss →
    (∀ Δ : ℝ, site.amplitude ^ par.detLoss ≤ (commonMaterialDeterminantPrice K₂.determinant : ℝ) * Δ →
      materialGridRadius n mesh ≤
        (commonMaterialSpectralFraction (fun _ : Fin 3 => kernel.spectralFraction j β basis (rawRates 1)) : ℝ) * Δ) →
    (∀ (o : «ι») (idx : Fin n → ℤ),
      let z := nativeGridCenter (origin o) mesh idx
      let mask := physicalGridSourceBody site.atlas site.center site.scale origin mesh o idx
      let sec := nativeGridPaletteWindow live origin mesh o idx
      let pal := fourierCellPrimaryPalette live U coverU o sec ∪ fourierCellPrimaryPalette live P coverP o sec
      closedBall z (materialGridRadius n mesh) ⊆ site.obs o →
      ∀ l ∈ selectedReturnWordSet pal 3 mask (live.forcing U P U 1 o),
      2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) live j β basis (rawRates 1) kernel (max order₁ N_inR)
        o l z (materialGridRadius n mesh) fine (materialCenterReserve site.amplitude par.detLoss fee))) →
    (∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live U a order₁ P_mom meshFine (book.2 0) τ 0
        keyOwner keyCenter keyScale key C_U z) →
    (∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live P a order₁ P_mom meshFine (book.2 1) τ 1
        keyOwner keyCenter keyScale key C_P z) →
    (∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live U a N_inR P_mom meshFine R_U τ 0
        keyOwner keyCenter keyScale key C_U z) →
    (∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live P a N_inR P_mom meshFine R_P τ 1
        keyOwner keyCenter keyScale key C_P z) →
    ∃ A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K₂ U P U 1 Cuts,
      A.spectrum = G ∧
      A.output.weight.mean = 0 ∧
      HasSomeRightLabel A.output ∧
      A.output.hasLetterOrder 3 ∧
      A.output.carriedByRooms (fun c : Cuts => tsupport (G.partition c)) G.palette ∧
      (∀ a z, z ∈ site.obs a → live.observedVelocityWindow A.output a order₂ meshFine (book.2 2) τ 2 z) ∧
      (∀ key : Reg, ∀ a z, z ∈ site.obs a →
        LetterAttenuatedVelocityWindow live A.output a N_R P_mom meshFine P_R_hi τ 2
          keyOwner keyCenter keyScale key C_R z) ∧
      P_R_hi.loss ≤ (book.2 2).loss := by
  classical
  intro live win depthₛ order₁ order₂ N_inR ratesₛ pricesₛ par book retR_std retR fine τ meshFine
    Cuts G P_R_hi C_R hloss hfits hsmall hwidth hfitsFine hgainStd hgainHi hRULoss hRPLoss
    hdetRadius hcarrier hUatt1 hPatt1 hUattHi hPattHi
  have hspec := twoScaleCrossSpectrum_spec live origin mesh box enough U P coverU coverP
  let coverXP := enlargePrimaryCover live coverU C L' hCU hLU
  have hrooms : roomPaletteBound site phase wave G coverXP :=
    twoScaleCross_roomPaletteBound site phase wave origin mesh box enough U P coverU coverP
      CU CP LU LP hroomU hroomP hCU hLU hCsum hLU' hLP'
  have hallGeTwo : ∀ a : Fin G.count,
      2 ≤ (mixedGridLabel G.labels a).support.card ∧
      (∃ k, mixedGridLabel G.labels a (Sum.inl k) ≠ 0) ∧
      (∃ j', mixedGridLabel G.labels a (Sum.inr j') ≠ 0) := fun a =>
    twoScaleCross_selected_labels live U P coverU coverP hzeroU hzeroP hleftU hrightP
      (G.origin (mixedGridCell G.labels a)) (G.palette (mixedGridCell G.labels a))
      (G.body (mixedGridCell G.labels a)) (mixedGridIndex G.labels a).2.property
  have hnoSingle : ∀ a : Fin G.count, ¬ ((mixedGridLabel G.labels a).support.card ≤ 1) :=
    fun a hle => Nat.not_succ_le_self 1 ((hallGeTwo a).1.trans hle)
  let mean0 := twoScaleCross_zero_mean_data (q := q) j β basis site phase wave r m₀ rawRates K₂
    U P coverU coverP hzeroU hzeroP hleftU hrightP
  let dummyHarm : QuarticComponentData n «ι» G.count :=
    { wavelength := fun _ => 1, carrier := fun _ _ _ => 0, principal := fun _ _ _ _ _ => 0,
      meanValue := fun _ _ => 0, packetValue := fun _ _ _ => 0,
      meanError := fun _ _ _ => 0, packetError := fun _ _ _ _ => 0 }
  let dummyMode : Fin G.count → QuarticModeField n M :=
    fun _ => { realField := 0, imagField := 0, realSmooth := contMDiff_const }
  have hsingle : ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      G.reads dummyHarm a ∧ dummyHarm.ModeReady site.chart site.obs site.reference site.σ site.δ
        (quarticFeedbackBase m₀ depthₛ 1) a (dummyMode a) :=
    fun a ha => False.elim (hnoSingle a ha)
  have hfiltEmpty : Finset.univ.filter (fun a : Fin G.count => (mixedGridLabel G.labels a).support.card ≤ 1) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha; exact hnoSingle a (Finset.mem_filter.mp ha).2
  have hone : quarticModeBill live (1 : Fin 3).succ (quarticFeedbackBase m₀ depthₛ 1) dummyHarm
      (fun a => (mixedGridLabel G.labels a).support.card ≤ 1) := by
    have hampP : 0 < live.amplitude := live.positive
    have hδP : 0 < live.δ := Real.rpow_pos_of_pos live.positive _
    intro b z _; constructor
    · rw [hfiltEmpty, Finset.sum_empty, mul_zero]; positivity
    · intro k _; rw [hfiltEmpty, Finset.sum_empty, mul_zero]; positivity
  have hres := materialCenterReserve_spec site.positive site.small
    (show 0 ≤ par.detLoss from add_nonneg par.eta_pos.le (mul_nonneg (by positivity) par.beta_pos.le)) hfee
  have hfloor : site.amplitude ^ par.detLoss ≤ (K₂.det 1 : ℝ) * materialCenterReserve site.amplitude par.detLoss fee :=
    hres.2.2.1.le.trans (mul_le_mul_of_nonneg_right hdetCharge hres.1.le)
  have hwords := twoBand_words_of_carrier (q := q) G j β basis (fun _ => rawRates 1) (fun _ => kernel) K₂ par
    fine origin mesh (fun c => c.val.2) (fun c => (hspec.2.2 c).2.1) (fun c => (hspec.2.2 c).2.2.1)
    hcarry hcollar hdetRadius le_rfl (by
      intro a ha hseen
      refine ⟨materialCenterReserve site.amplitude par.detLoss fee, hres.2.1, hfloor, ?_⟩
      exact hcarrier (G.origin (mixedGridCell G.labels a)) (mixedGridCell G.labels a).val.2
        hseen (mixedGridLabel G.labels a) (mixedGridIndex G.labels a).2.property ha)
  have extractLabels : ∀ (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K₂ U P U 1 Cuts),
      A.spectrum = G → ∀ a : Fin A.output.weight.count,
        2 ≤ (A.output.label a).support.card ∧ (∃ j', A.output.label a (Sum.inr j') ≠ 0) := by
    intro A _ a
    have h := twoScaleCross_selected_labels live U P coverU coverP hzeroU hzeroP hleftU hrightP
      (A.spectrum.origin (mixedGridCell A.spectrum.labels a))
      (A.spectrum.palette (mixedGridCell A.spectrum.labels a))
      (A.spectrum.body (mixedGridCell A.spectrum.labels a))
      (mixedGridIndex A.spectrum.labels a).2.property
    exact ⟨h.1, h.2.2⟩
  have hMeanZeroOf : ∀ (A : RegisteredSplitStage (q := q) j β basis site phase wave r m₀ rawRates K₂ U P U 1 Cuts),
      A.mean = mean0 → A.mean.count = 0 ∧ A.output.weight.mean = 0 := by
    intro A hEq
    have hcnt : A.mean.count = 0 := by rw [hEq]; rfl
    refine ⟨hcnt, ?_⟩
    change (∑ l ∈ (Finset.univ : Finset (Fin A.mean.count)), (A.mean.summands l).field) = 0
    exact Finset.sum_eq_zero fun i _ => False.elim (Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt hcnt))
  have hPRLoss : P_R_hi.loss ≤ (book.2 2).loss :=
    crossHighOrderAttenuatedRate_loss_le (q := q) j β basis site r m₀ rawRates K₂ N_R R_U R_P hRULoss hRPLoss
  rcases hwords with hpure | ⟨geom, hshape⟩
  · obtain ⟨A, hAspec, hAmean, hAord, hAcar, _, _, _, hApure⟩ :=
      history_pure_split (q := q) j β basis site phase wave G r m₀ rawRates K₂
        mean0 hmove herr dummyHarm dummyMode hsingle hone hpure
    obtain ⟨hAcnt, hAmeanZero⟩ := hMeanZeroOf A hAmean
    have hAlab := extractLabels A hAspec
    have hAttStd := stage_cross_attenuated_return_window (q := q) (Cut := Cuts) j β basis site phase wave
      r m₀ rawRates K₂ A hAcnt (fun a => (hAlab a).1) origin mesh (fun c => c.val.2) hmeshSize hfitsFine
      (by rw [hAspec]; exact fun c => (hspec.2.2 c).2.1) (by rw [hAspec]; exact fun c => (hspec.2.2 c).2.2.1)
      (Or.inl hApure) coverXP (by rw [hAspec]; exact hrooms) (by rw [hAspec]; exact hspec.2.1)
      hmany hloss hwidth keyOwner keyCenter keyScale P_mom hCU0 hCP0 hgainStd hUatt1 hPatt1
    have hAttHi := stage_cross_highOrder_attenuated_return_window (q := q) (Cut := Cuts) j β basis site phase wave
      r m₀ rawRates K₂ A hAcnt (fun a => (hAlab a).1) origin mesh (fun c => c.val.2) hmeshSize hfitsFine
      (by rw [hAspec]; exact fun c => (hspec.2.2 c).2.1) (by rw [hAspec]; exact fun c => (hspec.2.2 c).2.2.1)
      N_R R_U R_P (Or.inl hApure) coverXP (by rw [hAspec]; exact hrooms) (by rw [hAspec]; exact hspec.2.1)
      hmany hloss hwidth keyOwner keyCenter keyScale P_mom hCU0 hCP0 hgainHi hUattHi hPattHi
    exact ⟨A, hAspec, hAmeanZero, fun a => (hAlab a).2, hAord,
      hAcar (fun c => tsupport (G.partition c)) (fun _ => Subset.rfl) (fun a ha => False.elim (hnoSingle a ha)),
      fun a z hz => (hAttStd (Sum.inl 0) a z hz).to_observedVelocityWindow,
      hAttHi, hPRLoss⟩
  · have hshape' : ∀ a : Fin G.count, 2 ≤ (mixedGridLabel G.labels a).support.card →
        let W := mixedGridWord live G.labels G.origin geom a
        let maskAt := fun y : X => G.partition (mixedGridCell G.labels a) ((live.chart (G.origin (mixedGridCell G.labels a))).symm y)
        (ratesₛ 1).words j β basis ({W.blank with seed := 1}) (site.chart W.source) site.G site.slope site.amplitude (max order₁ N_inR) ∧
        W.domain ∩ tsupport maskAt ⊆ W.outerBody ∧ G.body (mixedGridCell G.labels a) ⊆ W.domain ∧
        (site.chart W.source).symm '' W.outerBody ⊆ site.window W.source ∧ W.exponent = fine ∧
        site.amplitude ^ par.detLoss ≤ (pricesₛ.det 1 : ℝ) * W.determinant ∧
        W.samples = G.body (mixedGridCell G.labels a) := fun a ha => by
      have hr := hshape a ha
      refine ⟨?_, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩
      have h1 := hr.1; rw [hstable] at h1; exact h1
    have hlow : ∀ a : Fin G.count, 2 ≤ (mixedGridLabel G.labels a).support.card →
        (ratesₛ 1).words j β basis ({(mixedGridWord live G.labels G.origin geom a).blank with seed := 1})
          (site.chart (mixedGridWord live G.labels G.origin geom a).source) site.G site.slope site.amplitude order₁ :=
      fun a ha => MixedIntegerWord.Raw.forcingOrder (hshape' a ha).1 (le_max_left order₁ N_inR)
    have hpts := twoBand_tables_of_words (q := q) j β basis G origin mesh (fun c => c.val.2)
      (fun c => (hspec.2.2 c).2.1) (fun c => (hspec.2.2 c).2.2.1)
      fine hmeshSize hfitsFine geom (ratesₛ 1) order₁ hlow
      (fun a ha => (hshape' a ha).2.2.2.2.1) (fun a ha => (hshape' a ha).2.2.2.2.2.2)
      order₁ (book.2 0) (book.2 1) (book.2 2) τ
      (fun a z hz => (hUatt1 (Sum.inl 0) a z hz).to_observedVelocityWindow)
      (fun _ a z hz => (hPatt1 (Sum.inl 0) a z hz).to_observedVelocityWindow) (fun h => absurd h (by decide))
    obtain ⟨A, hAspec, hAmean, hAord, hAcarFn, _, hAgerm⟩ :=
      exists_twoBand_split_stage_with_germ (q := q) (Cut := Cuts) (i := (1 : Fin 3))
        j β basis site phase wave G geom r m₀ rawRates K₂
        mean0 hmove herr dummyHarm dummyMode hsingle hone coverXP hrooms hmany hloss
        (cap := cap) (u := 1) le_rfl hpaid hfits hwidth fraction hsmall hspec.2.1
        hlow (fun a ha => (hshape' a ha).2.1) hpts
        (fun a ha => (hshape' a ha).2.2.1) (fun a ha => (hshape' a ha).2.2.2.1)
        (fun a ha => Or.inr (hshape' a ha).2.2.2.2.1) (fun a ha => (hshape' a ha).2.2.2.2.2.1)
    obtain ⟨hAcnt, hAmeanZero⟩ := hMeanZeroOf A hAmean
    have hAlab := extractLabels A hAspec
    have hshapeA : ∀ (G' : RegisteredGridSpectrum live U P U 1 Cuts), G' = G →
        ∀ a : Fin G'.count, 2 ≤ (mixedGridLabel G'.labels a).support.card →
          let base := mixedGridWord live G'.labels G'.origin geom a
          let mask := fun y : X => G'.partition (mixedGridCell G'.labels a) ((site.chart base.source).symm y)
          (ratesₛ 1).words j β basis ({base.blank with seed := 1})
            (site.chart base.source) site.G site.slope site.amplitude (max order₁ N_inR) ∧
          base.domain ∩ tsupport mask ⊆ base.outerBody ∧
          (site.chart base.source).symm '' base.outerBody ⊆ site.window base.source ∧
          base.exponent = fine ∧
          site.amplitude ^ par.detLoss ≤ (pricesₛ.det 1 : ℝ) * base.determinant ∧
          base.samples = G'.body (mixedGridCell G'.labels a) := by
      rintro _ rfl a ha; have hr := hshape' a ha
      exact ⟨hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩
    have hAttStd := stage_cross_attenuated_return_window (q := q) (Cut := Cuts) j β basis site phase wave
      r m₀ rawRates K₂ A hAcnt (fun a => (hAlab a).1) origin mesh (fun c => c.val.2) hmeshSize hfitsFine
      (by rw [hAspec]; exact fun c => (hspec.2.2 c).2.1) (by rw [hAspec]; exact fun c => (hspec.2.2 c).2.2.1)
      (Or.inr ⟨geom, fun a ha =>
        let hs := hshapeA A.spectrum hAspec a ha
        ⟨⟨MixedIntegerWord.Raw.forcingOrder hs.1 (le_max_left order₁ N_inR), hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩, hAgerm a ha⟩⟩)
      coverXP (by rw [hAspec]; exact hrooms) (by rw [hAspec]; exact hspec.2.1)
      hmany hloss hwidth keyOwner keyCenter keyScale P_mom hCU0 hCP0 hgainStd hUatt1 hPatt1
    have hAttHi := stage_cross_highOrder_attenuated_return_window (q := q) (Cut := Cuts) j β basis site phase wave
      r m₀ rawRates K₂ A hAcnt (fun a => (hAlab a).1) origin mesh (fun c => c.val.2) hmeshSize hfitsFine
      (by rw [hAspec]; exact fun c => (hspec.2.2 c).2.1) (by rw [hAspec]; exact fun c => (hspec.2.2 c).2.2.1)
      N_R R_U R_P
      (Or.inr ⟨geom, fun a ha =>
        let hs := hshapeA A.spectrum hAspec a ha
        let hg := hAgerm a ha
        ⟨⟨MixedIntegerWord.Raw.forcingOrder hs.1 (le_max_right order₁ N_inR), hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩,
          hg.1, hg.2.1⟩⟩)
      coverXP (by rw [hAspec]; exact hrooms) (by rw [hAspec]; exact hspec.2.1)
      hmany hloss hwidth keyOwner keyCenter keyScale P_mom hCU0 hCP0 hgainHi hUattHi hPattHi
    exact ⟨A, hAspec, hAmeanZero, fun a => (hAlab a).2, hAord,
      hAcarFn (fun c => tsupport (G.partition c)) (fun _ => Subset.rfl) (fun a ha => False.elim (hnoSingle a ha)),
      fun a z hz => (hAttStd (Sum.inl 0) a z hz).to_observedVelocityWindow,
      hAttHi, hPRLoss⟩

private theorem att_stage2_split_enlarged
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (site : MixedPhysicalSite Reg «ι» n M) (φ_both : Reg → M → ℝ) (tune_both : Reg → ℝ)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (kernels : Fin 3 → MaterialGridKernelCosts)
    (hstable2 : MaterialGridKernelCosts.rates basis (rawRates 2) = rawRates 2)
    (K₂f : NativeGridSeedCosts) (samp : PhysicalFeedbackParameters n r)
    (hparEq : pricedGridParameters (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K₂f = samp)
    (hmove2 : (K₂f.meanMovement 2 : ℝ) ≤ 3) (herr2 : (K₂f.meanError 2 : ℝ) ≤ 3)
    {fee : ℝ} (hfee : 1 ≤ fee) (hdet2 : 2 * fee ≤ (K₂f.det 2 : ℝ))
    {U V₂ Z₂ : Weight}
    (G₂ : RegisteredGridSpectrum (site.withMaterialPhases φ_both tune_both) U V₂ Z₂ 2 Cut)
    (win₀ : Cut → Set M)
    (mean₂ : MaterialGridMeanData (q := q) j β basis site φ_both tune_both r m₀ rawRates K₂f U V₂ Z₂ 2)
    (pkg₂ : EnlargedDrivenStage site φ_both tune_both r m₀ G₂ win₀)
    (coverXP : MixedPrimaryCover (site.withMaterialPhases φ_both tune_both) U)
    (hrooms : roomPaletteBound site φ_both tune_both G₂ coverXP)
    (hmany : coverXP.countRate ≤ K₂f.primaryCount.coefficient)
    (hloss : (coverXP.loss : ℝ) ≤ (K₂f.primaryCount.loss : ℝ) * (samp.β + samp.η))
    {cap : ℝ} (hGate : ∀ coeff gain : ℝ, coeff ≤ cap → 1 / 40 ≤ gain → coeff * site.amplitude ^ gain ≤ 1)
    (hQuote : historyFineWeightQuote (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K₂f ≤ cap)
    (hwidth : site.exponent = blockExponent r + 2 * samp.β)
    (fraction : Pos)
    (hsmall : site.amplitude ≤ pricedGridAmplitudeCap (κ := Reg) (q := q) j β basis site.atlas
      ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates K₂f fraction)
    (hov₂ : ∀ x, (G₂.partition.fintsupport x).card ≤ Fintype.card «ι» * 2 ^ n)
    (origin : «ι» → X) (coarse : Pos) (idx : Cut → Fin n → ℤ)
    (hbody₂ : ∀ c, G₂.body c = physicalGridSourceBody site.atlas site.center site.scale origin coarse (G₂.origin c) (idx c))
    (hmask₂ : ∀ c, (G₂.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale origin coarse (G₂.origin c) (idx c))
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hmeshSize : (coarse : ℝ) ≤ 1)
    (hcollar : 2 * materialGridRadius n coarse ≤ site.atlas.radius)
    (hfitsFine : Real.sqrt (site.amplitude ^ (blockExponent r + 2 * samp.β)) ≤ (coarse : ℝ))
    (hdetAll : ∀ Δ : ℝ, site.amplitude ^ samp.detLoss ≤ (commonMaterialDeterminantPrice K₂f.determinant : ℝ) * Δ →
      materialGridRadius n coarse ≤
        (commonMaterialSpectralFraction (fun k : Fin 3 => (kernels k).spectralFraction j β basis (rawRates k)) : ℝ) * Δ)
    (hcarrier2 : ∀ c : Cut,
      let z := nativeGridCenter (origin (G₂.origin c)) coarse (idx c)
      closedBall z (materialGridRadius n coarse) ⊆ site.obs (G₂.origin c) →
      ∀ l ∈ G₂.labels c, 2 ≤ l.support.card →
      Nonempty (MaterialGridCarrierSource (q := q) (site.withMaterialPhases φ_both tune_both)
        j β basis (rawRates 2) (kernels 2) (quarticFeedbackSourceOrder m₀ (nativeGridFeedbackDepth n r) 2)
        (G₂.origin c) l z (materialGridRadius n coarse) (blockExponent r + 2 * samp.β)
        (materialCenterReserve site.amplitude samp.detLoss fee))) :
    let depthₛ := nativeGridFeedbackDepth n r
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ
      (fun s => (rawRates s).buffered)
      (K₂f.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀)
      (nativeGridCountRate «ι» n)
    let fine := blockExponent r + 2 * samp.β
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let τ := samp.β + samp.η
    let live := site.withMaterialPhases φ_both tune_both
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow U a order₂ meshFine (book.2 0) τ 0 z) →
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow V₂ a order₂ meshFine (book.2 1) τ 1 z) →
    (∀ a z, z ∈ site.obs a → live.observedVelocityWindow Z₂ a order₂ meshFine (book.2 2) τ 2 z) →
    Nonempty (RegisteredSplitStage (q := q) j β basis site φ_both tune_both r m₀ rawRates K₂f U V₂ Z₂ 2 Cut) := by
  subst hparEq
  intro depthₛ order₂ book fine meshFine τ live hvelU hvelV hvelZ
  have hblanks₂ := att_blanks_of_carrier (q := q) j β basis site φ_both tune_both r rawRates
    kernels hstable2 K₂f _ fine order₂ origin coarse idx G₂
    hbody₂ hmask₂ hcarry hcollar hdetAll hfee hdet2 le_rfl hcarrier2
  rcases hblanks₂ with hpure | ⟨geom₂, hmixed₂⟩
  · obtain ⟨A_U4, _⟩ := history_pure_split (q := q) j β basis site φ_both tune_both G₂ r m₀ rawRates K₂f
      mean₂ hmove2 herr2 pkg₂.harm pkg₂.p pkg₂.hsingle pkg₂.hbill hpure
    exact ⟨A_U4⟩
  · have hpts₂ := twoBand_tables_of_words (q := q) j β basis G₂ origin coarse idx
      hbody₂ hmask₂ fine hmeshSize hfitsFine geom₂ (rawRates 2).buffered order₂
      (fun a ha => (hmixed₂ a ha).1) (fun a ha => (hmixed₂ a ha).2.2.2.2.1) (fun a ha => (hmixed₂ a ha).2.2.2.2.2.2)
      order₂ (book.2 0) (book.2 1) (book.2 2) τ hvelU (fun _ => hvelV) (fun _ => hvelZ)
    obtain ⟨A_U4, _⟩ := exists_twoBand_split_stage_with_germ (q := q) j β basis site φ_both tune_both
      G₂ geom₂ r m₀ rawRates K₂f mean₂ hmove2 herr2 pkg₂.harm pkg₂.p pkg₂.hsingle pkg₂.hbill
      coverXP hrooms hmany hloss (cap := cap) (u := 1) le_rfl hGate hQuote hwidth fraction hsmall hov₂
      (fun a ha => (hmixed₂ a ha).1) (fun a ha => (hmixed₂ a ha).2.1) hpts₂
      (fun a ha => (hmixed₂ a ha).2.2.1) (fun a ha => (hmixed₂ a ha).2.2.2.1)
      (fun a ha => Or.inr (hmixed₂ a ha).2.2.2.2.1) (fun a ha => (hmixed₂ a ha).2.2.2.2.2.1)
    exact ⟨A_U4⟩

/-- **Master Attenuated Two-Band Driven Closure (`physicalQuarticPacketSolve_of_twoBand_attenuated_driven`)**:
Propagates arbitrary-order `LetterAttenuatedVelocityWindow` across ALL stages (`U → Y_w → Z_w → E_40
→ P₀ → P → R → V₂/Z₂ → U_4`), supplying EVERY single-letter stage oracle with its exact
`(L₂_stage, P_mom)` loss-bounded attenuated inputs ready for
`quarticFoldedSourceRows_attenuated_for_weighted_hermite` → W3's
`raw_driven_weighted_ownerSolve_of_room_and_folded_source`, and closing `PhysicalQuarticPacketSolve`
inside the `16`-book with a strictly pre-state `limit : Pos`! -/
theorem physicalQuarticPacketSolve_of_twoBand_attenuated_driven
    (A : BufferedScalarAtlas «ι» n M) (B : PhysicalTransferBlocks A)
    (centers : «ι» → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Target) (smooth : ContMDiff IM IY ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r m₀ : ℕ)
    (hm : (B.block (r + 1)).grade ≤ m₀)
    (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A Reg)
    (hcarry : ∀ a, tsupport (A.part a) ⊆ windows.geometry.window a)
    (hbook16 : 4 * (16 : ℝ) ≤ (B.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * 16 ^ 2) ≤ (B.block r).comparisonPrice)
    (rawRates : Fin 3 → MixedInverseRates)
    (kernels : Fin 3 → MaterialGridKernelCosts)
    (hstable : ∀ i : Fin 3, MaterialGridKernelCosts.rates basis (rawRates i) = rawRates i)
    (C_prim C_cnt L_cnt C_mean0 C_P C_M R_harm fixed₀_hi fixed₁_hi : ℝ≥0)
    (hLcnt : (n : ℝ≥0) + (nativeGridFeedbackDepth n r : ℝ≥0) ≤ L_cnt)
    (rawCost₀ : NativeGridSeedCosts)
    (fraction : Pos) {fee : ℝ} (hfee : 1 ≤ fee)
    (J₂ L₂_stage2 N_Y N_Z P_U P_Y P_Z : ℕ)
    (hJ₂Z : J₂ ≤ N_Z) (hL₂Z : L₂_stage2 ≤ N_Z)
    (hNZY : N_Z + 3 + nativeGridFeedbackDepth n r ≤ N_Y)
    (hPZY : P_Z ≤ P_Y) (hPYU : P_Y ≤ P_U)
    (R_key0 R_key1 : ℝ)
    (P₁_hi meanRate₀_hi P_P0_hi : ForcingSeedRate)
    (hP1Loss : P₁_hi.loss ≤ (twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee).primary.loss)
    (hMean0Loss : meanRate₀_hi.loss = 0)
    (hPP0Loss : P_P0_hi.loss ≤ (twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee).primary.loss)
    {C_U C_P0 : ℝ} (hCU0 : 0 ≤ C_U) (hCP0 : 0 ≤ C_P0)
    (φ_L : Reg → M → ℝ) (tune_L : Reg → ℝ)
    (keyOwner_L : Reg → «ι») (keyCenter_L : Reg → X) (keyScale_L : Reg → Pos) :
    let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
    let depthₛ := nativeGridFeedbackDepth n r
    let order₀ := quarticFeedbackSourceOrder m₀ depthₛ 0
    let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
    let order₂ := quarticFeedbackSourceOrder m₀ depthₛ 2
    let N_R := L₂_stage2
    let N_in0 := N_Y + 3 + depthₛ
    let N_in1 := N_Z + 3 + depthₛ
    let N_inR := N_R + 3 + depthₛ
    let N_U := max order₀ (max N_in0 N_inR)
    let N_P := max order₁ N_inR
    let ratesₛ := fun t : Fin 3 => (rawRates t).buffered
    let cutsₛ := nativeGridCountRate «ι» n
    let win := windows.geometry
    let pricesOf := fun K : NativeGridSeedCosts =>
      K.physicalAtlasPrices A win.window win.closed win.inside r m₀
    let bookOf := fun K : NativeGridSeedCosts =>
      prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M) j β basis m₀ depthₛ ratesₛ (pricesOf K) cutsₛ
    let cellCount₀ := enlargedHistoryCellRate «ι» n R_harm (pricesOf cost₁).primaryCount
    let src₀ := ((bookOf cost₁).1 0).positiveRate
    let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthₛ 0) fixed₀_hi twoBandDrivenGrowth
    let extra₀ := (pricesOf cost₁).chart 0 * (cellCount₀.times rate₀).coefficient
    let middle₁ := historyFineReturnBook cost₁ 0 extra₀
    let cellCount₁ := enlargedHistoryCellRate «ι» n R_harm (pricesOf middle₁).primaryCount
    let src₁ := ((bookOf middle₁).1 1).positiveRate
    let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthₛ 1) fixed₁_hi twoBandDrivenGrowth
    let extra₁ := (pricesOf middle₁).chart 1 * (cellCount₁.times rate₁).coefficient
    let K₁p := twoTierCost₁Padded (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let mid₁p := twoTierMiddle₁Padded (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let K₂ := twoTierCost₂ (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let K₂f := twoTierCost₂Final (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let samp := twoTierSampling (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
    let τ := samp.β + samp.η
    let e := blockExponent r
    let fine := e + 2 * samp.β
    let L_A := twoTierTightLoss (q := q) j β basis A win r m₀ rawRates cost₁
    let P_Y_hi := attenuatedStage0RatePre (q := q) j β basis A win r m₀ rawRates
      K₁p R_harm N_Y fixed₀_hi meanRate₀_hi P₁_hi
    let P_Z_hi := attenuatedStage1RatePre (q := q) j β basis A win r m₀ rawRates
      middle₁ mid₁p R_harm N_Z fixed₁_hi P₁_hi P_Y_hi
    let P_P_hi := P_P0_hi.times ⟨1, L_A⟩
    let P_R_hi := attenuatedCrossRatePre (q := q) j β basis A win r m₀ rawRates K₂ N_R P₁_hi P_P_hi
    let P_V2_hi := P_Y_hi.plus P_P_hi
    let P_Z2_hi := P_Z_hi.plus P_R_hi
    let C_Y := max 1 (2 * max C_U (max 0 0))
    let C_Z := max 1 (2 * max C_U (max C_Y 0))
    let C_R := max 1 (2 * max C_U (max C_P0 0))
    let limit : Pos := (exists_twoBand_attenuated_entry_limit (q := q) j β basis A win r m₀ rawRates
      kernels cost₁ R_harm fixed₀_hi fixed₁_hi C_P C_M (rawCost₀.meanError 0) fraction
      J₂ N_Y N_Z N_R P₁_hi P_Y_hi P_Z_hi).choose
    let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r samp p windows
    let live_L := site.withMaterialPhases φ_L tune_L
    let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ fine),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let L_std := ((bookOf cost₁).1 2).loss
    let A_tight := coarseFourthTightScale site.amplitude site.δ τ L_std
    p.amplitude ≤ (limit : ℝ) →
    ∀ (origin : «ι» → X)
      (U : Weight) (coverU : MixedPrimaryCover live_L U),
      U.weight.mean = 0 →
      HasOnlyLeftLabels U →
      (∀ a, ∃ k, coverU.primary a = Sum.inl k) →
      (∀ a z, z ∈ site.obs a →
        Nonempty (QuarticWeightPrices 0 0 U.weight site.reference (site.chart a) z (B.block (r + 1)).grade
          (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1)) →
      (∀ key : Reg, ∀ a z, z ∈ site.obs a →
        LetterAttenuatedVelocityWindow live_L U a order₀ P_U coarse ((bookOf cost₁).2 0) τ 0
          keyOwner_L keyCenter_L keyScale_L key C_U z) →
      (∀ key : Reg, ∀ a z, z ∈ site.obs a →
        LetterAttenuatedVelocityWindow live_L U a N_U P_U coarse P₁_hi τ 0
          keyOwner_L keyCenter_L keyScale_L key C_U z) →
      ∀ (CU CP LU LP C L' : ℝ≥0)
        (hCU : coverU.countRate ≤ C) (hLU : coverU.loss ≤ L'),
        CU + CP ≤ C → LU ≤ L' → LP ≤ L' →
        C ≤ C_cnt → (L' : ℝ) ≤ (L_cnt : ℝ) * τ →
        -- Stage-0 mean data (`K₁p`) + arbitrary-order `N_Y` mean jet
        ∀ (mean₀_stage0 : MaterialGridMeanData (q := q) j β basis site φ_L tune_L r m₀ rawRates K₁p U U U 0),
          (∀ a z, z ∈ site.obs a → ∃ mf : ℝ, meanRate₀_hi.Pays site.amplitude site.δ τ 1 mf ∧
            ∀ k ≤ N_Y, (coarse : ℝ) ^ k *
              ‖iteratedFDeriv ℝ (k + 1) ((finiteNormalMean Finset.univ mean₀_stage0.summands).field ∘
                ((live_L.chart a).symm : X → M)) z‖ ≤ mf) →
        -- Stage 0 (`G₀ = secondPriceGrid`) oracles
        (∀ (box : Finset (Fin n → ℤ))
            (enough : ∀ a x, x ∈ tsupport (A.part a) →
              gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box),
          let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
          let part := physicalGridPartition A site.center site.scale origin coarse box enough
          let G₀ := secondPriceGrid live_L U coverU (fun c : Cuts => c.val.1) part
            (physicalGridPartition_in_chart live_L origin coarse box enough)
          let coverXP_L := enlargePrimaryCover live_L coverU C L' hCU hLU
          let win₀ : Cuts → Set M := fun c =>
            { y : M | y ∈ (site.chart c.val.1).source ∧
              site.chart c.val.1 y ∈ closedBall (nativeGridCenter (origin c.val.1) coarse c.val.2)
                ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-samp.β)) }
          roomPaletteBound site φ_L tune_L G₀ coverXP_L ∧
          (∀ c : Cuts, tsupport (part c) ⊆ win₀ c) ∧
          (∀ c : Cuts,
            let z := nativeGridCenter (origin c.val.1) coarse c.val.2
            closedBall z (materialGridRadius n coarse) ⊆ site.obs c.val.1 →
            ∀ l ∈ G₀.labels c, 2 ≤ l.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) live_L j β basis (rawRates 0) (kernels 0)
              (max order₀ N_in0) c.val.1 l z (materialGridRadius n coarse) e
              (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
          Nonempty (EnlargedBand0AttenuatedStage (q := q) (t := 0) j β basis site φ_L tune_L r m₀
            rawRates K₁p origin coarse (fun c : Cuts => c.val.2) R_harm
            keyOwner_L keyCenter_L keyScale_L P_Y R_key0 N_Y fixed₀_hi twoBandDrivenGrowth G₀ win₀)) →
        -- Stage 1 (`G₁ = thirdPriceGrid`) oracles (receives attenuated `Y_w` at `(N_Y, P_Y)` + single/multi support!)
        (∀ (box : Finset (Fin n → ℤ))
            (enough : ∀ a x, x ∈ tsupport (A.part a) →
              gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box),
          let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
          let part := physicalGridPartition A site.center site.scale origin coarse box enough
          let win₀ : Cuts → Set M := fun c =>
            { y : M | y ∈ (site.chart c.val.1).source ∧
              site.chart c.val.1 y ∈ closedBall (nativeGridCenter (origin c.val.1) coarse c.val.2)
                ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-samp.β)) }
          let G₀ := secondPriceGrid live_L U coverU (fun c : Cuts => c.val.1) part
            (physicalGridPartition_in_chart live_L origin coarse box enough)
          ∀ (Y_w : Weight) (hYord : Y_w.hasLetterOrder 2),
            HasOnlyLeftLabels Y_w →
            Y_w.carriedByRooms win₀ G₀.palette →
            (∀ a : Fin Y_w.weight.count, (Y_w.label a).support.card ≤ 1 →
              ∀ key ∈ (Y_w.label a).support,
                tsupport (Y_w.weight.realField a) ∪ tsupport (Y_w.weight.imagField a) ⊆
                  (site.chart (keyOwner_L key)).symm '' Metric.closedBall (keyCenter_L key) R_key0) →
            (∀ a : Fin Y_w.weight.count, 2 ≤ (Y_w.label a).support.card →
              ∃ cell : Cuts, (Y_w.label a).support ⊆ G₀.palette cell ∧
                tsupport (Y_w.weight.realField a) ∪ tsupport (Y_w.weight.imagField a) ⊆
                  tsupport (part cell)) →
            P_Y_hi.loss ≤ ((bookOf cost₁).2 1).loss →
            (∀ key : Reg, ∀ a z, z ∈ site.obs a →
              LetterAttenuatedVelocityWindow live_L Y_w a N_Y P_Y coarse P_Y_hi τ 1
                keyOwner_L keyCenter_L keyScale_L key C_Y z) →
            let G₁ := thirdPriceGrid live_L U Y_w coverU hYord (fun c : Cuts => c.val.1) part
              (physicalGridPartition_in_chart live_L origin coarse box enough)
            let coverXP_L := enlargePrimaryCover live_L coverU C L' hCU hLU
            roomPaletteBound site φ_L tune_L G₁ coverXP_L ∧
            (∀ c : Cuts,
              let z := nativeGridCenter (origin c.val.1) coarse c.val.2
              closedBall z (materialGridRadius n coarse) ⊆ site.obs c.val.1 →
              ∀ l ∈ G₁.labels c, 2 ≤ l.support.card →
              Nonempty (MaterialGridCarrierSource (q := q) live_L j β basis (rawRates 1) (kernels 1)
                (max order₁ N_in1) c.val.1 l z (materialGridRadius n coarse) e
                (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
            Nonempty (EnlargedBand0AttenuatedStage (q := q) (t := 1) j β basis site φ_L tune_L r m₀
              rawRates mid₁p origin coarse (fun c : Cuts => c.val.2) R_harm
              keyOwner_L keyCenter_L keyScale_L P_Z R_key1 N_Z fixed₁_hi twoBandDrivenGrowth G₁ win₀)) →
        -- Stage-2 Band-1 producer (consumes unit `ForcingJet J₂ coarse` on `T_unit` + single/multi support of `Y_w, Z_w`,
        -- returns attenuated `P₀` at `P_Z`, and receives loss-bounded attenuated `(U, V₂, Z₂)` at `(L₂_stage2, P_Z)`!)
        (∀ (box : Finset (Fin n → ℤ))
            (enough : ∀ a x, x ∈ tsupport (A.part a) →
              gridCardinalStencil (nativeChart (site.chart a) (origin a) coarse x) ⊆ box),
          let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
          let part := physicalGridPartition A site.center site.scale origin coarse box enough
          let win₀ : Cuts → Set M := fun c =>
            { y : M | y ∈ (site.chart c.val.1).source ∧
              site.chart c.val.1 y ∈ closedBall (nativeGridCenter (origin c.val.1) coarse c.val.2)
                ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-samp.β)) }
          let G₀ := secondPriceGrid live_L U coverU (fun c : Cuts => c.val.1) part
            (physicalGridPartition_in_chart live_L origin coarse box enough)
          ∀ (Y_w Z_w : Weight) (hYord : Y_w.hasLetterOrder 2) (hZord : Z_w.hasLetterOrder 3),
            HasOnlyLeftLabels Y_w → HasOnlyLeftLabels Z_w →
            Y_w.carriedByRooms win₀ G₀.palette →
            (∀ a : Fin Y_w.weight.count, (Y_w.label a).support.card ≤ 1 →
              ∀ key ∈ (Y_w.label a).support,
                tsupport (Y_w.weight.realField a) ∪ tsupport (Y_w.weight.imagField a) ⊆
                  (site.chart (keyOwner_L key)).symm '' Metric.closedBall (keyCenter_L key) R_key0) →
            (∀ a : Fin Y_w.weight.count, 2 ≤ (Y_w.label a).support.card →
              ∃ cell : Cuts, (Y_w.label a).support ⊆ G₀.palette cell ∧
                tsupport (Y_w.weight.realField a) ∪ tsupport (Y_w.weight.imagField a) ⊆
                  tsupport (part cell)) →
            let G₁ := thirdPriceGrid live_L U Y_w coverU hYord (fun c : Cuts => c.val.1) part
              (physicalGridPartition_in_chart live_L origin coarse box enough)
            Z_w.carriedByRooms win₀ G₁.palette →
            (∀ a : Fin Z_w.weight.count, (Z_w.label a).support.card ≤ 1 →
              ∀ key ∈ (Z_w.label a).support,
                tsupport (Z_w.weight.realField a) ∪ tsupport (Z_w.weight.imagField a) ⊆
                  (site.chart (keyOwner_L key)).symm '' Metric.closedBall (keyCenter_L key) R_key1) →
            (∀ a : Fin Z_w.weight.count, 2 ≤ (Z_w.label a).support.card →
              ∃ cell : Cuts, (Z_w.label a).support ⊆ G₁.palette cell ∧
                tsupport (Z_w.weight.realField a) ∪ tsupport (Z_w.weight.imagField a) ⊆
                  tsupport (part cell)) →
            let T := mixedFourthZeroTensor live_L U Y_w Z_w
            let T_unit := smulSymTensor A_tight⁻¹ T
            (∀ o : «ι», ForcingJet J₂ coarse (site.chart o).target (site.obs o)
              (chartTensorField (site.chart o) T_unit.val) 1) →
            ∃ (φ_R : Reg → M → ℝ) (tune_R : Reg → ℝ)
              (keyOwner_R : Reg → «ι») (keyCenter_R : Reg → X) (keyScale_R : Reg → Pos),
              let φ_both := mergeLeftRightPhases φ_L φ_R
              let tune_both := mergeLeftRightWaves tune_L tune_R
              let keyOwner_both := mergeLeftRightKeys keyOwner_L keyOwner_R
              let keyCenter_both := mergeLeftRightKeys keyCenter_L keyCenter_R
              let keyScale_both := mergeLeftRightKeys keyScale_L keyScale_R
              let live_both := site.withMaterialPhases φ_both tune_both
              let coverU_both := cover_withMaterialPhases_transport site φ_L φ_both tune_L tune_both coverU
              ∃ (P₀ V₀ Z₀ : Weight) (coverP₀ : MixedPrimaryCover live_both P₀) (K_P0 L_P0 ε₀ : ℝ),
                0 ≤ K_P0 ∧ K_P0 ≤ 11 ∧ 0 ≤ L_P0 ∧ L_P0 ≤ 11 ∧ ε₀ ≤ 1 / 80 ∧
                P₀.weight.mean = 0 ∧
                (∀ l, ContMDiff IM IY ∞ (P₀.weight.imagField l)) ∧
                HasSomeRightLabel P₀ ∧
                (∀ b, ∃ j', coverP₀.primary b = Sum.inr j') ∧
                (∀ x : M, ∃ PU : Finset Reg,
                  (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
                  ∀ t : Cuts, x ∈ tsupport (part t) →
                    fourierCellPrimaryPalette live_both U coverU_both t.val.1
                      (nativeGridPaletteWindow live_both origin coarse t.val.1 t.val.2) ⊆ PU) ∧
                (∀ x : M, ∃ PP : Finset Reg,
                  (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
                  ∀ t : Cuts, x ∈ tsupport (part t) →
                    fourierCellPrimaryPalette live_both P₀ coverP₀ t.val.1
                      (nativeGridPaletteWindow live_both origin coarse t.val.1 t.val.2) ⊆ PP) ∧
                (∀ a z, z ∈ site.obs a →
                  Nonempty (Stage0MarginPrices P₀.weight site.reference (site.chart a) z (B.block (r + 1)).grade
                    site.σ site.amplitude site.δ K_P0 L_P0 ε₀)) ∧
                (∀ key : Reg, ∀ a z, z ∈ site.obs a →
                  LetterAttenuatedVelocityWindow live_both P₀ a order₁ P_Z meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0
                    keyOwner_both keyCenter_both keyScale_both key C_P0 z) ∧
                (∀ key : Reg, ∀ a z, z ∈ site.obs a →
                  LetterAttenuatedVelocityWindow live_both P₀ a N_P P_Z meshFine P_P0_hi τ 0
                    keyOwner_both keyCenter_both keyScale_both key C_P0 z) ∧
                ∃ (mean₀ : MaterialGridMeanData (q := q) j β basis
                    ({ site with demand := T_unit })
                    φ_both tune_both r m₀ rawRates rawCost₀ P₀ V₀ Z₀ 0),
                  (∀ a z, z ∈ live_both.obs a →
                    site.amplitude * mean₀.value a z ≤
                      (C_M : ℝ) * (site.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ))) ∧
                  let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
                  let coverP := scalePrimaryCover live_both coverP₀ (Real.sqrt A_tight)
                  -- Cross-stage (`x = fine`, order `max order₁ N_inR`) carrier oracle
                  (∀ (o : «ι») (idx : Fin n → ℤ),
                    let z := nativeGridCenter (origin o) coarse idx
                    let mask := physicalGridSourceBody A site.center site.scale origin coarse o idx
                    let sec := nativeGridPaletteWindow live_both origin coarse o idx
                    let pal := fourierCellPrimaryPalette live_both U coverU_both o sec ∪
                      fourierCellPrimaryPalette live_both P coverP o sec
                    closedBall z (materialGridRadius n coarse) ⊆ site.obs o →
                    ∀ l ∈ selectedReturnWordSet pal 3 mask (live_both.forcing U P U 1 o),
                    2 ≤ l.support.card →
                    Nonempty (MaterialGridCarrierSource (q := q) live_both j β basis (rawRates 1) (kernels 1)
                      (max order₁ N_inR) o l z (materialGridRadius n coarse) fine
                      (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                  -- Stage-2 (`G₂ = fourthPriceGrid`) oracles receiving loss-bounded attenuated `(U, V₂, Z₂)` at `L₂_stage2`!
                  ∀ (R : Weight) (hRord : R.hasLetterOrder 3),
                    R.weight.mean = 0 →
                    HasSomeRightLabel R →
                    R.carriedByRooms (fun c : Cuts => tsupport (part c))
                      (fun c : Cuts =>
                        fourierCellPrimaryPalette live_both U coverU_both c.val.1
                          (nativeGridPaletteWindow live_both origin coarse c.val.1 c.val.2) ∪
                        fourierCellPrimaryPalette live_both P coverP c.val.1
                          (nativeGridPaletteWindow live_both origin coarse c.val.1 c.val.2)) →
                    let V₂ := appendMixedWeight Y_w P
                    let Z₂ := appendMixedWeight Z_w R
                    let hV₂ord : V₂.hasLetterOrder 2 :=
                      hasLetterOrder_append_mono hYord coverP.hasLetterOrder le_rfl (by decide)
                    let hZ₂ord : Z₂.hasLetterOrder 3 :=
                      hasLetterOrder_append_mono hZord hRord le_rfl le_rfl
                    let G₂ := fourthPriceGrid live_both U V₂ Z₂ coverU_both hV₂ord hZ₂ord
                      (fun c : Cuts => c.val.1) part
                      (physicalGridPartition_in_chart live_both origin coarse box enough)
                    let coverXP_both := enlargePrimaryCover live_both coverU_both C L' hCU hLU
                    P₁_hi.loss ≤ ((bookOf K₂f).2 0).loss →
                    P_V2_hi.loss ≤ ((bookOf K₂f).2 1).loss →
                    P_Z2_hi.loss ≤ ((bookOf K₂f).2 2).loss →
                    (∀ key : Reg, ∀ a z, z ∈ site.obs a →
                      LetterAttenuatedVelocityWindow live_both U a L₂_stage2 P_Z meshFine P₁_hi τ 0
                        keyOwner_both keyCenter_both keyScale_both key C_U z) →
                    (∀ key : Reg, ∀ a z, z ∈ site.obs a →
                      LetterAttenuatedVelocityWindow live_both V₂ a L₂_stage2 P_Z meshFine P_V2_hi τ 1
                        keyOwner_both keyCenter_both keyScale_both key (max C_Y C_P0) z) →
                    (∀ key : Reg, ∀ a z, z ∈ site.obs a →
                      LetterAttenuatedVelocityWindow live_both Z₂ a L₂_stage2 P_Z meshFine P_Z2_hi τ 2
                        keyOwner_both keyCenter_both keyScale_both key (max C_Z C_R) z) →
                    roomPaletteBound site φ_both tune_both G₂ coverXP_both ∧
                    (∀ c : Cuts,
                      let z := nativeGridCenter (origin c.val.1) coarse c.val.2
                      closedBall z (materialGridRadius n coarse) ⊆ site.obs c.val.1 →
                      ∀ l ∈ G₂.labels c, 2 ≤ l.support.card →
                      Nonempty (MaterialGridCarrierSource (q := q) live_both j β basis (rawRates 2) (kernels 2)
                        order₂ c.val.1 l z (materialGridRadius n coarse) fine
                        (materialCenterReserve site.amplitude samp.detLoss fee))) ∧
                    Nonempty (EnlargedDrivenStage site φ_both tune_both r m₀ G₂ win₀)) →
        PhysicalQuarticPacketSolve A centers s hs B.block g Fstar ((s : ℝ) * μ) r samp.β p := by
  intro cost₁ depthₛ order₀ order₁ order₂ N_R N_in0 N_in1 N_inR N_U N_P ratesₛ cutsₛ win pricesOf bookOf
    cellCount₀ src₀ rate₀ extra₀ middle₁ cellCount₁ src₁ rate₁ extra₁ K₁p mid₁p K₂ K₂f samp τ e fine L_A
    P_Y_hi P_Z_hi P_P_hi P_R_hi P_V2_hi P_Z2_hi C_Y C_Z C_R limit site live_L coarse meshFine L_std A_tight
    hamp origin U coverU hzeroU hleftLabelsU hleftU hpriceU hUatt_ord0 hUatt_NU
    CU CP LU LP C L' hCU hLU hCsum hLU' hLP' hmany hloss
    mean₀_stage0 hMean0_hi hStage0Oracles hStage1Oracles hStage2Producer
  obtain ⟨box, enough⟩ := exists_physicalGrid_box A site.center site.scale origin coarse
  let Cuts := (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
  let part := physicalGridPartition A site.center site.scale origin coarse box enough
  have hpartSpec := physicalGridPartition_spec A site.center site.scale origin coarse box enough
  let win₀ : Cuts → Set M := fun c =>
    { y : M | y ∈ (site.chart c.val.1).source ∧
      site.chart c.val.1 y ∈ closedBall (nativeGridCenter (origin c.val.1) coarse c.val.2)
        ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-samp.β)) }
  let last₁ := historyFineReturnBook middle₁ 1 extra₁
  have hinv := twoTierBaseCost_invariants n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
  have hlimSpec := (exists_twoBand_attenuated_entry_limit (q := q) j β basis A win r m₀ rawRates
    kernels cost₁ R_harm fixed₀_hi fixed₁_hi C_P C_M (rawCost₀.meanError 0) fraction
    J₂ N_Y N_Z N_R P₁_hi P_Y_hi P_Z_hi).choose_spec
  have hsiteFull : site.amplitude ≤
      ((exists_twoTier_full_entry_limit (q := q) j β basis A win r m₀ rawRates
        kernels cost₁ extra₀ extra₁ C_P fraction C_M (rawCost₀.meanError 0)).choose : ℝ) :=
    hamp.trans hlimSpec.1
  obtain ⟨hgain0Cap, hgain1Cap, hgainRStdCap, hgainRCap, hgramCap⟩ := hlimSpec.2.2 site.amplitude site.positive hamp
  have hfullSpec := (exists_twoTier_full_entry_limit (q := q) j β basis A win r m₀ rawRates
    kernels cost₁ extra₀ extra₁ C_P fraction C_M (rawCost₀.meanError 0)).choose_spec
  obtain ⟨hEK1p, hEmid1p, _, hEK2, hEK2f, hAK1p, hAmid1p, _, hAK2, hAK2f,
    hGate, _, hCMcap, hE0cap, hMeshAll⟩ := hfullSpec
  have hparEq := twoTier_same_sampling_eq (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hdom := twoTier_slot1_and_slot2_dominance (q := q) j β basis A win r m₀ rawRates cost₁ extra₀ extra₁ C_P
  have hmeshPack := hMeshAll site.amplitude site.positive hsiteFull coarse rfl
  have hmeshSize : (coarse : ℝ) ≤ 1 := hmeshPack.1
  have hcollar : 2 * materialGridRadius n coarse ≤ site.atlas.radius := hmeshPack.2.1
  have hfitsFine : Real.sqrt (site.amplitude ^ fine) ≤ (coarse : ℝ) := hmeshPack.2.2.1 fine (Or.inr rfl)
  have hdetAll := hmeshPack.2.2.2.1
  have hdetCross := hmeshPack.2.2.2.2
  have hord10 : order₁ ≤ order₀ := by
    dsimp only [order₀, order₁, quarticFeedbackSourceOrder, quarticFeedbackBase]
    simp only [Fin.val_zero, Fin.val_one]; omega
  have hord21 : order₂ ≤ order₁ := by
    dsimp only [order₁, order₂, quarticFeedbackSourceOrder, quarticFeedbackBase]
    simp only [Fin.val_one, Fin.val_two]; omega
  have hτnn : 0 ≤ τ := add_nonneg samp.beta_pos.le samp.eta_pos.le
  have hCY0 : 0 ≤ C_Y := zero_le_one.trans (le_max_left _ _)
  have hCZ0 : 0 ≤ C_Z := zero_le_one.trans (le_max_left _ _)
  have hCR0 : 0 ≤ C_R := zero_le_one.trans (le_max_left _ _)
  have hvelU₀_d0 : ∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₀ coarse ((bookOf cost₁).2 0) τ 0 z :=
    fun a z hz => (hUatt_ord0 (Sum.inl 0) a z hz).to_observedVelocityWindow
  have hvelU₁_d0 : ∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₁ coarse ((bookOf cost₁).2 0) τ 0 z :=
    fun a z hz => observedVelocityWindow_lower_order hord10 (hvelU₀_d0 a z hz)
  have hUatt_ord1_fine : ∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live_L U a order₁ P_Z meshFine ((bookOf cost₁).2 0) τ 0
        keyOwner_L keyCenter_L keyScale_L key C_U z :=
    fun key a z hz => (((hUatt_ord0 key a z hz).lower_order hord10).lower_moment (hPZY.trans hPYU)).mono_width hfitsFine
  have hUatt_in0 : ∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live_L U a N_in0 P_Y coarse P₁_hi τ 0
        keyOwner_L keyCenter_L keyScale_L key C_U z :=
    fun key a z hz => ((hUatt_NU key a z hz).lower_order ((le_max_left N_in0 N_inR).trans (le_max_right order₀ _))).lower_moment hPYU
  have hUatt_in1 : ∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live_L U a N_in1 P_Z coarse P₁_hi τ 0
        keyOwner_L keyCenter_L keyScale_L key C_U z :=
    fun key a z hz => ((hUatt_in0 key a z hz).lower_order (by dsimp only [N_in0, N_in1]; omega)).lower_moment hPZY
  have hUatt_inR_fine : ∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live_L U a N_inR P_Z meshFine P₁_hi τ 0
        keyOwner_L keyCenter_L keyScale_L key C_U z :=
    fun key a z hz => (((hUatt_NU key a z hz).lower_order ((le_max_right N_in0 N_inR).trans (le_max_right order₀ _))).lower_moment (hPZY.trans hPYU)).mono_width hfitsFine
  have hvelU₂_fine : ∀ a z, z ∈ site.obs a → live_L.observedVelocityWindow U a order₂ meshFine ((bookOf cost₁).2 0) τ 0 z :=
    fun a z hz => ((hUatt_ord1_fine (Sum.inl 0) a z hz).lower_order hord21).to_observedVelocityWindow
  have hinjCuts : Injective (fun c : Cuts => (c.val.1, c.val.2)) := fun c₁ c₂ h => by
    apply Subtype.ext; exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  -- 1. Stage 0 (`G₀ = secondPriceGrid`) + attenuated `Y_w` at `(N_Y, P_Y)` + non-circular support decomp
  let G₀ := secondPriceGrid live_L U coverU (fun c : Cuts => c.val.1) part
    (physicalGridPartition_in_chart live_L origin coarse box enough)
  have hG₀spec := RegisteredGridSpectrum.on_rooms_spec live_L U U U 0 coverU.hasLetterOrder
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun c : Cuts => c.val.1) part (physicalGridPartition_in_chart live_L origin coarse box enough)
  obtain ⟨hrooms₀, hpartWin₀, hcarrier0, ⟨pkg₀⟩⟩ := hStage0Oracles box enough
  obtain ⟨A₀, _, hA₀ord, hA₀car, hYsingle, hYmulti, hleftY, hvelY₁_d0, hvelY₂_fine, hYatt_NY, hPYLoss⟩ :=
    tb_attenuated_stage0 (q := q) j β basis site φ_L tune_L r m₀ rawRates kernels (hstable 0)
      cost₁ hLcnt (le_of_eq (hinv.2.2.2.1 0)) (le_of_eq (hinv.2.2.2.2.1 0)) hfee (hinv.2.2.2.2.2 0)
      R_harm fixed₀_hi fixed₁_hi C_P fraction N_Y P₁_hi meanRate₀_hi hP1Loss hMean0Loss
      keyOwner_L keyCenter_L keyScale_L P_Y R_key0 hCU0 origin coarse (fun c : Cuts => c.val.2) coverU
      hleftLabelsU hCU hLU hmany G₀ win₀ mean₀_stage0 pkg₀ hloss rfl rfl hmeshSize hfitsFine
      hcarry hcollar hdetAll (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteFull coeff gain hc hg)
      hAK1p (hsiteFull.trans hEK1p) hgain0Cap hinjCuts hpartSpec.2.2.1
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun c => by
        change G₀.palette c = U.occupiedLetters (tsupport (part c))
        simpa [occupiedFeedbackPalette] using (hG₀spec.2.2 c).2)
      hpartWin₀ hrooms₀ hcarrier0 hvelU₀_d0 hUatt_in0 hMean0_hi
  -- 2. Stage 1 (`G₁ = thirdPriceGrid`, zero-mean) + attenuated `Z_w` at `(N_Z, P_Z)` + non-circular support decomp
  let G₁ := thirdPriceGrid live_L U A₀.output coverU hA₀ord (fun c : Cuts => c.val.1) part
    (physicalGridPartition_in_chart live_L origin coarse box enough)
  have hG₁spec := RegisteredGridSpectrum.on_rooms_spec live_L U A₀.output U 1 coverU.hasLetterOrder
    (fun _ => hA₀ord) (fun h => absurd h (by decide))
    (fun c : Cuts => c.val.1) part (physicalGridPartition_in_chart live_L origin coarse box enough)
  obtain ⟨hrooms₁, hcarrier1, ⟨pkg₁⟩⟩ :=
    hStage1Oracles box enough A₀.output hA₀ord hleftY hA₀car hYsingle hYmulti hPYLoss hYatt_NY
  have hYatt_in1 : ∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live_L A₀.output a N_in1 P_Z coarse P_Y_hi τ 1
        keyOwner_L keyCenter_L keyScale_L key C_Y z :=
    fun key a z hz => ((hYatt_NY key a z hz).lower_order hNZY).lower_moment hPZY
  obtain ⟨A₁, _, hA₁ord, hA₁car, hZsingle, hZmulti, hleftZ, hvelZ₂_fine, hZatt_NZ, hPZLoss⟩ :=
    tb_attenuated_stage1 (q := q) j β basis site φ_L tune_L r m₀ rawRates kernels (hstable 1)
      cost₁ hLcnt (le_of_eq (hinv.2.2.2.1 1)) (le_of_eq (hinv.2.2.2.2.1 1)) hfee (hinv.2.2.2.2.2 1)
      R_harm fixed₀_hi fixed₁_hi C_P fraction N_Z P₁_hi P_Y_hi hP1Loss
      keyOwner_L keyCenter_L keyScale_L P_Z R_key1 hCU0 hCY0 origin coarse (fun c : Cuts => c.val.2) coverU
      hzeroU hleftLabelsU hCU hLU hmany hPYLoss A₀ hleftY G₁ win₀ pkg₁ hloss rfl rfl hmeshSize hfitsFine
      hcarry hcollar hdetAll (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteFull coeff gain hc hg)
      hAmid1p (hsiteFull.trans hEmid1p) hgain1Cap hinjCuts hpartSpec.2.2.1
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun c => by
        change G₁.palette c = U.occupiedLetters (tsupport (part c)) ∪ A₀.output.occupiedLetters (tsupport (part c))
        simpa [occupiedFeedbackPalette] using (hG₁spec.2.2 c).2)
      hpartWin₀ hrooms₁ hcarrier1 hvelU₁_d0 hvelY₁_d0 hUatt_in1 hYatt_in1
  -- 3. Global unit `ForcingJet J₂ coarse` on `A_tight⁻¹ • E_40`!
  have hgramLoss : (quarticGramSeedRate J₂ P₁_hi P_Y_hi P_Z_hi 2).loss ≤ L_std :=
    twoTier_highOrder_gram_loss_le (q := q) j β basis A win r m₀ rawRates cost₁ J₂ hP1Loss hPYLoss hPZLoss
  have hTunitJet : ∀ o : «ι», ForcingJet J₂ coarse (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) (smulSymTensor A_tight⁻¹ (mixedFourthZeroTensor live_L U A₀.output A₁.output)).val) 1 :=
    smul_mixedFourthZeroTensor_forcingJet_at_coarse site φ_L tune_L U A₀.output A₁.output coverU hzeroU
      J₂ coarse P₁_hi P_Y_hi P_Z_hi hτnn L_std
      (fun a z hz => ((hUatt_in1 (Sum.inl 0) a z hz).lower_order (by dsimp only [N_in1]; omega)).to_observedVelocityWindow)
      (fun a z hz => ((hYatt_in1 (Sum.inl 0) a z hz).lower_order (by dsimp only [N_in1]; omega)).to_observedVelocityWindow)
      (fun a z hz => letterAttenuatedVelocityWindow_to_modeVelocityWindow ((hZatt_NZ (Sum.inl 0) a z hz).lower_order hJ₂Z))
      hgramLoss hgramCap
  -- 4. Stage-2 Band-1 producer returning `(φ_R, tune_R, keyOwner_R, keyCenter_R, keyScale_R, P₀, coverP₀, mean₀_R, ...)`
  obtain ⟨φ_R, tune_R, keyOwner_R, keyCenter_R, keyScale_R, P₀, V₀, Z₀, coverP₀, K_P0, L_P0, ε₀,
    hKP0, hKP0_11, hLP0, hLP0_11, hε₀, hP₀mean, hP₀imag, hP₀right, hrightP₀, hroomU_both, hroomP₀,
    hMarginP₀, hP₀att1, hP₀attNP, mean₀_R, hval₀, hcarrierR, hstage2Oracles⟩ :=
    hStage2Producer box enough A₀.output A₁.output hA₀ord hA₁ord hleftY hleftZ hA₀car hYsingle hYmulti hA₁car hZsingle hZmulti hTunitJet
  let φ_both := mergeLeftRightPhases φ_L φ_R
  let tune_both := mergeLeftRightWaves tune_L tune_R
  let keyOwner_both := mergeLeftRightKeys keyOwner_L keyOwner_R
  let keyCenter_both := mergeLeftRightKeys keyCenter_L keyCenter_R
  let keyScale_both := mergeLeftRightKeys keyScale_L keyScale_R
  let live_both := site.withMaterialPhases φ_both tune_both
  let coverU_both := cover_withMaterialPhases_transport site φ_L φ_both tune_L tune_both coverU
  let coverXP_both := enlargePrimaryCover live_both coverU_both C L' hCU hLU
  let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
  let coverP := scalePrimaryCover live_both coverP₀ (Real.sqrt A_tight)
  have hPmean : P.weight.mean = 0 := scaleMixedWeight_mean_zero P₀ (Real.sqrt A_tight) hP₀mean
  -- 5. Transport left-register attenuated & standard windows to `live_both` (at `P_Z`) and promote `P₀ → P`
  have hUatt1_both : ∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live_both U a order₁ P_Z meshFine ((bookOf K₂).2 0) τ 0
        keyOwner_both keyCenter_both keyScale_both key C_U z := fun key a z hz => by
    rw [hdom.1]
    exact letterAttenuatedVelocityWindow_mergeLeftRight_left site φ_L φ_R tune_L tune_R U hleftLabelsU
      a order₁ P_Z meshFine ((bookOf cost₁).2 0) τ 0 keyOwner_L keyOwner_R keyCenter_L keyCenter_R
      keyScale_L keyScale_R hCU0 z (fun k => hUatt_ord1_fine k a z hz) key
  have hUatt_inR_both : ∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live_both U a N_inR P_Z meshFine P₁_hi τ 0
        keyOwner_both keyCenter_both keyScale_both key C_U z := fun key a z hz =>
    letterAttenuatedVelocityWindow_mergeLeftRight_left site φ_L φ_R tune_L tune_R U hleftLabelsU
      a N_inR P_Z meshFine P₁_hi τ 0 keyOwner_L keyOwner_R keyCenter_L keyCenter_R
      keyScale_L keyScale_R hCU0 z (fun k => hUatt_inR_fine k a z hz) key
  have hUatt_L2_both : ∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live_both U a L₂_stage2 P_Z meshFine P₁_hi τ 0
        keyOwner_both keyCenter_both keyScale_both key C_U z := fun key a z hz =>
    (hUatt_inR_both key a z hz).lower_order (by dsimp only [N_inR, N_R]; omega)
  have hYatt_L2_both : ∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live_both A₀.output a L₂_stage2 P_Z meshFine P_Y_hi τ 1
        keyOwner_both keyCenter_both keyScale_both key C_Y z := fun key a z hz =>
    letterAttenuatedVelocityWindow_mergeLeftRight_left site φ_L φ_R tune_L tune_R A₀.output hleftY
      a L₂_stage2 P_Z meshFine P_Y_hi τ 1 keyOwner_L keyOwner_R keyCenter_L keyCenter_R
      keyScale_L keyScale_R hCY0 z (fun k => (((hYatt_NY k a z hz).lower_order (by omega)).lower_moment hPZY).mono_width hfitsFine) key
  have hZatt_L2_both : ∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live_both A₁.output a L₂_stage2 P_Z meshFine P_Z_hi τ 2
        keyOwner_both keyCenter_both keyScale_both key C_Z z := fun key a z hz =>
    letterAttenuatedVelocityWindow_mergeLeftRight_left site φ_L φ_R tune_L tune_R A₁.output hleftZ
      a L₂_stage2 P_Z meshFine P_Z_hi τ 2 keyOwner_L keyOwner_R keyCenter_L keyCenter_R
      keyScale_L keyScale_R hCZ0 z (fun k => ((hZatt_NZ k a z hz).lower_order hL₂Z).mono_width hfitsFine) key
  have hPatt1_pack := twoTier_attenuated_scale_P (q := q) j β basis site φ_both tune_both r m₀ rawRates
    cost₁ extra₀ extra₁ C_P rfl P₀ hP₀imag order₁ P_Z ⟨C_P, cost₁.primary.loss⟩ le_rfl
    keyOwner_both keyCenter_both keyScale_both hCP0 hP₀att1
  have hPatt1_both : ∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live_both P a order₁ P_Z meshFine ((bookOf K₂).2 1) τ 1
        keyOwner_both keyCenter_both keyScale_both key C_P0 z := fun key a z hz => by
    have h1 := hPatt1_pack.2 key a z hz
    have hrateEq : (⟨C_P, cost₁.primary.loss⟩ : ForcingSeedRate).times
        ⟨1, twoTierTightLoss (q := q) j β basis site.atlas ⟨site.window, site.closed, site.inside⟩ r m₀ rawRates cost₁⟩ =
        ⟨C_P, twoTierAuxPrimaryLoss (q := q) j β basis A win r m₀ rawRates cost₁⟩ := by
      change ({ coefficient := C_P * 1,
                loss := cost₁.primary.loss + twoTierTightLoss (q := q) j β basis A win r m₀ rawRates cost₁ } : ForcingSeedRate) =
        ⟨C_P, cost₁.primary.loss + twoTierTightLoss (q := q) j β basis A win r m₀ rawRates cost₁⟩
      rw [mul_one]
    rw [hrateEq] at h1
    exact h1.mono_rate hCP0 hτnn hdom.2.2.2.2.2.2.2.1 hdom.2.2.2.2.2.2.2.2.1
  have hPattNP_pack := twoTier_attenuated_scale_P (q := q) j β basis site φ_both tune_both r m₀ rawRates
    cost₁ extra₀ extra₁ C_P rfl P₀ hP₀imag N_P P_Z P_P0_hi hPP0Loss
    keyOwner_both keyCenter_both keyScale_both hCP0 hP₀attNP
  have hPPLoss : P_P_hi.loss ≤ ((bookOf K₂).2 1).loss := hPattNP_pack.1
  have hPatt_inR_both : ∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live_both P a N_inR P_Z meshFine P_P_hi τ 1
        keyOwner_both keyCenter_both keyScale_both key C_P0 z := fun key a z hz =>
    (hPattNP_pack.2 key a z hz).lower_order (le_max_right order₁ N_inR)
  have hPatt_L2_both : ∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live_both P a L₂_stage2 P_Z meshFine P_P_hi τ 1
        keyOwner_both keyCenter_both keyScale_both key C_P0 z := fun key a z hz =>
    (hPatt_inR_both key a z hz).lower_order (by dsimp only [N_inR, N_R]; omega)
  -- 6. Cross-Stage `A_R` on `live_both` (`K₂`) with BOTH standard `order₂` and high-order `(L₂_stage2, P_Z)` attenuated windows!
  have hP1Loss_K2 : P₁_hi.loss ≤ ((bookOf K₂).2 0).loss := by
    rw [hdom.1]; exact hP1Loss
  obtain ⟨A_R, _, hRmean, hRright, hRord, hRcar, hvelR_2, hRatt_L2, hPRLoss⟩ :=
    tb_attenuated_cross (q := q) j β basis site φ_both tune_both r m₀ rawRates K₂
      (kernels 1) (hstable 1) (le_of_eq (hinv.2.2.2.1 1)) (le_of_eq (hinv.2.2.2.2.1 1))
      origin coarse box enough U P coverU_both coverP
      hzeroU hPmean hleftU hrightP₀ CU CP LU LP C L' hroomU_both hroomP₀ hCU hLU hCsum hLU' hLP'
      hmany fraction (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteFull coeff gain hc hg)
      hcarry hmeshSize hcollar hfee (hinv.2.2.2.2.2 1) N_R P₁_hi P_P_hi
      keyOwner_both keyCenter_both keyScale_both P_Z hCU0 hCP0
      hloss hAK2 (hsiteFull.trans hEK2) rfl hfitsFine hgainRStdCap hgainRCap hP1Loss_K2 hPPLoss
      hdetCross hcarrierR hUatt1_both hPatt1_both hUatt_inR_both hPatt_inR_both
  -- 7. Appended attenuated windows on `V₂ = Y_w + P` and `Z₂ = Z_w + R` at `(L₂_stage2, P_Z)` (loss-bounded by `K₂f`!)
  let V₂ := appendMixedWeight A₀.output P
  let Z₂ := appendMixedWeight A₁.output A_R.output
  let hV₂ord : V₂.hasLetterOrder 2 :=
    hasLetterOrder_append_mono hA₀ord coverP.hasLetterOrder le_rfl (by decide)
  let hZ₂ord : Z₂.hasLetterOrder 3 :=
    hasLetterOrder_append_mono hA₁ord hRord le_rfl le_rfl
  have hV2att_L2 : ∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live_both V₂ a L₂_stage2 P_Z meshFine P_V2_hi τ 1
        keyOwner_both keyCenter_both keyScale_both key (max C_Y C_P0) z := fun key a z hz =>
    (hYatt_L2_both key a z hz).append hPmean hτnn hCY0 hCP0 (hPatt_L2_both key a z hz)
  have hZ2att_L2 : ∀ key : Reg, ∀ a z, z ∈ site.obs a →
      LetterAttenuatedVelocityWindow live_both Z₂ a L₂_stage2 P_Z meshFine P_Z2_hi τ 2
        keyOwner_both keyCenter_both keyScale_both key (max C_Z C_R) z := fun key a z hz =>
    (hZatt_L2_both key a z hz).append hRmean hτnn hCZ0 hCR0 (hRatt_L2 key a z hz)
  have hP1Loss_K2f : P₁_hi.loss ≤ ((bookOf K₂f).2 0).loss := by rw [hdom.2.1]; exact hP1Loss
  have hPV2Loss_K2f : P_V2_hi.loss ≤ ((bookOf K₂f).2 1).loss := by
    have hY_mid : P_Y_hi.loss ≤ ((bookOf middle₁).2 1).loss :=
      hPYLoss.trans_eq (att_historyFineReturnBook_loss_eq (q := q) j β basis A win r m₀ rawRates cost₁ 0 extra₀ 1).2.symm
    have hP_K2f : P_P_hi.loss ≤ ((bookOf K₂f).2 1).loss :=
      hPPLoss.trans_eq (congrArg ForcingSeedRate.loss hdom.2.2.1)
    have hY_K2f : P_Y_hi.loss ≤ ((bookOf K₂f).2 1).loss :=
      (hY_mid.trans hdom.2.2.2.2.2.2.1).trans_eq (congrArg ForcingSeedRate.loss hdom.2.2.1.symm)
    exact max_le hY_K2f hP_K2f
  have hPZ2Loss_K2f : P_Z2_hi.loss ≤ ((bookOf K₂f).2 2).loss := by
    have hZ_mid : P_Z_hi.loss ≤ ((bookOf middle₁).2 2).loss :=
      hPZLoss.trans_eq (att_historyFineReturnBook_loss_eq (q := q) j β basis A win r m₀ rawRates cost₁ 0 extra₀ 2).2.symm
    have hZ_last : P_Z_hi.loss ≤ ((bookOf last₁).2 2).loss :=
      hZ_mid.trans_eq (att_historyFineReturnBook_loss_eq (q := q) j β basis A win r m₀ rawRates middle₁ 1 extra₁ 2).2.symm
    exact max_le (hZ_last.trans ((le_max_left _ _).trans hdom.2.2.2.2.2.2.2.2.2.2.2.2))
      (hPRLoss.trans ((le_max_right _ _).trans hdom.2.2.2.2.2.2.2.2.2.2.2.2))
  -- 8. Standard `order₂` fine velocity windows on `(U, V₂, Z₂)` for `K₂f`
  have hvelU₂_both : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow U a order₂ meshFine ((bookOf K₂f).2 0) τ 0 z := fun a z hz => by
    rw [hdom.2.1]
    exact (observedVelocityWindow_mergeLeftRight_left site φ_L φ_R tune_L tune_R
      U hleftLabelsU a order₂ meshFine ((bookOf cost₁).2 0) τ 0 z).2 (hvelU₂_fine a z hz)
  have hvelY₂_both : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow A₀.output a order₂ meshFine ((bookOf middle₁).2 1) τ 1 z := fun a z hz =>
    (observedVelocityWindow_mergeLeftRight_left site φ_L φ_R tune_L tune_R
      A₀.output hleftY a order₂ meshFine ((bookOf middle₁).2 1) τ 1 z).2 (hvelY₂_fine a z hz)
  have hvelZ₂_both : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow A₁.output a order₂ meshFine ((bookOf last₁).2 2) τ 2 z := fun a z hz =>
    (observedVelocityWindow_mergeLeftRight_left site φ_L φ_R tune_L tune_R
      A₁.output hleftZ a order₂ meshFine ((bookOf last₁).2 2) τ 2 z).2 (hvelZ₂_fine a z hz)
  have hvelP₀_2 : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow P₀ a order₂ meshFine ⟨C_P, cost₁.primary.loss⟩ τ 0 z := fun a z hz =>
    ((hP₀att1 (Sum.inl 0) a z hz).lower_order hord21).to_observedVelocityWindow
  have hvelYP_2 : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow V₂ a order₂ meshFine ((bookOf K₂f).2 1) τ 1 z :=
    (twoTier_rescaled_P_and_YP_velocity (q := q) j β basis site φ_both tune_both r m₀ rawRates
      cost₁ extra₀ extra₁ C_P rfl A₀.output P₀ hP₀mean hP₀imag order₂ hvelY₂_both hvelP₀_2).2
  have hvelZR_2 : ∀ a z, z ∈ site.obs a →
      live_both.observedVelocityWindow Z₂ a order₂ meshFine ((bookOf K₂f).2 2) τ 2 z := fun a z hz =>
    observedVelocityWindow_mono_rate hdom.2.2.2.2.2.2.2.2.2.2.2.1 hdom.2.2.2.2.2.2.2.2.2.2.2.2 hτnn
      (observedVelocityWindow_append live_both A₁.output A_R.output hRmean a order₂ meshFine
        ((bookOf last₁).2 2) ((bookOf K₂).2 2) hτnn 2 z (hvelZ₂_both a z hz) (hvelR_2 a z hz))
  -- 9. Stage-2 `mean₂`, `A_{U_4}`, and final `PhysicalQuarticPacketSolve` inside the `16`-book!
  have hT_eq : smulSymTensor A_tight⁻¹ (mixedFourthZeroTensor live_L U A₀.output A₁.output) =
      smulSymTensor A_tight⁻¹ (mixedFourthZeroTensor live_both U A₀.output A₁.output) :=
    congrArg (smulSymTensor A_tight⁻¹)
      (mixedFourthZeroTensor_mergeLeftRight site φ_L φ_R tune_L tune_R U A₀.output A₁.output
        hleftLabelsU hleftY hleftZ).symm
  obtain ⟨mean₀_both, hveq₀⟩ := transport_demand_meanData_value (q := q) j β basis site φ_both tune_both
    r m₀ rawRates rawCost₀ P₀ V₀ Z₀ 0 hT_eq mean₀_R
  have hval₀_both : ∀ a z, z ∈ live_both.obs a →
      site.amplitude * mean₀_both.value a z ≤
        (C_M : ℝ) * (site.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ)) := fun a z hz => by
    rw [hveq₀ a z]; exact hval₀ a z hz
  let mean₂ : MaterialGridMeanData (q := q) j β basis site φ_both tune_both r m₀ rawRates K₂f U V₂ Z₂ 2 :=
    twoTier_stage2_meanData_of_aux (q := q) j β basis site φ_both tune_both r m₀ rawRates
      cost₁ rawCost₀ extra₀ extra₁ C_P C_M
      (le_of_eq (hinv.2.2.2.1 2).symm) (le_of_eq (hinv.2.2.2.2.1 2).symm) rfl
      U A₀.output P₀ A₁.output A_R.output V₀ Z₀
      hleftLabelsU hleftY hP₀right hP₀mean hP₀imag hRright hRmean
      (hCMcap site.amplitude site.positive hsiteFull)
      (hE0cap site.amplitude site.positive hsiteFull)
      mean₀_both hval₀_both
  let G₂ := fourthPriceGrid live_both U V₂ Z₂ coverU_both hV₂ord hZ₂ord
    (fun c : Cuts => c.val.1) part (physicalGridPartition_in_chart live_both origin coarse box enough)
  obtain ⟨hrooms₂, hcarrier2, ⟨pkg₂⟩⟩ :=
    hstage2Oracles A_R.output hRord hRmean hRright hRcar
      hP1Loss_K2f hPV2Loss_K2f hPZ2Loss_K2f hUatt_L2_both hV2att_L2 hZ2att_L2
  obtain ⟨A_U4⟩ := att_stage2_split_enlarged (q := q) j β basis site φ_both tune_both r m₀ rawRates
    kernels (hstable 2) K₂f samp hparEq.2.2.2.2
    (le_of_eq (hinv.2.2.2.1 2)) (le_of_eq (hinv.2.2.2.2.1 2)) hfee (hinv.2.2.2.2.2 2)
    G₂ win₀ mean₂ pkg₂ coverXP_both hrooms₂ hmany hloss
    (fun coeff gain hc hg => hGate site.amplitude site.positive hsiteFull coeff gain hc hg)
    hAK2f rfl fraction (hsiteFull.trans hEK2f) hpartSpec.2.2.1 origin coarse (fun c : Cuts => c.val.2)
    (fun _ => rfl) (fun _ => rfl) hcarry hmeshSize hcollar hfitsFine hdetAll hcarrier2
    hvelU₂_both hvelYP_2 hvelZR_2
  have hsc := twoTier_tightScale_bounds (q := q) j β basis site r m₀ rawRates cost₁ extra₀ extra₁ C_P rfl
  exact physicalQuarticPacketSolve_of_twoScaleWeights A B centers s hs g Fstar smooth μ hμ hμ₁ r
    samp p windows U.weight A₀.output.weight P₀.weight A₁.output.weight A_R.output.weight A_U4.output.weight
    hP₀imag (c_scale := Real.sqrt A_tight)
    (K_X := 1) (L_X := 1) (K_Y := 5) (L_Y := 5) (K_P0 := K_P0) (L_P0 := L_P0) (ε₀ := ε₀)
    (B_vel := 1) (loss_c := (twoTierTightLoss (q := q) j β basis A win r m₀ rawRates cost₁ : ℝ) * τ) (B_err := 1)
    (K_Z := 5) (L_Z := 5) (K_R := 5) (L_R := 5) (K_U := 5) (L_U := 5) (K_tot := 16) (E_tot := 16)
    hKP0 hLP0 zero_le_one hsc.2.2.2.1 (hsc.2.2.2.2.1 ε₀ hε₀) hsc.2.2.2.2.2.1 (by norm_num)
    ⟨by norm_num, by linarith, by norm_num, by norm_num⟩
    ⟨by norm_num, by linarith, by norm_num, by norm_num⟩
    hbook16 hpriceU
    (att_quarticWeightPrices_of_stage (q := q) j β basis hm A₀)
    hMarginP₀
    (att_quarticWeightPrices_of_stage (q := q) j β basis hm A₁)
    (att_quarticWeightPrices_of_stage (q := q) j β basis hm A_R)
    (att_quarticWeightPrices_of_stage (q := q) j β basis hm A_U4)

end AttenuatedClosure

#print axioms letterAttenuatedVelocityWindow_scale_prior
#print axioms letterAttenuatedVelocityWindow_to_modeVelocityWindow
#print axioms letterAttenuatedVelocityWindow_mergeLeftRight_left
#print axioms enlargedBand0AttenuatedHarmonicReceipts_lower_order
#print axioms twoTier_attenuated_scale_P
#print axioms exists_twoBand_attenuated_entry_limit
#print axioms physicalQuarticPacketSolve_of_twoBand_attenuated_driven

end CriticalEmbedding.Feedback.Neon2AttenuatedDrivenClosure
