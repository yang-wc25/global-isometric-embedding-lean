import CriticalEmbedding.Feedback.Neon2WeightedHermiteClosure
import CriticalEmbedding.Feedback.Neon2AttenuatedDrivenClosure

/-!
# Weighted Hermite Stage Adapter (`Neon2MainHermiteAdapter`)

Ultra-lightweight zero-`Coefficients/` connector bridging W3's `Neon2WeightedHermiteClosure`
(`raw_driven_weighted_ownerSolve_of_room_and_folded_source`,
`weighted_driven_harmonic_complete_split_package`,
`weighted_driven_enlarged_band0_attenuated_receipts`) directly into the exact stage oracle types
consumed by `Neon2AttenuatedDrivenClosure.physicalQuarticPacketSolve_of_twoBand_attenuated_driven`:

1. **`exists_weighted_hermite_stage_caps`**:
   Pure pre-state cap builder returning `(K_slow, C_err, stageCap)` (`stageCap ≤ entryCap`, `≤ 1`)
   that simultaneously discharges `hmovGate` and `herrGate` of
   `weighted_driven_harmonic_complete_split_package` for ANY stage `i : Fin 3`, using W3's
   unconditional `late_exponent_unconditional_lower` and `physicalSamplingParameters_stage_total_fee`.
2. **`enlargedDrivenStage_of_weighted_hermite`**:
   Packs `weighted_driven_harmonic_complete_split_package` directly into `EnlargedDrivenStage`
   (used for Stage 2 `G₂`).
3. **`enlargedBand0AttenuatedStage_of_weighted_hermite`**:
   Packs `weighted_driven_harmonic_complete_split_package` +
   `weighted_driven_enlarged_band0_attenuated_receipts` + `RawDrivenOwnerSolve.orientedMode_fields`
   directly into `EnlargedBand0AttenuatedStage` (used for Stage 0 `G₀` and Stage 1 `G₁`, matching
   `fixed_hi = prestateHarmonicFixedOfOrder grade_hi freq K_slow` and `twoBandDrivenGrowth = prestateDrivenGrowth`).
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

namespace CriticalEmbedding.Feedback.Neon2MainHermiteAdapter

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2LeftRightPhases
open CriticalEmbedding.Feedback.Neon2LocalOffsetPrices
open CriticalEmbedding.Feedback.Neon2DelayedHermiteSlotSolver
open CriticalEmbedding.Feedback.Neon2WeightedHermiteClosure
open CriticalEmbedding.Feedback.Neon2TwoBandDrivenClosure
open CriticalEmbedding.Feedback.Neon2AttenuatedDrivenClosure

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section HermiteStageAdapters

universe uM uI uHost

variable {n q : ℕ} {M : Type uM} {«ι» : Type uI}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype «ι»] [DecidableEq «ι»]
  {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M

private lemma rpow_absorb_cap {A e : ℝ} (hA : 0 ≤ A) (he : 0 < e) :
    ∃ c : Pos, (c : ℝ) ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ (c : ℝ) → A * h ^ e ≤ 1 := by
  have hA1 : 0 < A + 1 := by linarith only [hA]
  let cVal : ℝ := (A + 1)⁻¹ ^ e⁻¹
  have hcPos : 0 < cVal := Real.rpow_pos_of_pos (inv_pos.mpr hA1) _
  have hc1 : cVal ≤ 1 :=
    Real.rpow_le_one (inv_nonneg.mpr hA1.le) (inv_le_one_of_one_le₀ (by linarith only [hA])) (inv_nonneg.mpr he.le)
  refine ⟨⟨cVal, hcPos⟩, hc1, fun h hh hle => ?_⟩
  have hp : h ^ e ≤ (A + 1)⁻¹ := by
    calc
      h ^ e ≤ cVal ^ e := Real.rpow_le_rpow hh.le hle he.le
      _ = (A + 1)⁻¹ ^ (e⁻¹ * e) := by dsimp only [cVal]; rw [← Real.rpow_mul (inv_nonneg.mpr hA1.le)]
      _ = (A + 1)⁻¹ := by rw [inv_mul_cancel₀ he.ne', Real.rpow_one]
  calc
    A * h ^ e ≤ (A + 1) * (A + 1)⁻¹ := mul_le_mul (by linarith only [hA]) hp (Real.rpow_nonneg hh.le _) hA1.le
    _ = 1 := mul_inv_cancel₀ hA1.ne'

/-- **Unconditional Positive Error Exponent for `herrGate`**:
For every `costBook` and every stage `i : Fin 3`, the shifted late exponent
`γ_err - 9 / 8 - prices.primaryCount.loss * (par.β + par.η) - ((n : ℝ) + 0) * par.β`
is strictly positive (`> 0`). -/
theorem weighted_hermite_errGate_exp_pos
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (i : Fin 3)
    (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts) :
    let depthG := nativeGridFeedbackDepth n r
    let depth := 2 * depthG + 1
    let par := pricedGridParameters (κ := Reg) (q := q) j dual basis atlas win r m₀ rawRates costBook
    let rates := fun t : Fin 3 ↦ (rawRates t).buffered
    let prices := costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j dual basis m₀ depthG rates prices (nativeGridCountRate «ι» n)
    let src := (book.1 i).positiveRate
    let γ_err := registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
      (3 * (i.val : ℝ) / 2) * (1 / 16 : ℝ)
    0 < γ_err - 9 / 8 - (prices.primaryCount.loss : ℝ) * (par.β + par.η) - ((n : ℝ) + 0) * par.β := by
  intro depthG depth par rates prices book src γ_err
  have hγ := late_exponent_unconditional_lower par (rfl : depth = 2 * depthG + 1)
  have he_le : blockExponent r ≤ 1 / 32768 := blockExponent_le r
  have hτ0 : 0 ≤ par.β + par.η := add_nonneg par.beta_pos.le par.eta_pos.le
  let inv := nativeGridParameterLoss (κ := Reg) («ι» := «ι») (q := q) (M := M)
    j dual basis r m₀ rates prices (nativeGridCountRate «ι» n)
  let Ktot := feedbackLossTotal Finset.univ inv
  have hK0 : 0 ≤ Ktot := feedbackLossTotal_nonneg _ _
  have hLsum_le : ((prices.primaryCount.loss : ℝ) + (src.loss : ℝ)) ≤ Ktot := by
    apply le_trans _ (feedbackLossTotal_term Finset.univ inv (Finset.mem_univ i))
    dsimp only [inv, nativeGridParameterLoss]
    have hsl : (src.loss : ℝ) = ((book.1 i).loss : ℝ) := rfl
    have h1le : (1 : ℝ) ≤ ((i.val + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i.val + 2 by omega)
    rw [hsl]; nlinarith only [h1le, prices.primaryCount.loss.property]
  have hLfee : ((prices.primaryCount.loss : ℝ) + (src.loss : ℝ)) * (par.β + par.η) ≤ blockExponent r / 160 :=
    (mul_le_mul_of_nonneg_right hLsum_le hτ0).trans (physicalSamplingParameters_stage_total_fee n r Ktot hK0)
  have hnβ : (n : ℝ) * par.β ≤ blockExponent r / 160 := by
    have hdet := par.determinant_loss
    unfold physicalFeedbackMargin at hdet
    have hη0 : 0 ≤ par.η := par.eta_pos.le
    have hn0 : 0 ≤ (n : ℝ) * par.β := mul_nonneg (Nat.cast_nonneg n) par.beta_pos.le
    linarith only [hdet, hη0, hn0]
  have hi_le : (i.val : ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
  have hadd : ((prices.primaryCount.loss : ℝ) + (src.loss : ℝ)) * (par.β + par.η) =
      (prices.primaryCount.loss : ℝ) * (par.β + par.η) + (src.loss : ℝ) * (par.β + par.η) := add_mul _ _ _
  dsimp only [γ_err]
  linarith only [hγ, he_le, hLfee, hnβ, hi_le, hadd]

/-- **Pure Pre-State Weighted Hermite Gate Cap (`exists_weighted_hermite_stage_caps`)**:
Shrinks the `entryCap` of `raw_driven_weighted_ownerSolve_of_room_and_folded_source` into a single
pure pre-state `stageCap : Pos` (`≤ entryCap`, `≤ 1`) that simultaneously discharges BOTH `hmovGate`
and `herrGate` of `weighted_driven_harmonic_complete_split_package` for any `site` matching
`(atlas, win)`! -/
theorem exists_weighted_hermite_stage_caps
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (atlas : BufferedScalarAtlas «ι» n M) (win : MixedPriceGeometry atlas)
    (r m₀ : ℕ) (i : Fin 3)
    (rawRates : Fin 3 → MixedInverseRates) (costBook : NativeGridSeedCosts)
    (R_harm : ℝ≥0) (freq K_slow C_err : ℝ≥0) (entryCap : Pos) :
    let depthG := nativeGridFeedbackDepth n r
    let depth := 2 * depthG + 1
    let grade₀ := quarticFeedbackBase m₀ depthG i
    let par := pricedGridParameters (κ := Reg) (q := q) j dual basis atlas win r m₀ rawRates costBook
    let rates := fun t : Fin 3 ↦ (rawRates t).buffered
    let prices := costBook.physicalAtlasPrices atlas win.window win.closed win.inside r m₀
    let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M)
      j dual basis m₀ depthG rates prices (nativeGridCountRate «ι» n)
    let src := (book.1 i).positiveRate
    let γ_err := registeredTerminalLateExponent par depth - (src.loss : ℝ) * (par.β + par.η) -
      (3 * (i.val : ℝ) / 2) * (1 / 16 : ℝ)
    ∃ stageCap : Pos, (stageCap : ℝ) ≤ (entryCap : ℝ) ∧ (stageCap : ℝ) ≤ 1 ∧
      ∀ (site : MixedPhysicalSite Reg «ι» n M),
        site.atlas = atlas → site.window = win.window →
        site.amplitude ≤ (stageCap : ℝ) →
        let cntCoeff := enlargedCellCountCoeff «ι» n R_harm prices.primaryCount * (1 : ℝ)
        let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
        let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
        (3 * cntCoeff * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1 ∧
        (cntCoeff * C_tr * (C_err : ℝ)) *
          site.amplitude ^ (γ_err - 9 / 8 - (prices.primaryCount.loss : ℝ) * (par.β + par.η) -
            ((n : ℝ) + 0) * par.β) ≤ 1 := by
  intro depthG depth grade₀ par rates prices book src γ_err
  let T_tr : ℝ := atlas.integerPacketTransitionCost win.window win.closed win.inside grade₀
  let cntCoeff : ℝ := enlargedCellCountCoeff «ι» n R_harm prices.primaryCount * (1 : ℝ)
  let C_mov : ℝ := harmonicObservedMovementFactor grade₀ T_tr freq * (K_slow : ℝ)
  let C_tr : ℝ := forcingTransitionPrice T_tr grade₀
  let A_mov : ℝ := max 0 (3 * cntCoeff * C_mov * (src.coefficient : ℝ))
  let A_err : ℝ := max 0 (cntCoeff * C_tr * (C_err : ℝ))
  have hExpPos : 0 < γ_err - 9 / 8 - (prices.primaryCount.loss : ℝ) * (par.β + par.η) - ((n : ℝ) + 0) * par.β :=
    weighted_hermite_errGate_exp_pos (q := q) j dual basis atlas win r m₀ i rawRates costBook
  obtain ⟨cMov, _, hMov⟩ := rpow_absorb_cap (le_max_left 0 _) (by norm_num : (0 : ℝ) < 1 / 80)
  obtain ⟨cErr, _, hErr⟩ := rpow_absorb_cap (le_max_left 0 _) hExpPos
  let capVal : ℝ := min (min (entryCap : ℝ) 1) (min (cMov : ℝ) (cErr : ℝ))
  have hCapPos : 0 < capVal := lt_min (lt_min entryCap.property zero_lt_one) (lt_min cMov.property cErr.property)
  refine ⟨⟨capVal, hCapPos⟩, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  intro site hatlas hwin hamp
  have htrEq : site.transition grade₀ = T_tr := by
    cases hatlas
    cases win with
    | mk ww wc wi =>
      dsimp only at hwin
      subst hwin
      rfl
  rw [htrEq]
  have hleMov : site.amplitude ≤ (cMov : ℝ) := hamp.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hleErr : site.amplitude ≤ (cErr : ℝ) := hamp.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (le_max_right 0 _) (Real.rpow_nonneg site.positive.le _)).trans
      (hMov site.amplitude site.positive hleMov)
  · exact (mul_le_mul_of_nonneg_right (le_max_right 0 _) (Real.rpow_nonneg site.positive.le _)).trans
      (hErr site.amplitude site.positive hleErr)

/-- **Stage-2 (or arbitrary `i : Fin 3`) `EnlargedDrivenStage` Assembler**:
Direct one-call adapter from `WeightedRawDrivenOwnerSolve` + `hmovGate` + `herrGate` to
`EnlargedDrivenStage site phase wave r m₀ G win₀`. -/
theorem enlargedDrivenStage_of_weighted_hermite
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave G cover)
    (origin : «ι» → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (uniqueCell : Injective (fun c ↦ (G.origin c, cellIdx c)))
    (sourceBody : ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c))
    (charged : cover.countRate ≤
      (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.coefficient)
    (lossBound :
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let par := pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      (cover.loss : ℝ) ≤
        ((cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.loss : ℝ) *
          (par.β + par.η))
    (R_harm : ℝ≥0) (grade_hi P_out : ℕ)
    (hgrade_ge : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) i ≤ grade_hi)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hmovGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let rates := fun t : Fin 3 ↦ (rawRates t).buffered
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j dual basis m₀ depth rates prices (nativeGridCountRate «ι» n)
      let src := (book.1 i).positiveRate
      let cntCoeff := enlargedCellCountCoeff «ι» n R_harm prices.primaryCount * (1 : ℝ)
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      (3 * cntCoeff * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herrGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth i
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let par := pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      let cntCoeff := enlargedCellCountCoeff «ι» n R_harm prices.primaryCount * (1 : ℝ)
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      (cntCoeff * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (prices.primaryCount.loss : ℝ) * (par.β + par.η) -
          ((n : ℝ) + 0) * par.β) ≤ 1)
    (solves : ∀ a : Fin G.count, (mixedGridLabel G.labels a).support.card ≤ 1 →
      WeightedRawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx R_harm grade_hi P_out freq K_slow C_err γ_err a) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let par := pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas win r m₀ rawRates cost
    let win₀ : Cut → Set M := fun c ↦
      { y : M | y ∈ (site.chart (G.origin c)).source ∧
        site.chart (G.origin c) y ∈ closedBall (nativeGridCenter (origin (G.origin c)) mesh (cellIdx c))
          ((R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-par.β)) }
    Nonempty (EnlargedDrivenStage site phase wave r m₀ G win₀) := by
  intro win par win₀
  obtain ⟨harm, p, _, hsingle, hbill, hwin, _⟩ :=
    weighted_driven_harmonic_complete_split_package (q := q) j dual basis site phase wave G r m₀
      rawRates cost cover rooms origin mesh cellIdx uniqueCell sourceBody charged lossBound R_harm
      grade_hi P_out hgrade_ge freq K_slow C_err γ_err hmovGate herrGate solves
  exact ⟨⟨harm, p, hsingle, hbill, hwin⟩⟩

/-- **Stage-0 / Stage-1 (`t : Fin 2`) `EnlargedBand0AttenuatedStage` Assembler**:
Direct one-call adapter from `WeightedRawDrivenOwnerSolve` + `hmovGate` + `herrGate` + room-ball
support containment `S.room ⊆ closedBall (keyCenter key) R_key` to
`EnlargedBand0AttenuatedStage ... G win₀` with `fixed_hi = prestateHarmonicFixedOfOrder grade_hi freq K_slow`
and `growth = twoBandDrivenGrowth`! -/
theorem enlargedBand0AttenuatedStage_of_weighted_hermite
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    (j : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (site : MixedPhysicalSite Reg «ι» n M) (phase : Reg → M → ℝ) (wave : Reg → ℝ)
    {U V Z : Weight} {t : Fin 2}
    (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z t.castSucc Cut)
    (r m₀ : ℕ) (rawRates : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U)
    (rooms : roomPaletteBound site phase wave G cover)
    (origin : «ι» → X) (mesh : Pos) (cellIdx : Cut → Fin n → ℤ)
    (uniqueCell : Injective (fun c ↦ (G.origin c, cellIdx c)))
    (sourceBody : ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c))
    (charged : cover.countRate ≤
      (cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.coefficient)
    (lossBound :
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let par := pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      (cover.loss : ℝ) ≤
        ((cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.loss : ℝ) *
          (par.β + par.η))
    (R_harm : ℝ≥0)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (keyScale : Reg → Pos)
    (P_out : ℕ) (R_key : ℝ) (N_out grade_hi : ℕ)
    (hgrade_ge : quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) t.castSucc ≤ grade_hi)
    (hNle : N_out ≤ grade_hi + 2)
    (freq K_slow C_err : ℝ≥0) (γ_err : ℝ)
    (hmovGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth t.castSucc
      let rates := fun l : Fin 3 ↦ (rawRates l).buffered
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let book := prepaidGridBook (κ := Reg) («ι» := «ι») (q := q) (M := M)
        j dual basis m₀ depth rates prices (nativeGridCountRate «ι» n)
      let src := (book.1 t.castSucc).positiveRate
      let cntCoeff := enlargedCellCountCoeff «ι» n R_harm prices.primaryCount * (1 : ℝ)
      let C_mov := harmonicObservedMovementFactor grade₀ (site.transition grade₀) freq * (K_slow : ℝ)
      (3 * cntCoeff * C_mov * (src.coefficient : ℝ)) * site.amplitude ^ (1 / 80 : ℝ) ≤ 1)
    (herrGate :
      let depth := nativeGridFeedbackDepth n r
      let grade₀ := quarticFeedbackBase m₀ depth t.castSucc
      let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
      let prices := cost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀
      let par := pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas win r m₀ rawRates cost
      let cntCoeff := enlargedCellCountCoeff «ι» n R_harm prices.primaryCount * (1 : ℝ)
      let C_tr := forcingTransitionPrice (site.transition grade₀) grade₀
      (cntCoeff * C_tr * (C_err : ℝ)) *
        site.amplitude ^ (γ_err - 9 / 8 - (prices.primaryCount.loss : ℝ) * (par.β + par.η) -
          ((n : ℝ) + 0) * par.β) ≤ 1)
    (solves : ∀ b : Fin G.count, (mixedGridLabel G.labels b).support.card ≤ 1 →
      WeightedRawDrivenOwnerSolve (q := q) j dual basis site phase wave G r m₀ rawRates cost
        origin mesh cellIdx R_harm grade_hi P_out freq K_slow C_err γ_err b)
    (hband0 : ∀ b (hb : (mixedGridLabel G.labels b).support.card ≤ 1),
      wave (solves b hb).key = site.amplitude ^ blockExponent r)
    (hkeyOwn : ∀ b (hb : (mixedGridLabel G.labels b).support.card ≤ 1),
      keyOwner (solves b hb).key = (solves b hb).owner)
    (hkeyCtr : ∀ b (hb : (mixedGridLabel G.labels b).support.card ≤ 1),
      keyCenter (solves b hb).key = (solves b hb).center)
    (hkeyScl : ∀ b (hb : (mixedGridLabel G.labels b).support.card ≤ 1),
      keyScale (solves b hb).key = (solves b hb).d)
    (hroomKey : ∀ b (hb : (mixedGridLabel G.labels b).support.card ≤ 1),
      (solves b hb).room ⊆
        (site.chart (solves b hb).owner).symm '' Metric.closedBall (solves b hb).center R_key) :
    let win : MixedPriceGeometry site.atlas := ⟨site.window, site.closed, site.inside⟩
    let par := pricedGridParameters (κ := Reg) (q := q) j dual basis site.atlas win r m₀ rawRates cost
    let win₀ : Cut → Set M := fun c ↦
      { y : M | y ∈ (site.chart (G.origin c)).source ∧
        site.chart (G.origin c) y ∈ closedBall (nativeGridCenter (origin (G.origin c)) mesh (cellIdx c))
          ((R_harm : ℝ) * (mesh : ℝ) * site.amplitude ^ (-par.β)) }
    Nonempty (EnlargedBand0AttenuatedStage (q := q) j dual basis site phase wave r m₀ rawRates cost
      origin mesh cellIdx R_harm keyOwner keyCenter keyScale P_out R_key N_out
      (prestateHarmonicFixedOfOrder grade_hi freq K_slow) twoBandDrivenGrowth G win₀) := by
  intro win par win₀
  obtain ⟨harm, p, hpEq, hsingle, hbill, hwin, _⟩ :=
    weighted_driven_harmonic_complete_split_package (q := q) j dual basis site phase wave G r m₀
      rawRates cost cover rooms origin mesh cellIdx uniqueCell sourceBody charged lossBound R_harm
      grade_hi P_out hgrade_ge freq K_slow C_err γ_err hmovGate herrGate solves
  have hJle : max (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) t.castSucc + 2) N_out ≤ grade_hi + 2 :=
    max_le (Nat.add_le_add_right hgrade_ge 2) hNle
  refine ⟨⟨⟨harm, p, hsingle, hbill, hwin⟩, ?_, ?_⟩⟩
  · intro a ha key hmem
    have hkeyEq : key = (solves a ha).key := by
      rcases (solves a ha).orient with hpos | hneg
      · rw [hpos] at hmem
        exact Finset.mem_singleton.mp (Finsupp.support_single_subset hmem)
      · rw [hneg, Finsupp.support_neg] at hmem
        exact Finset.mem_singleton.mp (Finsupp.support_single_subset hmem)
    rw [hpEq a ha, hkeyEq, hkeyOwn a ha, hkeyCtr a ha]
    exact ((solves a ha).toRawDrivenOwnerSolve.orientedMode_fields.2.2.2).trans (hroomKey a ha)
  · intro A hsame hret
    exact weighted_driven_enlarged_band0_attenuated_receipts (q := q) j dual basis site phase wave
      r m₀ rawRates cost A G harm p hsame hret origin mesh cellIdx R_harm keyOwner keyCenter keyScale
      grade_hi P_out (max (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) t.castSucc + 2) N_out)
      hJle freq K_slow C_err γ_err solves hband0 hkeyOwn hkeyCtr hkeyScl hpEq

end HermiteStageAdapters

#print axioms weighted_hermite_errGate_exp_pos
#print axioms exists_weighted_hermite_stage_caps
#print axioms enlargedDrivenStage_of_weighted_hermite
#print axioms enlargedBand0AttenuatedStage_of_weighted_hermite

end CriticalEmbedding.Feedback.Neon2MainHermiteAdapter
