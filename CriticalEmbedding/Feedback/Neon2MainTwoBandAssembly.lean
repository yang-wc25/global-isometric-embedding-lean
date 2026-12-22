import CriticalEmbedding.Feedback.Neon2MainBandBridge
import CriticalEmbedding.Feedback.Neon2MainStageCSetup

/-!
# Zero-`cbk` Two-Band `PhysicalQuarticPacketSolve` Assembler (`Neon2MainTwoBandAssembly`)

Layer 3C-3b connecting:
- Executed Band-0 primary `(U, coverU, md₀, emb₀, ...)` (from `run_band_transport_with_elected_rules`),
- Band-1 execution callback `hBand1Runner` (consuming unit `ForcingJet J₂ coarse` on `T_unit`, returning
  `(P₀, coverP₀, md₁, emb₁, ...)` on `{ site with demand := T_unit }`),
- Enlarged-window carrier transfer oracle `hCarrierTransfer` (from `build_twoBand_enlarged_covers_and_rim_carriers`),
- Totalized conditioning witnesses `(hKeyWit_L, hKeyWit_both)` (from `twoBand_totalized_keySlotConditioning_of_subBall_nodes`),
- Acyclic 3-stage Weighted-Hermite & collar bundle `(hComb, hS0, hS1, hS2)` (from `exists_threeStage_weighted_solves_and_caps`),

directly into `Neon2AttenuatedDrivenClosure.physicalQuarticPacketSolve_of_twoBand_attenuated_driven`
with **ZERO `cbk`, ZERO `bank`, ZERO `OriginalRadialRoomTrace`, and ZERO dependent casts**!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 120000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainTwoBandAssembly

open CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2StageAParameters
open CriticalEmbedding.Feedback.Neon2KeySupportGeometry
open CriticalEmbedding.Feedback.Neon2LetterAttenuation
open CriticalEmbedding.Feedback.Neon2LeftRightPhases
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2TwoBandPaletteAssembly
open CriticalEmbedding.Feedback.Neon2TwoTierUnifiedBudget
open CriticalEmbedding.Feedback.Neon2TwoBandDrivenClosure
open CriticalEmbedding.Feedback.Neon2AttenuatedDrivenClosure
open CriticalEmbedding.Feedback.Neon2MainStageA
open CriticalEmbedding.Feedback.Neon2MainStageB
open CriticalEmbedding.Feedback.Neon2MainStageGlue
open CriticalEmbedding.Feedback.Neon2MainDrivenStages
open CriticalEmbedding.Feedback.Neon2MainStageCSetup
open CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue
open CriticalEmbedding.Feedback.Neon2MainBandBridge
open CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
open CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge

universe uM uL uHost

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Lightweight Support, Empty-Cover & Register Helpers -/

section AssemblyHelpers

variable {n : ℕ} {M : Type uM} {L : Type uL}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- Empty zero-mode `MixedPhysicalWeight Reg n M` (`count = 0`), used to extract Band-0 coarse
carriers from `build_twoBand_enlarged_covers_and_rim_carriers` before Band-1 `P₀` exists. -/
def emptyMixedWeight : Weight where
  weight :=
    { count := 0
      mean := 0
      realField := Fin.elim0
      imagField := Fin.elim0
      meanSmooth := contMDiff_const
      realSmooth := Fin.elim0
      wavelength := Fin.elim0 }
  label := Fin.elim0

/-- Empty `MixedPrimaryCover` (`countRate = 0, loss = 0`) for `emptyMixedWeight`. -/
def emptyPrimaryCover (live : MixedPhysicalSite Reg L n M) :
    MixedPrimaryCover live (emptyMixedWeight (n := n) (M := M)) where
  source := Fin.elim0
  body := Fin.elim0
  primary := Fin.elim0
  closed := Fin.elim0
  realBody := Fin.elim0
  imagBody := Fin.elim0
  label := Fin.elim0
  countRate := 0
  loss := 0
  count := fun _ _ _ => by
    simp [activeIntegerPacketModes, emptyMixedWeight]

/-- Radius monotonicity of `KeyCenteredSupport`. -/
theorem keyCenteredSupport_mono_radius
    {site : MixedPhysicalSite Reg L n M} {keyOwner : Reg → L} {keyCenter : Reg → X}
    {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) {W : Weight}
    (hW : KeyCenteredSupport site keyOwner keyCenter R₁ W) :
    KeyCenteredSupport site keyOwner keyCenter R₂ W := fun a key hkey =>
  (hW a key hkey).trans (Set.image_mono (closedBall_subset_closedBall hR))

/-- Scaling a `MixedPhysicalWeight` preserves `KeyCenteredSupport`. -/
theorem keyCenteredSupport_scale
    {site : MixedPhysicalSite Reg L n M} {keyOwner : Reg → L} {keyCenter : Reg → X}
    {R : ℝ} {W : Weight} (c : ℝ)
    (hW : KeyCenteredSupport site keyOwner keyCenter R W) :
    KeyCenteredSupport site keyOwner keyCenter R (scaleMixedWeight W c) := by
  intro a key hkey
  refine (Set.union_subset_union (tsupport_smul_subset_right _ _) (tsupport_smul_subset_right _ _)).trans ?_
  exact hW a key hkey

/-- Appending two `MixedPhysicalWeight`s preserves `KeyCenteredSupport`. -/
theorem keyCenteredSupport_append
    {site : MixedPhysicalSite Reg L n M} {keyOwner : Reg → L} {keyCenter : Reg → X}
    {R : ℝ} {A B : Weight}
    (hA : KeyCenteredSupport site keyOwner keyCenter R A)
    (hB : KeyCenteredSupport site keyOwner keyCenter R B) :
    KeyCenteredSupport site keyOwner keyCenter R (appendMixedWeight A B) := by
  intro a key hkey
  change tsupport (Sum.elim A.weight.realField B.weight.realField (finSumFinEquiv.symm a)) ∪
      tsupport (Sum.elim A.weight.imagField B.weight.imagField (finSumFinEquiv.symm a)) ⊆ _
  change key ∈ (Sum.elim A.label B.label (finSumFinEquiv.symm a)).support at hkey
  rcases finSumFinEquiv.symm a with i | j
  · exact hA i key hkey
  · exact hB j key hkey

/-- Transports `KeyCenteredSupport` of a left-only weight from `(keyOwner_L, keyCenter_L)` to
`(mergeLeftRightKeys keyOwner_L keyOwner_R, mergeLeftRightKeys keyCenter_L keyCenter_R)`. -/
theorem keyCenteredSupport_mergeLeftRight_left
    {site : MixedPhysicalSite Reg L n M}
    {keyOwner_L keyOwner_R : Reg → L} {keyCenter_L keyCenter_R : Reg → X}
    {R : ℝ} {W : Weight} (hLeft : HasOnlyLeftLabels W)
    (hW : KeyCenteredSupport site keyOwner_L keyCenter_L R W) :
    KeyCenteredSupport site (mergeLeftRightKeys keyOwner_L keyOwner_R)
      (mergeLeftRightKeys keyCenter_L keyCenter_R) R W := by
  intro a key hkey
  cases key with
  | inl k => exact hW a (.inl k) hkey
  | inr k => exact absurd (hLeft a k) (Finsupp.mem_support_iff.mp hkey)

/-- Any primary cover whose primary keys all lie in `Sum.inr` satisfies `HasOnlyRightLabels`. -/
theorem hasOnlyRightLabels_of_primary_inr
    {live : MixedPhysicalSite Reg L n M} {P : Weight} (coverP : MixedPrimaryCover live P)
    (hInr : ∀ b, ∃ j', coverP.primary b = .inr j') :
    HasOnlyRightLabels P := by
  intro b k
  obtain ⟨j', hj'⟩ := hInr b
  rcases coverP.label b with hPos | hNeg
  · rw [hPos, hj', Finsupp.single_eq_of_ne (by simp)]
  · rw [hNeg, hj', Finsupp.neg_apply, Finsupp.single_eq_of_ne (by simp), neg_zero]

/-- Pointwise `closedBall` target/window inclusion extracted from `KeySlotConditioningWitness`. -/
theorem keyBall_target_and_window_of_witness
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare X}
    [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ, X) M] [DecidableEq L]
    {site : MixedPhysicalSite Reg L n M} {rim : MaterialPhaseCollar site.atlas site.window}
    {phase : Reg → M → ℝ} {wave : Reg → ℝ}
    {keyOwner : Reg → L} {keyCenter : Reg → X} {keyScale : Reg → Pos}
    {r ord : ℕ} {par : PhysicalFeedbackParameters n r} {wPos : Pos}
    {floor cap_ang B_row I_row : ℝ} {freq : ℝ≥0} {Bβ cG G₀ B_gram B_comp B_left : ℝ}
    (hObsWin : ∀ o z, z ∈ site.obs o → (site.chart o).symm z ∈ site.window o)
    (hKeyWit : ∀ key : Reg,
      KeySlotConditioningWitness.{uM, uL, uHost} j₀ site rim phase wave
        keyOwner keyCenter keyScale r par ord wPos
        floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key)
    {R_rad : ℝ} (hRle : R_rad ≤ (wPos : ℝ) / 2) (key : Reg) :
    closedBall (keyCenter key) R_rad ⊆ (site.chart (keyOwner key)).target ∧
    (site.chart (keyOwner key)).symm '' closedBall (keyCenter key) R_rad ⊆ site.window (keyOwner key) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, P_rm, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hWinObs, hBallP⟩ :=
    hKeyWit key
  have hSubObs : closedBall (keyCenter key) R_rad ⊆ site.obs (keyOwner key) :=
    (closedBall_subset_closedBall hRle).trans (hBallP.trans hWinObs)
  refine ⟨hSubObs.trans (fun z hz => nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff _) _ _ hz), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hObsWin (keyOwner key) z (hSubObs hz)

/-- Pointwise `tsupport (physicalGridPartition ... c) ⊆ win₀ c` for Stage 0. -/
theorem physicalGridPartition_subset_enlarged_win₀
    [T2Space M] [CompactSpace M] [DecidableEq L]
    (A : BufferedScalarAtlas L n M) (B : PhysicalTransferBlocks A)
    (centers : L → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Y) (smooth : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, Y) ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r : ℕ) (par : PhysicalFeedbackParameters n r)
    (p : PhysicalIterationState (n := n) (M := M)) (windows : FeedbackMaterialWindows A Reg)
    (origin : L → X) (coarse : Pos) (R_harm : ℝ≥0) (hSqLeRh : Real.sqrt (n : ℝ) ≤ (R_harm : ℝ))
    (box : Finset (Fin n → ℤ))
    (enough : ∀ a x, x ∈ tsupport (A.part a) →
      gridCardinalStencil (nativeChart ((reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows).chart a) (origin a) coarse x) ⊆ box) :
    let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows
    let Cuts := (Finset.univ ×ˢ box : Finset (L × (Fin n → ℤ)))
    let part := physicalGridPartition A site.center site.scale origin coarse box enough
    ∀ c : Cuts, tsupport (part c) ⊆
      { y : M | y ∈ (site.chart c.val.1).source ∧
        site.chart c.val.1 y ∈ closedBall (nativeGridCenter (origin c.val.1) coarse c.val.2)
          ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) } := by
  intro site Cuts part c y hy
  have hyMask : y ∈ tsupport (physicalGridMask A site.center site.scale origin coarse c.val.1 c.val.2) := hy
  have hyG := physicalGridMask_window A site.center site.scale origin coarse c.val.1 c.val.2 hyMask
  have hyDist := nativeGridWindow_dist_center_le (site.chart c.val.1) (site.chart c.val.1).source
    (origin c.val.1) coarse c.val.2 hyG
  have hPow1 : (1 : ℝ) ≤ site.amplitude ^ (-par.β) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_nonpos.mpr par.beta_pos.le)
  have hRad : Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ (R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) := by
    have h1 : Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ (R_harm : ℝ) * (coarse : ℝ) :=
      mul_le_mul_of_nonneg_right hSqLeRh coarse.property.le
    calc
      Real.sqrt (n : ℝ) * (coarse : ℝ) = (Real.sqrt (n : ℝ) * (coarse : ℝ)) * 1 := (mul_one _).symm
      _ ≤ ((R_harm : ℝ) * (coarse : ℝ)) * site.amplitude ^ (-par.β) :=
          mul_le_mul h1 hPow1 zero_le_one (mul_nonneg (NNReal.coe_nonneg _) coarse.property.le)
      _ = (R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) := by ring
  exact ⟨hyG.1, mem_closedBall.mpr (hyDist.trans hRad)⟩

end AssemblyHelpers

/-! ## Section 2: Master Zero-`cbk` Two-Band `PhysicalQuarticPacketSolve` Assembly -/

section TwoBandPacketSolveAssembly

variable {n q : ℕ} {M : Type uM} {L : Type uL}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "S₀" => StressCoordinateModel n
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- **Master Zero-`cbk` Two-Band `PhysicalQuarticPacketSolve` Assembler**:
Wires an executed Band-0 primary `(U, coverU, md₀, emb₀)`, a Band-1 execution callback `hBand1Runner`,
an enlarged-window carrier transfer oracle `hCarrierTransfer`, totalized conditioning witnesses
`(hKeyWit_L, hKeyWit_both)`, and the acyclic 3-stage Weighted-Hermite bundle `(hComb, hS0, hS1, hS2)`
directly into `PhysicalQuarticPacketSolve` via `physicalQuarticPacketSolve_of_twoBand_attenuated_driven`! -/
theorem assemble_twoBand_physicalQuarticPacketSolve
    (j₀ : S₀ ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    (A : BufferedScalarAtlas L n M) (B : PhysicalTransferBlocks A)
    (centers : L → X) (s : Pos) (hs : (s : ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fstar : M → Y) (smooth : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, Y) ∞ Fstar)
    (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (r dv : ℕ) (c_exp : Pos) (hc1 : (c_exp : ℝ) ≤ 1)
    (hm : (B.block (r + 1)).grade ≤ stageNextGrade r)
    (p : PhysicalIterationState (n := n) (M := M))
    (windows : FeedbackMaterialWindows A Reg)
    (rim : MaterialPhaseCollar A windows.geometry.window)
    (hcarry : ∀ a, tsupport (A.part a) ⊆ windows.geometry.window a)
    (hbook16 : 4 * (16 : ℝ) ≤ (B.block r).velocityPrice ∧
      4 * 16 + (2 : ℝ) ^ (B.block (r + 1)).grade * (10 * 16 ^ 2) ≤ (B.block r).comparisonPrice)
    -- Rate tables, costs, and stage-A/B parameters
    (rates_W2 : MixedInverseRates) (budget_W2 : MaterialGridKernelCosts)
    (C_prim C_cnt C_mean0 C_P C_M : ℝ≥0) (rawCost₀ : NativeGridSeedCosts)
    (fraction : Pos) {fee : ℝ} (hfee : 1 ≤ fee)
    (J₂ L₂_2 N_Y N_Z P_U P_Y P_Z : ℕ)
    (hJ₂Z : J₂ ≤ N_Z) (hL₂Z : L₂_2 ≤ N_Z)
    (hNZY : N_Z + 3 + nativeGridFeedbackDepth n r ≤ N_Y)
    (hPZY : P_Z ≤ P_Y) (hPYU : P_Y ≤ P_U)
    (grade_hi_0 grade_hi_1 grade_hi_2 : ℕ)
    (hgr0 : quarticFeedbackBase (stageNextGrade r) (nativeGridFeedbackDepth n r) 0 ≤ grade_hi_0)
    (hgr1 : quarticFeedbackBase (stageNextGrade r) (nativeGridFeedbackDepth n r) 1 ≤ grade_hi_1)
    (hgr2 : quarticFeedbackBase (stageNextGrade r) (nativeGridFeedbackDepth n r) 2 ≤ grade_hi_2)
    (hNYgr0 : N_Y ≤ grade_hi_0 + 2) (hNZgr1 : N_Z ≤ grade_hi_1 + 2)
    (P₁_hi meanRate₀_hi P_P0_hi : ForcingSeedRate)
    (hP1Loss : P₁_hi.loss ≤ (twoTierBaseCost n r (stageNextGrade r) C_prim C_cnt
      (twoBandStageACountLoss n r dv c_exp) C_mean0 fee hfee).primary.loss)
    (hMean0Loss : meanRate₀_hi.loss = 0)
    (hPP0Loss : P_P0_hi.loss ≤ (twoTierBaseCost n r (stageNextGrade r) C_prim C_cnt
      (twoBandStageACountLoss n r dv c_exp) C_mean0 fee hfee).primary.loss)
    {C_U C_P0 : ℝ} (hCU0 : 0 ≤ C_U) (hCP0 : 0 ≤ C_P0)
    (floor cap_ang B_row I_row : ℝ) (freq : ℝ≥0) (Bβ cG G₀ B_gram B_comp B_left : ℝ)
    (hfloor : 0 < floor) (hcap_ang : 0 ≤ cap_ang)
    (K_slow_0 K_slow_1 : ℝ≥0)
    -- Free `par` unified with BOTH `twoBandStageAPar` and `twoTierSampling` (zero casts!)
    (par : PhysicalFeedbackParameters n r)
    (hParDef : par = twoBandStageAPar n r dv c_exp)
    (hSampEq :
      let m₀ := stageNextGrade r
      let depthG := nativeGridFeedbackDepth n r
      let cmp := original_charged_chart_displacement_near A windows.geometry
      let A_cmp := cmp.choose_spec.2.choose
      let R_harm : ℝ≥0 := twoBandHarmCoeff n A_cmp
      let L_cnt := twoBandStageACountLoss n r dv c_exp
      let rawRates : Fin 3 → MixedInverseRates := fun _ => MaterialGridKernelCosts.rates basis rates_W2
      let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
      let fixed₀_hi := prestateHarmonicFixedOfOrder grade_hi_0 freq K_slow_0
      let fixed₁_hi := prestateHarmonicFixedOfOrder grade_hi_1 freq K_slow_1
      let pricesOf := fun K : NativeGridSeedCosts =>
        K.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀
      let bookOf := fun K : NativeGridSeedCosts =>
        prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ depthG
          (fun t => (rawRates t).buffered) (pricesOf K) (nativeGridCountRate L n)
      let cellCount₀ := enlargedHistoryCellRate L n R_harm (pricesOf cost₁).primaryCount
      let src₀ := ((bookOf cost₁).1 0).positiveRate
      let rate₀ := historyFineSingleRate src₀ (quarticFeedbackBase m₀ depthG 0) fixed₀_hi twoBandDrivenGrowth
      let extra₀ := (pricesOf cost₁).chart 0 * (cellCount₀.times rate₀).coefficient
      let middle₁ := historyFineReturnBook cost₁ 0 extra₀
      let cellCount₁ := enlargedHistoryCellRate L n R_harm (pricesOf middle₁).primaryCount
      let src₁ := ((bookOf middle₁).1 1).positiveRate
      let rate₁ := historyFineSingleRate src₁ (quarticFeedbackBase m₀ depthG 1) fixed₁_hi twoBandDrivenGrowth
      let extra₁ := (pricesOf middle₁).chart 1 * (cellCount₁.times rate₁).coefficient
      twoTierSampling (q := q) j₀ dual basis A windows.geometry r m₀ rawRates cost₁ extra₀ extra₁ C_P = par)
    -- Amplitude entry limit
    (hAmpLim :
      let m₀ := stageNextGrade r
      let cmp := original_charged_chart_displacement_near A windows.geometry
      let A_cmp := cmp.choose_spec.2.choose
      let R_harm : ℝ≥0 := twoBandHarmCoeff n A_cmp
      let L_cnt := twoBandStageACountLoss n r dv c_exp
      let rawRates : Fin 3 → MixedInverseRates := fun _ => MaterialGridKernelCosts.rates basis rates_W2
      let kernels : Fin 3 → MaterialGridKernelCosts := fun _ => budget_W2
      let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
      let fixed₀_hi := prestateHarmonicFixedOfOrder grade_hi_0 freq K_slow_0
      let fixed₁_hi := prestateHarmonicFixedOfOrder grade_hi_1 freq K_slow_1
      let K₁p := twoTierCost₁Padded (q := q) j₀ dual basis A windows.geometry r m₀ rawRates cost₁
        ((cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).chart 0 *
          ((enlargedHistoryCellRate L n R_harm
              (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).primaryCount).times
            (historyFineSingleRate
              (((prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ (nativeGridFeedbackDepth n r)
                (fun t => (rawRates t).buffered)
                (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀)
                (nativeGridCountRate L n)).1 0).positiveRate)
              (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) fixed₀_hi twoBandDrivenGrowth)).coefficient)
        (((historyFineReturnBook cost₁ 0
            ((cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).chart 0 *
              ((enlargedHistoryCellRate L n R_harm
                  (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).primaryCount).times
                (historyFineSingleRate
                  (((prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ (nativeGridFeedbackDepth n r)
                    (fun t => (rawRates t).buffered)
                    (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀)
                    (nativeGridCountRate L n)).1 0).positiveRate)
                  (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) fixed₀_hi twoBandDrivenGrowth)).coefficient)).physicalAtlasPrices
            A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).chart 1 *
          ((enlargedHistoryCellRate L n R_harm
              ((historyFineReturnBook cost₁ 0
                ((cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).chart 0 *
                  ((enlargedHistoryCellRate L n R_harm
                      (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).primaryCount).times
                    (historyFineSingleRate
                      (((prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ (nativeGridFeedbackDepth n r)
                        (fun t => (rawRates t).buffered)
                        (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀)
                        (nativeGridCountRate L n)).1 0).positiveRate)
                      (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) fixed₀_hi twoBandDrivenGrowth)).coefficient)).physicalAtlasPrices
                A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).primaryCount).times
            (historyFineSingleRate
              (((prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ (nativeGridFeedbackDepth n r)
                (fun t => (rawRates t).buffered)
                ((historyFineReturnBook cost₁ 0
                  ((cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).chart 0 *
                    ((enlargedHistoryCellRate L n R_harm
                        (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).primaryCount).times
                      (historyFineSingleRate
                        (((prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ (nativeGridFeedbackDepth n r)
                          (fun t => (rawRates t).buffered)
                          (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀)
                          (nativeGridCountRate L n)).1 0).positiveRate)
                        (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) fixed₀_hi twoBandDrivenGrowth)).coefficient)).physicalAtlasPrices
                  A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀)
                (nativeGridCountRate L n)).1 1).positiveRate)
              (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 1) fixed₁_hi twoBandDrivenGrowth)).coefficient) C_P
      let P_Y_hi := attenuatedStage0RatePre (q := q) j₀ dual basis A windows.geometry r m₀ rawRates
        K₁p R_harm N_Y fixed₀_hi meanRate₀_hi P₁_hi
      let middle₁ := historyFineReturnBook cost₁ 0
        ((cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).chart 0 *
          ((enlargedHistoryCellRate L n R_harm
              (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).primaryCount).times
            (historyFineSingleRate
              (((prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ (nativeGridFeedbackDepth n r)
                (fun t => (rawRates t).buffered)
                (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀)
                (nativeGridCountRate L n)).1 0).positiveRate)
              (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) fixed₀_hi twoBandDrivenGrowth)).coefficient)
      let mid₁p := twoTierMiddle₁Padded (q := q) j₀ dual basis A windows.geometry r m₀ rawRates cost₁
        ((cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).chart 0 *
          ((enlargedHistoryCellRate L n R_harm
              (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).primaryCount).times
            (historyFineSingleRate
              (((prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ (nativeGridFeedbackDepth n r)
                (fun t => (rawRates t).buffered)
                (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀)
                (nativeGridCountRate L n)).1 0).positiveRate)
              (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 0) fixed₀_hi twoBandDrivenGrowth)).coefficient)
        (((middle₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).chart 1) *
          ((enlargedHistoryCellRate L n R_harm
              (middle₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).primaryCount).times
            (historyFineSingleRate
              (((prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ (nativeGridFeedbackDepth n r)
                (fun t => (rawRates t).buffered)
                (middle₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀)
                (nativeGridCountRate L n)).1 1).positiveRate)
              (quarticFeedbackBase m₀ (nativeGridFeedbackDepth n r) 1) fixed₁_hi twoBandDrivenGrowth)).coefficient) C_P
      let P_Z_hi := attenuatedStage1RatePre (q := q) j₀ dual basis A windows.geometry r m₀ rawRates
        middle₁ mid₁p R_harm N_Z fixed₁_hi P₁_hi P_Y_hi
      p.amplitude ≤ ((exists_twoBand_attenuated_entry_limit (q := q) j₀ dual basis A windows.geometry r m₀ rawRates
        kernels cost₁ R_harm fixed₀_hi fixed₁_hi C_P C_M (rawCost₀.meanError 0) fraction
        J₂ N_Y N_Z L₂_2 P₁_hi P_Y_hi P_Z_hi).choose : ℝ))
    -- Geometry & partitions on `site`
    {own₀ own₁ : M → L} {met : S₀ ≃L[ℝ] StrongDual ℝ S₀}
    {H₀ H₁ : L → Type*}
    {laws₀ : ∀ i, H₀ i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies₀ : ∀ i, H₀ i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r₀ : ℝ}
    {laws₁ : ∀ i, H₁ i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies₁ : ∀ i, H₁ i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r₁ : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n)
      (reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows)
      (own₀ xm) j₀ met (laws₀ (own₀ xm)) (bodies₀ (own₀ xm)) r₀ xm)
    (E₀ : ReachedGaussianPartition R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n)
      (reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows)
      (own₁ xm) j₀ met (laws₁ (own₁ xm)) (bodies₁ (own₁ xm)) r₁ xm)
    (E₁ : ReachedGaussianPartition R₁)
    (sheets₀ slots₀ sheets₁ slots₁ : ℕ)
    (hCntLe₀ : ∀ i : ↥E₀.labels, (R₀ i.val).packet.count ≤ sheets₀)
    (hCntLe₁ : ∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ sheets₁)
    (w₀ step₀ step₁ : Pos)
    (hw₀Eq : (w₀ : ℝ) = 33 * p.amplitude ^ (blockExponent r / 2 - blockExponent r / 640) / 128)
    (hStep₀ : (step₀ : ℝ) = Real.sqrt (p.amplitude ^ blockExponent r) * p.amplitude ^ par.β)
    (hStep₁ : (step₁ : ℝ) = Real.sqrt (p.amplitude ^ (blockExponent r + 2 * par.β)) * p.amplitude ^ par.β)
    (hBumps₀ : E₀.PhysicalBumps R₀ (w₀ : ℝ)) (hWidths₀ : ∀ x, E₀.width x ≤ 16 * (w₀ : ℝ))
    (hBumps₁ : E₁.PhysicalBumps R₁ (Real.sqrt (p.amplitude ^ blockExponent r)))
    (hWidths₁ : ∀ x, E₁.width x ≤ 16 * Real.sqrt (p.amplitude ^ blockExponent r))
    (atoms₀ : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀)) →
      OriginalAngularAtoms (E₀.gaussian R₀ 0 i).law₀)
    (hAtomsCnt₀ : ∀ i l, (atoms₀ i l).count = slots₀)
    (atoms₁ : ∀ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁)) →
      OriginalAngularAtoms (E₁.gaussian R₁ 0 i).law₀)
    (hAtomsCnt₁ : ∀ i l, (atoms₁ i l).count = slots₁)
    -- Elected registers, carrier transfer oracle, and conditioning witnesses
    (origin : L → X) (J_car ord : ℕ)
    (hJcar0 : max (quarticFeedbackSourceOrder (stageNextGrade r) (nativeGridFeedbackDepth n r) 0)
        (N_Y + 3 + nativeGridFeedbackDepth n r) ≤ J_car)
    (hJcar1 : max (quarticFeedbackSourceOrder (stageNextGrade r) (nativeGridFeedbackDepth n r) 1)
        (N_Z + 3 + nativeGridFeedbackDepth n r) ≤ J_car)
    (hJcarR : max (quarticFeedbackSourceOrder (stageNextGrade r) (nativeGridFeedbackDepth n r) 1)
        (L₂_2 + 3 + nativeGridFeedbackDepth n r) ≤ J_car)
    (hJcar2 : quarticFeedbackSourceOrder (stageNextGrade r) (nativeGridFeedbackDepth n r) 2 ≤ J_car)
    (hOrd0 : twoBandStageAReqRowOrd.{uM, uHost} n r M S₀ (twoBandStageAPar n r dv c_exp) floor cap_ang hfloor hcap_ang 0 grade_hi_0 P_Y + 1 ≤ ord)
    (hOrd1 : twoBandStageAReqRowOrd.{uM, uHost} n r M S₀ (twoBandStageAPar n r dv c_exp) floor cap_ang hfloor hcap_ang 1 grade_hi_1 P_Z + 1 ≤ ord)
    (hOrd2 : twoBandStageAReqRowOrd.{uM, uHost} n r M S₀ (twoBandStageAPar n r dv c_exp) floor cap_ang hfloor hcap_ang 2 grade_hi_2 0 + 1 ≤ ord)
    (R_hit : ℝ)
    (hRhit0 :
      let cmp := original_charged_chart_displacement_near A windows.geometry
      let A_cmp := cmp.choose_spec.2.choose
      ((2 * A_cmp * (A_cmp + 1) + 2) * (twoBandHarmCoeff n A_cmp : ℝ) + Real.sqrt (n : ℝ)) *
        Real.sqrt (p.amplitude ^ blockExponent r) * p.amplitude ^ (-par.β) ≤ R_hit)
    (hRhit1 :
      let cmp := original_charged_chart_displacement_near A windows.geometry
      let A_cmp := cmp.choose_spec.2.choose
      (2 * A_cmp + 3) * Real.sqrt (n : ℝ) * Real.sqrt (p.amplitude ^ blockExponent r) ≤ R_hit)
    (hRhitCross : ((n : ℝ) + 1) * Real.sqrt (p.amplitude ^ blockExponent r) ≤ R_hit)
    (φ_L φ_R : Reg → M → ℝ) (tune_L tune_R : Reg → ℝ)
    (keyOwner_L keyOwner_R : Reg → L) (keyCenter_L keyCenter_R : Reg → X) (keyScale_L keyScale_R : Reg → Pos)
    (hTuneL : ∀ k : Reg, tune_L k = p.amplitude ^ blockExponent r)
    (hScaleL : ∀ k : Reg, (keyScale_L k : ℝ) = Real.sqrt (p.amplitude ^ blockExponent r))
    (hScaleR : ∀ k : Reg, (keyScale_R k : ℝ) = Real.sqrt (p.amplitude ^ (blockExponent r + 2 * par.β)))
    (src₀ : Fin (Fintype.card (Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))),
      Fin 1 × Fin (atoms₀ q.1 q.2).count)) →
      FixedGaussianMaterial (reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows))
    (src₁ : Fin (Fintype.card (Σ q : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))),
      Fin 1 × Fin (atoms₁ q.1 q.2).count)) →
      FixedGaussianMaterial (reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows))
    (hKeyMeta₀ : ∀ u,
      let lay₀ := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))),
        Fin 1 × Fin (atoms₀ q.1 q.2).count
      let room₀ := ((Fintype.equivFin lay₀).symm u).1.1
      keyOwner_L (.inl u.val) = own₀ room₀.val ∧ keyCenter_L (.inl u.val) = (src₀ u).center)
    (hKeyMeta₁ : ∀ v,
      let lay₁ := Σ q : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))),
        Fin 1 × Fin (atoms₁ q.1 q.2).count
      let room₁ := ((Fintype.equivFin lay₁).symm v).1.1
      keyOwner_R (.inl v.val) = own₁ room₁.val ∧ keyCenter_R (.inl v.val) = (src₁ v).center)
    (hSrcCtr₀ : ∀ u,
      let lay₀ := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))),
        Fin 1 × Fin (atoms₀ q.1 q.2).count
      let node := (Fintype.equivFin lay₀).symm u
      let pick := (Fintype.equivFin (E₀.chargedGridIndex R₀ node.1.1 step₀)).symm node.1.2
      (src₀ u).center = physicalLatticeSite (step₀ : ℝ) pick.2.val)
    (hSrcCtr₁ : ∀ v,
      let lay₁ := Σ q : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))),
        Fin 1 × Fin (atoms₁ q.1 q.2).count
      let node := (Fintype.equivFin lay₁).symm v
      let pick := (Fintype.equivFin (E₁.chargedGridIndex R₁ node.1.1 step₁)).symm node.1.2
      (src₁ v).center = physicalLatticeSite (step₁ : ℝ) pick.2.val)
    (hObsWin : ∀ o z, z ∈ (reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows).obs o →
      ((reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows).chart o).symm z ∈
        windows.geometry.window o)
    -- Carrier transfer oracle from `build_twoBand_enlarged_covers_and_rim_carriers`
    (hCarrierTransfer :
      let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows
      let live_L := site.withMaterialPhases φ_L tune_L
      let φ_both := mergeLeftRightPhases φ_L φ_R
      let tune_both := mergeLeftRightWaves tune_L tune_R
      let live_both := site.withMaterialPhases φ_both tune_both
      let d₀ : Pos := ⟨Real.sqrt (p.amplitude ^ blockExponent r),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos p.positive _)⟩
      let d₁ : Pos := ⟨Real.sqrt (p.amplitude ^ (blockExponent r + 2 * par.β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos p.positive _)⟩
      let lay₀ := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))),
        Fin 1 × Fin (atoms₀ q.1 q.2).count
      let lay₁ := Σ q : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))),
        Fin 1 × Fin (atoms₁ q.1 q.2).count
      let room₀ := fun u : Fin (Fintype.card lay₀) => ((Fintype.equivFin lay₀).symm u).1.1
      let room₁ := fun v : Fin (Fintype.card lay₁) => ((Fintype.equivFin lay₁).symm v).1.1
      ∀ {U_tr P_tr : Weight}
        (cover_tr_0 : MixedPrimaryCover live_L U_tr)
        (cover_tr_1 : MixedPrimaryCover live_both P_tr)
        (emb₀ : Fin U_tr.weight.count → Fin (Fintype.card lay₀))
        (_hSrc₀ : ∀ u, cover_tr_0.source u = own₀ (room₀ (emb₀ u)).val)
        (_hPrim₀ : ∀ u, cover_tr_0.primary u = .inl (emb₀ u).val)
        (_hBody₀ : ∀ u, cover_tr_0.body u ⊆
          closedBall (R₀ (room₀ (emb₀ u)).val).center (4 * (w₀ : ℝ)) ∩
          closedBall (src₀ (emb₀ u)).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / p.amplitude ^ par.β))))
        (emb₁ : Fin P_tr.weight.count → Fin (Fintype.card lay₁))
        (_hSrc₁ : ∀ v, cover_tr_1.source v = own₁ (room₁ (emb₁ v)).val)
        (_hPrim₁ : ∀ v, cover_tr_1.primary v = .inr (emb₁ v).val)
        (_hBody₁ : ∀ v, cover_tr_1.body v ⊆
          closedBall (R₁ (room₁ (emb₁ v)).val).center (4 * (d₀ : ℝ)) ∩
          closedBall (src₁ (emb₁ v)).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / p.amplitude ^ par.β)))),
        let cover_tr_0_both : MixedPrimaryCover live_both U_tr :=
          { source := cover_tr_0.source, body := cover_tr_0.body, primary := cover_tr_0.primary,
            closed := cover_tr_0.closed, realBody := cover_tr_0.realBody, imagBody := cover_tr_0.imagBody,
            label := cover_tr_0.label, countRate := cover_tr_0.countRate, loss := cover_tr_0.loss, count := cover_tr_0.count }
        ∀ (o : L) (idx : Fin n → ℤ),
          (physicalGridSourceBody A site.center site.scale origin d₀ o idx).Nonempty →
          let pal_tr_0_L := fourierCellPrimaryPalette live_L U_tr cover_tr_0 o
            (twoPartitionEnlargedWindow site origin d₀ o idx R_hit)
          let pal_tr_0_B := fourierCellPrimaryPalette live_both U_tr cover_tr_0_both o
            (twoPartitionEnlargedWindow site origin d₀ o idx R_hit)
          let pal_tr_1_B := fourierCellPrimaryPalette live_both P_tr cover_tr_1 o
            (twoPartitionEnlargedWindow site origin d₀ o idx R_hit)
          (∀ (m : Reg →₀ ℤ), m.support ⊆ pal_tr_0_L → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) live_L j₀ dual basis rates_W2 budget_W2 J_car o m
              (nativeGridCenter (origin o) d₀ idx) (materialGridRadius n d₀) (blockExponent r)
              (materialCenterReserve p.amplitude par.detLoss fee))) ∧
          (∀ (m : Reg →₀ ℤ), m.support ⊆ pal_tr_0_B ∪ pal_tr_1_B → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) live_both j₀ dual basis rates_W2 budget_W2 J_car o m
              (nativeGridCenter (origin o) d₀ idx) (materialGridRadius n d₀) (blockExponent r + 2 * par.β)
              (materialCenterReserve p.amplitude par.detLoss fee))))
    -- Conditioning witnesses on `live_L` and `live_both`
    (hKeyWit_L : ∀ key : Reg,
      KeySlotConditioningWitness.{uM, uL, uHost} j₀
        (reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows)
        rim φ_L tune_L keyOwner_L keyCenter_L keyScale_L r par ord w₀
        floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key)
    (hKeyWit_both : ∀ key : Reg,
      KeySlotConditioningWitness.{uM, uL, uHost} j₀
        (reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows)
        rim (mergeLeftRightPhases φ_L φ_R) (mergeLeftRightWaves tune_L tune_R)
        (mergeLeftRightKeys keyOwner_L keyOwner_R) (mergeLeftRightKeys keyCenter_L keyCenter_R)
        (mergeLeftRightKeys keyScale_L keyScale_R) r par ord w₀
        floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key)
    -- Executed Band-0 primary `(U, coverU, md₀, emb₀)`
    (U : Weight)
    (coverU : MixedPrimaryCover
      ((reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows).withMaterialPhases φ_L tune_L) U)
    (emb₀ : Fin U.weight.count →
      Fin (Fintype.card (Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))),
        Fin 1 × Fin (atoms₀ q.1 q.2).count)))
    (hEmb₀Inj : Injective emb₀)
    (hUmean : U.weight.mean = 0)
    (hUmeta :
      let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows
      let d₀ : Pos := ⟨Real.sqrt (p.amplitude ^ blockExponent r),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos p.positive _)⟩
      let lay₀ := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))),
        Fin 1 × Fin (atoms₀ q.1 q.2).count
      let room₀ := fun u : Fin (Fintype.card lay₀) => ((Fintype.equivFin lay₀).symm u).1.1
      ∀ u, U.label u = Finsupp.single (.inl (emb₀ u).val) 1 ∧
        coverU.primary u = .inl (emb₀ u).val ∧
        coverU.source u = own₀ (room₀ (emb₀ u)).val ∧
        coverU.body u ⊆ (site.chart (coverU.source u)).target ∧
        (site.chart (coverU.source u)).symm '' coverU.body u ⊆ site.window (coverU.source u) ∧
        coverU.body u ⊆ closedBall (R₀ (room₀ (emb₀ u)).val).center (4 * (w₀ : ℝ)) ∩
          closedBall (src₀ (emb₀ u)).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / p.amplitude ^ par.β))))
    (hKeySuppU :
      let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows
      KeyCenteredSupport site keyOwner_L keyCenter_L
        (2 * Real.sqrt (n : ℝ) * Real.sqrt (p.amplitude ^ blockExponent r) * p.amplitude ^ (-par.β)) U)
    (hCovUcnt : coverU.countRate ≤ C_cnt)
    (hCovUloss : coverU.loss = ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩)
    (hCntSumLe :
      let cmp := original_charged_chart_displacement_near A windows.geometry
      let A_cmp := cmp.choose_spec.2.choose
      let hA1 : 1 ≤ A_cmp := cmp.choose_spec.2.choose_spec.1
      band0EnlargedPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA1) sheets₀ slots₀ +
        band1EnlargedPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA1) sheets₁ slots₁ ≤ C_cnt)
    (hUprice :
      let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows
      ∀ a z, z ∈ site.obs a →
        Nonempty (QuarticWeightPrices 0 0 U.weight site.reference (site.chart a) z (B.block (r + 1)).grade
          (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1))
    (hUatt_ord0 :
      let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows
      let live_L := site.withMaterialPhases φ_L tune_L
      let m₀ := stageNextGrade r
      let depthₛ := nativeGridFeedbackDepth n r
      let order₀ := quarticFeedbackSourceOrder m₀ depthₛ 0
      let coarse : Pos := ⟨Real.sqrt (p.amplitude ^ blockExponent r),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos p.positive _)⟩
      let L_cnt := twoBandStageACountLoss n r dv c_exp
      let rawRates : Fin 3 → MixedInverseRates := fun _ => MaterialGridKernelCosts.rates basis rates_W2
      let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
      let prices := cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀
      let book := prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ depthₛ
        (fun t => (rawRates t).buffered) prices (nativeGridCountRate L n)
      ∀ key : Reg, ∀ a z, z ∈ site.obs a →
        LetterAttenuatedVelocityWindow live_L U a order₀ P_U coarse (book.2 0) (par.β + par.η) 0
          keyOwner_L keyCenter_L keyScale_L key C_U z)
    (hUatt_NU :
      let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows
      let live_L := site.withMaterialPhases φ_L tune_L
      let m₀ := stageNextGrade r
      let depthₛ := nativeGridFeedbackDepth n r
      let order₀ := quarticFeedbackSourceOrder m₀ depthₛ 0
      let N_in0 := N_Y + 3 + depthₛ
      let N_inR := L₂_2 + 3 + depthₛ
      let N_U := max order₀ (max N_in0 N_inR)
      let coarse : Pos := ⟨Real.sqrt (p.amplitude ^ blockExponent r),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos p.positive _)⟩
      ∀ key : Reg, ∀ a z, z ∈ site.obs a →
        LetterAttenuatedVelocityWindow live_L U a N_U P_U coarse P₁_hi (par.β + par.η) 0
          keyOwner_L keyCenter_L keyScale_L key C_U z)
    (hUatt_S0 :
      let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows
      let live_L := site.withMaterialPhases φ_L tune_L
      let coarse : Pos := ⟨Real.sqrt (p.amplitude ^ blockExponent r),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos p.positive _)⟩
      ∀ key : Reg, ∀ a z, z ∈ site.obs a →
        LetterAttenuatedVelocityWindow live_L U a
          (twoBandStageAReqOrder.{uM, uHost} n r M S₀ (twoBandStageAPar n r dv c_exp) floor cap_ang hfloor hcap_ang 0 grade_hi_0 P_Y)
          (twoBandStageAReqMoment.{uM, uHost} n r M S₀ (twoBandStageAPar n r dv c_exp) floor cap_ang hfloor hcap_ang 0 grade_hi_0 P_Y)
          coarse P₁_hi (par.β + par.η) 0 keyOwner_L keyCenter_L keyScale_L key C_U z)
    (hUatt_S1 :
      let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows
      let live_L := site.withMaterialPhases φ_L tune_L
      let coarse : Pos := ⟨Real.sqrt (p.amplitude ^ blockExponent r),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos p.positive _)⟩
      ∀ key : Reg, ∀ a z, z ∈ site.obs a →
        LetterAttenuatedVelocityWindow live_L U a
          (twoBandStageAReqOrder.{uM, uHost} n r M S₀ (twoBandStageAPar n r dv c_exp) floor cap_ang hfloor hcap_ang 1 grade_hi_1 P_Z)
          (twoBandStageAReqMoment.{uM, uHost} n r M S₀ (twoBandStageAPar n r dv c_exp) floor cap_ang hfloor hcap_ang 1 grade_hi_1 P_Z)
          coarse P₁_hi (par.β + par.η) 0 keyOwner_L keyCenter_L keyScale_L key C_U z)
    (hStage1ReqLe :
      twoBandStageAReqOrder.{uM, uHost} n r M S₀ (twoBandStageAPar n r dv c_exp) floor cap_ang hfloor hcap_ang 1 grade_hi_1 P_Z ≤ N_Y ∧
      twoBandStageAReqMoment.{uM, uHost} n r M S₀ (twoBandStageAPar n r dv c_exp) floor cap_ang hfloor hcap_ang 1 grade_hi_1 P_Z ≤ P_Y)
    (hStage2ReqLe :
      twoBandStageAReqOrder.{uM, uHost} n r M S₀ (twoBandStageAPar n r dv c_exp) floor cap_ang hfloor hcap_ang 2 grade_hi_2 0 ≤ L₂_2 ∧
      twoBandStageAReqMoment.{uM, uHost} n r M S₀ (twoBandStageAPar n r dv c_exp) floor cap_ang hfloor hcap_ang 2 grade_hi_2 0 ≤ P_Z)
    (md₀ :
      let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows
      let m₀ := stageNextGrade r
      let depthG := nativeGridFeedbackDepth n r
      let cmp := original_charged_chart_displacement_near A windows.geometry
      let A_cmp := cmp.choose_spec.2.choose
      let R_harm : ℝ≥0 := twoBandHarmCoeff n A_cmp
      let L_cnt := twoBandStageACountLoss n r dv c_exp
      let rawRates : Fin 3 → MixedInverseRates := fun _ => MaterialGridKernelCosts.rates basis rates_W2
      let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
      let fixed₀_hi := prestateHarmonicFixedOfOrder grade_hi_0 freq K_slow_0
      let fixed₁_hi := prestateHarmonicFixedOfOrder grade_hi_1 freq K_slow_1
      let pricesOf := fun K : NativeGridSeedCosts =>
        K.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀
      let bookOf := fun K : NativeGridSeedCosts =>
        prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ depthG
          (fun t => (rawRates t).buffered) (pricesOf K) (nativeGridCountRate L n)
      let extra₀ := (pricesOf cost₁).chart 0 *
        ((enlargedHistoryCellRate L n R_harm (pricesOf cost₁).primaryCount).times
          (historyFineSingleRate (((bookOf cost₁).1 0).positiveRate)
            (quarticFeedbackBase m₀ depthG 0) fixed₀_hi twoBandDrivenGrowth)).coefficient
      let middle₁ := historyFineReturnBook cost₁ 0 extra₀
      let extra₁ := (pricesOf middle₁).chart 1 *
        ((enlargedHistoryCellRate L n R_harm (pricesOf middle₁).primaryCount).times
          (historyFineSingleRate (((bookOf middle₁).1 1).positiveRate)
            (quarticFeedbackBase m₀ depthG 1) fixed₁_hi twoBandDrivenGrowth)).coefficient
      let K₁p := twoTierCost₁Padded (q := q) j₀ dual basis A windows.geometry r m₀ rawRates cost₁ extra₀ extra₁ C_P
      MaterialGridMeanData (q := q) j₀ dual basis site φ_L tune_L r m₀ rawRates K₁p U U U 0)
    (hMean0_hi :
      let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows
      let live_L := site.withMaterialPhases φ_L tune_L
      ∀ a z, z ∈ site.obs a → ∃ mf : ℝ, meanRate₀_hi.Pays site.amplitude site.δ (par.β + par.η) 1 mf ∧
        ∀ k ≤ N_Y, (w₀ : ℝ) ^ k *
          ‖iteratedFDeriv ℝ (k + 1) ((finiteNormalMean Finset.univ md₀.summands).field ∘
            ((live_L.chart a).symm : X → M)) z‖ ≤ mf)
    -- Band-1 execution callback on any unit `ForcingJet J₂ coarse` demand `T_unit`
    (hBand1Runner :
      let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows
      let φ_both := mergeLeftRightPhases φ_L φ_R
      let tune_both := mergeLeftRightWaves tune_L tune_R
      let keyOwner_both := mergeLeftRightKeys keyOwner_L keyOwner_R
      let keyCenter_both := mergeLeftRightKeys keyCenter_L keyCenter_R
      let keyScale_both := mergeLeftRightKeys keyScale_L keyScale_R
      let live_both := site.withMaterialPhases φ_both tune_both
      let m₀ := stageNextGrade r
      let depthₛ := nativeGridFeedbackDepth n r
      let order₁ := quarticFeedbackSourceOrder m₀ depthₛ 1
      let N_inR := L₂_2 + 3 + depthₛ
      let N_P := max order₁ N_inR
      let L_cnt := twoBandStageACountLoss n r dv c_exp
      let rawRates : Fin 3 → MixedInverseRates := fun _ => MaterialGridKernelCosts.rates basis rates_W2
      let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
      let coarse : Pos := ⟨Real.sqrt (p.amplitude ^ blockExponent r),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos p.positive _)⟩
      let meshFine : Pos := ⟨Real.sqrt (p.amplitude ^ (blockExponent r + 2 * par.β)),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos p.positive _)⟩
      let lay₁ := Σ q : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))),
        Fin 1 × Fin (atoms₁ q.1 q.2).count
      let room₁ := fun v : Fin (Fintype.card lay₁) => ((Fintype.equivFin lay₁).symm v).1.1
      ∀ (T_unit : symTensorSubmodule n M),
        (∀ o : L, ForcingJet J₂ coarse (site.chart o).target (site.obs o)
          (chartTensorField (site.chart o) T_unit.val) 1) →
        ∃ (P₀ : Weight) (coverP₀ : MixedPrimaryCover live_both P₀)
          (mean₀ : MaterialGridMeanData (q := q) j₀ dual basis
            ({ site with demand := T_unit }) φ_both tune_both r m₀ rawRates rawCost₀ P₀ U U 0)
          (emb₁ : Fin P₀.weight.count → Fin (Fintype.card lay₁)),
          Injective emb₁ ∧
          P₀.weight.mean = 0 ∧
          (∀ l, ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, Y) ∞ (P₀.weight.imagField l)) ∧
          (∀ v, P₀.label v = Finsupp.single (.inr (emb₁ v).val) 1 ∧
            coverP₀.primary v = .inr (emb₁ v).val ∧
            coverP₀.source v = own₁ (room₁ (emb₁ v)).val ∧
            coverP₀.body v ⊆ (site.chart (coverP₀.source v)).target ∧
            (site.chart (coverP₀.source v)).symm '' coverP₀.body v ⊆ site.window (coverP₀.source v) ∧
            coverP₀.body v ⊆ closedBall (R₁ (room₁ (emb₁ v)).val).center (4 * (coarse : ℝ)) ∩
              closedBall (src₁ (emb₁ v)).center (Real.sqrt (n : ℝ) * ((meshFine : ℝ) * (2 / p.amplitude ^ par.β)))) ∧
          KeyCenteredSupport site keyOwner_both keyCenter_both
            (2 * Real.sqrt (n : ℝ) * (meshFine : ℝ) * p.amplitude ^ (-par.β)) P₀ ∧
          (∀ a z, z ∈ site.obs a →
            Nonempty (Stage0MarginPrices P₀.weight site.reference (site.chart a) z (B.block (r + 1)).grade
              site.σ site.amplitude site.δ 1 1 (1 / 80 : ℝ))) ∧
          (∀ key : Reg, ∀ a z, z ∈ site.obs a →
            LetterAttenuatedVelocityWindow live_both P₀ a order₁ P_Z meshFine ⟨C_P, cost₁.primary.loss⟩ (par.β + par.η) 0
              keyOwner_both keyCenter_both keyScale_both key C_P0 z) ∧
          (∀ key : Reg, ∀ a z, z ∈ site.obs a →
            LetterAttenuatedVelocityWindow live_both P₀ a N_P P_Z meshFine P_P0_hi (par.β + par.η) 0
              keyOwner_both keyCenter_both keyScale_both key C_P0 z) ∧
          (∀ a z, z ∈ live_both.obs a →
            site.amplitude * mean₀.value a z ≤
              (C_M : ℝ) * (site.amplitude ^ (1 - (0 : ℝ)) * site.δ ^ (-3 / 2 : ℝ))))
    -- Acyclic 3-stage Weighted-Hermite & collar bundle from `exists_threeStage_weighted_solves_and_caps`
    (hStageC :
      let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows
      let cmp := original_charged_chart_displacement_near A windows.geometry
      let δ_cmp := cmp.choose
      let A_cmp := cmp.choose_spec.2.choose
      let R_harm : ℝ≥0 := twoBandHarmCoeff n A_cmp
      let L_cnt := twoBandStageACountLoss n r dv c_exp
      let m₀ := stageNextGrade r
      let depthG := nativeGridFeedbackDepth n r
      let rawRates : Fin 3 → MixedInverseRates := fun _ => MaterialGridKernelCosts.rates basis rates_W2
      let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
      let fixed₀_hi := prestateHarmonicFixedOfOrder grade_hi_0 freq K_slow_0
      let fixed₁_hi := prestateHarmonicFixedOfOrder grade_hi_1 freq K_slow_1
      let pricesOf := fun K : NativeGridSeedCosts =>
        K.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀
      let bookOf := fun K : NativeGridSeedCosts =>
        prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ depthG
          (fun t => (rawRates t).buffered) (pricesOf K) (nativeGridCountRate L n)
      let extra₀ := (pricesOf cost₁).chart 0 *
        ((enlargedHistoryCellRate L n R_harm (pricesOf cost₁).primaryCount).times
          (historyFineSingleRate (((bookOf cost₁).1 0).positiveRate)
            (quarticFeedbackBase m₀ depthG 0) fixed₀_hi twoBandDrivenGrowth)).coefficient
      let middle₁ := historyFineReturnBook cost₁ 0 extra₀
      let extra₁ := (pricesOf middle₁).chart 1 *
        ((enlargedHistoryCellRate L n R_harm (pricesOf middle₁).primaryCount).times
          (historyFineSingleRate (((bookOf middle₁).1 1).positiveRate)
            (quarticFeedbackBase m₀ depthG 1) fixed₁_hi twoBandDrivenGrowth)).coefficient
      let K₁p := twoTierCost₁Padded (q := q) j₀ dual basis A windows.geometry r m₀ rawRates cost₁ extra₀ extra₁ C_P
      let mid₁p := twoTierMiddle₁Padded (q := q) j₀ dual basis A windows.geometry r m₀ rawRates cost₁ extra₀ extra₁ C_P
      let K₂ := twoTierCost₂ (q := q) j₀ dual basis A windows.geometry r m₀ rawRates cost₁ extra₀ extra₁ C_P
      let K₂f := twoTierCost₂Final (q := q) j₀ dual basis A windows.geometry r m₀ rawRates cost₁ extra₀ extra₁ C_P
      let L_A := twoTierTightLoss (q := q) j₀ dual basis A windows.geometry r m₀ rawRates cost₁
      let P_Y_hi := attenuatedStage0RatePre (q := q) j₀ dual basis A windows.geometry r m₀ rawRates
        K₁p R_harm N_Y fixed₀_hi meanRate₀_hi P₁_hi
      let P_Z_hi := attenuatedStage1RatePre (q := q) j₀ dual basis A windows.geometry r m₀ rawRates
        middle₁ mid₁p R_harm N_Z fixed₁_hi P₁_hi P_Y_hi
      let P_P_hi := P_P0_hi.times ⟨1, L_A⟩
      let P_R_hi := attenuatedCrossRatePre (q := q) j₀ dual basis A windows.geometry r m₀ rawRates K₂ L₂_2 P₁_hi P_P_hi
      let P_V2_hi := P_Y_hi.plus P_P_hi
      let P_Z2_hi := P_Z_hi.plus P_R_hi
      let C_Y := max 1 (2 * max C_U (max 0 0))
      let C_Z := max 1 (2 * max C_U (max C_Y 0))
      let C_R := max 1 (2 * max C_U (max C_P0 0))
      let R0 := twoBandSuppCoeff0 n A_cmp
      let R1 := twoBandSuppCoeff1 n A_cmp
      let R2 := twoBandSuppCoeff2 n A_cmp
      let e := blockExponent r
      let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ e),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      let w : ℝ := 33 * site.amplitude ^ (e / 2 - e / 640) / 128
      let parA := twoBandStageAPar n r dv c_exp
      -- (A) Collar & palette gates
      (((site.scale : ℝ) * (2 * materialGridRadius n coarse) ≤ δ_cmp ∧
        (site.scale : ℝ) * ((8 * R1 + 8 * R2) * (coarse : ℝ) * site.amplitude ^ (-parA.β)) ≤ δ_cmp ∧
        8 * R2 * (coarse : ℝ) * site.amplitude ^ (-parA.β) ≤ w / 2) ∧
       ((coarse : ℝ) ≤ w ∧ w⁻¹ ≤ (site.amplitude ^ (e + 2 * parA.β)) ^ (-3 / 2 : ℝ)) ∧
       ((2 * A_cmp * (A_cmp + 1) + 2) * ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-parA.β)) ≤ δ_cmp ∧
        2 * (A_cmp + 1) * ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-parA.β)) ≤ δ_cmp ∧
        (2 * A_cmp + 2) * ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-parA.β)) ≤ δ_cmp ∧
        (2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp ∧
        2 * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp ∧
        (R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-parA.β) ≤ w)) ∧
      -- (B) Stage-0 `EnlargedBand0AttenuatedStage` oracle
      (∀ {Cut : Type uL} [DecidableEq Cut] [Fintype Cut]
          (rim' : MaterialPhaseCollar site.atlas site.window)
          (phase : Reg → M → ℝ) (wave : Reg → ℝ)
          {U' : Weight}
          (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U' U' U' 0 Cut)
          (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U')
          (rooms : roomPaletteBound site phase wave G cover)
          (origin' : L → X) (cellIdx : Cut → Fin n → ℤ)
          (uniqueCell : Injective (fun c ↦ (G.origin c, cellIdx c)))
          (sourceBody : ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c))
          (hmask : ∀ c, (G.partition c : M → ℝ) =
            physicalGridMask site.atlas site.center site.scale origin' coarse (G.origin c) (cellIdx c))
          (hcarry' : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
          (hObsWin' : ∀ o z, z ∈ site.obs o → (site.chart o).symm z ∈ site.window o)
          (charged : cover.countRate ≤
            (K₁p.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.coefficient)
          (lossBound : (cover.loss : ℝ) ≤
            ((K₁p.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.loss : ℝ) *
              (parA.β + parA.η))
          (wPos : Pos) (scaleW : (wPos : ℝ) = w)
          (keyOwner : Reg → L) (keyCenter : Reg → X) (keyScale : Reg → Pos)
          {ord' : ℕ} (hord : twoBandStageAReqRowOrd.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 0 grade_hi_0 P_Y + 1 ≤ ord')
          (hNle : N_Y ≤ grade_hi_0 + 2)
          (hWaveBand0 : ∀ key : Reg, wave key = site.amplitude ^ e)
          (hPalHit : ∀ (cell : Cut) (key : Reg), key ∈ G.palette cell →
            ∃ p₀ ∈ tsupport (G.partition cell),
              p₀ ∈ (site.chart (keyOwner key)).symm ''
                Metric.closedBall (keyCenter key) (2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-parA.β)))
          (hKeyWit : ∀ key : Reg,
            KeySlotConditioningWitness.{uM, uL, uHost} j₀ site rim' phase wave
              keyOwner keyCenter keyScale r parA ord' wPos
              floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key)
          (hUatt : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
            LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) U' o
              (twoBandStageAReqOrder.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 0 grade_hi_0 P_Y)
              (twoBandStageAReqMoment.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 0 grade_hi_0 P_Y)
              (keyScale key) P₁_hi (parA.β + parA.η) 0 keyOwner keyCenter keyScale key C_U z),
          let win₀ : Cut → Set M := fun c ↦
            { y : M | y ∈ (site.chart (G.origin c)).source ∧
              site.chart (G.origin c) y ∈ closedBall (nativeGridCenter (origin' (G.origin c)) coarse (cellIdx c))
                ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-parA.β)) }
          Nonempty (EnlargedBand0AttenuatedStage (q := q) (t := 0) j₀ dual basis site phase wave r m₀
            rawRates K₁p origin' coarse cellIdx R_harm keyOwner keyCenter keyScale P_Y
            (8 * R0 * (coarse : ℝ) * site.amplitude ^ (-parA.β))
            N_Y fixed₀_hi twoBandDrivenGrowth G win₀)) ∧
      -- (C) Stage-1 `EnlargedBand0AttenuatedStage` oracle
      (∀ {Cut : Type uL} [DecidableEq Cut] [Fintype Cut]
          (rim' : MaterialPhaseCollar site.atlas site.window)
          (phase : Reg → M → ℝ) (wave : Reg → ℝ)
          {U' Y' : Weight}
          (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U' Y' U' 1 Cut)
          (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U')
          (rooms : roomPaletteBound site phase wave G cover)
          (origin' : L → X) (cellIdx : Cut → Fin n → ℤ)
          (uniqueCell : Injective (fun c ↦ (G.origin c, cellIdx c)))
          (sourceBody : ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c))
          (hmask : ∀ c, (G.partition c : M → ℝ) =
            physicalGridMask site.atlas site.center site.scale origin' coarse (G.origin c) (cellIdx c))
          (hcarry' : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
          (hObsWin' : ∀ o z, z ∈ site.obs o → (site.chart o).symm z ∈ site.window o)
          (charged : cover.countRate ≤
            (mid₁p.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.coefficient)
          (lossBound : (cover.loss : ℝ) ≤
            ((mid₁p.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.loss : ℝ) *
              (parA.β + parA.η))
          (wPos : Pos) (scaleW : (wPos : ℝ) = w)
          (keyOwner : Reg → L) (keyCenter : Reg → X) (keyScale : Reg → Pos)
          {ord' : ℕ} (hord : twoBandStageAReqRowOrd.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 1 grade_hi_1 P_Z + 1 ≤ ord')
          (hNle : N_Z ≤ grade_hi_1 + 2)
          (hWaveBand0 : ∀ key : Reg, wave key = site.amplitude ^ e)
          (hPalHit : ∀ (cell : Cut) (key : Reg), key ∈ G.palette cell →
            ∃ p₀ ∈ tsupport (G.partition cell),
              p₀ ∈ (site.chart (keyOwner key)).symm ''
                Metric.closedBall (keyCenter key) (8 * R0 * (coarse : ℝ) * site.amplitude ^ (-parA.β)))
          (hKeyWit : ∀ key : Reg,
            KeySlotConditioningWitness.{uM, uL, uHost} j₀ site rim' phase wave
              keyOwner keyCenter keyScale r parA ord' wPos
              floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key)
          (hLV : P_Y_hi.loss ≤ ((bookOf mid₁p).2 1).loss)
          (hUatt : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
            LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) U' o
              (twoBandStageAReqOrder.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 1 grade_hi_1 P_Z)
              (twoBandStageAReqMoment.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 1 grade_hi_1 P_Z)
              (keyScale key) P₁_hi (parA.β + parA.η) 0 keyOwner keyCenter keyScale key C_U z)
          (hYatt : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
            LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) Y' o
              (twoBandStageAReqOrder.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 1 grade_hi_1 P_Z)
              (twoBandStageAReqMoment.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 1 grade_hi_1 P_Z)
              (keyScale key) P_Y_hi (parA.β + parA.η) 1 keyOwner keyCenter keyScale key C_Y z),
          let win₀ : Cut → Set M := fun c ↦
            { y : M | y ∈ (site.chart (G.origin c)).source ∧
              site.chart (G.origin c) y ∈ closedBall (nativeGridCenter (origin' (G.origin c)) coarse (cellIdx c))
                ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-parA.β)) }
          Nonempty (EnlargedBand0AttenuatedStage (q := q) (t := 1) j₀ dual basis site phase wave r m₀
            rawRates mid₁p origin' coarse cellIdx R_harm keyOwner keyCenter keyScale P_Z
            (8 * R1 * (coarse : ℝ) * site.amplitude ^ (-parA.β))
            N_Z fixed₁_hi twoBandDrivenGrowth G win₀)) ∧
      -- (D) Stage-2 two-band left-sector-orthogonal `EnlargedDrivenStage` oracle
      (∀ {Cut : Type uL} [DecidableEq Cut] [Fintype Cut]
          (rim' : MaterialPhaseCollar site.atlas site.window)
          (phase : Reg → M → ℝ) (wave : Reg → ℝ)
          {U' Y' P' Z' R' : Weight}
          (hUord : U'.hasLetterOrder 1) (hYord : Y'.hasLetterOrder 2) (hZord : Z'.hasLetterOrder 3)
          (hUleft : HasOnlyLeftLabels U') (hYleft : HasOnlyLeftLabels Y') (hZleft : HasOnlyLeftLabels Z')
          (hPonly : HasOnlyRightLabels P') (hPsome : HasSomeRightLabel P') (hPmean : P'.weight.mean = 0)
          (hRsome : HasSomeRightLabel R') (hRmean : R'.weight.mean = 0)
          (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U'
            (appendMixedWeight Y' P') (appendMixedWeight Z' R') 2 Cut)
          (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) U')
          (rooms : roomPaletteBound site phase wave G cover)
          (origin' : L → X) (cellIdx : Cut → Fin n → ℤ)
          (uniqueCell : Injective (fun c ↦ (G.origin c, cellIdx c)))
          (sourceBody : ∀ c, G.body c = site.chart (G.origin c) '' tsupport (G.partition c))
          (hmask : ∀ c, (G.partition c : M → ℝ) =
            physicalGridMask site.atlas site.center site.scale origin' coarse (G.origin c) (cellIdx c))
          (hcarry' : ∀ o, tsupport (site.atlas.part o) ⊆ site.window o)
          (hObsWin' : ∀ o z, z ∈ site.obs o → (site.chart o).symm z ∈ site.window o)
          (charged : cover.countRate ≤
            (K₂f.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.coefficient)
          (lossBound : (cover.loss : ℝ) ≤
            ((K₂f.physicalAtlasPrices site.atlas site.window site.closed site.inside r m₀).primaryCount.loss : ℝ) *
              (parA.β + parA.η))
          (wPos : Pos) (scaleW : (wPos : ℝ) = w)
          (keyOwner : Reg → L) (keyCenter : Reg → X) (keyScale : Reg → Pos)
          (hScaleL' : ∀ u : ℕ, (keyScale (.inl u) : ℝ) = (coarse : ℝ))
          (hScaleR' : ∀ v : ℕ, (keyScale (.inr v) : ℝ) = Real.sqrt (site.amplitude ^ (e + 2 * parA.β)))
          {ord' : ℕ} (hord : twoBandStageAReqRowOrd.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 2 grade_hi_2 0 + 1 ≤ ord')
          (hPalHit : ∀ (cell : Cut) (key : Reg), key ∈ G.palette cell →
            ∃ p₀ ∈ tsupport (G.partition cell),
              p₀ ∈ (site.chart (keyOwner key)).symm ''
                Metric.closedBall (keyCenter key) (8 * R1 * (coarse : ℝ) * site.amplitude ^ (-parA.β)))
          (hKeyWit : ∀ key : Reg,
            KeySlotConditioningWitness.{uM, uL, uHost} j₀ site rim' phase wave
              keyOwner keyCenter keyScale r parA ord' wPos
              floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key)
          (hLU2 : P₁_hi.loss ≤ ((bookOf K₂f).2 0).loss)
          (hLV2 : P_V2_hi.loss ≤ ((bookOf K₂f).2 1).loss)
          (hLZ2 : P_Z2_hi.loss ≤ ((bookOf K₂f).2 2).loss)
          (meshFine : Pos) (hFineEq : (meshFine : ℝ) = Real.sqrt (site.amplitude ^ (e + 2 * parA.β)))
          (hUatt_fine : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
            LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) U' o
              (twoBandStageAReqOrder.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
              (twoBandStageAReqMoment.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
              meshFine P₁_hi (parA.β + parA.η) 0 keyOwner keyCenter keyScale key C_U z)
          (hVatt_fine : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
            LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) (appendMixedWeight Y' P') o
              (twoBandStageAReqOrder.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
              (twoBandStageAReqMoment.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
              meshFine P_V2_hi (parA.β + parA.η) 1 keyOwner keyCenter keyScale key (max C_Y C_P0) z)
          (hZatt_fine : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
            LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) (appendMixedWeight Z' R') o
              (twoBandStageAReqOrder.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
              (twoBandStageAReqMoment.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
              meshFine P_Z2_hi (parA.β + parA.η) 2 keyOwner keyCenter keyScale key (max C_Z C_R) z)
          (hUatt_coarse : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
            LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) U' o
              (twoBandStageAReqOrder.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
              (twoBandStageAReqMoment.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
              coarse P₁_hi (parA.β + parA.η) 0 keyOwner keyCenter keyScale key C_U z)
          (hYatt_coarse : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
            LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) Y' o
              (twoBandStageAReqOrder.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
              (twoBandStageAReqMoment.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
              coarse P_V2_hi (parA.β + parA.η) 1 keyOwner keyCenter keyScale key (max C_Y C_P0) z)
          (hZatt_coarse : ∀ key : Reg, ∀ o z, z ∈ site.obs o →
            LetterAttenuatedVelocityWindow (site.withMaterialPhases phase wave) Z' o
              (twoBandStageAReqOrder.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
              (twoBandStageAReqMoment.{uM, uHost} n r M S₀ parA floor cap_ang hfloor hcap_ang 2 grade_hi_2 0)
              coarse P_Z2_hi (parA.β + parA.η) 2 keyOwner keyCenter keyScale key (max C_Z C_R) z),
          let win₀ : Cut → Set M := fun c ↦
            { y : M | y ∈ (site.chart (G.origin c)).source ∧
              site.chart (G.origin c) y ∈ closedBall (nativeGridCenter (origin' (G.origin c)) coarse (cellIdx c))
                ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-parA.β)) }
          Nonempty (EnlargedDrivenStage site phase wave r m₀ G win₀))) :
    PhysicalQuarticPacketSolve A centers s hs B.block g Fstar ((s : ℝ) * μ) r par.β p := by
  classical
  -- Unify free `par` with `twoTierSampling` once (zero dependent casts!)
  subst hSampEq
  -- Abbreviations matching `physicalQuarticPacketSolve_of_twoBand_attenuated_driven`
  let m₀ := stageNextGrade r
  let depthₛ := nativeGridFeedbackDepth n r
  let cmp := original_charged_chart_displacement_near A windows.geometry
  let δ_cmp := cmp.choose
  let A_cmp := cmp.choose_spec.2.choose
  have hA1 : 1 ≤ A_cmp := cmp.choose_spec.2.choose_spec.1
  have hCmpSite : ChargedAtlasComparisonNear A windows.geometry δ_cmp A_cmp := cmp.choose_spec.2.choose_spec.2
  let R_harm : ℝ≥0 := twoBandHarmCoeff n A_cmp
  let L_cnt := twoBandStageACountLoss n r dv c_exp
  let rawRates : Fin 3 → MixedInverseRates := fun _ => MaterialGridKernelCosts.rates basis rates_W2
  let kernels : Fin 3 → MaterialGridKernelCosts := fun _ => budget_W2
  let fixed₀_hi := prestateHarmonicFixedOfOrder grade_hi_0 freq K_slow_0
  let fixed₁_hi := prestateHarmonicFixedOfOrder grade_hi_1 freq K_slow_1
  let cost₁ := twoTierBaseCost n r m₀ C_prim C_cnt L_cnt C_mean0 fee hfee
  let R0 := twoBandSuppCoeff0 n A_cmp
  let R1 := twoBandSuppCoeff1 n A_cmp
  let R2 := twoBandSuppCoeff2 n A_cmp
  have hLadder := twoBandRadiusLadder_spec n hA1
  have hGe1 := twoBandSuppCoeff_ge_one n A_cmp
  have hMono := twoBandSuppCoeff_mono n hA1
  have hSqLeRh : Real.sqrt (n : ℝ) ≤ (R_harm : ℝ) := by
    have h1 := hLadder.2.2.2
    have h2 : 0 ≤ A_cmp * (8 * R1 + 8 * R2) := by
      have := hGe1.2.1; have := hGe1.2.2; positivity
    dsimp only [R_harm]; linarith only [h1, h2]
  have hLcnt : (n : ℝ≥0) + (depthₛ : ℝ≥0) ≤ L_cnt := twoBandStageACountLoss_ge_n_add_depth n r dv c_exp hc1
  let par := twoTierSampling (q := q) j₀ dual basis A windows.geometry r m₀ rawRates cost₁
    ((cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).chart 0 *
      ((enlargedHistoryCellRate L n R_harm
          (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).primaryCount).times
        (historyFineSingleRate
          (((prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ depthₛ
            (fun t => (rawRates t).buffered)
            (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀)
            (nativeGridCountRate L n)).1 0).positiveRate)
          (quarticFeedbackBase m₀ depthₛ 0) fixed₀_hi twoBandDrivenGrowth)).coefficient)
    (((historyFineReturnBook cost₁ 0
        ((cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).chart 0 *
          ((enlargedHistoryCellRate L n R_harm
              (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).primaryCount).times
            (historyFineSingleRate
              (((prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ depthₛ
                (fun t => (rawRates t).buffered)
                (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀)
                (nativeGridCountRate L n)).1 0).positiveRate)
              (quarticFeedbackBase m₀ depthₛ 0) fixed₀_hi twoBandDrivenGrowth)).coefficient)).physicalAtlasPrices
        A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).chart 1 *
      ((enlargedHistoryCellRate L n R_harm
          ((historyFineReturnBook cost₁ 0
            ((cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).chart 0 *
              ((enlargedHistoryCellRate L n R_harm
                  (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).primaryCount).times
                (historyFineSingleRate
                  (((prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ depthₛ
                    (fun t => (rawRates t).buffered)
                    (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀)
                    (nativeGridCountRate L n)).1 0).positiveRate)
                  (quarticFeedbackBase m₀ depthₛ 0) fixed₀_hi twoBandDrivenGrowth)).coefficient)).physicalAtlasPrices
            A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).primaryCount).times
        (historyFineSingleRate
          (((prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ depthₛ
            (fun t => (rawRates t).buffered)
            ((historyFineReturnBook cost₁ 0
              ((cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).chart 0 *
                ((enlargedHistoryCellRate L n R_harm
                    (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀).primaryCount).times
                  (historyFineSingleRate
                    (((prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ depthₛ
                      (fun t => (rawRates t).buffered)
                      (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀)
                      (nativeGridCountRate L n)).1 0).positiveRate)
                    (quarticFeedbackBase m₀ depthₛ 0) fixed₀_hi twoBandDrivenGrowth)).coefficient)).physicalAtlasPrices
              A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀)
            (nativeGridCountRate L n)).1 1).positiveRate)
          (quarticFeedbackBase m₀ depthₛ 1) fixed₁_hi twoBandDrivenGrowth)).coefficient) C_P
  let site := reachedMixedPhysicalSite A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows
  let live_L := site.withMaterialPhases φ_L tune_L
  let φ_both := mergeLeftRightPhases φ_L φ_R
  let tune_both := mergeLeftRightWaves tune_L tune_R
  let keyOwner_both := mergeLeftRightKeys keyOwner_L keyOwner_R
  let keyCenter_both := mergeLeftRightKeys keyCenter_L keyCenter_R
  let keyScale_both := mergeLeftRightKeys keyScale_L keyScale_R
  let live_both := site.withMaterialPhases φ_both tune_both
  let coarse : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent r),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let meshFine : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent r + 2 * par.β)),
    Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
  let R_key0 : ℝ := 8 * R0 * (coarse : ℝ) * site.amplitude ^ (-par.β)
  let R_key1 : ℝ := 8 * R1 * (coarse : ℝ) * site.amplitude ^ (-par.β)
  let CU := band0EnlargedPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA1) sheets₀ slots₀
  let CP := band1EnlargedPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA1) sheets₁ slots₁
  let L_cov : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩
  have hLcovLe : (L_cov : ℝ) ≤ (L_cnt : ℝ) * (par.β + par.η) := by
    have h2n : (2 * (n : ℝ)) ≤ (L_cnt : ℝ) := by
      have := twoBandStageACountLoss_ge_two_n n r dv c_exp
      exact_mod_cast this
    have hβle : par.β ≤ par.β + par.η := by linarith only [par.eta_pos]
    calc
      (L_cov : ℝ) = (2 * (n : ℝ)) * par.β := by dsimp only [L_cov]; push_cast; ring
      _ ≤ (L_cnt : ℝ) * par.β := mul_le_mul_of_nonneg_right h2n par.beta_pos.le
      _ ≤ (L_cnt : ℝ) * (par.β + par.η) := mul_le_mul_of_nonneg_left hβle (NNReal.coe_nonneg _)
  -- Rewrite Stage-C hypotheses from `twoBandStageAPar` to `par` using `hParDef`
  have hParSym : twoBandStageAPar n r dv c_exp = par := hParDef.symm
  rw [hParSym] at hStageC hOrd0 hOrd1 hOrd2 hUatt_S0 hUatt_S1 hStage1ReqLe hStage2ReqLe
  obtain ⟨hCollarGates, hS0, hS1, hS2⟩ := hStageC
  have hKeyScaleL_eq (k : Reg) : keyScale_L k = coarse := Subtype.ext (hScaleL k)
  have hKeyScaleR_eq (k : Reg) : keyScale_R k = meshFine := Subtype.ext (hScaleR k)
  -- Band-0 coarse carrier oracle via `emptyPrimaryCover` (before Band-1 `P₀` exists!)
  let lay₀ := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))),
    Fin 1 × Fin (atoms₀ q.1 q.2).count
  let lay₁ := Σ q : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))),
    Fin 1 × Fin (atoms₁ q.1 q.2).count
  have hBand0CarrierOracle :
      ∀ (o : L) (idx : Fin n → ℤ),
        (physicalGridSourceBody A site.center site.scale origin coarse o idx).Nonempty →
        let pal₀ := fourierCellPrimaryPalette live_L U coverU o
          (twoPartitionEnlargedWindow site origin coarse o idx R_hit)
        ∀ (m : Reg →₀ ℤ), m.support ⊆ pal₀ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
          Nonempty (MaterialGridCarrierSource (q := q) live_L j₀ dual basis rates_W2 budget_W2 J_car o m
            (nativeGridCenter (origin o) coarse idx) (materialGridRadius n coarse) (blockExponent r)
            (materialCenterReserve site.amplitude par.detLoss fee)) := by
    intro o idx hNe
    exact (hCarrierTransfer coverU (emptyPrimaryCover live_both) emb₀
      (fun u => (hUmeta u).2.2.1) (fun u => (hUmeta u).2.1) (fun u => (hUmeta u).2.2.2.2.2)
      Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 o idx hNe).1
  -- Center & ball bounds on `U` for `Neon2MainTwoBandCarrierGlue`
  let centerU : Fin U.weight.count → X := fun u => (src₀ (emb₀ u)).center
  have hBodyBallU (u : Fin U.weight.count) (z : X) (hz : z ∈ coverU.body u) :
      dist z (centerU u) ≤ Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)) :=
    mem_closedBall.mp (((hUmeta u).2.2.2.2.2 hz).2)
  have hLeftLabelsU : HasOnlyLeftLabels U := fun u k => by
    rw [(hUmeta u).1, Finsupp.single_eq_of_ne (by simp)]
  have hLeftPrimU : ∀ u, ∃ k, coverU.primary u = .inl k := fun u => ⟨(emb₀ u).val, (hUmeta u).2.1⟩
  have hPowGe1 : (1 : ℝ) ≤ site.amplitude ^ (-par.β) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_nonpos.mpr par.beta_pos.le)
  have hCoarsePos : 0 < (coarse : ℝ) := coarse.property
  have hPowPos : 0 < site.amplitude ^ (-par.β) := Real.rpow_pos_of_pos site.positive _
  have hSqrtLeRhit : Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ R_hit := by
    have h1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) + 1 := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith [Real.sq_sqrt hn, Real.sqrt_nonneg (n : ℝ)]
    exact (mul_le_mul_of_nonneg_right h1 hCoarsePos.le).trans hRhitCross
  -- Radius ladder inequalities for Stages 0, 1, 2
  have h2sqLeR0 : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) ≤ R_key0 := by
    have h1 : 2 * Real.sqrt (n : ℝ) ≤ 8 * R0 := hMono.1.trans (by linarith only [hGe1.1])
    dsimp only [R_key0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hCoarsePos.le) hPowPos.le
  have hR0LeR1 : R_key0 ≤ R_key1 := by
    have h1 : 8 * R0 ≤ 8 * R1 := by linarith only [hMono.2.1.trans hMono.2.2.1]
    dsimp only [R_key0, R_key1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hCoarsePos.le) hPowPos.le
  have hR1LeW2 : R_key1 ≤ (w₀ : ℝ) / 2 := by
    have h1 : 8 * R1 ≤ 8 * R2 := by linarith only [hMono.2.2.2.1.trans hMono.2.2.2.2]
    have h2 : R_key1 ≤ 8 * R2 * (coarse : ℝ) * site.amplitude ^ (-par.β) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hCoarsePos.le) hPowPos.le
    exact h2.trans (by simpa only [hw₀Eq] using hCollarGates.1.2.2)
  have hR0LeW2 : R_key0 ≤ (w₀ : ℝ) / 2 := hR0LeR1.trans hR1LeW2
  have h2sqLeW2 : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) ≤ (w₀ : ℝ) / 2 :=
    h2sqLeR0.trans hR0LeW2
  -- Invoke `physicalQuarticPacketSolve_of_twoBand_attenuated_driven`!
  refine physicalQuarticPacketSolve_of_twoBand_attenuated_driven (q := q) j₀ dual basis
    A B centers s hs g Fstar smooth μ hμ hμ₁ r m₀ hm p windows hcarry hbook16
    rawRates kernels (fun _ => materialGridKernelCosts_rates_idempotent basis rates_W2)
    C_prim C_cnt L_cnt C_mean0 C_P C_M R_harm fixed₀_hi fixed₁_hi hLcnt rawCost₀ fraction hfee
    J₂ L₂_2 N_Y N_Z P_U P_Y P_Z hJ₂Z hL₂Z hNZY hPZY hPYU R_key0 R_key1
    P₁_hi meanRate₀_hi P_P0_hi hP1Loss hMean0Loss hPP0Loss hCU0 hCP0
    φ_L tune_L keyOwner_L keyCenter_L keyScale_L hAmpLim origin U coverU hUmean hLeftLabelsU hLeftPrimU
    hUprice hUatt_ord0 hUatt_NU CU CP L_cov L_cov C_cnt L_cov hCovUcnt (le_of_eq hCovUloss)
    hCntSumLe le_rfl le_rfl le_rfl hLcovLe md₀
    (fun a z hz => by
      obtain ⟨mf, hPays, hJet⟩ := hMean0_hi a z hz
      exact ⟨mf, hPays, fun k hk =>
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ coarse.property.le
          (by simpa only [hw₀Eq] using hCollarGates.2.1.1) k) (norm_nonneg _)).trans (hJet k hk)⟩)
    ?_ ?_ ?_
  · -- **Stage 0 (`G₀ = secondPriceGrid`)**
    intro box enough Cuts part G₀ coverXP_L win₀
    have hG₀spec := RegisteredGridSpectrum.on_rooms_spec live_L U U U 0 coverU.hasLetterOrder
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      (fun c : Cuts => c.val.1) part (physicalGridPartition_in_chart live_L origin coarse box enough)
    have hG₀pal (c : Cuts) : G₀.palette c = U.occupiedLetters (tsupport (G₀.partition c)) := by
      change G₀.palette c = U.occupiedLetters (tsupport (part c))
      simpa [occupiedFeedbackPalette] using (hG₀spec.2.2 c).2
    have hRooms₀ : roomPaletteBound site φ_L tune_L G₀ coverXP_L :=
      transport_stage0_roomPaletteBound E₀ 0 r par (w₀ : ℝ) hBumps₀ hWidths₀ sheets₀ slots₀ hCntLe₀
        coarse step₀ hStep₀ atoms₀ (fun i l => (hAtomsCnt₀ i l).le) coverU coverXP_L centerU emb₀ hEmb₀Inj
        (fun u => (hUmeta u).2.2.1) (fun u => hSrcCtr₀ (emb₀ u))
        (fun u => (hUmeta u).2.2.2.1) (fun u => (hUmeta u).2.2.2.2.1) hBodyBallU
        hA1 hCmpSite hcarry hCollarGates.2.2.2.2.2.1 (by simpa only [hw₀Eq] using hCollarGates.2.2.2.2.2.2)
        origin (fun c : Cuts => c.val.1) (fun c : Cuts => c.val.2) G₀ (fun _ => rfl) hG₀pal
        (le_add_of_nonneg_right bot_le |>.trans hCntSumLe) le_rfl
    have hPartWin₀ : ∀ c : Cuts, tsupport (part c) ⊆ win₀ c :=
      physicalGridPartition_subset_enlarged_win₀ A B centers s hs g Fstar smooth μ hμ hμ₁ r par p windows
        origin coarse R_harm hSqLeRh box enough
    have hCarrier0 : ∀ c : Cuts,
        let z := nativeGridCenter (origin c.val.1) coarse c.val.2
        closedBall z (materialGridRadius n coarse) ⊆ site.obs c.val.1 →
        ∀ l ∈ G₀.labels c, 2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := q) live_L j₀ dual basis (rawRates 0) (kernels 0)
          (max (quarticFeedbackSourceOrder m₀ depthₛ 0) (N_Y + 3 + depthₛ)) c.val.1 l z
          (materialGridRadius n coarse) (blockExponent r) (materialCenterReserve site.amplitude par.detLoss fee)) := by
      intro c _ _ l hl hCard
      exact stage0_carrier_of_enlarged_oracle site φ_L tune_L j₀ dual basis rates_W2 budget_W2 hJcar0
        origin coarse (fun c : Cuts => c.val.1) (fun c : Cuts => c.val.2) R_hit (blockExponent r)
        (materialCenterReserve site.amplitude par.detLoss fee) hSqrtLeRhit coverU G₀
        (fun _ => rfl) (fun _ => rfl) hG₀pal (fun _ => rfl) hBand0CarrierOracle c l hl hCard
    have hPalHit₀ := stage0_palette_hit_of_keyCenteredSupport site G₀ hG₀pal keyOwner_L keyCenter_L _ hKeySuppU
    have hPkg₀ := hS0 rim φ_L tune_L G₀ coverXP_L hRooms₀ origin (fun c : Cuts => c.val.2)
      (fun c₁ c₂ h => Subtype.ext (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))
      (fun _ => rfl) (fun _ => rfl) hcarry hObsWin le_rfl hLcovLe w₀ hw₀Eq
      keyOwner_L keyCenter_L keyScale_L hOrd0 hNYgr0 hTuneL hPalHit₀ hKeyWit_L
      (fun key o z hz => by rw [hKeyScaleL_eq key]; exact hUatt_S0 key o z hz)
    exact ⟨hRooms₀, hPartWin₀, hCarrier0, hPkg₀⟩
  · -- **Stage 1 (`G₁ = thirdPriceGrid`)**
    intro box enough Cuts part win₀ G₀ Y_w hYord _hYleft hYcar hYsingle hYmulti hPYLoss hYatt_NY G₁ coverXP_L
    have hG₀spec := RegisteredGridSpectrum.on_rooms_spec live_L U U U 0 coverU.hasLetterOrder
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      (fun c : Cuts => c.val.1) part (physicalGridPartition_in_chart live_L origin coarse box enough)
    have hG₀pal (c : Cuts) : G₀.palette c = U.occupiedLetters (tsupport (part c)) := by
      change G₀.palette c = U.occupiedLetters (tsupport (part c))
      simpa [occupiedFeedbackPalette] using (hG₀spec.2.2 c).2
    have hG₁spec := RegisteredGridSpectrum.on_rooms_spec live_L U Y_w U 1 coverU.hasLetterOrder
      (fun _ => hYord) (fun h => absurd h (by decide))
      (fun c : Cuts => c.val.1) part (physicalGridPartition_in_chart live_L origin coarse box enough)
    have hG₁pal (c : Cuts) : G₁.palette c =
        U.occupiedLetters (tsupport (G₁.partition c)) ∪ Y_w.occupiedLetters (tsupport (G₁.partition c)) := by
      change G₁.palette c = U.occupiedLetters (tsupport (part c)) ∪ Y_w.occupiedLetters (tsupport (part c))
      simpa [occupiedFeedbackPalette] using (hG₁spec.2.2 c).2
    have hYcarRaw : Y_w.carriedByRooms win₀ (fun c => U.occupiedLetters (tsupport (part c))) := by
      simpa only [hG₀pal] using hYcar
    have hRooms₁ : roomPaletteBound site φ_L tune_L G₁ coverXP_L :=
      transport_stage1_roomPaletteBound E₀ 0 r par (w₀ : ℝ) hBumps₀ hWidths₀ sheets₀ slots₀ hCntLe₀
        coarse step₀ hStep₀ atoms₀ (fun i l => (hAtomsCnt₀ i l).le) coverU coverXP_L centerU emb₀ hEmb₀Inj
        (fun u => (hUmeta u).2.2.1) (fun u => hSrcCtr₀ (emb₀ u))
        (fun u => (hUmeta u).2.2.2.1) (fun u => (hUmeta u).2.2.2.2.1) hBodyBallU
        hA1 hCmpSite hcarry hCollarGates.2.2.2.2.1 (by simpa only [hw₀Eq] using hCollarGates.2.2.2.2.2.2)
        origin (fun c : Cuts => c.val.1) (fun c : Cuts => c.val.2) hYcarRaw G₁ (fun _ => rfl) hG₁pal
        (le_add_of_nonneg_right bot_le |>.trans hCntSumLe) le_rfl
    have hRhitStage1 : ((2 * A_cmp + 2) * (R_harm : ℝ) + Real.sqrt (n : ℝ)) * (coarse : ℝ) * site.amplitude ^ (-par.β) ≤ R_hit := by
      have h1 : (2 * A_cmp + 2) * (R_harm : ℝ) + Real.sqrt (n : ℝ) ≤
          (2 * A_cmp * (A_cmp + 1) + 2) * (R_harm : ℝ) + Real.sqrt (n : ℝ) := by
        have : 2 * A_cmp + 2 ≤ 2 * A_cmp * (A_cmp + 1) + 2 := by nlinarith only [hA1]
        nlinarith [NNReal.coe_nonneg R_harm]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hCoarsePos.le) hPowPos.le).trans hRhit0
    have hCarrier1 : ∀ c : Cuts,
        let z := nativeGridCenter (origin c.val.1) coarse c.val.2
        closedBall z (materialGridRadius n coarse) ⊆ site.obs c.val.1 →
        ∀ l ∈ G₁.labels c, 2 ≤ l.support.card →
        Nonempty (MaterialGridCarrierSource (q := q) live_L j₀ dual basis (rawRates 1) (kernels 1)
          (max (quarticFeedbackSourceOrder m₀ depthₛ 1) (N_Z + 3 + depthₛ)) c.val.1 l z
          (materialGridRadius n coarse) (blockExponent r) (materialCenterReserve site.amplitude par.detLoss fee)) := by
      intro c _ _ l hl hCard
      exact stage1_carrier_of_enlarged_oracle site φ_L tune_L j₀ dual basis rates_W2 budget_W2 hJcar1
        hA1 hCmpSite hcarry origin coarse (fun c : Cuts => c.val.1) (fun c : Cuts => c.val.2)
        (R_harm : ℝ) par.β R_hit (blockExponent r) (materialCenterReserve site.amplitude par.detLoss fee)
        hSqLeRh par.beta_pos.le
        (by
          have h2 : 2 * ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) ≤
              (2 * A_cmp + 2) * ((R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) := by
            have hnn : 0 ≤ (R_harm : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) := by positivity
            nlinarith only [hA1, hnn]
          exact h2.trans hCollarGates.2.2.2.2.1)
        hRhitStage1 coverU hYcarRaw G₁ (fun _ => rfl) (fun _ => rfl) hG₁pal (fun _ => rfl)
        hBand0CarrierOracle c l hl hCard
    -- Key-centered support of `Y_w` at `R_key0`
    have hCollarOut0 : (site.scale : ℝ) * (2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) + R_key0) ≤ δ_cmp := by
      have h1 : 2 * Real.sqrt (n : ℝ) + 8 * R0 ≤ 8 * R1 + 8 * R2 := by
        have hR01 := hMono.2.1.trans hMono.2.2.1
        have hR12 := hMono.2.2.2.1.trans hMono.2.2.2.2
        linarith only [hMono.1, hR01, hR12, hGe1.1]
      have h2 : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) + R_key0 ≤
          (8 * R1 + 8 * R2) * (coarse : ℝ) * site.amplitude ^ (-par.β) := by
        dsimp only [R_key0]
        calc
          2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) + 8 * R0 * (coarse : ℝ) * site.amplitude ^ (-par.β)
              = (2 * Real.sqrt (n : ℝ) + 8 * R0) * ((coarse : ℝ) * site.amplitude ^ (-par.β)) := by ring
          _ ≤ (8 * R1 + 8 * R2) * ((coarse : ℝ) * site.amplitude ^ (-par.β)) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg hCoarsePos.le hPowPos.le)
          _ = (8 * R1 + 8 * R2) * (coarse : ℝ) * site.amplitude ^ (-par.β) := by ring
      exact (mul_le_mul_of_nonneg_left h2 site.scale.property.le).trans hCollarGates.1.2.1
    have hRadLe0 : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) +
        2 * A_cmp * materialGridRadius n coarse ≤ R_key0 := by
      have hGrid : materialGridRadius n coarse ≤ (Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) * site.amplitude ^ (-par.β) := by
        have h1 : materialGridRadius n coarse ≤ (Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) := le_rfl
        have h2 : 0 ≤ (Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) := by positivity
        calc
          materialGridRadius n coarse ≤ (Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) := h1
          _ = ((Real.sqrt (n : ℝ) + 1) * (coarse : ℝ)) * 1 := (mul_one _).symm
          _ ≤ ((Real.sqrt (n : ℝ) + 1) * (coarse : ℝ)) * site.amplitude ^ (-par.β) :=
              mul_le_mul_of_nonneg_left hPowGe1 h2
          _ = (Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) * site.amplitude ^ (-par.β) := by ring
      have hA0 : 0 ≤ A_cmp := zero_le_one.trans hA1
      have hLadder0 : 2 * Real.sqrt (n : ℝ) + 2 * A_cmp * (Real.sqrt (n : ℝ) + 1) ≤ 8 * R0 :=
        hLadder.1.1.trans (by linarith only [hGe1.1])
      dsimp only [R_key0]
      calc
        2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) + 2 * A_cmp * materialGridRadius n coarse
            ≤ 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) +
                2 * A_cmp * ((Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) * site.amplitude ^ (-par.β)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hGrid (by linarith only [hA0]))
        _ = (2 * Real.sqrt (n : ℝ) + 2 * A_cmp * (Real.sqrt (n : ℝ) + 1)) * ((coarse : ℝ) * site.amplitude ^ (-par.β)) := by ring
        _ ≤ (8 * R0) * ((coarse : ℝ) * site.amplitude ^ (-par.β)) :=
              mul_le_mul_of_nonneg_right hLadder0 (mul_nonneg hCoarsePos.le hPowPos.le)
        _ = 8 * R0 * (coarse : ℝ) * site.amplitude ^ (-par.β) := by ring
    have hKeySuppY : KeyCenteredSupport site keyOwner_L keyCenter_L R_key0 Y_w :=
      keyCenteredSupport_of_stage_single_multi site origin coarse (fun c : Cuts => c.val.1) (fun c : Cuts => c.val.2)
        (fun c => (part c : M → ℝ)) G₀.palette (fun _ => rfl) keyOwner_L keyCenter_L _ R_key0 hA1 hCmpSite hcarry
        (fun key => (keyBall_target_and_window_of_witness hObsWin hKeyWit_L h2sqLeW2 key).1)
        (fun key => (keyBall_target_and_window_of_witness hObsWin hKeyWit_L h2sqLeW2 key).2)
        (fun key => (keyBall_target_and_window_of_witness hObsWin hKeyWit_L hR0LeW2 key).1)
        hCollarGates.1.1 hCollarOut0 hRadLe0
        (stage0_palette_hit_of_keyCenteredSupport site G₀ (fun c => by rw [hG₀pal c]; rfl) keyOwner_L keyCenter_L _ hKeySuppU)
        Y_w hYsingle hYmulti
    have hPalHit₁ := stage1_palette_hit_of_keyCenteredSupport site G₁ hG₁pal keyOwner_L keyCenter_L R_key0
      (keyCenteredSupport_mono_radius h2sqLeR0 hKeySuppU) hKeySuppY
    have hPYLossMid :
        (attenuatedStage0RatePre (q := q) j₀ dual basis A windows.geometry r m₀ rawRates _ R_harm N_Y fixed₀_hi meanRate₀_hi P₁_hi).loss ≤
          ((prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ depthₛ
            (fun t => (rawRates t).buffered)
            ((twoTierMiddle₁Padded (q := q) j₀ dual basis A windows.geometry r m₀ rawRates cost₁ _ _ C_P).physicalAtlasPrices
              A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀)
            (nativeGridCountRate L n)).2 1).loss := by
      have hEqMid := (twoTier_slot1_and_slot2_dominance (q := q) j₀ dual basis A windows.geometry r m₀ rawRates cost₁ _ _ C_P).2.2.2.1
      have hEqMid1 := (att_historyFineReturnBook_loss_eq (q := q) j₀ dual basis A windows.geometry r m₀ rawRates cost₁ 0 _ 1).2
      have hMidSame :
          ((prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ depthₛ
            (fun t => (rawRates t).buffered)
            ((twoTierMiddle₁Padded (q := q) j₀ dual basis A windows.geometry r m₀ rawRates cost₁ _ _ C_P).physicalAtlasPrices
              A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀)
            (nativeGridCountRate L n)).2 1).loss =
          ((prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ depthₛ
            (fun t => (rawRates t).buffered)
            (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀)
            (nativeGridCountRate L n)).2 1).loss := by
        rw [hEqMid, hEqMid1]
      rw [hMidSame]; exact hPYLoss
    have hPkg₁ := hS1 rim φ_L tune_L G₁ coverXP_L hRooms₁ origin (fun c : Cuts => c.val.2)
      (fun c₁ c₂ h => Subtype.ext (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))
      (fun _ => rfl) (fun _ => rfl) hcarry hObsWin le_rfl hLcovLe w₀ hw₀Eq
      keyOwner_L keyCenter_L keyScale_L hOrd1 hNZgr1 hTuneL hPalHit₁ hKeyWit_L hPYLossMid
      (fun key o z hz => by rw [hKeyScaleL_eq key]; exact hUatt_S1 key o z hz)
      (fun key o z hz => by
        rw [hKeyScaleL_eq key]
        exact ((hYatt_NY key o z hz).lower_order hStage1ReqLe.1).lower_moment hStage1ReqLe.2)
    exact ⟨hRooms₁, hCarrier1, hPkg₁⟩
  · -- **Stage-2 Band-1 Producer & Stage-2 (`G₂ = fourthPriceGrid`) Oracles**
    intro box enough Cuts part win₀ G₀ Y_w Z_w hYord hZord hYleft hZleft hYcar hYsingle hYmulti
      G₁ hZcar hZsingle hZmulti T T_unit hTunitJet
    -- Execute Band-1 solver on `T_unit`
    obtain ⟨P₀, coverP₀, mean₀, emb₁, hEmb₁Inj, hP₀mean, hP₀imag, hP₀meta, hKeySuppP₀,
      hMarginP₀, hP₀att1, hP₀attNP, hVal₀⟩ := hBand1Runner T_unit hTunitJet
    have hP₀someR : HasSomeRightLabel P₀ := fun v => ⟨(emb₁ v).val, by rw [(hP₀meta v).1]; simp⟩
    have hP₀inr : ∀ v, ∃ j', coverP₀.primary v = .inr j' := fun v => ⟨(emb₁ v).val, (hP₀meta v).2.1⟩
    have hP₀onlyR : HasOnlyRightLabels P₀ := hasOnlyRightLabels_of_primary_inr coverP₀ hP₀inr
    let coverU_both := cover_withMaterialPhases_transport site φ_L φ_both tune_L tune_both coverU
    let centerP : Fin P₀.weight.count → X := fun v => (src₁ (emb₁ v)).center
    have hBodyBallP (v : Fin P₀.weight.count) (z : X) (hz : z ∈ coverP₀.body v) :
        dist z (centerP v) ≤ Real.sqrt (n : ℝ) * ((meshFine : ℝ) * (2 / site.amplitude ^ par.β)) :=
      mem_closedBall.mp (((hP₀meta v).2.2.2.2.2 hz).2)
    refine ⟨φ_R, tune_R, keyOwner_R, keyCenter_R, keyScale_R,
      P₀, U, U, coverP₀, 1, 1, (1 / 80 : ℝ),
      zero_le_one, by norm_num, zero_le_one, by norm_num, le_rfl,
      hP₀mean, hP₀imag, hP₀someR, hP₀inr, ?_, ?_, hMarginP₀, hP₀att1, hP₀attNP, mean₀, hVal₀, ?_, ?_⟩
    · -- Band-0 `PU` `fourierCellPrimaryPalette` cardinality
      intro x
      exact transport_nativeGridPalette_band0_card_le E₀ 0 r par (w₀ : ℝ) hBumps₀ hWidths₀ sheets₀ slots₀ hCntLe₀
        coarse step₀ hStep₀ atoms₀ (fun i l => (hAtomsCnt₀ i l).le) coverU_both centerU emb₀ hEmb₀Inj
        (fun u => (hUmeta u).2.2.1) (fun u => hSrcCtr₀ (emb₀ u))
        (fun u => (hUmeta u).2.2.2.1) (fun u => (hUmeta u).2.2.2.2.1) hBodyBallU
        hA1 hCmpSite hcarry hCollarGates.2.2.2.2.2.1 (by simpa only [hw₀Eq] using hCollarGates.2.2.2.2.2.2)
        origin (fun c : Cuts => c.val.1) (fun c : Cuts => c.val.2) (fun c => (part c : M → ℝ)) (fun _ => rfl) x
    · -- Band-1 `PP` `fourierCellPrimaryPalette` cardinality
      intro x
      exact transport_nativeGridPalette_band1_card_le E₁ 0 r par coarse meshFine step₁ rfl rfl hStep₁
        hBumps₁ hWidths₁ sheets₁ slots₁ hCntLe₁ atoms₁ (fun i l => (hAtomsCnt₁ i l).le)
        coverP₀ centerP emb₁ hEmb₁Inj
        (fun v => (hP₀meta v).2.2.1) (fun v => hSrcCtr₁ (emb₁ v))
        (fun v => (hP₀meta v).2.2.2.1) (fun v => (hP₀meta v).2.2.2.2.1) hBodyBallP
        hA1 hCmpSite hcarry hCollarGates.2.2.2.2.2.1
        origin (fun c : Cuts => c.val.1) (fun c : Cuts => c.val.2) (fun c => (part c : M → ℝ)) (fun _ => rfl) x
    · -- Cross-stage (`x = fine`, order `max order₁ N_inR`) carrier oracle
      intro o idx _ _ _ _ _ l hl hCard
      let L_std := ((prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ depthₛ
        (fun t => (rawRates t).buffered)
        (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀)
        (nativeGridCountRate L n)).1 2).loss
      let A_tight := coarseFourthTightScale site.amplitude site.δ (par.β + par.η) L_std
      let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
      let coverP := scalePrimaryCover live_both coverP₀ (Real.sqrt A_tight)
      have hTwoBandOracle : ∀ (o' : L) (idx' : Fin n → ℤ),
          (physicalGridSourceBody A site.center site.scale origin coarse o' idx').Nonempty →
          let pal₀ := fourierCellPrimaryPalette live_both U coverU_both o'
            (twoPartitionEnlargedWindow site origin coarse o' idx' R_hit)
          let pal₁ := fourierCellPrimaryPalette live_both P coverP o'
            (twoPartitionEnlargedWindow site origin coarse o' idx' R_hit)
          ∀ (m : Reg →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) live_both j₀ dual basis rates_W2 budget_W2 J_car o' m
              (nativeGridCenter (origin o') coarse idx') (materialGridRadius n coarse) (blockExponent r + 2 * par.β)
              (materialCenterReserve site.amplitude par.detLoss fee)) := by
        intro o' idx' hNe
        exact (hCarrierTransfer coverU coverP emb₀
          (fun u => (hUmeta u).2.2.1) (fun u => (hUmeta u).2.1) (fun u => (hUmeta u).2.2.2.2.2)
          emb₁ (fun v => (hP₀meta v).2.2.1) (fun v => (hP₀meta v).2.1) (fun v => (hP₀meta v).2.2.2.2.2)
          o' idx' hNe).2
      exact cross_carrier_of_enlarged_oracle site φ_both tune_both j₀ dual basis rates_W2 budget_W2 hJcarR
        origin coarse R_hit (blockExponent r + 2 * par.β) (materialCenterReserve site.amplitude par.detLoss fee)
        hRhitCross coverU_both coverP hTwoBandOracle o idx l hl hCard
    · -- Stage-2 (`G₂ = fourthPriceGrid`) oracles
      intro R_w hRord hRmean hRright hRcar V₂ Z₂ hV₂ord hZ₂ord G₂ coverXP_both
        hLU2 hLV2 hLZ2 hUatt_fine hVatt_fine hZatt_fine hUatt_coarse hYatt_coarse hZatt_coarse
      let L_std := ((prepaidGridBook (κ := Reg) («ι» := L) (q := q) (M := M) j₀ dual basis m₀ depthₛ
        (fun t => (rawRates t).buffered)
        (cost₁.physicalAtlasPrices A windows.geometry.window windows.geometry.closed windows.geometry.inside r m₀)
        (nativeGridCountRate L n)).1 2).loss
      let A_tight := coarseFourthTightScale site.amplitude site.δ (par.β + par.η) L_std
      let P := scaleMixedWeight P₀ (Real.sqrt A_tight)
      let coverP := scalePrimaryCover live_both coverP₀ (Real.sqrt A_tight)
      have hG₀spec := RegisteredGridSpectrum.on_rooms_spec live_L U U U 0 coverU.hasLetterOrder
        (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun c : Cuts => c.val.1) part (physicalGridPartition_in_chart live_L origin coarse box enough)
      have hG₀pal (c : Cuts) : G₀.palette c = U.occupiedLetters (tsupport (part c)) := by
        change G₀.palette c = U.occupiedLetters (tsupport (part c))
        simpa [occupiedFeedbackPalette] using (hG₀spec.2.2 c).2
      have hG₁spec := RegisteredGridSpectrum.on_rooms_spec live_L U Y_w U 1 coverU.hasLetterOrder
        (fun _ => hYord) (fun h => absurd h (by decide))
        (fun c : Cuts => c.val.1) part (physicalGridPartition_in_chart live_L origin coarse box enough)
      have hG₁pal (c : Cuts) : G₁.palette c =
          U.occupiedLetters (tsupport (part c)) ∪ Y_w.occupiedLetters (tsupport (part c)) := by
        change G₁.palette c = U.occupiedLetters (tsupport (part c)) ∪ Y_w.occupiedLetters (tsupport (part c))
        simpa [occupiedFeedbackPalette] using (hG₁spec.2.2 c).2
      have hG₂spec := RegisteredGridSpectrum.on_rooms_spec live_both U V₂ Z₂ 2 coverU_both.hasLetterOrder
        (fun _ => hV₂ord) (fun _ => hZ₂ord)
        (fun c : Cuts => c.val.1) part (physicalGridPartition_in_chart live_both origin coarse box enough)
      have hG₂pal (c : Cuts) : G₂.palette c =
          occupiedFeedbackPalette U V₂ Z₂ 2 (tsupport (G₂.partition c)) :=
        (hG₂spec.2.2 c).2
      have hYcarRaw : Y_w.carriedByRooms win₀ (fun c => U.occupiedLetters (tsupport (part c))) := by
        simpa only [hG₀pal] using hYcar
      have hZcarRaw : Z_w.carriedByRooms win₀ (fun c => U.occupiedLetters (tsupport (part c)) ∪ Y_w.occupiedLetters (tsupport (part c))) := by
        simpa only [hG₁pal] using hZcar
      have hRooms₂ : roomPaletteBound site φ_both tune_both G₂ coverXP_both :=
        transport_stage2_roomPaletteBound E₀ E₁ 0 0 r par (w₀ : ℝ) hBumps₀ hWidths₀ sheets₀ slots₀ hCntLe₀
          coarse meshFine step₀ step₁ rfl rfl hStep₀ hStep₁ hBumps₁ hWidths₁ sheets₁ slots₁ hCntLe₁
          atoms₀ (fun i l => (hAtomsCnt₀ i l).le) atoms₁ (fun i l => (hAtomsCnt₁ i l).le)
          coverU_both coverP coverXP_both centerU emb₀ hEmb₀Inj
          (fun u => (hUmeta u).2.2.1) (fun u => hSrcCtr₀ (emb₀ u))
          (fun u => (hUmeta u).2.2.2.1) (fun u => (hUmeta u).2.2.2.2.1) hBodyBallU
          centerP emb₁ hEmb₁Inj
          (fun v => (hP₀meta v).2.2.1) (fun v => hSrcCtr₁ (emb₁ v))
          (fun v => (hP₀meta v).2.2.2.1) (fun v => (hP₀meta v).2.2.2.2.1) hBodyBallP
          hA1 hCmpSite hcarry hCollarGates.2.2.1 (by simpa only [hw₀Eq] using hCollarGates.2.2.2.2.2.2)
          origin (fun c : Cuts => c.val.1) (fun c : Cuts => c.val.2) hYcarRaw hZcarRaw hRcar
          G₂ (fun _ => rfl) hG₂pal hCntSumLe le_rfl
      have hTwoBandOracle : ∀ (o' : L) (idx' : Fin n → ℤ),
          (physicalGridSourceBody A site.center site.scale origin coarse o' idx').Nonempty →
          let pal₀ := fourierCellPrimaryPalette live_both U coverU_both o'
            (twoPartitionEnlargedWindow site origin coarse o' idx' R_hit)
          let pal₁ := fourierCellPrimaryPalette live_both P coverP o'
            (twoPartitionEnlargedWindow site origin coarse o' idx' R_hit)
          ∀ (m : Reg →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) live_both j₀ dual basis rates_W2 budget_W2 J_car o' m
              (nativeGridCenter (origin o') coarse idx') (materialGridRadius n coarse) (blockExponent r + 2 * par.β)
              (materialCenterReserve site.amplitude par.detLoss fee)) := by
        intro o' idx' hNe
        exact (hCarrierTransfer coverU coverP emb₀
          (fun u => (hUmeta u).2.2.1) (fun u => (hUmeta u).2.1) (fun u => (hUmeta u).2.2.2.2.2)
          emb₁ (fun v => (hP₀meta v).2.2.1) (fun v => (hP₀meta v).2.1) (fun v => (hP₀meta v).2.2.2.2.2)
          o' idx' hNe).2
      have hCarrier2 : ∀ c : Cuts,
          let z := nativeGridCenter (origin c.val.1) coarse c.val.2
          closedBall z (materialGridRadius n coarse) ⊆ site.obs c.val.1 →
          ∀ l ∈ G₂.labels c, 2 ≤ l.support.card →
          Nonempty (MaterialGridCarrierSource (q := q) live_both j₀ dual basis (rawRates 2) (kernels 2)
            (quarticFeedbackSourceOrder m₀ depthₛ 2) c.val.1 l z (materialGridRadius n coarse)
            (blockExponent r + 2 * par.β) (materialCenterReserve site.amplitude par.detLoss fee)) := by
        intro c _ _ l hl hCard
        exact stage2_carrier_of_enlarged_oracle site φ_both tune_both j₀ dual basis rates_W2 budget_W2 hJcar2
          hA1 hCmpSite hcarry origin coarse (fun c : Cuts => c.val.1) (fun c : Cuts => c.val.2)
          (R_harm : ℝ) par.β R_hit (blockExponent r + 2 * par.β)
          (materialCenterReserve site.amplitude par.detLoss fee) hSqLeRh par.beta_pos.le
          hCollarGates.2.2.2.1 hRhit0 hRhit1 coverU_both coverP hYcarRaw hZcarRaw hRcar
          G₂ (fun _ => rfl) (fun _ => rfl) hG₂pal (fun _ => rfl) hTwoBandOracle c l hl hCard
      -- Key-centered support of `U, Y_w, P, Z_w, R_w` at `R_key1` on `(keyOwner_both, keyCenter_both)`
      have hCollarOut0 : (site.scale : ℝ) * (2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) + R_key0) ≤ δ_cmp := by
        have h1 : 2 * Real.sqrt (n : ℝ) + 8 * R0 ≤ 8 * R1 + 8 * R2 := by
          have hR01 := hMono.2.1.trans hMono.2.2.1
          have hR12 := hMono.2.2.2.1.trans hMono.2.2.2.2
          linarith only [hMono.1, hR01, hR12, hGe1.1]
        have h2 : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) + R_key0 ≤
            (8 * R1 + 8 * R2) * (coarse : ℝ) * site.amplitude ^ (-par.β) := by
          dsimp only [R_key0]
          calc
            _ = (2 * Real.sqrt (n : ℝ) + 8 * R0) * ((coarse : ℝ) * site.amplitude ^ (-par.β)) := by ring
            _ ≤ (8 * R1 + 8 * R2) * ((coarse : ℝ) * site.amplitude ^ (-par.β)) :=
                mul_le_mul_of_nonneg_right h1 (mul_nonneg hCoarsePos.le hPowPos.le)
            _ = (8 * R1 + 8 * R2) * (coarse : ℝ) * site.amplitude ^ (-par.β) := by ring
        exact (mul_le_mul_of_nonneg_left h2 site.scale.property.le).trans hCollarGates.1.2.1
      have hCollarOut1 : (site.scale : ℝ) * (R_key0 + R_key1) ≤ δ_cmp := by
        have h1 : 8 * R0 + 8 * R1 ≤ 8 * R1 + 8 * R2 := by
          linarith only [hMono.2.1.trans hMono.2.2.1, hMono.2.2.2.1.trans hMono.2.2.2.2]
        have h2 : R_key0 + R_key1 ≤ (8 * R1 + 8 * R2) * (coarse : ℝ) * site.amplitude ^ (-par.β) := by
          dsimp only [R_key0, R_key1]
          calc
            _ = (8 * R0 + 8 * R1) * ((coarse : ℝ) * site.amplitude ^ (-par.β)) := by ring
            _ ≤ (8 * R1 + 8 * R2) * ((coarse : ℝ) * site.amplitude ^ (-par.β)) :=
                mul_le_mul_of_nonneg_right h1 (mul_nonneg hCoarsePos.le hPowPos.le)
            _ = (8 * R1 + 8 * R2) * (coarse : ℝ) * site.amplitude ^ (-par.β) := by ring
        exact (mul_le_mul_of_nonneg_left h2 site.scale.property.le).trans hCollarGates.1.2.1
      have hGridLe : materialGridRadius n coarse ≤ (Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) * site.amplitude ^ (-par.β) := by
        have h1 : materialGridRadius n coarse ≤ (Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) := le_rfl
        have h2 : 0 ≤ (Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) := by positivity
        calc
          materialGridRadius n coarse ≤ (Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) := h1
          _ = ((Real.sqrt (n : ℝ) + 1) * (coarse : ℝ)) * 1 := (mul_one _).symm
          _ ≤ ((Real.sqrt (n : ℝ) + 1) * (coarse : ℝ)) * site.amplitude ^ (-par.β) :=
              mul_le_mul_of_nonneg_left hPowGe1 h2
          _ = (Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) * site.amplitude ^ (-par.β) := by ring
      have hA0 : 0 ≤ A_cmp := zero_le_one.trans hA1
      have hRadLe0 : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) +
          2 * A_cmp * materialGridRadius n coarse ≤ R_key0 := by
        have hLadder0 : 2 * Real.sqrt (n : ℝ) + 2 * A_cmp * (Real.sqrt (n : ℝ) + 1) ≤ 8 * R0 :=
          hLadder.1.1.trans (by linarith only [hGe1.1])
        dsimp only [R_key0]
        calc
          _ ≤ 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) +
                2 * A_cmp * ((Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) * site.amplitude ^ (-par.β)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hGridLe (by linarith only [hA0]))
          _ = (2 * Real.sqrt (n : ℝ) + 2 * A_cmp * (Real.sqrt (n : ℝ) + 1)) * ((coarse : ℝ) * site.amplitude ^ (-par.β)) := by ring
          _ ≤ (8 * R0) * ((coarse : ℝ) * site.amplitude ^ (-par.β)) :=
              mul_le_mul_of_nonneg_right hLadder0 (mul_nonneg hCoarsePos.le hPowPos.le)
          _ = 8 * R0 * (coarse : ℝ) * site.amplitude ^ (-par.β) := by ring
      have hRadLe1 : R_key0 + 2 * A_cmp * materialGridRadius n coarse ≤ R_key1 := by
        have hLadder1 : 8 * R0 + 2 * A_cmp * (Real.sqrt (n : ℝ) + 1) ≤ 8 * R1 :=
          hLadder.2.1.1.trans (by linarith only [hGe1.2.1])
        dsimp only [R_key0, R_key1]
        calc
          _ ≤ 8 * R0 * (coarse : ℝ) * site.amplitude ^ (-par.β) +
                2 * A_cmp * ((Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) * site.amplitude ^ (-par.β)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hGridLe (by linarith only [hA0]))
          _ = (8 * R0 + 2 * A_cmp * (Real.sqrt (n : ℝ) + 1)) * ((coarse : ℝ) * site.amplitude ^ (-par.β)) := by ring
          _ ≤ (8 * R1) * ((coarse : ℝ) * site.amplitude ^ (-par.β)) :=
              mul_le_mul_of_nonneg_right hLadder1 (mul_nonneg hCoarsePos.le hPowPos.le)
          _ = 8 * R1 * (coarse : ℝ) * site.amplitude ^ (-par.β) := by ring
      have hKeySuppY_L : KeyCenteredSupport site keyOwner_L keyCenter_L R_key0 Y_w :=
        keyCenteredSupport_of_stage_single_multi site origin coarse (fun c : Cuts => c.val.1) (fun c : Cuts => c.val.2)
          (fun c => (part c : M → ℝ)) G₀.palette (fun _ => rfl) keyOwner_L keyCenter_L _ R_key0 hA1 hCmpSite hcarry
          (fun key => (keyBall_target_and_window_of_witness hObsWin hKeyWit_L h2sqLeW2 key).1)
          (fun key => (keyBall_target_and_window_of_witness hObsWin hKeyWit_L h2sqLeW2 key).2)
          (fun key => (keyBall_target_and_window_of_witness hObsWin hKeyWit_L hR0LeW2 key).1)
          hCollarGates.1.1 hCollarOut0 hRadLe0
          (stage0_palette_hit_of_keyCenteredSupport site G₀ (fun c => by rw [hG₀pal c]; rfl) keyOwner_L keyCenter_L _ hKeySuppU)
          Y_w hYsingle hYmulti
      have hKeySuppZ_L : KeyCenteredSupport site keyOwner_L keyCenter_L R_key1 Z_w :=
        keyCenteredSupport_of_stage_single_multi site origin coarse (fun c : Cuts => c.val.1) (fun c : Cuts => c.val.2)
          (fun c => (part c : M → ℝ)) G₁.palette (fun _ => rfl) keyOwner_L keyCenter_L R_key0 R_key1 hA1 hCmpSite hcarry
          (fun key => (keyBall_target_and_window_of_witness hObsWin hKeyWit_L hR0LeW2 key).1)
          (fun key => (keyBall_target_and_window_of_witness hObsWin hKeyWit_L hR0LeW2 key).2)
          (fun key => (keyBall_target_and_window_of_witness hObsWin hKeyWit_L hR1LeW2 key).1)
          hCollarGates.1.1 hCollarOut1 hRadLe1
          (stage1_palette_hit_of_keyCenteredSupport site G₁ (fun c => by rw [hG₁pal c]; rfl) keyOwner_L keyCenter_L R_key0
            (keyCenteredSupport_mono_radius h2sqLeR0 hKeySuppU) hKeySuppY_L)
          Z_w hZsingle hZmulti
      have hFineLeCoarse : (meshFine : ℝ) ≤ (coarse : ℝ) := by
        apply Real.sqrt_le_sqrt
        exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [par.beta_pos])
      have hKeySuppU_B : KeyCenteredSupport site keyOwner_both keyCenter_both R_key1 U :=
        keyCenteredSupport_mergeLeftRight_left hLeftLabelsU
          (keyCenteredSupport_mono_radius (h2sqLeR0.trans hR0LeR1) hKeySuppU)
      have hKeySuppY_B : KeyCenteredSupport site keyOwner_both keyCenter_both R_key1 Y_w :=
        keyCenteredSupport_mergeLeftRight_left hYleft (keyCenteredSupport_mono_radius hR0LeR1 hKeySuppY_L)
      have hKeySuppZ_B : KeyCenteredSupport site keyOwner_both keyCenter_both R_key1 Z_w :=
        keyCenteredSupport_mergeLeftRight_left hZleft hKeySuppZ_L
      have hFineRadLe : 2 * Real.sqrt (n : ℝ) * (meshFine : ℝ) * site.amplitude ^ (-par.β) ≤
          2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFineLeCoarse (by positivity)) hPowPos.le
      have hKeySuppP_B : KeyCenteredSupport site keyOwner_both keyCenter_both R_key1 P :=
        keyCenteredSupport_scale _ (keyCenteredSupport_mono_radius (hFineRadLe.trans (h2sqLeR0.trans hR0LeR1)) hKeySuppP₀)
      have hRadCrossR1 : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) +
          2 * A_cmp * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ R_key1 := by
        have h1 : 2 * A_cmp * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ 2 * A_cmp * materialGridRadius n coarse := by
          have : Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ materialGridRadius n coarse := by
            unfold materialGridRadius; linarith only [coarse.property]
          have h2A : 0 ≤ 2 * A_cmp := by linarith only [hA0]
          calc
            2 * A_cmp * Real.sqrt (n : ℝ) * (coarse : ℝ) = (2 * A_cmp) * (Real.sqrt (n : ℝ) * (coarse : ℝ)) := by ring
            _ ≤ (2 * A_cmp) * materialGridRadius n coarse := mul_le_mul_of_nonneg_left this h2A
        exact (add_le_add le_rfl h1).trans (hRadLe0.trans hR0LeR1)
      have hDivEq (x : ℝ) : Real.sqrt (n : ℝ) * (x * (2 / site.amplitude ^ par.β)) =
          2 * Real.sqrt (n : ℝ) * x * site.amplitude ^ (-par.β) := by
        rw [Real.rpow_neg site.positive.le]; ring
      have hKeySuppR_B : KeyCenteredSupport site keyOwner_both keyCenter_both R_key1 R_w :=
        keyCenteredSupport_of_carried_nativeGridPalette site φ_both tune_both origin coarse
          (fun c : Cuts => c.val.1) (fun c : Cuts => c.val.2) (fun c => (part c : M → ℝ)) (fun _ => rfl)
          keyOwner_both keyCenter_both _ R_key1 hA1 hCmpSite hcarry hCollarGates.2.2.2.2.2.1 hRadCrossR1
          coverU_both coverP
          (fun u => by
            change keyOwner_both (coverU.primary u) = coverU.source u
            rw [(hUmeta u).2.1, (hUmeta u).2.2.1]
            exact (hKeyMeta₀ (emb₀ u)).1)
          (fun u => (hUmeta u).2.2.2.1) (fun u => (hUmeta u).2.2.2.2.1)
          (fun u => by
            change coverU.body u ⊆ closedBall (keyCenter_both (coverU.primary u)) _
            rw [(hUmeta u).2.1]
            change coverU.body u ⊆ closedBall (keyCenter_L (.inl (emb₀ u).val)) _
            rw [(hKeyMeta₀ (emb₀ u)).2, ← hDivEq (coarse : ℝ)]
            exact (hUmeta u).2.2.2.2.2.trans inter_subset_right)
          (fun v => by
            change keyOwner_both (coverP₀.primary v) = coverP₀.source v
            rw [(hP₀meta v).2.1, (hP₀meta v).2.2.1]
            exact (hKeyMeta₁ (emb₁ v)).1)
          (fun v => (hP₀meta v).2.2.2.1) (fun v => (hP₀meta v).2.2.2.2.1)
          (fun v => by
            change coverP₀.body v ⊆ closedBall (keyCenter_both (coverP₀.primary v)) _
            rw [(hP₀meta v).2.1]
            change coverP₀.body v ⊆ closedBall (keyCenter_R (.inl (emb₁ v).val)) _
            rw [(hKeyMeta₁ (emb₁ v)).2]
            exact ((hP₀meta v).2.2.2.2.2.trans inter_subset_right).trans
              (closedBall_subset_closedBall (by rw [hDivEq (meshFine : ℝ)]; exact hFineRadLe)))
          hRcar
      have hPalHit₂ : ∀ (cell : Cuts) (key : Reg), key ∈ G₂.palette cell →
          ∃ p₀ ∈ tsupport (G₂.partition cell),
            p₀ ∈ (site.chart (keyOwner_both key)).symm '' closedBall (keyCenter_both key) R_key1 :=
        stage2_palette_hit_of_keyCenteredSupport site G₂
          (fun c => by rw [hG₂pal c]; rfl) keyOwner_both keyCenter_both R_key1
          hKeySuppU_B (keyCenteredSupport_append hKeySuppY_B hKeySuppP_B)
          (keyCenteredSupport_append hKeySuppZ_B hKeySuppR_B)
      have hPkg₂ := hS2 rim φ_both tune_both coverU_both.hasLetterOrder hYord hZord
        hLeftLabelsU hYleft hZleft
        (hasOnlyRightLabels_scale P₀ _ hP₀onlyR) (hasSomeRightLabel_scale P₀ _ hP₀someR)
        (scaleMixedWeight_mean_zero P₀ _ hP₀mean) hRright hRmean
        G₂ coverXP_both hRooms₂ origin (fun c : Cuts => c.val.2)
        (fun c₁ c₂ h => Subtype.ext (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))
        (fun _ => rfl) (fun _ => rfl) hcarry hObsWin le_rfl hLcovLe w₀ hw₀Eq
        keyOwner_both keyCenter_both keyScale_both
        (fun u => hScaleL (.inl u)) (fun v => hScaleR (.inl v)) hOrd2 hPalHit₂ hKeyWit_both
        hLU2 hLV2 hLZ2 meshFine rfl
        (fun key o z hz => ((hUatt_fine key o z hz).lower_order hStage2ReqLe.1).lower_moment hStage2ReqLe.2)
        (fun key o z hz => ((hVatt_fine key o z hz).lower_order hStage2ReqLe.1).lower_moment hStage2ReqLe.2)
        (fun key o z hz => ((hZatt_fine key o z hz).lower_order hStage2ReqLe.1).lower_moment hStage2ReqLe.2)
        (fun key o z hz => ((hUatt_coarse key o z hz).lower_order hStage2ReqLe.1).lower_moment hStage2ReqLe.2)
        (fun key o z hz => ((hYatt_coarse key o z hz).lower_order hStage2ReqLe.1).lower_moment hStage2ReqLe.2)
        (fun key o z hz => ((hZatt_coarse key o z hz).lower_order hStage2ReqLe.1).lower_moment hStage2ReqLe.2)
      exact ⟨hRooms₂, hCarrier2, hPkg₂⟩

end TwoBandPacketSolveAssembly

#print axioms emptyPrimaryCover
#print axioms keyCenteredSupport_mono_radius
#print axioms keyCenteredSupport_scale
#print axioms keyCenteredSupport_append
#print axioms keyCenteredSupport_mergeLeftRight_left
#print axioms hasOnlyRightLabels_of_primary_inr
#print axioms keyBall_target_and_window_of_witness
#print axioms physicalGridPartition_subset_enlarged_win₀
#print axioms assemble_twoBand_physicalQuarticPacketSolve

end CriticalEmbedding.Feedback.Neon2MainTwoBandAssembly
