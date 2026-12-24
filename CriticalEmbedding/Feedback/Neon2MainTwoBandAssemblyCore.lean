import CriticalEmbedding.Feedback.Neon2MainBandCarrierDispatch
import CriticalEmbedding.Feedback.Neon2MainStageCSetup

/-!
# Lightweight Support, Empty-Cover & Register Helpers (`Neon2MainTwoBandAssemblyCore`)

Zero-blocker split of Section 1 (`AssemblyHelpers`) from `Neon2MainTwoBandAssembly`,
importing only verified `Neon2MainBandCarrierDispatch` and `Neon2MainStageCSetup` while
preserving the exact `CriticalEmbedding.Feedback.Neon2MainTwoBandAssembly` namespace and
every public definition and theorem signature verbatim.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 120000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainTwoBandAssembly

open CriticalEmbedding CriticalEmbedding.Phase1
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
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
open CriticalEmbedding.Feedback.Neon2MainBandBridge

universe uM uL uHost

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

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
      realSmooth := fun j => j.elim0
      wavelength := Fin.elim0 }
  label := Fin.elim0

/-- Empty `MixedPrimaryCover` (`countRate = 0, loss = 0`) for `emptyMixedWeight`. -/
def emptyPrimaryCover (live : MixedPhysicalSite Reg L n M) :
    MixedPrimaryCover live (emptyMixedWeight (n := n) (M := M)) where
  source := Fin.elim0
  body := Fin.elim0
  primary := Fin.elim0
  closed := fun a => a.elim0
  realBody := fun a => a.elim0
  imagBody := fun a => a.elim0
  label := fun a => a.elim0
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
  have hRe : tsupport ((scaleMixedWeight W c).weight.realField a) ⊆ tsupport (W.weight.realField a) := by
    refine closure_mono fun x hx h0 => ?_
    apply hx
    change c • W.weight.realField a x = 0
    rw [h0, smul_zero]
  have hIm : tsupport ((scaleMixedWeight W c).weight.imagField a) ⊆ tsupport (W.weight.imagField a) := by
    refine closure_mono fun x hx h0 => ?_
    apply hx
    change c • W.weight.imagField a x = 0
    rw [h0, smul_zero]
  exact (Set.union_subset_union hRe hIm).trans (hW a key hkey)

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
  rcases hEq : finSumFinEquiv.symm a with i | j
  · rw [hEq] at hkey
    exact hA i key hkey
  · rw [hEq] at hkey
    exact hB j key hkey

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
  · rw [hNeg, hj', Finsupp.single_eq_of_ne (by simp)]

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

end CriticalEmbedding.Feedback.Neon2MainTwoBandAssembly
