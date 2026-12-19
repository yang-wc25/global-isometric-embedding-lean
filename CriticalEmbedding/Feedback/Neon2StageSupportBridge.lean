import CriticalEmbedding.Feedback.Neon2KeySupportGeometry
import CriticalEmbedding.Feedback.SpatialProjectedMask
import CriticalEmbedding.Feedback.Neon2TwoBandPaletteAssembly

/-!
# Stage-0/1/2 Key-Centered Support & Palette Congruence Bridge (`Neon2StageSupportBridge`)

Ultra-lightweight zero-`Coefficients/` connector bridging `Neon2KeySupportGeometry`,
`Neon2TwoBandPaletteAssembly`, W1's transported primaries, W2's carrier oracle, and W3's
`raw_driven_weighted_ownerSolve_of_room_and_folded_source` + `Neon2HighOrderAttenuationBridge`:

1. **`fourierCellPrimaryPalette_eq_of_cover_data`**:
   If two `MixedPrimaryCover`s (e.g., W1's transported primary `(U_tr, coverU_tr)` and W2's
   reference lattice primary `(U₀, cover₀)`) share identical `(count, source, body, primary)`,
   their `fourierCellPrimaryPalette` finsets are identically equal on every cell window `O` —
   transferring W2's 4-stage carrier oracle to W1's transported primaries with zero changes to W2!
2. **`crossStage_palette_hit_support` & `crossStage_output_keyCenteredSupport`**:
   Proves that Cross-Stage `R` (whose palette uses `nativeGridPaletteWindow`) still satisfies
   `KeyCenteredSupport` at radius `twoBandSuppCoeff0 n A_cmp * coarse * h^(-par.β)`
   (`≤ 8 * twoBandSuppCoeff1 n A_cmp * coarse * h^(-par.β)`), keeping Stage-2 inputs inside the
   exact non-circular Stage-0/1/2 ladder!
3. **`stage_singleLetter_room_geometry`**:
   Simultaneously discharges ALL FIVE geometric hypotheses required by W3's
   `raw_driven_weighted_ownerSolve_of_room_and_folded_source` (`hpartSrc`, `hpartBall`, `hballGrid`)
   and `Neon2HighOrderAttenuationBridge.quarticFoldedSourceRows_attenuated_for_weighted_hermite`
   (`hsuppInWin`, `hsuppObs`) for every single-letter mode across Stages 0, 1, and 2!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2StageSupportBridge

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2KeySupportGeometry
open CriticalEmbedding.Feedback.Neon2TwoBandPaletteAssembly

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section PaletteCongruence

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ] [Fintype «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

omit [Fintype «ι»] in
/-- Two `MixedPrimaryCover`s with matching `(count, source, body, primary)` induce the exact same
`fourierCellPrimaryPalette` on every chart window `O`, independently of the mode fields! -/
theorem fourierCellPrimaryPalette_eq_of_cover_data
    (live : MixedPhysicalSite κ «ι» n M)
    {W₁ W₂ : MixedPhysicalWeight κ n M}
    (cover₁ : MixedPrimaryCover live W₁) (cover₂ : MixedPrimaryCover live W₂)
    (e : Fin W₁.weight.count ≃ Fin W₂.weight.count)
    (hsrc : ∀ a, cover₁.source a = cover₂.source (e a))
    (hbody : ∀ a, cover₁.body a = cover₂.body (e a))
    (hprim : ∀ a, cover₁.primary a = cover₂.primary (e a))
    (o : «ι») (O : Set (E n)) :
    fourierCellPrimaryPalette live W₁ cover₁ o O =
      fourierCellPrimaryPalette live W₂ cover₂ o O := by
  classical
  ext l
  simp only [fourierCellPrimaryPalette, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨y, hyO, hyHit⟩, rfl⟩
    refine ⟨e a, ⟨y, hyO, ?_⟩, (hprim a).symm⟩
    rw [← hsrc a, ← hbody a]
    exact hyHit
  · rintro ⟨b, ⟨y, hyO, hyHit⟩, rfl⟩
    refine ⟨e.symm b, ⟨y, hyO, ?_⟩, ?_⟩
    · rw [hsrc (e.symm b), hbody (e.symm b), e.apply_symm_apply]
      exact hyHit
    · rw [hprim (e.symm b), e.apply_symm_apply]

end PaletteCongruence

section CrossStageSupport

variable {«ι» Cut M : Type*} {n : ℕ} [Fintype «ι»] [DecidableEq «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- If `key` appears in `fourierCellPrimaryPalette` on `nativeGridPaletteWindow` for a primary
cover whose bodies lie inside `closedBall (keyCenter key) R_in`, then the ENTIRE physical grid
cell `tsupport (physicalGridMask ... o₀ idx)` lies in
`(site.chart (keyOwner key)).symm '' closedBall (keyCenter key) (R_in + 2 * A_cmp * materialGridRadius n coarse)`! -/
theorem crossStage_palette_hit_support
    (site : MixedPhysicalSite Reg «ι» n M) {φ : Reg → M → ℝ} {tune : Reg → ℝ}
    {W : Weight} (cover : MixedPrimaryCover (site.withMaterialPhases φ tune) W)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (R_in : ℝ)
    (hown : ∀ a, keyOwner (cover.primary a) = cover.source a)
    (hbody : ∀ a, cover.body a ⊆ Metric.closedBall (keyCenter (cover.primary a)) R_in)
    {δ_cmp A_cmp : ℝ} (hAcmp : 1 ≤ A_cmp)
    (hCmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (origin : «ι» → X) (coarse : Pos) (o₀ : «ι») (idx : Fin n → ℤ)
    (hCollarCell : (site.scale : ℝ) * (2 * materialGridRadius n coarse) ≤ δ_cmp)
    {key : Reg}
    (hRinTgt : Metric.closedBall (keyCenter key) R_in ⊆ (site.chart (keyOwner key)).target)
    (hRinWin : (site.chart (keyOwner key)).symm '' Metric.closedBall (keyCenter key) R_in ⊆
      site.window (keyOwner key))
    (hmem : key ∈ fourierCellPrimaryPalette (site.withMaterialPhases φ tune) W cover o₀
      (nativeGridPaletteWindow (site.withMaterialPhases φ tune) origin coarse o₀ idx)) :
    tsupport (physicalGridMask site.atlas site.center site.scale origin coarse o₀ idx) ⊆
      (site.chart (keyOwner key)).symm ''
        Metric.closedBall (keyCenter key) (R_in + 2 * A_cmp * materialGridRadius n coarse) := by
  let o := keyOwner key
  let c := keyCenter key
  let z₀ := nativeGridCenter (origin o₀) coarse idx
  let r_cell := materialGridRadius n coarse
  have hAcmpNN : 0 ≤ A_cmp := zero_le_one.trans hAcmp
  obtain ⟨a, zO, z, rfl, hzO, hzBody, hyEq⟩ := fourierCellPrimaryPalette_mem_primary_body cover hmem
  let p₀ : M := (site.chart o₀).symm zO
  have hzOTgt : zO ∈ (site.chart o₀).target := hzO.1
  have hp₀SrcO0 : p₀ ∈ (site.chart o₀).source := (site.chart o₀).map_target hzOTgt
  have hp₀ChartO0 : site.chart o₀ p₀ = zO := (site.chart o₀).right_inv hzOTgt
  have hp₀DistO0 : dist (site.chart o₀ p₀) z₀ ≤ r_cell := by
    have h1 := nativeGridWindow_dist_center_le (site.chart o₀) (site.chart o₀).source (origin o₀) coarse idx hzO.2
    have h2 : Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ (Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) coarse.property.le
    exact h1.trans h2
  have hzBall : z ∈ Metric.closedBall c R_in := hbody a hzBody
  have hsrcEq : cover.source a = o := (hown a).symm
  have hp₀Eq : (site.chart o).symm z = p₀ := by rw [← hsrcEq]; exact hyEq
  have hp₀WinO : p₀ ∈ site.window o := hp₀Eq ▸ hRinWin ⟨z, hzBall, rfl⟩
  have hp₀ChartO : site.chart o p₀ = z := by
    rw [← hp₀Eq]; exact (site.chart o).right_inv (hRinTgt hzBall)
  have hp₀DistO : dist (site.chart o p₀) c ≤ R_in := by
    rw [hp₀ChartO]; exact Metric.mem_closedBall.mp hzBall
  intro y hy
  have hyPart : y ∈ tsupport (site.atlas.part o₀) :=
    physicalGridMask_tsupport site.atlas site.center site.scale origin coarse o₀ idx hy
  have hyWinO0 : y ∈ site.window o₀ := hcarry o₀ hyPart
  have hySrcO0 : y ∈ (site.chart o₀).source := site.inside o₀ hyWinO0
  have hyDistO0 : dist (site.chart o₀ y) z₀ ≤ r_cell :=
    (Metric.mem_ball.mp (physicalGridSourceBody_ball site origin coarse o₀ idx ⟨y, hy, rfl⟩)).le
  have hdistYO0 : dist (site.chart o₀ y) (site.chart o₀ p₀) ≤ 2 * r_cell := by
    have htri := dist_triangle (site.chart o₀ y) z₀ (site.chart o₀ p₀)
    rw [dist_comm z₀ (site.chart o₀ p₀)] at htri
    linarith only [htri, hyDistO0, hp₀DistO0]
  have hstep := hCmp site.center site.scale o₀ o p₀ y y hp₀WinO hyWinO0 hySrcO0 hp₀SrcO0
    ((mul_le_mul_of_nonneg_left hdistYO0 site.scale.property.le).trans hCollarCell)
    ((mul_le_mul_of_nonneg_left hdistYO0 site.scale.property.le).trans hCollarCell)
  refine ⟨site.chart o y, Metric.mem_closedBall.mpr ?_, (site.chart o).left_inv hstep.1⟩
  have htri := dist_triangle (site.chart o y) (site.chart o p₀) c
  have hmul : A_cmp * dist (site.chart o₀ y) (site.chart o₀ p₀) ≤ 2 * A_cmp * r_cell := by
    have h1 := mul_le_mul_of_nonneg_left hdistYO0 hAcmpNN
    linarith only [h1]
  linarith only [htri, hstep.2, hmul, hp₀DistO]

/-- **Cross-Stage `R` `KeyCenteredSupport` Closure**:
From `R.carriedByRooms` over `physicalGridMask` and `pal_U ∪ pal_P`, proves `KeyCenteredSupport`
of `R` at radius `twoBandSuppCoeff0 n A_cmp * coarse * h^(-par.β)`! -/
theorem crossStage_output_keyCenteredSupport
    (site : MixedPhysicalSite Reg «ι» n M) {φ : Reg → M → ℝ} {tune : Reg → ℝ}
    {U P R : Weight}
    (coverU : MixedPrimaryCover (site.withMaterialPhases φ tune) U)
    (coverP : MixedPrimaryCover (site.withMaterialPhases φ tune) P)
    (keyOwner : Reg → «ι») (keyCenter : Reg → X)
    {β : ℝ} (hβ : 0 ≤ β)
    (origin : «ι» → X) (coarse : Pos)
    (hownU : ∀ a, keyOwner (coverU.primary a) = coverU.source a)
    (hbodyU : ∀ a, coverU.body a ⊆
      Metric.closedBall (keyCenter (coverU.primary a)) (2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-β)))
    (hownP : ∀ b, keyOwner (coverP.primary b) = coverP.source b)
    (hbodyP : ∀ b, coverP.body b ⊆
      Metric.closedBall (keyCenter (coverP.primary b)) (2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-β)))
    {δ_cmp A_cmp : ℝ} (hAcmp : 1 ≤ A_cmp)
    (hCmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    (hCollarCell : (site.scale : ℝ) * (2 * materialGridRadius n coarse) ≤ δ_cmp)
    (hRinTgt : ∀ key, Metric.closedBall (keyCenter key) (2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-β)) ⊆
      (site.chart (keyOwner key)).target)
    (hRinWin : ∀ key, (site.chart (keyOwner key)).symm ''
        Metric.closedBall (keyCenter key) (2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-β)) ⊆
      site.window (keyOwner key))
    (orig : Cut → «ι») (cellIdx : Cut → Fin n → ℤ)
    (hRcar : R.carriedByRooms
      (fun c : Cut => tsupport (physicalGridMask site.atlas site.center site.scale origin coarse (orig c) (cellIdx c)))
      (fun c : Cut =>
        fourierCellPrimaryPalette (site.withMaterialPhases φ tune) U coverU (orig c)
          (nativeGridPaletteWindow (site.withMaterialPhases φ tune) origin coarse (orig c) (cellIdx c)) ∪
        fourierCellPrimaryPalette (site.withMaterialPhases φ tune) P coverP (orig c)
          (nativeGridPaletteWindow (site.withMaterialPhases φ tune) origin coarse (orig c) (cellIdx c)))) :
    KeyCenteredSupport site keyOwner keyCenter
      (twoBandSuppCoeff0 n A_cmp * (coarse : ℝ) * site.amplitude ^ (-β)) R := by
  have hpow1 : (1 : ℝ) ≤ site.amplitude ^ (-β) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_nonpos.mpr hβ)
  have hradLe : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-β) +
      2 * A_cmp * materialGridRadius n coarse ≤
      twoBandSuppCoeff0 n A_cmp * (coarse : ℝ) * site.amplitude ^ (-β) := by
    have hLadder := (twoBandRadiusLadder_spec n hAcmp).1.1
    have hcell : 2 * A_cmp * materialGridRadius n coarse ≤
        2 * A_cmp * (Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) * site.amplitude ^ (-β) := by
      unfold materialGridRadius
      have hnn : 0 ≤ 2 * A_cmp * ((Real.sqrt (n : ℝ) + 1) * (coarse : ℝ)) :=
        mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hAcmp))
          (mul_nonneg (by positivity) coarse.property.le)
      calc
        2 * A_cmp * ((Real.sqrt (n : ℝ) + 1) * (coarse : ℝ))
            = (2 * A_cmp * ((Real.sqrt (n : ℝ) + 1) * (coarse : ℝ))) * 1 := (mul_one _).symm
        _ ≤ (2 * A_cmp * ((Real.sqrt (n : ℝ) + 1) * (coarse : ℝ))) * site.amplitude ^ (-β) :=
              mul_le_mul_of_nonneg_left hpow1 hnn
        _ = 2 * A_cmp * (Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) * site.amplitude ^ (-β) := by ring
    have hscale : 0 ≤ (coarse : ℝ) * site.amplitude ^ (-β) :=
      mul_nonneg coarse.property.le (Real.rpow_nonneg site.positive.le _)
    have hmul := mul_le_mul_of_nonneg_right hLadder hscale
    linarith only [hcell, hmul]
  intro a key hk
  obtain ⟨c, hpal, hsupp⟩ := hRcar a
  rcases Finset.mem_union.mp (hpal hk) with hU | hP
  · have hsub := crossStage_palette_hit_support site coverU keyOwner keyCenter
      (2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-β)) hownU hbodyU
      hAcmp hCmp hcarry origin coarse (orig c) (cellIdx c) hCollarCell (hRinTgt key) (hRinWin key) hU
    exact (hsupp.trans hsub).trans (Set.image_mono (Metric.closedBall_subset_closedBall hradLe))
  · have hsub := crossStage_palette_hit_support site coverP keyOwner keyCenter
      (2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-β)) hownP hbodyP
      hAcmp hCmp hcarry origin coarse (orig c) (cellIdx c) hCollarCell (hRinTgt key) (hRinWin key) hP
    exact (hsupp.trans hsub).trans (Set.image_mono (Metric.closedBall_subset_closedBall hradLe))

end CrossStageSupport

section SingleLetterRoomGeometry

variable {«ι» Cut M : Type*} {n : ℕ} [Fintype Cut] [Fintype «ι»] [DecidableEq «ι»]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- **Unified Stage-0/1/2 Single-Letter Geometric Discharge**:
Given a cell `cell` whose mask `G.partition cell` is hit by a point in
`(site.chart o).symm '' closedBall c (R_in_c * coarse * h^(-β))` (extracted from `KeyCenteredSupport`
of the stage's input weights via `exists_hit_point_of_mem_occupiedLetters`), simultaneously proves
ALL FIVE geometric hypotheses of W3 (`hpartSrc`, `hpartBall`, `hballGrid`) and
`Neon2HighOrderAttenuationBridge` (`hsuppInWin`, `hsuppObs`)! -/
theorem stage_singleLetter_room_geometry
    {U V Z : Weight} {i : Fin 3}
    (site : MixedPhysicalSite Reg «ι» n M) {φ : Reg → M → ℝ} {tune : Reg → ℝ}
    (G : RegisteredGridSpectrum (site.withMaterialPhases φ tune) U V Z i Cut)
    (origin : «ι» → X) (coarse : Pos) (cellIdx : Cut → Fin n → ℤ)
    (hmask : ∀ c, (G.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale origin coarse (G.origin c) (cellIdx c))
    {δ_cmp A_cmp : ℝ} (hAcmp : 1 ≤ A_cmp)
    (hCmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    {β R_in_c R_supp_c w : ℝ} (hβ : 0 ≤ β)
    (hLadder1 : R_in_c + 2 * A_cmp * (Real.sqrt (n : ℝ) + 1) ≤ R_supp_c)
    (hLadder2 : (Real.sqrt (n : ℝ) + 1) + A_cmp * (R_in_c + 8 * R_supp_c) ≤ (twoBandHarmCoeff n A_cmp : ℝ))
    (hRinLeOut : R_in_c ≤ 8 * R_supp_c)
    (hSuppLeOut : R_supp_c ≤ 8 * R_supp_c)
    (hOutLeW : 8 * R_supp_c * (coarse : ℝ) * site.amplitude ^ (-β) ≤ w / 2)
    (hCollarCell : (site.scale : ℝ) * (2 * materialGridRadius n coarse) ≤ δ_cmp)
    (hCollarOut : (site.scale : ℝ) * ((R_in_c + 8 * R_supp_c) * (coarse : ℝ) * site.amplitude ^ (-β)) ≤ δ_cmp)
    (cell : Cut) (o : «ι») (c : X) (P_win : Set X)
    (hballP : Metric.closedBall c (w / 2) ⊆ P_win ∩ (site.chart o).target)
    (hballWin : (site.chart o).symm '' Metric.closedBall c (w / 2) ⊆ site.window o)
    (hPwinObs : P_win ⊆ site.obs o)
    (hHit : ∃ p₀ ∈ tsupport (G.partition cell),
      p₀ ∈ (site.chart o).symm '' Metric.closedBall c (R_in_c * (coarse : ℝ) * site.amplitude ^ (-β))) :
    let e := site.chart o
    let z₀ := nativeGridCenter (origin (G.origin cell)) coarse (cellIdx cell)
    tsupport (G.partition cell) ⊆ e.source ∧
    e '' tsupport (G.partition cell) ⊆ Metric.closedBall c (R_supp_c * (coarse : ℝ) * site.amplitude ^ (-β)) ∧
    (∀ y ∈ e.symm '' Metric.closedBall c (8 * R_supp_c * (coarse : ℝ) * site.amplitude ^ (-β)),
      y ∈ (site.chart (G.origin cell)).source ∧
      site.chart (G.origin cell) y ∈ Metric.closedBall z₀
        ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-β))) ∧
    tsupport (G.ownerMask cell o) ⊆ P_win ∩ e.target ∧
    (∀ x ∈ tsupport (G.ownerMask cell o), x ∈ site.obs o) := by
  intro e z₀
  let sc : ℝ := (coarse : ℝ) * site.amplitude ^ (-β)
  have hscNN : 0 ≤ sc := mul_nonneg coarse.property.le (Real.rpow_nonneg site.positive.le _)
  have hpow1 : (1 : ℝ) ≤ site.amplitude ^ (-β) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_nonpos.mpr hβ)
  have hR_in_le_w : R_in_c * sc ≤ w / 2 :=
    (mul_le_mul_of_nonneg_right hRinLeOut hscNN).trans (by simpa only [sc, mul_assoc] using hOutLeW)
  have hR_out_le_w : 8 * R_supp_c * sc ≤ w / 2 := by simpa only [sc, mul_assoc] using hOutLeW
  have hR_supp_le_w : R_supp_c * sc ≤ w / 2 :=
    (mul_le_mul_of_nonneg_right hSuppLeOut hscNN).trans hR_out_le_w
  have hRinSub : Metric.closedBall c (R_in_c * sc) ⊆ Metric.closedBall c (w / 2) :=
    Metric.closedBall_subset_closedBall hR_in_le_w
  have hRoutSub : Metric.closedBall c (8 * R_supp_c * sc) ⊆ Metric.closedBall c (w / 2) :=
    Metric.closedBall_subset_closedBall hR_out_le_w
  have hPartEq : tsupport (G.partition cell) =
      tsupport (physicalGridMask site.atlas site.center site.scale origin coarse (G.origin cell) (cellIdx cell)) := by
    rw [← hmask cell]
  have hHitMask : ∃ p₀ ∈ tsupport (physicalGridMask site.atlas site.center site.scale origin coarse (G.origin cell) (cellIdx cell)),
      p₀ ∈ e.symm '' Metric.closedBall c (R_in_c * sc) := by
    simpa only [sc, mul_assoc, ← hPartEq] using hHit
  have hCollarSum : (site.scale : ℝ) * (R_in_c * sc + 8 * R_supp_c * sc) ≤ δ_cmp := by
    have heq : R_in_c * sc + 8 * R_supp_c * sc = (R_in_c + 8 * R_supp_c) * (coarse : ℝ) * site.amplitude ^ (-β) := by
      dsimp only [sc]; ring
    rw [heq]; exact hCollarOut
  obtain ⟨hsrc, hball, hgrid⟩ := cell_hit_support_and_grid_ball site origin coarse (G.origin cell) o (cellIdx cell)
    c (R_in_c * sc) (8 * R_supp_c * sc) hAcmp hCmp hcarry
    (hRinSub.trans (hballP.trans Set.inter_subset_right))
    ((Set.image_mono hRinSub).trans hballWin)
    (hRoutSub.trans (hballP.trans Set.inter_subset_right))
    hCollarCell hCollarSum hHitMask
  have hcellLe : materialGridRadius n coarse ≤ (Real.sqrt (n : ℝ) + 1) * sc := by
    unfold materialGridRadius
    have hnn : 0 ≤ (Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) :=
      mul_nonneg (by positivity) coarse.property.le
    calc
      (Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) = ((Real.sqrt (n : ℝ) + 1) * (coarse : ℝ)) * 1 := (mul_one _).symm
      _ ≤ ((Real.sqrt (n : ℝ) + 1) * (coarse : ℝ)) * site.amplitude ^ (-β) := mul_le_mul_of_nonneg_left hpow1 hnn
      _ = (Real.sqrt (n : ℝ) + 1) * sc := by dsimp only [sc]; ring
  have hballRad : R_in_c * sc + 2 * A_cmp * materialGridRadius n coarse ≤ R_supp_c * sc := by
    have hA0 : 0 ≤ A_cmp := zero_le_one.trans hAcmp
    have h1 := mul_le_mul_of_nonneg_left hcellLe (by linarith only [hA0] : 0 ≤ 2 * A_cmp)
    have h2 := mul_le_mul_of_nonneg_right hLadder1 hscNN
    linarith only [h1, h2]
  have hgridRad : materialGridRadius n coarse + A_cmp * (R_in_c * sc + 8 * R_supp_c * sc) ≤
      (twoBandHarmCoeff n A_cmp : ℝ) * sc := by
    have h2 := mul_le_mul_of_nonneg_right hLadder2 hscNN
    linarith only [hcellLe, h2]
  have hpartSrc : tsupport (G.partition cell) ⊆ e.source := by rw [hPartEq]; exact hsrc
  have hpartBall : e '' tsupport (G.partition cell) ⊆
      Metric.closedBall c (R_supp_c * (coarse : ℝ) * site.amplitude ^ (-β)) := by
    rw [hPartEq]
    refine hball.trans (Metric.closedBall_subset_closedBall ?_)
    simpa only [sc, mul_assoc] using hballRad
  have hballGrid : ∀ y ∈ e.symm '' Metric.closedBall c (8 * R_supp_c * (coarse : ℝ) * site.amplitude ^ (-β)),
      y ∈ (site.chart (G.origin cell)).source ∧
      site.chart (G.origin cell) y ∈ Metric.closedBall z₀
        ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-β)) := by
    intro y hy
    have hy' : y ∈ e.symm '' Metric.closedBall c (8 * R_supp_c * sc) := by
      simpa only [sc, mul_assoc] using hy
    obtain ⟨h1, h2⟩ := hgrid y hy'
    refine ⟨h1, Metric.closedBall_subset_closedBall ?_ h2⟩
    simpa only [sc, mul_assoc] using hgridRad
  have hmaskEq := (G.ownerMask_geometry cell o hpartSrc).1
  have hsuppInWin : tsupport (G.ownerMask cell o) ⊆ P_win ∩ e.target := by
    rw [hmaskEq]
    exact hpartBall.trans ((Metric.closedBall_subset_closedBall
      (by simpa only [sc, mul_assoc] using hR_supp_le_w)).trans hballP)
  have hsuppObs : ∀ x ∈ tsupport (G.ownerMask cell o), x ∈ site.obs o :=
    fun x hx => hPwinObs (hsuppInWin hx).1
  exact ⟨hpartSrc, hpartBall, hballGrid, hsuppInWin, hsuppObs⟩

/-- **Stage Output `KeyCenteredSupport` Closure (`keyCenteredSupport_of_stage_decomp`)**:
Combines single-letter room support (`card ≤ 1`, from W3's `modeSupp`) with multi-letter cell
support (`2 ≤ card`, from `mixedWordBody_subset_material_support`) into `KeyCenteredSupport` of
`W` (`Y_w` at Stage 0 with `8 * R_supp0`, `Z_w` at Stage 1 with `8 * R_supp1`)! -/
theorem keyCenteredSupport_of_stage_decomp
    {U V Z W : Weight} {i : Fin 3}
    (site : MixedPhysicalSite Reg «ι» n M) {φ : Reg → M → ℝ} {tune : Reg → ℝ}
    (G : RegisteredGridSpectrum (site.withMaterialPhases φ tune) U V Z i Cut)
    (origin : «ι» → X) (coarse : Pos) (cellIdx : Cut → Fin n → ℤ)
    (hmask : ∀ c, (G.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale origin coarse (G.origin c) (cellIdx c))
    (keyOwner : Reg → «ι») (keyCenter : Reg → X)
    {δ_cmp A_cmp : ℝ} (hAcmp : 1 ≤ A_cmp)
    (hCmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ a, tsupport (site.atlas.part a) ⊆ site.window a)
    {β R_in_c R_supp_c R_out_c : ℝ} (hβ : 0 ≤ β)
    (hLadder1 : R_in_c + 2 * A_cmp * (Real.sqrt (n : ℝ) + 1) ≤ R_supp_c)
    (hSuppLeOut : R_supp_c ≤ R_out_c)
    (hCollarCell : (site.scale : ℝ) * (2 * materialGridRadius n coarse) ≤ δ_cmp)
    (hCollar2In : (site.scale : ℝ) * ((R_in_c + R_in_c) * (coarse : ℝ) * site.amplitude ^ (-β)) ≤ δ_cmp)
    (hRinTgt : ∀ key, Metric.closedBall (keyCenter key) (R_in_c * (coarse : ℝ) * site.amplitude ^ (-β)) ⊆
      (site.chart (keyOwner key)).target)
    (hRinWin : ∀ key, (site.chart (keyOwner key)).symm ''
        Metric.closedBall (keyCenter key) (R_in_c * (coarse : ℝ) * site.amplitude ^ (-β)) ⊆
      site.window (keyOwner key))
    (hPalHit : ∀ (cell : Cut) (key : Reg), key ∈ G.palette cell →
      ∃ p₀ ∈ tsupport (G.partition cell),
        p₀ ∈ (site.chart (keyOwner key)).symm ''
          Metric.closedBall (keyCenter key) (R_in_c * (coarse : ℝ) * site.amplitude ^ (-β)))
    (hSingle : ∀ a : Fin W.weight.count, (W.label a).support.card ≤ 1 →
      ∀ key ∈ (W.label a).support,
        tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆
          (site.chart (keyOwner key)).symm ''
            Metric.closedBall (keyCenter key) (R_out_c * (coarse : ℝ) * site.amplitude ^ (-β)))
    (hMulti : ∀ a : Fin W.weight.count, 2 ≤ (W.label a).support.card →
      ∃ cell : Cut, (W.label a).support ⊆ G.palette cell ∧
        tsupport (W.weight.realField a) ∪ tsupport (W.weight.imagField a) ⊆ tsupport (G.partition cell)) :
    KeyCenteredSupport site keyOwner keyCenter (R_out_c * (coarse : ℝ) * site.amplitude ^ (-β)) W := by
  let sc : ℝ := (coarse : ℝ) * site.amplitude ^ (-β)
  have hscNN : 0 ≤ sc := mul_nonneg coarse.property.le (Real.rpow_nonneg site.positive.le _)
  have hpow1 : (1 : ℝ) ≤ site.amplitude ^ (-β) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge site.positive site.small (neg_nonpos.mpr hβ)
  have hcellLe : materialGridRadius n coarse ≤ (Real.sqrt (n : ℝ) + 1) * sc := by
    unfold materialGridRadius
    have hnn : 0 ≤ (Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) :=
      mul_nonneg (by positivity) coarse.property.le
    calc
      (Real.sqrt (n : ℝ) + 1) * (coarse : ℝ) = ((Real.sqrt (n : ℝ) + 1) * (coarse : ℝ)) * 1 := (mul_one _).symm
      _ ≤ ((Real.sqrt (n : ℝ) + 1) * (coarse : ℝ)) * site.amplitude ^ (-β) := mul_le_mul_of_nonneg_left hpow1 hnn
      _ = (Real.sqrt (n : ℝ) + 1) * sc := by dsimp only [sc]; ring
  have hballRad : R_in_c * sc + 2 * A_cmp * materialGridRadius n coarse ≤ R_out_c * sc := by
    have hA0 : 0 ≤ A_cmp := zero_le_one.trans hAcmp
    have h1 := mul_le_mul_of_nonneg_left hcellLe (by linarith only [hA0] : 0 ≤ 2 * A_cmp)
    have h2 := mul_le_mul_of_nonneg_right (hLadder1.trans hSuppLeOut) hscNN
    linarith only [h1, h2]
  have hCollarSum : (site.scale : ℝ) * (R_in_c * sc + R_in_c * sc) ≤ δ_cmp := by
    have heq : R_in_c * sc + R_in_c * sc = (R_in_c + R_in_c) * (coarse : ℝ) * site.amplitude ^ (-β) := by
      dsimp only [sc]; ring
    rw [heq]; exact hCollar2In
  have hCell : ∀ (cell : Cut) (key : Reg), key ∈ G.palette cell →
      tsupport (G.partition cell : M → ℝ) ⊆
        (site.chart (keyOwner key)).symm '' Metric.closedBall (keyCenter key) (R_out_c * (coarse : ℝ) * site.amplitude ^ (-β)) := by
    intro cell key hkey
    have hPartEq : tsupport (G.partition cell) =
        tsupport (physicalGridMask site.atlas site.center site.scale origin coarse (G.origin cell) (cellIdx cell)) := by
      rw [← hmask cell]
    have hHitMask : ∃ p₀ ∈ tsupport (physicalGridMask site.atlas site.center site.scale origin coarse (G.origin cell) (cellIdx cell)),
        p₀ ∈ (site.chart (keyOwner key)).symm '' Metric.closedBall (keyCenter key) (R_in_c * sc) := by
      simpa only [sc, mul_assoc, ← hPartEq] using hPalHit cell key hkey
    have hTgt : Metric.closedBall (keyCenter key) (R_in_c * sc) ⊆ (site.chart (keyOwner key)).target := by
      simpa only [sc, mul_assoc] using hRinTgt key
    have hWin : (site.chart (keyOwner key)).symm '' Metric.closedBall (keyCenter key) (R_in_c * sc) ⊆
        site.window (keyOwner key) := by
      simpa only [sc, mul_assoc] using hRinWin key
    obtain ⟨hsrc, hball, _⟩ := cell_hit_support_and_grid_ball site origin coarse (G.origin cell) (keyOwner key)
      (cellIdx cell) (keyCenter key) (R_in_c * sc) (R_in_c * sc) hAcmp hCmp hcarry
      hTgt hWin hTgt hCollarCell hCollarSum hHitMask
    intro y hy
    have hyMask : y ∈ tsupport (physicalGridMask site.atlas site.center site.scale origin coarse
        (G.origin cell) (cellIdx cell)) := by
      rw [← hPartEq]; exact hy
    refine ⟨site.chart (keyOwner key) y, ?_, (site.chart (keyOwner key)).left_inv (hsrc hyMask)⟩
    refine Metric.closedBall_subset_closedBall ?_ (hball ⟨y, hyMask, rfl⟩)
    simpa only [sc, mul_assoc] using hballRad
  simpa only [max_self] using keyCenteredSupport_of_single_and_multi site keyOwner keyCenter
    (R_out_c * (coarse : ℝ) * site.amplitude ^ (-β)) (R_out_c * (coarse : ℝ) * site.amplitude ^ (-β)) W
    (fun c => (G.partition c : M → ℝ)) G.palette hSingle hMulti hCell

end SingleLetterRoomGeometry

#print axioms fourierCellPrimaryPalette_eq_of_cover_data
#print axioms crossStage_palette_hit_support
#print axioms crossStage_output_keyCenteredSupport
#print axioms stage_singleLetter_room_geometry
#print axioms keyCenteredSupport_of_stage_decomp

end CriticalEmbedding.Feedback.Neon2StageSupportBridge
