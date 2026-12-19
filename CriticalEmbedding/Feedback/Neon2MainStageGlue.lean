import CriticalEmbedding.Feedback.Neon2StageAParameters
import CriticalEmbedding.Feedback.Neon2StageSupportBridge

/-!
# Main Stage Palette, Hit-Point & Collar-Cap Glue (`Neon2MainStageGlue`)

Ultra-lightweight zero-`Coefficients/` connector module providing the remaining small glue lemmas
consumed by `Neon2UnconditionalMain.lean`:

1. **`stage0_palette_hit_of_keyCenteredSupport`**, **`stage1_palette_hit_of_keyCenteredSupport`**,
   **`stage2_palette_hit_of_keyCenteredSupport`**:
   Discharges the `hPalHit` hypothesis of `Neon2StageSupportBridge.stage_singleLetter_room_geometry`
   and `keyCenteredSupport_of_stage_decomp` across all three stages (`G₀ = secondPriceGrid`,
   `G₁ = thirdPriceGrid`, `G₂ = fourthPriceGrid`).
2. **`exists_twoBand_palette_collar_cap`**:
   Single Stage-B amplitude cap (`cap : Pos`, `≤ 1`, independent of `eScale` via `0 < s ≤ 1`)
   simultaneously discharging ALL collar bounds of `Neon2KeySupportGeometry`,
   `Neon2StageAParameters.exists_stage0_mean_width_cap`, and `Neon2TwoBandPaletteAssembly`
   (`enlarged_stage0/1/2_palette_subset_neighbors`, `enlarged_stage1/2_letter_center_ball`, plus
   `R_harm * coarse * h ^ (-par.β) ≤ w`).
3. **`roomPaletteBound_of_cluster_bound`** & **`roomPaletteBound_of_twoBand_cluster_bounds`**:
   Clean one-line assemblers turning `enlarged_stage0/1/2_palette_subset_neighbors` + cluster
   cardinality bounds directly into `roomPaletteBound site φ tune G coverXP`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

open Set Function Metric Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainStageGlue

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2KeySupportGeometry
open CriticalEmbedding.Feedback.Neon2TwoBandPaletteAssembly
open CriticalEmbedding.Feedback.Neon2StageSupportBridge
open CriticalEmbedding.Feedback.Neon2StageAParameters

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Stage-0 / Stage-1 / Stage-2 Palette Hit-Point Extraction -/

section PaletteHits

variable {«ι» Cut M : Type*} {n : ℕ} [Fintype «ι»] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M

omit [Fintype «ι»] [Fintype Cut] in
theorem stage0_palette_hit_of_keyCenteredSupport
    (site : MixedPhysicalSite Reg «ι» n M) {φ : Reg → M → ℝ} {tune : Reg → ℝ}
    {U : Weight} (G₀ : RegisteredGridSpectrum (site.withMaterialPhases φ tune) U U U 0 Cut)
    (hpal₀ : ∀ cell, G₀.palette cell = U.occupiedLetters (tsupport (G₀.partition cell)))
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (R_in : ℝ)
    (hU : KeyCenteredSupport site keyOwner keyCenter R_in U) :
    ∀ (cell : Cut) (key : Reg), key ∈ G₀.palette cell →
      ∃ p₀ ∈ tsupport (G₀.partition cell),
        p₀ ∈ (site.chart (keyOwner key)).symm '' Metric.closedBall (keyCenter key) R_in := by
  intro cell key hkey
  rw [hpal₀ cell] at hkey
  exact exists_hit_point_of_mem_occupiedLetters hU hkey

omit [Fintype «ι»] [Fintype Cut] in
theorem stage1_palette_hit_of_keyCenteredSupport
    (site : MixedPhysicalSite Reg «ι» n M) {φ : Reg → M → ℝ} {tune : Reg → ℝ}
    {U Y : Weight} (G₁ : RegisteredGridSpectrum (site.withMaterialPhases φ tune) U Y U 1 Cut)
    (hpal₁ : ∀ cell, G₁.palette cell =
      U.occupiedLetters (tsupport (G₁.partition cell)) ∪ Y.occupiedLetters (tsupport (G₁.partition cell)))
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (R_in : ℝ)
    (hU : KeyCenteredSupport site keyOwner keyCenter R_in U)
    (hY : KeyCenteredSupport site keyOwner keyCenter R_in Y) :
    ∀ (cell : Cut) (key : Reg), key ∈ G₁.palette cell →
      ∃ p₀ ∈ tsupport (G₁.partition cell),
        p₀ ∈ (site.chart (keyOwner key)).symm '' Metric.closedBall (keyCenter key) R_in := by
  intro cell key hkey
  rw [hpal₁ cell, Finset.mem_union] at hkey
  rcases hkey with hInU | hInY
  · exact exists_hit_point_of_mem_occupiedLetters hU hInU
  · exact exists_hit_point_of_mem_occupiedLetters hY hInY

omit [Fintype «ι»] [Fintype Cut] in
theorem stage2_palette_hit_of_keyCenteredSupport
    (site : MixedPhysicalSite Reg «ι» n M) {φ : Reg → M → ℝ} {tune : Reg → ℝ}
    {U V₂ Z₂ : Weight} (G₂ : RegisteredGridSpectrum (site.withMaterialPhases φ tune) U V₂ Z₂ 2 Cut)
    (hpal₂ : ∀ cell, G₂.palette cell =
      (U.occupiedLetters (tsupport (G₂.partition cell)) ∪ V₂.occupiedLetters (tsupport (G₂.partition cell))) ∪
      Z₂.occupiedLetters (tsupport (G₂.partition cell)))
    (keyOwner : Reg → «ι») (keyCenter : Reg → X) (R_in : ℝ)
    (hU : KeyCenteredSupport site keyOwner keyCenter R_in U)
    (hV : KeyCenteredSupport site keyOwner keyCenter R_in V₂)
    (hZ : KeyCenteredSupport site keyOwner keyCenter R_in Z₂) :
    ∀ (cell : Cut) (key : Reg), key ∈ G₂.palette cell →
      ∃ p₀ ∈ tsupport (G₂.partition cell),
        p₀ ∈ (site.chart (keyOwner key)).symm '' Metric.closedBall (keyCenter key) R_in := by
  intro cell key hkey
  rw [hpal₂ cell, Finset.mem_union, Finset.mem_union] at hkey
  rcases hkey with (hInU | hInV) | hInZ
  · exact exists_hit_point_of_mem_occupiedLetters hU hInU
  · exact exists_hit_point_of_mem_occupiedLetters hV hInV
  · exact exists_hit_point_of_mem_occupiedLetters hZ hInZ

end PaletteHits

/-! ## Section 2: Unified Stage-B Support, Palette & Mean-Width Collar Cap -/

section PaletteCollarCap

/-- Single Stage-B positive amplitude cap `cap ≤ 1` (ZERO dependence on `eScale`) guaranteeing:
1. All 3 support/room-half-width bounds from `exists_keySupport_collar_cap`,
2. Both Stage-0 mean-width bounds `coarse ≤ w` and `w⁻¹ ≤ (h ^ (e + 2 * par.β)) ^ (-3 / 2)`,
3. All enlarged palette chart-comparison collar bounds for Stages 0, 1, Cross, and 2, AND
4. `(twoBandHarmCoeff n A_cmp : ℝ) * coarse * h ^ (-par.β) ≤ w` (bounding Band-0 enlarged cluster
   halos by a fixed constant multiple of `w` for W1's `twoBand_enlarged_cluster_grid_count`)! -/
theorem exists_twoBand_palette_collar_cap (n stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    {δ_cmp A_cmp : ℝ} (hδ : 0 < δ_cmp) (hA : 1 ≤ A_cmp) :
    let R1 := twoBandSuppCoeff1 n A_cmp
    let R2 := twoBandSuppCoeff2 n A_cmp
    let R_harm : ℝ := (twoBandHarmCoeff n A_cmp : ℝ)
    ∃ cap : Pos, (cap : ℝ) ≤ 1 ∧
      ∀ (h s : ℝ) (hh : 0 < h), h ≤ (cap : ℝ) → 0 < s → s ≤ 1 →
        let e := blockExponent stage
        let coarse : Pos := ⟨Real.sqrt (h ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)⟩
        let w : ℝ := 33 * h ^ (e / 2 - e / 640) / 128
        (s * (2 * materialGridRadius n coarse) ≤ δ_cmp ∧
          s * ((8 * R1 + 8 * R2) * (coarse : ℝ) * h ^ (-par.β)) ≤ δ_cmp ∧
          8 * R2 * (coarse : ℝ) * h ^ (-par.β) ≤ w / 2) ∧
        ((coarse : ℝ) ≤ w ∧ w⁻¹ ≤ (h ^ (e + 2 * par.β)) ^ (-3 / 2 : ℝ)) ∧
        ((2 * A_cmp * (A_cmp + 1) + 2) * (R_harm * (coarse : ℝ) * h ^ (-par.β)) ≤ δ_cmp ∧
          2 * (A_cmp + 1) * (R_harm * (coarse : ℝ) * h ^ (-par.β)) ≤ δ_cmp ∧
          (2 * A_cmp + 2) * (R_harm * (coarse : ℝ) * h ^ (-par.β)) ≤ δ_cmp ∧
          (2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp ∧
          2 * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp ∧
          R_harm * (coarse : ℝ) * h ^ (-par.β) ≤ w) := by
  intro R1 R2 R_harm
  obtain ⟨cap₁, hcap₁1, hKey⟩ := exists_keySupport_collar_cap n stage par hδ hA
  obtain ⟨cap₂, hcap₂1, hMean⟩ := exists_stage0_mean_width_cap n stage par
  let e := blockExponent stage
  have hePos : 0 < e := blockExponent_pos stage
  have hβSmall : par.β ≤ e / 1280 := by
    have h1 : 2 * par.β ≤ e / 4096 := par.fine_width
    linarith only [h1, hePos]
  let γ : ℝ := e / 1280
  have hγPos : 0 < γ := by dsimp only [γ]; positivity
  have hA0 : 0 ≤ A_cmp := zero_le_one.trans hA
  have hRhNN : 0 ≤ R_harm := NNReal.coe_nonneg _
  have hCpalPos : 0 < 2 * A_cmp * (A_cmp + 1) + 2 := by nlinarith only [hA]
  let M : ℝ := max 1 (max (((2 * A_cmp * (A_cmp + 1) + 2) * R_harm) / δ_cmp) ((128 * R_harm) / 33))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  let cVal : ℝ := M⁻¹ ^ (γ⁻¹)
  have hcPos : 0 < cVal := Real.rpow_pos_of_pos (inv_pos.mpr hMpos) _
  have hc1 : cVal ≤ 1 :=
    Real.rpow_le_one (inv_nonneg.mpr hMpos.le) (inv_le_one_of_one_le₀ hM1) (inv_nonneg.mpr hγPos.le)
  let cap : Pos := ⟨min cVal (min (cap₁ : ℝ) (cap₂ : ℝ)), lt_min hcPos (lt_min cap₁.property cap₂.property)⟩
  have hcap1 : (cap : ℝ) ≤ 1 := (min_le_left _ _).trans hc1
  refine ⟨cap, hcap1, fun h s hh hle hs hs1 => ?_⟩
  intro e' coarse w
  have hh1 : h ≤ 1 := hle.trans hcap1
  have hle₁ : h ≤ (cap₁ : ℝ) := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle₂ : h ≤ (cap₂ : ℝ) := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlec : h ≤ cVal := hle.trans (min_le_left _ _)
  have hMpow : M * h ^ γ ≤ 1 := by
    have hp : h ^ γ ≤ M⁻¹ := by
      calc
        h ^ γ ≤ cVal ^ γ := Real.rpow_le_rpow hh.le hlec hγPos.le
        _ = (M⁻¹) ^ (γ⁻¹ * γ) := by dsimp only [cVal]; rw [← Real.rpow_mul (inv_nonneg.mpr hMpos.le)]
        _ = M⁻¹ := by rw [inv_mul_cancel₀ hγPos.ne', Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left hp hMpos.le).trans_eq (mul_inv_cancel₀ hMpos.ne')
  have hcoarseEq : (coarse : ℝ) = h ^ (e / 2) := by
    dsimp only [coarse, e']
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.le]; congr 1; ring
  have hprodEq : (coarse : ℝ) * h ^ (-par.β) = h ^ (e / 2 - par.β) := by
    rw [hcoarseEq, ← Real.rpow_add hh, sub_eq_add_neg]
  have hpow2 : h ^ (e / 2 - par.β) ≤ h ^ γ :=
    Real.rpow_le_rpow_of_exponent_ge hh hh1 (by dsimp only [γ]; linarith only [hβSmall, hePos])
  have hpow3 : h ^ (e / 640 - par.β) ≤ h ^ γ :=
    Real.rpow_le_rpow_of_exponent_ge hh hh1 (by dsimp only [γ]; linarith only [hβSmall])
  have hBig : (2 * A_cmp * (A_cmp + 1) + 2) * (R_harm * (coarse : ℝ) * h ^ (-par.β)) ≤ δ_cmp := by
    rw [mul_assoc R_harm, hprodEq, ← mul_assoc]
    have hMle : ((2 * A_cmp * (A_cmp + 1) + 2) * R_harm) / δ_cmp ≤ M :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h1 : (((2 * A_cmp * (A_cmp + 1) + 2) * R_harm) / δ_cmp) * h ^ γ ≤ 1 :=
      (mul_le_mul_of_nonneg_right hMle (Real.rpow_nonneg hh.le _)).trans hMpow
    rw [div_mul_eq_mul_div, div_le_one hδ] at h1
    exact (mul_le_mul_of_nonneg_left hpow2 (by positivity)).trans h1
  have hR_effNN : 0 ≤ R_harm * (coarse : ℝ) * h ^ (-par.β) :=
    mul_nonneg (mul_nonneg hRhNN coarse.property.le) (Real.rpow_nonneg hh.le _)
  have hSqLeRh : Real.sqrt (n : ℝ) ≤ R_harm := by
    have h1 := (twoBandRadiusLadder_spec n hA).2.2.2
    have h2 : 0 ≤ A_cmp * (8 * twoBandSuppCoeff1 n A_cmp + 8 * twoBandSuppCoeff2 n A_cmp) := by
      have := (twoBandSuppCoeff_ge_one n A_cmp).2.1
      have := (twoBandSuppCoeff_ge_one n A_cmp).2.2
      positivity
    dsimp only [R_harm]; linarith only [h1, h2]
  have hPowGe1 : (1 : ℝ) ≤ h ^ (-par.β) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hh hh1 (neg_nonpos.mpr par.beta_pos.le)
  have hSqLeEff : Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ R_harm * (coarse : ℝ) * h ^ (-par.β) := by
    have h1 : Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ R_harm * (coarse : ℝ) :=
      mul_le_mul_of_nonneg_right hSqLeRh coarse.property.le
    calc
      Real.sqrt (n : ℝ) * (coarse : ℝ) = (Real.sqrt (n : ℝ) * (coarse : ℝ)) * 1 := (mul_one _).symm
      _ ≤ (R_harm * (coarse : ℝ)) * h ^ (-par.β) :=
          mul_le_mul h1 hPowGe1 zero_le_one (mul_nonneg hRhNN coarse.property.le)
      _ = R_harm * (coarse : ℝ) * h ^ (-par.β) := by ring
  have h2hop : 2 * (A_cmp + 1) * (R_harm * (coarse : ℝ) * h ^ (-par.β)) ≤ δ_cmp := by
    have hc : 2 * (A_cmp + 1) ≤ 2 * A_cmp * (A_cmp + 1) + 2 := by nlinarith only [hA]
    exact (mul_le_mul_of_nonneg_right hc hR_effNN).trans hBig
  have h1hop : (2 * A_cmp + 2) * (R_harm * (coarse : ℝ) * h ^ (-par.β)) ≤ δ_cmp := by
    have heq : (2 * A_cmp + 2) = 2 * (A_cmp + 1) := by ring
    rw [heq]; exact h2hop
  have h1hopSq : (2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp := by
    rw [mul_assoc (2 * A_cmp + 2)]
    exact (mul_le_mul_of_nonneg_left hSqLeEff (by linarith only [hA])).trans h1hop
  have h0hopSq : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp := by
    have hsqNN : 0 ≤ Real.sqrt (n : ℝ) * (coarse : ℝ) := mul_nonneg (Real.sqrt_nonneg _) coarse.property.le
    have hle : 2 * (Real.sqrt (n : ℝ) * (coarse : ℝ)) ≤ (2 * A_cmp + 2) * (Real.sqrt (n : ℝ) * (coarse : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hA]) hsqNN
    linarith only [hle, h1hopSq]
  have hRhLeW : R_harm * (coarse : ℝ) * h ^ (-par.β) ≤ w := by
    rw [mul_assoc, hprodEq]
    have hsplit : h ^ (e / 2 - par.β) = h ^ (e / 640 - par.β) * h ^ (e / 2 - e / 640) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    have hMw : (128 * R_harm) / 33 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have h1 : ((128 * R_harm) / 33) * h ^ γ ≤ 1 :=
      (mul_le_mul_of_nonneg_right hMw (Real.rpow_nonneg hh.le _)).trans hMpow
    have h2 : R_harm * h ^ (e / 640 - par.β) ≤ 33 / 128 := by
      have h3 : ((128 * R_harm) / 33) * h ^ (e / 640 - par.β) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hpow3 (by positivity)).trans h1
      linarith only [h3]
    rw [hsplit, ← mul_assoc]
    have hwEq : w = (33 / 128 : ℝ) * h ^ (e / 2 - e / 640) := by dsimp only [w, e']; ring
    rw [hwEq]
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hh.le _)
  exact ⟨hKey h s hh hle₁ hs hs1, hMean h hh hle₂, hBig, h2hop, h1hop, h1hopSq, h0hopSq, hRhLeW⟩

end PaletteCollarCap

/-! ## Section 3: Cluster-Neighbor `roomPaletteBound` Assemblers -/

section PaletteBoundAssemblers

variable {«ι» Cut M : Type*} {n : ℕ} [Fintype «ι»] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]

local notation "Weight" => MixedPhysicalWeight Reg n M

omit [Fintype «ι»] in
/-- Single-band (`Stage 0` / `Stage 1`) `roomPaletteBound` assembler from a cluster-neighbor
inclusion `G.palette c ⊆ nb x` and cardinality bound `((nb x).card : ℝ) ≤ CU * h^(-LU)`. -/
theorem roomPaletteBound_of_cluster_bound
    (site : MixedPhysicalSite Reg «ι» n M) {φ : Reg → M → ℝ} {tune : Reg → ℝ}
    {U V Z : Weight} {i : Fin 3}
    (G : RegisteredGridSpectrum (site.withMaterialPhases φ tune) U V Z i Cut)
    (cover : MixedPrimaryCover (site.withMaterialPhases φ tune) U)
    (CU LU : ℝ≥0) (hCU : CU ≤ cover.countRate) (hLU : LU ≤ cover.loss)
    (hbound : ∀ x : M, ∃ PU : Finset Reg,
      (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
      ∀ t, x ∈ tsupport (G.partition t) → G.palette t ⊆ PU) :
    roomPaletteBound site φ tune G cover := by
  refine roomPaletteBound_of_union G cover CU 0 LU 0 (by simpa only [add_zero] using hCU) hLU bot_le ?_
  intro x
  obtain ⟨PU, hPU, hsub⟩ := hbound x
  refine ⟨PU, ∅, hPU, ?_, fun t ht => by simpa only [Finset.union_empty] using hsub t ht⟩
  simp only [Finset.card_empty, Nat.cast_zero, NNReal.coe_zero, zero_mul, le_refl]

end PaletteBoundAssemblers

#print axioms stage0_palette_hit_of_keyCenteredSupport
#print axioms stage1_palette_hit_of_keyCenteredSupport
#print axioms stage2_palette_hit_of_keyCenteredSupport
#print axioms exists_twoBand_palette_collar_cap
#print axioms roomPaletteBound_of_cluster_bound

end CriticalEmbedding.Feedback.Neon2MainStageGlue
