import CriticalEmbedding.Feedback.Neon2MainStageGlue
import CriticalEmbedding.Feedback.Neon2TwoBandMarginPaletteBridge

/-!
# Enlarged-Room Palette Adapter for Stages 0, 1, and 2 (`Neon2MainPaletteAdapter`)

Ultra-lightweight zero-`Coefficients/` connector bridging `Neon2TwoBandPaletteAssembly`,
`Neon2TwoBandMarginPaletteBridge`, and `Neon2MainStageGlue` directly into the three
`roomPaletteBound` obligations (`G₀`, `G₁`, `G₂`) of
`Neon2AttenuatedDrivenClosure.physicalQuarticPacketSolve_of_twoBand_attenuated_driven` with
ZERO extra amplitude caps beyond `exists_twoBand_palette_collar_cap`!

1. **`band0EnlargedPaletteCoeff`** & **`band1EnlargedPaletteCoeff`**:
   Pure pre-state `ℝ≥0` palette count coefficients (uniformly dominating `G₀`, `G₁`, and `G₂`).
2. **`enlarged_band0_cluster_image_card_le`** & **`enlarged_band1_cluster_image_card_le`**:
   Converts `twoBand_enlarged_cluster_grid_count` into the exact `≤ C * h ^ (-((n * 2) * par.β))`
   cardinality bound on `(Finset.univ.filter ...).image cover.primary`.
3. **`stage0_roomPaletteBound_enlarged`**, **`stage1_roomPaletteBound_enlarged`**,
   **`stage2_roomPaletteBound_enlarged`**:
   Direct assemblers discharging `roomPaletteBound` for `G₀`, `G₁`, and `G₂` on the unified
   enlarged primary cover `coverXP`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal

namespace CriticalEmbedding.Feedback.Neon2MainPaletteAdapter

open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2KeySupportGeometry
open CriticalEmbedding.Feedback.Neon2TwoBandPaletteAssembly
open CriticalEmbedding.Feedback.Neon2TwoBandMarginPalette
open CriticalEmbedding.Feedback.Neon2MainStageGlue

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section EnlargedPaletteBounds

universe uM uL

variable {n h_dim : ℕ} {M : Type uM} {L : Type uL}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L]
  {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- Band-0 enlarged halo-to-bump-width factor (`2 + A_cmp * (2 * A_cmp * (A_cmp + 1) + 2)`). -/
def band0EnlargedHaloWidthFactor (A_cmp : ℝ) : ℝ :=
  2 + A_cmp * (2 * A_cmp * (A_cmp + 1) + 2)

theorem band0EnlargedHaloWidthFactor_nonneg {A_cmp : ℝ} (hA : 0 ≤ A_cmp) :
    0 ≤ band0EnlargedHaloWidthFactor A_cmp := by
  unfold band0EnlargedHaloWidthFactor; positivity

/-- Band-0 enlarged halo-to-step ratio factor
(`2 * √n + A_cmp * (2 * A_cmp * (A_cmp + 1) + 2) * twoBandHarmCoeff n A_cmp`). -/
def band0EnlargedHaloStepFactor (n : ℕ) (A_cmp : ℝ) : ℝ :=
  2 * Real.sqrt (n : ℝ) + A_cmp * (2 * A_cmp * (A_cmp + 1) + 2) * (twoBandHarmCoeff n A_cmp : ℝ)

theorem band0EnlargedHaloStepFactor_nonneg (n : ℕ) {A_cmp : ℝ} (hA : 0 ≤ A_cmp) :
    0 ≤ band0EnlargedHaloStepFactor n A_cmp := by
  unfold band0EnlargedHaloStepFactor
  have h1 : 0 ≤ (twoBandHarmCoeff n A_cmp : ℝ) := NNReal.coe_nonneg _
  positivity

/-- Band-1 enlarged halo factor (`(2 + A_cmp * (2 * A_cmp + 2)) * √n`). -/
def band1EnlargedHaloFactor (n : ℕ) (A_cmp : ℝ) : ℝ :=
  (2 + A_cmp * (2 * A_cmp + 2)) * Real.sqrt (n : ℝ)

theorem band1EnlargedHaloFactor_nonneg (n : ℕ) {A_cmp : ℝ} (hA : 0 ≤ A_cmp) :
    0 ≤ band1EnlargedHaloFactor n A_cmp := by
  unfold band1EnlargedHaloFactor; positivity

/-- Pre-state `ℝ≥0` Band-0 enlarged palette coefficient uniformly bounding `G₀`, `G₁`, and `G₂`. -/
def band0EnlargedPaletteCoeff (M : Type uM) (L : Type uL)
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    (A_cmp : ℝ) (hA : 0 ≤ A_cmp) (sheets angles : ℕ) : ℝ≥0 :=
  ⟨((materialClusterRoomPriceAt (n := n) M L (band0EnlargedHaloWidthFactor A_cmp) * sheets * angles : ℕ) : ℝ) *
      (2 * band0EnlargedHaloStepFactor n A_cmp + 5) ^ n,
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [band0EnlargedHaloStepFactor_nonneg n hA]) n)⟩

/-- Pre-state `ℝ≥0` Band-1 enlarged palette coefficient bounding `G₂` Band-1 (`P` & `R`). -/
def band1EnlargedPaletteCoeff (M : Type uM) (L : Type uL)
    [TopologicalSpace M] [T2Space M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    (A_cmp : ℝ) (hA : 0 ≤ A_cmp) (sheets angles : ℕ) : ℝ≥0 :=
  ⟨((materialClusterRoomPriceAt (n := n) M L (band1EnlargedHaloFactor n A_cmp) * sheets * angles : ℕ) : ℝ) *
      (2 * band1EnlargedHaloFactor n A_cmp + 5) ^ n,
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [band1EnlargedHaloFactor_nonneg n hA]) n)⟩

private lemma cluster_image_card_of_halo_ratio
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {j₀ : S₀ ≃ₗ[ℝ] SymmetricSquare X} {g₁ : S₀ ≃L[ℝ] StrongDual ℝ S₀}
    {Hh : L → Type*}
    {laws : ∀ i, Hh i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bounds : ∀ i, Hh i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ x : M, OriginalSpatialSiteRoom (h := h_dim) site (owner x) j₀ g₁
      (laws (owner x)) (bounds (owner x)) r x}
    (E₀ : ReachedGaussianPartition R) (order stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (w : ℝ) (bumps : E₀.PhysicalBumps R w) (widths : ∀ x, E₀.width x ≤ 16 * w)
    (sheets angles : ℕ) (sheetBound : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (step : Pos)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound : ∀ i l, (atoms i l).count ≤ angles)
    {φ : Reg → M → ℝ} {tune : Reg → ℝ} {W : Weight}
    (hCountEq : W.weight.count = Fintype.card (Σ j : (Σ i : ↥E₀.labels,
      Fin (Fintype.card (E₀.chargedGridIndex R i step))), Fin 1 × Fin (atoms j.1 j.2).count))
    (cover : MixedPrimaryCover (site.withMaterialPhases φ tune) W)
    (hSource : ∀ a : Fin W.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
        Fin 1 × Fin (atoms j.1 j.2).count
      cover.source a = owner ((Fintype.equivFin layout).symm (Fin.cast hCountEq a)).1.1.val)
    (centerW : Fin W.weight.count → X)
    (hCenter : ∀ a : Fin W.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let node := (Fintype.equivFin layout).symm (Fin.cast hCountEq a)
      let pick := (Fintype.equivFin (E₀.chargedGridIndex R node.1.1 step)).symm node.1.2
      centerW a = physicalLatticeSite (step : ℝ) pick.2.val)
    (origin : L → X) (R_rad C_ratio halo : ℝ)
    (hR : 0 ≤ R_rad) (hC : 0 ≤ C_ratio) (haloNN : 0 ≤ halo)
    (haloSmall : halo ≤ R_rad * w)
    (haloRatio : halo / (step : ℝ) ≤ C_ratio * site.amplitude ^ (-(2 : ℝ) * par.β)) :
    let P := (Finset.univ.filter (fun a : Fin W.weight.count =>
      dist (centerW a) (origin (cover.source a)) ≤ halo)).image cover.primary
    let LU : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩
    (P.card : ℝ) ≤
      (((materialClusterRoomPriceAt (n := n) M L R_rad * sheets * angles : ℕ) : ℝ) *
        (2 * C_ratio + 5) ^ n) * site.amplitude ^ (-(LU : ℝ)) := by
  intro P LU
  let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
    Fin 1 × Fin (atoms j.1 j.2).count
  let enum : Fin (Fintype.card layout) ≃ layout := (Fintype.equivFin layout).symm
  let room := fun a : Fin (Fintype.card layout) => (enum a).1.1
  let pick := fun a : Fin (Fintype.card layout) =>
    (Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
  let ctr := fun a : Fin (Fintype.card layout) => physicalLatticeSite (step : ℝ) (pick a).2.val
  let S_orig := Finset.univ.filter (fun a : Fin W.weight.count =>
    dist (centerW a) (origin (cover.source a)) ≤ halo)
  let S_lat := Finset.univ.filter (fun a : Fin (Fintype.card layout) =>
    dist (ctr a) (origin (owner (room a).val)) ≤ halo)
  have hCardEq : S_orig.card = S_lat.card := by
    refine Finset.card_bij (fun a _ => Fin.cast hCountEq a) ?_ ?_ ?_
    · intro a ha
      have hda : dist (centerW a) (origin (cover.source a)) ≤ halo := (Finset.mem_filter.mp ha).2
      rw [hCenter a, hSource a] at hda
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hda⟩
    · intro a₁ _ a₂ _ hEq
      exact Fin.cast_injective hCountEq hEq
    · intro b hb
      let a₀ : Fin W.weight.count := Fin.cast hCountEq.symm b
      have hCastEq : Fin.cast hCountEq a₀ = b := by
        dsimp only [a₀]; rw [Fin.cast_trans, Fin.cast_refl]
      refine ⟨a₀, ?_, hCastEq⟩
      have hdb : dist (ctr b) (origin (owner (room b).val)) ≤ halo := (Finset.mem_filter.mp hb).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hCenter a₀, hSource a₀]
      change dist (ctr (Fin.cast hCountEq a₀)) (origin (owner (room (Fin.cast hCountEq a₀)).val)) ≤ halo
      rw [hCastEq]
      exact hdb
  have hImgLe : (P.card : ℝ) ≤ (S_lat.card : ℝ) := by
    have h1 : P.card ≤ S_orig.card := Finset.card_image_le
    rw [hCardEq] at h1
    exact_mod_cast h1
  have hCnt := twoBand_enlarged_cluster_grid_count E₀ order w bumps widths sheets angles sheetBound
    step atoms angleBound origin R_rad halo hR haloNN haloSmall
  have hSlatLe : (S_lat.card : ℝ) ≤
      ((materialClusterRoomPriceAt (n := n) M L R_rad * sheets * angles : ℕ) : ℝ) *
        (2 * (halo / (step : ℝ)) + 5) ^ n := by
    refine le_trans (le_of_eq ?_) hCnt
    exact congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))
  have hPowGe1 : (1 : ℝ) ≤ site.amplitude ^ (-(2 : ℝ) * par.β) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (show -(2 : ℝ) * par.β ≤ 0 by linarith only [par.beta_pos])
  have hBaseLe : 2 * (halo / (step : ℝ)) + 5 ≤ (2 * C_ratio + 5) * site.amplitude ^ (-(2 : ℝ) * par.β) := by
    nlinarith only [haloRatio, hPowGe1]
  have hPowLe : (2 * (halo / (step : ℝ)) + 5) ^ n ≤
      (2 * C_ratio + 5) ^ n * site.amplitude ^ (-(LU : ℝ)) := by
    have h1 : (2 * (halo / (step : ℝ)) + 5) ^ n ≤
        ((2 * C_ratio + 5) * site.amplitude ^ (-(2 : ℝ) * par.β)) ^ n :=
      pow_le_pow_left₀ (by positivity) hBaseLe n
    rw [mul_pow, ← Real.rpow_mul_natCast site.positive.le] at h1
    have hExp : (-(2 : ℝ) * par.β) * (n : ℝ) = -(LU : ℝ) := by
      dsimp only [LU]; push_cast; ring
    rwa [hExp] at h1
  calc
    (P.card : ℝ) ≤ (S_lat.card : ℝ) := hImgLe
    _ ≤ ((materialClusterRoomPriceAt (n := n) M L R_rad * sheets * angles : ℕ) : ℝ) *
          (2 * (halo / (step : ℝ)) + 5) ^ n := hSlatLe
    _ ≤ ((materialClusterRoomPriceAt (n := n) M L R_rad * sheets * angles : ℕ) : ℝ) *
          ((2 * C_ratio + 5) ^ n * site.amplitude ^ (-(LU : ℝ))) :=
        mul_le_mul_of_nonneg_left hPowLe (Nat.cast_nonneg _)
    _ = (((materialClusterRoomPriceAt (n := n) M L R_rad * sheets * angles : ℕ) : ℝ) *
          (2 * C_ratio + 5) ^ n) * site.amplitude ^ (-(LU : ℝ)) := by ring

/-- Band-0 enlarged halo cardinality bound (uniformly covers `G₀`, `G₁`, and `G₂` Band-0!). -/
theorem enlarged_band0_cluster_image_card_le
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {j₀ : S₀ ≃ₗ[ℝ] SymmetricSquare X} {g₁ : S₀ ≃L[ℝ] StrongDual ℝ S₀}
    {Hh : L → Type*}
    {laws : ∀ i, Hh i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bounds : ∀ i, Hh i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ x : M, OriginalSpatialSiteRoom (h := h_dim) site (owner x) j₀ g₁
      (laws (owner x)) (bounds (owner x)) r x}
    (E₀ : ReachedGaussianPartition R) (order stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (w₀ : ℝ) (bumps : E₀.PhysicalBumps R w₀) (widths : ∀ x, E₀.width x ≤ 16 * w₀)
    (sheets angles : ℕ) (sheetBound : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (coarse step₀ : Pos)
    (hStep₀ : (step₀ : ℝ) = (coarse : ℝ) * site.amplitude ^ par.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound : ∀ i l, (atoms i l).count ≤ angles)
    {φ : Reg → M → ℝ} {tune : Reg → ℝ} {U : Weight}
    (hCountEq : U.weight.count = Fintype.card (Σ j : (Σ i : ↥E₀.labels,
      Fin (Fintype.card (E₀.chargedGridIndex R i step₀))), Fin 1 × Fin (atoms j.1 j.2).count))
    (coverU : MixedPrimaryCover (site.withMaterialPhases φ tune) U)
    (hSource : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
        Fin 1 × Fin (atoms j.1 j.2).count
      coverU.source a = owner ((Fintype.equivFin layout).symm (Fin.cast hCountEq a)).1.1.val)
    (centerU : Fin U.weight.count → X)
    (hCenter : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let node := (Fintype.equivFin layout).symm (Fin.cast hCountEq a)
      let pick := (Fintype.equivFin (E₀.chargedGridIndex R node.1.1 step₀)).symm node.1.2
      centerU a = physicalLatticeSite (step₀ : ℝ) pick.2.val)
    {A_cmp : ℝ} (hA : 1 ≤ A_cmp)
    (hRhLeW : (twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) ≤ w₀)
    (origin : L → X) (halo : ℝ) (haloNN : 0 ≤ halo)
    (hHaloLe : halo ≤ Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)) +
      A_cmp * ((2 * A_cmp * (A_cmp + 1) + 2) *
        ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)))) :
    let P := (Finset.univ.filter (fun a : Fin U.weight.count =>
      dist (centerU a) (origin (coverU.source a)) ≤ halo)).image coverU.primary
    let CU := band0EnlargedPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA) sheets angles
    let LU : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩
    (P.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) := by
  intro P CU LU
  have hAnn : 0 ≤ A_cmp := zero_le_one.trans hA
  have hPos := site.positive
  have hBetaPos : 0 < site.amplitude ^ par.β := Real.rpow_pos_of_pos hPos par.β
  have hInv : (1 : ℝ) / site.amplitude ^ par.β = site.amplitude ^ (-par.β) := by
    rw [one_div, Real.rpow_neg hPos.le]
  have hReachEq : Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)) =
      2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) := by
    rw [show (2 : ℝ) / site.amplitude ^ par.β = 2 * (1 / site.amplitude ^ par.β) by ring, hInv]
    ring
  have hSqLeRh : Real.sqrt (n : ℝ) ≤ (twoBandHarmCoeff n A_cmp : ℝ) := by
    have h1 := (twoBandRadiusLadder_spec n hA).2.2.2
    have h2 : 0 ≤ A_cmp * (8 * twoBandSuppCoeff1 n A_cmp + 8 * twoBandSuppCoeff2 n A_cmp) := by
      have := (twoBandSuppCoeff_ge_one n A_cmp).2.1
      have := (twoBandSuppCoeff_ge_one n A_cmp).2.2
      positivity
    linarith only [h1, h2]
  have hReachLe2Rh : Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)) ≤
      2 * ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) := by
    rw [hReachEq]
    have h1 := mul_le_mul_of_nonneg_right hSqLeRh
      (mul_nonneg coarse.property.le (Real.rpow_nonneg hPos.le _))
    have hL : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) =
        2 * (Real.sqrt (n : ℝ) * ((coarse : ℝ) * site.amplitude ^ (-par.β))) := by ring
    have hR : 2 * ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) =
        2 * ((twoBandHarmCoeff n A_cmp : ℝ) * ((coarse : ℝ) * site.amplitude ^ (-par.β))) := by ring
    linarith only [h1, hL, hR]
  have hHaloW : halo ≤ band0EnlargedHaloWidthFactor A_cmp * w₀ := by
    unfold band0EnlargedHaloWidthFactor
    have hcNN : 0 ≤ A_cmp * (2 * A_cmp * (A_cmp + 1) + 2) := by positivity
    calc
      halo ≤ 2 * ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) +
            A_cmp * ((2 * A_cmp * (A_cmp + 1) + 2) *
              ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β))) := by
          linarith only [hHaloLe, hReachLe2Rh]
      _ = (2 + A_cmp * (2 * A_cmp * (A_cmp + 1) + 2)) *
            ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) := by ring
      _ ≤ (2 + A_cmp * (2 * A_cmp * (A_cmp + 1) + 2)) * w₀ :=
          mul_le_mul_of_nonneg_left hRhLeW (by positivity)
  have hHaloRatio : halo / (step₀ : ℝ) ≤
      band0EnlargedHaloStepFactor n A_cmp * site.amplitude ^ (-(2 : ℝ) * par.β) := by
    have hNum : halo ≤ (coarse : ℝ) * (band0EnlargedHaloStepFactor n A_cmp * site.amplitude ^ (-par.β)) := by
      unfold band0EnlargedHaloStepFactor
      rw [hReachEq] at hHaloLe
      exact hHaloLe.trans_eq (by ring)
    have hDivEq : ((coarse : ℝ) * (band0EnlargedHaloStepFactor n A_cmp * site.amplitude ^ (-par.β))) /
        ((coarse : ℝ) * site.amplitude ^ par.β) =
        band0EnlargedHaloStepFactor n A_cmp * site.amplitude ^ (-(2 : ℝ) * par.β) := by
      have h2b : site.amplitude ^ (-par.β) / site.amplitude ^ par.β =
          site.amplitude ^ (-(2 : ℝ) * par.β) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hPos.le, ← Real.rpow_add hPos]; congr 1; ring
      rw [mul_div_mul_left _ _ coarse.property.ne', mul_div_assoc, h2b]
    rw [hStep₀]
    exact (div_le_div_of_nonneg_right hNum (mul_pos coarse.property hBetaPos).le).trans_eq hDivEq
  exact cluster_image_card_of_halo_ratio E₀ order stage par w₀ bumps widths sheets angles sheetBound
    step₀ atoms angleBound hCountEq coverU hSource centerU hCenter origin
    (band0EnlargedHaloWidthFactor A_cmp) (band0EnlargedHaloStepFactor n A_cmp) halo
    (band0EnlargedHaloWidthFactor_nonneg hAnn) (band0EnlargedHaloStepFactor_nonneg n hAnn)
    haloNN hHaloW hHaloRatio

/-- Band-1 enlarged halo cardinality bound (covers `G₂` Band-1 `P` & `R`). -/
theorem enlarged_band1_cluster_image_card_le
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {j₀ : S₀ ≃ₗ[ℝ] SymmetricSquare X} {g₁ : S₀ ≃L[ℝ] StrongDual ℝ S₀}
    {Hh : L → Type*}
    {laws : ∀ i, Hh i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bounds : ∀ i, Hh i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R₂ : ∀ x : M, OriginalSpatialSiteRoom (h := h_dim) site (owner x) j₀ g₁
      (laws (owner x)) (bounds (owner x)) r x}
    (E₀₂ : ReachedGaussianPartition R₂) (order stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (coarse d₁ step₁ : Pos)
    (hCoarse : (coarse : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage))
    (hFine : (d₁ : ℝ) = Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)))
    (hStep₁ : (step₁ : ℝ) = (d₁ : ℝ) * site.amplitude ^ par.β)
    (bumps : E₀₂.PhysicalBumps R₂ (coarse : ℝ)) (widths : ∀ x, E₀₂.width x ≤ 16 * (coarse : ℝ))
    (sheets angles : ℕ) (sheetBound : ∀ i : ↥E₀₂.labels, (R₂ i.val).packet.count ≤ sheets)
    (atoms : ∀ i : ↥E₀₂.labels, Fin (Fintype.card (E₀₂.chargedGridIndex R₂ i step₁)) →
      OriginalAngularAtoms (E₀₂.gaussian R₂ order i).law₀)
    (angleBound : ∀ i l, (atoms i l).count ≤ angles)
    {φ : Reg → M → ℝ} {tune : Reg → ℝ} {P_w : Weight}
    (hCountEq : P_w.weight.count = Fintype.card (Σ j : (Σ i : ↥E₀₂.labels,
      Fin (Fintype.card (E₀₂.chargedGridIndex R₂ i step₁))), Fin 1 × Fin (atoms j.1 j.2).count))
    (coverP : MixedPrimaryCover (site.withMaterialPhases φ tune) P_w)
    (hSource : ∀ a : Fin P_w.weight.count,
      let layout := Σ j : (Σ i : ↥E₀₂.labels, Fin (Fintype.card (E₀₂.chargedGridIndex R₂ i step₁))),
        Fin 1 × Fin (atoms j.1 j.2).count
      coverP.source a = owner ((Fintype.equivFin layout).symm (Fin.cast hCountEq a)).1.1.val)
    (centerP : Fin P_w.weight.count → X)
    (hCenter : ∀ a : Fin P_w.weight.count,
      let layout := Σ j : (Σ i : ↥E₀₂.labels, Fin (Fintype.card (E₀₂.chargedGridIndex R₂ i step₁))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let node := (Fintype.equivFin layout).symm (Fin.cast hCountEq a)
      let pick := (Fintype.equivFin (E₀₂.chargedGridIndex R₂ node.1.1 step₁)).symm node.1.2
      centerP a = physicalLatticeSite (step₁ : ℝ) pick.2.val)
    {A_cmp : ℝ} (hA : 1 ≤ A_cmp)
    (origin : L → X) :
    let halo := Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β)) +
      A_cmp * ((2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ))
    let PP := (Finset.univ.filter (fun b : Fin P_w.weight.count =>
      dist (centerP b) (origin (coverP.source b)) ≤ halo)).image coverP.primary
    let CP := band1EnlargedPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA) sheets angles
    let LP : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩
    (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) := by
  intro halo PP CP LP
  have hAnn : 0 ≤ A_cmp := zero_le_one.trans hA
  have hPos := site.positive
  have hBetaPos : 0 < site.amplitude ^ par.β := Real.rpow_pos_of_pos hPos par.β
  have hd₁Eq : (d₁ : ℝ) = (coarse : ℝ) * site.amplitude ^ par.β := by
    have hsq : Real.sqrt (site.amplitude ^ (2 * par.β)) = site.amplitude ^ par.β := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hPos.le]
      have h2 : 2 * par.β * (1 / 2 : ℝ) = par.β := by ring
      rw [h2]
    rw [hFine, hCoarse, Real.rpow_add hPos, Real.sqrt_mul (Real.rpow_nonneg hPos.le _), hsq]
  have hStep₁Eq : (step₁ : ℝ) = (coarse : ℝ) * site.amplitude ^ ((2 : ℝ) * par.β) := by
    have h2b : par.β + par.β = (2 : ℝ) * par.β := by ring
    rw [hStep₁, hd₁Eq, mul_assoc, ← Real.rpow_add hPos, h2b]
  have hHaloExact : halo = band1EnlargedHaloFactor n A_cmp * (coarse : ℝ) := by
    dsimp only [halo]
    unfold band1EnlargedHaloFactor
    rw [hd₁Eq]
    have hCancel : ((coarse : ℝ) * site.amplitude ^ par.β) * (2 / site.amplitude ^ par.β) =
        2 * (coarse : ℝ) := by
      rw [show ((coarse : ℝ) * site.amplitude ^ par.β) * (2 / site.amplitude ^ par.β) =
        (2 * (coarse : ℝ)) * (site.amplitude ^ par.β / site.amplitude ^ par.β) by ring,
        div_self hBetaPos.ne', mul_one]
    rw [hCancel]; ring
  have hHaloNN : 0 ≤ halo := by
    rw [hHaloExact]; exact mul_nonneg (band1EnlargedHaloFactor_nonneg n hAnn) coarse.property.le
  have hHaloRatio : halo / (step₁ : ℝ) ≤
      band1EnlargedHaloFactor n A_cmp * site.amplitude ^ (-(2 : ℝ) * par.β) := by
    rw [hHaloExact, hStep₁Eq]
    have hNeg : (site.amplitude ^ ((2 : ℝ) * par.β))⁻¹ = site.amplitude ^ (-(2 : ℝ) * par.β) := by
      rw [← Real.rpow_neg hPos.le]
      have h2n : -((2 : ℝ) * par.β) = -(2 : ℝ) * par.β := by ring
      rw [h2n]
    rw [mul_comm (band1EnlargedHaloFactor n A_cmp) (coarse : ℝ),
      mul_div_mul_left _ _ coarse.property.ne', div_eq_mul_inv, hNeg]
  exact cluster_image_card_of_halo_ratio E₀₂ order stage par (coarse : ℝ) bumps widths sheets angles
    sheetBound step₁ atoms angleBound hCountEq coverP hSource centerP hCenter origin
    (band1EnlargedHaloFactor n A_cmp) (band1EnlargedHaloFactor n A_cmp) halo
    (band1EnlargedHaloFactor_nonneg n hAnn) (band1EnlargedHaloFactor_nonneg n hAnn)
    hHaloNN hHaloExact.le hHaloRatio

/-- **Stage-0 (`G₀`) Enlarged `roomPaletteBound` Assembler**:
Direct one-call wrapper combining `enlarged_stage0_palette_subset_neighbors`,
`enlarged_band0_cluster_image_card_le`, and `roomPaletteBound_of_cluster_bound`. -/
theorem stage0_roomPaletteBound_enlarged
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {j₀ : S₀ ≃ₗ[ℝ] SymmetricSquare X} {g₁ : S₀ ≃L[ℝ] StrongDual ℝ S₀}
    {Hh : L → Type*}
    {laws : ∀ i, Hh i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bounds : ∀ i, Hh i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ x : M, OriginalSpatialSiteRoom (h := h_dim) site (owner x) j₀ g₁
      (laws (owner x)) (bounds (owner x)) r x}
    (E₀ : ReachedGaussianPartition R) (order stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (w₀ : ℝ) (bumps : E₀.PhysicalBumps R w₀) (widths : ∀ x, E₀.width x ≤ 16 * w₀)
    (sheets angles : ℕ) (sheetBound : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (coarse step₀ : Pos)
    (hStep₀ : (step₀ : ℝ) = (coarse : ℝ) * site.amplitude ^ par.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound : ∀ i l, (atoms i l).count ≤ angles)
    {φ : Reg → M → ℝ} {tune : Reg → ℝ} {U : Weight}
    (hCountEq : U.weight.count = Fintype.card (Σ j : (Σ i : ↥E₀.labels,
      Fin (Fintype.card (E₀.chargedGridIndex R i step₀))), Fin 1 × Fin (atoms j.1 j.2).count))
    (coverU : MixedPrimaryCover (site.withMaterialPhases φ tune) U)
    (coverXP : MixedPrimaryCover (site.withMaterialPhases φ tune) U)
    (hSource : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
        Fin 1 × Fin (atoms j.1 j.2).count
      coverU.source a = owner ((Fintype.equivFin layout).symm (Fin.cast hCountEq a)).1.1.val)
    (centerU : Fin U.weight.count → X)
    (hCenter : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let node := (Fintype.equivFin layout).symm (Fin.cast hCountEq a)
      let pick := (Fintype.equivFin (E₀.chargedGridIndex R node.1.1 step₀)).symm node.1.2
      centerU a = physicalLatticeSite (step₀ : ℝ) pick.2.val)
    (hbodyTargetU : ∀ a, coverU.body a ⊆ (site.chart (coverU.source a)).target)
    (hbodyWinU : ∀ a, (site.chart (coverU.source a)).symm '' coverU.body a ⊆ site.window (coverU.source a))
    (hbodyBallU : ∀ a, ∀ z ∈ coverU.body a,
      dist z (centerU a) ≤ Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)))
    {δ_cmp A_cmp : ℝ} (hA : 1 ≤ A_cmp)
    (hcmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o)
    (hδ0 : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp)
    (hRhLeW : (twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) ≤ w₀)
    (gridOrigin : L → X) (orig : Cut → L) (cellIdx : Cut → Fin n → ℤ)
    (G₀ : RegisteredGridSpectrum (site.withMaterialPhases φ tune) U U U 0 Cut)
    (hmask : ∀ c : Cut, (G₀.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
    (hpal : ∀ c : Cut, G₀.palette c = U.occupiedLetters (tsupport (G₀.partition c)))
    (hCU : band0EnlargedPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA) sheets angles ≤ coverXP.countRate)
    (hLU : ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩ ≤ coverXP.loss) :
    roomPaletteBound site φ tune G₀ coverXP := by
  have hPos := site.positive
  have hAnn : 0 ≤ A_cmp := zero_le_one.trans hA
  have hPowGe1 : (1 : ℝ) ≤ site.amplitude ^ (-par.β) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hPos site.small (neg_nonpos.mpr par.beta_pos.le)
  have hSqLeRh : Real.sqrt (n : ℝ) ≤ (twoBandHarmCoeff n A_cmp : ℝ) := by
    have h1 := (twoBandRadiusLadder_spec n hA).2.2.2
    have h2 : 0 ≤ A_cmp * (8 * twoBandSuppCoeff1 n A_cmp + 8 * twoBandSuppCoeff2 n A_cmp) := by
      have := (twoBandSuppCoeff_ge_one n A_cmp).2.1
      have := (twoBandSuppCoeff_ge_one n A_cmp).2.2
      positivity
    linarith only [h1, h2]
  let halo0 := Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)) +
    A_cmp * (2 * Real.sqrt (n : ℝ) * (coarse : ℝ))
  have hHalo0NN : 0 ≤ halo0 := by
    have hc : 0 < (coarse : ℝ) := coarse.property
    dsimp only [halo0]; positivity
  have hHalo0Le : halo0 ≤ Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)) +
      A_cmp * ((2 * A_cmp * (A_cmp + 1) + 2) *
        ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β))) := by
    have h1 : Real.sqrt (n : ℝ) * (coarse : ℝ) ≤
        (twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) := by
      calc
        Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ (twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) :=
          mul_le_mul_of_nonneg_right hSqLeRh coarse.property.le
        _ = ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ)) * 1 := (mul_one _).symm
        _ ≤ ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ)) * site.amplitude ^ (-par.β) :=
          mul_le_mul_of_nonneg_left hPowGe1 (mul_nonneg (NNReal.coe_nonneg _) coarse.property.le)
    have h2 : (2 : ℝ) ≤ 2 * A_cmp * (A_cmp + 1) + 2 := by nlinarith only [hA]
    have h3 : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ (2 * A_cmp * (A_cmp + 1) + 2) *
        ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) := by
      rw [mul_assoc (2 : ℝ)]
      exact mul_le_mul h2 h1 (mul_nonneg (Real.sqrt_nonneg _) coarse.property.le) (by nlinarith only [hA])
    dsimp only [halo0]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 hAnn)
  refine roomPaletteBound_of_cluster_bound site G₀ coverXP _ _ hCU hLU fun x => ?_
  let PU := (Finset.univ.filter (fun a : Fin U.weight.count =>
    dist (centerU a) (chartAnchorOrigin site x (coverU.source a)) ≤ halo0)).image coverU.primary
  refine ⟨PU, enlarged_band0_cluster_image_card_le E₀ order stage par w₀ bumps widths sheets angles
    sheetBound coarse step₀ hStep₀ atoms angleBound hCountEq coverU hSource centerU hCenter hA hRhLeW
    (chartAnchorOrigin site x) halo0 hHalo0NN hHalo0Le, ?_⟩
  intro c hx
  rw [hmask c] at hx
  rw [hpal c, hmask c]
  exact enlarged_stage0_palette_subset_neighbors site hA hcmp hcarry gridOrigin coarse hδ0
    coverU centerU hbodyTargetU hbodyWinU hbodyBallU hx

/-- **Stage-1 (`G₁`) Enlarged `roomPaletteBound` Assembler**:
Direct one-call wrapper combining `enlarged_stage1_palette_subset_neighbors`,
`enlarged_band0_cluster_image_card_le`, and `roomPaletteBound_of_cluster_bound`. -/
theorem stage1_roomPaletteBound_enlarged
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {j₀ : S₀ ≃ₗ[ℝ] SymmetricSquare X} {g₁ : S₀ ≃L[ℝ] StrongDual ℝ S₀}
    {Hh : L → Type*}
    {laws : ∀ i, Hh i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bounds : ∀ i, Hh i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ x : M, OriginalSpatialSiteRoom (h := h_dim) site (owner x) j₀ g₁
      (laws (owner x)) (bounds (owner x)) r x}
    (E₀ : ReachedGaussianPartition R) (order stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (w₀ : ℝ) (bumps : E₀.PhysicalBumps R w₀) (widths : ∀ x, E₀.width x ≤ 16 * w₀)
    (sheets angles : ℕ) (sheetBound : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (coarse step₀ : Pos)
    (hStep₀ : (step₀ : ℝ) = (coarse : ℝ) * site.amplitude ^ par.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound : ∀ i l, (atoms i l).count ≤ angles)
    {φ : Reg → M → ℝ} {tune : Reg → ℝ} {U Y : Weight}
    (hCountEq : U.weight.count = Fintype.card (Σ j : (Σ i : ↥E₀.labels,
      Fin (Fintype.card (E₀.chargedGridIndex R i step₀))), Fin 1 × Fin (atoms j.1 j.2).count))
    (coverU : MixedPrimaryCover (site.withMaterialPhases φ tune) U)
    (coverXP : MixedPrimaryCover (site.withMaterialPhases φ tune) U)
    (hSource : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
        Fin 1 × Fin (atoms j.1 j.2).count
      coverU.source a = owner ((Fintype.equivFin layout).symm (Fin.cast hCountEq a)).1.1.val)
    (centerU : Fin U.weight.count → X)
    (hCenter : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let node := (Fintype.equivFin layout).symm (Fin.cast hCountEq a)
      let pick := (Fintype.equivFin (E₀.chargedGridIndex R node.1.1 step₀)).symm node.1.2
      centerU a = physicalLatticeSite (step₀ : ℝ) pick.2.val)
    (hbodyTargetU : ∀ a, coverU.body a ⊆ (site.chart (coverU.source a)).target)
    (hbodyWinU : ∀ a, (site.chart (coverU.source a)).symm '' coverU.body a ⊆ site.window (coverU.source a))
    (hbodyBallU : ∀ a, ∀ z ∈ coverU.body a,
      dist z (centerU a) ≤ Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)))
    {δ_cmp A_cmp : ℝ} (hA : 1 ≤ A_cmp)
    (hcmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o)
    (hδ1 : (2 * A_cmp + 2) * ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) ≤ δ_cmp)
    (hRhLeW : (twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) ≤ w₀)
    (gridOrigin : L → X) (orig : Cut → L) (cellIdx : Cut → Fin n → ℤ)
    (hYcar :
      let room : Cut → Set M := fun c =>
        tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
      let win₀ : Cut → Set M := fun c =>
        { y : M | y ∈ (site.chart (orig c)).source ∧
          site.chart (orig c) y ∈ Metric.closedBall (nativeGridCenter (gridOrigin (orig c)) coarse (cellIdx c))
            ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) }
      Y.carriedByRooms win₀ (fun c => U.occupiedLetters (room c)))
    (G₁ : RegisteredGridSpectrum (site.withMaterialPhases φ tune) U Y U 1 Cut)
    (hmask : ∀ c : Cut, (G₁.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
    (hpal : ∀ c : Cut, G₁.palette c =
      U.occupiedLetters (tsupport (G₁.partition c)) ∪ Y.occupiedLetters (tsupport (G₁.partition c)))
    (hCU : band0EnlargedPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA) sheets angles ≤ coverXP.countRate)
    (hLU : ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩ ≤ coverXP.loss) :
    roomPaletteBound site φ tune G₁ coverXP := by
  have hPos := site.positive
  have hAnn : 0 ≤ A_cmp := zero_le_one.trans hA
  have hSqLeRh : Real.sqrt (n : ℝ) ≤ (twoBandHarmCoeff n A_cmp : ℝ) := by
    have h1 := (twoBandRadiusLadder_spec n hA).2.2.2
    have h2 : 0 ≤ A_cmp * (8 * twoBandSuppCoeff1 n A_cmp + 8 * twoBandSuppCoeff2 n A_cmp) := by
      have := (twoBandSuppCoeff_ge_one n A_cmp).2.1
      have := (twoBandSuppCoeff_ge_one n A_cmp).2.2
      positivity
    linarith only [h1, h2]
  let R_eff := (twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)
  let halo1 := Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)) +
    A_cmp * ((2 * A_cmp + 2) * R_eff)
  have hR_effNN : 0 ≤ R_eff :=
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) coarse.property.le) (Real.rpow_nonneg hPos.le _)
  have hHalo1NN : 0 ≤ halo1 := by
    have hc : 0 < (coarse : ℝ) := coarse.property
    dsimp only [halo1]; positivity
  have hHalo1Le : halo1 ≤ Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)) +
      A_cmp * ((2 * A_cmp * (A_cmp + 1) + 2) * R_eff) := by
    have hc : 2 * A_cmp + 2 ≤ 2 * A_cmp * (A_cmp + 1) + 2 := by nlinarith only [hA]
    dsimp only [halo1]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hR_effNN) hAnn)
  refine roomPaletteBound_of_cluster_bound site G₁ coverXP _ _ hCU hLU fun x => ?_
  let PU := (Finset.univ.filter (fun a : Fin U.weight.count =>
    dist (centerU a) (chartAnchorOrigin site x (coverU.source a)) ≤ halo1)).image coverU.primary
  refine ⟨PU, enlarged_band0_cluster_image_card_le E₀ order stage par w₀ bumps widths sheets angles
    sheetBound coarse step₀ hStep₀ atoms angleBound hCountEq coverU hSource centerU hCenter hA hRhLeW
    (chartAnchorOrigin site x) halo1 hHalo1NN hHalo1Le, ?_⟩
  intro c hx
  rw [hmask c] at hx
  rw [hpal c, hmask c]
  exact enlarged_stage1_palette_subset_neighbors site hA hcmp hcarry gridOrigin coarse orig cellIdx
    (twoBandHarmCoeff n A_cmp : ℝ) par.β hSqLeRh par.beta_pos.le hδ1
    coverU centerU hbodyTargetU hbodyWinU hbodyBallU hYcar c hx

/-- **Stage-2 (`G₂`) Enlarged Two-Band `roomPaletteBound` Assembler**:
Direct one-call wrapper combining `enlarged_stage2_palette_subset_neighbors`,
`enlarged_band0_cluster_image_card_le`, `enlarged_band1_cluster_image_card_le`, and
`roomPaletteBound_of_union`. -/
theorem stage2_roomPaletteBound_enlarged
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    {site : MixedPhysicalSite Reg L n M} {owner₀ owner₁ : M → L}
    {j₀ : S₀ ≃ₗ[ℝ] SymmetricSquare X} {g₁ : S₀ ≃L[ℝ] StrongDual ℝ S₀}
    {Hh₀ Hh₁ : L → Type*}
    {laws₀ : ∀ i, Hh₀ i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bounds₀ : ∀ i, Hh₀ i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)}
    {laws₁ : ∀ i, Hh₁ i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bounds₁ : ∀ i, Hh₁ i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)}
    {r₀ r₁ : ℝ}
    {R₀ : ∀ x : M, OriginalSpatialSiteRoom (h := h_dim) site (owner₀ x) j₀ g₁
      (laws₀ (owner₀ x)) (bounds₀ (owner₀ x)) r₀ x}
    {R₁ : ∀ x : M, OriginalSpatialSiteRoom (h := h_dim) site (owner₁ x) j₀ g₁
      (laws₁ (owner₁ x)) (bounds₁ (owner₁ x)) r₁ x}
    (E₀ : ReachedGaussianPartition R₀) (E₁ : ReachedGaussianPartition R₁)
    (order₀ order₁ stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (w₀ : ℝ) (bumps₀ : E₀.PhysicalBumps R₀ w₀) (widths₀ : ∀ x, E₀.width x ≤ 16 * w₀)
    (sheets₀ angles₀ : ℕ) (sheetBound₀ : ∀ i : ↥E₀.labels, (R₀ i.val).packet.count ≤ sheets₀)
    (coarse d₁ step₀ step₁ : Pos)
    (hCoarse : (coarse : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage))
    (hFine : (d₁ : ℝ) = Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)))
    (hStep₀ : (step₀ : ℝ) = (coarse : ℝ) * site.amplitude ^ par.β)
    (hStep₁ : (step₁ : ℝ) = (d₁ : ℝ) * site.amplitude ^ par.β)
    (bumps₁ : E₁.PhysicalBumps R₁ (coarse : ℝ)) (widths₁ : ∀ x, E₁.width x ≤ 16 * (coarse : ℝ))
    (sheets₁ angles₁ : ℕ) (sheetBound₁ : ∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ sheets₁)
    (atoms₀ : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀)) →
      OriginalAngularAtoms (E₀.gaussian R₀ order₀ i).law₀)
    (angleBound₀ : ∀ i l, (atoms₀ i l).count ≤ angles₀)
    (atoms₁ : ∀ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁)) →
      OriginalAngularAtoms (E₁.gaussian R₁ order₁ i).law₀)
    (angleBound₁ : ∀ i l, (atoms₁ i l).count ≤ angles₁)
    {φ : Reg → M → ℝ} {tune : Reg → ℝ} {U Y P Z R_w : Weight}
    (hCountEqU : U.weight.count = Fintype.card (Σ j : (Σ i : ↥E₀.labels,
      Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))), Fin 1 × Fin (atoms₀ j.1 j.2).count))
    (hCountEqP : P.weight.count = Fintype.card (Σ j : (Σ i : ↥E₁.labels,
      Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))), Fin 1 × Fin (atoms₁ j.1 j.2).count))
    (coverU : MixedPrimaryCover (site.withMaterialPhases φ tune) U)
    (coverP : MixedPrimaryCover (site.withMaterialPhases φ tune) P)
    (coverXP : MixedPrimaryCover (site.withMaterialPhases φ tune) U)
    (hSourceU : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))),
        Fin 1 × Fin (atoms₀ j.1 j.2).count
      coverU.source a = owner₀ ((Fintype.equivFin layout).symm (Fin.cast hCountEqU a)).1.1.val)
    (centerU : Fin U.weight.count → X)
    (hCenterU : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))),
        Fin 1 × Fin (atoms₀ j.1 j.2).count
      let node := (Fintype.equivFin layout).symm (Fin.cast hCountEqU a)
      let pick := (Fintype.equivFin (E₀.chargedGridIndex R₀ node.1.1 step₀)).symm node.1.2
      centerU a = physicalLatticeSite (step₀ : ℝ) pick.2.val)
    (hbodyTargetU : ∀ a, coverU.body a ⊆ (site.chart (coverU.source a)).target)
    (hbodyWinU : ∀ a, (site.chart (coverU.source a)).symm '' coverU.body a ⊆ site.window (coverU.source a))
    (hbodyBallU : ∀ a, ∀ z ∈ coverU.body a,
      dist z (centerU a) ≤ Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)))
    (hSourceP : ∀ b : Fin P.weight.count,
      let layout := Σ j : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))),
        Fin 1 × Fin (atoms₁ j.1 j.2).count
      coverP.source b = owner₁ ((Fintype.equivFin layout).symm (Fin.cast hCountEqP b)).1.1.val)
    (centerP : Fin P.weight.count → X)
    (hCenterP : ∀ b : Fin P.weight.count,
      let layout := Σ j : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))),
        Fin 1 × Fin (atoms₁ j.1 j.2).count
      let node := (Fintype.equivFin layout).symm (Fin.cast hCountEqP b)
      let pick := (Fintype.equivFin (E₁.chargedGridIndex R₁ node.1.1 step₁)).symm node.1.2
      centerP b = physicalLatticeSite (step₁ : ℝ) pick.2.val)
    (hbodyTargetP : ∀ b, coverP.body b ⊆ (site.chart (coverP.source b)).target)
    (hbodyWinP : ∀ b, (site.chart (coverP.source b)).symm '' coverP.body b ⊆ site.window (coverP.source b))
    (hbodyBallP : ∀ b, ∀ z ∈ coverP.body b,
      dist z (centerP b) ≤ Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β)))
    {δ_cmp A_cmp : ℝ} (hA : 1 ≤ A_cmp)
    (hcmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o)
    (hδ2 : (2 * A_cmp * (A_cmp + 1) + 2) *
      ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) ≤ δ_cmp)
    (hRhLeW : (twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) ≤ w₀)
    (gridOrigin : L → X) (orig : Cut → L) (cellIdx : Cut → Fin n → ℤ)
    (hYcar :
      let room : Cut → Set M := fun c =>
        tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
      let win₀ : Cut → Set M := fun c =>
        { y : M | y ∈ (site.chart (orig c)).source ∧
          site.chart (orig c) y ∈ Metric.closedBall (nativeGridCenter (gridOrigin (orig c)) coarse (cellIdx c))
            ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) }
      Y.carriedByRooms win₀ (fun c => U.occupiedLetters (room c)))
    (hZcar :
      let room : Cut → Set M := fun c =>
        tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
      let win₀ : Cut → Set M := fun c =>
        { y : M | y ∈ (site.chart (orig c)).source ∧
          site.chart (orig c) y ∈ Metric.closedBall (nativeGridCenter (gridOrigin (orig c)) coarse (cellIdx c))
            ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) }
      Z.carriedByRooms win₀ (fun c => U.occupiedLetters (room c) ∪ Y.occupiedLetters (room c)))
    (hRcar :
      let live := site.withMaterialPhases φ tune
      let room : Cut → Set M := fun c =>
        tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
      R_w.carriedByRooms room (fun c =>
        fourierCellPrimaryPalette live U coverU (orig c) (nativeGridPaletteWindow live gridOrigin coarse (orig c) (cellIdx c)) ∪
        fourierCellPrimaryPalette live P coverP (orig c) (nativeGridPaletteWindow live gridOrigin coarse (orig c) (cellIdx c))))
    (G₂ : RegisteredGridSpectrum (site.withMaterialPhases φ tune) U (appendMixedWeight Y P) (appendMixedWeight Z R_w) 2 Cut)
    (hmask : ∀ c : Cut, (G₂.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
    (hpal : ∀ c : Cut, G₂.palette c =
      occupiedFeedbackPalette U (appendMixedWeight Y P) (appendMixedWeight Z R_w) 2 (tsupport (G₂.partition c)))
    (hCsum : band0EnlargedPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA) sheets₀ angles₀ +
      band1EnlargedPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA) sheets₁ angles₁ ≤ coverXP.countRate)
    (hLU : ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩ ≤ coverXP.loss) :
    roomPaletteBound site φ tune G₂ coverXP := by
  have hPos := site.positive
  have hAnn : 0 ≤ A_cmp := zero_le_one.trans hA
  have hSqLeRh : Real.sqrt (n : ℝ) ≤ (twoBandHarmCoeff n A_cmp : ℝ) := by
    have h1 := (twoBandRadiusLadder_spec n hA).2.2.2
    have h2 : 0 ≤ A_cmp * (8 * twoBandSuppCoeff1 n A_cmp + 8 * twoBandSuppCoeff2 n A_cmp) := by
      have := (twoBandSuppCoeff_ge_one n A_cmp).2.1
      have := (twoBandSuppCoeff_ge_one n A_cmp).2.2
      positivity
    linarith only [h1, h2]
  let R_eff := (twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)
  let haloU := Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)) +
    A_cmp * ((2 * A_cmp * (A_cmp + 1) + 2) * R_eff)
  let haloP := Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β)) +
    A_cmp * ((2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ))
  have hHaloUNN : 0 ≤ haloU := by
    have hc : 0 < (coarse : ℝ) := coarse.property
    have h1 : 0 ≤ R_eff := mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) coarse.property.le) (Real.rpow_nonneg hPos.le _)
    dsimp only [haloU]; positivity
  refine roomPaletteBound_of_union G₂ coverXP _ _ _ _ hCsum hLU hLU fun x => ?_
  let PU := (Finset.univ.filter (fun a : Fin U.weight.count =>
    dist (centerU a) (chartAnchorOrigin site x (coverU.source a)) ≤ haloU)).image coverU.primary
  let PP := (Finset.univ.filter (fun b : Fin P.weight.count =>
    dist (centerP b) (chartAnchorOrigin site x (coverP.source b)) ≤ haloP)).image coverP.primary
  refine ⟨PU, PP,
    enlarged_band0_cluster_image_card_le E₀ order₀ stage par w₀ bumps₀ widths₀ sheets₀ angles₀
      sheetBound₀ coarse step₀ hStep₀ atoms₀ angleBound₀ hCountEqU coverU hSourceU centerU hCenterU hA hRhLeW
      (chartAnchorOrigin site x) haloU hHaloUNN le_rfl,
    enlarged_band1_cluster_image_card_le E₁ order₁ stage par coarse d₁ step₁ hCoarse hFine hStep₁
      bumps₁ widths₁ sheets₁ angles₁ sheetBound₁ atoms₁ angleBound₁ hCountEqP coverP hSourceP centerP hCenterP
      hA (chartAnchorOrigin site x), ?_⟩
  intro c hx
  rw [hmask c] at hx
  rw [hpal c, hmask c]
  exact enlarged_stage2_palette_subset_neighbors site hA hcmp hcarry gridOrigin coarse orig cellIdx
    (twoBandHarmCoeff n A_cmp : ℝ) par.β hSqLeRh par.beta_pos.le hδ2
    coverU coverP centerU hbodyTargetU hbodyWinU hbodyBallU centerP hbodyTargetP hbodyWinP hbodyBallP
    hYcar hZcar hRcar c hx

end EnlargedPaletteBounds

#print axioms band0EnlargedHaloWidthFactor_nonneg
#print axioms band0EnlargedHaloStepFactor_nonneg
#print axioms band1EnlargedHaloFactor_nonneg
#print axioms enlarged_band0_cluster_image_card_le
#print axioms enlarged_band1_cluster_image_card_le
#print axioms stage0_roomPaletteBound_enlarged
#print axioms stage1_roomPaletteBound_enlarged
#print axioms stage2_roomPaletteBound_enlarged

end CriticalEmbedding.Feedback.Neon2MainPaletteAdapter
