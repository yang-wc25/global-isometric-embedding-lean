import CriticalEmbedding.Feedback.Neon2MainRimAffineRegisters
import CriticalEmbedding.Feedback.Neon2MainPaletteAdapter

/-!
# Injective-Subset Transport Occupancy Bounds (`Neon2MainTwoBandCarrierGlueOcc`)

Fast, self-contained occupancy slice factored out of `Neon2MainTwoBandCarrierGlueCore`:
- `transportOccCountCoeff`
- `transport_idx_filter_card_of_halo_ratio`
- `transport_pointwise_occ_bound`
Re-exports `Neon2MainRimAffineRegisters` (`idxClamp`, `rimAffineOfMat*`), directly unlocking
`Neon2MainBandBridge`!
-/

noncomputable section

set_option autoImplicit false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric Manifold IsManifold Bundle MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue

open CriticalEmbedding.Phase1
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2KeySupportGeometry
open CriticalEmbedding.Feedback.Neon2TwoBandPaletteAssembly
open CriticalEmbedding.Feedback.Neon2TwoBandMarginPalette
open CriticalEmbedding.Feedback.Neon2MainStageGlue
open CriticalEmbedding.Feedback.Neon2MainPaletteAdapter

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

section TransportOcc

universe uM uL

variable {n h_dim : ℕ} {M : Type uM} {L : Type uL}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L]
  {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- Pure Stage-A pointwise occupancy count coefficient for `solve_singleBand_transport_primary_and_mean`. -/
def transportOccCountCoeff (M : Type uM) (L : Type uL)
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    (sheets slots : ℕ) : ℝ≥0 :=
  ⟨((materialClusterRoomPriceAt (n := n) M L 1 * sheets * slots : ℕ) : ℝ) *
      (4 * Real.sqrt (n : ℝ) + 5) ^ n,
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) n)⟩

private lemma card_filter_le_of_inj_le {α β : Type*} [Fintype α] [Fintype β]
    {p : α → Prop} {q : β → Prop} [DecidablePred p] [DecidablePred q]
    {B : ℝ} (hB : ((Finset.univ.filter q).card : ℝ) ≤ B)
    (f : α → β) (hf : Injective f) (hpq : ∀ a, p a → q (f a)) :
    ((Finset.univ.filter p).card : ℝ) ≤ B :=
  (Nat.cast_le.mpr (Finset.card_le_card_of_injOn f
    (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq a (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h => hf h))).trans hB

/-- Injective-subset generalization of `cluster_image_card_of_halo_ratio`: works for ANY finite
index type `Idx` embedding injectively into `E₀`'s full `originalSiteLatticeWeight` layout while
preserving `(owner, latticeSite)`. -/
theorem transport_idx_filter_card_of_halo_ratio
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
    {Idx : Type*} [Fintype Idx]
    (srcOf : Idx → L) (ctrOf : Idx → X)
    (φ : Idx → Fin (Fintype.card (Σ j : (Σ i : ↥E₀.labels,
      Fin (Fintype.card (E₀.chargedGridIndex R i step))), Fin 1 × Fin (atoms j.1 j.2).count)))
    (hInj : Injective φ)
    (hSrc : ∀ a : Idx,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
        Fin 1 × Fin (atoms j.1 j.2).count
      srcOf a = owner ((Fintype.equivFin layout).symm (φ a)).1.1.val)
    (hCtr : ∀ a : Idx,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let node := (Fintype.equivFin layout).symm (φ a)
      let pick := (Fintype.equivFin (E₀.chargedGridIndex R node.1.1 step)).symm node.1.2
      ctrOf a = physicalLatticeSite (step : ℝ) pick.2.val)
    (origin : L → X) (R_rad C_ratio halo : ℝ)
    (hR : 0 ≤ R_rad) (hC : 0 ≤ C_ratio) (haloNN : 0 ≤ halo)
    (haloSmall : halo ≤ R_rad * w)
    (haloRatio : halo / (step : ℝ) ≤ C_ratio * site.amplitude ^ (-(2 : ℝ) * par.β)) :
    let S := Finset.univ.filter (fun a : Idx => dist (ctrOf a) (origin (srcOf a)) ≤ halo)
    let LU : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩
    (S.card : ℝ) ≤
      (((materialClusterRoomPriceAt (n := n) M L R_rad * sheets * angles : ℕ) : ℝ) *
        (2 * C_ratio + 5) ^ n) * site.amplitude ^ (-(LU : ℝ)) := by
  intro S LU
  have hCnt := twoBand_enlarged_cluster_grid_count E₀ order w bumps widths sheets angles sheetBound
    step atoms angleBound origin R_rad halo hR haloNN haloSmall
  have hPowGe1 : (1 : ℝ) ≤ site.amplitude ^ (-(2 : ℝ) * par.β) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge site.positive site.small
      (show -(2 : ℝ) * par.β ≤ 0 by linarith only [par.beta_pos])
  have hBaseLe : 2 * (halo / (step : ℝ)) + 5 ≤ (2 * C_ratio + 5) * site.amplitude ^ (-(2 : ℝ) * par.β) := by
    nlinarith only [haloRatio, hPowGe1]
  have hPowLe : (2 * (halo / (step : ℝ)) + 5) ^ n ≤
      (2 * C_ratio + 5) ^ n * site.amplitude ^ (-(LU : ℝ)) := by
    have hNonneg : 0 ≤ 2 * (halo / (step : ℝ)) + 5 :=
      add_nonneg (mul_nonneg zero_le_two (div_nonneg haloNN step.property.le)) (by norm_num)
    have h1 : (2 * (halo / (step : ℝ)) + 5) ^ n ≤
        ((2 * C_ratio + 5) * site.amplitude ^ (-(2 : ℝ) * par.β)) ^ n :=
      pow_le_pow_left₀ hNonneg hBaseLe n
    rw [mul_pow, ← Real.rpow_mul_natCast site.positive.le] at h1
    have hExp : (-(2 : ℝ) * par.β) * (n : ℝ) = -(LU : ℝ) := by
      dsimp only [LU]
      change (-(2 : ℝ) * par.β) * (n : ℝ) = -(((n : ℝ) * 2) * par.β)
      ring
    rwa [hExp] at h1
  have hTail : ((materialClusterRoomPriceAt (n := n) M L R_rad * sheets * angles : ℕ) : ℝ) *
      (2 * (halo / (step : ℝ)) + 5) ^ n ≤
      (((materialClusterRoomPriceAt (n := n) M L R_rad * sheets * angles : ℕ) : ℝ) *
        (2 * C_ratio + 5) ^ n) * site.amplitude ^ (-(LU : ℝ)) :=
    (mul_le_mul_of_nonneg_left hPowLe (Nat.cast_nonneg _)).trans_eq (by ring)
  exact card_filter_le_of_inj_le (hCnt.trans hTail) φ hInj fun a ha =>
    Eq.mp (congrArg (· ≤ halo) (congrArg₂ dist (hCtr a) (congrArg origin (hSrc a)))) ha

/-- Discharges `hOcc` of `solve_singleBand_transport_primary_and_mean` for ANY band whose mode
bodies lie in `closedBall (ctrOf idx) reach` with `reach ≤ 2 * √n * d * h^(-par.β)` and `reach ≤ w`! -/
theorem transport_pointwise_occ_bound
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {j₀ : S₀ ≃ₗ[ℝ] SymmetricSquare X} {g₁ : S₀ ≃L[ℝ] StrongDual ℝ S₀}
    {Hh : L → Type*}
    {laws : ∀ i, Hh i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bounds : ∀ i, Hh i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R : ∀ x : M, OriginalSpatialSiteRoom (h := h_dim) site (owner x) j₀ g₁
      (laws (owner x)) (bounds (owner x)) r x}
    (E₀ : ReachedGaussianPartition R) (order stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (w : ℝ) (bumps : E₀.PhysicalBumps R w) (widths : ∀ x, E₀.width x ≤ 16 * w)
    (sheets slots : ℕ) (sheetBound : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (d step : Pos) (hStep : (step : ℝ) = (d : ℝ) * site.amplitude ^ par.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound : ∀ i l, (atoms i l).count ≤ slots)
    {Idx : Type*} [Fintype Idx]
    (srcOf : Idx → L) (ctrOf : Idx → X) (bodyOf : Idx → Set X)
    (hBodyTgt : ∀ a, bodyOf a ⊆ (site.chart (srcOf a)).target)
    {reach : ℝ} (hReach0 : 0 ≤ reach) (hReachW : reach ≤ w)
    (hReachBd : reach ≤ 2 * Real.sqrt (n : ℝ) * (d : ℝ) * site.amplitude ^ (-par.β))
    (hBodyBall : ∀ a, bodyOf a ⊆ closedBall (ctrOf a) reach)
    (φ : Idx → Fin (Fintype.card (Σ j : (Σ i : ↥E₀.labels,
      Fin (Fintype.card (E₀.chargedGridIndex R i step))), Fin 1 × Fin (atoms j.1 j.2).count)))
    (hInj : Injective φ)
    (hSrc : ∀ a : Idx,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
        Fin 1 × Fin (atoms j.1 j.2).count
      srcOf a = owner ((Fintype.equivFin layout).symm (φ a)).1.1.val)
    (hCtr : ∀ a : Idx,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let node := (Fintype.equivFin layout).symm (φ a)
      let pick := (Fintype.equivFin (E₀.chargedGridIndex R node.1.1 step)).symm node.1.2
      ctrOf a = physicalLatticeSite (step : ℝ) pick.2.val)
    (b : L) (z : X) :
    let occ := Finset.univ.filter (fun a : Idx =>
      (site.chart b).symm z ∈ (site.chart (srcOf a)).symm '' bodyOf a)
    (occ.card : ℝ) ≤ (transportOccCountCoeff (n := n) M L sheets slots : ℝ) *
      site.amplitude ^ (-(2 * (n : ℝ) * par.β)) := by
  intro occ
  let y : M := (site.chart b).symm z
  let orig : L → X := chartAnchorOrigin site y
  have hSub : occ ⊆ Finset.univ.filter (fun a : Idx => dist (ctrOf a) (orig (srcOf a)) ≤ reach) := by
    intro a ha
    obtain ⟨u, hu, hyEq⟩ := (Finset.mem_filter.mp ha).2
    have huT : u ∈ (site.chart (srcOf a)).target := hBodyTgt a hu
    have hySrc : y ∈ (site.chart (srcOf a)).source := by
      change (site.chart b).symm z ∈ (site.chart (srcOf a)).source
      rw [← hyEq]
      exact (site.chart (srcOf a)).map_target huT
    have hOrigEq : orig (srcOf a) = u := by
      simp only [orig, chartAnchorOrigin, hySrc, ↓reduceIte]
      change (site.chart (srcOf a)) ((site.chart b).symm z) = u
      rw [← hyEq, (site.chart (srcOf a)).right_inv huT]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
    rw [hOrigEq, dist_comm]
    exact mem_closedBall.mp (hBodyBall a hu)
  have hRatio : reach / (step : ℝ) ≤ (2 * Real.sqrt (n : ℝ)) * site.amplitude ^ (-(2 : ℝ) * par.β) := by
    rw [hStep]
    have hBetaPos : 0 < site.amplitude ^ par.β := Real.rpow_pos_of_pos site.positive par.β
    have hStepPos : 0 < (d : ℝ) * site.amplitude ^ par.β := mul_pos d.property hBetaPos
    rw [div_le_iff₀ hStepPos]
    have hPowEq : site.amplitude ^ (-(2 : ℝ) * par.β) * site.amplitude ^ par.β = site.amplitude ^ (-par.β) := by
      rw [← Real.rpow_add site.positive]; congr 1; ring
    calc
      reach ≤ 2 * Real.sqrt (n : ℝ) * (d : ℝ) * site.amplitude ^ (-par.β) := hReachBd
      _ = 2 * Real.sqrt (n : ℝ) * site.amplitude ^ (-(2 : ℝ) * par.β) * ((d : ℝ) * site.amplitude ^ par.β) := by
          rw [← hPowEq]; ring
  have hMain := transport_idx_filter_card_of_halo_ratio E₀ order stage par w bumps widths sheets slots
    sheetBound step atoms angleBound srcOf ctrOf φ hInj hSrc hCtr orig 1 (2 * Real.sqrt (n : ℝ))
    reach zero_le_one (by positivity) hReach0 (by simpa only [one_mul] using hReachW) hRatio
  dsimp only at hMain
  have hExpEq : -((((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩ : ℝ≥0) : ℝ) = -(2 * (n : ℝ) * par.β) := by
    change -(((n : ℝ) * 2) * par.β) = -(2 * (n : ℝ) * par.β)
    ring
  have hCoeffEq : (((materialClusterRoomPriceAt (n := n) M L 1 * sheets * slots : ℕ) : ℝ) *
      (2 * (2 * Real.sqrt (n : ℝ)) + 5) ^ n) = (transportOccCountCoeff (n := n) M L sheets slots : ℝ) := by
    dsimp only [transportOccCountCoeff]; congr 2; ring
  rw [hExpEq, hCoeffEq] at hMain
  exact (Nat.cast_le.mpr (Finset.card_le_card hSub)).trans hMain

end TransportOcc

end CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue
