import CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
import CriticalEmbedding.Feedback.Neon2MainPaletteAdapter
import CriticalEmbedding.Feedback.Neon2PhaseAndCarrierGlue
import CriticalEmbedding.Feedback.Neon2LeftRightPhases

/-!
# Two-Band Transport Palette, Occupancy & `rim.affine` Carrier Glue (`Neon2MainTwoBandCarrierGlue`)

Layer 3B connecting Layer 3A (`Neon2MainRoomGuardOverlap`), `Neon2MainPaletteAdapter`,
`Neon2PhaseAndCarrierGlue`, `Neon2MainSlotConditioningTrace`, and W2's
`Neon2TwoPartitionSubBallBridge` directly to our transport primaries `(U_tr, P_tr)`:

1. **Section 1 — Injective-Subset Transport Occupancy & Enlarged Palette Bounds**:
   - `transportOccCountCoeff` & `transport_pointwise_occ_bound`: discharges `hOcc` in
     `solve_singleBand_transport_primary_and_mean` for BOTH Band 0 and Band 1 using
     `twoBand_enlarged_cluster_grid_count` at `R_rad = 1`.
   - `transport_band0_cluster_image_card_le`, `transport_band1_cluster_image_card_le`:
     generalizes `Neon2MainPaletteAdapter` from exact `hCountEq` to any injective embedding
     `φ : Fin W.weight.count → Fin (Fintype.card layout)` (since `sites_guard i ⊆ sites_width i`).
   - `transport_stage0_roomPaletteBound`, `transport_stage1_roomPaletteBound`,
     `transport_stage2_roomPaletteBound`, and `transport_nativeGridPalette_card_le`:
     discharges ALL `roomPaletteBound` and `PU`/`PP` palette obligations of
     `Neon2AttenuatedDrivenClosure.physicalQuarticPacketSolve_of_twoBand_attenuated_driven`!
2. **Section 2 — Totalized `rim.affine` Two-Band Phase/Wave & Key Metadata Registers**:
   - `idxClamp`, `rimAffineOfMat`, `rimAffineOfMat_eqOn_window`, `rimAffineOfMat_germ_eq_affine`:
     totalized `Reg = ℕ ⊕ ℕ` registers agreeing with `mergeLeftRightPhases`, `mergeLeftRightWaves`,
     and `mergeLeftRightKeys`, discharging `hPhaseWave` of `solve_singleBand_transport_primary_and_mean`
     and `hPhaseEq` of `keySlotConditioningWitness_of_radialRoom` identically!
3. **Section 3 — Local-Germ Carrier Transport onto `rim.affine` for Transport Primaries**:
   - `transport_twoBand_carriers_on_rim_affine`: combines `twoPartition_enlarged_support_membership`,
     `rimAffineOfMat_germ_eq_affine`, `materialGridCarrierSource_congr_germ`,
     `fourierCellPrimaryPalette_subset_of_body_subset`, and `twoPartition_carrier_transfer_to_subpalettes`
     to deliver BOTH Band-0 coarse (`e`, on `live_L`) AND two-band uniform fine (`e + 2 * β`, on
     `live_both`) `MaterialGridCarrierSource` for `(U_tr, P_tr)` on any enlarged window!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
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
open CriticalEmbedding.Feedback.Neon2LeftRightPhases
open CriticalEmbedding.Feedback.Neon2TwoBandPaletteAssembly
open CriticalEmbedding.Feedback.Neon2TwoBandMarginPalette
open CriticalEmbedding.Feedback.Neon2MainStageGlue
open CriticalEmbedding.Feedback.Neon2MainPaletteAdapter
open CriticalEmbedding.Feedback.Neon2PhaseAndCarrierGlue
open CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Injective-Subset Transport Occupancy & Enlarged Palette Bounds -/

section TransportPaletteAndOcc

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
  classical
  intro S LU
  let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
    Fin 1 × Fin (atoms j.1 j.2).count
  let enum : Fin (Fintype.card layout) ≃ layout := (Fintype.equivFin layout).symm
  let room := fun a : Fin (Fintype.card layout) => (enum a).1.1
  let pick := fun a : Fin (Fintype.card layout) =>
    (Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
  let ctr := fun a : Fin (Fintype.card layout) => physicalLatticeSite (step : ℝ) (pick a).2.val
  let S_lat := Finset.univ.filter (fun a : Fin (Fintype.card layout) =>
    dist (ctr a) (origin (owner (room a).val)) ≤ halo)
  have hCardLe : S.card ≤ S_lat.card := by
    refine Finset.card_le_card_of_injOn φ ?_ (fun a _ b _ h => hInj h)
    intro a ha
    have hda : dist (ctrOf a) (origin (srcOf a)) ≤ halo := (Finset.mem_filter.mp ha).2
    rw [hCtr a, hSrc a] at hda
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hda⟩
  have hCnt := twoBand_enlarged_cluster_grid_count E₀ order w bumps widths sheets angles sheetBound
    step atoms angleBound origin R_rad halo hR haloNN haloSmall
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
    (S.card : ℝ) ≤ (S_lat.card : ℝ) := by exact_mod_cast hCardLe
    _ ≤ ((materialClusterRoomPriceAt (n := n) M L R_rad * sheets * angles : ℕ) : ℝ) *
          (2 * (halo / (step : ℝ)) + 5) ^ n := hCnt
    _ ≤ ((materialClusterRoomPriceAt (n := n) M L R_rad * sheets * angles : ℕ) : ℝ) *
          ((2 * C_ratio + 5) ^ n * site.amplitude ^ (-(LU : ℝ))) :=
        mul_le_mul_of_nonneg_left hPowLe (Nat.cast_nonneg _)
    _ = (((materialClusterRoomPriceAt (n := n) M L R_rad * sheets * angles : ℕ) : ℝ) *
          (2 * C_ratio + 5) ^ n) * site.amplitude ^ (-(LU : ℝ)) := by ring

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
  classical
  intro occ
  let y : M := (site.chart b).symm z
  let orig : L → X := chartAnchorOrigin site y
  have hSub : occ ⊆ Finset.univ.filter (fun a : Idx => dist (ctrOf a) (orig (srcOf a)) ≤ reach) := by
    intro a ha
    obtain ⟨u, hu, hyEq⟩ := (Finset.mem_filter.mp ha).2
    have huT : u ∈ (site.chart (srcOf a)).target := hBodyTgt a hu
    have hySrc : y ∈ (site.chart (srcOf a)).source := hyEq ▸ (site.chart (srcOf a)).map_target huT
    have hOrigEq : orig (srcOf a) = u := by
      dsimp only [orig, chartAnchorOrigin]
      rw [if_pos hySrc, ← hyEq, (site.chart (srcOf a)).right_inv huT]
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
  have hExpEq : -((((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩ : ℝ≥0) : ℝ) = -(2 * (n : ℝ) * par.β) := by
    push_cast; ring
  have hCoeffEq : (((materialClusterRoomPriceAt (n := n) M L 1 * sheets * slots : ℕ) : ℝ) *
      (2 * (2 * Real.sqrt (n : ℝ)) + 5) ^ n) = (transportOccCountCoeff (n := n) M L sheets slots : ℝ) := by
    dsimp only [transportOccCountCoeff]; congr 2; ring
  rw [hExpEq, hCoeffEq] at hMain
  exact (Nat.cast_le.mpr (Finset.card_le_card hSub)).trans hMain

/-- Injective-subset Band-0 enlarged halo cardinality bound (covers `G₀`, `G₁`, `G₂`, and `PU`). -/
theorem transport_band0_cluster_image_card_le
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
    (coarse step₀ : Pos) (hStep₀ : (step₀ : ℝ) = (coarse : ℝ) * site.amplitude ^ par.β)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound : ∀ i l, (atoms i l).count ≤ angles)
    {φp : Reg → M → ℝ} {tune : Reg → ℝ} {U : Weight}
    (coverU : MixedPrimaryCover (site.withMaterialPhases φp tune) U)
    (centerU : Fin U.weight.count → X)
    (φ : Fin U.weight.count → Fin (Fintype.card (Σ j : (Σ i : ↥E₀.labels,
      Fin (Fintype.card (E₀.chargedGridIndex R i step₀))), Fin 1 × Fin (atoms j.1 j.2).count)))
    (hInj : Injective φ)
    (hSrc : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
        Fin 1 × Fin (atoms j.1 j.2).count
      coverU.source a = owner ((Fintype.equivFin layout).symm (φ a)).1.1.val)
    (hCtr : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let node := (Fintype.equivFin layout).symm (φ a)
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
    rw [show (2 : ℝ) / site.amplitude ^ par.β = 2 * (1 / site.amplitude ^ par.β) by ring, hInv]; ring
  have hSqLeRh : Real.sqrt (n : ℝ) ≤ (twoBandHarmCoeff n A_cmp : ℝ) := by
    have h1 := (twoBandRadiusLadder_spec n hA).2.2.2
    have h2 : 0 ≤ A_cmp * (8 * twoBandSuppCoeff1 n A_cmp + 8 * twoBandSuppCoeff2 n A_cmp) := by
      have := (twoBandSuppCoeff_ge_one n A_cmp).2.1
      have := (twoBandSuppCoeff_ge_one n A_cmp).2.2
      positivity
    linarith only [h1, h2]
  have hHaloSmall : halo ≤ band0EnlargedHaloWidthFactor A_cmp * w₀ := by
    have h1 : 2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) ≤ 2 * w₀ := by
      have hm := mul_le_mul_of_nonneg_right hSqLeRh
        (mul_nonneg coarse.property.le (Real.rpow_nonneg hPos.le _))
      nlinarith only [hm, hRhLeW]
    have h2 : A_cmp * ((2 * A_cmp * (A_cmp + 1) + 2) *
        ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β))) ≤
        A_cmp * (2 * A_cmp * (A_cmp + 1) + 2) * w₀ := by
      have hc : 0 ≤ A_cmp * (2 * A_cmp * (A_cmp + 1) + 2) := by positivity
      calc
        _ = (A_cmp * (2 * A_cmp * (A_cmp + 1) + 2)) *
            ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) := by ring
        _ ≤ (A_cmp * (2 * A_cmp * (A_cmp + 1) + 2)) * w₀ := mul_le_mul_of_nonneg_left hRhLeW hc
    rw [hReachEq] at hHaloLe
    unfold band0EnlargedHaloWidthFactor
    linarith only [hHaloLe, h1, h2]
  have hHaloRatio : halo / (step₀ : ℝ) ≤
      band0EnlargedHaloStepFactor n A_cmp * site.amplitude ^ (-(2 : ℝ) * par.β) := by
    rw [hStep₀, hReachEq] at hHaloLe ⊢
    have hStepPos : 0 < (coarse : ℝ) * site.amplitude ^ par.β := mul_pos coarse.property hBetaPos
    rw [div_le_iff₀ hStepPos]
    have hPowEq : site.amplitude ^ (-(2 : ℝ) * par.β) * site.amplitude ^ par.β = site.amplitude ^ (-par.β) := by
      rw [← Real.rpow_add hPos]; congr 1; ring
    have hRhs : band0EnlargedHaloStepFactor n A_cmp * site.amplitude ^ (-(2 : ℝ) * par.β) *
        ((coarse : ℝ) * site.amplitude ^ par.β) =
        2 * Real.sqrt (n : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) +
        A_cmp * ((2 * A_cmp * (A_cmp + 1) + 2) *
          ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β))) := by
      unfold band0EnlargedHaloStepFactor
      calc
        _ = (2 * Real.sqrt (n : ℝ) + A_cmp * (2 * A_cmp * (A_cmp + 1) + 2) * (twoBandHarmCoeff n A_cmp : ℝ)) *
            (coarse : ℝ) * (site.amplitude ^ (-(2 : ℝ) * par.β) * site.amplitude ^ par.β) := by ring
        _ = _ := by rw [hPowEq]; ring
    rw [hRhs]; exact hHaloLe
  have hImgLe : (P.card : ℝ) ≤
      ((Finset.univ.filter (fun a : Fin U.weight.count =>
        dist (centerU a) (origin (coverU.source a)) ≤ halo)).card : ℝ) := by
    exact_mod_cast Finset.card_image_le
  exact hImgLe.trans (transport_idx_filter_card_of_halo_ratio E₀ order stage par w₀ bumps widths sheets angles
    sheetBound step₀ atoms angleBound coverU.source centerU φ hInj hSrc hCtr origin
    (band0EnlargedHaloWidthFactor A_cmp) (band0EnlargedHaloStepFactor n A_cmp) halo
    (band0EnlargedHaloWidthFactor_nonneg hAnn) (band0EnlargedHaloStepFactor_nonneg n hAnn)
    haloNN hHaloSmall hHaloRatio)

/-- Injective-subset Band-1 enlarged halo cardinality bound (covers `G₂` Band-1 & `PP`). -/
theorem transport_band1_cluster_image_card_le
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {j₀ : S₀ ≃ₗ[ℝ] SymmetricSquare X} {g₁ : S₀ ≃L[ℝ] StrongDual ℝ S₀}
    {Hh : L → Type*}
    {laws : ∀ i, Hh i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bounds : ∀ i, Hh i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R₁ : ∀ x : M, OriginalSpatialSiteRoom (h := h_dim) site (owner x) j₀ g₁
      (laws (owner x)) (bounds (owner x)) r x}
    (E₁ : ReachedGaussianPartition R₁) (order stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (coarse d₁ step₁ : Pos)
    (hCoarse : (coarse : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage))
    (hFine : (d₁ : ℝ) = Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)))
    (hStep₁ : (step₁ : ℝ) = (d₁ : ℝ) * site.amplitude ^ par.β)
    (bumps : E₁.PhysicalBumps R₁ (coarse : ℝ)) (widths : ∀ x, E₁.width x ≤ 16 * (coarse : ℝ))
    (sheets angles : ℕ) (sheetBound : ∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ sheets)
    (atoms : ∀ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁)) →
      OriginalAngularAtoms (E₁.gaussian R₁ order i).law₀)
    (angleBound : ∀ i l, (atoms i l).count ≤ angles)
    {φp : Reg → M → ℝ} {tune : Reg → ℝ} {P_w : Weight}
    (coverP : MixedPrimaryCover (site.withMaterialPhases φp tune) P_w)
    (centerP : Fin P_w.weight.count → X)
    (φ : Fin P_w.weight.count → Fin (Fintype.card (Σ j : (Σ i : ↥E₁.labels,
      Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))), Fin 1 × Fin (atoms j.1 j.2).count)))
    (hInj : Injective φ)
    (hSrc : ∀ b : Fin P_w.weight.count,
      let layout := Σ j : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))),
        Fin 1 × Fin (atoms j.1 j.2).count
      coverP.source b = owner ((Fintype.equivFin layout).symm (φ b)).1.1.val)
    (hCtr : ∀ b : Fin P_w.weight.count,
      let layout := Σ j : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let node := (Fintype.equivFin layout).symm (φ b)
      let pick := (Fintype.equivFin (E₁.chargedGridIndex R₁ node.1.1 step₁)).symm node.1.2
      centerP b = physicalLatticeSite (step₁ : ℝ) pick.2.val)
    {A_cmp : ℝ} (hA : 1 ≤ A_cmp) (origin : L → X) :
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
  have hd1Eq : (d₁ : ℝ) = (coarse : ℝ) * site.amplitude ^ par.β := by
    rw [hFine, hCoarse, Real.rpow_add hPos, Real.sqrt_mul (Real.rpow_nonneg hPos.le _)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hPos.le]; congr 1; ring
  have hHaloEq : halo = band1EnlargedHaloFactor n A_cmp * (coarse : ℝ) := by
    dsimp only [halo]; unfold band1EnlargedHaloFactor
    rw [hd1Eq]
    rw [show (coarse : ℝ) * site.amplitude ^ par.β * (2 / site.amplitude ^ par.β) =
        2 * (coarse : ℝ) * (site.amplitude ^ par.β / site.amplitude ^ par.β) by ring,
      div_self hBetaPos.ne', mul_one]
    ring
  have hHaloNN : 0 ≤ halo := by rw [hHaloEq]; exact mul_nonneg (band1EnlargedHaloFactor_nonneg n hAnn) coarse.property.le
  have hHaloRatio : halo / (step₁ : ℝ) ≤ band1EnlargedHaloFactor n A_cmp * site.amplitude ^ (-(2 : ℝ) * par.β) := by
    rw [hHaloEq, hStep₁, hd1Eq]
    have hDenPos : 0 < (coarse : ℝ) * site.amplitude ^ par.β * site.amplitude ^ par.β := by positivity
    rw [div_le_iff₀ hDenPos]
    have hPowEq : site.amplitude ^ (-(2 : ℝ) * par.β) * (site.amplitude ^ par.β * site.amplitude ^ par.β) = 1 := by
      rw [← Real.rpow_add hPos, ← Real.rpow_add hPos]
      have hz : -(2 : ℝ) * par.β + (par.β + par.β) = 0 := by ring
      rw [hz, Real.rpow_zero]
    calc
      band1EnlargedHaloFactor n A_cmp * (coarse : ℝ)
          = band1EnlargedHaloFactor n A_cmp * (coarse : ℝ) * 1 := (mul_one _).symm
      _ = band1EnlargedHaloFactor n A_cmp * site.amplitude ^ (-(2 : ℝ) * par.β) *
          ((coarse : ℝ) * site.amplitude ^ par.β * site.amplitude ^ par.β) := by
          rw [← hPowEq]; ring
  have hImgLe : (PP.card : ℝ) ≤
      ((Finset.univ.filter (fun b : Fin P_w.weight.count =>
        dist (centerP b) (origin (coverP.source b)) ≤ halo)).card : ℝ) := by
    exact_mod_cast Finset.card_image_le
  exact hImgLe.trans (transport_idx_filter_card_of_halo_ratio E₁ order stage par (coarse : ℝ) bumps widths
    sheets angles sheetBound step₁ atoms angleBound coverP.source centerP φ hInj hSrc hCtr origin
    (band1EnlargedHaloFactor n A_cmp) (band1EnlargedHaloFactor n A_cmp) halo
    (band1EnlargedHaloFactor_nonneg n hAnn) (band1EnlargedHaloFactor_nonneg n hAnn)
    hHaloNN hHaloEq.le hHaloRatio)

/-- Injective-subset Stage-0 (`G₀`) enlarged `roomPaletteBound` assembler for transported Band-0 `U`. -/
theorem transport_stage0_roomPaletteBound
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
    {φp : Reg → M → ℝ} {tune : Reg → ℝ} {U : Weight}
    (coverU : MixedPrimaryCover (site.withMaterialPhases φp tune) U)
    (coverXP : MixedPrimaryCover (site.withMaterialPhases φp tune) U)
    (centerU : Fin U.weight.count → X)
    (φ : Fin U.weight.count → Fin (Fintype.card (Σ j : (Σ i : ↥E₀.labels,
      Fin (Fintype.card (E₀.chargedGridIndex R i step₀))), Fin 1 × Fin (atoms j.1 j.2).count)))
    (hInj : Injective φ)
    (hSrc : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
        Fin 1 × Fin (atoms j.1 j.2).count
      coverU.source a = owner ((Fintype.equivFin layout).symm (φ a)).1.1.val)
    (hCtr : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let node := (Fintype.equivFin layout).symm (φ a)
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
    (G₀ : RegisteredGridSpectrum (site.withMaterialPhases φp tune) U U U 0 Cut)
    (hmask : ∀ c : Cut, (G₀.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
    (hpal : ∀ c : Cut, G₀.palette c = U.occupiedLetters (tsupport (G₀.partition c)))
    (hCU : band0EnlargedPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA) sheets angles ≤ coverXP.countRate)
    (hLU : ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩ ≤ coverXP.loss) :
    roomPaletteBound site φp tune G₀ coverXP := by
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
  refine ⟨PU, transport_band0_cluster_image_card_le E₀ order stage par w₀ bumps widths sheets angles
    sheetBound coarse step₀ hStep₀ atoms angleBound coverU centerU φ hInj hSrc hCtr hA hRhLeW
    (chartAnchorOrigin site x) halo0 hHalo0NN hHalo0Le, ?_⟩
  intro c hx
  rw [hmask c] at hx
  rw [hpal c, hmask c]
  exact enlarged_stage0_palette_subset_neighbors site hA hcmp hcarry gridOrigin coarse hδ0
    coverU centerU hbodyTargetU hbodyWinU hbodyBallU hx

/-- Injective-subset Stage-1 (`G₁`) enlarged `roomPaletteBound` assembler for transported Band-0 `U`. -/
theorem transport_stage1_roomPaletteBound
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
    {φp : Reg → M → ℝ} {tune : Reg → ℝ} {U Y : Weight}
    (coverU : MixedPrimaryCover (site.withMaterialPhases φp tune) U)
    (coverXP : MixedPrimaryCover (site.withMaterialPhases φp tune) U)
    (centerU : Fin U.weight.count → X)
    (φ : Fin U.weight.count → Fin (Fintype.card (Σ j : (Σ i : ↥E₀.labels,
      Fin (Fintype.card (E₀.chargedGridIndex R i step₀))), Fin 1 × Fin (atoms j.1 j.2).count)))
    (hInj : Injective φ)
    (hSrc : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
        Fin 1 × Fin (atoms j.1 j.2).count
      coverU.source a = owner ((Fintype.equivFin layout).symm (φ a)).1.1.val)
    (hCtr : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let node := (Fintype.equivFin layout).symm (φ a)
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
    (G₁ : RegisteredGridSpectrum (site.withMaterialPhases φp tune) U Y U 1 Cut)
    (hmask : ∀ c : Cut, (G₁.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
    (hpal : ∀ c : Cut, G₁.palette c =
      U.occupiedLetters (tsupport (G₁.partition c)) ∪ Y.occupiedLetters (tsupport (G₁.partition c)))
    (hCU : band0EnlargedPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA) sheets angles ≤ coverXP.countRate)
    (hLU : ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩ ≤ coverXP.loss) :
    roomPaletteBound site φp tune G₁ coverXP := by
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
  refine ⟨PU, transport_band0_cluster_image_card_le E₀ order stage par w₀ bumps widths sheets angles
    sheetBound coarse step₀ hStep₀ atoms angleBound coverU centerU φ hInj hSrc hCtr hA hRhLeW
    (chartAnchorOrigin site x) halo1 hHalo1NN hHalo1Le, ?_⟩
  intro c hx
  rw [hmask c] at hx
  rw [hpal c, hmask c]
  exact enlarged_stage1_palette_subset_neighbors site hA hcmp hcarry gridOrigin coarse orig cellIdx
    (twoBandHarmCoeff n A_cmp : ℝ) par.β hSqLeRh par.beta_pos.le hδ1
    coverU centerU hbodyTargetU hbodyWinU hbodyBallU hYcar c hx

/-- Injective-subset Stage-2 (`G₂`) two-band enlarged `roomPaletteBound` assembler. -/
theorem transport_stage2_roomPaletteBound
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
    {φp : Reg → M → ℝ} {tune : Reg → ℝ} {U Y P Z R_w : Weight}
    (coverU : MixedPrimaryCover (site.withMaterialPhases φp tune) U)
    (coverP : MixedPrimaryCover (site.withMaterialPhases φp tune) P)
    (coverXP : MixedPrimaryCover (site.withMaterialPhases φp tune) U)
    (centerU : Fin U.weight.count → X)
    (φ₀ : Fin U.weight.count → Fin (Fintype.card (Σ j : (Σ i : ↥E₀.labels,
      Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))), Fin 1 × Fin (atoms₀ j.1 j.2).count)))
    (hInj₀ : Injective φ₀)
    (hSrcU : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))),
        Fin 1 × Fin (atoms₀ j.1 j.2).count
      coverU.source a = owner₀ ((Fintype.equivFin layout).symm (φ₀ a)).1.1.val)
    (hCtrU : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R₀ i step₀))),
        Fin 1 × Fin (atoms₀ j.1 j.2).count
      let node := (Fintype.equivFin layout).symm (φ₀ a)
      let pick := (Fintype.equivFin (E₀.chargedGridIndex R₀ node.1.1 step₀)).symm node.1.2
      centerU a = physicalLatticeSite (step₀ : ℝ) pick.2.val)
    (hbodyTargetU : ∀ a, coverU.body a ⊆ (site.chart (coverU.source a)).target)
    (hbodyWinU : ∀ a, (site.chart (coverU.source a)).symm '' coverU.body a ⊆ site.window (coverU.source a))
    (hbodyBallU : ∀ a, ∀ z ∈ coverU.body a,
      dist z (centerU a) ≤ Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)))
    (centerP : Fin P.weight.count → X)
    (φ₁ : Fin P.weight.count → Fin (Fintype.card (Σ j : (Σ i : ↥E₁.labels,
      Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))), Fin 1 × Fin (atoms₁ j.1 j.2).count)))
    (hInj₁ : Injective φ₁)
    (hSrcP : ∀ b : Fin P.weight.count,
      let layout := Σ j : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))),
        Fin 1 × Fin (atoms₁ j.1 j.2).count
      coverP.source b = owner₁ ((Fintype.equivFin layout).symm (φ₁ b)).1.1.val)
    (hCtrP : ∀ b : Fin P.weight.count,
      let layout := Σ j : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))),
        Fin 1 × Fin (atoms₁ j.1 j.2).count
      let node := (Fintype.equivFin layout).symm (φ₁ b)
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
      let live := site.withMaterialPhases φp tune
      let room : Cut → Set M := fun c =>
        tsupport (physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
      R_w.carriedByRooms room (fun c =>
        fourierCellPrimaryPalette live U coverU (orig c) (nativeGridPaletteWindow live gridOrigin coarse (orig c) (cellIdx c)) ∪
        fourierCellPrimaryPalette live P coverP (orig c) (nativeGridPaletteWindow live gridOrigin coarse (orig c) (cellIdx c))))
    (G₂ : RegisteredGridSpectrum (site.withMaterialPhases φp tune) U (appendMixedWeight Y P) (appendMixedWeight Z R_w) 2 Cut)
    (hmask : ∀ c : Cut, (G₂.partition c : M → ℝ) =
      physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
    (hpal : ∀ c : Cut, G₂.palette c =
      occupiedFeedbackPalette U (appendMixedWeight Y P) (appendMixedWeight Z R_w) 2 (tsupport (G₂.partition c)))
    (hCsum : band0EnlargedPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA) sheets₀ angles₀ +
      band1EnlargedPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA) sheets₁ angles₁ ≤ coverXP.countRate)
    (hLU : ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩ ≤ coverXP.loss) :
    roomPaletteBound site φp tune G₂ coverXP := by
  have hPos := site.positive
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
    transport_band0_cluster_image_card_le E₀ order₀ stage par w₀ bumps₀ widths₀ sheets₀ angles₀
      sheetBound₀ coarse step₀ hStep₀ atoms₀ angleBound₀ coverU centerU φ₀ hInj₀ hSrcU hCtrU hA hRhLeW
      (chartAnchorOrigin site x) haloU hHaloUNN le_rfl,
    transport_band1_cluster_image_card_le E₁ order₁ stage par coarse d₁ step₁ hCoarse hFine hStep₁
      bumps₁ widths₁ sheets₁ angles₁ sheetBound₁ atoms₁ angleBound₁ coverP centerP φ₁ hInj₁ hSrcP hCtrP
      hA (chartAnchorOrigin site x), ?_⟩
  intro c hx
  rw [hmask c] at hx
  rw [hpal c, hmask c]
  exact enlarged_stage2_palette_subset_neighbors site hA hcmp hcarry gridOrigin coarse orig cellIdx
    (twoBandHarmCoeff n A_cmp : ℝ) par.β hSqLeRh par.beta_pos.le hδ2
    coverU coverP centerU hbodyTargetU hbodyWinU hbodyBallU centerP hbodyTargetP hbodyWinP hbodyBallP
    hYcar hZcar hRcar c hx

/-- Discharges the Band-0 `PU` `fourierCellPrimaryPalette` cardinality hypothesis of
`physicalQuarticPacketSolve_of_twoBand_attenuated_driven`! -/
theorem transport_nativeGridPalette_band0_card_le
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
    {φp : Reg → M → ℝ} {tune : Reg → ℝ} {U : Weight}
    (coverU : MixedPrimaryCover (site.withMaterialPhases φp tune) U)
    (centerU : Fin U.weight.count → X)
    (φ : Fin U.weight.count → Fin (Fintype.card (Σ j : (Σ i : ↥E₀.labels,
      Fin (Fintype.card (E₀.chargedGridIndex R i step₀))), Fin 1 × Fin (atoms j.1 j.2).count)))
    (hInj : Injective φ)
    (hSrc : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
        Fin 1 × Fin (atoms j.1 j.2).count
      coverU.source a = owner ((Fintype.equivFin layout).symm (φ a)).1.1.val)
    (hCtr : ∀ a : Fin U.weight.count,
      let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step₀))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let node := (Fintype.equivFin layout).symm (φ a)
      let pick := (Fintype.equivFin (E₀.chargedGridIndex R node.1.1 step₀)).symm node.1.2
      centerU a = physicalLatticeSite (step₀ : ℝ) pick.2.val)
    (hbodyTargetU : ∀ a, coverU.body a ⊆ (site.chart (coverU.source a)).target)
    (hbodyWinU : ∀ a, (site.chart (coverU.source a)).symm '' coverU.body a ⊆ site.window (coverU.source a))
    (hbodyBallU : ∀ a, ∀ z ∈ coverU.body a,
      dist z (centerU a) ≤ Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)))
    {δ_cmp A_cmp : ℝ} (hA : 1 ≤ A_cmp)
    (hcmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o)
    (hδ1 : (2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp)
    (hRhLeW : (twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β) ≤ w₀)
    (gridOrigin : L → X) (orig : Cut → L) (cellIdx : Cut → Fin n → ℤ)
    (part : Cut → M → ℝ)
    (hmask : ∀ c : Cut, part c =
      physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
    (x : M) :
    let live := site.withMaterialPhases φp tune
    let CU := band0EnlargedPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA) sheets angles
    let LU : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩
    ∃ PU : Finset Reg,
      (PU.card : ℝ) ≤ (CU : ℝ) * site.amplitude ^ (-(LU : ℝ)) ∧
      ∀ t : Cut, x ∈ tsupport (part t) →
        fourierCellPrimaryPalette live U coverU (orig t)
          (nativeGridPaletteWindow live gridOrigin coarse (orig t) (cellIdx t)) ⊆ PU := by
  intro live CU LU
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
  let halo := Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)) +
    A_cmp * ((2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ))
  have hHaloNN : 0 ≤ halo := by
    have hc : 0 < (coarse : ℝ) := coarse.property
    dsimp only [halo]; positivity
  have hHaloLe : halo ≤ Real.sqrt (n : ℝ) * ((coarse : ℝ) * (2 / site.amplitude ^ par.β)) +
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
    have h2 : 2 * A_cmp + 2 ≤ 2 * A_cmp * (A_cmp + 1) + 2 := by nlinarith only [hA]
    have h3 : (2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤
        (2 * A_cmp * (A_cmp + 1) + 2) *
          ((twoBandHarmCoeff n A_cmp : ℝ) * (coarse : ℝ) * site.amplitude ^ (-par.β)) := by
      rw [mul_assoc (2 * A_cmp + 2)]
      exact mul_le_mul h2 h1 (mul_nonneg (Real.sqrt_nonneg _) coarse.property.le) (by nlinarith only [hA])
    dsimp only [halo]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 hAnn)
  let PU := (Finset.univ.filter (fun a : Fin U.weight.count =>
    dist (centerU a) (chartAnchorOrigin site x (coverU.source a)) ≤ halo)).image coverU.primary
  refine ⟨PU, transport_band0_cluster_image_card_le E₀ order stage par w₀ bumps widths sheets angles
    sheetBound coarse step₀ hStep₀ atoms angleBound coverU centerU φ hInj hSrc hCtr hA hRhLeW
    (chartAnchorOrigin site x) halo hHaloNN hHaloLe, ?_⟩
  intro t hx
  rw [hmask t] at hx
  exact fourierCellPrimaryPalette_oneHop_subset_cluster_neighbors site hA hcmp hcarry gridOrigin coarse hδ1
    coverU centerU hbodyTargetU hbodyWinU hbodyBallU hx hx hx

/-- Discharges the Band-1 `PP` `fourierCellPrimaryPalette` cardinality hypothesis of
`physicalQuarticPacketSolve_of_twoBand_attenuated_driven`! -/
theorem transport_nativeGridPalette_band1_card_le
    {Cut : Type*} [DecidableEq Cut] [Fintype Cut]
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {j₀ : S₀ ≃ₗ[ℝ] SymmetricSquare X} {g₁ : S₀ ≃L[ℝ] StrongDual ℝ S₀}
    {Hh : L → Type*}
    {laws : ∀ i, Hh i → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bounds : ∀ i, Hh i → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {r : ℝ}
    {R₁ : ∀ x : M, OriginalSpatialSiteRoom (h := h_dim) site (owner x) j₀ g₁
      (laws (owner x)) (bounds (owner x)) r x}
    (E₁ : ReachedGaussianPartition R₁) (order stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    (coarse d₁ step₁ : Pos)
    (hCoarse : (coarse : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage))
    (hFine : (d₁ : ℝ) = Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)))
    (hStep₁ : (step₁ : ℝ) = (d₁ : ℝ) * site.amplitude ^ par.β)
    (bumps : E₁.PhysicalBumps R₁ (coarse : ℝ)) (widths : ∀ x, E₁.width x ≤ 16 * (coarse : ℝ))
    (sheets angles : ℕ) (sheetBound : ∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ sheets)
    (atoms : ∀ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁)) →
      OriginalAngularAtoms (E₁.gaussian R₁ order i).law₀)
    (angleBound : ∀ i l, (atoms i l).count ≤ angles)
    {φp : Reg → M → ℝ} {tune : Reg → ℝ} {P_w : Weight}
    (coverP : MixedPrimaryCover (site.withMaterialPhases φp tune) P_w)
    (centerP : Fin P_w.weight.count → X)
    (φ : Fin P_w.weight.count → Fin (Fintype.card (Σ j : (Σ i : ↥E₁.labels,
      Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))), Fin 1 × Fin (atoms j.1 j.2).count)))
    (hInj : Injective φ)
    (hSrc : ∀ b : Fin P_w.weight.count,
      let layout := Σ j : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))),
        Fin 1 × Fin (atoms j.1 j.2).count
      coverP.source b = owner ((Fintype.equivFin layout).symm (φ b)).1.1.val)
    (hCtr : ∀ b : Fin P_w.weight.count,
      let layout := Σ j : (Σ i : ↥E₁.labels, Fin (Fintype.card (E₁.chargedGridIndex R₁ i step₁))),
        Fin 1 × Fin (atoms j.1 j.2).count
      let node := (Fintype.equivFin layout).symm (φ b)
      let pick := (Fintype.equivFin (E₁.chargedGridIndex R₁ node.1.1 step₁)).symm node.1.2
      centerP b = physicalLatticeSite (step₁ : ℝ) pick.2.val)
    (hbodyTargetP : ∀ b, coverP.body b ⊆ (site.chart (coverP.source b)).target)
    (hbodyWinP : ∀ b, (site.chart (coverP.source b)).symm '' coverP.body b ⊆ site.window (coverP.source b))
    (hbodyBallP : ∀ b, ∀ z ∈ coverP.body b,
      dist z (centerP b) ≤ Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β)))
    {δ_cmp A_cmp : ℝ} (hA : 1 ≤ A_cmp)
    (hcmp : ChargedAtlasComparisonNear site.atlas ⟨site.window, site.closed, site.inside⟩ δ_cmp A_cmp)
    (hcarry : ∀ o : L, tsupport (site.atlas.part o) ⊆ site.window o)
    (hδ1 : (2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ) ≤ δ_cmp)
    (gridOrigin : L → X) (orig : Cut → L) (cellIdx : Cut → Fin n → ℤ)
    (part : Cut → M → ℝ)
    (hmask : ∀ c : Cut, part c =
      physicalGridMask site.atlas site.center site.scale gridOrigin coarse (orig c) (cellIdx c))
    (x : M) :
    let live := site.withMaterialPhases φp tune
    let CP := band1EnlargedPaletteCoeff (n := n) M L A_cmp (zero_le_one.trans hA) sheets angles
    let LP : ℝ≥0 := ((n : ℝ≥0) * 2) * ⟨par.β, par.beta_pos.le⟩
    ∃ PP : Finset Reg,
      (PP.card : ℝ) ≤ (CP : ℝ) * site.amplitude ^ (-(LP : ℝ)) ∧
      ∀ t : Cut, x ∈ tsupport (part t) →
        fourierCellPrimaryPalette live P_w coverP (orig t)
          (nativeGridPaletteWindow live gridOrigin coarse (orig t) (cellIdx t)) ⊆ PP := by
  intro live CP LP
  let halo := Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β)) +
    A_cmp * ((2 * A_cmp + 2) * Real.sqrt (n : ℝ) * (coarse : ℝ))
  let PP := (Finset.univ.filter (fun b : Fin P_w.weight.count =>
    dist (centerP b) (chartAnchorOrigin site x (coverP.source b)) ≤ halo)).image coverP.primary
  refine ⟨PP, transport_band1_cluster_image_card_le E₁ order stage par coarse d₁ step₁ hCoarse hFine hStep₁
    bumps widths sheets angles sheetBound atoms angleBound coverP centerP φ hInj hSrc hCtr hA
    (chartAnchorOrigin site x), ?_⟩
  intro t hx
  rw [hmask t] at hx
  exact fourierCellPrimaryPalette_oneHop_subset_cluster_neighbors site hA hcmp hcarry gridOrigin coarse hδ1
    coverP centerP hbodyTargetP hbodyWinP hbodyBallP hx hx hx

end TransportPaletteAndOcc

/-! ## Section 2: Totalized `rim.affine` Two-Band Phase/Wave & Key Metadata Registers -/

section RimAffineRegisters

variable {n : ℕ} {M L : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L]

local notation "X" => E n

/-- Clamp a natural number into `Fin k` (using `0` for out-of-range indices) given `0 < k`. -/
def idxClamp {k : ℕ} (hk : 0 < k) (j : ℕ) : Fin k :=
  if h : j < k then ⟨j, h⟩ else ⟨0, hk⟩

theorem idxClamp_lt {k : ℕ} (hk : 0 < k) (a : Fin k) : idxClamp hk a.val = a := by
  unfold idxClamp; rw [dif_pos a.isLt]

/-- Shared collar affine phase associated with a `FixedGaussianMaterial site`. -/
def rimAffineOfMat {site : MixedPhysicalSite Reg L n M}
    (rim : MaterialPhaseCollar site.atlas site.window) (m : FixedGaussianMaterial site) : M → ℝ :=
  (rim.affine site.center site.scale m.source m.frequency (-(m.frequency m.center))).phase

/-- On any subset `B ⊆ (site.chart m.source).target` mapping into `site.window m.source`,
`rimAffineOfMat rim m ∘ (site.chart m.source).symm` equals `GaussianPrimary.phase m.frequency m.center`
identically! Directly discharges `hPhaseWave` in `solve_singleBand_transport_primary_and_mean`. -/
theorem rimAffineOfMat_eqOn_window {site : MixedPhysicalSite Reg L n M}
    (rim : MaterialPhaseCollar site.atlas site.window) (m : FixedGaussianMaterial site)
    {B : Set X} (hBtgt : B ⊆ (site.chart m.source).target)
    (hBwin : (site.chart m.source).symm '' B ⊆ site.window m.source) :
    EqOn (rimAffineOfMat rim m ∘ ((site.chart m.source).symm : X → M))
      (GaussianPrimary.phase m.frequency m.center) B := by
  intro z hz
  have hWin : (site.chart m.source).symm z ∈ site.window m.source := hBwin ⟨z, hz, rfl⟩
  have hRim : (site.chart m.source).symm z ∈ rim.body m.source := interior_subset (rim.protects m.source hWin)
  have hBody : z ∈ (rim.localAffine site.center site.scale m.source m.frequency (-(m.frequency m.center))).body :=
    ⟨(site.chart m.source).symm z, hRim, (site.chart m.source).right_inv (hBtgt hz)⟩
  have hAg := (rim.affine site.center site.scale m.source m.frequency (-(m.frequency m.center))).agrees
    ((rim.affine site.center site.scale m.source m.frequency (-(m.frequency m.center))).bodyIn hBody)
  change (rim.affine site.center site.scale m.source m.frequency (-(m.frequency m.center))).phase
      ((site.chart m.source).symm z) = m.frequency (z - m.center)
  rw [hAg]
  change m.frequency z + (-(m.frequency m.center)) = m.frequency (z - m.center)
  rw [map_sub, sub_eq_add_neg]

/-- Open-buffer upgrade of `rimAffineOfMat_eqOn_window`: directly discharges `hPhaseWave`
in `solve_singleBand_transport_primary_and_mean` via `Ω = target ∩ chart.symm ⁻¹' interior (rim.body s)`! -/
theorem rimAffineOfMat_eqOn_open_of_window {site : MixedPhysicalSite Reg L n M}
    (rim : MaterialPhaseCollar site.atlas site.window) (m : FixedGaussianMaterial site)
    {B : Set X} (hBtgt : B ⊆ (site.chart m.source).target)
    (hBwin : (site.chart m.source).symm '' B ⊆ site.window m.source) :
    ∃ Ω : Set X, IsOpen Ω ∧ B ⊆ Ω ∧ Ω ⊆ (site.chart m.source).target ∧
      EqOn (rimAffineOfMat rim m ∘ ((site.chart m.source).symm : X → M))
        (GaussianPrimary.phase m.frequency m.center) Ω := by
  let Ω : Set X := (site.chart m.source).target ∩ (site.chart m.source).symm ⁻¹' interior (rim.body m.source)
  have opΩ : IsOpen Ω :=
    (site.chart m.source).symm.continuousOn.isOpen_inter_preimage
      (site.chart m.source).open_target isOpen_interior
  refine ⟨Ω, opΩ, fun z hz => ⟨hBtgt hz, rim.protects m.source (hBwin ⟨z, hz, rfl⟩)⟩, inter_subset_left, ?_⟩
  intro z hz
  have hRim : (site.chart m.source).symm z ∈ rim.body m.source := interior_subset hz.2
  have hBody : z ∈ (rim.localAffine site.center site.scale m.source m.frequency (-(m.frequency m.center))).body :=
    ⟨(site.chart m.source).symm z, hRim, (site.chart m.source).right_inv hz.1⟩
  have hAg := (rim.affine site.center site.scale m.source m.frequency (-(m.frequency m.center))).agrees
    ((rim.affine site.center site.scale m.source m.frequency (-(m.frequency m.center))).bodyIn hBody)
  change (rim.affine site.center site.scale m.source m.frequency (-(m.frequency m.center))).phase
      ((site.chart m.source).symm z) = m.frequency (z - m.center)
  rw [hAg]
  change m.frequency z + (-(m.frequency m.center)) = m.frequency (z - m.center)
  rw [map_sub, sub_eq_add_neg]

/-- At any observer point `z ∈ (site.chart o).target` with `(site.chart o).symm z ∈ site.window m.source`,
`rimAffineOfMat rim m ∘ (site.chart o).symm` has the exact local affine germ
`fun y => m.frequency (m.chart ((site.chart o).symm y) - m.center)`. -/
theorem rimAffineOfMat_germ_eq_affine {site : MixedPhysicalSite Reg L n M}
    (rim : MaterialPhaseCollar site.atlas site.window) (m : FixedGaussianMaterial site)
    (o : L) {z : X} (hz : z ∈ (site.chart o).target)
    (hWin : (site.chart o).symm z ∈ site.window m.source) :
    (rimAffineOfMat rim m ∘ ((site.chart o).symm : X → M)) =ᶠ[𝓝 z]
      fun y => m.frequency (m.chart ((site.chart o).symm y) - m.center) := by
  have hRim : (site.chart o).symm z ∈ rim.body m.source := interior_subset (rim.protects m.source hWin)
  have hInChart : (site.chart o).symm z ∈ (site.chart m.source).source := rim.inChart m.source hRim
  have hG := ((rim.affine site.center site.scale m.source m.frequency (-(m.frequency m.center))).observed_germ
    (site.chart o) hz hInChart ⟨(site.chart o).symm z, hRim, rfl⟩).symm
  filter_upwards [hG] with y hy
  change (rim.affine site.center site.scale m.source m.frequency (-(m.frequency m.center))).phase ((site.chart o).symm y) =
    m.frequency (site.chart m.source ((site.chart o).symm y) - m.center)
  rw [hy]
  change m.frequency (site.chart m.source ((site.chart o).symm y)) + (-(m.frequency m.center)) =
    m.frequency (site.chart m.source ((site.chart o).symm y) - m.center)
  rw [map_sub, sub_eq_add_neg]

end RimAffineRegisters

end CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue
