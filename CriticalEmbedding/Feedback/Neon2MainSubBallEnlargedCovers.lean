import CriticalEmbedding.Coefficients.NativeAdmittedPositiveBandRemainder
import CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore
import CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlueRimCarriers
import CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
import CriticalEmbedding.Feedback.Neon2TwoPartitionOpenStrataCore
import CriticalEmbedding.Feedback.Neon2TwoPartitionSupportMembership

/-!
# Zero-Blocker Room Helpers, Enlarged Covers & `rim.affine` Carrier Transfer (`Neon2MainSubBallEnlargedCovers`)

Cleanly factored zero-blocker slice of `Neon2MainSubBallJointElection` (zero `cbk`, zero `OriginalRadialRoomTrace`,
zero `Neon2MainTransportSubBall`, zero `Neon2MainSlotConditioningTrace`):
1. `room_admitsBand_of_window_ball`
2. `physicalLatticeSites_closedBall_nonempty`
3. `room_gaussian_menu_frequency_eq`
4. `build_twoBand_enlarged_covers_and_rim_carriers`
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric MeasureTheory Manifold IsManifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainSubBallJointElection

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2LeftRightPhases
open CriticalEmbedding.Feedback.Neon2MainStageA
open CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore
open CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
open CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue
open CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
open CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

/-! ## Section 1: Admission, Nonempty Lattice Sites & Gaussian Menu Frequency Identification -/

section BasicRoomHelpers

universe uM uL

variable {n h_dim : ℕ} {M : Type uM} {L : Type uL} {Hh : L → Type*} {S : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => E n

/-- Proves `E₀.admitsBand R order par x site.amplitude i a` for any partition `E₀` with
`E₀.width = fun xm => (R xm).radius / 2` on a window-ball room family (covers both Band 0 `R`
and Band 1 `R_shrunk` constructed by `exists_reached_gaussian_partition_with_small_cover`). -/
theorem room_admitsBand_of_window_ball
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (owner xm) tensor metric
      (laws (owner xm)) (bodies (owner xm)) r xm)
    (E₀ : ReachedGaussianPartition R)
    (hKept : E₀.width = fun xm => (R xm).radius / 2)
    {t : ℝ}
    (hWinBall : ∀ xm : M, (R xm).packet.window = ball (R xm).center t)
    (hWinObs : ∀ xm : M, (R xm).packet.window ⊆ site.obs (owner xm))
    (hObsWin : ∀ o : L, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o)
    (hRad2t : ∀ xm : M, 2 * (R xm).radius < t)
    (order stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    {x : ℝ} (hband : x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β)
    (hPrice : ∀ xm : M, 8 * site.amplitude ^ (x / 2 - par.β) ≤ (R xm).radius) :
    ∀ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count),
      E₀.admitsBand R order par x site.amplitude i a := by
  have hCollar (j : ↥E₀.labels) :
      closedBall (R j.val).center (2 * (R j.val).radius) ⊆
        CenteredGaussianMenu.sourceInterior site (owner j.val) := by
    have hWinIn : (R j.val).packet.window ⊆
        CenteredGaussianMenu.sourceInterior site (owner j.val) := by
      refine interior_maximal (fun z hz => ?_) (by rw [hWinBall j.val]; exact isOpen_ball)
      have hzObs : z ∈ site.obs (owner j.val) := hWinObs j.val hz
      exact ⟨nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff (owner j.val)) _ _ hzObs,
        hObsWin (owner j.val) z hzObs⟩
    exact (closedBall_subset_ball (hRad2t j.val)).trans (by rw [← hWinBall j.val]; exact hWinIn)
  have hxGe : blockExponent stage ≤ x := by
    rcases hband with rfl | rfl <;> linarith only [par.beta_pos]
  have hSmallW : Real.sqrt (site.amplitude ^ x) ≤ 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul site.positive.le]
    exact Real.rpow_le_one site.positive.le site.small (by linarith only [blockExponent_pos stage, hxGe])
  have hRoots : Real.sqrt (site.amplitude ^ x) ≤ site.amplitude ^ (x / 2 - par.β) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul site.positive.le]
    exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small (by linarith only [par.beta_pos])
  intro i a
  obtain ⟨capEq, cutoff, _⟩ := E₀.band_geometry_on_original_balls R order hKept hCollar i a
  have hCapOk : site.amplitude ^ (x / 2 - par.β) ≤ ((E₀.gaussian R order i).plan a).tube.cap := by
    rw [capEq]; linarith only [hPrice i.val]
  have hOff := mul_le_mul_of_nonneg_left cutoff (Real.rpow_nonneg site.positive.le (x / 2 - par.β))
  refine ⟨hSmallW, hRoots.trans hCapOk, hCapOk, ?_⟩
  rw [congrFun hKept i.val]
  nlinarith only [hOff, hPrice i.val]

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M] [Fintype L] [DecidableEq L]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] in
/-- Any closed ball of radius at least `√n * step` contains at least one `physicalLatticeSite`. -/
theorem physicalLatticeSites_closedBall_nonempty
    (c : X) {rad : ℝ} (step : Pos) (hRad : Real.sqrt (n : ℝ) * (step : ℝ) ≤ rad) :
    (physicalLatticeSites (closedBall c rad) (isCompact_closedBall c rad) step).Nonempty := by
  let m : Fin n → ℤ := fun j => -⌊c j / (step : ℝ)⌋
  refine ⟨m, (mem_physicalLatticeSites _ (isCompact_closedBall c rad) step m).mpr ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  have hCoord (j : Fin n) : ‖(physicalLatticeSite (step : ℝ) m - c) j‖ ≤ (step : ℝ) := by
    have hVal : (physicalLatticeSite (step : ℝ) m - c) j = (step : ℝ) * (⌊c j / (step : ℝ)⌋ : ℝ) - c j := by
      change (-(step : ℝ)) * ((-⌊c j / (step : ℝ)⌋ : ℤ) : ℝ) - c j = _
      push_cast; ring
    rw [hVal, Real.norm_eq_abs, abs_sub_comm]
    have hfl1 : (⌊c j / (step : ℝ)⌋ : ℝ) ≤ c j / (step : ℝ) := Int.floor_le _
    have hfl2 : c j / (step : ℝ) < (⌊c j / (step : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hm1 : (step : ℝ) * (⌊c j / (step : ℝ)⌋ : ℝ) ≤ c j := by
      have := mul_le_mul_of_nonneg_left hfl1 step.property.le
      rwa [mul_div_cancel₀ _ step.property.ne'] at this
    have hm2 : c j < (step : ℝ) * ((⌊c j / (step : ℝ)⌋ : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left hfl2 step.property
      rwa [mul_div_cancel₀ _ step.property.ne'] at this
    rw [abs_of_nonneg (sub_nonneg.mpr hm1)]
    linarith only [hm2]
  have hSq : ‖physicalLatticeSite (step : ℝ) m - c‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * (step : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc
      ∑ j : Fin n, ‖(physicalLatticeSite (step : ℝ) m - c) j‖ ^ 2
          ≤ ∑ _j : Fin n, (step : ℝ) ^ 2 :=
            Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hCoord j) 2
      _ = (n : ℝ) * (step : ℝ) ^ 2 := by simp [nsmul_eq_mul]
  have hLe : ‖physicalLatticeSite (step : ℝ) m - c‖ ≤ Real.sqrt (n : ℝ) * (step : ℝ) := by
    nlinarith only [hSq, norm_nonneg (physicalLatticeSite (step : ℝ) m - c),
      mul_nonneg (Real.sqrt_nonneg (n : ℝ)) step.property.le]
  exact hLe.trans hRad

/-- Exact frequency identification between `(E₀.gaussian R order i).menu j` and
`(R i.val).packet.original j` at every active point `z ∈ (R i.val).active`. -/
theorem room_gaussian_menu_frequency_eq
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (owner xm) tensor metric
      (laws (owner xm)) (bodies (owner xm)) r xm)
    (E₀ : ReachedGaussianPartition R) (order : ℕ)
    (i : ↥E₀.labels) (j : Fin (R i.val).packet.count)
    (θ : (R i.val).packet.commonBody) (d : ℝ) {z : X} (hz : z ∈ (R i.val).active) :
    (((E₀.gaussian R order i).menu j).mark θ (d, z)).frequency =
      ((R i.val).packet.original j).frequency
        (z, ((R i.val).packet.original j).offset z +
          (R i.val).packet.samplingRadius • ((R i.val).packet.key j θ).val) := by
  let P := (R i.val).packet
  let pt := (z, (P.original j).offset z + P.samplingRadius • (P.key j θ).val)
  change (P.sheetPolynomial j ((R i.val).ground.gate z) pt d).frequency = (P.original j).frequency pt
  rw [((R i.val).ground.plateau z (subset_closure hz)).eq_of_nhds]
  change (1 : ℝ) • (P.original j).frequency pt = (P.original j).frequency pt
  exact one_smul ℝ _

end BasicRoomHelpers

/-! ## Section 3: Enlarged Covers, `rim.affine` Registers & One-Call Transport Carrier Transfer -/

section EnlargedCoversAndRimCarriers

universe uM uL

private lemma equivFin_symm_eq_of_val {α : Type*} (i₁ i₂ : Fintype α)
    (x : Fin (@Fintype.card α i₁)) (y : Fin (@Fintype.card α i₂)) (h : x.val = y.val) :
    (@Fintype.equivFin α i₁).symm x = (@Fintype.equivFin α i₂).symm y := by
  cases Subsingleton.elim i₁ i₂
  exact congrArg (@Fintype.equivFin α i₁).symm (Fin.ext h)

/-- Transparent live-site re-typing of a `MixedPrimaryCover` sharing the exact same atlas/window. -/
abbrev mixedPrimaryCoverCastLive {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    {site : MixedPhysicalSite Reg L n M}
    {φ₁ φ₂ : Reg → M → ℝ} {w₁ w₂ : Reg → ℝ} {U : MixedPhysicalWeight Reg n M}
    (cover : MixedPrimaryCover (site.withMaterialPhases φ₁ w₁) U) :
    MixedPrimaryCover (site.withMaterialPhases φ₂ w₂) U :=
  { source := cover.source, body := cover.body, primary := cover.primary,
    closed := cover.closed, realBody := cover.realBody, imagBody := cover.imagBody,
    label := cover.label, countRate := cover.countRate, loss := cover.loss, count := cover.count }

/-- Transparent Band-0 totalized `rim.affine` phase register. -/
abbrev rimPhaseLeft {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L]
    {site : MixedPhysicalSite Reg L n M} (rim : MaterialPhaseCollar site.atlas site.window)
    {cnt : ℕ} (hPos : 0 < cnt) (src : Fin cnt → FixedGaussianMaterial site) : Reg → M → ℝ :=
  fun k => rimAffineOfMat rim (src (idxClamp hPos (Sum.elim id id k)))

/-- Transparent Band-0 live `MixedPhysicalSite` with totalized `rim.affine` phases. -/
abbrev rimLiveLeft {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L]
    (site : MixedPhysicalSite Reg L n M) (rim : MaterialPhaseCollar site.atlas site.window)
    {cnt : ℕ} (hPos : 0 < cnt) (src : Fin cnt → FixedGaussianMaterial site) (d : Pos) :
    MixedPhysicalSite Reg L n M :=
  site.withMaterialPhases (rimPhaseLeft rim hPos src) (fun _ => (d : ℝ) ^ 2)

/-- Transparent two-band live `MixedPhysicalSite` merging Band-0 and Band-1 totalized `rim.affine` phases. -/
abbrev rimLiveBoth {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L]
    (site : MixedPhysicalSite Reg L n M) (rim : MaterialPhaseCollar site.atlas site.window)
    {cnt₀ cnt₁ : ℕ} (hPos₀ : 0 < cnt₀) (hPos₁ : 0 < cnt₁)
    (src₀ : Fin cnt₀ → FixedGaussianMaterial site) (src₁ : Fin cnt₁ → FixedGaussianMaterial site)
    (d₀ d₁ : Pos) : MixedPhysicalSite Reg L n M :=
  site.withMaterialPhases
    (mergeLeftRightPhases (rimPhaseLeft rim hPos₀ src₀) (rimPhaseLeft rim hPos₁ src₁))
    (mergeLeftRightWaves (fun _ => (d₀ : ℝ) ^ 2) (fun _ => (d₁ : ℝ) ^ 2))

attribute [local irreducible]
  twoPartitionWideBand1Phase twoPartitionPhaseRegister fourierCellPrimaryPalette
  physicalLatticeSite rimAffineOfMat mergeLeftRightPhases mergeLeftRightWaves
  ReachedGaussianPartition.chargedGridPrimary

/-- **Enlarged W2 Covers + Totalized `rim.affine` Registers + One-Call Carrier Transfer**:
Given elected sub-ball nodes `(node₀, node₁)` and positive weights `(wt₀, wt₁)` (zero `cbk`!):
1. Builds dummy standard covers `(rawCov₀, src₀, layoutRaw₀)` & `(rawCov₁, src₁, layoutRaw₁)` via
   `charged_sitewise_native_velocities_with_center_radius` at `order = 0, p = 0, N = 0, C = 0`;
2. Enlarges BOTH covers with the universal maximal compact transport bodies
   `extraBody₀ a = closedBall c_i (4 * w₀) ∩ closedBall (src₀ a).center cut_rad₀` and
   `extraBody₁ k = closedBall c_j (4 * w₁) ∩ closedBall (src₁ k).center cut_rad₁` via Layer 3A
   `enlarge_chargedBufferedCover_for_transport`;
3. Defines totalized `rim.affine` registers `(φ_L, tune_L, ...)` and `(φ_R, tune_R, ...)` matching
   every mode's exact `R.packet.original` frequency and open-buffer phase (`rimAffineOfMat_eqOn_open_of_window`);
4. Transfers ANY W2 enlarged-cover carrier oracle (`hOracleCov`) + solving-ball affine germ
   guarantee (`hGermCov`) directly onto ANY transport primaries `(U_tr, P_tr, cover_tr_0, cover_tr_1)`
   on `live_L` (Band-0 coarse `e`) and `live_both` (two-band uniform fine `e + 2 * β`)! -/
theorem build_twoBand_enlarged_covers_and_rim_carriers
    {n h_dim : ℕ} {M : Type uM} {L : Type uL} {H₀ H₁ : L → Type*} {S BIdx F₁ : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {q : ℕ} (hMne : Nonempty M)
    (site : MixedPhysicalSite Reg L n M) (rim : MaterialPhaseCollar site.atlas site.window)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis BIdx ℝ F₁)
    (rates : MixedInverseRates) (budget : MaterialGridKernelCosts) (J stage : ℕ)
    (par : PhysicalFeedbackParameters n stage) (Δ : ℝ)
    (hSiteSmall : (site.scale : ℝ) ≤ 1)
    {own₀ own₁ : M → L} {met : S ≃L[ℝ] StrongDual ℝ S} {r₀ r₁ : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) (Hh := H₀ (own₀ xm)) site (own₀ xm) j₀ met
      (constRadialLaw H₀ (own₀ xm)) (constRadialBody H₀ (own₀ xm)) r₀ xm)
    (E₀ : ReachedGaussianPartition (H := H₀) (owner := own₀)
      (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) (Hh := H₁ (own₁ xm)) site (own₁ xm) j₀ met
      (constRadialLaw H₁ (own₁ xm)) (constRadialBody H₁ (own₁ xm)) r₁ xm)
    (E₁ : ReachedGaussianPartition (H := H₁) (owner := own₁)
      (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁)
    (sheets₀ slots₀ : ℕ) (hslots₀ : 0 < slots₀)
    (sheets₁ slots₁ : ℕ) (hslots₁ : 0 < slots₁)
    (step₀ step₁ : Pos)
    (hStep₀ : (step₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ par.β)
    (hStep₁ : (step₁ : ℝ) = Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)) * site.amplitude ^ par.β)
    (w₀ w₁ : Pos)
    (hWithin₀ : Real.sqrt (site.amplitude ^ blockExponent stage) ≤ (w₀ : ℝ))
    (hWithin₁ : Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)) ≤ (w₁ : ℝ))
    (hBumps₀ : ReachedGaussianPartition.PhysicalBumps (H := H₀) (owner := own₀)
      (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ w₀)
    (hWide₀ : ∀ i : ↥E₀.labels, 4 * (w₀ : ℝ) ≤ E₀.width i.val)
    (hBumps₁ : ReachedGaussianPartition.PhysicalBumps (H := H₁) (owner := own₁)
      (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ w₁)
    (hWide₁ : ∀ i : ↥E₁.labels, 4 * (w₁ : ℝ) ≤ E₁.width i.val)
    (hCoarseWin₁ : ∀ j : ↥E₁.labels,
      closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
      (site.chart (own₁ j.val)).symm '' closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ site.window (own₁ j.val))
    (hStepFit₀ : ∀ i : ↥E₀.labels, Real.sqrt (n : ℝ) * (step₀ : ℝ) ≤ E₀.width i.val)
    (hStepFit₁ : ∀ i : ↥E₁.labels, Real.sqrt (n : ℝ) * (step₁ : ℝ) ≤ E₁.width i.val)
    (hCntPos₀ : ∀ i : ↥E₀.labels, 0 < (R₀ i.val).packet.count)
    (hCntPos₁ : ∀ i : ↥E₁.labels, 0 < (R₁ i.val).packet.count)
    (hCntLe₀ : ∀ i : ↥E₀.labels, (R₀ i.val).packet.count ≤ sheets₀)
    (hCntLe₁ : ∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ sheets₁)
    (hCut₀ : ∀ i : ↥E₀.labels, (R₀ i.val).ground.cut = physicalGroundCutoff n)
    (hCut₁ : ∀ i : ↥E₁.labels, (R₁ i.val).ground.cut = physicalGroundCutoff n)
    (rate₀ value₀ rate₁ value₁ : ℝ) (hRate₀ : 0 < rate₀) (hRate₁ : 0 < rate₁)
    (hEarly₀ : ∀ i : ↥E₀.labels, (R₀ i.val).packet.PolynomialGaussianBounds r₀ rate₀ value₀)
    (hEarly₁ : ∀ i : ↥E₁.labels, (R₁ i.val).packet.PolynomialGaussianBounds r₁ rate₁ value₁)
    (hAdm₀ : ∀ i a, ReachedGaussianPartition.admitsBand (H := H₀) (owner := own₀)
      (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ 0 par (blockExponent stage) site.amplitude i a)
    (hAdm₁ : ∀ i a, ReachedGaussianPartition.admitsBand (H := H₁) (owner := own₁)
      (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ 0 par (blockExponent stage + 2 * par.β) site.amplitude i a)
    (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
    (shape₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
    (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
    (shape₁ : ∀ i, (R₁ i.val).packet.arity = fun j => arity₁ i j + 1)
    (node₀ : ∀ v : (Σ i : ↥E₀.labels, ReachedGaussianPartition.chargedGridIndex (H := H₀) (owner := own₀)
      (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ i step₀),
      Fin slots₀ → ↥(radialMomentBody (arity₀ v.1)))
    (weight₀ : ∀ v : (Σ i : ↥E₀.labels, ReachedGaussianPartition.chargedGridIndex (H := H₀) (owner := own₀)
      (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ i step₀),
      Fin slots₀ → ℝ)
    (hpos₀ : ∀ v j, 0 < weight₀ v j) (htot₀ : ∀ v, ∑ j, weight₀ v j = 1)
    (node₁ : ∀ v : (Σ i : ↥E₁.labels, ReachedGaussianPartition.chargedGridIndex (H := H₁) (owner := own₁)
      (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ i step₁),
      Fin slots₁ → ↥(radialMomentBody (arity₁ v.1)))
    (weight₁ : ∀ v : (Σ i : ↥E₁.labels, ReachedGaussianPartition.chargedGridIndex (H := H₁) (owner := own₁)
      (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ i step₁),
      Fin slots₁ → ℝ)
    (hpos₁ : ∀ v j, 0 < weight₁ v j) (htot₁ : ∀ v, ∑ j, weight₁ v j = 1)
    (other : Reg → M → ℝ) (later : Reg → ℝ)
    (O_cell : L → (Fin n → ℤ) → Set (E n)) (c_cell : L → (Fin n → ℤ) → E n) (r_cell : ℝ) (hrCell : 0 ≤ r_cell)
    (Live : L → (Fin n → ℤ) → Prop) :
    let d₀ : Pos := ⟨Real.sqrt (site.amplitude ^ blockExponent stage),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive (blockExponent stage))⟩
    let d₁ : Pos := ⟨Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive (blockExponent stage + 2 * par.β))⟩
    let index₀ := fun i : ↥E₀.labels =>
      (Fintype.equivFin (ReachedGaussianPartition.chargedGridIndex (H := H₀) (owner := own₀)
        (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ i step₀)).symm
    let index₁ := fun i : ↥E₁.labels =>
      (Fintype.equivFin (ReachedGaussianPartition.chargedGridIndex (H := H₁) (owner := own₁)
        (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ i step₁)).symm
    let packets₀ := fun v : (Σ i : ↥E₀.labels, ReachedGaussianPartition.chargedGridIndex (H := H₀) (owner := own₀)
        (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ i step₀) =>
      radialFixedMomentPacket_of_subBall_weights hslots₀ (node₀ v) (weight₀ v) (hpos₀ v) (htot₀ v)
    let packets₁ := fun v : (Σ i : ↥E₁.labels, ReachedGaussianPartition.chargedGridIndex (H := H₁) (owner := own₁)
        (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ i step₁) =>
      radialFixedMomentPacket_of_subBall_weights hslots₁ (node₁ v) (weight₁ v) (hpos₁ v) (htot₁ v)
    let atoms₀ := fun i l => ReachedGaussianPartition.radialSiteMomentAtoms (H := H₀) (owner := own₀)
      R₀ E₀ 0 i (arity₀ i) (shape₀ i) (packets₀ ⟨i, index₀ i l⟩)
    let atoms₁ := fun i l => ReachedGaussianPartition.radialSiteMomentAtoms (H := H₁) (owner := own₁)
      R₁ E₁ 0 i (arity₁ i) (shape₁ i) (packets₁ ⟨i, index₁ i l⟩)
    let prim₀ := fun i => ReachedGaussianPartition.chargedGridPrimary (H := H₀) (owner := own₀)
      (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ 0 0 0 par (Or.inl rfl) i d₀ step₀
    let prim₁ := fun i => ReachedGaussianPartition.chargedGridPrimary (H := H₁) (owner := own₁)
      (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ 0 0 0 par (Or.inr rfl) i d₁ step₁
    let U₀ : MixedPhysicalWeight Reg n M := ⟨originalSiteLatticeWeight atoms₀ prim₀ (fun _ => (d₀ : ℝ) ^ 2), sampledPrimaryLabel⟩
    let P₀ : MixedPhysicalWeight Reg n M := ⟨originalSiteLatticeWeight atoms₁ prim₁ (fun _ => (d₁ : ℝ) ^ 2),
      fun k => Finsupp.single (.inr k.val) 1⟩
    let room₀ := fun l : Fin U₀.weight.count =>
      ((Fintype.equivFin (Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (ReachedGaussianPartition.chargedGridIndex
        (H := H₀) (owner := own₀) (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ i step₀))),
        Fin 1 × Fin slots₀)).symm l).1.1
    let room₁ := fun l : Fin P₀.weight.count =>
      ((Fintype.equivFin (Σ q : (Σ i : ↥E₁.labels, Fin (Fintype.card (ReachedGaussianPartition.chargedGridIndex
        (H := H₁) (owner := own₁) (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ i step₁))),
        Fin 1 × Fin slots₁)).symm l).1.1
    let pick₀ := fun l : Fin U₀.weight.count =>
      index₀ (room₀ l) ((Fintype.equivFin (Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (ReachedGaussianPartition.chargedGridIndex
        (H := H₀) (owner := own₀) (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ i step₀))),
        Fin 1 × Fin slots₀)).symm l).1.2
    let pick₁ := fun l : Fin P₀.weight.count =>
      index₁ (room₁ l) ((Fintype.equivFin (Σ q : (Σ i : ↥E₁.labels, Fin (Fintype.card (ReachedGaussianPartition.chargedGridIndex
        (H := H₁) (owner := own₁) (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ i step₁))),
        Fin 1 × Fin slots₁)).symm l).1.2
    let slot₀ := fun l : Fin U₀.weight.count =>
      ((Fintype.equivFin (Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (ReachedGaussianPartition.chargedGridIndex
        (H := H₀) (owner := own₀) (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ i step₀))),
        Fin 1 × Fin slots₀)).symm l).2.2
    let slot₁ := fun l : Fin P₀.weight.count =>
      ((Fintype.equivFin (Σ q : (Σ i : ↥E₁.labels, Fin (Fintype.card (ReachedGaussianPartition.chargedGridIndex
        (H := H₁) (owner := own₁) (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ i step₁))),
        Fin 1 × Fin slots₁)).symm l).2.2
    (∀ (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
       (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site)
       (hSrc₁ : ∀ k, (src₁ k).source = own₁ (room₁ k).val),
       ∀ (cover₀ : MixedPrimaryCover
           (site.withMaterialPhases
             (twoPartitionPhaseRegister src₀
               (twoPartitionWideBand1Phase (Hh := H₁) (owner₁ := own₁)
                 (laws := constRadialLaw H₁) (bodies := constRadialBody H₁) R₁ E₁ src₁ room₁ w₀ hCoarseWin₁ hSrc₁)
               other)
             (twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later)) U₀)
         (cover₁ : MixedPrimaryCover
           (site.withMaterialPhases
             (twoPartitionPhaseRegister src₀
               (twoPartitionWideBand1Phase (Hh := H₁) (owner₁ := own₁)
                 (laws := constRadialLaw H₁) (bodies := constRadialBody H₁) R₁ E₁ src₁ room₁ w₀ hCoarseWin₁ hSrc₁)
               other)
             (twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later)) P₀),
         ReachedGaussianPartition.ChargedBufferedLayout (H := H₀) (owner := own₀)
           (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ cover₀ src₀
           (ReachedGaussianPartition.chargedGridPhaseData (H := H₀) (owner := own₀)
             (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ 0 step₀ (d₀ : ℝ) atoms₀) room₀ →
         ReachedGaussianPartition.ChargedBufferedLayout (H := H₁) (owner := own₁)
           (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ cover₁ src₁
           (ReachedGaussianPartition.chargedGridPhaseData (H := H₁) (owner := own₁)
             (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ 0 step₁ (d₁ : ℝ) atoms₁) room₁ →
         (∀ a, cover₀.body a ⊆ closedBall (src₀ a).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / site.amplitude ^ par.β)))) →
         (∀ k, cover₁.body k ⊆ closedBall (src₁ k).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β)))) →
         (∀ a, (src₀ a).center = physicalLatticeSite (step₀ : ℝ) (pick₀ a).2.val ∧ ‖(src₀ a).frequency‖ ≤ value₀) →
         (∀ k, (src₁ k).center = physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val ∧ ‖(src₁ k).frequency‖ ≤ value₁) →
         ∀ (o : L) (idx : Fin n → ℤ), Live o idx →
           (∀ (m : Reg →₀ ℤ),
             m.support ⊆
               fourierCellPrimaryPalette
                 (site.withMaterialPhases
                   (twoPartitionPhaseRegister src₀
                     (twoPartitionWideBand1Phase (Hh := H₁) (owner₁ := own₁)
                       (laws := constRadialLaw H₁) (bodies := constRadialBody H₁) R₁ E₁ src₁ room₁ w₀ hCoarseWin₁ hSrc₁)
                     other)
                   (twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later)) U₀ cover₀ o (O_cell o idx) ∪
               fourierCellPrimaryPalette
                 (site.withMaterialPhases
                   (twoPartitionPhaseRegister src₀
                     (twoPartitionWideBand1Phase (Hh := H₁) (owner₁ := own₁)
                       (laws := constRadialLaw H₁) (bodies := constRadialBody H₁) R₁ E₁ src₁ room₁ w₀ hCoarseWin₁ hSrc₁)
                     other)
                   (twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later)) P₀ cover₁ o (O_cell o idx) →
             (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
             Nonempty (MaterialGridCarrierSource (q := q)
               (site.withMaterialPhases
                 (twoPartitionPhaseRegister src₀
                   (twoPartitionWideBand1Phase (Hh := H₁) (owner₁ := own₁)
                     (laws := constRadialLaw H₁) (bodies := constRadialBody H₁) R₁ E₁ src₁ room₁ w₀ hCoarseWin₁ hSrc₁)
                   other)
                 (twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later))
               j₀ dual basis rates budget J o m (c_cell o idx) r_cell (blockExponent stage + 2 * par.β) Δ) ∧
             (m.support ⊆
               fourierCellPrimaryPalette
                 (site.withMaterialPhases
                   (twoPartitionPhaseRegister src₀
                     (twoPartitionWideBand1Phase (Hh := H₁) (owner₁ := own₁)
                       (laws := constRadialLaw H₁) (bodies := constRadialBody H₁) R₁ E₁ src₁ room₁ w₀ hCoarseWin₁ hSrc₁)
                     other)
                   (twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later)) U₀ cover₀ o (O_cell o idx) →
               Nonempty (MaterialGridCarrierSource (q := q)
                 (site.withMaterialPhases
                   (twoPartitionPhaseRegister src₀
                     (twoPartitionWideBand1Phase (Hh := H₁) (owner₁ := own₁)
                       (laws := constRadialLaw H₁) (bodies := constRadialBody H₁) R₁ E₁ src₁ room₁ w₀ hCoarseWin₁ hSrc₁)
                     other)
                   (twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later))
                 j₀ dual basis rates budget J o m (c_cell o idx) r_cell (blockExponent stage) Δ))) ∧
           (∀ (m : Reg →₀ ℤ),
             m.support ⊆
               fourierCellPrimaryPalette
                 (site.withMaterialPhases
                   (twoPartitionPhaseRegister src₀
                     (twoPartitionWideBand1Phase (Hh := H₁) (owner₁ := own₁)
                       (laws := constRadialLaw H₁) (bodies := constRadialBody H₁) R₁ E₁ src₁ room₁ w₀ hCoarseWin₁ hSrc₁)
                     other)
                   (twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later)) U₀ cover₀ o (O_cell o idx) ∪
               fourierCellPrimaryPalette
                 (site.withMaterialPhases
                   (twoPartitionPhaseRegister src₀
                     (twoPartitionWideBand1Phase (Hh := H₁) (owner₁ := own₁)
                       (laws := constRadialLaw H₁) (bodies := constRadialBody H₁) R₁ E₁ src₁ room₁ w₀ hCoarseWin₁ hSrc₁)
                     other)
                   (twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later)) P₀ cover₁ o (O_cell o idx) →
             ∀ l ∈ m.support,
             ∀ z ∈ closedBall (c_cell o idx) r_cell,
               z ∈ (site.chart o).target ∧
               ((∃ u : Fin U₀.weight.count, l = .inl u.val ∧
                   (site.chart o).symm z ∈ site.window (src₀ u).source ∧
                   ((site.withMaterialPhases
                     (twoPartitionPhaseRegister src₀
                       (twoPartitionWideBand1Phase (Hh := H₁) (owner₁ := own₁)
                         (laws := constRadialLaw H₁) (bodies := constRadialBody H₁) R₁ E₁ src₁ room₁ w₀ hCoarseWin₁ hSrc₁)
                       other)
                     (twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later)).phase o l =ᶠ[𝓝 z]
                     fun y => (src₀ u).frequency ((src₀ u).chart ((site.chart o).symm y) - (src₀ u).center))) ∨
                 (∃ k : Fin P₀.weight.count, l = .inr k.val ∧
                   (site.chart o).symm z ∈ site.window (src₁ k).source ∧
                   ((site.withMaterialPhases
                     (twoPartitionPhaseRegister src₀
                       (twoPartitionWideBand1Phase (Hh := H₁) (owner₁ := own₁)
                         (laws := constRadialLaw H₁) (bodies := constRadialBody H₁) R₁ E₁ src₁ room₁ w₀ hCoarseWin₁ hSrc₁)
                       other)
                     (twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later)).phase o l =ᶠ[𝓝 z]
                     fun y => (src₁ k).frequency ((src₁ k).chart ((site.chart o).symm y) - (src₁ k).center)))))) →
    ∃ (hPos₀ : 0 < U₀.weight.count) (hPos₁ : 0 < P₀.weight.count)
      (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
      (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site),
      -- Exact source, center & frequency match for every Band-0 and Band-1 slot
      (∀ u : Fin U₀.weight.count,
        (src₀ u).source = own₀ (room₀ u).val ∧
        (src₀ u).center = physicalLatticeSite (step₀ : ℝ) (pick₀ u).2.val ∧
        (src₀ u).frequency =
          ((R₀ (room₀ u).val).packet.original (pick₀ u).1).frequency
            (physicalLatticeSite (step₀ : ℝ) (pick₀ u).2.val,
             ((R₀ (room₀ u).val).packet.original (pick₀ u).1).offset (physicalLatticeSite (step₀ : ℝ) (pick₀ u).2.val) +
               (R₀ (room₀ u).val).packet.samplingRadius •
                 ((R₀ (room₀ u).val).packet.key (pick₀ u).1
                   (radialMomentCommonRead (R₀ (room₀ u).val).packet.sheet (R₀ (room₀ u).val).packet.arity
                     (arity₀ (room₀ u)) (shape₀ (room₀ u)) (node₀ ⟨room₀ u, pick₀ u⟩ (slot₀ u)))).val) ∧
        rimPhaseLeft rim hPos₀ src₀ (.inl u.val) = rimAffineOfMat rim (src₀ u)) ∧
      (∀ k : Fin P₀.weight.count,
        (src₁ k).source = own₁ (room₁ k).val ∧
        (src₁ k).center = physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val ∧
        (src₁ k).frequency =
          ((R₁ (room₁ k).val).packet.original (pick₁ k).1).frequency
            (physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val,
             ((R₁ (room₁ k).val).packet.original (pick₁ k).1).offset (physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val) +
               (R₁ (room₁ k).val).packet.samplingRadius •
                 ((R₁ (room₁ k).val).packet.key (pick₁ k).1
                   (radialMomentCommonRead (R₁ (room₁ k).val).packet.sheet (R₁ (room₁ k).val).packet.arity
                     (arity₁ (room₁ k)) (shape₁ (room₁ k)) (node₁ ⟨room₁ k, pick₁ k⟩ (slot₁ k)))).val) ∧
        rimPhaseLeft rim hPos₁ src₁ (.inl k.val) = rimAffineOfMat rim (src₁ k)) ∧
      -- One-call carrier transfer for ANY transport primaries `(U_tr, P_tr)` inside the universal compact bodies
      (∀ {U_tr P_tr : MixedPhysicalWeight Reg n M}
        (cover_tr_0 : MixedPrimaryCover (rimLiveLeft site rim hPos₀ src₀ d₀) U_tr)
        (cover_tr_1 : MixedPrimaryCover (rimLiveBoth site rim hPos₀ hPos₁ src₀ src₁ d₀ d₁) P_tr)
        (emb₀ : Fin U_tr.weight.count → Fin U₀.weight.count)
        (hSrc₀ : ∀ u, cover_tr_0.source u = own₀ (room₀ (emb₀ u)).val)
        (hPrim₀ : ∀ u, cover_tr_0.primary u = .inl (emb₀ u).val)
        (hBody₀ : ∀ u, cover_tr_0.body u ⊆
          closedBall (R₀ (room₀ (emb₀ u)).val).center (4 * (w₀ : ℝ)) ∩
          closedBall (src₀ (emb₀ u)).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / site.amplitude ^ par.β))))
        (emb₁ : Fin P_tr.weight.count → Fin P₀.weight.count)
        (hSrc₁ : ∀ v, cover_tr_1.source v = own₁ (room₁ (emb₁ v)).val)
        (hPrim₁ : ∀ v, cover_tr_1.primary v = .inr (emb₁ v).val)
        (hBody₁ : ∀ v, cover_tr_1.body v ⊆
          closedBall (R₁ (room₁ (emb₁ v)).val).center (4 * (w₁ : ℝ)) ∩
          closedBall (src₁ (emb₁ v)).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β)))),
        ∀ (o : L) (idx : Fin n → ℤ), Live o idx →
          (∀ (m : Reg →₀ ℤ),
            m.support ⊆ fourierCellPrimaryPalette (rimLiveLeft site rim hPos₀ src₀ d₀) U_tr cover_tr_0 o (O_cell o idx) →
            (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) (rimLiveLeft site rim hPos₀ src₀ d₀) j₀ dual basis rates budget J o m
              (c_cell o idx) r_cell (blockExponent stage) Δ)) ∧
          (∀ (m : Reg →₀ ℤ),
            m.support ⊆
              fourierCellPrimaryPalette (rimLiveBoth site rim hPos₀ hPos₁ src₀ src₁ d₀ d₁) U_tr
                (mixedPrimaryCoverCastLive cover_tr_0) o (O_cell o idx) ∪
              fourierCellPrimaryPalette (rimLiveBoth site rim hPos₀ hPos₁ src₀ src₁ d₀ d₁) P_tr
                cover_tr_1 o (O_cell o idx) →
            (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) (rimLiveBoth site rim hPos₀ hPos₁ src₀ src₁ d₀ d₁) j₀ dual basis rates budget J o m
              (c_cell o idx) r_cell (blockExponent stage + 2 * par.β) Δ))) := by
  intro d₀ d₁ index₀ index₁ packets₀ packets₁ atoms₀ atoms₁ prim₀ prim₁ U₀ P₀
    room₀ room₁ pick₀ pick₁ slot₀ slot₁ hW2All
  let lay₀ := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (ReachedGaussianPartition.chargedGridIndex
    (H := H₀) (owner := own₀) (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ i step₀))),
    Fin 1 × Fin slots₀
  let lay₁ := Σ q : (Σ i : ↥E₁.labels, Fin (Fintype.card (ReachedGaussianPartition.chargedGridIndex
    (H := H₁) (owner := own₁) (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ i step₁))),
    Fin 1 × Fin slots₁
  -- 1. Prove `0 < U₀.weight.count` and `0 < P₀.weight.count` from `Nonempty M`
  let x₀ : M := Classical.choice hMne
  have hPos₀ : 0 < U₀.weight.count := by
    obtain ⟨y₀, hy₀, _⟩ := E₀.covers x₀
    let i₀ : ↥E₀.labels := ⟨y₀, hy₀⟩
    obtain ⟨m₀, hm₀⟩ := physicalLatticeSites_closedBall_nonempty (R₀ i₀.val).center step₀ (hStepFit₀ i₀)
    have hNeG : Nonempty (ReachedGaussianPartition.chargedGridIndex (H := H₀) (owner := own₀)
        (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ i₀ step₀) :=
      ⟨(⟨0, hCntPos₀ i₀⟩, ⟨m₀, hm₀⟩)⟩
    have hCardPos : 0 < Fintype.card (ReachedGaussianPartition.chargedGridIndex (H := H₀) (owner := own₀)
        (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ i₀ step₀) :=
      @Fintype.card_pos _ _ hNeG
    exact @Fintype.card_pos _ _ ⟨⟨⟨i₀, ⟨0, hCardPos⟩⟩, 0, ⟨0, hslots₀⟩⟩⟩
  have hPos₁ : 0 < P₀.weight.count := by
    obtain ⟨y₁, hy₁, _⟩ := E₁.covers x₀
    let i₁ : ↥E₁.labels := ⟨y₁, hy₁⟩
    obtain ⟨m₁, hm₁⟩ := physicalLatticeSites_closedBall_nonempty (R₁ i₁.val).center step₁ (hStepFit₁ i₁)
    have hNeG : Nonempty (ReachedGaussianPartition.chargedGridIndex (H := H₁) (owner := own₁)
        (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ i₁ step₁) :=
      ⟨(⟨0, hCntPos₁ i₁⟩, ⟨m₁, hm₁⟩)⟩
    have hCardPos : 0 < Fintype.card (ReachedGaussianPartition.chargedGridIndex (H := H₁) (owner := own₁)
        (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ i₁ step₁) :=
      @Fintype.card_pos _ _ hNeG
    exact @Fintype.card_pos _ _ ⟨⟨⟨i₁, ⟨0, hCardPos⟩⟩, 0, ⟨0, hslots₁⟩⟩⟩
  -- 2. Construct dummy standard covers `(rawCov₀, src₀, layoutRaw₀)` & `(rawCov₁, src₁, layoutRaw₁)`
  have hRaw₀ :=
    ReachedGaussianPartition.charged_sitewise_native_velocities_with_center_radius (H := H₀) (owner := own₀)
      (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ 0 0 0 sheets₀ slots₀ 0 par
      (Or.inl rfl) site.small step₀ hStep₀ w₀ hWithin₀ hBumps₀ hSiteSmall hCntLe₀ hCut₀
      rate₀ value₀ hRate₀ hEarly₀ hAdm₀ atoms₀ (fun _ _ => le_rfl) other later
  apply Exists.elim hRaw₀
  intro rawCov₀ hRaw₀S
  apply Exists.elim hRaw₀S.2.2
  intro src₀ hRaw₀SS
  have layoutRaw₀ := hRaw₀SS.1
  have smallBody₀ := hRaw₀SS.2.1
  have rows₀ := hRaw₀SS.2.2
  have hRaw₁ :=
    ReachedGaussianPartition.charged_sitewise_native_velocities_with_center_radius (H := H₁) (owner := own₁)
      (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ 0 0 0 sheets₁ slots₁ 0 par
      (Or.inr rfl) site.small step₁ hStep₁ w₁ hWithin₁ hBumps₁ hSiteSmall hCntLe₁ hCut₁
      rate₁ value₁ hRate₁ hEarly₁ hAdm₁ atoms₁ (fun _ _ => le_rfl) other later
  apply Exists.elim hRaw₁
  intro rawCov₁ hRaw₁S
  apply Exists.elim hRaw₁S.2.2
  intro src₁ hRaw₁SS
  have layoutRaw₁ := hRaw₁SS.1
  have smallBody₁ := hRaw₁SS.2.1
  have rows₁ := hRaw₁SS.2.2
  -- Align `chargedGridRoom` / `Fintype.equivFin` with `room₀`/`pick₀`/`slot₀` without unfolding `Fintype.equivFin`
  have hRoom₀Eq :
      ReachedGaussianPartition.chargedGridRoom (H := H₀) (owner := own₀)
        (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ 0 step₀ atoms₀ = room₀ := by
    funext a
    unfold ReachedGaussianPartition.chargedGridRoom
    exact congrArg (fun q : lay₀ => q.1.1) (equivFin_symm_eq_of_val (α := lay₀) _ _ a a rfl)
  have hRoom₁Eq :
      ReachedGaussianPartition.chargedGridRoom (H := H₁) (owner := own₁)
        (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ 0 step₁ atoms₁ = room₁ := by
    funext k
    unfold ReachedGaussianPartition.chargedGridRoom
    exact congrArg (fun q : lay₁ => q.1.1) (equivFin_symm_eq_of_val (α := lay₁) _ _ k k rfl)
  have hLayoutRaw₀ : ReachedGaussianPartition.ChargedBufferedLayout (H := H₀) (owner := own₀)
      (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ rawCov₀ src₀
      (ReachedGaussianPartition.chargedGridPhaseData (H := H₀) (owner := own₀)
        (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ 0 step₀ (d₀ : ℝ) atoms₀) room₀ := by
    simpa only [hRoom₀Eq] using layoutRaw₀
  have hLayoutRaw₁ : ReachedGaussianPartition.ChargedBufferedLayout (H := H₁) (owner := own₁)
      (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ rawCov₁ src₁
      (ReachedGaussianPartition.chargedGridPhaseData (H := H₁) (owner := own₁)
        (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ 0 step₁ (d₁ : ℝ) atoms₁) room₁ := by
    simpa only [hRoom₁Eq] using layoutRaw₁
  have hCenter₀ (u : Fin U₀.weight.count) :
      (src₀ u).center = physicalLatticeSite (step₀ : ℝ) (pick₀ u).2.val := by
    have h1 := (rows₀ u).2.2.1
    have hEq := equivFin_symm_eq_of_val (α := lay₀) _ _ u u rfl
    exact h1.trans (congrArg (fun q : lay₀ =>
      physicalLatticeSite (step₀ : ℝ) ((Fintype.equivFin (ReachedGaussianPartition.chargedGridIndex (H := H₀)
        (owner := own₀) (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ q.1.1 step₀)).symm q.1.2).2.val) hEq)
  have hCenter₁ (k : Fin P₀.weight.count) :
      (src₁ k).center = physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val := by
    have h1 := (rows₁ k).2.2.1
    have hEq := equivFin_symm_eq_of_val (α := lay₁) _ _ k k rfl
    exact h1.trans (congrArg (fun q : lay₁ =>
      physicalLatticeSite (step₁ : ℝ) ((Fintype.equivFin (ReachedGaussianPartition.chargedGridIndex (H := H₁)
        (owner := own₁) (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ q.1.1 step₁)).symm q.1.2).2.val) hEq)
  have hRawSrc₀ (u : Fin U₀.weight.count) : rawCov₀.source u = own₀ (room₀ u).val := by
    have h1 := (rows₀ u).1
    have hEq := equivFin_symm_eq_of_val (α := lay₀) _ _ u u rfl
    exact h1.trans (congrArg (fun q : lay₀ => own₀ q.1.1.val) hEq)
  have hRawSrc₁ (k : Fin P₀.weight.count) : rawCov₁.source k = own₁ (room₁ k).val := by
    have h1 := (rows₁ k).1
    have hEq := equivFin_symm_eq_of_val (α := lay₁) _ _ k k rfl
    exact h1.trans (congrArg (fun q : lay₁ => own₁ q.1.1.val) hEq)
  have hSrc₁Std : ∀ k, (src₁ k).source = own₁ (room₁ k).val := fun k => (hLayoutRaw₁.2 k).1
  let phase₁ := twoPartitionWideBand1Phase (Hh := H₁) (owner₁ := own₁)
    (laws := constRadialLaw H₁) (bodies := constRadialBody H₁) R₁ E₁ src₁ room₁ w₀ hCoarseWin₁ hSrc₁Std
  let phaseW2 := twoPartitionPhaseRegister src₀ phase₁ other
  let wavesW2 := twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later
  let instW2 := site.withMaterialPhases phaseW2 wavesW2
  -- 3. Enlarge BOTH covers via Layer 3A with the universal maximal compact transport bodies
  let cutRad₀ : ℝ := Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / site.amplitude ^ par.β))
  let cutRad₁ : ℝ := Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β))
  let extraBody₀ (a : Fin U₀.weight.count) : Set (E n) :=
    closedBall (R₀ (room₀ a).val).center (4 * (w₀ : ℝ)) ∩ closedBall (src₀ a).center cutRad₀
  let extraBody₁ (k : Fin P₀.weight.count) : Set (E n) :=
    closedBall (R₁ (room₁ k).val).center (4 * (w₁ : ℝ)) ∩ closedBall (src₁ k).center cutRad₁
  have hEn₀ :=
    enlarge_chargedBufferedCover_for_transport (Hh := H₀) (site := site) (installed := instW2) (owner := own₀)
      (laws := constRadialLaw H₀) (bodies := constRadialBody H₀)
      (fun _ => rfl) R₀ E₀ w₀ hBumps₀ hWide₀
      (U_std := U₀) (U_tgt := U₀) rfl (fun a => .inl a.val) (fun _ => rfl)
      rawCov₀ src₀ (ReachedGaussianPartition.chargedGridPhaseData (H := H₀) (owner := own₀)
        (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ 0 step₀ (d₀ : ℝ) atoms₀) room₀ hLayoutRaw₀
      cutRad₀ (fun a => by rw [(rows₀ a).2.2.1]; exact smallBody₀ a)
      extraBody₀ (fun a => (isCompact_closedBall _ _).inter_right isClosed_closedBall)
      (fun _ => inter_subset_left) (fun _ => inter_subset_right)
  apply Exists.elim hEn₀
  intro cover_en₀ hEn₀S
  have layout_en₀ := hEn₀S.1
  have hSmall_en₀ := hEn₀S.2.1
  have hSrc_en₀ := hEn₀S.2.2.1
  have hPrim_en₀ := hEn₀S.2.2.2.1
  have hExtra_en₀ := hEn₀S.2.2.2.2
  have hEn₁ :=
    enlarge_chargedBufferedCover_for_transport (Hh := H₁) (site := site) (installed := instW2) (owner := own₁)
      (laws := constRadialLaw H₁) (bodies := constRadialBody H₁)
      (fun _ => rfl) R₁ E₁ w₁ hBumps₁ hWide₁
      (U_std := ⟨P₀.weight, sampledPrimaryLabel⟩) (U_tgt := P₀) rfl (fun k => .inr k.val) (fun _ => rfl)
      rawCov₁ src₁ (ReachedGaussianPartition.chargedGridPhaseData (H := H₁) (owner := own₁)
        (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ 0 step₁ (d₁ : ℝ) atoms₁) room₁ hLayoutRaw₁
      cutRad₁ (fun k => by rw [(rows₁ k).2.2.1]; exact smallBody₁ k)
      extraBody₁ (fun k => (isCompact_closedBall _ _).inter_right isClosed_closedBall)
      (fun _ => inter_subset_left) (fun _ => inter_subset_right)
  apply Exists.elim hEn₁
  intro cover_en₁ hEn₁S
  have layout_en₁ := hEn₁S.1
  have hSmall_en₁ := hEn₁S.2.1
  have hSrc_en₁ := hEn₁S.2.2.1
  have hPrim_en₁ := hEn₁S.2.2.2.1
  have hExtra_en₁ := hEn₁S.2.2.2.2
  -- 4. Instantiate W2 carrier oracle + solving-ball affine germs on `(cover_en₀, cover_en₁)`
  have hW2Inst := hW2All src₀ src₁ hSrc₁Std cover_en₀ cover_en₁ layout_en₀ layout_en₁
    hSmall_en₀ hSmall_en₁
    (fun a => ⟨hCenter₀ a, (rows₀ a).2.2.2.2.1⟩)
    (fun k => ⟨hCenter₁ k, (rows₁ k).2.2.2.2.1⟩)
  -- 5. Exact frequency equality for every `src₀ u` and `src₁ k`
  have hFreq₀ (u : Fin U₀.weight.count) :
      (src₀ u).frequency =
        ((R₀ (room₀ u).val).packet.original (pick₀ u).1).frequency
          (physicalLatticeSite (step₀ : ℝ) (pick₀ u).2.val,
           ((R₀ (room₀ u).val).packet.original (pick₀ u).1).offset (physicalLatticeSite (step₀ : ℝ) (pick₀ u).2.val) +
             (R₀ (room₀ u).val).packet.samplingRadius •
               ((R₀ (room₀ u).val).packet.key (pick₀ u).1
                 (radialMomentCommonRead (R₀ (room₀ u).val).packet.sheet (R₀ (room₀ u).val).packet.arity
                   (arity₀ (room₀ u)) (shape₀ (room₀ u)) (node₀ ⟨room₀ u, pick₀ u⟩ (slot₀ u)))).val) := by
    have h1 := (hLayoutRaw₀.1 u).2.2.2.1
    have hPhaseAt :
        (ReachedGaussianPartition.chargedGridPhaseData (H := H₀) (owner := own₀)
          (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ 0 step₀ (d₀ : ℝ) atoms₀ u).2.2 =
        (ReachedGaussianPartition.chargedGridPhaseAt (H := H₀) (owner := own₀)
          (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ 0 step₀ (d₀ : ℝ) atoms₀
          ((Fintype.equivFin lay₀).symm u)).2.2 := by
      unfold ReachedGaussianPartition.chargedGridPhaseData
      exact congrArg (fun q : lay₀ =>
        (ReachedGaussianPartition.chargedGridPhaseAt (H := H₀) (owner := own₀)
          (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ 0 step₀ (d₀ : ℝ) atoms₀ q).2.2)
        (equivFin_symm_eq_of_val (α := lay₀) _ _ u u rfl)
    have hAct : physicalLatticeSite (step₀ : ℝ) (pick₀ u).2.val ∈ (R₀ (room₀ u).val).active :=
      ((E₀.buffer (room₀ u).val).2.trans inter_subset_left)
        ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₀ _).mp (pick₀ u).2.property)
    have h2 :
        (ReachedGaussianPartition.chargedGridPhaseAt (H := H₀) (owner := own₀)
          (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ 0 step₀ (d₀ : ℝ) atoms₀
          ((Fintype.equivFin lay₀).symm u)).2.2 =
        (((ReachedGaussianPartition.gaussian (H := H₀) (owner := own₀)
          (law := constRadialLaw H₀) (body := constRadialBody H₀) R₀ E₀ 0 (room₀ u)).menu (pick₀ u).1).mark
          (radialMomentCommonRead (R₀ (room₀ u).val).packet.sheet (R₀ (room₀ u).val).packet.arity
            (arity₀ (room₀ u)) (shape₀ (room₀ u)) (node₀ ⟨room₀ u, pick₀ u⟩ (slot₀ u)))
          ((d₀ : ℝ), physicalLatticeSite (step₀ : ℝ) (pick₀ u).2.val)).frequency := rfl
    exact ((h1.trans hPhaseAt).trans h2).trans (room_gaussian_menu_frequency_eq (Hh := H₀) (owner := own₀)
      (laws := constRadialLaw H₀) (bodies := constRadialBody H₀) R₀ E₀ 0 (room₀ u) (pick₀ u).1 _ (d₀ : ℝ) hAct)
  have hFreq₁ (k : Fin P₀.weight.count) :
      (src₁ k).frequency =
        ((R₁ (room₁ k).val).packet.original (pick₁ k).1).frequency
          (physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val,
           ((R₁ (room₁ k).val).packet.original (pick₁ k).1).offset (physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val) +
             (R₁ (room₁ k).val).packet.samplingRadius •
               ((R₁ (room₁ k).val).packet.key (pick₁ k).1
                 (radialMomentCommonRead (R₁ (room₁ k).val).packet.sheet (R₁ (room₁ k).val).packet.arity
                   (arity₁ (room₁ k)) (shape₁ (room₁ k)) (node₁ ⟨room₁ k, pick₁ k⟩ (slot₁ k)))).val) := by
    have h1 := (hLayoutRaw₁.1 k).2.2.2.1
    have hPhaseAt :
        (ReachedGaussianPartition.chargedGridPhaseData (H := H₁) (owner := own₁)
          (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ 0 step₁ (d₁ : ℝ) atoms₁ k).2.2 =
        (ReachedGaussianPartition.chargedGridPhaseAt (H := H₁) (owner := own₁)
          (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ 0 step₁ (d₁ : ℝ) atoms₁
          ((Fintype.equivFin lay₁).symm k)).2.2 := by
      unfold ReachedGaussianPartition.chargedGridPhaseData
      exact congrArg (fun q : lay₁ =>
        (ReachedGaussianPartition.chargedGridPhaseAt (H := H₁) (owner := own₁)
          (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ 0 step₁ (d₁ : ℝ) atoms₁ q).2.2)
        (equivFin_symm_eq_of_val (α := lay₁) _ _ k k rfl)
    have hAct : physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val ∈ (R₁ (room₁ k).val).active :=
      ((E₁.buffer (room₁ k).val).2.trans inter_subset_left)
        ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₁ _).mp (pick₁ k).2.property)
    have h2 :
        (ReachedGaussianPartition.chargedGridPhaseAt (H := H₁) (owner := own₁)
          (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ 0 step₁ (d₁ : ℝ) atoms₁
          ((Fintype.equivFin lay₁).symm k)).2.2 =
        (((ReachedGaussianPartition.gaussian (H := H₁) (owner := own₁)
          (law := constRadialLaw H₁) (body := constRadialBody H₁) R₁ E₁ 0 (room₁ k)).menu (pick₁ k).1).mark
          (radialMomentCommonRead (R₁ (room₁ k).val).packet.sheet (R₁ (room₁ k).val).packet.arity
            (arity₁ (room₁ k)) (shape₁ (room₁ k)) (node₁ ⟨room₁ k, pick₁ k⟩ (slot₁ k)))
          ((d₁ : ℝ), physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val)).frequency := rfl
    exact ((h1.trans hPhaseAt).trans h2).trans (room_gaussian_menu_frequency_eq (Hh := H₁) (owner := own₁)
      (laws := constRadialLaw H₁) (bodies := constRadialBody H₁) R₁ E₁ 0 (room₁ k) (pick₁ k).1 _ (d₁ : ℝ) hAct)
  refine ⟨hPos₀, hPos₁, src₀, src₁, ?_, ?_, ?_⟩
  · intro u
    refine ⟨(hLayoutRaw₀.2 u).1, hCenter₀ u, hFreq₀ u, ?_⟩
    dsimp only [rimPhaseLeft]; rw [idxClamp_lt hPos₀ u]
  · intro k
    refine ⟨hSrc₁Std k, hCenter₁ k, hFreq₁ k, ?_⟩
    dsimp only [rimPhaseLeft]; rw [idxClamp_lt hPos₁ k]
  · intro U_tr P_tr cover_tr_0 cover_tr_1 emb₀ hSrcTr₀ hPrimTr₀ hBodyTr₀ emb₁ hSrcTr₁ hPrimTr₁ hBodyTr₁
      o idx hLive
    have hW2Cell := hW2Inst o idx hLive
    exact transport_twoBand_carriers_on_rim_affine (q := q) site rim j₀ dual basis rates budget J
      (U₀ := U₀) (P₀ := P₀)
      src₀ src₁ d₀ d₁ (blockExponent stage) par.β Δ phaseW2 wavesW2
      (fun a => if_pos a.isLt)
      (fun k => if_pos k.isLt)
      cover_en₀ cover_en₁ hPrim_en₀
      (rimPhaseLeft rim hPos₀ src₀)
      (rimPhaseLeft rim hPos₁ src₁)
      (fun _ => (d₀ : ℝ) ^ 2) (fun _ => (d₁ : ℝ) ^ 2)
      (fun a => by dsimp only [rimPhaseLeft]; rw [idxClamp_lt hPos₀ a])
      (fun k => by dsimp only [rimPhaseLeft]; rw [idxClamp_lt hPos₁ k])
      (fun _ => rfl) (fun _ => rfl)
      cover_tr_0 cover_tr_1 emb₀
      (fun u => (hPrimTr₀ u).trans (hPrim_en₀ (emb₀ u)).symm)
      (fun u => by
        have hSrcEq : cover_tr_0.source u = cover_en₀.source (emb₀ u) := by
          rw [hSrcTr₀ u, hSrc_en₀ (emb₀ u), finCongr_apply, Fin.cast_refl]
          exact (hRawSrc₀ (emb₀ u)).symm
        rw [hSrcEq]
        exact Set.image_mono ((hBodyTr₀ u).trans (hExtra_en₀ (emb₀ u))))
      emb₁
      (fun v => (hPrimTr₁ v).trans (hPrim_en₁ (emb₁ v)).symm)
      (fun v => by
        have hSrcEq : cover_tr_1.source v = cover_en₁.source (emb₁ v) := by
          rw [hSrcTr₁ v, hSrc_en₁ (emb₁ v), finCongr_apply, Fin.cast_refl]
          exact (hRawSrc₁ (emb₁ v)).symm
        rw [hSrcEq]
        exact Set.image_mono ((hBodyTr₁ v).trans (hExtra_en₁ (emb₁ v))))
      o (O_cell o idx) (c_cell o idx) r_cell hrCell hW2Cell.1 hW2Cell.2

end EnlargedCoversAndRimCarriers


end CriticalEmbedding.Feedback.Neon2MainSubBallJointElection
