import CriticalEmbedding.Coefficients.NativeAdmittedPositiveBandRemainder
import CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore
import CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue
import CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
import CriticalEmbedding.Feedback.Neon2TwoPartitionWidePhase
import CriticalEmbedding.Feedback.Neon2TwoPartitionOpenStrataCore
import CriticalEmbedding.Feedback.Neon2MainStageA
import CriticalEmbedding.Feedback.Neon2LeftRightPhases

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096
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

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

abbrev ecLay (Labels : Type*) (Grid : Labels → Type*) [∀ i, Fintype (Grid i)] (slots : ℕ) : Type _ :=
  Σ q : (Σ i : Labels, Fin (Fintype.card (Grid i))), Fin 1 × Fin slots

/-! ## Section 1: Admission, Nonempty Lattice Sites & Gaussian Menu Frequency Identification -/

section BasicRoomHelpers

universe uM uL

variable {n h_dim : ℕ} {M : Type uM} {L : Type uL} {Hh : L → Type*} {S : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => E n

omit [DecidableEq L] in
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

omit [DecidableEq L] in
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

attribute [local irreducible] Fintype.equivFin physicalLatticeSite primaryCutoffBody

omit [DecidableEq L] in
private theorem chargedGridPhaseAt_freq_eq
    {site : MixedPhysicalSite Reg L n M} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (owner xm) tensor metric
      (laws (owner xm)) (bodies (owner xm)) r xm)
    (E₀ : ReachedGaussianPartition R) (order : ℕ) (step : Pos) (d : ℝ)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (node : Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
      Fin 1 × Fin (atoms q.1 q.2).count)
    (hAct : physicalLatticeSite (step : ℝ)
        (((Fintype.equivFin (E₀.chargedGridIndex R node.1.1 step)).symm node.1.2).2.val) ∈
        (R node.1.1.val).active) :
    (E₀.chargedGridPhaseAt R order step d atoms node).2.2 =
      ((R node.1.1.val).packet.original
        (((Fintype.equivFin (E₀.chargedGridIndex R node.1.1 step)).symm node.1.2).1)).frequency
        (physicalLatticeSite (step : ℝ)
          (((Fintype.equivFin (E₀.chargedGridIndex R node.1.1 step)).symm node.1.2).2.val),
         ((R node.1.1.val).packet.original
           (((Fintype.equivFin (E₀.chargedGridIndex R node.1.1 step)).symm node.1.2).1)).offset
           (physicalLatticeSite (step : ℝ)
             (((Fintype.equivFin (E₀.chargedGridIndex R node.1.1 step)).symm node.1.2).2.val)) +
           (R node.1.1.val).packet.samplingRadius •
             ((R node.1.1.val).packet.key
               (((Fintype.equivFin (E₀.chargedGridIndex R node.1.1 step)).symm node.1.2).1)
               ((atoms node.1.1 node.1.2).point node.2.2)).val) :=
  room_gaussian_menu_frequency_eq R E₀ order node.1.1
    (((Fintype.equivFin (E₀.chargedGridIndex R node.1.1 step)).symm node.1.2).1)
    ((atoms node.1.1 node.1.2).point node.2.2)
    d hAct

end BasicRoomHelpers

attribute [local irreducible] Fintype.equivFin physicalLatticeSite primaryCutoffBody

/-! ## Section 3: Enlarged Covers, `rim.affine` Registers & One-Call Transport Carrier Transfer -/

universe uM uL

abbrev ecD {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    (site : MixedPhysicalSite Reg L n M) (e : ℝ) : Pos :=
  ⟨Real.sqrt (site.amplitude ^ e), Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩

abbrev ecAtoms {n h_dim : ℕ} {M : Type uM} {L : Type uL} {Hh : L → Type*} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite Reg L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {own : M → L} {met : S ≃L[ℝ] StrongDual ℝ S} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own xm) j₀ met
      (constRadialLaw Hh (own xm)) (constRadialBody Hh (own xm)) r xm)
    (E₀ : ReachedGaussianPartition R) {slots : ℕ} (hslots : 0 < slots) (step : Pos)
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (shape : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (node : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i step), Fin slots → radialMomentBody (arity v.1))
    (weight : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i step), Fin slots → ℝ)
    (hpos : ∀ v j, 0 < weight v j) (htot : ∀ v, ∑ j, weight v j = 1) :
    ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      OriginalAngularAtoms (E₀.gaussian R 0 i).law₀ :=
  fun i l => E₀.radialSiteMomentAtoms R 0 i (arity i) (shape i)
    (radialFixedMomentPacket_of_subBall_weights hslots
      (node ⟨i, (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l⟩)
      (weight ⟨i, (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l⟩)
      (hpos ⟨i, (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l⟩)
      (htot ⟨i, (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l⟩))

abbrev ecU0 {n h_dim : ℕ} {M : Type uM} {L : Type uL} {Hh : L → Type*} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (site : MixedPhysicalSite Reg L n M) {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    (stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    {own : M → L} {met : S ≃L[ℝ] StrongDual ℝ S} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own xm) j₀ met
      (constRadialLaw Hh (own xm)) (constRadialBody Hh (own xm)) r xm)
    (E₀ : ReachedGaussianPartition R) {slots : ℕ} (hslots : 0 < slots) (step : Pos)
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (shape : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (node : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i step), Fin slots → radialMomentBody (arity v.1))
    (weight : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i step), Fin slots → ℝ)
    (hpos : ∀ v j, 0 < weight v j) (htot : ∀ v, ∑ j, weight v j = 1) : MixedPhysicalWeight Reg n M :=
  ⟨originalSiteLatticeWeight (ecAtoms R E₀ hslots step arity shape node weight hpos htot)
    (fun i => E₀.chargedGridPrimary R 0 0 0 par (Or.inl rfl) i (ecD site (blockExponent stage)) step)
    (fun _ => (ecD site (blockExponent stage) : ℝ) ^ 2), sampledPrimaryLabel⟩

abbrev ecP0 {n h_dim : ℕ} {M : Type uM} {L : Type uL} {Hh : L → Type*} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (site : MixedPhysicalSite Reg L n M) {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    (stage : ℕ) (par : PhysicalFeedbackParameters n stage)
    {own : M → L} {met : S ≃L[ℝ] StrongDual ℝ S} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own xm) j₀ met
      (constRadialLaw Hh (own xm)) (constRadialBody Hh (own xm)) r xm)
    (E₁ : ReachedGaussianPartition R) {slots : ℕ} (hslots : 0 < slots) (step : Pos)
    (arity : ∀ i : ↥E₁.labels, Fin (R i.val).packet.count → ℕ)
    (shape : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (node : ∀ v : (Σ i : ↥E₁.labels, E₁.chargedGridIndex R i step), Fin slots → radialMomentBody (arity v.1))
    (weight : ∀ v : (Σ i : ↥E₁.labels, E₁.chargedGridIndex R i step), Fin slots → ℝ)
    (hpos : ∀ v j, 0 < weight v j) (htot : ∀ v, ∑ j, weight v j = 1) : MixedPhysicalWeight Reg n M :=
  ⟨originalSiteLatticeWeight (ecAtoms R E₁ hslots step arity shape node weight hpos htot)
    (fun i => E₁.chargedGridPrimary R 0 0 0 par (Or.inr rfl) i (ecD site (blockExponent stage + 2 * par.β)) step)
    (fun _ => (ecD site (blockExponent stage + 2 * par.β) : ℝ) ^ 2),
    fun k => Finsupp.single (.inr k.val) 1⟩

abbrev ecRoom {I : Type*} {G : I → Type*} [Fintype I] [∀ i, Fintype (G i)] {slots : ℕ}
    (l : Fin (Fintype.card (ecLay I G slots))) : I :=
  ((Fintype.equivFin (ecLay I G slots)).symm l).1.1

abbrev ecPick {I : Type*} {G : I → Type*} [Fintype I] [∀ i, Fintype (G i)] {slots : ℕ}
    (l : Fin (Fintype.card (ecLay I G slots))) : G (ecRoom l) :=
  (Fintype.equivFin (G (ecRoom l))).symm ((Fintype.equivFin (ecLay I G slots)).symm l).1.2

abbrev ecSlot {I : Type*} {G : I → Type*} [Fintype I] [∀ i, Fintype (G i)] {slots : ℕ}
    (l : Fin (Fintype.card (ecLay I G slots))) : Fin slots :=
  ((Fintype.equivFin (ecLay I G slots)).symm l).2.2

abbrev ecPhi {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    {site : MixedPhysicalSite Reg L n M} (rim : MaterialPhaseCollar site.atlas site.window)
    {cnt : ℕ} (hPos : 0 < cnt) (src : Fin cnt → FixedGaussianMaterial site) : Reg → M → ℝ :=
  fun k => rimAffineOfMat rim (src (idxClamp hPos (Sum.elim id id k)))

abbrev ecLiveL {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    (site : MixedPhysicalSite Reg L n M) (rim : MaterialPhaseCollar site.atlas site.window)
    (d₀ : Pos) {cnt : ℕ} (hPos : 0 < cnt) (src : Fin cnt → FixedGaussianMaterial site) :
    MixedPhysicalSite Reg L n M :=
  site.withMaterialPhases (ecPhi rim hPos src) (fun _ => (d₀ : ℝ) ^ 2)

abbrev ecLiveBoth {n : ℕ} {M : Type uM} {L : Type uL}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype L]
    (site : MixedPhysicalSite Reg L n M) (rim : MaterialPhaseCollar site.atlas site.window)
    (d₀ d₁ : Pos) {cnt₀ cnt₁ : ℕ} (hPos₀ : 0 < cnt₀) (hPos₁ : 0 < cnt₁)
    (src₀ : Fin cnt₀ → FixedGaussianMaterial site) (src₁ : Fin cnt₁ → FixedGaussianMaterial site) :
    MixedPhysicalSite Reg L n M :=
  site.withMaterialPhases
    (mergeLeftRightPhases (ecPhi rim hPos₀ src₀) (ecPhi rim hPos₁ src₁))
    (mergeLeftRightWaves (fun _ => (d₀ : ℝ) ^ 2) (fun _ => (d₁ : ℝ) ^ 2))

section EnlargedCoversAndRimCarriers


variable {n h_dim : ℕ} {M : Type uM} {L : Type uL} {H₀ H₁ : L → Type*} {S BIdx F₁ : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M

private theorem enlarge_chargedBufferedCover_self
    {n h_dim : ℕ} {M : Type uM} {L : Type uL}
    {Hh : L → Type*} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site installed : MixedPhysicalSite Reg L n M}
    (hChartEq : ∀ o, installed.chart o = site.chart o)
    {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {laws : ∀ i, Hh i → ∀ k, Measure (NativeMarkSource 96 k)}
    {bodies : ∀ i, Hh i → ∀ k, Set (NativeMarkSource 96 k)} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (owner xm) tensor metric
      (laws (owner xm)) (bodies (owner xm)) r xm)
    (E₀ : ReachedGaussianPartition R)
    (w : Pos) (bumps : E₀.PhysicalBumps R w)
    (hWide : ∀ i : ↥E₀.labels, 4 * (w : ℝ) ≤ E₀.width i.val)
    (U_src : MixedPhysicalWeight Reg n M)
    (lab_tgt : Fin U_src.weight.count → Reg →₀ ℤ)
    (prim : Fin U_src.weight.count → Reg)
    (hLab : ∀ a, lab_tgt a = Finsupp.single (prim a) 1)
    (cover_std : MixedPrimaryCover site U_src)
    (src : Fin U_src.weight.count → FixedGaussianMaterial site)
    (geom : Fin U_src.weight.count → L × E n × StrongDual ℝ (E n))
    (room : Fin U_src.weight.count → ↥E₀.labels)
    (layout_std : E₀.ChargedBufferedLayout R cover_std src geom room)
    (cut_rad : ℝ)
    (hStdBall : ∀ a, cover_std.body a ⊆ closedBall (src a).center cut_rad)
    (extraBody : Fin U_src.weight.count → Set (E n))
    (hExtraComp : ∀ a, IsCompact (extraBody a))
    (hExtraIn4 : ∀ a, extraBody a ⊆ closedBall (R (room a).val).center (4 * (w : ℝ)))
    (hExtraBall : ∀ a, extraBody a ⊆ closedBall (src a).center cut_rad) :
    ∃ cover_en : MixedPrimaryCover installed ⟨U_src.weight, lab_tgt⟩,
      E₀.ChargedBufferedLayout R cover_en src geom room ∧
      (∀ a, cover_en.body a ⊆ closedBall (src a).center cut_rad) ∧
      (∀ a, cover_en.source a = cover_std.source a) ∧
      (∀ a, cover_en.primary a = prim a) ∧
      (∀ a, extraBody a ⊆ cover_en.body a) :=
  enlarge_chargedBufferedCover_for_transport hChartEq R E₀ w bumps hWide
    (U_std := U_src) (U_tgt := ⟨U_src.weight, lab_tgt⟩) rfl prim hLab
    cover_std src geom room layout_std cut_rad hStdBall extraBody hExtraComp hExtraIn4 hExtraBall

private theorem enlarged_covers_rim_transfer
    {n q : ℕ} {M : Type uM} {L : Type uL}
    {S BIdx F₁ : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [DecidableEq L]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [Fintype BIdx] [DecidableEq BIdx]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (site : MixedPhysicalSite Reg L n M) (rim : MaterialPhaseCollar site.atlas site.window)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n))
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ (E n))) (basis : Module.Basis BIdx ℝ F₁)
    (rates : MixedInverseRates) (budget : MaterialGridKernelCosts) (J : ℕ)
    (stage : ℕ) (par : PhysicalFeedbackParameters n stage) (Δ : ℝ)
    (w₀ w₁ d₀ d₁ : Pos) (other : Reg → M → ℝ) (later : Reg → ℝ)
    (U₀ P₀ : MixedPhysicalWeight Reg n M)
    (hPos₀ : 0 < U₀.weight.count) (hPos₁ : 0 < P₀.weight.count)
    (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
    (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site)
    (phase₁ : Fin P₀.weight.count → M → ℝ)
    (roomOwn₀ : Fin U₀.weight.count → L) (roomOwn₁ : Fin P₀.weight.count → L)
    (roomCenter₀ : Fin U₀.weight.count → E n) (roomCenter₁ : Fin P₀.weight.count → E n)
    (cover_en₀ : MixedPrimaryCover (site.withMaterialPhases (twoPartitionPhaseRegister src₀ phase₁ other)
      (twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later)) U₀)
    (cover_en₁ : MixedPrimaryCover (site.withMaterialPhases (twoPartitionPhaseRegister src₀ phase₁ other)
      (twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later)) P₀)
    (hSrc_en₀ : ∀ a, cover_en₀.source a = roomOwn₀ a)
    (hPrim_en₀ : ∀ a, cover_en₀.primary a = .inl a.val)
    (hExtra_en₀ : ∀ a,
      closedBall (roomCenter₀ a) (4 * (w₀ : ℝ)) ∩
        closedBall (src₀ a).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / site.amplitude ^ par.β))) ⊆
      cover_en₀.body a)
    (hSrc_en₁ : ∀ k, cover_en₁.source k = roomOwn₁ k)
    (hPrim_en₁ : ∀ k, cover_en₁.primary k = .inr k.val)
    (hExtra_en₁ : ∀ k,
      closedBall (roomCenter₁ k) (4 * (w₁ : ℝ)) ∩
        closedBall (src₁ k).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β))) ⊆
      cover_en₁.body k)
    (Live : L → (Fin n → ℤ) → Prop) (O_cell : L → (Fin n → ℤ) → Set (E n))
    (c_cell : L → (Fin n → ℤ) → E n) (r_cell : ℝ) (hrCell : 0 ≤ r_cell)
    (hW2Inst :
      let phaseW2 := twoPartitionPhaseRegister src₀ phase₁ other
      let wavesW2 := twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later
      let instW2 := site.withMaterialPhases phaseW2 wavesW2
      ∀ (o : L) (idx : Fin n → ℤ), Live o idx →
        let pal₀ := fourierCellPrimaryPalette instW2 U₀ cover_en₀ o (O_cell o idx)
        let pal₁ := fourierCellPrimaryPalette instW2 P₀ cover_en₁ o (O_cell o idx)
        (∀ (m : Reg →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ →
          (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
          Nonempty (MaterialGridCarrierSource (q := q) instW2 j₀ dual basis rates budget J o m
            (c_cell o idx) r_cell (blockExponent stage + 2 * par.β) Δ) ∧
          (m.support ⊆ pal₀ →
            Nonempty (MaterialGridCarrierSource (q := q) instW2 j₀ dual basis rates budget J o m
              (c_cell o idx) r_cell (blockExponent stage) Δ))) ∧
        (∀ (m : Reg →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ → ∀ l ∈ m.support,
          ∀ z ∈ closedBall (c_cell o idx) r_cell,
            z ∈ (site.chart o).target ∧
            ((∃ u : Fin U₀.weight.count, l = .inl u.val ∧
                (site.chart o).symm z ∈ site.window (src₀ u).source ∧
                (instW2.phase o l =ᶠ[𝓝 z]
                  fun y => (src₀ u).frequency ((src₀ u).chart ((site.chart o).symm y) - (src₀ u).center))) ∨
              (∃ k : Fin P₀.weight.count, l = .inr k.val ∧
                (site.chart o).symm z ∈ site.window (src₁ k).source ∧
                (instW2.phase o l =ᶠ[𝓝 z]
                  fun y => (src₁ k).frequency ((src₁ k).chart ((site.chart o).symm y) - (src₁ k).center)))))) :
    let φ_L := fun k : Reg => rimAffineOfMat rim (src₀ (idxClamp hPos₀ (Sum.elim id id k)))
    let tune_L := fun _ : Reg => (d₀ : ℝ) ^ 2
    let φ_R := fun k : Reg => rimAffineOfMat rim (src₁ (idxClamp hPos₁ (Sum.elim id id k)))
    let tune_R := fun _ : Reg => (d₁ : ℝ) ^ 2
    let live_L := site.withMaterialPhases φ_L tune_L
    let live_both := site.withMaterialPhases (mergeLeftRightPhases φ_L φ_R) (mergeLeftRightWaves tune_L tune_R)
    ∀ {U_tr P_tr : MixedPhysicalWeight Reg n M}
      (cover_tr_0 : MixedPrimaryCover live_L U_tr)
      (cover_tr_1 : MixedPrimaryCover live_both P_tr)
      (emb₀ : Fin U_tr.weight.count → Fin U₀.weight.count)
      (_hSrc₀ : ∀ u, cover_tr_0.source u = roomOwn₀ (emb₀ u))
      (_hPrim₀ : ∀ u, cover_tr_0.primary u = .inl (emb₀ u).val)
      (_hBody₀ : ∀ u, cover_tr_0.body u ⊆
        closedBall (roomCenter₀ (emb₀ u)) (4 * (w₀ : ℝ)) ∩
        closedBall (src₀ (emb₀ u)).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / site.amplitude ^ par.β))))
      (emb₁ : Fin P_tr.weight.count → Fin P₀.weight.count)
      (_hSrc₁ : ∀ v, cover_tr_1.source v = roomOwn₁ (emb₁ v))
      (_hPrim₁ : ∀ v, cover_tr_1.primary v = .inr (emb₁ v).val)
      (_hBody₁ : ∀ v, cover_tr_1.body v ⊆
        closedBall (roomCenter₁ (emb₁ v)) (4 * (w₁ : ℝ)) ∩
        closedBall (src₁ (emb₁ v)).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β)))),
      let cover_tr_0_both : MixedPrimaryCover live_both U_tr :=
        { source := cover_tr_0.source, body := cover_tr_0.body, primary := cover_tr_0.primary,
          closed := cover_tr_0.closed, realBody := cover_tr_0.realBody, imagBody := cover_tr_0.imagBody,
          label := cover_tr_0.label, countRate := cover_tr_0.countRate, loss := cover_tr_0.loss, count := cover_tr_0.count }
      ∀ (o : L) (idx : Fin n → ℤ), Live o idx →
        let pal_tr_0_L := fourierCellPrimaryPalette live_L U_tr cover_tr_0 o (O_cell o idx)
        let pal_tr_0_B := fourierCellPrimaryPalette live_both U_tr cover_tr_0_both o (O_cell o idx)
        let pal_tr_1_B := fourierCellPrimaryPalette live_both P_tr cover_tr_1 o (O_cell o idx)
        (∀ (m : Reg →₀ ℤ), m.support ⊆ pal_tr_0_L → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
          Nonempty (MaterialGridCarrierSource (q := q) live_L j₀ dual basis rates budget J o m
            (c_cell o idx) r_cell (blockExponent stage) Δ)) ∧
        (∀ (m : Reg →₀ ℤ), m.support ⊆ pal_tr_0_B ∪ pal_tr_1_B → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
          Nonempty (MaterialGridCarrierSource (q := q) live_both j₀ dual basis rates budget J o m
            (c_cell o idx) r_cell (blockExponent stage + 2 * par.β) Δ)) := by
  intro φ_L tune_L φ_R tune_R live_L live_both U_tr P_tr cover_tr_0 cover_tr_1
    emb₀ hSrcTr₀ hPrimTr₀ hBodyTr₀ emb₁ hSrcTr₁ hPrimTr₁ hBodyTr₁ cover_tr_0_both o idx hLive
  have hW2Cell := hW2Inst o idx hLive
  exact transport_twoBand_carriers_on_rim_affine (q := q) site rim j₀ dual basis rates budget J
    src₀ src₁ d₀ d₁ (blockExponent stage) par.β Δ
    (twoPartitionPhaseRegister src₀ phase₁ other)
    (twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later)
    (fun a => by simp only [twoPartitionWaveRegister, a.isLt, ↓reduceIte])
    (fun k => by simp only [twoPartitionWaveRegister, k.isLt, ↓reduceIte])
    cover_en₀ cover_en₁ hPrim_en₀
    φ_L φ_R tune_L tune_R
    (fun a => by simp only [φ_L, Sum.elim_inl, id_eq, idxClamp_lt hPos₀ a])
    (fun k => by simp only [φ_R, Sum.elim_inl, id_eq, idxClamp_lt hPos₁ k])
    (fun _ => rfl) (fun _ => rfl)
    cover_tr_0 cover_tr_1 emb₀
    (fun u => (hPrimTr₀ u).trans (hPrim_en₀ (emb₀ u)).symm)
    (fun u => by
      have hSrcEq : cover_tr_0.source u = cover_en₀.source (emb₀ u) := by
        rw [hSrcTr₀ u, hSrc_en₀ (emb₀ u)]
      rw [hSrcEq]
      exact Set.image_mono ((hBodyTr₀ u).trans (hExtra_en₀ (emb₀ u))))
    emb₁
    (fun v => (hPrimTr₁ v).trans (hPrim_en₁ (emb₁ v)).symm)
    (fun v => by
      have hSrcEq : cover_tr_1.source v = cover_en₁.source (emb₁ v) := by
        rw [hSrcTr₁ v, hSrc_en₁ (emb₁ v)]
      rw [hSrcEq]
      exact Set.image_mono ((hBodyTr₁ v).trans (hExtra_en₁ (emb₁ v))))
    o (O_cell o idx) (c_cell o idx) r_cell hrCell hW2Cell.1 hW2Cell.2

/-- **Enlarged W2 Covers + Totalized `rim.affine` Registers + One-Call Carrier Transfer**:
Given elected sub-ball nodes `(node₀, node₁)` and positive weights `(wt₀, wt₁)` (zero `cbk`!):
1. Builds dummy standard covers `(rawCov₀, src₀, layoutRaw₀)` & `(rawCov₁, src₁, layoutRaw₁)` via
   `charged_sitewise_native_velocities_with_center_radius` at `order = 0, p = 0, N = 0, C = 0`;
2. Enlarges BOTH covers with the universal maximal compact transport bodies
   `extraBody₀ a = closedBall c_i (4 * w₀) ∩ closedBall (src₀ a).center cut_rad₀` and
   `extraBody₁ k = closedBall c_j (4 * w₁) ∩ closedBall (src₁ k).center cut_rad₁` via Layer 3A
   `enlarge_chargedBufferedCover_for_transport`;
3. Defines totalized `rim.affine` registers `(φ_L, tune_L, keyOwner_L, keyCenter_L, keyScale_L)`
   and `(φ_R, tune_R, keyOwner_R, keyCenter_R, keyScale_R)` matching every mode's exact
   `R.packet.original` frequency and open-buffer phase (`rimAffineOfMat_eqOn_open_of_window`);
4. Transfers ANY W2 enlarged-cover carrier oracle (`hOracleCov`) + solving-ball affine germ
   guarantee (`hGermCov`) directly onto ANY transport primaries `(U_tr, P_tr, cover_tr_0, cover_tr_1)`
   on `live_L` (Band-0 coarse `e`) and `live_both` (two-band uniform fine `e + 2 * β`)! -/
theorem build_twoBand_enlarged_covers_and_rim_carriers
    {q : ℕ} (hMne : Nonempty M)
    (site : MixedPhysicalSite Reg L n M) (rim : MaterialPhaseCollar site.atlas site.window)
    (j₀ : S ≃ₗ[ℝ] SymmetricSquare X)
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ X)) (basis : Module.Basis BIdx ℝ F₁)
    (rates : MixedInverseRates) (budget : MaterialGridKernelCosts) (J stage : ℕ)
    (par : PhysicalFeedbackParameters n stage) (Δ : ℝ)
    (hSiteSmall : (site.scale : ℝ) ≤ 1)
    {own₀ own₁ : M → L} {met : S ≃L[ℝ] StrongDual ℝ S}
    {r₀ r₁ : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₀ xm) j₀ met
      (constRadialLaw H₀ (own₀ xm)) (constRadialBody H₀ (own₀ xm)) r₀ xm)
    (E₀ : ReachedGaussianPartition R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₁ xm) j₀ met
      (constRadialLaw H₁ (own₁ xm)) (constRadialBody H₁ (own₁ xm)) r₁ xm)
    (E₁ : ReachedGaussianPartition R₁)
    (sheets₀ slots₀ : ℕ) (hslots₀ : 0 < slots₀)
    (sheets₁ slots₁ : ℕ) (hslots₁ : 0 < slots₁)
    (step₀ step₁ : Pos)
    (hStep₀ : (step₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ par.β)
    (hStep₁ : (step₁ : ℝ) = Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)) * site.amplitude ^ par.β)
    (w₀ w₁ : Pos)
    (hWithin₀ : Real.sqrt (site.amplitude ^ blockExponent stage) ≤ (w₀ : ℝ))
    (hWithin₁ : Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)) ≤ (w₁ : ℝ))
    (hBumps₀ : E₀.PhysicalBumps R₀ w₀) (hWide₀ : ∀ i : ↥E₀.labels, 4 * (w₀ : ℝ) ≤ E₀.width i.val)
    (hBumps₁ : E₁.PhysicalBumps R₁ w₁) (hWide₁ : ∀ i : ↥E₁.labels, 4 * (w₁ : ℝ) ≤ E₁.width i.val)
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
    (hAdm₀ : ∀ i a, E₀.admitsBand R₀ 0 par (blockExponent stage) site.amplitude i a)
    (hAdm₁ : ∀ i a, E₁.admitsBand R₁ 0 par (blockExponent stage + 2 * par.β) site.amplitude i a)
    (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
    (shape₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
    (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
    (shape₁ : ∀ i, (R₁ i.val).packet.arity = fun j => arity₁ i j + 1)
    (node₀ : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀), Fin slots₀ → radialMomentBody (arity₀ v.1))
    (weight₀ : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R₀ i step₀), Fin slots₀ → ℝ)
    (hpos₀ : ∀ v j, 0 < weight₀ v j) (htot₀ : ∀ v, ∑ j, weight₀ v j = 1)
    (node₁ : ∀ v : (Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁), Fin slots₁ → radialMomentBody (arity₁ v.1))
    (weight₁ : ∀ v : (Σ i : ↥E₁.labels, E₁.chargedGridIndex R₁ i step₁), Fin slots₁ → ℝ)
    (hpos₁ : ∀ v j, 0 < weight₁ v j) (htot₁ : ∀ v, ∑ j, weight₁ v j = 1)
    (other : Reg → M → ℝ) (later : Reg → ℝ)
    (O_cell : L → (Fin n → ℤ) → Set X) (c_cell : L → (Fin n → ℤ) → X) (r_cell : ℝ) (hrCell : 0 ≤ r_cell)
    (Live : L → (Fin n → ℤ) → Prop)
    (hW2All :
      ∀ (src₀ : Fin (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count → FixedGaussianMaterial site)
        (src₁ : Fin (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count → FixedGaussianMaterial site)
        (hSrc₁ : ∀ k, (src₁ k).source = own₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).val),
        ∀ (cover₀ : MixedPrimaryCover
            (site.withMaterialPhases
              (twoPartitionPhaseRegister src₀ (twoPartitionWideBand1Phase R₁ E₁ src₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁)) w₀ hCoarseWin₁ hSrc₁) other)
              (twoPartitionWaveRegister
                (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count
                (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count
                (ecD site (blockExponent stage) : ℝ) (ecD site (blockExponent stage + 2 * par.β) : ℝ) later))
            (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀))
          (cover₁ : MixedPrimaryCover
            (site.withMaterialPhases
              (twoPartitionPhaseRegister src₀ (twoPartitionWideBand1Phase R₁ E₁ src₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁)) w₀ hCoarseWin₁ hSrc₁) other)
              (twoPartitionWaveRegister
                (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count
                (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count
                (ecD site (blockExponent stage) : ℝ) (ecD site (blockExponent stage + 2 * par.β) : ℝ) later))
            (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁)),
          E₀.ChargedBufferedLayout R₀ cover₀ src₀
            (E₀.chargedGridPhaseData R₀ 0 step₀ (ecD site (blockExponent stage) : ℝ) (ecAtoms R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀))
            (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀)) →
          E₁.ChargedBufferedLayout R₁ cover₁ src₁
            (E₁.chargedGridPhaseData R₁ 0 step₁ (ecD site (blockExponent stage + 2 * par.β) : ℝ) (ecAtoms R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁))
            (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁)) →
          (∀ a, cover₀.body a ⊆ closedBall (src₀ a).center (Real.sqrt (n : ℝ) * ((ecD site (blockExponent stage) : ℝ) * (2 / site.amplitude ^ par.β)))) →
          (∀ k, cover₁.body k ⊆ closedBall (src₁ k).center (Real.sqrt (n : ℝ) * ((ecD site (blockExponent stage + 2 * par.β) : ℝ) * (2 / site.amplitude ^ par.β)))) →
          (∀ a, (src₀ a).center = physicalLatticeSite (step₀ : ℝ) (ecPick (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) a).2.val ∧ ‖(src₀ a).frequency‖ ≤ value₀) →
          (∀ k, (src₁ k).center = physicalLatticeSite (step₁ : ℝ) (ecPick (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).2.val ∧ ‖(src₁ k).frequency‖ ≤ value₁) →
          ∀ (o : L) (idx : Fin n → ℤ), Live o idx →
            let instW2 := site.withMaterialPhases
              (twoPartitionPhaseRegister src₀ (twoPartitionWideBand1Phase R₁ E₁ src₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁)) w₀ hCoarseWin₁ hSrc₁) other)
              (twoPartitionWaveRegister
                (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count
                (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count
                (ecD site (blockExponent stage) : ℝ) (ecD site (blockExponent stage + 2 * par.β) : ℝ) later)
            let pal₀ := fourierCellPrimaryPalette instW2 (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀) cover₀ o (O_cell o idx)
            let pal₁ := fourierCellPrimaryPalette instW2 (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁) cover₁ o (O_cell o idx)
            (∀ (m : Reg →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ →
              (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
              Nonempty (MaterialGridCarrierSource (q := q) instW2 j₀ dual basis rates budget J o m
                (c_cell o idx) r_cell (blockExponent stage + 2 * par.β) Δ) ∧
              (m.support ⊆ pal₀ →
                Nonempty (MaterialGridCarrierSource (q := q) instW2 j₀ dual basis rates budget J o m
                  (c_cell o idx) r_cell (blockExponent stage) Δ))) ∧
            (∀ (m : Reg →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ → ∀ l ∈ m.support,
              ∀ z ∈ closedBall (c_cell o idx) r_cell,
                z ∈ (site.chart o).target ∧
                ((∃ u : Fin (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count, l = .inl u.val ∧
                    (site.chart o).symm z ∈ site.window (src₀ u).source ∧
                    (instW2.phase o l =ᶠ[𝓝 z]
                      fun y => (src₀ u).frequency ((src₀ u).chart ((site.chart o).symm y) - (src₀ u).center))) ∨
                  (∃ k : Fin (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count, l = .inr k.val ∧
                    (site.chart o).symm z ∈ site.window (src₁ k).source ∧
                    (instW2.phase o l =ᶠ[𝓝 z]
                      fun y => (src₁ k).frequency ((src₁ k).chart ((site.chart o).symm y) - (src₁ k).center)))))) :
    ∃ (hPos₀ : 0 < (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count)
      (hPos₁ : 0 < (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count)
      (src₀ : Fin (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count → FixedGaussianMaterial site)
      (src₁ : Fin (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count → FixedGaussianMaterial site),
      -- Exact source, center & frequency match for every Band-0 and Band-1 slot
      (∀ u : Fin (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count,
        (src₀ u).source = own₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).val ∧
        (src₀ u).center = physicalLatticeSite (step₀ : ℝ) (ecPick (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).2.val ∧
        (src₀ u).frequency =
          ((R₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).val).packet.original
              (ecPick (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).1).frequency
            (physicalLatticeSite (step₀ : ℝ) (ecPick (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).2.val,
             ((R₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).val).packet.original
                 (ecPick (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).1).offset
               (physicalLatticeSite (step₀ : ℝ) (ecPick (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).2.val) +
               (R₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).val).packet.samplingRadius •
                 ((R₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).val).packet.key
                     (ecPick (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).1
                   (radialMomentCommonRead
                     (R₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).val).packet.sheet
                     (R₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u).val).packet.arity
                     (arity₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u))
                     (shape₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u))
                     (node₀ ⟨ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u,
                       ecPick (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u⟩
                       (ecSlot (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) u)))).val) ∧
        ecPhi rim hPos₀ src₀ (.inl u.val) = rimAffineOfMat rim (src₀ u)) ∧
      (∀ k : Fin (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count,
        (src₁ k).source = own₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).val ∧
        (src₁ k).center = physicalLatticeSite (step₁ : ℝ) (ecPick (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).2.val ∧
        (src₁ k).frequency =
          ((R₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).val).packet.original
              (ecPick (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).1).frequency
            (physicalLatticeSite (step₁ : ℝ) (ecPick (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).2.val,
             ((R₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).val).packet.original
                 (ecPick (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).1).offset
               (physicalLatticeSite (step₁ : ℝ) (ecPick (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).2.val) +
               (R₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).val).packet.samplingRadius •
                 ((R₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).val).packet.key
                     (ecPick (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).1
                   (radialMomentCommonRead
                     (R₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).val).packet.sheet
                     (R₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k).val).packet.arity
                     (arity₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k))
                     (shape₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k))
                     (node₁ ⟨ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k,
                       ecPick (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k⟩
                       (ecSlot (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) k)))).val) ∧
        ecPhi rim hPos₁ src₁ (.inl k.val) = rimAffineOfMat rim (src₁ k)) ∧
      -- One-call carrier transfer for ANY transport primaries `(U_tr, P_tr)` inside the universal compact bodies
      (∀ {U_tr P_tr : Weight}
        (cover_tr_0 : MixedPrimaryCover (ecLiveL site rim (ecD site (blockExponent stage)) hPos₀ src₀) U_tr)
        (cover_tr_1 : MixedPrimaryCover (ecLiveBoth site rim (ecD site (blockExponent stage)) (ecD site (blockExponent stage + 2 * par.β)) hPos₀ hPos₁ src₀ src₁) P_tr)
        (emb₀ : Fin U_tr.weight.count → Fin (ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀).weight.count)
        (hSrc₀ : ∀ u, cover_tr_0.source u = own₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) (emb₀ u)).val)
        (hPrim₀ : ∀ u, cover_tr_0.primary u = .inl (emb₀ u).val)
        (hBody₀ : ∀ u, cover_tr_0.body u ⊆
          closedBall (R₀ (ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀) (emb₀ u)).val).center (4 * (w₀ : ℝ)) ∩
          closedBall (src₀ (emb₀ u)).center (Real.sqrt (n : ℝ) * ((ecD site (blockExponent stage) : ℝ) * (2 / site.amplitude ^ par.β))))
        (emb₁ : Fin P_tr.weight.count → Fin (ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁).weight.count)
        (hSrc₁ : ∀ v, cover_tr_1.source v = own₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) (emb₁ v)).val)
        (hPrim₁ : ∀ v, cover_tr_1.primary v = .inr (emb₁ v).val)
        (hBody₁ : ∀ v, cover_tr_1.body v ⊆
          closedBall (R₁ (ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁) (emb₁ v)).val).center (4 * (w₁ : ℝ)) ∩
          closedBall (src₁ (emb₁ v)).center (Real.sqrt (n : ℝ) * ((ecD site (blockExponent stage + 2 * par.β) : ℝ) * (2 / site.amplitude ^ par.β)))),
        let cover_tr_0_both : MixedPrimaryCover (ecLiveBoth site rim (ecD site (blockExponent stage)) (ecD site (blockExponent stage + 2 * par.β)) hPos₀ hPos₁ src₀ src₁) U_tr :=
          { source := cover_tr_0.source, body := cover_tr_0.body, primary := cover_tr_0.primary,
            closed := cover_tr_0.closed, realBody := cover_tr_0.realBody, imagBody := cover_tr_0.imagBody,
            label := cover_tr_0.label, countRate := cover_tr_0.countRate, loss := cover_tr_0.loss, count := cover_tr_0.count }
        ∀ (o : L) (idx : Fin n → ℤ), Live o idx →
          let pal_tr_0_L := fourierCellPrimaryPalette (ecLiveL site rim (ecD site (blockExponent stage)) hPos₀ src₀) U_tr cover_tr_0 o (O_cell o idx)
          let pal_tr_0_B := fourierCellPrimaryPalette (ecLiveBoth site rim (ecD site (blockExponent stage)) (ecD site (blockExponent stage + 2 * par.β)) hPos₀ hPos₁ src₀ src₁) U_tr cover_tr_0_both o (O_cell o idx)
          let pal_tr_1_B := fourierCellPrimaryPalette (ecLiveBoth site rim (ecD site (blockExponent stage)) (ecD site (blockExponent stage + 2 * par.β)) hPos₀ hPos₁ src₀ src₁) P_tr cover_tr_1 o (O_cell o idx)
          (∀ (m : Reg →₀ ℤ), m.support ⊆ pal_tr_0_L → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) (ecLiveL site rim (ecD site (blockExponent stage)) hPos₀ src₀) j₀ dual basis rates budget J o m
              (c_cell o idx) r_cell (blockExponent stage) Δ)) ∧
          (∀ (m : Reg →₀ ℤ), m.support ⊆ pal_tr_0_B ∪ pal_tr_1_B → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) (ecLiveBoth site rim (ecD site (blockExponent stage)) (ecD site (blockExponent stage + 2 * par.β)) hPos₀ hPos₁ src₀ src₁) j₀ dual basis rates budget J o m
              (c_cell o idx) r_cell (blockExponent stage + 2 * par.β) Δ))) := by
  let d₀ : Pos := ecD site (blockExponent stage)
  let d₁ : Pos := ecD site (blockExponent stage + 2 * par.β)
  let atoms₀ := ecAtoms R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀
  let atoms₁ := ecAtoms R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁
  let prim₀ := fun i => E₀.chargedGridPrimary R₀ 0 0 0 par (Or.inl rfl) i d₀ step₀
  let prim₁ := fun i => E₁.chargedGridPrimary R₁ 0 0 0 par (Or.inr rfl) i d₁ step₁
  let U₀ : Weight := ecU0 site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀
  let P₀ : Weight := ecP0 site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁
  let lay₀ := ecLay (↥E₀.labels) (fun i => E₀.chargedGridIndex R₀ i step₀) slots₀
  let lay₁ := ecLay (↥E₁.labels) (fun i => E₁.chargedGridIndex R₁ i step₁) slots₁
  let room₀ := ecRoom (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀)
  let room₁ := ecRoom (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁)
  let pick₀ := ecPick (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀)
  let pick₁ := ecPick (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁)
  let slot₀ := ecSlot (G := fun i => E₀.chargedGridIndex R₀ i step₀) (slots := slots₀)
  let slot₁ := ecSlot (G := fun i => E₁.chargedGridIndex R₁ i step₁) (slots := slots₁)
  -- 1. Prove `0 < U₀.weight.count` and `0 < P₀.weight.count` from `Nonempty M`
  have hPos₀ : 0 < U₀.weight.count := hMne.elim fun x₀ => by
    have hCov := E₀.covers x₀
    let i₀ : ↥E₀.labels := ⟨hCov.choose, hCov.choose_spec.1⟩
    have hLat := physicalLatticeSites_closedBall_nonempty (R₀ i₀.val).center step₀ (hStepFit₀ i₀)
    have hNe : Nonempty (E₀.chargedGridIndex R₀ i₀ step₀) := ⟨(⟨0, hCntPos₀ i₀⟩, ⟨hLat.choose, hLat.choose_spec⟩)⟩
    have hCardPos : 0 < Fintype.card (E₀.chargedGridIndex R₀ i₀ step₀) := Fintype.card_pos
    have hLayNe : Nonempty lay₀ := ⟨⟨⟨i₀, ⟨0, hCardPos⟩⟩, 0, ⟨0, hslots₀⟩⟩⟩
    exact @Fintype.card_pos lay₀ _ hLayNe
  have hPos₁ : 0 < P₀.weight.count := hMne.elim fun x₀ => by
    have hCov := E₁.covers x₀
    let i₁ : ↥E₁.labels := ⟨hCov.choose, hCov.choose_spec.1⟩
    have hLat := physicalLatticeSites_closedBall_nonempty (R₁ i₁.val).center step₁ (hStepFit₁ i₁)
    have hNe : Nonempty (E₁.chargedGridIndex R₁ i₁ step₁) := ⟨(⟨0, hCntPos₁ i₁⟩, ⟨hLat.choose, hLat.choose_spec⟩)⟩
    have hCardPos : 0 < Fintype.card (E₁.chargedGridIndex R₁ i₁ step₁) := Fintype.card_pos
    have hLayNe : Nonempty lay₁ := ⟨⟨⟨i₁, ⟨0, hCardPos⟩⟩, 0, ⟨0, hslots₁⟩⟩⟩
    exact @Fintype.card_pos lay₁ _ hLayNe
  -- 2. Construct dummy standard covers `(rawCov₀, src₀, layoutRaw₀)` & `(rawCov₁, src₁, layoutRaw₁)`
  have hRaw₀ :=
    E₀.charged_sitewise_native_velocities_with_center_radius R₀ 0 0 0 sheets₀ slots₀ 0 par
      (Or.inl rfl) site.small step₀ hStep₀ w₀ hWithin₀ hBumps₀ hSiteSmall hCntLe₀ hCut₀
      rate₀ value₀ hRate₀ hEarly₀ hAdm₀ atoms₀ (fun _ _ => le_rfl) other later
  have hRaw₀' : ∃ cover : MixedPrimaryCover site U₀, _ := hRaw₀
  let rawCov₀ := hRaw₀'.choose
  have hRaw₀Spec := hRaw₀'.choose_spec
  let src₀ := hRaw₀Spec.2.2.choose
  have hSrc₀Spec := hRaw₀Spec.2.2.choose_spec
  have layoutRaw₀ := hSrc₀Spec.1
  have smallBody₀ := hSrc₀Spec.2.1
  have rows₀ := hSrc₀Spec.2.2
  have hRaw₁ :=
    E₁.charged_sitewise_native_velocities_with_center_radius R₁ 0 0 0 sheets₁ slots₁ 0 par
      (Or.inr rfl) site.small step₁ hStep₁ w₁ hWithin₁ hBumps₁ hSiteSmall hCntLe₁ hCut₁
      rate₁ value₁ hRate₁ hEarly₁ hAdm₁ atoms₁ (fun _ _ => le_rfl) other later
  let U₁_raw : Weight := ⟨originalSiteLatticeWeight atoms₁ prim₁ (fun _ => (d₁ : ℝ) ^ 2), sampledPrimaryLabel⟩
  have hRaw₁' : ∃ cover : MixedPrimaryCover site U₁_raw, _ := hRaw₁
  let rawCov₁ := hRaw₁'.choose
  have hRaw₁Spec := hRaw₁'.choose_spec
  let src₁ := hRaw₁Spec.2.2.choose
  have hSrc₁Spec := hRaw₁Spec.2.2.choose_spec
  have layoutRaw₁ := hSrc₁Spec.1
  have smallBody₁ := hSrc₁Spec.2.1
  have rows₁ := hSrc₁Spec.2.2
  have hSrc₁Std : ∀ k, (src₁ k).source = own₁ (room₁ k).val := fun k => (layoutRaw₁.2 k).1
  let phase₁ := twoPartitionWideBand1Phase R₁ E₁ src₁ room₁ w₀ hCoarseWin₁ hSrc₁Std
  let phaseW2 := twoPartitionPhaseRegister src₀ phase₁ other
  let wavesW2 := twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later
  let instW2 := site.withMaterialPhases phaseW2 wavesW2
  -- 3. Enlarge BOTH covers via Layer 3A with the universal maximal compact transport bodies
  let cutRad₀ : ℝ := Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / site.amplitude ^ par.β))
  let cutRad₁ : ℝ := Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β))
  let extraBody₀ (a : Fin U₀.weight.count) : Set X :=
    closedBall (R₀ (room₀ a).val).center (4 * (w₀ : ℝ)) ∩ closedBall (src₀ a).center cutRad₀
  let extraBody₁ (k : Fin P₀.weight.count) : Set X :=
    closedBall (R₁ (room₁ k).val).center (4 * (w₁ : ℝ)) ∩ closedBall (src₁ k).center cutRad₁
  have hLab₀ : ∀ a : Fin U₀.weight.count, U₀.label a = Finsupp.single (.inl a.val) 1 := fun _ => rfl
  have hEn₀ :=
    enlarge_chargedBufferedCover_self (site := site) (installed := instW2) (fun _ => rfl) R₀ E₀ w₀ hBumps₀ hWide₀
      U₀ U₀.label (fun a => .inl a.val) hLab₀
      rawCov₀ src₀ (E₀.chargedGridPhaseData R₀ 0 step₀ (d₀ : ℝ) atoms₀) room₀ layoutRaw₀
      cutRad₀ (fun a => by rw [(rows₀ a).2.2.1]; exact smallBody₀ a)
      extraBody₀ (fun a => (isCompact_closedBall _ _).inter_right isClosed_closedBall)
      (fun _ => inter_subset_left) (fun _ => inter_subset_right)
  let cover_en₀ := hEn₀.choose
  have hEn₀Spec := hEn₀.choose_spec
  have layout_en₀ := hEn₀Spec.1
  have hSmall_en₀ := hEn₀Spec.2.1
  have hSrc_en₀ := hEn₀Spec.2.2.1
  have hPrim_en₀ := hEn₀Spec.2.2.2.1
  have hExtra_en₀ := hEn₀Spec.2.2.2.2
  have hLab₁ : ∀ k : Fin P₀.weight.count, P₀.label k = Finsupp.single (.inr k.val) 1 := fun _ => rfl
  have hEn₁ :=
    enlarge_chargedBufferedCover_self (site := site) (installed := instW2) (fun _ => rfl) R₁ E₁ w₁ hBumps₁ hWide₁
      U₁_raw P₀.label (fun k => .inr k.val) hLab₁
      rawCov₁ src₁ (E₁.chargedGridPhaseData R₁ 0 step₁ (d₁ : ℝ) atoms₁) room₁ layoutRaw₁
      cutRad₁ (fun k => by rw [(rows₁ k).2.2.1]; exact smallBody₁ k)
      extraBody₁ (fun k => (isCompact_closedBall _ _).inter_right isClosed_closedBall)
      (fun _ => inter_subset_left) (fun _ => inter_subset_right)
  let cover_en₁ := hEn₁.choose
  have hEn₁Spec := hEn₁.choose_spec
  have layout_en₁ := hEn₁Spec.1
  have hSmall_en₁ := hEn₁Spec.2.1
  have hSrc_en₁ := hEn₁Spec.2.2.1
  have hPrim_en₁ := hEn₁Spec.2.2.2.1
  have hExtra_en₁ := hEn₁Spec.2.2.2.2
  -- 4. Instantiate W2 carrier oracle + solving-ball affine germs on `(cover_en₀, cover_en₁)`
  have hW2Inst := hW2All src₀ src₁ hSrc₁Std cover_en₀ cover_en₁ layout_en₀ layout_en₁
    hSmall_en₀ hSmall_en₁
    (fun a => ⟨(rows₀ a).2.2.1, (rows₀ a).2.2.2.2.1⟩)
    (fun k => ⟨(rows₁ k).2.2.1, (rows₁ k).2.2.2.2.1⟩)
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
    have h1 := (layoutRaw₀.1 u).2.2.2.1
    have hAct : physicalLatticeSite (step₀ : ℝ) (pick₀ u).2.val ∈ (R₀ (room₀ u).val).active :=
      ((E₀.buffer (room₀ u).val).2.trans inter_subset_left)
        ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₀ _).mp (pick₀ u).2.property)
    exact h1.trans (chargedGridPhaseAt_freq_eq R₀ E₀ 0 step₀ (d₀ : ℝ) atoms₀
      ((Fintype.equivFin _).symm u) hAct)
  have hFreq₁ (k : Fin P₀.weight.count) :
      (src₁ k).frequency =
        ((R₁ (room₁ k).val).packet.original (pick₁ k).1).frequency
          (physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val,
           ((R₁ (room₁ k).val).packet.original (pick₁ k).1).offset (physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val) +
             (R₁ (room₁ k).val).packet.samplingRadius •
               ((R₁ (room₁ k).val).packet.key (pick₁ k).1
                 (radialMomentCommonRead (R₁ (room₁ k).val).packet.sheet (R₁ (room₁ k).val).packet.arity
                   (arity₁ (room₁ k)) (shape₁ (room₁ k)) (node₁ ⟨room₁ k, pick₁ k⟩ (slot₁ k)))).val) := by
    have h1 := (layoutRaw₁.1 k).2.2.2.1
    have hAct : physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val ∈ (R₁ (room₁ k).val).active :=
      ((E₁.buffer (room₁ k).val).2.trans inter_subset_left)
        ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step₁ _).mp (pick₁ k).2.property)
    exact h1.trans (chargedGridPhaseAt_freq_eq R₁ E₁ 0 step₁ (d₁ : ℝ) atoms₁
      ((Fintype.equivFin _).symm k) hAct)
  refine Exists.intro hPos₀ (Exists.intro hPos₁ (Exists.intro src₀ (Exists.intro src₁ ?_)))
  refine And.intro ?_ (And.intro ?_ ?_)
  · intro u
    refine ⟨(layoutRaw₀.2 u).1, (rows₀ u).2.2.1, hFreq₀ u, ?_⟩
    simp only [ecPhi, Sum.elim_inl, id_eq, idxClamp_lt hPos₀ u]
  · intro k
    refine ⟨hSrc₁Std k, (rows₁ k).2.2.1, hFreq₁ k, ?_⟩
    simp only [ecPhi, Sum.elim_inl, id_eq, idxClamp_lt hPos₁ k]
  · exact enlarged_covers_rim_transfer (q := q) site rim j₀ dual basis rates budget J stage par Δ
      w₀ w₁ d₀ d₁ other later U₀ P₀ hPos₀ hPos₁ src₀ src₁ phase₁
      (fun a => own₀ (room₀ a).val) (fun k => own₁ (room₁ k).val)
      (fun a => (R₀ (room₀ a).val).center) (fun k => (R₁ (room₁ k).val).center)
      cover_en₀ cover_en₁
      (fun a => (hSrc_en₀ a).trans (rows₀ a).1) hPrim_en₀ hExtra_en₀
      (fun k => (hSrc_en₁ k).trans (rows₁ k).1) hPrim_en₁ hExtra_en₁
      Live O_cell c_cell r_cell hrCell hW2Inst

end EnlargedCoversAndRimCarriers

end CriticalEmbedding.Feedback.Neon2MainSubBallJointElection
