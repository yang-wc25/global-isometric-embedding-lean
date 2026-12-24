import CriticalEmbedding.Feedback.Neon2MainBandExecution
import CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlueOcc
import CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
import CriticalEmbedding.Feedback.Neon2MainBandCarrierDispatch

/-!
# Two-Band Carrier, Key-Support & Single-Band Transport Adapter (`Neon2MainBandBridge`)

Modular, low-heartbeat (`400000` HB) integration bridge connecting `Neon2MainBandExecution`,
`Neon2MainSubBallJointElection`, `Neon2TwoBandPaletteAssembly`, and `Neon2KeySupportGeometry`
into `Neon2MainTwoBandAssembly` (ZERO `cbk`/`bank` boilerplate!):

1. **Section 1 — Rate-Stable Carrier Upgrade & 4-Stage Enlarged-Window Carrier Dispatch**:
   - `materialGridCarrierSource_to_stable_lower_order`: upgrades `MaterialGridCarrierSource`
     from `rates` to `MaterialGridKernelCosts.rates basis rates` (`hstable`!) and lowers
     order `N' ≤ N`.
   - `stage0_carrier_of_enlarged_oracle`, `stage1_carrier_of_enlarged_oracle`,
     `cross_carrier_of_enlarged_oracle`, `stage2_carrier_of_enlarged_oracle`: turns ONE
     enlarged-window carrier oracle (from `build_twoBand_enlarged_covers_and_rim_carriers`)
     directly into all four `MaterialGridCarrierSource` oracles of
     `physicalQuarticPacketSolve_of_twoBand_attenuated_driven`!
2. **Section 2 — Stage-0/1/2 `KeyCenteredSupport` Cell-Hit Propagation**:
   - `keyCenteredSupport_of_stage_single_multi`: upgrades single/multi support of `Y_w` or `Z_w`
     + a previous-stage hit bound into `KeyCenteredSupport` via `cell_hit_support_and_grid_ball`.
   - `keyCenteredSupport_of_carried_nativeGridPalette`: derives `KeyCenteredSupport` for `R_w`
     carried by `(tsupport ∘ part, pal₀ ∪ pal₁)` via `nativeGridPaletteWindow_dist_le`.
3. **Section 3 — Single-Band Transport Execution Adapter (`run_band_transport_with_elected_rules`)**:
   - Wraps `smallMaterialBump_partition_and_guard_prices` + `transport_pointwise_occ_bound` +
     `rimAffineOfMat_eqOn_open_of_window` + `execute_transport_band_on_partition` once for
     EITHER Band 0 (`Sum.inl`) or Band 1 (`Sum.inr`), returning `(W_tr, cover_tr, md, emb)`
     with exact `KeyCenteredSupport`, compact body containment, `QuarticWeightPrices`,
     `Stage0MarginPrices`, `meanRate₀_hi`, and `LetterAttenuatedVelocityWindow`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option profiler true
set_option profiler.threshold 500

open Set Function Metric Filter Manifold IsManifold Bundle MeasureTheory
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2MainBandBridge

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P03 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2LetterAttenuation
open CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
open CriticalEmbedding.Feedback.Neon2TwoScale
open CriticalEmbedding.Feedback.Neon2KeySupportGeometry
open CriticalEmbedding.Feedback.Neon2PreStateBudgetBridge
open CriticalEmbedding.Feedback.Neon2TwoBandPaletteAssembly
open CriticalEmbedding.Feedback.Neon2MainTransportSingleBand
open CriticalEmbedding.Feedback.Neon2MainTransportRoomBridge
open CriticalEmbedding.Feedback.Neon2MainRoomTransportSolver
open CriticalEmbedding.Feedback.Neon2MainSingleBandSolver
open CriticalEmbedding.Feedback.Neon2MainForwardWave
open CriticalEmbedding.Feedback.Neon2MainRoomTransportPack
open CriticalEmbedding.Feedback.Neon2MainCbkAggregate
open CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
open CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue
open CriticalEmbedding.Feedback.Neon2MainBandExecution
open CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration

universe uM uL

local notation "Pos" => {s : ℝ // 0 < s}
local notation "oneWidth" => (⟨1, one_pos⟩ : Pos)
local notation "Reg" => (ℕ ⊕ ℕ)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-! ## Section 3: Single-Band Transport Execution Adapter (`run_band_transport_with_elected_rules`) -/

section SingleBandAdapter

variable {n q : ℕ} {M : Type uM} {L : Type uL} {J_grid : Type*} {S_grid F_sp : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [decL : DecidableEq L] [Fintype J_grid] [DecidableEq J_grid]
  [NormedAddCommGroup S_grid] [InnerProductSpace ℝ S_grid] [FiniteDimensional ℝ S_grid]
  [NormedAddCommGroup F_sp] [NormedSpace ℝ F_sp]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M

private theorem eval_on_equiv_apply {α β : Type*} (e : α ≃ β)
    {P : β → α → Prop} (h : ∀ u : β, P u (e.symm u)) (a : α) : P (e a) a := by
  have h1 := h (e a)
  rw [Equiv.symm_apply_apply] at h1
  exact h1

private theorem subst_equiv_symm_apply {α β : Type*} (e : α ≃ β)
    {P : α → Prop} (a : α) (h : P (e.symm (e a))) : P a := by
  rw [Equiv.symm_apply_apply] at h
  exact h

private theorem eq_of_equiv_symm_apply {α β γ : Type*} (e : α ≃ β)
    (f : α → γ) (a : α) : f (e.symm (e a)) = f a :=
  congrArg f (Equiv.symm_apply_apply e a)

theorem bandBridge_embIdx_and_srcAt
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare X}
    {site : MixedPhysicalSite Reg L n M} {rim : MaterialPhaseCollar site.atlas site.window}
    {phase : Reg → M → ℝ} {wave : Reg → ℝ}
    {own : M → L} {a_scale : ℝ} {Hh : L → Type*}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀
      (registeredStressCoordinateMetric n)
      (constRadialLaw Hh (own xm)) (constRadialBody Hh (own xm)) a_scale xm}
    {E₀ : ReachedGaussianPartition R}
    {arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ}
    {hShape : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1}
    {d r_step : Pos} {slots : ℕ}
    {guard : ↥E₀.labels → X → ℝ}
    {hgComp : ∀ i : ↥E₀.labels, HasCompactSupport (guard i)}
    (hSiteInGrid : ∀ (i : ↥E₀.labels) (m : ↥(physicalLatticeSites (tsupport (guard i)) (hgComp i) r_step)),
      m.val ∈ physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
        (isCompact_closedBall _ _) r_step)
    (node_all : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i r_step), Fin slots → ↥(radialMomentBody (arity v.1)))
    (tag : ℕ → Reg)
    (src : Fin (Fintype.card (Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i r_step))),
        Fin 1 × Fin slots)) → FixedGaussianMaterial site)
    (keyOwner : Reg → L) (keyCenter : Reg → X) (keyScale : Reg → Pos)
    (hSrcMatch :
      let lay := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i r_step))), Fin 1 × Fin slots
      let index := fun i : ↥E₀.labels => (Fintype.equivFin (E₀.chargedGridIndex R i r_step)).symm
      let roomOf := fun u : Fin (Fintype.card lay) => ((Fintype.equivFin lay).symm u).1.1
      let pickOf := fun u : Fin (Fintype.card lay) => index (roomOf u) ((Fintype.equivFin lay).symm u).1.2
      let slotOf := fun u : Fin (Fintype.card lay) => ((Fintype.equivFin lay).symm u).2.2
      ∀ u : Fin (Fintype.card lay),
        (src u).source = own (roomOf u).val ∧
        (src u).center = physicalLatticeSite (r_step : ℝ) (pickOf u).2.val ∧
        (src u).frequency =
          ((R (roomOf u).val).packet.original (pickOf u).1).frequency
            (physicalLatticeSite (r_step : ℝ) (pickOf u).2.val,
             ((R (roomOf u).val).packet.original (pickOf u).1).offset (physicalLatticeSite (r_step : ℝ) (pickOf u).2.val) +
               (R (roomOf u).val).packet.samplingRadius •
                 ((R (roomOf u).val).packet.key (pickOf u).1
                   (radialMomentCommonRead (R (roomOf u).val).packet.sheet (R (roomOf u).val).packet.arity
                     (arity (roomOf u)) (hShape (roomOf u)) (node_all ⟨roomOf u, pickOf u⟩ (slotOf u)))).val) ∧
        keyOwner (tag u.val) = own (roomOf u).val ∧
        keyCenter (tag u.val) = physicalLatticeSite (r_step : ℝ) (pickOf u).2.val ∧
        keyScale (tag u.val) = d ∧
        wave (tag u.val) = (d : ℝ) ^ 2 ∧
        phase (tag u.val) = rimAffineOfMat rim (src u)) :
    let lay := Σ q : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i r_step))), Fin 1 × Fin slots
    let roomOf := fun u : Fin (Fintype.card lay) => ((Fintype.equivFin lay).symm u).1.1
    let Idx := Σ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
      (m : ↥(physicalLatticeSites (tsupport (guard i)) (hgComp i) r_step)), Fin slots
    let toGrid : ∀ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
        (m : ↥(physicalLatticeSites (tsupport (guard i)) (hgComp i) r_step)), E₀.chargedGridIndex R i r_step :=
      fun i a m => (a, ⟨m.val, hSiteInGrid i m⟩)
    let embIdx : Idx → Fin (Fintype.card lay) := fun idx =>
      Fintype.equivFin lay
        ⟨⟨idx.1, Fintype.equivFin (E₀.chargedGridIndex R idx.1 r_step) (toGrid idx.1 idx.2.1 idx.2.2.1)⟩,
         0, idx.2.2.2⟩
    Injective embIdx ∧
    (∀ idx : Idx, roomOf (embIdx idx) = idx.1) ∧
    (∀ idx : Idx,
      (src (embIdx idx)).source = own idx.1.val ∧
      (src (embIdx idx)).center = physicalLatticeSite (r_step : ℝ) idx.2.2.1.val ∧
      (src (embIdx idx)).frequency =
        ((R idx.1.val).packet.original idx.2.1).frequency
          (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val,
           ((R idx.1.val).packet.original idx.2.1).offset (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) +
             (R idx.1.val).packet.samplingRadius •
               ((R idx.1.val).packet.key idx.2.1
                 (radialMomentCommonRead (R idx.1.val).packet.sheet (R idx.1.val).packet.arity
                   (arity idx.1) (hShape idx.1) (node_all ⟨idx.1, toGrid idx.1 idx.2.1 idx.2.2.1⟩ idx.2.2.2))).val) ∧
      keyOwner (tag (embIdx idx).val) = own idx.1.val ∧
      keyCenter (tag (embIdx idx).val) = physicalLatticeSite (r_step : ℝ) idx.2.2.1.val ∧
      keyScale (tag (embIdx idx).val) = d ∧
      wave (tag (embIdx idx).val) = (d : ℝ) ^ 2 ∧
      phase (tag (embIdx idx).val) = rimAffineOfMat rim (src (embIdx idx))) := by
  intro lay roomOf Idx toGrid embIdx
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    have h1 := (Fintype.equivFin lay).injective hxy
    rcases x with ⟨i₁, a₁, m₁, l₁⟩
    rcases y with ⟨i₂, a₂, m₂, l₂⟩
    dsimp only at h1
    have h2 : i₁ = i₂ := congrArg (fun q : lay => q.1.1) h1
    subst h2
    have hSlot : l₁ = l₂ := congrArg (fun q : lay => q.2.2) h1
    have hFst : (⟨i₁, Fintype.equivFin (E₀.chargedGridIndex R i₁ r_step) (toGrid i₁ a₁ m₁)⟩ :
        Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i₁ r_step))) =
      ⟨i₁, Fintype.equivFin (E₀.chargedGridIndex R i₁ r_step) (toGrid i₁ a₂ m₂)⟩ :=
      congrArg Sigma.fst h1
    have hGridEq : Fintype.equivFin (E₀.chargedGridIndex R i₁ r_step) (toGrid i₁ a₁ m₁) =
        Fintype.equivFin (E₀.chargedGridIndex R i₁ r_step) (toGrid i₁ a₂ m₂) :=
      eq_of_heq (Sigma.mk.inj_iff.mp hFst).2
    have hPair := (Fintype.equivFin (E₀.chargedGridIndex R i₁ r_step)).injective hGridEq
    have ha : a₁ = a₂ := congrArg Prod.fst hPair
    have hm : m₁ = m₂ := Subtype.ext (congrArg (fun p : E₀.chargedGridIndex R i₁ r_step => p.2.val) hPair)
    subst ha; subst hm; subst hSlot; rfl
  · intro idx
    exact eq_of_equiv_symm_apply (Fintype.equivFin lay) (fun q : lay => q.1.1)
      ⟨⟨idx.1, Fintype.equivFin (E₀.chargedGridIndex R idx.1 r_step) (toGrid idx.1 idx.2.1 idx.2.2.1)⟩, 0, idx.2.2.2⟩
  · intro idx
    have hM1 := eval_on_equiv_apply (Fintype.equivFin lay)
      (P := fun u (node : lay) =>
        let pick := (Fintype.equivFin (E₀.chargedGridIndex R node.1.1 r_step)).symm node.1.2
        (src u).source = own node.1.1.val ∧
        (src u).center = physicalLatticeSite (r_step : ℝ) pick.2.val ∧
        (src u).frequency =
          ((R node.1.1.val).packet.original pick.1).frequency
            (physicalLatticeSite (r_step : ℝ) pick.2.val,
             ((R node.1.1.val).packet.original pick.1).offset (physicalLatticeSite (r_step : ℝ) pick.2.val) +
               (R node.1.1.val).packet.samplingRadius •
                 ((R node.1.1.val).packet.key pick.1
                   (radialMomentCommonRead (R node.1.1.val).packet.sheet (R node.1.1.val).packet.arity
                     (arity node.1.1) (hShape node.1.1) (node_all ⟨node.1.1, pick⟩ node.2.2))).val) ∧
        keyOwner (tag u.val) = own node.1.1.val ∧
        keyCenter (tag u.val) = physicalLatticeSite (r_step : ℝ) pick.2.val ∧
        keyScale (tag u.val) = d ∧
        wave (tag u.val) = (d : ℝ) ^ 2 ∧
        phase (tag u.val) = rimAffineOfMat rim (src u))
      hSrcMatch
      ⟨⟨idx.1, Fintype.equivFin (E₀.chargedGridIndex R idx.1 r_step) (toGrid idx.1 idx.2.1 idx.2.2.1)⟩, 0, idx.2.2.2⟩
    exact subst_equiv_symm_apply (Fintype.equivFin (E₀.chargedGridIndex R idx.1 r_step))
      (P := fun pick : E₀.chargedGridIndex R idx.1 r_step =>
        (src (embIdx idx)).source = own idx.1.val ∧
        (src (embIdx idx)).center = physicalLatticeSite (r_step : ℝ) pick.2.val ∧
        (src (embIdx idx)).frequency =
          ((R idx.1.val).packet.original pick.1).frequency
            (physicalLatticeSite (r_step : ℝ) pick.2.val,
             ((R idx.1.val).packet.original pick.1).offset (physicalLatticeSite (r_step : ℝ) pick.2.val) +
               (R idx.1.val).packet.samplingRadius •
                 ((R idx.1.val).packet.key pick.1
                   (radialMomentCommonRead (R idx.1.val).packet.sheet (R idx.1.val).packet.arity
                     (arity idx.1) (hShape idx.1) (node_all ⟨idx.1, pick⟩ idx.2.2.2))).val) ∧
        keyOwner (tag (embIdx idx).val) = own idx.1.val ∧
        keyCenter (tag (embIdx idx).val) = physicalLatticeSite (r_step : ℝ) pick.2.val ∧
        keyScale (tag (embIdx idx).val) = d ∧
        wave (tag (embIdx idx).val) = (d : ℝ) ^ 2 ∧
        phase (tag (embIdx idx).val) = rimAffineOfMat rim (src (embIdx idx)))
      (toGrid idx.1 idx.2.1 idx.2.2.1) hM1

theorem bandBridge_body_geom
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare X}
    {site : MixedPhysicalSite Reg L n M}
    {own : M → L} {a_scale : ℝ} {Hh : L → Type*}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀
      (registeredStressCoordinateMetric n)
      (constRadialLaw Hh (own xm)) (constRadialBody Hh (own xm)) a_scale xm}
    {E₀ : ReachedGaussianPartition R}
    {w d r_step : Pos} {ν : ℝ}
    {χ : X → ℝ} {R_χ : ℝ} (hχSupp : tsupport χ ⊆ closedBall (0 : X) R_χ)
    (hPad : R_χ * ((d : ℝ) / site.amplitude ^ ν) ≤ (1 / 2 : ℝ) * (w : ℝ))
    {guard : ↥E₀.labels → X → ℝ}
    {hgComp : ∀ i : ↥E₀.labels, HasCompactSupport (guard i)}
    (hGuardBall : ∀ i : ↥E₀.labels, tsupport (guard i) ⊆ closedBall (R i.val).center ((7 / 2 : ℝ) * (w : ℝ)))
    (hBall8Win : ∀ i : ↥E₀.labels, ball (R i.val).center (8 * (w : ℝ)) ⊆ (R i.val).packet.window)
    (hWinObs : ∀ i : ↥E₀.labels, (R i.val).packet.window ⊆ site.obs (own i.val))
    (hObsWin : ∀ o : L, ∀ z ∈ site.obs o, (site.chart o).symm z ∈ site.window o)
    {slots : ℕ}
    (idx : Σ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
      (m : ↥(physicalLatticeSites (tsupport (guard i)) (hgComp i) r_step)), Fin slots) :
    let body := primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) d
    body ⊆ closedBall (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) (R_χ * ((d : ℝ) / site.amplitude ^ ν)) ∧
    body ⊆ closedBall (R idx.1.val).center (4 * (w : ℝ)) ∧
    body ⊆ (site.chart (own idx.1.val)).target ∧
    (site.chart (own idx.1.val)).symm '' body ⊆ site.window (own idx.1.val) := by
  intro body
  have hInBall : body ⊆ closedBall (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) (R_χ * ((d : ℝ) / site.amplitude ^ ν)) := by
    intro y hy
    rw [primaryCutoffBody_offset] at hy
    have hρPos : 0 < site.amplitude ^ ν := Real.rpow_pos_of_pos site.positive ν
    have hSub : tsupport (fun u : X => χ (site.amplitude ^ ν • u)) ⊆ closedBall (0 : X) (R_χ / site.amplitude ^ ν) := by
      refine closure_minimal ?_ isClosed_closedBall
      intro u hu
      have hIn := hχSupp (subset_tsupport χ (Function.mem_support.mp hu))
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hρPos.le] at hIn
      rw [mem_closedBall, dist_zero_right]
      exact (le_div_iff₀ hρPos).mpr (by rw [mul_comm]; exact hIn)
    have hyBall := hSub hy
    rw [mem_closedBall, dist_zero_right] at hyBall
    change ‖(d : ℝ)⁻¹ • (y - physicalLatticeSite (r_step : ℝ) idx.2.2.1.val)‖ ≤ R_χ / site.amplitude ^ ν at hyBall
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr d.property.le)] at hyBall
    rw [mem_closedBall, dist_eq_norm]
    have h1 := mul_le_mul_of_nonneg_left hyBall d.property.le
    rw [← mul_assoc, mul_inv_cancel₀ d.property.ne', one_mul] at h1
    exact h1.trans_eq (by ring)
  have hIn4w : body ⊆ closedBall (R idx.1.val).center (4 * (w : ℝ)) := by
    intro y hy
    have h1 := mem_closedBall.mp (hInBall hy)
    have h2 : dist (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) (R idx.1.val).center ≤ (7 / 2 : ℝ) * (w : ℝ) :=
      mem_closedBall.mp (hGuardBall idx.1
        ((mem_physicalLatticeSites _ (hgComp idx.1) r_step _).mp idx.2.2.1.property))
    exact mem_closedBall.mpr (by linarith only [dist_triangle y (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) (R idx.1.val).center, h1, h2, hPad])
  have hSub8 : body ⊆ ball (R idx.1.val).center (8 * (w : ℝ)) :=
    hIn4w.trans (closedBall_subset_ball (by linarith only [w.property]))
  have hSubObs : body ⊆ site.obs (own idx.1.val) := hSub8.trans ((hBall8Win idx.1).trans (hWinObs idx.1))
  refine ⟨hInBall, hIn4w,
    hSubObs.trans (fun z hz => nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff (own idx.1.val)) _ _ hz), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hObsWin (own idx.1.val) z (hSubObs hz)

theorem bandBridge_metaOut_and_keySupp
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare X}
    {site : MixedPhysicalSite Reg L n M} {phase : Reg → M → ℝ} {wave : Reg → ℝ}
    {own : M → L} {a_scale : ℝ} {Hh : L → Type*}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀
      (registeredStressCoordinateMetric n)
      (constRadialLaw Hh (own xm)) (constRadialBody Hh (own xm)) a_scale xm}
    {E₀ : ReachedGaussianPartition R}
    {r_stage : ℕ} {par : PhysicalFeedbackParameters n r_stage}
    {w d : Pos} {ν : ℝ} {χ : X → ℝ} {R_χ : ℝ}
    {tag : ℕ → Reg}
    {lay : Type*} [Fintype lay]
    {roomOf : Fin (Fintype.card lay) → ↥E₀.labels}
    {src : Fin (Fintype.card lay) → FixedGaussianMaterial site}
    {keyOwner : Reg → L} {keyCenter : Reg → X}
    {W : Weight} {cover : MixedPrimaryCover (site.withMaterialPhases phase wave) W}
    {Idx : Type*}
    (idxRoom : Idx → ↥E₀.labels)
    (idxPos : Idx → X)
    (eW : Fin W.weight.count ↪ Idx)
    (embIdx : Idx → Fin (Fintype.card lay))
    (hModeMeta : ∀ u : Fin W.weight.count,
      W.label u = Finsupp.single (tag (embIdx (eW u)).val) 1 ∧
      cover.primary u = tag (embIdx (eW u)).val ∧
      cover.source u = own (idxRoom (eW u)).val ∧
      cover.body u = primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) (idxPos (eW u)) d)
    (hEmbRoom : ∀ idx : Idx, roomOf (embIdx idx) = idxRoom idx)
    (hSrcAt : ∀ idx : Idx,
      (src (embIdx idx)).center = idxPos idx ∧
      keyOwner (tag (embIdx idx).val) = own (idxRoom idx).val ∧
      keyCenter (tag (embIdx idx).val) = idxPos idx)
    (hBodyInBall : ∀ idx : Idx,
      primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) (idxPos idx) d ⊆
        closedBall (idxPos idx) (R_χ * ((d : ℝ) / site.amplitude ^ ν)))
    (hBodyIn4w : ∀ idx : Idx,
      primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) (idxPos idx) d ⊆
        closedBall (R (idxRoom idx).val).center (4 * (w : ℝ)))
    (hBodyTgtWin : ∀ idx : Idx,
      primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) (idxPos idx) d ⊆ (site.chart (own (idxRoom idx).val)).target ∧
      (site.chart (own (idxRoom idx).val)).symm '' primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) (idxPos idx) d ⊆
        site.window (own (idxRoom idx).val))
    (hCutReach : R_χ * ((d : ℝ) / site.amplitude ^ ν) ≤ 2 * Real.sqrt (n : ℝ) * (d : ℝ) * site.amplitude ^ (-par.β)) :
    let emb : Fin W.weight.count → Fin (Fintype.card lay) := fun u => embIdx (eW u)
    (∀ u : Fin W.weight.count,
      W.label u = Finsupp.single (tag (emb u).val) 1 ∧
      cover.primary u = tag (emb u).val ∧
      cover.source u = own (roomOf (emb u)).val ∧
      cover.body u ⊆ (site.chart (cover.source u)).target ∧
      (site.chart (cover.source u)).symm '' cover.body u ⊆ site.window (cover.source u) ∧
      cover.body u ⊆ closedBall (R (roomOf (emb u)).val).center (4 * (w : ℝ)) ∩
        closedBall (src (emb u)).center (Real.sqrt (n : ℝ) * ((d : ℝ) * (2 / site.amplitude ^ par.β)))) ∧
    KeyCenteredSupport site keyOwner keyCenter
      (2 * Real.sqrt (n : ℝ) * (d : ℝ) * site.amplitude ^ (-par.β)) W := by
  intro emb
  have hPowDivEq : 2 * Real.sqrt (n : ℝ) * (d : ℝ) * site.amplitude ^ (-par.β) =
      Real.sqrt (n : ℝ) * ((d : ℝ) * (2 / site.amplitude ^ par.β)) := by
    rw [Real.rpow_neg site.positive.le]; ring
  have hMetaOut (u : Fin W.weight.count) :
      W.label u = Finsupp.single (tag (emb u).val) 1 ∧
      cover.primary u = tag (emb u).val ∧
      cover.source u = own (roomOf (emb u)).val ∧
      cover.body u ⊆ (site.chart (cover.source u)).target ∧
      (site.chart (cover.source u)).symm '' cover.body u ⊆ site.window (cover.source u) ∧
      cover.body u ⊆ closedBall (R (roomOf (emb u)).val).center (4 * (w : ℝ)) ∩
        closedBall (src (emb u)).center (Real.sqrt (n : ℝ) * ((d : ℝ) * (2 / site.amplitude ^ par.β))) := by
    obtain ⟨hLabU, hPrimU, hSrcU, hBodyU⟩ := hModeMeta u
    have hR := hEmbRoom (eW u)
    have hSrcCtr : (src (emb u)).center = idxPos (eW u) := (hSrcAt (eW u)).1
    obtain ⟨hTgt, hWin⟩ := hBodyTgtWin (eW u)
    refine ⟨hLabU, hPrimU, by rw [hSrcU, hR], by rw [hSrcU, hBodyU]; exact hTgt,
      by rw [hSrcU, hBodyU]; exact hWin, ?_⟩
    refine subset_inter ?_ ?_
    · rw [hBodyU, hR]
      exact hBodyIn4w (eW u)
    · rw [hBodyU, hSrcCtr]
      exact (hBodyInBall (eW u)).trans (closedBall_subset_closedBall (by rw [← hPowDivEq]; exact hCutReach))
  refine ⟨hMetaOut, ?_⟩
  refine keyCenteredSupport_of_primaryCover site phase wave W cover keyOwner keyCenter _ ?_ ?_
  · intro u
    rw [(hMetaOut u).2.1, (hMetaOut u).2.2.1, hEmbRoom (eW u)]
    exact (hSrcAt (eW u)).2.1
  · intro u
    have hSU := hSrcAt (eW u)
    rw [(hMetaOut u).2.1]
    change cover.body u ⊆ closedBall (keyCenter (tag (embIdx (eW u)).val)) _
    rw [hSU.2.2, ← hSU.1, hPowDivEq]
    exact ((hMetaOut u).2.2.2.2.2).trans inter_subset_right

end SingleBandAdapter

end CriticalEmbedding.Feedback.Neon2MainBandBridge
