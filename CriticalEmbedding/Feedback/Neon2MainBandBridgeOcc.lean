import CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlueOcc
import CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
import CriticalEmbedding.Feedback.Neon2MainBandCarrierDispatch

/-!
# Pointwise Occupation Bound Adapter for `Neon2MainBandBridge` (`Neon2MainBandBridgeOcc`)

Isolates `bandBridge_occ` in a lightweight module with an abstract-`atoms` core lemma so Lean never
unfolds `E₀.radialSiteMomentAtoms` inside `Fintype.equivFin` on the dependent layout type.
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
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Installation
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue

universe uM uL

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

section BandBridgeOcc

variable {n : ℕ} {M : Type uM} {L : Type uL}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [decL : DecidableEq L]

local notation "X" => E n

private theorem bandBridge_occ_abstract
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare X}
    {site : MixedPhysicalSite Reg L n M}
    {own : M → L} {a_scale : ℝ} {Hh : L → Type*}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀
      (registeredStressCoordinateMetric n)
      (constRadialLaw Hh (own xm)) (constRadialBody Hh (own xm)) a_scale xm}
    {E₀ : ReachedGaussianPartition R}
    {r_stage sheetsCap slots : ℕ}
    {par : PhysicalFeedbackParameters n r_stage}
    {w d r_step : Pos} {ν : ℝ} {χ : X → ℝ} {R_χ : ℝ}
    (hRχ : 0 ≤ R_χ) (hPad : R_χ * ((d : ℝ) / site.amplitude ^ ν) ≤ (1 / 2 : ℝ) * (w : ℝ))
    (hCutReach : R_χ * ((d : ℝ) / site.amplitude ^ ν) ≤ 2 * Real.sqrt (n : ℝ) * (d : ℝ) * site.amplitude ^ (-par.β))
    (hCntLe : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheetsCap)
    (hBumps : E₀.PhysicalBumps R w) (hWidthLe : ∀ x : M, E₀.width x ≤ 16 * (w : ℝ))
    (hStepEq : (r_step : ℝ) = (d : ℝ) * site.amplitude ^ par.β)
    {guard : ↥E₀.labels → X → ℝ}
    {hgComp : ∀ i : ↥E₀.labels, HasCompactSupport (guard i)}
    (hSiteInGrid : ∀ (i : ↥E₀.labels) (m : ↥(physicalLatticeSites (tsupport (guard i)) (hgComp i) r_step)),
      m.val ∈ physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
        (isCompact_closedBall _ _) r_step)
    (atoms : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i r_step)) →
      OriginalAngularAtoms (E₀.gaussian R 0 i).law₀)
    (hAtomCount : ∀ i l, (atoms i l).count = slots)
    (hBodyInBall : ∀ idx : (Σ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
        (m : ↥(physicalLatticeSites (tsupport (guard i)) (hgComp i) r_step)), Fin slots),
      primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) d ⊆
        closedBall (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) (R_χ * ((d : ℝ) / site.amplitude ^ ν)))
    (hBodyTgt : ∀ idx : (Σ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
        (m : ↥(physicalLatticeSites (tsupport (guard i)) (hgComp i) r_step)), Fin slots),
      primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) d ⊆
        (site.chart (own idx.1.val)).target)
    (b : L) (z : X) :
    let Idx := Σ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
      (m : ↥(physicalLatticeSites (tsupport (guard i)) (hgComp i) r_step)), Fin slots
    let occ := Finset.univ.filter (fun idx : Idx =>
      let body := primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y))
        (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) d
      (site.chart b).symm z ∈ (site.chart (own idx.1.val)).symm '' body)
    (occ.card : ℝ) ≤ (transportOccCountCoeff (n := n) M L sheetsCap slots : ℝ) * site.amplitude ^ (-(2 * (n : ℝ) * par.β)) := by
  intro Idx occ
  let toGrid (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
      (m : ↥(physicalLatticeSites (tsupport (guard i)) (hgComp i) r_step)) :
      E₀.chargedGridIndex R i r_step :=
    (a, ⟨m.val, hSiteInGrid i m⟩)
  let layout := Σ j : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i r_step))),
    Fin 1 × Fin (atoms j.1 j.2).count
  let embOcc (idx : Idx) : Fin (Fintype.card layout) :=
    let j₀ : Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i r_step)) :=
      ⟨idx.1, Fintype.equivFin (E₀.chargedGridIndex R idx.1 r_step) (toGrid idx.1 idx.2.1 idx.2.2.1)⟩
    Fintype.equivFin layout ⟨j₀, 0, idx.2.2.2.cast (hAtomCount j₀.1 j₀.2).symm⟩
  have hEmbOccInj : Injective embOcc := by
    intro x y hxy
    have h1 := (Fintype.equivFin layout).injective hxy
    rcases x with ⟨i₁, a₁, m₁, l₁⟩
    rcases y with ⟨i₂, a₂, m₂, l₂⟩
    dsimp only [embOcc] at h1
    have h2 : i₁ = i₂ := congrArg (fun q : layout => q.1.1) h1
    subst h2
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
    subst ha; subst hm
    have hSnd := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
    have hCastEq := congrArg Prod.snd hSnd
    have hSlot : l₁ = l₂ := Fin.ext (by
      have hval := congrArg Fin.val hCastEq
      simpa only [Fin.val_cast] using hval)
    subst hSlot; rfl
  have hEmbSymm (idx : Idx) :
      (Fintype.equivFin layout).symm (embOcc idx) =
        ⟨⟨idx.1, Fintype.equivFin (E₀.chargedGridIndex R idx.1 r_step) (toGrid idx.1 idx.2.1 idx.2.2.1)⟩,
         0, idx.2.2.2.cast (hAtomCount idx.1
           (Fintype.equivFin (E₀.chargedGridIndex R idx.1 r_step) (toGrid idx.1 idx.2.1 idx.2.2.1))).symm⟩ :=
    (Fintype.equivFin layout).symm_apply_apply _
  let reach : ℝ := R_χ * ((d : ℝ) / site.amplitude ^ ν)
  have hReach0 : 0 ≤ reach :=
    mul_nonneg hRχ (div_nonneg d.property.le (Real.rpow_nonneg site.positive.le _))
  have hReachW : reach ≤ (w : ℝ) := hPad.trans (by linarith only [w.property])
  exact transport_pointwise_occ_bound
    (laws := constRadialLaw Hh)
    (bounds := constRadialBody Hh)
    (R := R) E₀ 0 r_stage par (w : ℝ) hBumps hWidthLe
    sheetsCap slots hCntLe d r_step hStepEq atoms (fun i l => (hAtomCount i l).le)
    (fun idx : Idx => own idx.1.val)
    (fun idx : Idx => physicalLatticeSite (r_step : ℝ) idx.2.2.1.val)
    (fun idx : Idx => primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y))
      (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) d)
    hBodyTgt hReach0 hReachW hCutReach hBodyInBall
    embOcc hEmbOccInj
    (fun idx => by
      intro _lay'
      change own idx.1.val = own ((Fintype.equivFin layout).symm (embOcc idx)).1.1.val
      rw [hEmbSymm idx])
    (fun idx => by
      intro _lay' _node _pick
      change physicalLatticeSite (r_step : ℝ) idx.2.2.1.val =
        physicalLatticeSite (r_step : ℝ)
          ((Fintype.equivFin (E₀.chargedGridIndex R ((Fintype.equivFin layout).symm (embOcc idx)).1.1 r_step)).symm
            ((Fintype.equivFin layout).symm (embOcc idx)).1.2).2.val
      have hNode := hEmbSymm idx
      have hEq :
          ((Fintype.equivFin (E₀.chargedGridIndex R ((Fintype.equivFin layout).symm (embOcc idx)).1.1 r_step)).symm
            ((Fintype.equivFin layout).symm (embOcc idx)).1.2) =
            toGrid idx.1 idx.2.1 idx.2.2.1 := by
        generalize ((Fintype.equivFin layout).symm (embOcc idx)) = q at hNode ⊢
        subst hNode
        exact (Fintype.equivFin (E₀.chargedGridIndex R idx.1 r_step)).symm_apply_apply _
      rw [hEq])
    b z

theorem bandBridge_occ
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare X}
    {site : MixedPhysicalSite Reg L n M}
    {own : M → L} {a_scale : ℝ} {Hh : L → Type*}
    {R : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own xm) j₀
      (registeredStressCoordinateMetric n)
      (constRadialLaw Hh (own xm)) (constRadialBody Hh (own xm)) a_scale xm}
    {E₀ : ReachedGaussianPartition R}
    {arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ}
    {hShape : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1}
    {r_stage sheetsCap slots P_quad : ℕ}
    {par : PhysicalFeedbackParameters n r_stage}
    {w d r_step : Pos} {ν : ℝ} {χ : X → ℝ} {R_χ : ℝ}
    (hRχ : 0 ≤ R_χ) (hPad : R_χ * ((d : ℝ) / site.amplitude ^ ν) ≤ (1 / 2 : ℝ) * (w : ℝ))
    (hCutReach : R_χ * ((d : ℝ) / site.amplitude ^ ν) ≤ 2 * Real.sqrt (n : ℝ) * (d : ℝ) * site.amplitude ^ (-par.β))
    (hCntLe : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheetsCap)
    (hBumps : E₀.PhysicalBumps R w) (hWidthLe : ∀ x : M, E₀.width x ≤ 16 * (w : ℝ))
    (hStepEq : (r_step : ℝ) = (d : ℝ) * site.amplitude ^ par.β)
    {guard : ↥E₀.labels → X → ℝ}
    {hgComp : ∀ i : ↥E₀.labels, HasCompactSupport (guard i)}
    (hSiteInGrid : ∀ (i : ↥E₀.labels) (m : ↥(physicalLatticeSites (tsupport (guard i)) (hgComp i) r_step)),
      m.val ∈ physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
        (isCompact_closedBall _ _) r_step)
    (pack_all : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i r_step),
      RadialFixedMomentPacket (arity v.1) P_quad slots)
    (hBodyInBall : ∀ idx : (Σ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
        (m : ↥(physicalLatticeSites (tsupport (guard i)) (hgComp i) r_step)), Fin slots),
      primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) d ⊆
        closedBall (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) (R_χ * ((d : ℝ) / site.amplitude ^ ν)))
    (hBodyTgt : ∀ idx : (Σ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
        (m : ↥(physicalLatticeSites (tsupport (guard i)) (hgComp i) r_step)), Fin slots),
      primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y)) (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) d ⊆
        (site.chart (own idx.1.val)).target)
    (b : L) (z : X) :
    let Idx := Σ (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
      (m : ↥(physicalLatticeSites (tsupport (guard i)) (hgComp i) r_step)), Fin slots
    let occ := Finset.univ.filter (fun idx : Idx =>
      let body := primaryCutoffBody (fun y => χ (site.amplitude ^ ν • y))
        (physicalLatticeSite (r_step : ℝ) idx.2.2.1.val) d
      (site.chart b).symm z ∈ (site.chart (own idx.1.val)).symm '' body)
    (occ.card : ℝ) ≤ (transportOccCountCoeff (n := n) M L sheetsCap slots : ℝ) * site.amplitude ^ (-(2 * (n : ℝ) * par.β)) :=
  bandBridge_occ_abstract hRχ hPad hCutReach hCntLe hBumps hWidthLe hStepEq hSiteInGrid
    (fun i l => E₀.radialSiteMomentAtoms R 0 i (arity i) (hShape i)
      (pack_all ⟨i, (Fintype.equivFin (E₀.chargedGridIndex R i r_step)).symm l⟩))
    (fun _ _ => rfl)
    hBodyInBall hBodyTgt b z

end BandBridgeOcc

end CriticalEmbedding.Feedback.Neon2MainBandBridge
