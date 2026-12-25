import CriticalEmbedding.Feedback.PositiveProjectionPrice
import CriticalEmbedding.Coefficients.NativeFixedSiteMomentAtoms
import CriticalEmbedding.Coefficients.NativeRadialMomentSlotGrids
import CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlueOcc
import CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap

/-!
# Pointwise Occupation Bound Adapter for `Neon2MainBandBridge` (`Neon2MainBandBridgeOcc`)

Isolates `bandBridge_occ` in a lightweight module with an abstract-`atoms` core lemma so Lean never
unfolds `E₀.radialSiteMomentAtoms` inside `Fintype.equivFin` on the dependent layout type.
-/

noncomputable section

set_option autoImplicit false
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

attribute [local irreducible] Fintype.equivFin primaryCutoffBody physicalLatticeSite


private lemma embOcc_injective_of_equiv {IdxI : Type*} {G : IdxI → Type*} {N_i : IdxI → ℕ}
    {C : ∀ i, Fin (N_i i) → ℕ} {N slots : ℕ} {A B : IdxI → Type*}
    (eG : ∀ i, G i ≃ Fin (N_i i))
    (e : (Σ j : (Σ i : IdxI, Fin (N_i i)), Fin 1 × Fin (C j.1 j.2)) ≃ Fin N)
    (hC : ∀ i l, C i l = slots)
    (toG : ∀ i, A i → B i → G i)
    (hToG : ∀ i a₁ b₁ a₂ b₂, toG i a₁ b₁ = toG i a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    Injective (fun idx : (Σ (i : IdxI) (_ : A i) (_ : B i), Fin slots) =>
      e ⟨⟨idx.1, eG idx.1 (toG idx.1 idx.2.1 idx.2.2.1)⟩, 0,
        idx.2.2.2.cast (hC idx.1 (eG idx.1 (toG idx.1 idx.2.1 idx.2.2.1))).symm⟩) := by
  rintro ⟨i₁, a₁, b₁, l₁⟩ ⟨i₂, a₂, b₂, l₂⟩ hxy
  have h1 := e.injective hxy
  have hFst : (⟨i₁, eG i₁ (toG i₁ a₁ b₁)⟩ : Σ i : IdxI, Fin (N_i i)) =
      ⟨i₂, eG i₂ (toG i₂ a₂ b₂)⟩ := (Sigma.mk.inj_iff.mp h1).1
  have hi : i₁ = i₂ := (Sigma.mk.inj_iff.mp hFst).1
  subst hi
  have hGrid : eG i₁ (toG i₁ a₁ b₁) = eG i₁ (toG i₁ a₂ b₂) :=
    eq_of_heq (Sigma.mk.inj_iff.mp hFst).2
  have ⟨ha, hb⟩ := hToG i₁ a₁ b₁ a₂ b₂ ((eG i₁).injective hGrid)
  subst ha; subst hb
  have hSnd := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
  have hCastEq := congrArg Prod.snd hSnd
  have hSlot : l₁ = l₂ := Fin.ext (by
    have hval := congrArg Fin.val hCastEq
    simpa only [Fin.val_cast] using hval)
  subst hSlot; rfl

private lemma embOcc_room_eq {Idx IdxI : Type*} {G : IdxI → Type*} {N_i : IdxI → ℕ}
    {C : ∀ i, Fin (N_i i) → ℕ} {N slots : ℕ} {OutL : Type*}
    (eG : ∀ i, G i ≃ Fin (N_i i))
    (e : (Σ j : (Σ i : IdxI, Fin (N_i i)), Fin 1 × Fin (C j.1 j.2)) ≃ Fin N)
    (hC : ∀ i l, C i l = slots) (f : IdxI → OutL)
    (toI : Idx → IdxI) (toG : ∀ a, G (toI a)) (toL : Idx → Fin slots)
    (φ : Idx → Fin N)
    (hφ : ∀ a, φ a = e ⟨⟨toI a, eG (toI a) (toG a)⟩, 0,
      (toL a).cast (hC (toI a) (eG (toI a) (toG a))).symm⟩)
    (a : Idx) :
    f (toI a) = f (e.symm (φ a)).1.1 := by
  rw [hφ a, e.symm_apply_apply]

private lemma embOcc_pick_eq {Idx IdxI : Type*} {G : IdxI → Type*} {N_i : IdxI → ℕ}
    {C : ∀ i, Fin (N_i i) → ℕ} {N slots : ℕ} {OutX : Type*}
    (eG : ∀ i, G i ≃ Fin (N_i i))
    (e : (Σ j : (Σ i : IdxI, Fin (N_i i)), Fin 1 × Fin (C j.1 j.2)) ≃ Fin N)
    (hC : ∀ i l, C i l = slots) (f : ∀ i, G i → OutX)
    (toI : Idx → IdxI) (toG : ∀ a, G (toI a)) (toL : Idx → Fin slots)
    (φ : Idx → Fin N)
    (hφ : ∀ a, φ a = e ⟨⟨toI a, eG (toI a) (toG a)⟩, 0,
      (toL a).cast (hC (toI a) (eG (toI a) (toG a))).symm⟩)
    (a : Idx) :
    let node := e.symm (φ a)
    let pick := (eG node.1.1).symm node.1.2
    f (toI a) (toG a) = f node.1.1 pick := by
  intro node pick
  let x : Σ j : (Σ i : IdxI, Fin (N_i i)), Fin 1 × Fin (C j.1 j.2) :=
    ⟨⟨toI a, eG (toI a) (toG a)⟩, 0, (toL a).cast (hC (toI a) (eG (toI a) (toG a))).symm⟩
  have hNode : node = x := by
    change e.symm (φ a) = x
    rw [hφ a, e.symm_apply_apply]
  have hStep : ∀ y : (Σ j : (Σ i : IdxI, Fin (N_i i)), Fin 1 × Fin (C j.1 j.2)), y = x →
      f (toI a) (toG a) = f y.1.1 ((eG y.1.1).symm y.1.2) := by
    rintro _ rfl
    exact (congrArg (f (toI a)) ((eG (toI a)).symm_apply_apply (toG a))).symm
  exact hStep node hNode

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
    Fintype.equivFin layout
      ⟨⟨idx.1, Fintype.equivFin (E₀.chargedGridIndex R idx.1 r_step) (toGrid idx.1 idx.2.1 idx.2.2.1)⟩,
        0, idx.2.2.2.cast (hAtomCount idx.1
          (Fintype.equivFin (E₀.chargedGridIndex R idx.1 r_step) (toGrid idx.1 idx.2.1 idx.2.2.1))).symm⟩
  have hEmbOccInj : Injective embOcc :=
    embOcc_injective_of_equiv
      (fun i => Fintype.equivFin (E₀.chargedGridIndex R i r_step))
      (Fintype.equivFin layout)
      hAtomCount toGrid
      (fun i a₁ m₁ a₂ m₂ hp =>
        ⟨congrArg Prod.fst hp,
         Subtype.ext (congrArg (fun p : E₀.chargedGridIndex R i r_step => p.2.val) hp)⟩)
  let reach : ℝ := R_χ * ((d : ℝ) / site.amplitude ^ ν)
  have hReach0 : 0 ≤ reach :=
    mul_nonneg hRχ (div_nonneg d.property.le (Real.rpow_nonneg site.positive.le _))
  have hReachW : reach ≤ (w : ℝ) := hPad.trans (by linarith only [w.property])
  have hRes := transport_pointwise_occ_bound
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
    (embOcc_room_eq
      (fun i => Fintype.equivFin (E₀.chargedGridIndex R i r_step))
      (Fintype.equivFin layout)
      hAtomCount (fun i : ↥E₀.labels => own i.val)
      (fun a : Idx => a.1) (fun a : Idx => toGrid a.1 a.2.1 a.2.2.1) (fun a : Idx => a.2.2.2)
      embOcc (fun _ => rfl))
    (embOcc_pick_eq
      (fun i => Fintype.equivFin (E₀.chargedGridIndex R i r_step))
      (Fintype.equivFin layout)
      hAtomCount (fun _ p => physicalLatticeSite (r_step : ℝ) p.2.val)
      (fun a : Idx => a.1) (fun a : Idx => toGrid a.1 a.2.1 a.2.2.1) (fun a : Idx => a.2.2.2)
      embOcc (fun _ => rfl))
    b z
  exact (Nat.cast_le.mpr (Finset.card_le_card fun idx hidx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ idx, (Finset.mem_filter.mp hidx).2⟩)).trans hRes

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
