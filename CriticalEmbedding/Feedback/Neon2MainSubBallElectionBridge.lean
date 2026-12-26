import CriticalEmbedding.Feedback.Neon2MainSubBallJointElection
import CriticalEmbedding.Feedback.Neon2MainSubBallElectionCore
import CriticalEmbedding.Feedback.Neon2TwoPartitionMaterialPricingFreq

/-!
# Two-Band Sub-Ball Election, Carrier & Conditioning Bridge (`Neon2MainSubBallElectionBridge`)

Lightweight Module 3C-2 chaining all four verified components of `Neon2MainSubBallJointElection` and
`Neon2MainSubBallElectionCore` into ONE single call for `Neon2MainStageClosure.lean`:
1. `room_resonanceFree_subBall_and_openStrata` on every room of `E₀` (Band 0) and `E₁` (Band 1),
2. `hOpenStrataElect` (Joint-LLL election inside the open sub-ball strata `U_sub₀, U_sub₁`),
3. `elect_twoBand_subBall_packets_and_carriers` (packet selection + enlarged W2 covers +
   `rim.affine` registers + one-call carrier transfer onto arbitrary transport primaries),
4. `twoBand_totalized_keySlotConditioning_of_subBall_nodes` (totalized `KeySlotConditioningWitness`
   on BOTH `live_L` and `live_both`!).
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option profiler true
set_option profiler.threshold 500

open Set Function Filter Metric MeasureTheory Manifold IsManifold Bundle Matrix
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal Pointwise

namespace CriticalEmbedding.Feedback.Neon2MainSubBallElectionBridge

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.MasterGroup CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Coefficients.NativeStress CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2LeftRightPhases
open CriticalEmbedding.Feedback.Neon2MainStageA
open CriticalEmbedding.Feedback.Neon2MainDrivenStages
open CriticalEmbedding.Feedback.Neon2MainTransportSubBallCore
open CriticalEmbedding.Feedback.Neon2MainTransportSubBall
open CriticalEmbedding.Feedback.Neon2MainRoomGuardOverlap
open CriticalEmbedding.Feedback.Neon2MainSlotConditioningTrace
open CriticalEmbedding.Feedback.Neon2MainTwoBandCarrierGlue
open CriticalEmbedding.Feedback.Neon2MainSubBallJointElection
open CriticalEmbedding.Feedback.Neon2MainSubBallPacketSelection
open CriticalEmbedding.Feedback.Neon2TwoPartitionCarrierIntegration
open CriticalEmbedding.Feedback.Neon2TwoPartitionSubBallBridge
open CriticalEmbedding.Feedback.Neon2TwoPartitionJointLLL
open CriticalEmbedding.Feedback.Neon2SlotConditioningAlgebra
open CriticalEmbedding.Feedback.Neon2AttenuatedDrivenClosure

universe uM uL

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local irreducible] nominalPacketShape nominalPacketDerivative nominalUnitChartCore originalCutoffBody
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.freeMaterialPacket
  CriticalEmbedding.Coefficients.FlagStarRows.heldChartSquare
  CriticalEmbedding.Stress.referenceNormalFourColumns
  CriticalEmbedding.Coefficients.Continuation.retainedPlaneExponent
  CriticalEmbedding.Incidence.codeDimension
  CriticalEmbedding.Incidence.groupCount
  CriticalEmbedding.Incidence.siteColorBound
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitShape
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.outputOrbitJet
  CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.ReferenceOutputRoom.SamplingTemplate.nominatedShape
  Fintype.equivFin physicalLatticeSite primaryCutoffBody

local notation "Pos" => {s : ℝ // 0 < s}
local notation "Reg" => (ℕ ⊕ ℕ)

abbrev ebRoomOf {n h_dim : ℕ} {M : Type uM} {L : Type uL} {Hh : L → Type*} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite Reg L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {own₀ own₁ : M → L} {met : S ≃L[ℝ] StrongDual ℝ S} {a : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₀ xm) j₀ met
      (nativeRadialLaws (fun (_ : Hh (own₀ xm)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : Hh (own₀ xm)) k => nativeSamplingUnitBall k)) a xm)
    (E₀ : ReachedGaussianPartition (owner := own₀)
      (law := fun o => nativeRadialLaws (fun (_ : Hh o) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun o => nativeRadialBodies (fun (_ : Hh o) k => nativeSamplingUnitBall k)) R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₁ xm) j₀ met
      (nativeRadialLaws (fun (_ : Hh (own₁ xm)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : Hh (own₁ xm)) k => nativeSamplingUnitBall k)) a xm)
    (E₁ : ReachedGaussianPartition (owner := own₁)
      (law := fun o => nativeRadialLaws (fun (_ : Hh o) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun o => nativeRadialBodies (fun (_ : Hh o) k => nativeSamplingUnitBall k)) R₁)
    (slots₀ slots₁ : ℕ) (step₀ step₁ : Pos)
    (x : (Σ i : ↥E₀.labels,
        (Fin (R₀ i.val).packet.count × ↥(physicalLatticeSites (closedBall (R₀ i.val).center (E₀.width i.val))
          (isCompact_closedBall _ _) step₀)) × Fin slots₀) ⊕
      (Σ j : ↥E₁.labels,
        (Fin (R₁ j.val).packet.count × ↥(physicalLatticeSites (closedBall (R₁ j.val).center (E₁.width j.val))
          (isCompact_closedBall _ _) step₁)) × Fin slots₁)) :
    OriginalSpatialSiteRoom (h := h_dim) site
      (Sum.elim (fun a => own₀ a.1.val) (fun b => own₁ b.1.val) x) j₀ met
      (nativeRadialLaws (fun (_ : Hh (Sum.elim (fun a => own₀ a.1.val) (fun b => own₁ b.1.val) x)) k =>
        (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : Hh (Sum.elim (fun a => own₀ a.1.val) (fun b => own₁ b.1.val) x)) k =>
        nativeSamplingUnitBall k)) a (Sum.elim (fun a => a.1.val) (fun b => b.1.val) x) :=
  match x with | .inl a => R₀ a.1.val | .inr b => R₁ b.1.val

abbrev ebArityOf {n h_dim : ℕ} {M : Type uM} {L : Type uL} {Hh : L → Type*} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite Reg L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {own₀ own₁ : M → L} {met : S ≃L[ℝ] StrongDual ℝ S} {a : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₀ xm) j₀ met
      (nativeRadialLaws (fun (_ : Hh (own₀ xm)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : Hh (own₀ xm)) k => nativeSamplingUnitBall k)) a xm)
    (E₀ : ReachedGaussianPartition (owner := own₀)
      (law := fun o => nativeRadialLaws (fun (_ : Hh o) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun o => nativeRadialBodies (fun (_ : Hh o) k => nativeSamplingUnitBall k)) R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₁ xm) j₀ met
      (nativeRadialLaws (fun (_ : Hh (own₁ xm)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : Hh (own₁ xm)) k => nativeSamplingUnitBall k)) a xm)
    (E₁ : ReachedGaussianPartition (owner := own₁)
      (law := fun o => nativeRadialLaws (fun (_ : Hh o) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun o => nativeRadialBodies (fun (_ : Hh o) k => nativeSamplingUnitBall k)) R₁)
    (slots₀ slots₁ : ℕ) (step₀ step₁ : Pos)
    (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
    (arity₁ : ∀ j : ↥E₁.labels, Fin (R₁ j.val).packet.count → ℕ)
    (x : (Σ i : ↥E₀.labels,
        (Fin (R₀ i.val).packet.count × ↥(physicalLatticeSites (closedBall (R₀ i.val).center (E₀.width i.val))
          (isCompact_closedBall _ _) step₀)) × Fin slots₀) ⊕
      (Σ j : ↥E₁.labels,
        (Fin (R₁ j.val).packet.count × ↥(physicalLatticeSites (closedBall (R₁ j.val).center (E₁.width j.val))
          (isCompact_closedBall _ _) step₁)) × Fin slots₁)) :
    Fin (ebRoomOf (Hh := Hh) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁ x).packet.count → ℕ :=
  match x with | .inl a => arity₀ a.1 | .inr b => arity₁ b.1

abbrev ebRatioOf {n h_dim : ℕ} {M : Type uM} {L : Type uL} {Hh : L → Type*} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite Reg L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {own₀ own₁ : M → L} {met : S ≃L[ℝ] StrongDual ℝ S} {a : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₀ xm) j₀ met
      (nativeRadialLaws (fun (_ : Hh (own₀ xm)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : Hh (own₀ xm)) k => nativeSamplingUnitBall k)) a xm)
    (E₀ : ReachedGaussianPartition (owner := own₀)
      (law := fun o => nativeRadialLaws (fun (_ : Hh o) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun o => nativeRadialBodies (fun (_ : Hh o) k => nativeSamplingUnitBall k)) R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₁ xm) j₀ met
      (nativeRadialLaws (fun (_ : Hh (own₁ xm)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : Hh (own₁ xm)) k => nativeSamplingUnitBall k)) a xm)
    (E₁ : ReachedGaussianPartition (owner := own₁)
      (law := fun o => nativeRadialLaws (fun (_ : Hh o) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun o => nativeRadialBodies (fun (_ : Hh o) k => nativeSamplingUnitBall k)) R₁)
    (slots₀ slots₁ : ℕ) (step₀ step₁ : Pos)
    (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
    (shape₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
    (arity₁ : ∀ j : ↥E₁.labels, Fin (R₁ j.val).packet.count → ℕ)
    (shape₁ : ∀ j, (R₁ j.val).packet.arity = fun k => arity₁ j k + 1)
    (x : (Σ i : ↥E₀.labels,
        (Fin (R₀ i.val).packet.count × ↥(physicalLatticeSites (closedBall (R₀ i.val).center (E₀.width i.val))
          (isCompact_closedBall _ _) step₀)) × Fin slots₀) ⊕
      (Σ j : ↥E₁.labels,
        (Fin (R₁ j.val).packet.count × ↥(physicalLatticeSites (closedBall (R₁ j.val).center (E₁.width j.val))
          (isCompact_closedBall _ _) step₁)) × Fin slots₁)) :
    Set.Elem (radialMomentBody (ebArityOf (Hh := Hh) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁ arity₀ arity₁ x)) → ℝ :=
  (ebRoomOf (Hh := Hh) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁ x).packet.fieldRatio
    (match x with | .inl a => a.2.1.1 | .inr b => b.2.1.1)
    (Sum.elim (fun a => physicalLatticeSite (step₀ : ℝ) a.2.1.2.val)
      (fun b => physicalLatticeSite (step₁ : ℝ) b.2.1.2.val) x) ∘
  (ebRoomOf (Hh := Hh) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁ x).packet.key
    (match x with | .inl a => a.2.1.1 | .inr b => b.2.1.1) ∘
  radialMomentCommonRead
    (ebRoomOf (Hh := Hh) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁ x).packet.sheet
    (ebRoomOf (Hh := Hh) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁ x).packet.arity
    (ebArityOf (Hh := Hh) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁ arity₀ arity₁ x)
    (match x with | .inl a => shape₀ a.1 | .inr b => shape₁ b.1)

abbrev ebDrawOf {n h_dim : ℕ} {M : Type uM} {L : Type uL} {Hh : L → Type*} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite Reg L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {own₀ own₁ : M → L} {met : S ≃L[ℝ] StrongDual ℝ S} {a : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₀ xm) j₀ met
      (nativeRadialLaws (fun (_ : Hh (own₀ xm)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : Hh (own₀ xm)) k => nativeSamplingUnitBall k)) a xm)
    (E₀ : ReachedGaussianPartition (owner := own₀)
      (law := fun o => nativeRadialLaws (fun (_ : Hh o) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun o => nativeRadialBodies (fun (_ : Hh o) k => nativeSamplingUnitBall k)) R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₁ xm) j₀ met
      (nativeRadialLaws (fun (_ : Hh (own₁ xm)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : Hh (own₁ xm)) k => nativeSamplingUnitBall k)) a xm)
    (E₁ : ReachedGaussianPartition (owner := own₁)
      (law := fun o => nativeRadialLaws (fun (_ : Hh o) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun o => nativeRadialBodies (fun (_ : Hh o) k => nativeSamplingUnitBall k)) R₁)
    (slots₀ slots₁ : ℕ) (step₀ step₁ : Pos)
    (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
    (arity₁ : ∀ j : ↥E₁.labels, Fin (R₁ j.val).packet.count → ℕ)
    (node₀ : ∀ v : (Σ i : ↥E₀.labels,
        Fin (R₀ i.val).packet.count × ↥(physicalLatticeSites (closedBall (R₀ i.val).center (E₀.width i.val))
          (isCompact_closedBall _ _) step₀)), Fin slots₀ → Set.Elem (radialMomentBody (arity₀ v.1)))
    (node₁ : ∀ v : (Σ j : ↥E₁.labels,
        Fin (R₁ j.val).packet.count × ↥(physicalLatticeSites (closedBall (R₁ j.val).center (E₁.width j.val))
          (isCompact_closedBall _ _) step₁)), Fin slots₁ → Set.Elem (radialMomentBody (arity₁ v.1)))
    (x : (Σ i : ↥E₀.labels,
        (Fin (R₀ i.val).packet.count × ↥(physicalLatticeSites (closedBall (R₀ i.val).center (E₀.width i.val))
          (isCompact_closedBall _ _) step₀)) × Fin slots₀) ⊕
      (Σ j : ↥E₁.labels,
        (Fin (R₁ j.val).packet.count × ↥(physicalLatticeSites (closedBall (R₁ j.val).center (E₁.width j.val))
          (isCompact_closedBall _ _) step₁)) × Fin slots₁)) :
    Set.Elem (radialMomentBody (ebArityOf (Hh := Hh) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁ arity₀ arity₁ x)) :=
  match x with | .inl a => node₀ ⟨a.1, a.2.1⟩ a.2.2 | .inr b => node₁ ⟨b.1, b.2.1⟩ b.2.2

private theorem ebRatioOf_inl_eq {n h_dim : ℕ} {M : Type uM} {L : Type uL} {Hh : L → Type*} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite Reg L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {own₀ own₁ : M → L} {met : S ≃L[ℝ] StrongDual ℝ S} {a : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₀ xm) j₀ met
      (nativeRadialLaws (fun (_ : Hh (own₀ xm)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : Hh (own₀ xm)) k => nativeSamplingUnitBall k)) a xm)
    (E₀ : ReachedGaussianPartition (owner := own₀)
      (law := fun o => nativeRadialLaws (fun (_ : Hh o) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun o => nativeRadialBodies (fun (_ : Hh o) k => nativeSamplingUnitBall k)) R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₁ xm) j₀ met
      (nativeRadialLaws (fun (_ : Hh (own₁ xm)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : Hh (own₁ xm)) k => nativeSamplingUnitBall k)) a xm)
    (E₁ : ReachedGaussianPartition (owner := own₁)
      (law := fun o => nativeRadialLaws (fun (_ : Hh o) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun o => nativeRadialBodies (fun (_ : Hh o) k => nativeSamplingUnitBall k)) R₁)
    (slots₀ slots₁ : ℕ) (step₀ step₁ : Pos)
    (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
    (shape₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
    (arity₁ : ∀ j : ↥E₁.labels, Fin (R₁ j.val).packet.count → ℕ)
    (shape₁ : ∀ j, (R₁ j.val).packet.arity = fun k => arity₁ j k + 1)
    (node₀ : ∀ v : (Σ i : ↥E₀.labels,
        Fin (R₀ i.val).packet.count × ↥(physicalLatticeSites (closedBall (R₀ i.val).center (E₀.width i.val))
          (isCompact_closedBall _ _) step₀)), Fin slots₀ → Set.Elem (radialMomentBody (arity₀ v.1)))
    (node₁ : ∀ v : (Σ j : ↥E₁.labels,
        Fin (R₁ j.val).packet.count × ↥(physicalLatticeSites (closedBall (R₁ j.val).center (E₁.width j.val))
          (isCompact_closedBall _ _) step₁)), Fin slots₁ → Set.Elem (radialMomentBody (arity₁ v.1)))
    (i : ↥E₀.labels)
    (p : Fin (R₀ i.val).packet.count × ↥(physicalLatticeSites (closedBall (R₀ i.val).center (E₀.width i.val))
      (isCompact_closedBall _ _) step₀))
    (s : Fin slots₀) :
    ebRatioOf (Hh := Hh) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁ arity₀ shape₀ arity₁ shape₁ (.inl ⟨i, p, s⟩)
      (ebDrawOf (Hh := Hh) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁ arity₀ arity₁ node₀ node₁ (.inl ⟨i, p, s⟩)) =
    (R₀ i.val).packet.fieldRatio p.1 (physicalLatticeSite (step₀ : ℝ) p.2.val)
      ((R₀ i.val).packet.key p.1
        (radialMomentCommonRead (R₀ i.val).packet.sheet (R₀ i.val).packet.arity
          (arity₀ i) (shape₀ i) (node₀ ⟨i, p⟩ s))) := rfl

private theorem ebRatioOf_inr_eq {n h_dim : ℕ} {M : Type uM} {L : Type uL} {Hh : L → Type*} {S : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
    [Fintype L] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite Reg L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (E n)}
    {own₀ own₁ : M → L} {met : S ≃L[ℝ] StrongDual ℝ S} {a : ℝ}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₀ xm) j₀ met
      (nativeRadialLaws (fun (_ : Hh (own₀ xm)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : Hh (own₀ xm)) k => nativeSamplingUnitBall k)) a xm)
    (E₀ : ReachedGaussianPartition (owner := own₀)
      (law := fun o => nativeRadialLaws (fun (_ : Hh o) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun o => nativeRadialBodies (fun (_ : Hh o) k => nativeSamplingUnitBall k)) R₀)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own₁ xm) j₀ met
      (nativeRadialLaws (fun (_ : Hh (own₁ xm)) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : Hh (own₁ xm)) k => nativeSamplingUnitBall k)) a xm)
    (E₁ : ReachedGaussianPartition (owner := own₁)
      (law := fun o => nativeRadialLaws (fun (_ : Hh o) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun o => nativeRadialBodies (fun (_ : Hh o) k => nativeSamplingUnitBall k)) R₁)
    (slots₀ slots₁ : ℕ) (step₀ step₁ : Pos)
    (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
    (shape₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
    (arity₁ : ∀ j : ↥E₁.labels, Fin (R₁ j.val).packet.count → ℕ)
    (shape₁ : ∀ j, (R₁ j.val).packet.arity = fun k => arity₁ j k + 1)
    (node₀ : ∀ v : (Σ i : ↥E₀.labels,
        Fin (R₀ i.val).packet.count × ↥(physicalLatticeSites (closedBall (R₀ i.val).center (E₀.width i.val))
          (isCompact_closedBall _ _) step₀)), Fin slots₀ → Set.Elem (radialMomentBody (arity₀ v.1)))
    (node₁ : ∀ v : (Σ j : ↥E₁.labels,
        Fin (R₁ j.val).packet.count × ↥(physicalLatticeSites (closedBall (R₁ j.val).center (E₁.width j.val))
          (isCompact_closedBall _ _) step₁)), Fin slots₁ → Set.Elem (radialMomentBody (arity₁ v.1)))
    (j : ↥E₁.labels)
    (p : Fin (R₁ j.val).packet.count × ↥(physicalLatticeSites (closedBall (R₁ j.val).center (E₁.width j.val))
      (isCompact_closedBall _ _) step₁))
    (s : Fin slots₁) :
    ebRatioOf (Hh := Hh) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁ arity₀ shape₀ arity₁ shape₁ (.inr ⟨j, p, s⟩)
      (ebDrawOf (Hh := Hh) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁ arity₀ arity₁ node₀ node₁ (.inr ⟨j, p, s⟩)) =
    (R₁ j.val).packet.fieldRatio p.1 (physicalLatticeSite (step₁ : ℝ) p.2.val)
      ((R₁ j.val).packet.key p.1
        (radialMomentCommonRead (R₁ j.val).packet.sheet (R₁ j.val).packet.arity
          (arity₁ j) (shape₁ j) (node₁ ⟨j, p⟩ s))) := rfl

private theorem apply_not_failure_self
    {n : ℕ} {M : Type*} [TopologicalSpace M] {L Key : Type*} {instF : Fintype Key}
    {charts : L → OpenPartialHomeomorph M (E n)}
    {owner : Key → L} {centers : Key → E n} {windows : Key → Set (E n)}
    {halo : ℝ} {P : Prop} {a : Key}
    (h : a ∈ @chargedVisibleClusterZone n M _ L Key instF charts owner centers windows halo a → P)
    (hHalo : 0 ≤ halo)
    (hWin : centers a ∈ windows a) (hTgt : centers a ∈ (charts (owner a)).target) : P := by
  letI : Fintype Key := instF
  exact h (self_mem_chargedVisibleClusterZone charts owner centers windows hHalo a hWin hTgt)

section TwoBandSubBallElection

variable {n : ℕ} {M : Type uM} {L : Type uL}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M

/-- **Unified Two-Band Sub-Ball Election, Carrier Transfer & Conditioning Witness Constructor**:
Given two reached half-`β`-shrunk room partitions `(E₀, E₁)` with `OriginalRadialRoomTrace`,
executes per-room sub-ball strata → Joint-LLL open-strata election → enlarged-cover `rim.affine`
carrier transfer → totalized two-band `KeySlotConditioningWitness`, returning EVERY geometric and
probabilistic witness required by `run_band_transport_with_elected_rules` and
`assemble_twoBand_physicalQuarticPacketSolve`! -/
theorem elect_twoBand_subBall_rules_and_carriers
    {q : ℕ} (hMne : Nonempty M)
    {pos : 0 < n} {inv : NativeInventory 𝓘(ℝ, E n) M n pos} {Nmin : Fin 2 → ℕ}
    {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
    {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
    {d ds : RetainedSite n (inv.beforePulse + 1) → M → ℝ} {ε δ : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    {code : Fin ((inv.beforePulse + 1) * colors n) → ℝ}
    {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ}
    {weak : Fin 4 → M → ReferenceAmbient n} {fields : ReferencePulseFields (f := f) weight weak}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)}
    {B : M × ℝ → FourColumnFamily n (ReferenceAmbient n)}
    {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f := f)
      (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B}
    {parameter : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
    {names : Fin (criticalDim n - n) ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n))}
    {atlas : BufferedScalarAtlas L n M}
    {j₀ : StressCoordinateModel n ≃ₗ[ℝ] SymmetricSquare (E n)}
    {basis₀ : Module.Basis (Fin n) ℝ (E n)}
    {chart : L → M} {r δ₁ : ℝ} {δpos : 0 < δ₁}
    (cbk : OriginalTerminalTemplates (names := names) (atlas := atlas) (g := g)
      (spray := spray) (fields := fields) j₀ basis₀ chart (registeredStressCoordinateMetric n)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun idx (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k)))
      (fun idx (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k) r)
    (hr : 0 < r) {δhalf : δ₁ ≤ r / 2}
    (bank : (twoPartitionHalfRadius cbk hr).Anchors δ₁ δpos δhalf)
    (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ X))
    (basis : Module.Basis (Fin n) ℝ X)
    {site : MixedPhysicalSite Reg L n M}
    (rim : MaterialPhaseCollar site.atlas site.window)
    (rates_W2 : MixedInverseRates) (budget_W2 : MaterialGridKernelCosts) (J_car stage : ℕ)
    (par : PhysicalFeedbackParameters n stage) (Δ : ℝ)
    (hSiteSmall : (site.scale : ℝ) ≤ 1)
    (hSiteExp : site.exponent = blockExponent stage + 2 * par.β)
    {own₀ own₁ : M → L}
    (R₀ : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own₀ xm) j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ xm)) j₀ g
          (originalCutoffBody atlas chart (own₀ xm))) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₀ xm)) j₀ g
          (originalCutoffBody atlas chart (own₀ xm))) k => nativeSamplingUnitBall k))
      ((r / 2) * site.amplitude ^ (par.β / 2)) xm)
    (E₀ : ReachedGaussianPartition
      (law := fun idx => nativeRadialLaws (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun idx => nativeRadialBodies (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k)) R₀)
    (trace₀ : ∀ xm, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₀ xm) true)
    (R₁ : ∀ xm : M, OriginalSpatialSiteRoom (h := criticalDim n - n) site (own₁ xm) j₀ (registeredStressCoordinateMetric n)
      (nativeRadialLaws (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ xm)) j₀ g
          (originalCutoffBody atlas chart (own₁ xm))) k => (volume : Measure (NativeMarkSource 96 k))))
      (nativeRadialBodies (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart (own₁ xm)) j₀ g
          (originalCutoffBody atlas chart (own₁ xm))) k => nativeSamplingUnitBall k))
      ((r / 2) * site.amplitude ^ (par.β / 2)) xm)
    (E₁ : ReachedGaussianPartition
      (law := fun idx => nativeRadialLaws (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun idx => nativeRadialBodies (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k)) R₁)
    (trace₁ : ∀ xm, OriginalRadialRoomTrace (δ₁ := δ₁) bank (R₁ xm) true)
    (sheets₀ arityCap deg₀ slots₀ sheets₁ deg₁ slots₁ : ℕ)
    (hslots₀ : 0 < slots₀) (hslots₁ : 0 < slots₁)
    (arity₀ : ∀ i : ↥E₀.labels, Fin (R₀ i.val).packet.count → ℕ)
    (shape₀ : ∀ i, (R₀ i.val).packet.arity = fun j => arity₀ i j + 1)
    (arity₁ : ∀ i : ↥E₁.labels, Fin (R₁ i.val).packet.count → ℕ)
    (shape₁ : ∀ i, (R₁ i.val).packet.arity = fun j => arity₁ i j + 1)
    (hCntPos₀ : ∀ i : ↥E₀.labels, 0 < (R₀ i.val).packet.count)
    (hCntPos₁ : ∀ i : ↥E₁.labels, 0 < (R₁ i.val).packet.count)
    (hCntLe₀ : ∀ i : ↥E₀.labels, (R₀ i.val).packet.count ≤ sheets₀)
    (hCntLe₁ : ∀ i : ↥E₁.labels, (R₁ i.val).packet.count ≤ sheets₁)
    (hArityLe₀ : ∀ i j, arity₀ i j ≤ arityCap)
    (hArityLe₁ : ∀ i j, arity₁ i j ≤ arityCap)
    (reserve_strata₀ reserve_strata₁ : ℝ) (hResPos₀ : 0 < reserve_strata₀) (hResPos₁ : 0 < reserve_strata₁)
    (hStrata₀ : ∀ i : ↥E₀.labels, RadialMomentStrata (arity₀ i) deg₀ slots₀ reserve_strata₀)
    (hStrata₁ : ∀ i : ↥E₁.labels, RadialMomentStrata (arity₁ i) deg₁ slots₁ reserve_strata₁)
    -- Uniform `cbk` ratio, transport, conditioning & row bounds
    {M_H_mat L_ratio floor cap_ang B_row I_row M_minus c_U M_U Bβ cG G₀ B_gram B_comp B_left : ℝ}
    {freq : ℝ≥0} {ord B_res : ℕ}
    (hLrNN : 0 ≤ L_ratio) (hMpos : 0 < M_minus) (hBord : 0 < bank.ordinaryRatioBudget) (hcG : 0 < cG)
    (w₀ w₁ w_big step₀ step₁ : Pos) {t_row R_row₂ : ℝ}
    (hStep₀ : (step₀ : ℝ) = Real.sqrt (site.amplitude ^ blockExponent stage) * site.amplitude ^ par.β)
    (hStep₁ : (step₁ : ℝ) = Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)) * site.amplitude ^ par.β)
    (hWithin₀ : Real.sqrt (site.amplitude ^ blockExponent stage) ≤ (w₀ : ℝ))
    (hWithin₁ : Real.sqrt (site.amplitude ^ (blockExponent stage + 2 * par.β)) ≤ (w₁ : ℝ))
    (hWle2t : (w₀ : ℝ) ≤ 2 * t_row)
    (hBumps₀ : E₀.PhysicalBumps
      (law := fun idx => nativeRadialLaws (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun idx => nativeRadialBodies (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k)) R₀ w₀)
    (hWide₀ : ∀ i : ↥E₀.labels, 4 * (w₀ : ℝ) ≤ E₀.width i.val)
    (hBumps₁ : E₁.PhysicalBumps
      (law := fun idx => nativeRadialLaws (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k))))
      (body := fun idx => nativeRadialBodies (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k)) R₁ w₁)
    (hWide₁ : ∀ i : ↥E₁.labels, 4 * (w₁ : ℝ) ≤ E₁.width i.val)
    (hCoarseWin₁ : ∀ j : ↥E₁.labels,
      closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ (R₁ j.val).packet.window ∧
      (site.chart (own₁ j.val)).symm '' closedBall (R₁ j.val).center (8 * (w₀ : ℝ)) ⊆ site.window (own₁ j.val))
    (hBall8Win₀ : ∀ i : ↥E₀.labels, ball (R₀ i.val).center (8 * (w₀ : ℝ)) ⊆ (R₀ i.val).packet.window)
    (hBall8Win₁ : ∀ j : ↥E₁.labels, ball (R₁ j.val).center (8 * (w₁ : ℝ)) ⊆ (R₁ j.val).packet.window)
    (hStepFit₀ : ∀ i : ↥E₀.labels, Real.sqrt (n : ℝ) * (step₀ : ℝ) ≤ E₀.width i.val)
    (hStepFit₁ : ∀ i : ↥E₁.labels, Real.sqrt (n : ℝ) * (step₁ : ℝ) ≤ E₁.width i.val)
    (hLatWin₀ : ∀ i : ↥E₀.labels, ∀ m ∈ physicalLatticeSites (closedBall (R₀ i.val).center (E₀.width i.val))
      (isCompact_closedBall _ _) step₀,
      closedBall (physicalLatticeSite (step₀ : ℝ) m) ((w₀ : ℝ) / 2) ⊆ (R₀ i.val).packet.window)
    (hLatWin₁ : ∀ j : ↥E₁.labels, ∀ m ∈ physicalLatticeSites (closedBall (R₁ j.val).center (E₁.width j.val))
      (isCompact_closedBall _ _) step₁,
      closedBall (physicalLatticeSite (step₁ : ℝ) m) ((w₀ : ℝ) / 2) ⊆ (R₁ j.val).packet.window)
    (hCut₀ : ∀ i : ↥E₀.labels, (R₀ i.val).ground.cut = physicalGroundCutoff n)
    (hCut₁ : ∀ i : ↥E₁.labels, (R₁ i.val).ground.cut = physicalGroundCutoff n)
    (rate₀ value₀ rate₁ value₁ : ℝ) (hRate₀ : 0 < rate₀) (hRate₁ : 0 < rate₁)
    (hEarly₀ : ∀ i : ↥E₀.labels, (R₀ i.val).packet.PolynomialGaussianBounds ((r / 2) * site.amplitude ^ (par.β / 2)) rate₀ value₀)
    (hEarly₁ : ∀ i : ↥E₁.labels, (R₁ i.val).packet.PolynomialGaussianBounds ((r / 2) * site.amplitude ^ (par.β / 2)) rate₁ value₁)
    (hAdm₀ : ∀ (i : ↥E₀.labels) (a : Fin (R₀ i.val).packet.count),
      ReachedGaussianPartition.admitsBand (owner := own₀)
        (law := fun idx => nativeRadialLaws (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
            (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k))))
        (body := fun idx => nativeRadialBodies (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
            (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k))
        R₀ E₀ 0 par (blockExponent stage) site.amplitude i a)
    (hAdm₁ : ∀ (i : ↥E₁.labels) (a : Fin (R₁ i.val).packet.count),
      ReachedGaussianPartition.admitsBand (owner := own₁)
        (law := fun idx => nativeRadialLaws (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
            (originalCutoffBody atlas chart idx)) k => (volume : Measure (NativeMarkSource 96 k))))
        (body := fun idx => nativeRadialBodies (fun (_ : nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
            (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
            (originalCutoffBody atlas chart idx)) k => nativeSamplingUnitBall k))
        R₁ E₁ 0 par (blockExponent stage + 2 * par.β) site.amplitude i a)
    (hRowBd₀ : ∀ xm, PurchasedNormalRowBounds (R₀ xm).normal (registeredStressCoordinateMetric n) ord
      (R₀ xm).packet.window t_row B_row I_row)
    (hRowBd₁ : ∀ xm, PurchasedNormalRowBounds (R₁ xm).normal (registeredStressCoordinateMetric n) ord
      (R₁ xm).packet.window t_row B_row I_row)
    (hRowJet₀ : ∀ i : ↥E₀.labels,
      WeightedJetBound 1 w_big (ball (R₀ i.val).center (8 * (w₀ : ℝ))) (R₀ i.val).normal.row R_row₂ ∧
      WeightedJetBound 1 w_big (ball (R₀ i.val).center (8 * (w₀ : ℝ))) (fderiv ℝ (R₀ i.val).normal.row) R_row₂)
    (hRowJet₁ : ∀ j : ↥E₁.labels,
      WeightedJetBound 1 w_big (ball (R₁ j.val).center (8 * (w₁ : ℝ))) (R₁ j.val).normal.row R_row₂ ∧
      WeightedJetBound 1 w_big (ball (R₁ j.val).center (8 * (w₁ : ℝ))) (fderiv ℝ (R₁ j.val).normal.row) R_row₂)
    (hWinObs₀ : ∀ xm, (R₀ xm).packet.window ⊆ site.obs (own₀ xm))
    (hWinObs₁ : ∀ xm, (R₁ xm).packet.window ⊆ site.obs (own₁ xm))
    (hGram : ∀ o : L, ∀ z ∈ site.obs o, ∀ v : X,
      cG * ‖v‖ ^ 2 ≤ ‖fderiv ℝ (site.G ∘ ((site.chart o).symm : X → M)) z v‖ ^ 2)
    (hPosG : ∀ o : L, ∀ k ≤ ord, ∀ z ∈ site.obs o,
      (w₀ : ℝ) ^ k * ‖iteratedFDeriv ℝ (k + 1) (site.G ∘ ((site.chart o).symm : X → M)) z‖ ≤ G₀)
    -- `cbk` ratio/transport & conditioning stage-A/B bounds
    (hCbkRatioA :
      ∀ (i : L) (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) ×
            (E (criticalDim n - n) →L[ℝ] E (criticalDim n - n)) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        (∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
          z_anc ∈ (cbk.template i true room).window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2),
            ∀ t ∈ nativeSamplingUnitBall ((cbk.template i true room).cell k).d,
            ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              ∀ i' l' : Fin n,
                ‖(α • ((cbk.template i true room).cell k).hessian
                  (w, ((cbk.template i true room).cell k).sectionPoint w + scale • t)) i' l'‖ ≤ M_H_mat) ∧
        (∀ z₁ z₂ : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
          z₁ ∈ (cbk.template i true room).window k → z₂ ∈ (cbk.template i true room).window k →
          ∀ w₁ w₂, dist w₁ (nominal z₁.val) ≤ r / 2 → dist w₂ (nominal z₂.val) ≤ r / 2 →
            ∀ s₁ ∈ Icc (0 : ℝ) (r / 2), ∀ s₂ ∈ Icc (0 : ℝ) (r / 2),
            ∀ t₁ ∈ nativeSamplingUnitBall ((cbk.template i true room).cell k).d,
            ∀ t₂ ∈ nativeSamplingUnitBall ((cbk.template i true room).cell k).d,
              let p₁ := (w₁, ((cbk.template i true room).cell k).sectionPoint w₁ + s₁ • t₁)
              let p₂ := (w₂, ((cbk.template i true room).cell k).sectionPoint w₂ + s₂ • t₂)
              |nativePhysicalRatio j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                  w₁.2.1 w₁.2.2 (((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle p₁))
                  (((cbk.template i true room).cell k).right p₁) (((cbk.template i true room).cell k).left p₁)
                  (((cbk.template i true room).cell k).hessian p₁) -
               nativePhysicalRatio j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                  w₂.2.1 w₂.2.2 (((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle p₂))
                  (((cbk.template i true room).cell k).right p₂) (((cbk.template i true room).cell k).left p₂)
                  (((cbk.template i true room).cell k).hessian p₂)| ≤
                L_ratio * (dist w₁ w₂ + dist (s₁ • t₁) (s₂ • t₂))))
    (hCbkRatioB :
      ∀ (i : L) (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) ×
            (E (criticalDim n - n) →L[ℝ] E (criticalDim n - n)) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
          z_anc ∈ (cbk.template i true room).window k →
          ∀ w, dist w (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : E (criticalDim n - n) →L[ℝ] StressCoordinateModel n,
              w.2.1.comp R_inv = ContinuousLinearMap.id ℝ (E (criticalDim n - n)) ∧ ‖R_inv‖ ≤ I_row) →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2),
            ∀ t ∈ nativeSamplingUnitBall ((cbk.template i true room).cell k).d,
            ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w, ((cbk.template i true room).cell k).sectionPoint w + scale • t)
              let ξ := ((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle pt)
              let pair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                w.2.1 w.2.2 ξ (((cbk.template i true room).cell k).right pt) (((cbk.template i true room).cell k).left pt)
              let G := α • phaseRowGram pair.1 pair.2
              spectralMinus ((G 0 1).im) G.det.re < 0 ∧
              M_minus ≤ |spectralMinus ((G 0 1).im) G.det.re| ∧
              (∀ v : EuclideanSpace ℂ (Fin 2),
                c_U * ‖v‖ ^ 2 ≤ (star (fun l : Fin 2 => v l) ⬝ᵥ G *ᵥ (fun l : Fin 2 => v l)).re) ∧
              Real.sqrt ((G 0 0).re + (G 1 1).re) ≤ M_U)
    (hCbkCondA :
      ∀ (i : L) (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) ×
            (E (criticalDim n - n) →L[ℝ] E (criticalDim n - n)) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
          z_anc ∈ (cbk.template i true room).window k →
          ∀ w_pt, dist w_pt (nominal z_anc.val) ≤ r / 2 →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2),
            ∀ t ∈ nativeSamplingUnitBall ((cbk.template i true room).cell k).d,
            ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w_pt, ((cbk.template i true room).cell k).sectionPoint w_pt + scale • t)
              let ξ := ((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle pt)
              let gain := radialGainFactor n α / α
              (∀ u : E n,
                floor * ‖u‖ ^ 2 ≤ markHessianForm (α • ((cbk.template i true room).cell k).hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u) ∧
              ‖markHessianForm (α • ((cbk.template i true room).cell k).hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM‖ ≤ cap_ang ∧
              ‖markHessianForm (α • ((cbk.template i true room).cell k).hessian pt) (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM‖ ≤ cap_ang ∧
              ‖α • ξ‖ ≤ (freq : ℝ) ∧
              ‖(fun l : Fin 2 => gain • ((cbk.template i true room).cell k).right pt l)‖ ≤ Bβ ∧
              (∀ l : Fin 2, ‖gain⁻¹ • ((cbk.template i true room).cell k).left pt l‖ ≤ B_left))
    (hCbkCondB :
      ∀ (i : L) (room : cbk.rooms i true) (k : (cbk.template i true room).centers),
        let nominal := fun q : (HeldChartMark (E n) (n / 20) × StressCoordinateModel n) ×
            (E (criticalDim n - n) →L[ℝ] E (criticalDim n - n)) =>
          (q, (outputOrbitShape (room.val.shape (fun w => nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q,
               outputOrbitJet (room.val.jet (fun w => nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
                (fun _ _ => 1) B spray parameter (fun a x => (fields.2.1 a x).2) (chart i) j₀ w.1)) q))
        ∀ z_anc : room.val.core ×ˢ orthogonalOutputActions (E (criticalDim n - n)),
          z_anc ∈ (cbk.template i true room).window k →
          ∀ w_pt, dist w_pt (nominal z_anc.val) ≤ r / 2 →
            (∃ R_inv : E (criticalDim n - n) →L[ℝ] StressCoordinateModel n,
              w_pt.2.1.comp R_inv = ContinuousLinearMap.id ℝ (E (criticalDim n - n)) ∧ ‖R_inv‖ ≤ I_row) →
            ∀ scale ∈ Icc (0 : ℝ) (r / 2),
            ∀ t ∈ nativeSamplingUnitBall ((cbk.template i true room).cell k).d,
            ∀ α ∈ Icc (1 : ℝ) (1 + r / 2),
              let pt := (w_pt, ((cbk.template i true room).cell k).sectionPoint w_pt + scale • t)
              let ξ := ((cbk.template i true room).source k.val).chart (1, ((cbk.template i true room).cell k).angle pt)
              let pair := nativePhysicalPair j₀ (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                w_pt.2.1 w_pt.2.2 ξ (((cbk.template i true room).cell k).right pt) (((cbk.template i true room).cell k).left pt)
              gramPriceMajorant n (α • phaseRowGram pair.1 pair.2) ≤ B_gram ∧
              ContinuousLinearMap.opNorm (E := StrongDual ℝ (w_pt.2.1).ker) (F := StrongDual ℝ (E n))
                (σ₁₂ := RingHom.id ℝ) (mixedStressRangeSection j₀ w_pt.2.1 (α • ξ)) ≤ B_comp)
    -- Sub-ball Lipschitz caps (discharged by `exists_subBall_spatial_lip_cap` at `halfBetaFeedbackPar par`)
    (hSepMax1 :
      (exists_uniform_sheet_subBall_constants n arityCap bank.ordinaryRatioBudget M_minus L_ratio B_res
        hBord hMpos hLrNN).choose_spec.choose * ((r / 2) * site.amplitude ^ (par.β / 2)) ≤ 1)
    (hLzCap₀ :
      let c_sep_min := (exists_uniform_sheet_subBall_constants n arityCap bank.ordinaryRatioBudget M_minus L_ratio B_res
        hBord hMpos hLrNN).choose
      (L_ratio * (R_row₂ / (w_big : ℝ))) * (8 * (w₀ : ℝ)) ≤
        (c_sep_min * ((r / 2) * site.amplitude ^ (par.β / 2))) / (4 * ((B_res : ℝ) + 1) ^ 3))
    (hLzCap₁ :
      let c_sep_min := (exists_uniform_sheet_subBall_constants n arityCap bank.ordinaryRatioBudget M_minus L_ratio B_res
        hBord hMpos hLrNN).choose
      (L_ratio * (R_row₂ / (w_big : ℝ))) * (8 * (w₁ : ℝ)) ≤
        (c_sep_min * ((r / 2) * site.amplitude ^ (par.β / 2))) / (4 * ((B_res : ℝ) + 1) ^ 3))
    -- Joint-LLL open-strata election oracle (specialized from `exists_twoPartition_open_strata_nodes_halfRadius`!)
    (gain : ℝ) (halo : ℝ) (hHalo0 : 0 ≤ halo)
    (hOpenStrataElect :
      let hUnif := exists_uniform_sheet_subBall_constants n arityCap bank.ordinaryRatioBudget M_minus L_ratio B_res
        hBord hMpos hLrNN
      let c_sub_eff : ℝ := hUnif.choose_spec.choose_spec.choose / 2
      let D_max₀ : ℕ := sheets₀ * Module.finrank ℝ (NativeMarkSource 96 (arityCap + 1))
      let D_max₁ : ℕ := sheets₁ * Module.finrank ℝ (NativeMarkSource 96 (arityCap + 1))
      let Hmark : L → Type _ := fun idx =>
        nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)
      let grid₀ := fun i : ↥E₀.labels =>
        Fin (R₀ i.val).packet.count × ↥(physicalLatticeSites (closedBall (R₀ i.val).center (E₀.width i.val))
          (isCompact_closedBall _ _) step₀)
      let grid₁ := fun i : ↥E₁.labels =>
        Fin (R₁ i.val).packet.count × ↥(physicalLatticeSites (closedBall (R₁ i.val).center (E₁.width i.val))
          (isCompact_closedBall _ _) step₁)
      let Sites₀ := Σ i : ↥E₀.labels, grid₀ i
      let Sites₁ := Σ i : ↥E₁.labels, grid₁ i
      let Bank₀ := Σ i : ↥E₀.labels, grid₀ i × Fin slots₀
      let Bank₁ := Σ i : ↥E₁.labels, grid₁ i × Fin slots₁
      let Node := Bank₀ ⊕ Bank₁
      let centers : Node → E n := Sum.elim
        (fun a => physicalLatticeSite (step₀ : ℝ) a.2.1.2.val)
        (fun b => physicalLatticeSite (step₁ : ℝ) b.2.1.2.val)
      let owner : Node → L := Sum.elim (fun a => own₀ a.1.val) (fun b => own₁ b.1.val)
      let anchor : Node → M := Sum.elim (fun a => a.1.val) (fun b => b.1.val)
      let roomOf := ebRoomOf (Hh := Hmark) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁
      let traceOf : ∀ a : Node, OriginalRadialRoomTrace (δ₁ := δ₁) bank (roomOf a) true :=
        fun a => match a with | .inl a => trace₀ a.1.val | .inr b => trace₁ b.1.val
      let ticket : ∀ a : Node, Fin (roomOf a).packet.count :=
        fun a => match a with | .inl a => a.2.1.1 | .inr b => b.2.1.1
      let arityOf := ebArityOf (Hh := Hmark) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁ arity₀ arity₁
      let shapeOf : ∀ a : Node, (roomOf a).packet.arity = fun j => arityOf a j + 1 :=
        fun a => match a with | .inl a => shape₀ a.1 | .inr b => shape₁ b.1
      let zone := chargedVisibleClusterZone site.chart owner centers (fun a => (roomOf a).packet.window) halo
      let ref := fun a k : Node => (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
      let reading := fun a : Node => (traceOf a).registered_sheet (anchors := bank) (ticket a)
      let ratio := ebRatioOf (Hh := Hmark) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁ arity₀ shape₀ arity₁ shape₁
      let Btrans := twoPartitionTransitionPrice site.atlas ⟨site.window, site.closed, site.inside⟩
      let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ (E n))
      let coord : Node → Node → StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n) :=
        fun a k => twoPartitionCoordPullback site (owner a) (owner k) (centers a)
      let chartRead := fun a k => if a = k then idv else
        if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ Btrans then coord a k else idv
      let rf := fun a k => if ref a k ∈ (roomOf k).packet.window then
        fun t : Set.Elem (radialMomentBody (arityOf k)) => chartRead a k
          (twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) t)
        else fun _ => 0
      let fine : Node → Bool := Sum.elim (fun _ => false) (fun _ => true)
      let waveB := fun t : Bool => if t then site.amplitude ^ (blockExponent stage + 2 * par.β)
        else site.amplitude ^ blockExponent stage
      ∀ (U₀ : ∀ i : ↥E₀.labels, Fin slots₀ → Set (Set.Elem (radialMomentBody (arity₀ i))))
        (U₁ : ∀ i : ↥E₁.labels, Fin slots₁ → Set (Set.Elem (radialMomentBody (arity₁ i)))),
        (∀ i s, IsOpen (U₀ i s) ∧ ENNReal.ofReal ((c_sub_eff ^ D_max₀ * reserve_strata₀) * site.amplitude ^ (par.β / 4)) ≤
          radialMomentHaar (arity₀ i) (U₀ i s)) →
        (∀ i s, IsOpen (U₁ i s) ∧ ENNReal.ofReal ((c_sub_eff ^ D_max₁ * reserve_strata₁) * site.amplitude ^ (par.β / 4)) ≤
          radialMomentHaar (arity₁ i) (U₁ i s)) →
        ∃ (node₀ : ∀ v : Sites₀, Fin slots₀ → Set.Elem (radialMomentBody (arity₀ v.1)))
          (node₁ : ∀ v : Sites₁, Fin slots₁ → Set.Elem (radialMomentBody (arity₁ v.1))),
          (∀ v s, node₀ v s ∈ U₀ v.1 s) ∧
          (∀ v s, node₁ v s ∈ U₁ v.1 s) ∧
          let draw := ebDrawOf (Hh := Hmark) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁ arity₀ arity₁ node₀ node₁
          (∀ a, a ∈ zone a → draw a ∉ spectralFailure (ratio a) (site.amplitude ^ par.η)) ∧
          ∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
            (some sg, letters) ∈ registeredClusterTests zone →
            let word := quarticOccurrenceWord sg letters
            ∃ a ∈ word.support, ∃ visible : ref a a ∈ (roomOf a).packet.window,
              let frame := twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visible
              gain * site.amplitude ^ par.detLoss <
                |(materialGridCenterMatrix j₀ dual basis ((roomOf a).normal.row (ref a a)) frame
                  (∑ k ∈ word.support, ((word k : ℝ) * (waveB true / waveB (fine k))) • rf a k (draw k))).det|)
    -- Specialized W2 carrier + enlarged-support-membership oracle
    (other : Reg → M → ℝ) (later : Reg → ℝ)
    (O_cell : L → (Fin n → ℤ) → Set X) (c_cell : L → (Fin n → ℤ) → X) (r_cell : ℝ) (hrCell : 0 ≤ r_cell)
    (Live : L → (Fin n → ℤ) → Prop)
    (hW2CarrierAndGerm :
      let Hmark : L → Type _ := fun idx =>
        nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
          (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
          (originalCutoffBody atlas chart idx)
      let grid₀ := fun i : ↥E₀.labels =>
        Fin (R₀ i.val).packet.count × ↥(physicalLatticeSites (closedBall (R₀ i.val).center (E₀.width i.val))
          (isCompact_closedBall _ _) step₀)
      let grid₁ := fun i : ↥E₁.labels =>
        Fin (R₁ i.val).packet.count × ↥(physicalLatticeSites (closedBall (R₁ i.val).center (E₁.width i.val))
          (isCompact_closedBall _ _) step₁)
      let Sites₀ := Σ i : ↥E₀.labels, grid₀ i
      let Sites₁ := Σ i : ↥E₁.labels, grid₁ i
      let Bank₀ := Σ i : ↥E₀.labels, grid₀ i × Fin slots₀
      let Bank₁ := Σ i : ↥E₁.labels, grid₁ i × Fin slots₁
      let Node := Bank₀ ⊕ Bank₁
      let centers : Node → E n := Sum.elim
        (fun a => physicalLatticeSite (step₀ : ℝ) a.2.1.2.val)
        (fun b => physicalLatticeSite (step₁ : ℝ) b.2.1.2.val)
      let owner : Node → L := Sum.elim (fun a => own₀ a.1.val) (fun b => own₁ b.1.val)
      let anchor : Node → M := Sum.elim (fun a => a.1.val) (fun b => b.1.val)
      let roomOf := ebRoomOf (Hh := Hmark) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁
      let traceOf : ∀ a : Node, OriginalRadialRoomTrace (δ₁ := δ₁) bank (roomOf a) true :=
        fun a => match a with | .inl a => trace₀ a.1.val | .inr b => trace₁ b.1.val
      let ticket : ∀ a : Node, Fin (roomOf a).packet.count :=
        fun a => match a with | .inl a => a.2.1.1 | .inr b => b.2.1.1
      let arityOf := ebArityOf (Hh := Hmark) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁ arity₀ arity₁
      let shapeOf : ∀ a : Node, (roomOf a).packet.arity = fun j => arityOf a j + 1 :=
        fun a => match a with | .inl a => shape₀ a.1 | .inr b => shape₁ b.1
      let zone := chargedVisibleClusterZone site.chart owner centers (fun a => (roomOf a).packet.window) halo
      let ref := fun a k : Node => (site.chart (owner k)) ((site.chart (owner a)).symm (centers a))
      let reading := fun a : Node => (traceOf a).registered_sheet (anchors := bank) (ticket a)
      let Btrans := twoPartitionTransitionPrice site.atlas ⟨site.window, site.closed, site.inside⟩
      let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ (E n))
      let coord : Node → Node → StrongDual ℝ (E n) ≃L[ℝ] StrongDual ℝ (E n) :=
        fun a k => twoPartitionCoordPullback site (owner a) (owner k) (centers a)
      let chartRead := fun a k => if a = k then idv else
        if ‖(coord a k).symm.toContinuousLinearMap‖ ≤ Btrans then coord a k else idv
      let rf := fun a k => if ref a k ∈ (roomOf k).packet.window then
        fun t : Set.Elem (radialMomentBody (arityOf k)) => chartRead a k
          (twoPartitionMomentFrequency (reading k) (ref a k) (arityOf k) (shapeOf k) t)
        else fun _ => 0
      let fine : Node → Bool := Sum.elim (fun _ => false) (fun _ => true)
      let waveB := fun t : Bool => if t then site.amplitude ^ (blockExponent stage + 2 * par.β)
        else site.amplitude ^ blockExponent stage
      let d₀ := ecD site (blockExponent stage)
      let d₁ := ecD site (blockExponent stage + 2 * par.β)
      let room₀ := ecRoom (G := grid₀) (slots := slots₀)
      let room₁ := ecRoom (G := grid₁) (slots := slots₁)
      let pick₀ := ecPick (G := grid₀) (slots := slots₀)
      let pick₁ := ecPick (G := grid₁) (slots := slots₁)
      ∀ (node₀ : ∀ v : Sites₀, Fin slots₀ → Set.Elem (radialMomentBody (arity₀ v.1)))
        (weight₀ : ∀ v : Sites₀, Fin slots₀ → ℝ)
        (hpos₀ : ∀ v j, 0 < weight₀ v j) (htot₀ : ∀ v, ∑ j, weight₀ v j = 1)
        (node₁ : ∀ v : Sites₁, Fin slots₁ → Set.Elem (radialMomentBody (arity₁ v.1)))
        (weight₁ : ∀ v : Sites₁, Fin slots₁ → ℝ)
        (hpos₁ : ∀ v j, 0 < weight₁ v j) (htot₁ : ∀ v, ∑ j, weight₁ v j = 1),
        let draw := ebDrawOf (Hh := Hmark) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁ arity₀ arity₁ node₀ node₁
        (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Node),
          (some sg, letters) ∈ registeredClusterTests zone →
          let word := quarticOccurrenceWord sg letters
          ∃ a ∈ word.support, ∃ visible : ref a a ∈ (roomOf a).packet.window,
            let frame := twoPartitionActualKernelCoords (roomOf a).packet (ref a a) visible
            gain * site.amplitude ^ par.detLoss <
              |(materialGridCenterMatrix j₀ dual basis ((roomOf a).normal.row (ref a a)) frame
                (∑ k ∈ word.support, ((word k : ℝ) * (waveB true / waveB (fine k))) • rf a k (draw k))).det|) →
        let atoms₀ := ecAtoms (Hh := Hmark) (own := own₀) R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀
        let atoms₁ := ecAtoms (Hh := Hmark) (own := own₁) R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁
        let U₀ := ecU0 (Hh := Hmark) (own := own₀) site stage par R₀ E₀ hslots₀ step₀ arity₀ shape₀ node₀ weight₀ hpos₀ htot₀
        let P₀ := ecP0 (Hh := Hmark) (own := own₁) site stage par R₁ E₁ hslots₁ step₁ arity₁ shape₁ node₁ weight₁ hpos₁ htot₁
        ∀ (src₀ : Fin U₀.weight.count → FixedGaussianMaterial site)
          (src₁ : Fin P₀.weight.count → FixedGaussianMaterial site)
          (hSrc₁ : ∀ k, (src₁ k).source = own₁ (room₁ k).val),
          let phase₁ := twoPartitionWideBand1Phase (Hh := Hmark) (owner₁ := own₁)
            (laws := constRadialLaw Hmark) (bodies := constRadialBody Hmark) R₁ E₁ src₁ room₁ w₀ hCoarseWin₁ hSrc₁
          let phaseW2 := twoPartitionPhaseRegister src₀ phase₁ other
          let wavesW2 := twoPartitionWaveRegister U₀.weight.count P₀.weight.count (d₀ : ℝ) (d₁ : ℝ) later
          let instW2 := site.withMaterialPhases phaseW2 wavesW2
          ∀ (cover₀ : MixedPrimaryCover instW2 U₀) (cover₁ : MixedPrimaryCover instW2 P₀),
            ReachedGaussianPartition.ChargedBufferedLayout (owner := own₀) (H := Hmark)
              (law := constRadialLaw Hmark) (body := constRadialBody Hmark) R₀ E₀ cover₀ src₀
              (ReachedGaussianPartition.chargedGridPhaseData (owner := own₀) (H := Hmark)
                (law := constRadialLaw Hmark) (body := constRadialBody Hmark) R₀ E₀ 0 step₀ (d₀ : ℝ) atoms₀) room₀ →
            ReachedGaussianPartition.ChargedBufferedLayout (owner := own₁) (H := Hmark)
              (law := constRadialLaw Hmark) (body := constRadialBody Hmark) R₁ E₁ cover₁ src₁
              (ReachedGaussianPartition.chargedGridPhaseData (owner := own₁) (H := Hmark)
                (law := constRadialLaw Hmark) (body := constRadialBody Hmark) R₁ E₁ 0 step₁ (d₁ : ℝ) atoms₁) room₁ →
            (∀ a, cover₀.body a ⊆ closedBall (src₀ a).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / site.amplitude ^ par.β)))) →
            (∀ k, cover₁.body k ⊆ closedBall (src₁ k).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β)))) →
            (∀ a, (src₀ a).center = physicalLatticeSite (step₀ : ℝ) (pick₀ a).2.val ∧ ‖(src₀ a).frequency‖ ≤ value₀) →
            (∀ k, (src₁ k).center = physicalLatticeSite (step₁ : ℝ) (pick₁ k).2.val ∧ ‖(src₁ k).frequency‖ ≤ value₁) →
            ∀ (o : L) (idx : Fin n → ℤ), Live o idx →
              let pal₀ := fourierCellPrimaryPalette instW2 U₀ cover₀ o (O_cell o idx)
              let pal₁ := fourierCellPrimaryPalette instW2 P₀ cover₁ o (O_cell o idx)
              (∀ (m : Reg →₀ ℤ), m.support ⊆ pal₀ ∪ pal₁ →
                (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
                Nonempty (MaterialGridCarrierSource (q := q) instW2 j₀ dual basis rates_W2 budget_W2 J_car o m
                  (c_cell o idx) r_cell (blockExponent stage + 2 * par.β) Δ) ∧
                (m.support ⊆ pal₀ →
                  Nonempty (MaterialGridCarrierSource (q := q) instW2 j₀ dual basis rates_W2 budget_W2 J_car o m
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
    let hUnif := exists_uniform_sheet_subBall_constants n arityCap bank.ordinaryRatioBudget M_minus L_ratio B_res
      hBord hMpos hLrNN
    let c_sub_min := hUnif.choose_spec.choose_spec.choose
    let c_gap_min := hUnif.choose_spec.choose_spec.choose_spec.choose
    let D_max₀ : ℕ := sheets₀ * Module.finrank ℝ (NativeMarkSource 96 (arityCap + 1))
    let D_max₁ : ℕ := sheets₁ * Module.finrank ℝ (NativeMarkSource 96 (arityCap + 1))
    let ρ_sub₀ : ℝ := (c_sub_min / 2) * site.amplitude ^ (par.β / (4 * ((D_max₀ : ℝ) + 1)))
    let ρ_sub₁ : ℝ := (c_sub_min / 2) * site.amplitude ^ (par.β / (4 * ((D_max₁ : ℝ) + 1)))
    let d₀ := ecD site (blockExponent stage)
    let d₁ := ecD site (blockExponent stage + 2 * par.β)
    let grid₀ := fun i : ↥E₀.labels =>
      Fin (R₀ i.val).packet.count × ↥(physicalLatticeSites (closedBall (R₀ i.val).center (E₀.width i.val))
        (isCompact_closedBall _ _) step₀)
    let grid₁ := fun i : ↥E₁.labels =>
      Fin (R₁ i.val).packet.count × ↥(physicalLatticeSites (closedBall (R₁ i.val).center (E₁.width i.val))
        (isCompact_closedBall _ _) step₁)
    let lay₀ := ecLay (↥E₀.labels) grid₀ slots₀
    let lay₁ := ecLay (↥E₁.labels) grid₁ slots₁
    let room₀ := ecRoom (G := grid₀) (slots := slots₀)
    let room₁ := ecRoom (G := grid₁) (slots := slots₁)
    let pick₀ := ecPick (G := grid₀) (slots := slots₀)
    let pick₁ := ecPick (G := grid₁) (slots := slots₁)
    let slot₀ := ecSlot (G := grid₀) (slots := slots₀)
    let slot₁ := ecSlot (G := grid₁) (slots := slots₁)
    ∃ (t₀ : ∀ i : ↥E₀.labels, radialMomentAmbient (arity₀ i))
      (t₁ : ∀ j : ↥E₁.labels, radialMomentAmbient (arity₁ j))
      (node₀ : ∀ v : (Σ i : ↥E₀.labels, grid₀ i), Fin slots₀ → Set.Elem (radialMomentBody (arity₀ v.1)))
      (node₁ : ∀ v : (Σ j : ↥E₁.labels, grid₁ j), Fin slots₁ → Set.Elem (radialMomentBody (arity₁ v.1)))
      (pack₀ : ∀ v : (Σ i : ↥E₀.labels, grid₀ i), RadialFixedMomentPacket (arity₀ v.1) deg₀ slots₀)
      (pack₁ : ∀ v : (Σ j : ↥E₁.labels, grid₁ j), RadialFixedMomentPacket (arity₁ v.1) deg₁ slots₁)
      (pack_def₀ : ∀ i : ↥E₀.labels, RadialFixedMomentPacket (arity₀ i) deg₀ slots₀)
      (pack_def₁ : ∀ j : ↥E₁.labels, RadialFixedMomentPacket (arity₁ j) deg₁ slots₁)
      (hPos₀ : 0 < Fintype.card lay₀) (hPos₁ : 0 < Fintype.card lay₁)
      (src₀ : Fin (Fintype.card lay₀) → FixedGaussianMaterial site)
      (src₁ : Fin (Fintype.card lay₁) → FixedGaussianMaterial site),
      -- 1. Sub-ball centers & non-resonance spectral gap on Band 0 & Band 1
      (∀ i : ↥E₀.labels, t₀ i ∈ (1 / 2 : ℝ) • radialMomentBody (arity₀ i) ∧
        ∀ j : Fin (R₀ i.val).packet.count, ∀ z ∈ ball (R₀ i.val).center (8 * (w₀ : ℝ)),
          ∀ u ∈ radialMomentBody (arity₀ i), ∀ u₁ ≤ B_res, ∀ v₁ ≤ B_res,
            let field := (R₀ i.val).packet.original j
            let hj : arity₀ i j + 1 = (R₀ i.val).packet.arity j := (congrFun (shape₀ i) j).symm
            let θ_val : NativeMarkSource 96 ((R₀ i.val).packet.arity j) := castMarkSource hj (t₀ i j + c_sub_min • u j)
            let p := (z, field.offset z + ((r / 2) * site.amplitude ^ (par.β / 2)) • θ_val)
            let pair := nativePhysicalPair (R₀ i.val).normal.stress ((R₀ i.val).normal.metric z) (R₀ i.val).packet.basis
              ((R₀ i.val).normal.row z) (fderiv ℝ (R₀ i.val).normal.row z)
              (field.frequency p) (field.angular.right p) (field.angular.left p)
            let Z := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian p)) pair.1
            c_gap_min * ((r / 2) * site.amplitude ^ (par.β / 2)) ≤
              |((u₁ : ℝ) + 1) * spectralPlus (gramCross Z) (gramDet Z) +
                ((v₁ : ℝ) + 1) * spectralMinus (gramCross Z) (gramDet Z)|) ∧
      (∀ i : ↥E₁.labels, t₁ i ∈ (1 / 2 : ℝ) • radialMomentBody (arity₁ i) ∧
        ∀ j : Fin (R₁ i.val).packet.count, ∀ z ∈ ball (R₁ i.val).center (8 * (w₁ : ℝ)),
          ∀ u ∈ radialMomentBody (arity₁ i), ∀ u₁ ≤ B_res, ∀ v₁ ≤ B_res,
            let field := (R₁ i.val).packet.original j
            let hj : arity₁ i j + 1 = (R₁ i.val).packet.arity j := (congrFun (shape₁ i) j).symm
            let θ_val : NativeMarkSource 96 ((R₁ i.val).packet.arity j) := castMarkSource hj (t₁ i j + c_sub_min • u j)
            let p := (z, field.offset z + ((r / 2) * site.amplitude ^ (par.β / 2)) • θ_val)
            let pair := nativePhysicalPair (R₁ i.val).normal.stress ((R₁ i.val).normal.metric z) (R₁ i.val).packet.basis
              ((R₁ i.val).normal.row z) (fderiv ℝ (R₁ i.val).normal.row z)
              (field.frequency p) (field.angular.right p) (field.angular.left p)
            let Z := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian p)) pair.1
            c_gap_min * ((r / 2) * site.amplitude ^ (par.β / 2)) ≤
              |((u₁ : ℝ) + 1) * spectralPlus (gramCross Z) (gramDet Z) +
                ((v₁ : ℝ) + 1) * spectralMinus (gramCross Z) (gramDet Z)|) ∧
      -- 2. Sub-ball node pullback equations
      (∀ v s, (node₀ v s).val = t₀ v.1 + ρ_sub₀ • ((pack₀ v).rule.node s).val) ∧
      (∀ v s, (node₁ v s).val = t₁ v.1 + ρ_sub₁ • ((pack₁ v).rule.node s).val) ∧
      -- 3. Exact source/center/frequency/phase register match
      (∀ u : Fin (Fintype.card lay₀),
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
        own₀ (room₀ (idxClamp hPos₀ (Sum.elim id id (Sum.inl u.val)))).val = own₀ (room₀ u).val ∧
        physicalLatticeSite (step₀ : ℝ) (pick₀ (idxClamp hPos₀ (Sum.elim id id (Sum.inl u.val)))).2.val = (src₀ u).center ∧
        ecPhi rim hPos₀ src₀ (.inl u.val) = rimAffineOfMat rim (src₀ u)) ∧
      (∀ v : Fin (Fintype.card lay₁),
        (src₁ v).source = own₁ (room₁ v).val ∧
        (src₁ v).center = physicalLatticeSite (step₁ : ℝ) (pick₁ v).2.val ∧
        (src₁ v).frequency =
          ((R₁ (room₁ v).val).packet.original (pick₁ v).1).frequency
            (physicalLatticeSite (step₁ : ℝ) (pick₁ v).2.val,
             ((R₁ (room₁ v).val).packet.original (pick₁ v).1).offset (physicalLatticeSite (step₁ : ℝ) (pick₁ v).2.val) +
               (R₁ (room₁ v).val).packet.samplingRadius •
                 ((R₁ (room₁ v).val).packet.key (pick₁ v).1
                   (radialMomentCommonRead (R₁ (room₁ v).val).packet.sheet (R₁ (room₁ v).val).packet.arity
                     (arity₁ (room₁ v)) (shape₁ (room₁ v)) (node₁ ⟨room₁ v, pick₁ v⟩ (slot₁ v)))).val) ∧
        own₁ (room₁ (idxClamp hPos₁ (Sum.elim id id (Sum.inl v.val)))).val = own₁ (room₁ v).val ∧
        physicalLatticeSite (step₁ : ℝ) (pick₁ (idxClamp hPos₁ (Sum.elim id id (Sum.inl v.val)))).2.val = (src₁ v).center ∧
        ecPhi rim hPos₁ src₁ (.inl v.val) = rimAffineOfMat rim (src₁ v)) ∧
      -- 4. One-call transport carrier transfer
      (∀ {U_tr P_tr : Weight}
        (cover_tr_0 : MixedPrimaryCover (ecLiveL site rim d₀ hPos₀ src₀) U_tr)
        (cover_tr_1 : MixedPrimaryCover (ecLiveBoth site rim d₀ d₁ hPos₀ hPos₁ src₀ src₁) P_tr)
        (emb₀ : Fin U_tr.weight.count → Fin (Fintype.card lay₀))
        (_hSrc₀ : ∀ u, cover_tr_0.source u = own₀ (room₀ (emb₀ u)).val)
        (_hPrim₀ : ∀ u, cover_tr_0.primary u = .inl (emb₀ u).val)
        (_hBody₀ : ∀ u, cover_tr_0.body u ⊆
          closedBall (R₀ (room₀ (emb₀ u)).val).center (4 * (w₀ : ℝ)) ∩
          closedBall (src₀ (emb₀ u)).center (Real.sqrt (n : ℝ) * ((d₀ : ℝ) * (2 / site.amplitude ^ par.β))))
        (emb₁ : Fin P_tr.weight.count → Fin (Fintype.card lay₁))
        (_hSrc₁ : ∀ v, cover_tr_1.source v = own₁ (room₁ (emb₁ v)).val)
        (_hPrim₁ : ∀ v, cover_tr_1.primary v = .inr (emb₁ v).val)
        (_hBody₁ : ∀ v, cover_tr_1.body v ⊆
          closedBall (R₁ (room₁ (emb₁ v)).val).center (4 * (w₁ : ℝ)) ∩
          closedBall (src₁ (emb₁ v)).center (Real.sqrt (n : ℝ) * ((d₁ : ℝ) * (2 / site.amplitude ^ par.β)))),
        let cover_tr_0_both : MixedPrimaryCover (ecLiveBoth site rim d₀ d₁ hPos₀ hPos₁ src₀ src₁) U_tr :=
          { source := cover_tr_0.source, body := cover_tr_0.body, primary := cover_tr_0.primary,
            closed := cover_tr_0.closed, realBody := cover_tr_0.realBody, imagBody := cover_tr_0.imagBody,
            label := cover_tr_0.label, countRate := cover_tr_0.countRate, loss := cover_tr_0.loss, count := cover_tr_0.count }
        ∀ (o : L) (idx : Fin n → ℤ), Live o idx →
          let pal_tr_0_L := fourierCellPrimaryPalette (ecLiveL site rim d₀ hPos₀ src₀) U_tr cover_tr_0 o (O_cell o idx)
          let pal_tr_0_B := fourierCellPrimaryPalette (ecLiveBoth site rim d₀ d₁ hPos₀ hPos₁ src₀ src₁) U_tr cover_tr_0_both o (O_cell o idx)
          let pal_tr_1_B := fourierCellPrimaryPalette (ecLiveBoth site rim d₀ d₁ hPos₀ hPos₁ src₀ src₁) P_tr cover_tr_1 o (O_cell o idx)
          (∀ (m : Reg →₀ ℤ), m.support ⊆ pal_tr_0_L → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) (ecLiveL site rim d₀ hPos₀ src₀) j₀ dual basis rates_W2 budget_W2 J_car o m
              (c_cell o idx) r_cell (blockExponent stage) Δ)) ∧
          (∀ (m : Reg →₀ ℤ), m.support ⊆ pal_tr_0_B ∪ pal_tr_1_B → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 → 2 ≤ m.support.card →
            Nonempty (MaterialGridCarrierSource (q := q) (ecLiveBoth site rim d₀ d₁ hPos₀ hPos₁ src₀ src₁) j₀ dual basis rates_W2 budget_W2 J_car o m
              (c_cell o idx) r_cell (blockExponent stage + 2 * par.β) Δ))) ∧
      -- 5. Totalized conditioning witnesses on `live_L` and `live_both`
      (∀ key : Reg,
        KeySlotConditioningWitness.{uM, uL, 0} j₀ site rim
          (ecPhi rim hPos₀ src₀) (fun _ => (d₀ : ℝ) ^ 2)
          (fun k => own₀ (room₀ (idxClamp hPos₀ (Sum.elim id id k))).val)
          (fun k => physicalLatticeSite (step₀ : ℝ) (pick₀ (idxClamp hPos₀ (Sum.elim id id k))).2.val)
          (fun _ => d₀)
          stage par ord w₀ floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key) ∧
      (∀ key : Reg,
        KeySlotConditioningWitness.{uM, uL, 0} j₀ site rim
          (mergeLeftRightPhases (ecPhi rim hPos₀ src₀) (ecPhi rim hPos₁ src₁))
          (mergeLeftRightWaves (fun _ => (d₀ : ℝ) ^ 2) (fun _ => (d₁ : ℝ) ^ 2))
          (mergeLeftRightKeys (fun k => own₀ (room₀ (idxClamp hPos₀ (Sum.elim id id k))).val)
            (fun k => own₁ (room₁ (idxClamp hPos₁ (Sum.elim id id k))).val))
          (mergeLeftRightKeys (fun k => physicalLatticeSite (step₀ : ℝ) (pick₀ (idxClamp hPos₀ (Sum.elim id id k))).2.val)
            (fun k => physicalLatticeSite (step₁ : ℝ) (pick₁ (idxClamp hPos₁ (Sum.elim id id k))).2.val))
          (mergeLeftRightKeys (fun _ => d₀) (fun _ => d₁))
          stage par ord w₀ floor cap_ang B_row I_row freq Bβ cG G₀ B_gram B_comp B_left key) := by
  intro hUnif c_sub_min c_gap_min D_max₀ D_max₁ ρ_sub₀ ρ_sub₁ d₀ d₁ grid₀ grid₁ lay₀ lay₁
    room₀ room₁ pick₀ pick₁ slot₀ slot₁
  have haRadPos : 0 < (r / 2) * site.amplitude ^ (par.β / 2) :=
    mul_pos (half_pos hr) (Real.rpow_pos_of_pos site.positive _)
  -- 1. Per-room resonance-free sub-ball centers & open sub-ball strata on `E₀` and `E₁`
  have hSub₀ (i : ↥E₀.labels) :=
    room_resonanceFree_subBall_and_openStrata cbk hr bank haRadPos (R₀ i.val) (trace₀ i.val)
      (arity₀ i) (shape₀ i) (hCntLe₀ i) (hArityLe₀ i) hLrNN hMpos hBord
      (fun z hz => by rw [congrFun (R₀ i.val).metric_eq z]; exact (hRowBd₀ i.val).1 z hz)
      (hCbkRatioA (own₀ i.val)) (hCbkRatioB (own₀ i.val))
      (mul_pos (by norm_num) w₀.property) (hBall8Win₀ i) (hRowJet₀ i).1 (hRowJet₀ i).2
      par hResPos₀ (hStrata₀ i) hSepMax1 hLzCap₀
  have hSub₁ (j : ↥E₁.labels) :=
    room_resonanceFree_subBall_and_openStrata cbk hr bank haRadPos (R₁ j.val) (trace₁ j.val)
      (arity₁ j) (shape₁ j) (hCntLe₁ j) (hArityLe₁ j) hLrNN hMpos hBord
      (fun z hz => by rw [congrFun (R₁ j.val).metric_eq z]; exact (hRowBd₁ j.val).1 z hz)
      (hCbkRatioA (own₁ j.val)) (hCbkRatioB (own₁ j.val))
      (mul_pos (by norm_num) w₁.property) (hBall8Win₁ j) (hRowJet₁ j).1 (hRowJet₁ j).2
      par hResPos₁ (hStrata₁ j) hSepMax1 hLzCap₁
  choose t₀ U_sub₀ ht₀Mem hGap₀ hU₀Meas hPull₀ using hSub₀
  choose t₁ U_sub₁ ht₁Mem hGap₁ hU₁Meas hPull₁ using hSub₁
  -- 2. Joint-LLL open-strata election inside `(U_sub₀, U_sub₁)`
  apply Exists.elim (hOpenStrataElect U_sub₀ U_sub₁ hU₀Meas hU₁Meas)
  intro node₀ hOE1
  apply Exists.elim hOE1
  intro node₁ hOE2
  have hNodeIn₀ := hOE2.1
  have hNodeIn₁ := hOE2.2.1
  have hNotFail := hOE2.2.2.1
  have hAvoid := hOE2.2.2.2
  clear hOE1 hOE2
  have hSubMinPos : 0 < c_sub_min := hUnif.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have hRpos₀ : 0 < ((c_sub_min / 2) ^ D_max₀ * reserve_strata₀) * site.amplitude ^ (par.β / 4) :=
    mul_pos (mul_pos (pow_pos (half_pos hSubMinPos) _) hResPos₀) (Real.rpow_pos_of_pos site.positive _)
  have hRpos₁ : 0 < ((c_sub_min / 2) ^ D_max₁ * reserve_strata₁) * site.amplitude ^ (par.β / 4) :=
    mul_pos (mul_pos (pow_pos (half_pos hSubMinPos) _) hResPos₁) (Real.rpow_pos_of_pos site.positive _)
  have hPosM₀ (i : ↥E₀.labels) (s : Fin slots₀) :
      (0 : ℝ≥0∞) < radialMomentHaar (arity₀ i) (U_sub₀ i s) :=
    (ENNReal.ofReal_pos.mpr hRpos₀).trans_le (hU₀Meas i s).2
  have hPosM₁ (j : ↥E₁.labels) (s : Fin slots₁) :
      (0 : ℝ≥0∞) < radialMomentHaar (arity₁ j) (U_sub₁ j s) :=
    (ENNReal.ofReal_pos.mpr hRpos₁).trans_le (hU₁Meas j s).2
  -- 3. Delegate packet selection + enlarged W2 covers + carrier transfer to `Neon2MainSubBallElectionCore`
  let Hmark : L → Type _ := fun idx =>
    nominalUnitChartCore (f := f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ => 1) B parameter (fun a x => (fields.2.1 a x).2) (chart idx) j₀ g
      (originalCutoffBody atlas chart idx)
  have hCore := elect_twoBand_subBall_packets_and_carriers (q := q) (Hh := Hmark)
      hMne site rim j₀ dual basis rates_W2 budget_W2 J_car stage par Δ hSiteSmall
      R₀ E₀ R₁ E₁ sheets₀ deg₀ slots₀ hslots₀ sheets₁ deg₁ slots₁ hslots₁
      arity₀ shape₀ arity₁ shape₁ hCntPos₀ hCntPos₁ hCntLe₀ hCntLe₁
      step₀ step₁ hStep₀ hStep₁ w₀ w₁ hWithin₀ hWithin₁
      hBumps₀ hWide₀ hBumps₁ hWide₁ hCoarseWin₁ hStepFit₀ hStepFit₁
      hCut₀ hCut₁ rate₀ value₀ rate₁ value₁ hRate₀ hRate₁ hEarly₀ hEarly₁ hAdm₀ hAdm₁
      t₀ t₁ ρ_sub₀ ρ_sub₁ U_sub₀ U_sub₁ hPosM₀ hPosM₁ hPull₀ hPull₁
      other later O_cell c_cell r_cell hrCell Live node₀ node₁ hNodeIn₀ hNodeIn₁
      (fun weight₀ hpos₀ htot₀ weight₁ hpos₁ htot₁ =>
        hW2CarrierAndGerm node₀ weight₀ hpos₀ htot₀ node₁ weight₁ hpos₁ htot₁ hAvoid)
  apply Exists.elim hCore; intro pack₀ hC1
  apply Exists.elim hC1; intro pack₁ hC2
  apply Exists.elim hC2; intro pack_def₀ hC3
  apply Exists.elim hC3; intro pack_def₁ hC4
  apply Exists.elim hC4; intro hPos₀ hC5
  apply Exists.elim hC5; intro hPos₁ hC6
  apply Exists.elim hC6; intro src₀ hC7
  apply Exists.elim hC7; intro src₁ hC8
  have hPack₀ := hC8.1
  have hPack₁ := hC8.2.1
  have hSrcMatch₀ := hC8.2.2.1
  have hSrcMatch₁ := hC8.2.2.2.1
  clear hCore hC1 hC2 hC3 hC4 hC5 hC6 hC7
  -- 4. Totalized `KeySlotConditioningWitness` on `live_L` and `live_both`
  have hSep₀ (u : Fin (Fintype.card lay₀)) :
      SpectralSeparated
        ((R₀ (room₀ u).val).packet.fieldRatio (pick₀ u).1 (physicalLatticeSite (step₀ : ℝ) (pick₀ u).2.val)
          ((R₀ (room₀ u).val).packet.key (pick₀ u).1
            (radialMomentCommonRead (R₀ (room₀ u).val).packet.sheet (R₀ (room₀ u).val).packet.arity
              (arity₀ (room₀ u)) (shape₀ (room₀ u)) (node₀ ⟨room₀ u, pick₀ u⟩ (slot₀ u)))))
        (site.amplitude ^ par.η) := by
    have hWinA : physicalLatticeSite (step₀ : ℝ) (pick₀ u).2.val ∈ (R₀ (room₀ u).val).packet.window :=
      hLatWin₀ (room₀ u) (pick₀ u).2.val (pick₀ u).2.property (mem_closedBall_self (half_pos w₀.property).le)
    have hTgtA : physicalLatticeSite (step₀ : ℝ) (pick₀ u).2.val ∈ (site.chart (own₀ (room₀ u).val)).target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff _) _ _ (hWinObs₀ (room₀ u).val hWinA)
    have hNF := hNotFail (.inl ⟨room₀ u, pick₀ u, slot₀ u⟩)
    have h1 := apply_not_failure_self hNF hHalo0 hWinA hTgtA
    have h2 := spectralSeparated_of_not_failure h1
    exact Eq.mp (congrArg (fun x => SpectralSeparated x (site.amplitude ^ par.η))
      (ebRatioOf_inl_eq (Hh := Hmark) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁ arity₀ shape₀ arity₁ shape₁
        node₀ node₁ (room₀ u) (pick₀ u) (slot₀ u))) h2
  have hSep₁ (v : Fin (Fintype.card lay₁)) :
      SpectralSeparated
        ((R₁ (room₁ v).val).packet.fieldRatio (pick₁ v).1 (physicalLatticeSite (step₁ : ℝ) (pick₁ v).2.val)
          ((R₁ (room₁ v).val).packet.key (pick₁ v).1
            (radialMomentCommonRead (R₁ (room₁ v).val).packet.sheet (R₁ (room₁ v).val).packet.arity
              (arity₁ (room₁ v)) (shape₁ (room₁ v)) (node₁ ⟨room₁ v, pick₁ v⟩ (slot₁ v)))))
        (site.amplitude ^ par.η) := by
    have hWinB : physicalLatticeSite (step₁ : ℝ) (pick₁ v).2.val ∈ (R₁ (room₁ v).val).packet.window :=
      hLatWin₁ (room₁ v) (pick₁ v).2.val (pick₁ v).2.property (mem_closedBall_self (half_pos w₀.property).le)
    have hTgtB : physicalLatticeSite (step₁ : ℝ) (pick₁ v).2.val ∈ (site.chart (own₁ (room₁ v).val)).target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff _) _ _ (hWinObs₁ (room₁ v).val hWinB)
    have hNF := hNotFail (.inr ⟨room₁ v, pick₁ v, slot₁ v⟩)
    have h1 := apply_not_failure_self hNF hHalo0 hWinB hTgtB
    have h2 := spectralSeparated_of_not_failure h1
    exact Eq.mp (congrArg (fun x => SpectralSeparated x (site.amplitude ^ par.η))
      (ebRatioOf_inr_eq (Hh := Hmark) R₀ E₀ R₁ E₁ slots₀ slots₁ step₀ step₁ arity₀ shape₀ arity₁ shape₁
        node₀ node₁ (room₁ v) (pick₁ v) (slot₁ v))) h2
  have hKeyWit :=
    twoBand_totalized_keySlotConditioning_of_subBall_nodes cbk hr bank rim stage par hSiteExp
      ord w₀ hWle2t hcG R₀ E₀ trace₀ R₁ E₁ trace₁ hRowBd₀ hRowBd₁ hWinObs₀ hWinObs₁ hGram hPosG
      hCbkCondA hCbkCondB hPos₀ hPos₁ room₀ (fun u => (pick₀ u).1)
      (fun u => physicalLatticeSite (step₀ : ℝ) (pick₀ u).2.val) d₀ rfl arity₀ shape₀
      (fun u => node₀ ⟨room₀ u, pick₀ u⟩ (slot₀ u)) src₀
      (fun u => ⟨(hSrcMatch₀ u).1, (hSrcMatch₀ u).2.1, (hSrcMatch₀ u).2.2.1⟩)
      (fun u => hLatWin₀ (room₀ u) (pick₀ u).2.val (pick₀ u).2.property) hSep₀
      room₁ (fun v => (pick₁ v).1)
      (fun v => physicalLatticeSite (step₁ : ℝ) (pick₁ v).2.val) d₁ rfl arity₁ shape₁
      (fun v => node₁ ⟨room₁ v, pick₁ v⟩ (slot₁ v)) src₁
      (fun v => ⟨(hSrcMatch₁ v).1, (hSrcMatch₁ v).2.1, (hSrcMatch₁ v).2.2.1⟩)
      (fun v => hLatWin₁ (room₁ v) (pick₁ v).2.val (pick₁ v).2.property) hSep₁
  refine ⟨t₀, t₁, node₀, node₁, pack₀, pack₁, pack_def₀, pack_def₁, hPos₀, hPos₁, src₀, src₁,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => ⟨ht₀Mem i, hGap₀ i⟩
  · exact fun j => ⟨ht₁Mem j, hGap₁ j⟩
  · exact hPack₀
  · exact hPack₁
  · intro u
    have hM := hSrcMatch₀ u
    have hCl : idxClamp hPos₀ (Sum.elim id id (Sum.inl u.val)) = u := by
      simpa only [Sum.elim_inl, id_eq] using idxClamp_lt hPos₀ u
    have hPickEq : (pick₀ (idxClamp hPos₀ (Sum.elim id id (Sum.inl u.val)))).2.val = (pick₀ u).2.val :=
      congrArg (fun l => (pick₀ l).2.val) hCl
    exact ⟨hM.1, hM.2.1, hM.2.2.1, congrArg (fun l => own₀ (room₀ l).val) hCl,
      (congrArg (physicalLatticeSite (step₀ : ℝ)) hPickEq).trans hM.2.1.symm, hM.2.2.2⟩
  · intro v
    have hM := hSrcMatch₁ v
    have hCl : idxClamp hPos₁ (Sum.elim id id (Sum.inl v.val)) = v := by
      simpa only [Sum.elim_inl, id_eq] using idxClamp_lt hPos₁ v
    have hPickEq : (pick₁ (idxClamp hPos₁ (Sum.elim id id (Sum.inl v.val)))).2.val = (pick₁ v).2.val :=
      congrArg (fun l => (pick₁ l).2.val) hCl
    exact ⟨hM.1, hM.2.1, hM.2.2.1, congrArg (fun l => own₁ (room₁ l).val) hCl,
      (congrArg (physicalLatticeSite (step₁ : ℝ)) hPickEq).trans hM.2.1.symm, hM.2.2.2⟩
  · exact hC8.2.2.2.2
  · exact hKeyWit.1
  · exact hKeyWit.2

end TwoBandSubBallElection

end CriticalEmbedding.Feedback.Neon2MainSubBallElectionBridge
