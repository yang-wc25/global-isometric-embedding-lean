import CriticalEmbedding.Feedback.Neon2MainSubBallEnlargedCoversCore

noncomputable section

set_option autoImplicit false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 8192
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

universe uM uL

section EnlargedCoversAndRimCarriers

variable {n h_dim : ℕ} {M : Type uM} {L : Type uL}
  {H₀ H₁ : L → Type*} {S BIdx F₁ : Type}
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, E n) M]
  [Fintype L] [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]

local notation "X" => E n
local notation "Weight" => MixedPhysicalWeight Reg n M


/-- Forget the dummy order-zero velocity tariff only after its genuine native
cover and material certificates have been constructed. This one-band producer
has no oracle, other-band source, or transport-cover parameter. Both bands of
the W2 bridge consume the very same selected lattice/atom bank from this lemma. -/
theorem ecRawBandGeometry
    (site : MixedPhysicalSite Reg L n M)
    {own : M → L} {j₀ : S ≃ₗ[ℝ] SymmetricSquare X}
    {met : S ≃L[ℝ] StrongDual ℝ S} {r : ℝ}
    (R : ∀ xm : M, OriginalSpatialSiteRoom (h := h_dim) site (own xm) j₀ met
      (constRadialLaw H₀ (own xm)) (constRadialBody H₀ (own xm)) r xm)
    (E₀ : ReachedGaussianPartition R)
    {stage : ℕ} (par : PhysicalFeedbackParameters n stage) {x : ℝ}
    (band : x = blockExponent stage ∨ x = blockExponent stage + 2 * par.β)
    (sheets : ℕ) {slots : ℕ} (hslots : 0 < slots)
    (step : Pos) (hStep : (step : ℝ) = Real.sqrt (site.amplitude ^ x) * site.amplitude ^ par.β)
    (w : Pos) (hWithin : Real.sqrt (site.amplitude ^ x) ≤ (w : ℝ))
    (hBumps : E₀.PhysicalBumps R w) (hSiteSmall : (site.scale : ℝ) ≤ 1)
    (hCntLe : ∀ i : ↥E₀.labels, (R i.val).packet.count ≤ sheets)
    (hCut : ∀ i : ↥E₀.labels, (R i.val).ground.cut = physicalGroundCutoff n)
    (rate value : ℝ) (hRate : 0 < rate)
    (hEarly : ∀ i : ↥E₀.labels, (R i.val).packet.PolynomialGaussianBounds r rate value)
    (hAdm : ∀ i a, E₀.admitsBand R 0 par x site.amplitude i a)
    (arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ)
    (shape : ∀ i, (R i.val).packet.arity = fun j => arity i j + 1)
    (node : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i step), Fin slots → radialMomentBody (arity v.1))
    (weight : ∀ v : (Σ i : ↥E₀.labels, E₀.chargedGridIndex R i step), Fin slots → ℝ)
    (hpos : ∀ v j, 0 < weight v j) (htot : ∀ v, ∑ j, weight v j = 1)
    (other : Reg → M → ℝ) (later : Reg → ℝ) :
    let d : Pos := ecD site x
    let atoms := ecAtoms R E₀ hslots step arity shape node weight hpos htot
    let prim := fun i => E₀.chargedGridPrimary R 0 0 0 par band i d step
    let U : Weight := ⟨originalSiteLatticeWeight atoms prim (fun _ => (d : ℝ) ^ 2), sampledPrimaryLabel⟩
    let room := ecRoom (G := fun i => E₀.chargedGridIndex R i step) (slots := slots)
    let pick := ecPick (G := fun i => E₀.chargedGridIndex R i step) (slots := slots)
    ∃ (cover : MixedPrimaryCover site U) (src : Fin U.weight.count → FixedGaussianMaterial site),
      E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R 0 step (d : ℝ) atoms) room ∧
      (∀ a : Fin U.weight.count, cover.body a ⊆ closedBall (src a).center
        (Real.sqrt (n : ℝ) * ((d : ℝ) * (2 / site.amplitude ^ par.β)))) ∧
      (∀ a : Fin U.weight.count,
        cover.source a = own (room a).val ∧ (src a).source = cover.source a ∧
        (src a).center = physicalLatticeSite (step : ℝ) (pick a).2.val ∧
        (src a).width = d ∧ ‖(src a).frequency‖ ≤ value) := by
  intro d atoms prim U room pick
  have hRaw :=
    E₀.charged_sitewise_native_velocities_with_center_radius R 0 0 0 sheets slots 0 par
      band site.small step hStep w hWithin hBumps hSiteSmall hCntLe hCut
      rate value hRate hEarly hAdm atoms (fun _ _ => le_rfl) other later
  let cover := hRaw.choose
  have hRaw1 := hRaw.choose_spec
  let src := hRaw1.2.2.choose
  have hRaw2 := hRaw1.2.2.choose_spec
  have layout := hRaw2.1
  have smallBody := hRaw2.2.1
  have rows := hRaw2.2.2
  refine ⟨cover, src, layout, ?_, ?_⟩
  · intro a
    rw [(rows a).2.2.1]
    exact smallBody a
  · intro a
    have ha := rows a
    refine ⟨?_, ha.2.1, ?_, ha.2.2.2.1, ha.2.2.2.2.1⟩
    · refine ha.1.trans ?_
      congr 1
    · refine ha.2.2.1.trans ?_
      congr 1

end EnlargedCoversAndRimCarriers

end CriticalEmbedding.Feedback.Neon2MainSubBallJointElection
