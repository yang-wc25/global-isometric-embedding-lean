import CriticalEmbedding.Coefficients.NativeMeasuredNormalCalibration
import CriticalEmbedding.Coefficients.NativeElectionRadialCharges
import CriticalEmbedding.Coefficients.NativePolarOperatorPrice
import CriticalEmbedding.Coefficients.NativeActiveMaterialPartition
import CriticalEmbedding.Convergence.PhysicalPricedQuarticChain
import CriticalEmbedding.Convergence.PhysicalCarrierObservationWindows
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets
import GlobalEmbedding.Paper.FinitePositiveSpanStability

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

open Set Function Filter Manifold Bundle Topology MeasureTheory Metric
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge

open CriticalEmbedding.Reference
open CriticalEmbedding.Endpoint
open CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev roomDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2300] roomDualSeminorm

private abbrev roomFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev roomFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] roomFormNorm roomFormSeminorm

private abbrev roomFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2300] roomFormSpace

private abbrev roomReaderNorm (V S : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup S] [NormedSpace ℝ S] : Norm (ChartForm V →L[ℝ] StrongDual ℝ S) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := ChartForm V) (F := StrongDual ℝ S)

attribute [local instance 2300] roomReaderNorm

universe u v

section RoomTransport

theorem gaussian_mark_frequency_eq {n : ℕ} {L Hh M : Type*} {S : Type} [Fintype L]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ, E n) M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site : MixedPhysicalSite (ℕ ⊕ ℕ) L n M} {i : L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare (E n)} {met : S ≃L[ℝ] StrongDual ℝ S}
    {laws : Hh → ∀ k, Measure (SignedPencils.P04.NativeMarkSource 96 k)}
    {bodies : Hh → ∀ k, Set (SignedPencils.P04.NativeMarkSource 96 k)} {a : ℝ} {xm : M}
    (R : OriginalSpatialSiteRoom (h := criticalDim n - n) site i tensor met laws bodies a xm)
    (part₀ : E n → ℝ) (regular : ContDiff ℝ ∞ part₀) (cc : HasCompactSupport part₀)
    (inside : tsupport part₀ ⊆ R.active) (order : ℕ)
    (j : Fin R.packet.count) (θ : R.packet.commonBody) (z : E n) (hz : z ∈ R.active) (d : ℝ) :
    (((R.gaussian part₀ regular cc inside order).menu j).mark θ (d, z)).frequency =
    (R.packet.original j).frequency
      (z, (R.packet.original j).offset z + R.packet.samplingRadius • (R.packet.key j θ).val) := by
  have hEq : ((R.gaussian part₀ regular cc inside order).menu j).mark θ (d, z) =
      R.packet.sheetPolynomial j 1
        (z, (R.packet.original j).offset z + R.packet.samplingRadius • (R.packet.key j θ).val) d := by
    change R.packet.sheetPolynomial j (R.ground.gate z) _ d = R.packet.sheetPolynomial j 1 _ d
    rw [(R.ground.plateau z (subset_closure hz)).eq_of_nhds]
  rw [hEq]
  dsimp only [MaterialHaarRoom.sheetPolynomial]
  rw [one_smul]

end RoomTransport

end CriticalEmbedding.Feedback.Neon2TwoBandStage2Bridge
